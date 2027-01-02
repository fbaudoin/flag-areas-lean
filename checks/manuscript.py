"""Check the supplied TeX revision and render the public Lean review sheet.

From the project root (after lake build):
    lake env lean Manuscript.lean | python3 checks/manuscript.py --write
Omit --write to fail on stale output. This checks links and printed statements,
not mathematical equivalence. The hand-written comparisons live in REMAINING.md.
"""

import argparse
import hashlib
from pathlib import Path
import re
import sys

TEX = Path("paper/EJP2504-019-revised.tex")
DIGEST = "3e7e7045374c2051daa8890377b820588ae6d1edc8581f76f57d6f5a3965ec07"
SHEET = Path("docs/STATEMENTS.md")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def render(output):
    require(hashlib.sha256(TEX.read_bytes()).hexdigest() == DIGEST,
            f"{TEX} has changed. Check the revision and redo the source comparison.")
    lines = TEX.read_text().splitlines()
    anchors = [i for i, line in enumerate(lines, 1)
               if re.match(r"\s*\\begin\{(?:lemma|proposition|theorem|corollary)\}", line)]
    source = Path("Manuscript.lean").read_text()
    entries = re.findall(r"^-- (§[\d.]+), line (\d+)\. (.+)\n#check ([\w.]+)$", source, re.M)
    names = [name for _, _, _, name in entries]
    require(len(entries) == len(set(names)) == 13 and
            [int(row[1]) for row in entries] == anchors and
            names == re.findall(r"^#check (.+)$", source, re.M),
            "Expected one distinct #check per TeX statement in source order.")
    audit = re.findall(r"^#print axioms (.+)$", Path("Audit.lean").read_text(), re.M)
    require(len(set(audit)) == len(audit), "Duplicate named axiom check.")
    review = Path("docs/REMAINING.md").read_text().splitlines()
    rows = [line for line in review if line.startswith("| [§")]
    require(len(rows) == len(entries), "Review table has the wrong number of rows.")
    heads = list(re.finditer(r"^FlagAreas\.([\w.]+?)(?=\.\{| )", output, re.M))
    require(names == [h[1] for h in heads] and heads[0].start() == 0,
            "Printed names differ from the requested statements. Check Lean output.")
    sheet = ["# Manuscript statements", "",
             "Generated from [Manuscript.lean](../Manuscript.lean) with the pinned Lean toolchain.",
             "Each block shows the elaborated theorem type and selected definitions.",
             "In the reduced chart, Lean’s `n + 1` is the manuscript’s dimension `n`.",
             "See [the comparison notes](REMAINING.md) for hypotheses and conventions.", ""]
    for i, (section, line, title, name) in enumerate(entries):
        require("FlagAreas." + name in audit, f"Missing axiom check for {name}")
        paper = f"../{TEX}#L{line}"
        require(f"({paper})" in rows[i] and rows[i].startswith(f"| [{section} · "),
                f"Incorrect paper link at line {line}")
        link = re.search(r"\[" + re.escape(name) + r"\]\(\.\./(FlagAreas/[\w/]+\.lean)#L(\d+)\)", rows[i])
        require(link, f"Missing review link for {name}")
        path, pos = link.groups()
        source_lines = Path(path).read_text().splitlines()
        require(1 <= int(pos) <= len(source_lines), f"Invalid line for {name} in {path}")
        decl = source_lines[int(pos) - 1]
        require(decl.startswith("theorem " + name.split(".", 1)[1] + " ") or
                decl.startswith("theorem " + name.rsplit(".", 1)[1] + " "),
                f"Stale Lean link for {name} in {path} at line {pos}")
        end = heads[i+1].start() if i+1 < len(heads) else len(output)
        block = output[heads[i].start():end].rstrip()
        sheet.extend([f"## {section} · {title}", "",
                      f"[TeX line {line}]({paper}) · [{name}](../{path}#L{pos})", "",
                      "```lean", block, "```", ""])
    return "\n".join(sheet)


def supplement(output):
    """Render the supporting statements, grouped by the relevant passage."""
    require(hashlib.sha256(TEX.read_bytes()).hexdigest() == DIGEST,
            f"Review the changed {TEX} before updating the supplement.")
    source = Path("checks/Appendix.lean").read_text()
    groups = list(re.finditer(r"^-- (§[\d.]+), lines (\d+)–(\d+)\. (.+)$", source, re.M))
    ranges = [(int(g[2]), int(g[3])) for g in groups]
    require(ranges == [(777, 792), (829, 842), (907, 921), (1120, 1129),
                       (1144, 1148), (1202, 1211), (1213, 1235)],
            "Unexpected supporting passages in checks/Appendix.lean.")
    names = re.findall(r"^#check (.+)$", source, re.M)
    locations = re.compile(r"^SOURCE ([\w.]+) (FlagAreas/[\w/]+\.lean) ([1-9]\d*)\n", re.M)
    links = locations.findall(output)
    require(names == [name for name, _, _ in links],
            "Supporting source locations are missing or out of order.")
    output = locations.sub("", output)
    heads = list(re.finditer(r"^FlagAreas\.([\w.]+?)(?=\.\{| )", output, re.M))
    require(len(names) == len(set(names)) == 25 and
            names == [h[1] for h in heads] and heads[0].start() == 0,
            "Expected the 25 supporting results in order.")
    audit = set(re.findall(r"^#print axioms FlagAreas\.(.+)$", Path("Audit.lean").read_text(), re.M))
    require(set(names) <= audit, f"Missing supporting axiom checks for {set(names) - audit}")
    sheet = ["# Supporting statements", "",
             "Generated from [Appendix.lean](../checks/Appendix.lean). "
             "See also the [numbered statements](STATEMENTS.md) and [comparison notes](REMAINING.md).",
             "", "The common realization combines several sections of the paper. "
             "The last two groups cover the prose following the final lemma.", ""]
    start = 0
    for i, g in enumerate(groups):
        end = groups[i+1].start() if i+1 < len(groups) else len(source)
        count = len(re.findall(r"^#check ", source[g.end():end], re.M))
        require(count > 0, f"Empty group for {g[4]}")
        stop = start + count
        block_end = heads[stop].start() if stop < len(heads) else len(output)
        references = " · ".join(f"[{name}](../{path}#L{pos})"
                                 for name, path, pos in links[start:stop])
        sheet.extend([f"## {g[1]} · {g[4]}", "",
                      f"[TeX lines {g[2]}–{g[3]}](../{TEX}#L{g[2]}-L{g[3]})",
                      "", references, "", "~~~lean", output[heads[start].start():block_end].rstrip(), "~~~", ""])
        start = stop
    require(start == len(names), "A supporting statement is outside its group.")
    return "\n".join(sheet)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--appendix", action="store_true", help="Read Lean output for checks/Appendix.lean")
    args = parser.parse_args()
    sheet = Path("docs/SUPPLEMENT.md") if args.appendix else SHEET
    result = (supplement if args.appendix else render)(sys.stdin.read())
    if args.write:
        sheet.write_text(result)
    else:
        require(sheet.read_text() == result,
                f"Stale {sheet}. Review the changes, then regenerate with --write.")
    print("Verified 25 supporting statements and named audit entries." if args.appendix else
          "Verified 13 manuscript anchors, Lean links, printed statements and named audit entries.")
