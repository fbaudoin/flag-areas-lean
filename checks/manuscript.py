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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = render(sys.stdin.read())
    if args.write:
        SHEET.write_text(result)
    else:
        require(SHEET.read_text() == result,
                f"Stale {SHEET}. Review the changes, then regenerate with --write.")
    print("Verified 13 manuscript anchors, Lean links, printed statements and named audit entries.")
