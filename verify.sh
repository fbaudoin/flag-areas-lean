#!/usr/bin/env bash
set -euo pipefail

lake exe cache get \
  Mathlib.Analysis.SpecialFunctions.Pow.Continuity \
  Mathlib.MeasureTheory.Measure.LevyConvergence \
  Mathlib.Analysis.InnerProductSpace.PiL2 \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring \
  Mathlib.Algebra.BigOperators.Field \
  Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Analysis.Complex.Basic
lake build
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
if grep -Fq 'sorryAx' <<< "$audit"; then
  echo 'An audited result uses sorryAx.' >&2
  exit 1
fi
