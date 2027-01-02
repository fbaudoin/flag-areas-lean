#!/usr/bin/env bash
set -euo pipefail

lake exe cache get \
  Mathlib.Geometry.Manifold.Algebra.LieGroup Mathlib.Geometry.Manifold.Instances.Sphere Mathlib.Topology.TietzeExtension \
  Mathlib.MeasureTheory.Measure.Hausdorff Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff \
  Mathlib.Geometry.Manifold.Riemannian.Basic Mathlib.Geometry.Manifold.ContMDiffMFDeriv \
  Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff Mathlib.Geometry.Manifold.ContMDiff.Basic Mathlib.Geometry.Manifold.PartitionOfUnity \
  Mathlib.LinearAlgebra.Complex.FiniteDimensional Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace \
  Mathlib.MeasureTheory.Constructions.HaarToSphere Mathlib.MeasureTheory.Integral.Gamma \
  Mathlib.Analysis.Complex.Circle Mathlib.Analysis.Fourier.AddCircleMulti Mathlib.Analysis.Normed.Group.Tannery \
  Mathlib.Analysis.RCLike.Extend \
  Mathlib.Analysis.SpecialFunctions.Log.NegMulLog Mathlib.Analysis.SpecialFunctions.Bernstein \
  Mathlib.MeasureTheory.Measure.Portmanteau Mathlib.Probability.ConditionalProbability Mathlib.Probability.Distributions.Beta \
  Mathlib.Probability.Distributions.Gaussian.CharFun Mathlib.Probability.Distributions.Gaussian.Multivariate Mathlib.Probability.Kernel.CondDistrib \
  Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion \
  Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap \
  Mathlib.Probability.BrownianMotion.Basic Mathlib.Probability.Independence.Integration \
  Mathlib.MeasureTheory.Constructions.KolmogorovExtension Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap \
  Mathlib.MeasureTheory.Function.FactorsThrough Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut \
  Mathlib.Algebra.Order.Floor.Semifield \
  Mathlib.MeasureTheory.Measure.Prokhorov Mathlib.MeasureTheory.Measure.LevyProkhorovMetric \
  Mathlib.Algebra.Order.BigOperators.Expect \
  Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic \
  Mathlib.MeasureTheory.Measure.Haar.Basic Mathlib.MeasureTheory.Measure.Haar.Unique Mathlib.MeasureTheory.Constructions.Polish.Basic Mathlib.MeasureTheory.Group.Integral \
  Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable \
  Mathlib.Analysis.Calculus.FDeriv.Symmetric \
  Mathlib.Analysis.Calculus.Deriv.CompMul Mathlib.Analysis.Calculus.Deriv.Shift Mathlib.Analysis.Normed.Algebra.MatrixExponential Mathlib.MeasureTheory.Function.ConvergenceInDistribution \
  Mathlib.Probability.Martingale.Basic Mathlib.Probability.Process.LocalProperty Mathlib.Analysis.Calculus.ParametricIntegral \
  Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
  Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.ExpDeriv \
  Mathlib.Probability.Distributions.Cauchy Mathlib.Analysis.Fourier.Inversion \
  Mathlib.Analysis.SpecialFunctions.ImproperIntegrals \
  Mathlib.Analysis.SpecialFunctions.Pow.Continuity \
  Mathlib.MeasureTheory.Measure.LevyConvergence \
  Mathlib.Analysis.InnerProductSpace.PiL2 \
  Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension Mathlib.Analysis.CStarAlgebra.Matrix \
  Mathlib.Analysis.Complex.CoveringMap Mathlib.Topology.Homotopy.Lifting \
  Mathlib.Analysis.Convex.Contractible \
  Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv Mathlib.Analysis.Matrix.Normed \
  Mathlib.Analysis.SpecialFunctions.Exponential Mathlib.Analysis.Calculus.Deriv.Prod \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Algebra.BigOperators.Field \
  Mathlib.MeasureTheory.Integral.Bochner.Basic Mathlib.Analysis.Complex.Basic
lake build
lake env lean Tests.lean
lake env lean checks/Appendix.lean | tee >(cat >&2) | python3 checks/manuscript.py --appendix
lake env lean Manuscript.lean | tee >(cat >&2) | python3 checks/manuscript.py
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
if grep -Fq 'sorryAx' <<< "$audit"; then
  echo 'An audited result uses sorryAx.' >&2
  exit 1
fi
lake env lean checks/FullInventory.lean
lake env lean --run checks/ReplayFlag.lean
