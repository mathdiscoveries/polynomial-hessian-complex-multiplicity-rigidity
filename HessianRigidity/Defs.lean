/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Nonreal root multiplicity, endpoint rigidity, and clustering under the Laguerre inequality

Core definitions for the degree-`n` Laguerre inequality `D_P = (n - 1)(P')^2 - n P P'' ≥ 0`,
the degree-`n` homogenization and its Hessian determinant, real increasing affine normalization,
the Arnold binary form `(X^2 + Y^2)^s Re((X + i Y)^m)`, and the pseudohyperbolic distance on the
upper half-plane.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

open scoped Polynomial

noncomputable section

namespace HessianRigidity

/-- The degree-`n` Laguerre differential polynomial
`D_P = (n - 1) (P')^2 - n P P''` with `n = P.natDegree`. -/
def laguerrePoly (P : ℝ[X]) : ℝ[X] :=
  Polynomial.C ((P.natDegree : ℝ) - 1) * Polynomial.derivative P ^ 2 -
    Polynomial.C (P.natDegree : ℝ) * P * Polynomial.derivative (Polynomial.derivative P)

/-- Homogeneous coefficient sum through degree `n`. For `P.natDegree ≤ n` this is the degree-`n`
homogenization, equal to `Y^n P(X / Y)` when `Y ≠ 0` and to `P.coeff n * X^n` when `Y = 0`. -/
def homogEval (n : ℕ) (P : ℝ[X]) (X Y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), P.coeff k * X ^ k * Y ^ (n - k)

/-- The Hessian determinant `F_XX * F_YY - F_XY^2` of a two-variable real function `F`,
defined via iterated one-variable derivatives `deriv`. -/
def hessianDet (F : ℝ → ℝ → ℝ) (X Y : ℝ) : ℝ :=
  deriv (fun u => deriv (fun v => F v Y) u) X *
      deriv (fun u => deriv (fun v => F X v) u) Y -
    (deriv (fun u => deriv (fun v => F v u) X) Y) ^ 2

/-- Substitution `x ↦ Re a + (Im a) x` in `P`. For `0 < a.im` it is increasing and its inverse
sends the root coordinate `a` to `i`. -/
def affineNormalize (P : ℝ[X]) (a : ℂ) : ℝ[X] :=
  P.comp (Polynomial.C a.re + Polynomial.C a.im * Polynomial.X)

/-- The Arnold binary form `(X^2 + Y^2)^s Re((X + i Y)^m)`. -/
def arnoldForm (s m : ℕ) (X Y : ℝ) : ℝ :=
  (X ^ 2 + Y ^ 2) ^ s * (((X : ℂ) + (Y : ℂ) * Complex.I) ^ m).re

/-- The pseudohyperbolic distance `|(z - a) / (z - conj a)|` on the upper half-plane. -/
def pseudohypDist (z a : ℂ) : ℝ :=
  ‖(z - a) / (z - starRingEnd ℂ a)‖

end HessianRigidity

end
