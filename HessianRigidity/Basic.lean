/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HessianRigidity.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Proofs of nonreal root multiplicity, endpoint rigidity, and clustering under the Laguerre inequality

All 8 compared theorems are proved unconditionally in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, standard axioms only):

1. `laguerre_nonneg_iff_hessianDet_nonpos`: equivalence of `D_P ≥ 0` on `ℝ` and nonpositive
   Hessian determinant of the degree-`n` homogenization on `ℝ²`.
2. `cluster_bound`: for `P` of degree `n ≥ 2` with `D_P ≥ 0` on `ℝ`, pseudohyperbolic clustering
   bound `n ≤ (n - 2|S|)^2 + 8 ∑_{z ∈ S} ρ(z, a) / (1 - ρ(z, a))^2`.
3. `multiplicity_bound`: for `P` of degree `n ≥ 2` with `D_P ≥ 0` on `ℝ`, universal complex root
   multiplicity bound `n ≤ (n - 2 s)^2`.
4. `endpoint_rigidity`: complete rigidity at `n = (n - 2 s)^2` forcing the rotated Arnold form
   `c (X^2 + Y^2)^s Re((X + i Y)^m)`.
5. `exists_far_root`: under `cluster_bound` hypotheses and `(n - 2|S|)^2 < n`, explicit separation
   radius lower bound `2 δ / (1 + 2 δ + √(1 + 4 δ))`.
6. `exists_posCoeff_nonneg_iff`: sharp positive-coefficient existence iff `n ≤ (n - 2 s)^2`.
7. `strict_multiplicity_bound`: strict `D_P > 0` forces `n < (n - 2 s)^2`.
8. `exists_posCoeff_strict_iff`: sharp strict positive-coefficient existence iff `n < (n - 2 s)^2`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Polynomial

noncomputable section

namespace HessianRigidity

/-! ### Section 1: Homogenization and 2D Hessian determinant -/

private lemma homogEval_eq_pow_mul_eval {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n)
    (X : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    homogEval n P X Y = Y ^ n * P.eval (X / Y) := by
  unfold homogEval
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : Y ^ n = Y ^ (n - k) * Y ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow]
  have hYk : Y ^ k ≠ 0 := pow_ne_zero k hY
  field_simp [hYk]

private lemma homogEval_one {n : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ n) (X : ℝ) :
    homogEval n P X 1 = P.eval X := by
  simpa using homogEval_eq_pow_mul_eval hP X one_ne_zero

private lemma homogEval_scale (n : ℕ) (P : ℝ[X]) (r X Y : ℝ) :
    homogEval n P (r * X) (r * Y) = r ^ n * homogEval n P X Y := by
  unfold homogEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  have hpow : r ^ n = r ^ k * r ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hpow]
  ring

private lemma continuous_homogEval_Y (n : ℕ) (P : ℝ[X]) (X : ℝ) :
    Continuous (fun Y : ℝ => homogEval n P X Y) := by
  unfold homogEval
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_pow (n - k))

private lemma homogEval_mul_poly {a b : ℕ} {A B : ℝ[X]}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) (X Y : ℝ) :
    homogEval (a + b) (A * B) X Y = homogEval a A X Y * homogEval b B X Y := by
  have hAB : (A * B).natDegree ≤ a + b :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hA hB)
  have hne : ∀ y : ℝ, y ≠ 0 →
      homogEval (a + b) (A * B) X y = homogEval a A X y * homogEval b B X y := by
    intro y hy
    rw [homogEval_eq_pow_mul_eval hAB X hy, homogEval_eq_pow_mul_eval hA X hy,
      homogEval_eq_pow_mul_eval hB X hy, Polynomial.eval_mul, pow_add]
    ring
  by_cases hY : Y = 0
  · subst hY
    have hc1 : Continuous (fun y : ℝ => homogEval (a + b) (A * B) X y) :=
      continuous_homogEval_Y (a + b) (A * B) X
    have hc2 : Continuous (fun y : ℝ => homogEval a A X y * homogEval b B X y) :=
      (continuous_homogEval_Y a A X).mul (continuous_homogEval_Y b B X)
    have ht1 : Tendsto (fun k : ℕ => homogEval (a + b) (A * B) X (1 / ((k : ℝ) + 1)))
        atTop (𝓝 (homogEval (a + b) (A * B) X 0)) :=
      (hc1.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have ht2 : Tendsto (fun k : ℕ => homogEval a A X (1 / ((k : ℝ) + 1)) *
        homogEval b B X (1 / ((k : ℝ) + 1)))
        atTop (𝓝 (homogEval a A X 0 * homogEval b B X 0)) :=
      (hc2.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : (fun k : ℕ => homogEval (a + b) (A * B) X (1 / ((k : ℝ) + 1))) =
        (fun k : ℕ => homogEval a A X (1 / ((k : ℝ) + 1)) *
          homogEval b B X (1 / ((k : ℝ) + 1))) := by
      ext k
      exact hne _ (by positivity)
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  · exact hne Y hY

private lemma hasDerivAt_homogEval_X (n : ℕ) (P : ℝ[X]) (X Y : ℝ) :
    HasDerivAt (fun u => homogEval n P u Y)
      (∑ k ∈ Finset.range (n + 1), P.coeff k * ((k : ℝ) * X ^ (k - 1)) * Y ^ (n - k)) X := by
  unfold homogEval
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun u : ℝ => P.coeff k * u ^ k)
      (P.coeff k * ((k : ℝ) * X ^ (k - 1))) X := by
    simpa [mul_one] using ((hasDerivAt_pow k X).const_mul (P.coeff k))
  simpa using h1.mul_const (Y ^ (n - k))

private lemma hasDerivAt_homogEval_XX (n : ℕ) (P : ℝ[X]) (X Y : ℝ) :
    HasDerivAt (fun u => deriv (fun v => homogEval n P v Y) u)
      (∑ k ∈ Finset.range (n + 1),
        P.coeff k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * X ^ (k - 1 - 1))) * Y ^ (n - k)) X := by
  have heq : (fun u => deriv (fun v => homogEval n P v Y) u) =
      (fun u => ∑ k ∈ Finset.range (n + 1),
        P.coeff k * ((k : ℝ) * u ^ (k - 1)) * Y ^ (n - k)) := by
    ext u
    exact (hasDerivAt_homogEval_X n P u Y).deriv
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun u : ℝ => P.coeff k * ((k : ℝ) * u ^ (k - 1)))
      (P.coeff k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * X ^ (k - 1 - 1)))) X := by
    simpa [mul_one] using (((hasDerivAt_pow (k - 1) X).const_mul (k : ℝ)).const_mul (P.coeff k))
  simpa using h1.mul_const (Y ^ (n - k))

private lemma hasDerivAt_homogEval_Y (n : ℕ) (P : ℝ[X]) (X Y : ℝ) :
    HasDerivAt (fun u => homogEval n P X u)
      (∑ k ∈ Finset.range (n + 1),
        P.coeff k * X ^ k * (((n - k : ℕ) : ℝ) * Y ^ (n - k - 1))) Y := by
  unfold homogEval
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa [mul_one] using ((hasDerivAt_pow (n - k) Y).const_mul (P.coeff k * X ^ k))

private lemma hasDerivAt_homogEval_YY (n : ℕ) (P : ℝ[X]) (X Y : ℝ) :
    HasDerivAt (fun u => deriv (fun v => homogEval n P X v) u)
      (∑ k ∈ Finset.range (n + 1),
        P.coeff k * X ^ k *
          (((n - k : ℕ) : ℝ) * (((n - k - 1 : ℕ) : ℝ) * Y ^ (n - k - 1 - 1)))) Y := by
  have heq : (fun u => deriv (fun v => homogEval n P X v) u) =
      (fun u => ∑ k ∈ Finset.range (n + 1),
        P.coeff k * X ^ k * (((n - k : ℕ) : ℝ) * u ^ (n - k - 1))) := by
    ext u
    exact (hasDerivAt_homogEval_Y n P X u).deriv
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa [mul_one] using
    (((hasDerivAt_pow (n - k - 1) Y).const_mul ((n - k : ℕ) : ℝ)).const_mul (P.coeff k * X ^ k))

private lemma hasDerivAt_homogEval_XY (n : ℕ) (P : ℝ[X]) (X Y : ℝ) :
    HasDerivAt (fun u => deriv (fun v => homogEval n P v u) X)
      (∑ k ∈ Finset.range (n + 1),
        P.coeff k * ((k : ℝ) * X ^ (k - 1)) * (((n - k : ℕ) : ℝ) * Y ^ (n - k - 1))) Y := by
  have heq : (fun u => deriv (fun v => homogEval n P v u) X) =
      (fun u => ∑ k ∈ Finset.range (n + 1),
        P.coeff k * ((k : ℝ) * X ^ (k - 1)) * u ^ (n - k)) := by
    ext u
    exact (hasDerivAt_homogEval_X n P X u).deriv
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa [mul_one] using
    ((hasDerivAt_pow (n - k) Y).const_mul (P.coeff k * ((k : ℝ) * X ^ (k - 1))))

private lemma continuous_hessianDet_homogEval_Y (n : ℕ) (P : ℝ[X]) (X : ℝ) :
    Continuous (fun Y : ℝ => hessianDet (homogEval n P) X Y) := by
  have hfun : (fun Y : ℝ => hessianDet (homogEval n P) X Y) =
      fun Y : ℝ =>
        (∑ k ∈ Finset.range (n + 1),
          P.coeff k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * X ^ (k - 1 - 1))) * Y ^ (n - k)) *
        (∑ k ∈ Finset.range (n + 1),
          P.coeff k * X ^ k *
            (((n - k : ℕ) : ℝ) * (((n - k - 1 : ℕ) : ℝ) * Y ^ (n - k - 1 - 1)))) -
        (∑ k ∈ Finset.range (n + 1),
          P.coeff k * ((k : ℝ) * X ^ (k - 1)) * (((n - k : ℕ) : ℝ) * Y ^ (n - k - 1))) ^ 2 := by
    ext Y
    unfold hessianDet
    rw [(hasDerivAt_homogEval_XX n P X Y).deriv, (hasDerivAt_homogEval_YY n P X Y).deriv,
      (hasDerivAt_homogEval_XY n P X Y).deriv]
  rw [hfun]
  refine Continuous.sub (Continuous.mul ?_ ?_) (Continuous.pow ?_ 2)
  · exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow (n - k))
  · exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_const.mul (continuous_const.mul (continuous_pow _)))
  · exact continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_const.mul (continuous_pow _))

private lemma hasDerivAt_const_div {X Y : ℝ} (hY : Y ≠ 0) :
    HasDerivAt (fun v : ℝ => X / v) (-X / Y ^ 2) Y := by
  have h := (hasDerivAt_const Y X).fun_div (hasDerivAt_id Y) hY
  simpa [zero_mul, zero_sub, mul_one] using h

private lemma deriv_homogEval_X_of_ne_zero {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n) (hn : 1 ≤ n)
    (X : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    deriv (fun v => homogEval n P v Y) X = Y ^ (n - 1) * (derivative P).eval (X / Y) := by
  have hfun : (fun v => homogEval n P v Y) = (fun v => Y ^ n * P.eval (v / Y)) := by
    ext v; exact homogEval_eq_pow_mul_eval hP v hY
  rw [hfun]
  have hd1 : HasDerivAt (fun v : ℝ => v / Y) (1 / Y) X :=
    (hasDerivAt_id X).div_const Y
  have hd2 : HasDerivAt (fun v : ℝ => P.eval (v / Y))
      ((derivative P).eval (X / Y) * (1 / Y)) X := by
    have h := (P.hasDerivAt (X / Y)).comp X hd1
    exact h
  have hd3 := hd2.const_mul (Y ^ n)
  rw [hd3.deriv]
  have hpow : Y ^ n = Y ^ (n - 1) * Y := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp [hY]

private lemma hessianDet_homogEval_of_ne_zero {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    (X : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    hessianDet (homogEval P.natDegree P) X Y =
      -((P.natDegree : ℝ) - 1) * (Y ^ (P.natDegree - 2)) ^ 2 *
        (laguerrePoly P).eval (X / Y) := by
  set n := P.natDegree
  have hn1 : 1 ≤ n := by omega
  have hP : P.natDegree ≤ n := le_rfl
  have hP' : (derivative P).natDegree ≤ n := (natDegree_derivative_le P).trans (Nat.sub_le _ _)
  have hne_ev : ∀ᶠ v in 𝓝 Y, v ≠ 0 := isOpen_ne.mem_nhds hY
  have hXX : deriv (fun u => deriv (fun v => homogEval n P v Y) u) X =
      Y ^ (n - 2) * (derivative (derivative P)).eval (X / Y) := by
    have hfun : (fun u => deriv (fun v => homogEval n P v Y) u) =
        (fun u => Y ^ (n - 1) * (derivative P).eval (u / Y)) := by
      ext u; exact deriv_homogEval_X_of_ne_zero hP hn1 u hY
    rw [hfun]
    have hd1 : HasDerivAt (fun u : ℝ => u / Y) (1 / Y) X := (hasDerivAt_id X).div_const Y
    have hd2 : HasDerivAt (fun u : ℝ => (derivative P).eval (u / Y))
        ((derivative (derivative P)).eval (X / Y) * (1 / Y)) X := by
      have h := ((derivative P).hasDerivAt (X / Y)).comp X hd1
      exact h
    rw [(hd2.const_mul (Y ^ (n - 1))).deriv]
    have hpow : Y ^ (n - 1) = Y ^ (n - 2) * Y := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp [hY]
  have hXY : deriv (fun u => deriv (fun v => homogEval n P v u) X) Y =
      Y ^ (n - 2) * (((n : ℝ) - 1) * (derivative P).eval (X / Y) -
        (X / Y) * (derivative (derivative P)).eval (X / Y)) := by
    have hev : (fun u => deriv (fun v => homogEval n P v u) X) =ᶠ[𝓝 Y]
        (fun u => u ^ (n - 1) * (derivative P).eval (X / u)) :=
      hne_ev.mono fun u hu => deriv_homogEval_X_of_ne_zero hP hn1 X hu
    have hd1 : HasDerivAt (fun u : ℝ => u ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * Y ^ (n - 1 - 1)) Y := hasDerivAt_pow (n - 1) Y
    have hd2 : HasDerivAt (fun u : ℝ => (derivative P).eval (X / u))
        ((derivative (derivative P)).eval (X / Y) * (-X / Y ^ 2)) Y :=
      ((derivative P).hasDerivAt (X / Y)).comp Y (hasDerivAt_const_div hY)
    have hd3 := (hd1.mul hd2).congr_of_eventuallyEq hev
    rw [hd3.deriv]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hsub : n - 1 - 1 = n - 2 := by omega
    have hpow : Y ^ (n - 1) = Y ^ (n - 2) * Y := by
      rw [← pow_succ]; congr 1; omega
    rw [hcast, hsub, hpow]
    field_simp [hY]
    ring
  have hY_fn : ∀ u : ℝ, u ≠ 0 →
      deriv (fun v => homogEval n P X v) u =
        u ^ (n - 1) * ((n : ℝ) * P.eval (X / u) - (X / u) * (derivative P).eval (X / u)) := by
    intro u hu
    have hev : (fun v => homogEval n P X v) =ᶠ[𝓝 u] (fun v => v ^ n * P.eval (X / v)) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hu) fun v hv => homogEval_eq_pow_mul_eval hP X hv
    have hd1 : HasDerivAt (fun v : ℝ => v ^ n) ((n : ℝ) * u ^ (n - 1)) u := hasDerivAt_pow n u
    have hd2 : HasDerivAt (fun v : ℝ => P.eval (X / v))
        ((derivative P).eval (X / u) * (-X / u ^ 2)) u :=
      (P.hasDerivAt (X / u)).comp u (hasDerivAt_const_div hu)
    have hd3 := (hd1.mul hd2).congr_of_eventuallyEq hev
    rw [hd3.deriv]
    have hpow : u ^ n = u ^ (n - 1) * u := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    rw [hpow]
    field_simp [hu]
    ring
  have hYY : deriv (fun u => deriv (fun v => homogEval n P X v) u) Y =
      Y ^ (n - 2) * ((n : ℝ) * ((n : ℝ) - 1) * P.eval (X / Y) -
        2 * ((n : ℝ) - 1) * (X / Y) * (derivative P).eval (X / Y) +
        (X / Y) ^ 2 * (derivative (derivative P)).eval (X / Y)) := by
    have hev : (fun u => deriv (fun v => homogEval n P X v) u) =ᶠ[𝓝 Y]
        (fun u => u ^ (n - 1) *
          ((n : ℝ) * P.eval (X / u) - (X / u) * (derivative P).eval (X / u))) :=
      hne_ev.mono fun u hu => hY_fn u hu
    have hd1 : HasDerivAt (fun u : ℝ => u ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * Y ^ (n - 1 - 1)) Y := hasDerivAt_pow (n - 1) Y
    have hd_div : HasDerivAt (fun u : ℝ => X / u) (-X / Y ^ 2) Y := hasDerivAt_const_div hY
    have hd_P : HasDerivAt (fun u : ℝ => P.eval (X / u))
        ((derivative P).eval (X / Y) * (-X / Y ^ 2)) Y :=
      (P.hasDerivAt (X / Y)).comp Y hd_div
    have hd_P' : HasDerivAt (fun u : ℝ => (derivative P).eval (X / u))
        ((derivative (derivative P)).eval (X / Y) * (-X / Y ^ 2)) Y :=
      ((derivative P).hasDerivAt (X / Y)).comp Y hd_div
    have hd2 : HasDerivAt
        (fun u : ℝ => (n : ℝ) * P.eval (X / u) - (X / u) * (derivative P).eval (X / u))
        ((n : ℝ) * ((derivative P).eval (X / Y) * (-X / Y ^ 2)) -
          ((-X / Y ^ 2) * (derivative P).eval (X / Y) +
            (X / Y) * ((derivative (derivative P)).eval (X / Y) * (-X / Y ^ 2)))) Y :=
      (hd_P.const_mul (n : ℝ)).sub (hd_div.mul hd_P')
    have hd3 := (hd1.mul hd2).congr_of_eventuallyEq hev
    rw [hd3.deriv]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hsub : n - 1 - 1 = n - 2 := by omega
    have hpow : Y ^ (n - 1) = Y ^ (n - 2) * Y := by
      rw [← pow_succ]; congr 1; omega
    rw [hcast, hsub, hpow]
    field_simp [hY]
    ring
  unfold hessianDet
  rw [hXX, hYY, hXY]
  unfold laguerrePoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  ring

/-- C1: For a real polynomial of degree `n ≥ 2`, the degree-`n` Laguerre inequality `D_P ≥ 0` on
`ℝ` holds if and only if the Hessian determinant of its homogenization is nonpositive everywhere
on `ℝ²`. -/
theorem laguerre_nonneg_iff_hessianDet_nonpos {P : ℝ[X]} (hn : 2 ≤ P.natDegree) :
    (∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x) ↔
      ∀ X Y : ℝ, hessianDet (homogEval P.natDegree P) X Y ≤ 0 := by
  have hn1 : (0 : ℝ) < (P.natDegree : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · intro hD X Y
    have hne : ∀ y : ℝ, y ≠ 0 → hessianDet (homogEval P.natDegree P) X y ≤ 0 := by
      intro y hy
      rw [hessianDet_homogEval_of_ne_zero hn X hy]
      have hsq : 0 ≤ (y ^ (P.natDegree - 2)) ^ 2 := sq_nonneg _
      have hDx : 0 ≤ (laguerrePoly P).eval (X / y) := hD (X / y)
      rw [neg_mul, neg_mul, neg_nonpos]
      exact mul_nonneg (mul_nonneg hn1.le hsq) hDx
    by_cases hY : Y = 0
    · subst hY
      have hc := continuous_hessianDet_homogEval_Y P.natDegree P X
      have ht : Tendsto (fun k : ℕ => hessianDet (homogEval P.natDegree P) X (1 / ((k : ℝ) + 1)))
          atTop (𝓝 (hessianDet (homogEval P.natDegree P) X 0)) :=
        (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto ht (Eventually.of_forall fun k => hne _ (by positivity))
    · exact hne Y hY
  · intro hH x
    have h := hH x 1
    rw [hessianDet_homogEval_of_ne_zero hn x one_ne_zero] at h
    simp only [one_pow, mul_one, div_one] at h
    nlinarith

/-! ### Section 2: Polar form and 1D polar Laguerre identity -/

private def polarForm (n : ℕ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  homogEval n P (Real.cos θ) (Real.sin θ)

private def polarForm' (n : ℕ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    P.coeff k *
      (((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) * Real.sin θ ^ (n - k) +
        Real.cos θ ^ k * (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ))

private def polarForm'' (n : ℕ) (P : ℝ[X]) (θ : ℝ) : ℝ :=
  deriv (polarForm' n P) θ

private lemma hasDerivAt_polarForm (n : ℕ) (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (polarForm n P) (polarForm' n P θ) θ := by
  unfold polarForm homogEval polarForm'
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hc : HasDerivAt (fun u => Real.cos u ^ k)
      ((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).pow k
  have hs : HasDerivAt (fun u => Real.sin u ^ (n - k))
      (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).pow (n - k)
  simpa [mul_assoc] using (hc.mul hs).const_mul (P.coeff k)

private lemma differentiable_polarForm' (n : ℕ) (P : ℝ[X]) :
    Differentiable ℝ (polarForm' n P) := by
  unfold polarForm'
  refine Differentiable.fun_sum fun k _ => ?_
  have hc : Differentiable ℝ Real.cos := Real.differentiable_cos
  have hs : Differentiable ℝ Real.sin := Real.differentiable_sin
  refine Differentiable.const_mul ?_ (P.coeff k)
  exact (((hc.pow _).const_mul _).mul hs.neg |>.mul (hs.pow _)).add
    ((hc.pow _).mul (((hs.pow _).const_mul _).mul hc))

private lemma hasDerivAt_polarForm' (n : ℕ) (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (polarForm' n P) (polarForm'' n P θ) θ :=
  (differentiable_polarForm' n P θ).hasDerivAt

private lemma continuous_polarForm'' (n : ℕ) (P : ℝ[X]) :
    Continuous (polarForm'' n P) := by
  have hex : ∀ θ, HasDerivAt (polarForm' n P)
      (∑ k ∈ Finset.range (n + 1),
        P.coeff k *
          (((((k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.cos θ ^ (k - 1 - 1) * (-Real.sin θ))) *
              (-Real.sin θ) +
            ((k : ℝ) * Real.cos θ ^ (k - 1)) * (-Real.cos θ)) * Real.sin θ ^ (n - k) +
            ((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) *
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ)) +
          (((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) *
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ) +
            Real.cos θ ^ k *
              ((((n - k : ℕ) : ℝ) *
                  (((n - k - 1 : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1 - 1) * Real.cos θ)) *
                Real.cos θ +
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1)) * (-Real.sin θ))))) θ := by
    intro θ
    unfold polarForm'
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hcos := Real.hasDerivAt_cos θ
    have hsin := Real.hasDerivAt_sin θ
    have h1 := (((hcos.pow (k - 1)).const_mul (k : ℝ)).mul hsin.neg).mul (hsin.pow (n - k))
    have h2 := (hcos.pow k).mul ((((hsin.pow (n - k - 1)).const_mul ((n - k : ℕ) : ℝ)).mul hcos))
    exact (h1.add h2).const_mul (P.coeff k)
  have heq : polarForm'' n P = fun θ =>
      ∑ k ∈ Finset.range (n + 1),
        P.coeff k *
          (((((k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.cos θ ^ (k - 1 - 1) * (-Real.sin θ))) *
              (-Real.sin θ) +
            ((k : ℝ) * Real.cos θ ^ (k - 1)) * (-Real.cos θ)) * Real.sin θ ^ (n - k) +
            ((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) *
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ)) +
          (((k : ℝ) * Real.cos θ ^ (k - 1) * (-Real.sin θ)) *
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1) * Real.cos θ) +
            Real.cos θ ^ k *
              ((((n - k : ℕ) : ℝ) *
                  (((n - k - 1 : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1 - 1) * Real.cos θ)) *
                Real.cos θ +
              (((n - k : ℕ) : ℝ) * Real.sin θ ^ (n - k - 1)) * (-Real.sin θ)))) := by
    ext θ; exact (hex θ).deriv
  rw [heq]
  have hc := Real.continuous_cos
  have hs := Real.continuous_sin
  refine continuous_finsetSum _ fun k _ => Continuous.mul continuous_const ?_
  refine Continuous.add ?_ ?_
  · refine Continuous.add ?_ ?_
    · refine Continuous.mul (Continuous.add ?_ ?_) (hs.pow _)
      · exact Continuous.mul (Continuous.mul continuous_const
          (Continuous.mul (Continuous.mul continuous_const (hc.pow _)) hs.neg)) hs.neg
      · exact Continuous.mul (Continuous.mul continuous_const (hc.pow _)) hc.neg
    · exact Continuous.mul (Continuous.mul (Continuous.mul continuous_const (hc.pow _)) hs.neg)
        (Continuous.mul (Continuous.mul continuous_const (hs.pow _)) hc)
  · refine Continuous.add ?_ ?_
    · exact Continuous.mul (Continuous.mul (Continuous.mul continuous_const (hc.pow _)) hs.neg)
        (Continuous.mul (Continuous.mul continuous_const (hs.pow _)) hc)
    · refine Continuous.mul (hc.pow _) (Continuous.add ?_ ?_)
      · exact Continuous.mul (Continuous.mul continuous_const
          (Continuous.mul (Continuous.mul continuous_const (hs.pow _)) hc)) hc
      · exact Continuous.mul (Continuous.mul continuous_const (hs.pow _)) hs.neg

private lemma hasDerivAt_cot_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    HasDerivAt (fun u => Real.cos u / Real.sin u) (-(1 + (Real.cos θ / Real.sin θ) ^ 2)) θ := by
  have hd := (Real.hasDerivAt_cos θ).fun_div (Real.hasDerivAt_sin θ) hsin
  convert hd using 1
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  field_simp [hsin]
  nlinarith

private lemma polar_laguerre_identity {P : ℝ[X]} {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (P.natDegree : ℝ) ^ 2 * polarForm P.natDegree P θ ^ 2 +
      (P.natDegree : ℝ) * polarForm P.natDegree P θ * polarForm'' P.natDegree P θ -
      ((P.natDegree : ℝ) - 1) * polarForm' P.natDegree P θ ^ 2 =
      -(Real.sin θ ^ P.natDegree * (1 + (Real.cos θ / Real.sin θ) ^ 2)) ^ 2 *
        (laguerrePoly P).eval (Real.cos θ / Real.sin θ) := by
  set n := P.natDegree
  have hP : P.natDegree ≤ n := le_rfl
  have hopen : IsOpen {u : ℝ | Real.sin u ≠ 0} := isOpen_ne.preimage Real.continuous_sin
  have hfn : ∀ u, Real.sin u ≠ 0 → polarForm n P u = Real.sin u ^ n * P.eval (Real.cos u / Real.sin u) :=
    fun u hu => homogEval_eq_pow_mul_eval hP (Real.cos u) hu
  have hderiv1 : ∀ u, Real.sin u ≠ 0 →
      polarForm' n P u = Real.sin u ^ n *
        ((n : ℝ) * (Real.cos u / Real.sin u) * P.eval (Real.cos u / Real.sin u) -
          (1 + (Real.cos u / Real.sin u) ^ 2) * (derivative P).eval (Real.cos u / Real.sin u)) := by
    intro u hu
    have hev : polarForm n P =ᶠ[𝓝 u]
        (fun v => Real.sin v ^ n * P.eval (Real.cos v / Real.sin v)) :=
      Filter.Eventually.mono (hopen.mem_nhds hu) fun v hv => hfn v hv
    have hd1 : HasDerivAt (fun v => Real.sin v ^ n)
        ((n : ℝ) * Real.sin u ^ (n - 1) * Real.cos u) u :=
      (Real.hasDerivAt_sin u).pow n
    have hd_cot := hasDerivAt_cot_of_sin_ne_zero hu
    have hd2 : HasDerivAt (fun v => P.eval (Real.cos v / Real.sin v))
        ((derivative P).eval (Real.cos u / Real.sin u) *
          (-(1 + (Real.cos u / Real.sin u) ^ 2))) u := by
      have h := (P.hasDerivAt (Real.cos u / Real.sin u)).comp u hd_cot
      exact h
    have hdu := (hd1.mul hd2).congr_of_eventuallyEq hev
    rw [(hasDerivAt_polarForm n P u).unique hdu]
    cases n with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hu]
      ring
  have hf'' : polarForm'' n P θ = Real.sin θ ^ n *
      (((n : ℝ) ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 -
          (n : ℝ) * (1 + (Real.cos θ / Real.sin θ) ^ 2)) * P.eval (Real.cos θ / Real.sin θ) -
        2 * ((n : ℝ) - 1) * (Real.cos θ / Real.sin θ) * (1 + (Real.cos θ / Real.sin θ) ^ 2) *
          (derivative P).eval (Real.cos θ / Real.sin θ) +
        (1 + (Real.cos θ / Real.sin θ) ^ 2) ^ 2 *
          (derivative (derivative P)).eval (Real.cos θ / Real.sin θ)) := by
    have hev : polarForm' n P =ᶠ[𝓝 θ] (fun u => Real.sin u ^ n *
        ((n : ℝ) * (Real.cos u / Real.sin u) * P.eval (Real.cos u / Real.sin u) -
          (1 + (Real.cos u / Real.sin u) ^ 2) *
            (derivative P).eval (Real.cos u / Real.sin u))) :=
      Filter.Eventually.mono (hopen.mem_nhds hsin) fun u hu => hderiv1 u hu
    have hd1 : HasDerivAt (fun u => Real.sin u ^ n)
        ((n : ℝ) * Real.sin θ ^ (n - 1) * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow n
    have hd_cot := hasDerivAt_cot_of_sin_ne_zero hsin
    have hd_P : HasDerivAt (fun u => P.eval (Real.cos u / Real.sin u))
        ((derivative P).eval (Real.cos θ / Real.sin θ) *
          (-(1 + (Real.cos θ / Real.sin θ) ^ 2))) θ :=
      (P.hasDerivAt _).comp θ hd_cot
    have hd_P' : HasDerivAt (fun u => (derivative P).eval (Real.cos u / Real.sin u))
        ((derivative (derivative P)).eval (Real.cos θ / Real.sin θ) *
          (-(1 + (Real.cos θ / Real.sin θ) ^ 2))) θ :=
      ((derivative P).hasDerivAt _).comp θ hd_cot
    have hd_q : HasDerivAt (fun u => 1 + (Real.cos u / Real.sin u) ^ 2)
        (2 * (Real.cos θ / Real.sin θ) * (-(1 + (Real.cos θ / Real.sin θ) ^ 2))) θ := by
      simpa [Nat.cast_ofNat, pow_one] using (hd_cot.pow 2).const_add 1
    have hd2 := ((hd_cot.const_mul (n : ℝ)).mul hd_P).sub (hd_q.mul hd_P')
    have hdu := (hd1.mul hd2).congr_of_eventuallyEq hev
    rw [(hasDerivAt_polarForm' n P θ).unique hdu]
    cases n with
    | zero =>
      simp only [Pi.sub_apply, Pi.mul_apply, Nat.cast_zero, pow_zero, zero_mul, one_mul, zero_sub]
      ring
    | succ m =>
      simp only [Pi.sub_apply, Pi.mul_apply, Nat.add_sub_cancel, pow_succ]
      field_simp [hsin]
      ring
  rw [hfn θ hsin, hderiv1 θ hsin, hf'']
  unfold laguerrePoly
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  ring

private lemma polar_laguerre_nonpos_of_laguerre_nonneg {P : ℝ[X]}
    (hD : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x) (θ : ℝ) :
    (P.natDegree : ℝ) ^ 2 * polarForm P.natDegree P θ ^ 2 +
      (P.natDegree : ℝ) * polarForm P.natDegree P θ * polarForm'' P.natDegree P θ -
      ((P.natDegree : ℝ) - 1) * polarForm' P.natDegree P θ ^ 2 ≤ 0 := by
  set n := P.natDegree
  have hne : ∀ u : ℝ, Real.sin u ≠ 0 →
      (n : ℝ) ^ 2 * polarForm n P u ^ 2 + (n : ℝ) * polarForm n P u * polarForm'' n P u -
        ((n : ℝ) - 1) * polarForm' n P u ^ 2 ≤ 0 := by
    intro u hu
    rw [polar_laguerre_identity hu]
    have hsq : 0 ≤ (Real.sin u ^ n * (1 + (Real.cos u / Real.sin u) ^ 2)) ^ 2 := sq_nonneg _
    have hDu : 0 ≤ (laguerrePoly P).eval (Real.cos u / Real.sin u) := hD _
    nlinarith
  by_cases hsin : Real.sin θ = 0
  · have hcos_ne : Real.cos θ ≠ 0 := by
      intro hc
      have := Real.cos_sq_add_sin_sq θ
      rw [hc, hsin] at this
      norm_num at this
    have hc : Continuous (fun u : ℝ =>
        (n : ℝ) ^ 2 * polarForm n P u ^ 2 + (n : ℝ) * polarForm n P u * polarForm'' n P u -
          ((n : ℝ) - 1) * polarForm' n P u ^ 2) := by
      have hf : Continuous (polarForm n P) :=
        fun_prop_of_deriv (hasDerivAt_polarForm n P)
      have hf' : Continuous (polarForm' n P) :=
        (differentiable_polarForm' n P).continuous
      have hf'' : Continuous (polarForm'' n P) := continuous_polarForm'' n P
      exact ((continuous_const.mul (hf.pow 2)).add
        ((continuous_const.mul hf).mul hf'')).sub (continuous_const.mul (hf'.pow 2))
    have ht : Tendsto (fun k : ℕ => θ + 1 / ((k : ℝ) + 1)) atTop (𝓝 θ) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [add_zero] using (tendsto_const_nhds (x := θ)).add h0
    refine le_of_tendsto ((hc.tendsto θ).comp ht) (Eventually.of_forall fun k => hne _ ?_)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : 1 / ((k : ℝ) + 1) < Real.pi := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [Real.pi_gt_three]
    rw [Real.sin_add, hsin, zero_mul, zero_add]
    exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  · exact hne θ hsin
where
  fun_prop_of_deriv {g g' : ℝ → ℝ} (h : ∀ x, HasDerivAt g (g' x) x) : Continuous g :=
    continuous_iff_continuousAt.2 fun x => (h x).continuousAt

private lemma laguerre_nonneg_of_polar_nonpos {P : ℝ[X]}
    (hpol : ∀ θ : ℝ,
      (P.natDegree : ℝ) ^ 2 * polarForm P.natDegree P θ ^ 2 +
        (P.natDegree : ℝ) * polarForm P.natDegree P θ * polarForm'' P.natDegree P θ -
        ((P.natDegree : ℝ) - 1) * polarForm' P.natDegree P θ ^ 2 ≤ 0) :
    ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x := by
  intro x
  set θ := Real.pi / 2 - Real.arctan x
  have hsin_eq : Real.sin θ = Real.cos (Real.arctan x) := Real.sin_pi_div_two_sub _
  have hcos_eq : Real.cos θ = Real.sin (Real.arctan x) := Real.cos_pi_div_two_sub _
  have hsin_pos : 0 < Real.sin θ := by rw [hsin_eq]; exact Real.cos_arctan_pos x
  have hcot : Real.cos θ / Real.sin θ = x := by
    rw [hcos_eq, hsin_eq, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have h := hpol θ
  rw [polar_laguerre_identity hsin_pos.ne', hcot] at h
  have hfac_pos : 0 < (Real.sin θ ^ P.natDegree * (1 + x ^ 2)) ^ 2 := by positivity
  nlinarith

/-! ### Section 3: Affine normalization, real quadratic factorization, and factor bound -/

private lemma affineNormalize_eval (P : ℝ[X]) (a : ℂ) (x : ℝ) :
    (affineNormalize P a).eval x = P.eval (a.re + a.im * x) := by
  unfold affineNormalize
  simp [Polynomial.eval_comp]

private lemma affineNormalize_natDegree (P : ℝ[X]) {a : ℂ} (ha : 0 < a.im) :
    (affineNormalize P a).natDegree = P.natDegree := by
  unfold affineNormalize
  have hlin : (C a.re + C a.im * X).natDegree = 1 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_C, natDegree_C_mul_X _ ha.ne']; norm_num), natDegree_C_mul_X _ ha.ne']
  rw [natDegree_comp, hlin, mul_one]

private lemma affineNormalize_laguerre_eval (P : ℝ[X]) {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    (laguerrePoly (affineNormalize P a)).eval x =
      a.im ^ 2 * (laguerrePoly P).eval (a.re + a.im * x) := by
  set Q := affineNormalize P a
  have hdeg : Q.natDegree = P.natDegree := affineNormalize_natDegree P ha
  have hQeval : Q.eval x = P.eval (a.re + a.im * x) := affineNormalize_eval P a x
  have hQ' : derivative Q = C a.im * (derivative P).comp (C a.re + C a.im * X) := by
    unfold Q affineNormalize
    rw [derivative_comp]
    simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, mul_one,
      zero_mul]
  have hQ'' : derivative (derivative Q) =
      C (a.im ^ 2) * (derivative (derivative P)).comp (C a.re + C a.im * X) := by
    rw [hQ', derivative_C_mul, derivative_comp]
    simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, mul_one,
      zero_mul]
    rw [C_pow]
    ring
  unfold laguerrePoly
  rw [hdeg, hQ'', hQ']
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hQeval]
  ring

private lemma pseudohypDist_affine_shift (z : ℂ) {a : ℂ} (ha : 0 < a.im) :
    pseudohypDist z a = pseudohypDist ((z - (a.re : ℂ)) / (a.im : ℂ)) Complex.I := by
  unfold pseudohypDist
  have him : (a.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_eq : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  have hconj : starRingEnd ℂ a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have ha1 : z - a = (z - (a.re : ℂ)) - (a.im : ℂ) * Complex.I := by
    linear_combination -ha_eq
  rw [Complex.conj_I, sub_neg_eq_add]
  congr 1
  rw [hconj, ha1]
  field_simp [him]
  ring

private lemma affineNormalize_roots_le {P : ℝ[X]} (_hP : P ≠ 0) {a : ℂ} (ha : 0 < a.im)
    {S : Multiset ℂ} (hS : S ≤ (P.map (algebraMap ℝ ℂ)).roots) :
    S.map (fun z => (z - (a.re : ℂ)) / (a.im : ℂ)) ≤
      ((affineNormalize P a).map (algebraMap ℝ ℂ)).roots := by
  have him : (a.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmap : (affineNormalize P a).map (algebraMap ℝ ℂ) =
      (P.map (algebraMap ℝ ℂ)).comp (C (a.im : ℂ) * X + C (a.re : ℂ)) := by
    unfold affineNormalize
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, Polynomial.map_X, add_comm]
    rfl
  rw [hmap]
  have hroots := Polynomial.map_roots_comp_C_mul_X_add_C
    (P.map (algebraMap ℝ ℂ)) (a.im : ℂ) (a.re : ℂ) (IsUnit.mk0 _ him)
  have hbij : Function.Injective (fun w : ℂ => (a.im : ℂ) * w + (a.re : ℂ)) := by
    intro w1 w2 h
    have : (a.im : ℂ) * w1 = (a.im : ℂ) * w2 := add_right_cancel h
    exact mul_left_cancel₀ him this
  have hinv : ∀ z : ℂ, (a.im : ℂ) * ((z - (a.re : ℂ)) / (a.im : ℂ)) + (a.re : ℂ) = z := by
    intro z; field_simp [him]; ring
  rw [Multiset.le_iff_count]
  intro w
  have h1 : Multiset.count w (S.map (fun z => (z - (a.re : ℂ)) / (a.im : ℂ))) =
      Multiset.count ((a.im : ℂ) * w + (a.re : ℂ)) S := by
    have hinj' : Function.Injective (fun z : ℂ => (z - (a.re : ℂ)) / (a.im : ℂ)) := by
      intro z1 z2 h
      have := congrArg (fun u => (a.im : ℂ) * u + (a.re : ℂ)) h
      simpa [hinv] using this
    have hhw : w = (((a.im : ℂ) * w + (a.re : ℂ)) - (a.re : ℂ)) / (a.im : ℂ) := by
      field_simp [him]; ring
    conv_lhs => rw [hhw]
    exact Multiset.count_map_eq_count' _ _ hinj' _
  have h2 : Multiset.count ((a.im : ℂ) * w + (a.re : ℂ))
      (((P.map (algebraMap ℝ ℂ)).comp (C (a.im : ℂ) * X + C (a.re : ℂ))).roots.map
        (fun x => (a.im : ℂ) * x + (a.re : ℂ))) =
      Multiset.count w
        (((P.map (algebraMap ℝ ℂ)).comp (C (a.im : ℂ) * X + C (a.re : ℂ))).roots) :=
    Multiset.count_map_eq_count' _ _ hbij _
  rw [h1, ← h2, hroots]
  exact Multiset.le_iff_count.mp hS _

private def quadPoly (w : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * w.re) * X + C (Complex.normSq w)

private lemma quadPoly_monic (w : ℂ) : (quadPoly w).Monic := by
  unfold quadPoly
  have hdeg : (C (2 * w.re) * X - C (Complex.normSq w)).degree < (X ^ 2 : ℝ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have hrew : X ^ 2 - C (2 * w.re) * X + C (Complex.normSq w) =
      X ^ 2 - (C (2 * w.re) * X - C (Complex.normSq w)) := by ring
  rw [hrew]
  exact (monic_X_pow 2).sub_of_left hdeg

private lemma quadPoly_natDegree (w : ℂ) : (quadPoly w).natDegree = 2 := by
  unfold quadPoly
  have hdeg : (-C (2 * w.re) * X + C (Complex.normSq w)).natDegree < 2 := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [neg_mul, natDegree_neg]
      have h1 : (C (2 * w.re) * X).natDegree ≤ 1 := by
        calc (C (2 * w.re) * X).natDegree
            ≤ (C (2 * w.re)).natDegree + X.natDegree := natDegree_mul_le
          _ = 0 + 1 := by rw [natDegree_C, natDegree_X]
          _ = 1 := rfl
      exact h1.trans_lt (by norm_num)
    · simp
  have hrew : X ^ 2 - C (2 * w.re) * X + C (Complex.normSq w) =
      X ^ 2 + (-C (2 * w.re) * X + C (Complex.normSq w)) := by ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt (by simpa using hdeg), natDegree_X_pow]

private lemma quadPoly_map_complex (w : ℂ) :
    (quadPoly w).map (algebraMap ℝ ℂ) = (X - C w) * (X - C (starRingEnd ℂ w)) := by
  unfold quadPoly
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  have h1 : (algebraMap ℝ ℂ) (2 * w.re) = w + starRingEnd ℂ w := by
    change ((2 * w.re : ℝ) : ℂ) = w + starRingEnd ℂ w
    apply Complex.ext
    · simp; ring
    · simp
  have h2 : (algebraMap ℝ ℂ) (Complex.normSq w) = w * starRingEnd ℂ w := by
    change ((Complex.normSq w : ℝ) : ℂ) = w * starRingEnd ℂ w
    exact (Complex.mul_conj w).symm
  rw [h1, h2, C_add, C_mul]
  ring

private lemma real_quad_factorization {Q : ℝ[X]} (hQ : Q ≠ 0)
    {W : Multiset ℂ} (hW : W ≤ (Q.map (algebraMap ℝ ℂ)).roots)
    (hUHP : ∀ w ∈ W, 0 < w.im) :
    ∃ G : ℝ[X], G ≠ 0 ∧ 2 * W.card ≤ Q.natDegree ∧ G.natDegree = Q.natDegree - 2 * W.card ∧
      Q = (W.map quadPoly).prod * G := by
  set B : ℝ[X] := (W.map quadPoly).prod
  have hB_monic : B.Monic := by
    refine Polynomial.monic_multiset_prod_of_monic W quadPoly fun w _ => quadPoly_monic w
  have hB_deg : B.natDegree = 2 * W.card := by
    have hnd : ∀ t : Multiset ℂ, ((t.map quadPoly).prod).natDegree = 2 * t.card := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have hm : ((s.map quadPoly).prod).Monic :=
          Polynomial.monic_multiset_prod_of_monic s quadPoly fun u _ => quadPoly_monic u
        rw [(quadPoly_monic w).natDegree_mul hm, quadPoly_natDegree, ih]
        ring
    exact hnd W
  have hconj_mult : ∀ z : ℂ,
      (Q.map (algebraMap ℝ ℂ)).rootMultiplicity (starRingEnd ℂ z) =
        (Q.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
    intro z
    have hfix : (Q.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = Q.map (algebraMap ℝ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
      ext r
      simp
    have h := Polynomial.eq_rootMultiplicity_map (p := Q.map (algebraMap ℝ ℂ))
      (f := starRingEnd ℂ) (RingHom.injective (starRingEnd ℂ)) z
    rw [hfix] at h
    exact h.symm
  have hW_both : W + W.map (starRingEnd ℂ) ≤ (Q.map (algebraMap ℝ ℂ)).roots := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_add, Polynomial.count_roots]
    by_cases hz : 0 < z.im
    · have hnot : z ∉ W.map (starRingEnd ℂ) := by
        intro hmem
        rcases Multiset.mem_map.mp hmem with ⟨w, hw, hwz⟩
        have h1 : 0 < w.im := hUHP w hw
        have h2 : (starRingEnd ℂ w).im = -w.im := Complex.conj_im w
        rw [hwz] at h2
        linarith
      rw [Multiset.count_eq_zero.mpr hnot, add_zero]
      have hle := Multiset.le_iff_count.mp hW z
      rwa [Polynomial.count_roots] at hle
    · have hnot : z ∉ W := fun hmem => hz (hUHP z hmem)
      rw [Multiset.count_eq_zero.mpr hnot, zero_add]
      have hinj : Function.Injective (starRingEnd ℂ) := RingHom.injective (starRingEnd ℂ)
      have hz_eq : z = starRingEnd ℂ (starRingEnd ℂ z) := (Complex.conj_conj z).symm
      conv_lhs => rw [hz_eq]
      rw [Multiset.count_map_eq_count' _ _ hinj]
      have hle := Multiset.le_iff_count.mp hW (starRingEnd ℂ z)
      rwa [Polynomial.count_roots, hconj_mult] at hle
  have hB_map : B.map (algebraMap ℝ ℂ) =
      ((W + W.map (starRingEnd ℂ)).map (fun z => X - C z)).prod := by
    have haux : ∀ t : Multiset ℂ,
        ((t.map quadPoly).prod).map (algebraMap ℝ ℂ) =
          ((t + t.map (starRingEnd ℂ)).map (fun z => X - C z)).prod := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons w s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, quadPoly_map_complex, ih]
        rw [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, Multiset.map_cons,
          Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
        ring
    exact haux W
  have hdvd_C : B.map (algebraMap ℝ ℂ) ∣ Q.map (algebraMap ℝ ℂ) := by
    rw [hB_map]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hW_both)).trans
      (Polynomial.prod_multiset_X_sub_C_dvd _)
  have hdvd_R : B ∣ Q :=
    (Polynomial.map_dvd_map (algebraMap ℝ ℂ) Complex.ofReal_injective hB_monic).mp hdvd_C
  rcases hdvd_R with ⟨G, hQG⟩
  have hG_ne : G ≠ 0 := by
    intro hG0; rw [hG0, mul_zero] at hQG; exact hQ hQG
  have hdeg_eq : Q.natDegree = 2 * W.card + G.natDegree := by
    rw [hQG, natDegree_mul hB_monic.ne_zero hG_ne, hB_deg]
  exact ⟨G, hG_ne, by omega, by omega, hQG⟩

private def bFactor (w : ℂ) (θ : ℝ) : ℝ :=
  homogEval 2 (quadPoly w) (Real.cos θ) (Real.sin θ)

private lemma bFactor_eq (w : ℂ) (θ : ℝ) :
    bFactor w θ = Real.cos θ ^ 2 - 2 * w.re * Real.cos θ * Real.sin θ +
      (w.re ^ 2 + w.im ^ 2) * Real.sin θ ^ 2 := by
  unfold bFactor homogEval quadPoly
  simp [Finset.sum_range_succ, Complex.normSq_apply]
  ring

private lemma bFactor_pos {w : ℂ} (hw : 0 < w.im) (θ : ℝ) : 0 < bFactor w θ := by
  rw [bFactor_eq]
  have hrew : Real.cos θ ^ 2 - 2 * w.re * Real.cos θ * Real.sin θ +
      (w.re ^ 2 + w.im ^ 2) * Real.sin θ ^ 2 =
      (Real.cos θ - w.re * Real.sin θ) ^ 2 + (w.im * Real.sin θ) ^ 2 := by ring
  rw [hrew]
  by_cases hsin : Real.sin θ = 0
  · have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq θ; rw [hsin] at this; linarith
    rw [hsin]
    nlinarith
  · have : 0 < (w.im * Real.sin θ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hw.ne' hsin)
    nlinarith [sq_nonneg (Real.cos θ - w.re * Real.sin θ)]

private lemma bFactor_r_ratio_eq {w : ℂ} (hw : 0 < w.im) :
    let α : ℝ := (1 + (w.re ^ 2 + w.im ^ 2)) / 2
    let β : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / 2
    let γ : ℝ := -w.re
    let r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
    4 * r / (α - r) = 8 * pseudohypDist w Complex.I / (1 - pseudohypDist w Complex.I) ^ 2 := by
  set α : ℝ := (1 + (w.re ^ 2 + w.im ^ 2)) / 2
  set β : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / 2
  set γ : ℝ := -w.re
  set r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = β ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_sq_sub : α ^ 2 - r ^ 2 = w.im ^ 2 := by
    rw [hr_sq]; dsimp only [α, β, γ]; ring
  have hr_lt_α : r < α := by nlinarith only [hα_sq_sub, hw, hα_pos, hr_nonneg]
  have hαr_pos : 0 < α - r := by linarith
  set ρ := pseudohypDist w Complex.I
  have hw_plus_ne : w + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hnorm_plus_pos : 0 < ‖w + Complex.I‖ := norm_pos_iff.mpr hw_plus_ne
  have hnorm_minus_sq : ‖w - Complex.I‖ ^ 2 = 2 * (α - w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [α]; ring
  have hnorm_plus_sq : ‖w + Complex.I‖ ^ 2 = 2 * (α + w.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [α]; ring
  have h2r : 2 * r = ‖w - Complex.I‖ * ‖w + Complex.I‖ := by
    have hsq : (2 * r) ^ 2 = (‖w - Complex.I‖ * ‖w + Complex.I‖) ^ 2 := by
      rw [mul_pow, mul_pow, hnorm_minus_sq, hnorm_plus_sq]
      linear_combination -4 * hα_sq_sub
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hρ_eq : ρ = ‖w - Complex.I‖ / ‖w + Complex.I‖ := by
    unfold ρ pseudohypDist
    rw [Complex.conj_I, sub_neg_eq_add, norm_div]
  have hρ_lt_one : ρ < 1 := by
    rw [hρ_eq, div_lt_one hnorm_plus_pos]
    have hlt_sq : ‖w - Complex.I‖ ^ 2 < ‖w + Complex.I‖ ^ 2 := by
      linarith only [hnorm_minus_sq, hnorm_plus_sq, hw]
    exact lt_of_pow_lt_pow_left₀ 2 hnorm_plus_pos.le hlt_sq
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hα_expr : 4 * α = ‖w + Complex.I‖ ^ 2 * (1 + ρ ^ 2) := by
    rw [hρ_eq, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hnorm_plus_pos).ne']
    linarith only [hnorm_minus_sq, hnorm_plus_sq]
  have hr_expr : 4 * r = ‖w + Complex.I‖ ^ 2 * (2 * ρ) := by
    rw [hρ_eq]
    have hcancel : ‖w + Complex.I‖ ^ 2 * (2 * (‖w - Complex.I‖ / ‖w + Complex.I‖)) =
        2 * (‖w - Complex.I‖ * ‖w + Complex.I‖) := by
      field_simp [hnorm_plus_pos.ne']
    rw [hcancel]
    linarith only [h2r]
  have hαr_expr : 4 * (α - r) = ‖w + Complex.I‖ ^ 2 * (1 - ρ) ^ 2 := by
    linear_combination hα_expr - hr_expr
  rw [div_eq_div_iff hαr_pos.ne' (sq_pos_of_pos h1mρ_pos).ne']
  have h1 : 4 * r * (1 - ρ) ^ 2 = ‖w + Complex.I‖ ^ 2 * (2 * ρ) * (1 - ρ) ^ 2 := by rw [hr_expr]
  have h2 : 8 * ρ * (α - r) = 2 * ρ * (4 * (α - r)) := by ring
  rw [h1, h2, hαr_expr]
  ring

private lemma bFactor_logDeriv2_bound {w : ℂ} (hw : 0 < w.im) (θ : ℝ) :
    ∃ b' b'' : ℝ,
      HasDerivAt (bFactor w) b' θ ∧
      HasDerivAt (deriv (bFactor w)) b'' θ ∧
      -(8 * pseudohypDist w Complex.I / (1 - pseudohypDist w Complex.I) ^ 2) ≤
        (bFactor w θ * b'' - b' ^ 2) / bFactor w θ ^ 2 := by
  set α : ℝ := (1 + (w.re ^ 2 + w.im ^ 2)) / 2
  set β : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / 2
  set γ : ℝ := -w.re
  have hbf : bFactor w = fun u => α + β * Real.cos (2 * u) + γ * Real.sin (2 * u) := by
    ext u
    rw [bFactor_eq, show 2 * u = u + u by ring, Real.cos_add, Real.sin_add]
    have hcs : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
    dsimp only [α, β, γ]
    nlinarith
  have hd1 : ∀ u, HasDerivAt (bFactor w)
      (-2 * β * Real.sin (2 * u) + 2 * γ * Real.cos (2 * u)) u := by
    intro u
    rw [hbf]
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id u).const_mul 2
    have hcos : HasDerivAt (fun v => Real.cos (2 * v)) (-Real.sin (2 * u) * 2) u :=
      (Real.hasDerivAt_cos (2 * u)).comp u h2
    have hsin : HasDerivAt (fun v => Real.sin (2 * v)) (Real.cos (2 * u) * 2) u :=
      (Real.hasDerivAt_sin (2 * u)).comp u h2
    convert ((hasDerivAt_const u α).add (hcos.const_mul β)).add (hsin.const_mul γ) using 1
    ring
  have hd1_eq : deriv (bFactor w) =
      fun u => -2 * β * Real.sin (2 * u) + 2 * γ * Real.cos (2 * u) := by
    ext u; exact (hd1 u).deriv
  have hd2 : HasDerivAt (deriv (bFactor w))
      (-4 * (β * Real.cos (2 * θ) + γ * Real.sin (2 * θ))) θ := by
    rw [hd1_eq]
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul 2
    have hsin : HasDerivAt (fun v => Real.sin (2 * v)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h2
    have hcos : HasDerivAt (fun v => Real.cos (2 * v)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ h2
    convert (hsin.const_mul (-2 * β)).add (hcos.const_mul (2 * γ)) using 1
    ring
  refine ⟨-2 * β * Real.sin (2 * θ) + 2 * γ * Real.cos (2 * θ),
    -4 * (β * Real.cos (2 * θ) + γ * Real.sin (2 * θ)), hd1 θ, hd2, ?_⟩
  set u : ℝ := β * Real.cos (2 * θ) + γ * Real.sin (2 * θ)
  set r : ℝ := Real.sqrt (β ^ 2 + γ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = β ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_sq_sub : α ^ 2 - r ^ 2 = w.im ^ 2 := by
    rw [hr_sq]; dsimp only [α, β, γ]; ring
  have hr_lt_α : r < α := by nlinarith only [hα_sq_sub, hw, hα_pos, hr_nonneg]
  have hαr_pos : 0 < α - r := by linarith
  have hu_sq_le : u ^ 2 ≤ r ^ 2 := by
    rw [hr_sq]
    have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    have hiden : (β * Real.cos (2 * θ) + γ * Real.sin (2 * θ)) ^ 2 +
        (-β * Real.sin (2 * θ) + γ * Real.cos (2 * θ)) ^ 2 =
        (β ^ 2 + γ ^ 2) * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
    nlinarith only [hcs, hiden, sq_nonneg (-β * Real.sin (2 * θ) + γ * Real.cos (2 * θ))]
  have hu_le_r : u ≤ r := by nlinarith only [hu_sq_le, hr_nonneg]
  have hb_eq : bFactor w θ = α + u := by rw [hbf]; dsimp only [u]; ring
  have hb_pos : 0 < bFactor w θ := bFactor_pos hw θ
  have hnum_eq : bFactor w θ * (-4 * u) -
      (-2 * β * Real.sin (2 * θ) + 2 * γ * Real.cos (2 * θ)) ^ 2 = -4 * (α * u + r ^ 2) := by
    rw [hb_eq, hr_sq]
    have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    dsimp only [u]
    linear_combination -4 * (β ^ 2 + γ ^ 2) * hcs
  have hcore : 0 ≤ r * (α + u) ^ 2 - (α - r) * (α * u + r ^ 2) := by
    by_cases hcase : 0 ≤ α ^ 2 - 3 * α * r - 2 * r ^ 2
    · have hid : r * (α + u) ^ 2 - (α - r) * (α * u + r ^ 2) =
          2 * r ^ 2 * (α + r) + (r - u) * (α ^ 2 - 3 * α * r - r ^ 2 - r * u) := by ring
      rw [hid]
      have h1 : 0 ≤ 2 * r ^ 2 * (α + r) := by positivity
      have h2 : 0 ≤ r - u := by linarith
      have h3 : 0 ≤ α ^ 2 - 3 * α * r - r ^ 2 - r * u := by nlinarith only [hcase, hr_nonneg, hu_le_r]
      nlinarith only [h1, h2, h3]
    · push Not at hcase
      have hr_pos : 0 < r := by
        by_contra hle; push Not at hle
        have hr0 : r = 0 := le_antisymm hle hr_nonneg
        rw [hr0] at hcase; nlinarith only [hcase, hα_pos]
      have h4r : 4 * r * (r * (α + u) ^ 2 - (α - r) * (α * u + r ^ 2)) =
          (2 * r * u + α * (3 * r - α)) ^ 2 +
            (α - r) ^ 2 * (4 * r ^ 2 + 4 * α * r - α ^ 2) := by ring
      have hpos2 : 0 < 4 * r ^ 2 + 4 * α * r - α ^ 2 := by
        nlinarith only [hcase, hr_nonneg, hα_pos]
      nlinarith only [h4r, hr_pos, hpos2, sq_nonneg (2 * r * u + α * (3 * r - α)), sq_nonneg (α - r)]
  have hbound_r : -(4 * r / (α - r)) ≤ (bFactor w θ * (-4 * u) -
      (-2 * β * Real.sin (2 * θ) + 2 * γ * Real.cos (2 * θ)) ^ 2) / bFactor w θ ^ 2 := by
    rw [hnum_eq, hb_eq]
    have hαu_pos : 0 < α + u := by linarith only [hb_eq, hb_pos]
    rw [← neg_div, le_div_iff₀ (sq_pos_of_pos hαu_pos), div_mul_eq_mul_div,
      div_le_iff₀ hαr_pos]
    have hrew : -4 * (α * u + r ^ 2) * (α - r) - -(4 * r) * (α + u) ^ 2 =
        4 * (r * (α + u) ^ 2 - (α - r) * (α * u + r ^ 2)) := by ring
    linarith only [hcore, hrew]
  have hratio : 4 * r / (α - r) =
      8 * pseudohypDist w Complex.I / (1 - pseudohypDist w Complex.I) ^ 2 :=
    bFactor_r_ratio_eq hw
  linarith only [hbound_r, hratio]

private lemma logDeriv2_mul {v w : ℝ → ℝ} {v' v'' w' w'' θ : ℝ}
    (hv0 : v θ ≠ 0) (hw0 : w θ ≠ 0)
    (hv1 : HasDerivAt v v' θ) (hw1 : HasDerivAt w w' θ)
    (hv2 : HasDerivAt (deriv v) v'' θ) (hw2 : HasDerivAt (deriv w) w'' θ)
    (hdiff_v : ∀ u, DifferentiableAt ℝ v u) (hdiff_w : ∀ u, DifferentiableAt ℝ w u) :
    HasDerivAt (fun u => v u * w u) (v' * w θ + v θ * w') θ ∧
    HasDerivAt (deriv (fun u => v u * w u)) (v'' * w θ + 2 * v' * w' + v θ * w'') θ ∧
    ((v θ * w θ) * (v'' * w θ + 2 * v' * w' + v θ * w'') - (v' * w θ + v θ * w') ^ 2) /
        (v θ * w θ) ^ 2 =
      (v θ * v'' - v' ^ 2) / v θ ^ 2 + (w θ * w'' - w' ^ 2) / w θ ^ 2 := by
  have hd1 : HasDerivAt (fun u => v u * w u) (v' * w θ + v θ * w') θ := hv1.mul hw1
  have hdeq : deriv (fun u => v u * w u) = fun u => deriv v u * w u + v u * deriv w u := by
    ext u
    exact ((hdiff_v u).hasDerivAt.mul (hdiff_w u).hasDerivAt).deriv
  have hd2 : HasDerivAt (deriv (fun u => v u * w u))
      (v'' * w θ + 2 * v' * w' + v θ * w'') θ := by
    rw [hdeq]
    have h1 := hv2.mul hw1
    have h2 := hv1.mul hw2
    rw [hv1.deriv] at h1
    rw [hw1.deriv] at h2
    convert h1.add h2 using 1
    ring
  refine ⟨hd1, hd2, ?_⟩
  field_simp [hv0, hw0]
  ring

private lemma differentiable_bFactor (w : ℂ) : Differentiable ℝ (bFactor w) := by
  intro u
  have hbf : bFactor w = fun x =>
      Real.cos x ^ 2 - 2 * w.re * Real.cos x * Real.sin x +
        (w.re ^ 2 + w.im ^ 2) * Real.sin x ^ 2 := by ext x; exact bFactor_eq w x
  rw [hbf]
  have hc := Real.differentiable_cos u
  have hs := Real.differentiable_sin u
  exact ((hc.pow 2).sub ((hc.const_mul _).mul hs)).add ((hs.pow 2).const_mul _)

private lemma prod_bFactor_bound {W : Multiset ℂ} (hUHP : ∀ w ∈ W, 0 < w.im) (θ : ℝ) :
    let B : ℝ → ℝ := fun u => (W.map fun w => bFactor w u).prod
    0 < B θ ∧
    (∀ u, DifferentiableAt ℝ B u) ∧
    ∃ B' B'' : ℝ,
      HasDerivAt B B' θ ∧
      HasDerivAt (deriv B) B'' θ ∧
      -8 * (W.map fun w => pseudohypDist w Complex.I /
        (1 - pseudohypDist w Complex.I) ^ 2).sum ≤
        (B θ * B'' - B' ^ 2) / B θ ^ 2 := by
  induction W using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun _ => differentiableAt_const 1, 0, 0, ?_, ?_, ?_⟩
    · simpa using hasDerivAt_const θ (1 : ℝ)
    · have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext; exact deriv_const _ _
      simpa [this] using hasDerivAt_const θ (0 : ℝ)
    · simp
  | cons w s ih =>
    have hw : 0 < w.im := hUHP w (Multiset.mem_cons_self w s)
    have hs : ∀ u ∈ s, 0 < u.im := fun u hu => hUHP u (Multiset.mem_cons_of_mem hu)
    obtain ⟨hBs_pos, hBs_diff, Bs', Bs'', hBs1, hBs2, hBs_bnd⟩ := ih hs
    obtain ⟨bw', bw'', hbw1, hbw2, hbw_bnd⟩ := bFactor_logDeriv2_bound hw θ
    have hbw_pos : 0 < bFactor w θ := bFactor_pos hw θ
    have hBeq : (fun u => ((w ::ₘ s).map fun z => bFactor z u).prod) =
        (fun u => bFactor w u * (s.map fun z => bFactor z u).prod) := by
      ext u; simp
    rw [hBeq]
    refine ⟨mul_pos hbw_pos hBs_pos,
      fun u => (differentiable_bFactor w u).mul (hBs_diff u), ?_⟩
    obtain ⟨h1, h2, hlog⟩ := logDeriv2_mul hbw_pos.ne' hBs_pos.ne' hbw1 hBs1 hbw2 hBs2
      (fun u => differentiable_bFactor w u) hBs_diff
    refine ⟨_, _, h1, h2, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, hlog]
    rw [show -(8 * pseudohypDist w Complex.I / (1 - pseudohypDist w Complex.I) ^ 2) =
        -8 * (pseudohypDist w Complex.I / (1 - pseudohypDist w Complex.I) ^ 2) by ring] at hbw_bnd
    linarith

/-! ### Section 4: Trigonometric polynomial decomposition and Chebyshev Markov bound -/

private lemma trig_poly_mul_linear {k : ℕ} {R S : ℝ[X]}
    (hR : R.degree ≤ k) (hS : S.degree < k) (a b : ℝ) :
    ∃ R' S' : ℝ[X], R'.degree ≤ (k + 1 : ℕ) ∧ S'.degree < (k + 1 : ℕ) ∧
      ∀ t : ℝ, (a * Real.cos t + b * Real.sin t) * (R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t)) =
        R'.eval (Real.cos t) + Real.sin t * S'.eval (Real.cos t) := by
  refine ⟨C a * X * R + C b * (1 - X ^ 2) * S, C a * X * S + C b * R, ?_, ?_, ?_⟩
  · refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · calc (C a * X * R).degree
          ≤ (C a * X).degree + R.degree := degree_mul_le _ _
        _ ≤ 1 + (k : WithBot ℕ) := add_le_add (degree_C_mul_X_le a) hR
        _ = ((k + 1 : ℕ) : WithBot ℕ) := by
          change WithBot.some (1 : ℕ) + WithBot.some k = WithBot.some (k + 1)
          rw [← WithBot.coe_add]
          exact congrArg WithBot.some (by omega)
    · by_cases hS0 : S = 0
      · simp [hS0]
      · have hk1 : 1 ≤ k := by
          cases k with
          | zero =>
            exfalso
            have : S.degree < 0 := hS
            rw [degree_eq_natDegree hS0] at this
            exact absurd (WithBot.coe_lt_coe.mp this) (Nat.not_lt_zero _)
          | succ _ => omega
        have hS_le : S.degree ≤ ((k - 1 : ℕ) : WithBot ℕ) := by
          rw [degree_eq_natDegree hS0] at hS ⊢
          exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt (WithBot.coe_lt_coe.mp hS))
        have h1X : (C b * (1 - X ^ 2)).degree ≤ 2 := by
          refine (degree_mul_le _ _).trans ?_
          have hsub : (1 - X ^ 2 : ℝ[X]).degree ≤ 2 :=
            (degree_sub_le _ _).trans (max_le (by simp) (by rw [degree_X_pow]; exact le_rfl))
          exact (add_le_add degree_C_le hsub).trans (by simp)
        calc (C b * (1 - X ^ 2) * S).degree
            ≤ (C b * (1 - X ^ 2)).degree + S.degree := degree_mul_le _ _
          _ ≤ 2 + ((k - 1 : ℕ) : WithBot ℕ) := add_le_add h1X hS_le
          _ = ((k + 1 : ℕ) : WithBot ℕ) := by
            change WithBot.some (2 : ℕ) + WithBot.some (k - 1) = WithBot.some (k + 1)
            rw [← WithBot.coe_add]
            exact congrArg WithBot.some (by omega)
  · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · by_cases hS0 : S = 0
      · simp [hS0]
      · have hS_lt : S.natDegree < k := by
          rw [degree_eq_natDegree hS0] at hS
          exact WithBot.coe_lt_coe.mp hS
        have h1 : (C a * X * S).degree ≤ 1 + (S.natDegree : WithBot ℕ) :=
          (degree_mul_le _ _).trans (add_le_add (degree_C_mul_X_le a)
            (le_of_eq (degree_eq_natDegree hS0)))
        calc (C a * X * S).degree
            ≤ ((1 + S.natDegree : ℕ) : WithBot ℕ) := by simpa using h1
          _ < ((k + 1 : ℕ) : WithBot ℕ) :=
            WithBot.coe_lt_coe.mpr (show 1 + S.natDegree < k + 1 by omega)
    · have h1 : (C b * R).degree ≤ (k : WithBot ℕ) :=
        (degree_mul_le _ _).trans ((add_le_add degree_C_le hR).trans (by simp))
      exact h1.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
  · intro t
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hcs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
    linear_combination b * S.eval (Real.cos t) * hcs

private lemma trig_poly_monomial (m k : ℕ) (hkm : k ≤ m) (θ₀ : ℝ) :
    ∃ R S : ℝ[X], R.degree ≤ m ∧ S.degree < m ∧
      ∀ t : ℝ, Real.cos (θ₀ + t) ^ k * Real.sin (θ₀ + t) ^ (m - k) =
        R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t) := by
  have hpow : ∀ (a b : ℝ) (j : ℕ), ∃ R S : ℝ[X], R.degree ≤ j ∧ S.degree < j ∧
      ∀ t : ℝ, (a * Real.cos t + b * Real.sin t) ^ j =
        R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t) := by
    intro a b j
    induction j with
    | zero =>
      refine ⟨1, 0, by simp, by simp, fun t => by simp⟩
    | succ d ih =>
      rcases ih with ⟨R, S, hR, hS, hEq⟩
      rcases trig_poly_mul_linear hR hS a b with ⟨R', S', hR', hS', hEq'⟩
      refine ⟨R', S', hR', hS', fun t => ?_⟩
      rw [pow_succ', hEq t, hEq' t]
  have hmul : ∀ (j₁ j₂ : ℕ) (a₁ b₁ a₂ b₂ : ℝ),
      ∃ R S : ℝ[X], R.degree ≤ (j₁ + j₂ : ℕ) ∧ S.degree < (j₁ + j₂ : ℕ) ∧
        ∀ t : ℝ, (a₁ * Real.cos t + b₁ * Real.sin t) ^ j₁ *
            (a₂ * Real.cos t + b₂ * Real.sin t) ^ j₂ =
          R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t) := by
    intro j₁ j₂ a₁ b₁ a₂ b₂
    induction j₂ with
    | zero =>
      simpa using hpow a₁ b₁ j₁
    | succ d ih =>
      rcases ih with ⟨R, S, hR, hS, hEq⟩
      rcases trig_poly_mul_linear hR hS a₂ b₂ with ⟨R', S', hR', hS', hEq'⟩
      refine ⟨R', S', ?_, ?_, fun t => ?_⟩
      · simpa [Nat.add_assoc] using hR'
      · simpa [Nat.add_assoc] using hS'
      · rw [pow_succ', ← mul_assoc, mul_comm _ (a₂ * Real.cos t + b₂ * Real.sin t),
          mul_assoc, hEq t, hEq' t]
  rcases hmul k (m - k) (Real.cos θ₀) (-Real.sin θ₀) (Real.sin θ₀) (Real.cos θ₀) with
    ⟨R, S, hR, hS, hEq⟩
  rw [Nat.add_sub_cancel' hkm] at hR hS
  refine ⟨R, S, hR, hS, fun t => ?_⟩
  rw [Real.cos_add, Real.sin_add]
  have h1 : Real.cos θ₀ * Real.cos t - Real.sin θ₀ * Real.sin t =
      Real.cos θ₀ * Real.cos t + -Real.sin θ₀ * Real.sin t := by ring
  rw [h1]
  exact hEq t

private lemma trig_poly_decomp (m : ℕ) (G : ℝ[X]) (θ₀ c : ℝ) :
    ∃ R S : ℝ[X], R.degree ≤ m ∧ S.degree < m ∧
      ∀ t : ℝ, c * polarForm m G (θ₀ + t) =
        R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t) := by
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, k ≤ m) →
      ∃ R S : ℝ[X], R.degree ≤ m ∧ S.degree < m ∧
        ∀ t : ℝ, ∑ k ∈ s, (c * G.coeff k) *
            (Real.cos (θ₀ + t) ^ k * Real.sin (θ₀ + t) ^ (m - k)) =
          R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, 0, by simp, by simp, fun t => by simp⟩
    | insert a s ha ih =>
      intro hle
      rcases ih (fun k hk => hle k (Finset.mem_insert_of_mem hk)) with ⟨Rs, Ss, hRs, hSs, hEqs⟩
      rcases trig_poly_monomial m a (hle a (Finset.mem_insert_self a s)) θ₀ with
        ⟨Ra, Sa, hRa, hSa, hEqa⟩
      refine ⟨C (c * G.coeff a) * Ra + Rs, C (c * G.coeff a) * Sa + Ss, ?_, ?_, ?_⟩
      · refine (degree_add_le _ _).trans (max_le ?_ hRs)
        exact (degree_mul_le _ _).trans ((add_le_add degree_C_le hRa).trans (by simp))
      · refine (degree_add_le _ _).trans_lt (max_lt ?_ hSs)
        exact ((degree_mul_le _ _).trans_lt (by
          by_cases hSa0 : Sa = 0
          · simp [hSa0]
          · exact (add_le_add degree_C_le le_rfl).trans_lt (by simpa using hSa)))
      · intro t
        rw [Finset.sum_insert ha, hEqa t, hEqs t]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        ring
  rcases hsum (Finset.range (m + 1)) (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with
    ⟨R, S, hR, hS, hEq⟩
  refine ⟨R, S, hR, hS, fun t => ?_⟩
  rw [← hEq t]
  unfold polarForm homogEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma polarForm_periodic (m : ℕ) (G : ℝ[X]) (θ : ℝ) :
    polarForm m G (θ + 2 * Real.pi) = polarForm m G θ := by
  unfold polarForm homogEval
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.cos_periodic θ, Real.sin_periodic θ]

private lemma polarForm_periodic_int (m : ℕ) (G : ℝ[X]) (k : ℤ) (φ : ℝ) :
    polarForm m G (φ + (k : ℝ) * (2 * Real.pi)) = polarForm m G φ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show φ + ((i : ℝ) + 1) * (2 * Real.pi) = (φ + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
      polarForm_periodic m G, ih]
  | pred i ih =>
    push_cast at ih ⊢
    have h := polarForm_periodic m G (φ + (-(i : ℝ) - 1) * (2 * Real.pi))
    rw [show φ + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
      φ + (-(i : ℝ)) * (2 * Real.pi) by ring] at h
    rw [← h, ih]

private lemma exists_max_abs_polarForm {m : ℕ} {G : ℝ[X]} (hG : G ≠ 0) (hGm : G.natDegree ≤ m) :
    ∃ θ₀ : ℝ, polarForm m G θ₀ ≠ 0 ∧ polarForm' m G θ₀ = 0 ∧
      ∀ θ : ℝ, |polarForm m G θ| ≤ |polarForm m G θ₀| := by
  have hcont : Continuous (fun θ => |polarForm m G θ|) :=
    continuous_abs.comp (continuous_iff_continuousAt.2 fun θ => (hasDerivAt_polarForm m G θ).continuousAt)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity [Real.pi_pos]⟩
  obtain ⟨θ₀, _, hmax_Icc⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hmax : ∀ θ : ℝ, |polarForm m G θ| ≤ |polarForm m G θ₀| := by
    intro θ
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set φ : ℝ := θ - k * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
      have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      constructor
      · have := (le_div_iff₀ h2pi).mp h1; linarith
      · have := (div_lt_iff₀ h2pi).mp h2; linarith
    have hper : polarForm m G θ = polarForm m G φ := by
      have hθ : θ = φ + k * (2 * Real.pi) := by dsimp only [φ]; ring
      rw [hθ]
      exact polarForm_periodic_int m G k φ
    rw [hper]
    exact hmax_Icc hφ_mem
  have hne0 : polarForm m G θ₀ ≠ 0 := by
    intro h0
    have hall0 : ∀ θ, polarForm m G θ = 0 := fun θ => by
      have := hmax θ; rw [h0, abs_zero] at this; exact abs_nonpos_iff.mp this
    have hGeval : ∀ x : ℝ, G.eval x = 0 := by
      intro x
      set θ := Real.pi / 2 - Real.arctan x
      have hsin_pos : 0 < Real.sin θ := by
        rw [Real.sin_pi_div_two_sub]; exact Real.cos_arctan_pos x
      have hcot : Real.cos θ / Real.sin θ = x := by
        rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
          ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      have h := hall0 θ
      unfold polarForm at h
      rw [homogEval_eq_pow_mul_eval hGm (Real.cos θ) hsin_pos.ne', hcot] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m hsin_pos.ne')
    have hG0 : G = 0 := Polynomial.eq_zero_of_infinite_isRoot G
      (Set.infinite_univ.mono fun x _ => hGeval x)
    exact hG hG0
  have hderiv0 : polarForm' m G θ₀ = 0 := by
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hloc : IsLocalMin (polarForm m G) θ₀ := Filter.Eventually.of_forall fun θ => by
        have h1 := hmax θ
        rw [abs_of_neg hneg] at h1
        linarith [neg_le_abs (polarForm m G θ)]
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_polarForm m G θ₀)
    · have hloc : IsLocalMax (polarForm m G) θ₀ := Filter.Eventually.of_forall fun θ => by
        have h1 := hmax θ
        rw [abs_of_pos hpos] at h1
        linarith [le_abs_self (polarForm m G θ)]
      exact hloc.hasDerivAt_eq_zero (hasDerivAt_polarForm m G θ₀)
  exact ⟨θ₀, hne0, hderiv0, hmax⟩

private lemma second_deriv_even_part_eq_neg_deriv_R {m : ℕ} {G : ℝ[X]} {θ₀ : ℝ}
    (_hg0 : polarForm m G θ₀ ≠ 0) {R S : ℝ[X]}
    (hEq : ∀ t : ℝ, (polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t) =
      R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t)) :
    polarForm'' m G θ₀ / polarForm m G θ₀ = -(derivative R).eval 1 := by
  set c := (polarForm m G θ₀)⁻¹
  have hE : ∀ t : ℝ, R.eval (Real.cos t) =
      (c * polarForm m G (θ₀ + t) + c * polarForm m G (θ₀ - t)) / 2 := by
    intro t
    have h1 := hEq t
    have h2 := hEq (-t)
    rw [Real.cos_neg, Real.sin_neg, show θ₀ + -t = θ₀ - t by ring] at h2
    linarith
  have hd_lhs1 : ∀ t : ℝ, HasDerivAt (fun u => R.eval (Real.cos u))
      ((derivative R).eval (Real.cos t) * (-Real.sin t)) t :=
    fun t => (R.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hd_lhs2 : HasDerivAt (fun t => (derivative R).eval (Real.cos t) * (-Real.sin t))
      (((derivative (derivative R)).eval (Real.cos 0) * (-Real.sin 0)) * (-Real.sin 0) +
        (derivative R).eval (Real.cos 0) * (-Real.cos 0)) 0 := by
    have h1 := ((derivative R).hasDerivAt (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0)
    have h2 := (Real.hasDerivAt_sin 0).neg
    exact h1.mul h2
  have hd_rhs1 : ∀ t : ℝ, HasDerivAt
      (fun u => (c * polarForm m G (θ₀ + u) + c * polarForm m G (θ₀ - u)) / 2)
      ((c * polarForm' m G (θ₀ + t) - c * polarForm' m G (θ₀ - t)) / 2) t := by
    intro t
    have h1 : HasDerivAt (fun u => polarForm m G (θ₀ + u)) (polarForm' m G (θ₀ + t) * 1) t :=
      (hasDerivAt_polarForm m G (θ₀ + t)).comp t ((hasDerivAt_id t).const_add θ₀)
    have h2 : HasDerivAt (fun u => polarForm m G (θ₀ - u)) (polarForm' m G (θ₀ - t) * (-1)) t :=
      (hasDerivAt_polarForm m G (θ₀ - t)).comp t ((hasDerivAt_id t).const_sub θ₀)
    convert ((h1.const_mul c).add (h2.const_mul c)).div_const 2 using 1
    ring
  have hderiv_eq : (fun t => (derivative R).eval (Real.cos t) * (-Real.sin t)) =
      (fun t => (c * polarForm' m G (θ₀ + t) - c * polarForm' m G (θ₀ - t)) / 2) := by
    ext t
    have hfun : (fun u => R.eval (Real.cos u)) =
        (fun u => (c * polarForm m G (θ₀ + u) + c * polarForm m G (θ₀ - u)) / 2) := by
      ext u; exact hE u
    rw [← (hd_lhs1 t).deriv, hfun, (hd_rhs1 t).deriv]
  have hd_rhs2 : HasDerivAt
      (fun t => (c * polarForm' m G (θ₀ + t) - c * polarForm' m G (θ₀ - t)) / 2)
      ((c * polarForm'' m G (θ₀ + 0) - c * (polarForm'' m G (θ₀ - 0) * (-1))) / 2) 0 := by
    have h1 : HasDerivAt (fun u => polarForm' m G (θ₀ + u)) (polarForm'' m G (θ₀ + 0) * 1) 0 :=
      (hasDerivAt_polarForm' m G (θ₀ + 0)).comp 0 ((hasDerivAt_id 0).const_add θ₀)
    have h2 : HasDerivAt (fun u => polarForm' m G (θ₀ - u)) (polarForm'' m G (θ₀ - 0) * (-1)) 0 :=
      (hasDerivAt_polarForm' m G (θ₀ - 0)).comp 0 ((hasDerivAt_id 0).const_sub θ₀)
    convert ((h1.const_mul c).sub (h2.const_mul c)).div_const 2 using 1
    ring
  rw [hderiv_eq] at hd_lhs2
  have huniq := hd_lhs2.unique hd_rhs2
  simp only [Real.cos_zero, Real.sin_zero, neg_zero, mul_zero, zero_add, add_zero, sub_zero,
    mul_neg, mul_one, sub_neg_eq_add] at huniq
  dsimp only [c] at huniq
  rw [div_eq_inv_mul]
  linarith

private lemma markov_bound_at_max {m : ℕ} {G : ℝ[X]} {θ₀ : ℝ}
    (hg0 : polarForm m G θ₀ ≠ 0)
    (hmax : ∀ θ : ℝ, |polarForm m G θ| ≤ |polarForm m G θ₀|) :
    -((m : ℝ) ^ 2) ≤ polarForm'' m G θ₀ / polarForm m G θ₀ := by
  rcases trig_poly_decomp m G θ₀ (polarForm m G θ₀)⁻¹ with ⟨R, S, hRdeg, _, hEq⟩
  have hRbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 := by
    intro x hx
    set t := Real.arccos x
    have hcost : Real.cos t = x := Real.cos_arccos hx.1 hx.2
    have h1 := hEq t
    have h2 := hEq (-t)
    rw [hcost] at h1
    rw [Real.cos_neg, Real.sin_neg, hcost] at h2
    have hRval : R.eval x =
        ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t) +
          (polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ - t)) / 2 := by
      rw [show θ₀ - t = θ₀ + -t by ring]; linarith
    have habs : ∀ φ, |(polarForm m G θ₀)⁻¹ * polarForm m G φ| ≤ 1 := fun φ => by
      rw [abs_mul, abs_inv]
      exact (inv_mul_le_iff₀ (abs_pos.mpr hg0)).mpr (by simpa using hmax φ)
    rw [hRval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t))
      ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ - t))
    linarith [habs (θ₀ + t), habs (θ₀ - t)]
  have hmarkov := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := m) (P := R) (k := 1) (x := 1) le_rfl hRdeg hRbnd
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast] at hmarkov
  have hsec := second_deriv_even_part_eq_neg_deriv_R hg0 hEq
  linarith

private lemma markov_rigidity_at_max {m : ℕ} (hm : 1 ≤ m) {G : ℝ[X]} {θ₀ : ℝ}
    (hg0 : polarForm m G θ₀ ≠ 0) (hg'0 : polarForm' m G θ₀ = 0)
    (hmax : ∀ θ : ℝ, |polarForm m G θ| ≤ |polarForm m G θ₀|)
    (heq_sec : polarForm'' m G θ₀ / polarForm m G θ₀ = -((m : ℝ) ^ 2)) :
    ∀ t : ℝ, polarForm m G (θ₀ + t) = polarForm m G θ₀ * Real.cos (m * t) := by
  rcases trig_poly_decomp m G θ₀ (polarForm m G θ₀)⁻¹ with ⟨R, S, hRdeg, hSdeg, hEq⟩
  have habs_h : ∀ t : ℝ, |(polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t)| ≤ 1 := fun t => by
    rw [abs_mul, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr hg0)).mpr (by simpa using hmax (θ₀ + t))
  have hRbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 := by
    intro x hx
    set t := Real.arccos x
    have hcost : Real.cos t = x := Real.cos_arccos hx.1 hx.2
    have h1 := hEq t
    have h2 := hEq (-t)
    rw [hcost] at h1
    rw [Real.cos_neg, Real.sin_neg, hcost] at h2
    have hRval : R.eval x =
        ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t) +
          (polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + -t)) / 2 := by linarith
    rw [hRval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t))
      ((polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + -t)), habs_h t, habs_h (-t)]
  have hsec := second_deriv_even_part_eq_neg_deriv_R hg0 hEq
  have hR'_eq : (derivative^[1] R).eval 1 = (derivative^[1] (Polynomial.Chebyshev.T ℝ m)).eval 1 := by
    simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast]
    linarith
  have hR_eq : R = Polynomial.Chebyshev.T ℝ m :=
    (Polynomial.Chebyshev.eval_iterate_derivative_eq_iff_of_bounded
      (n := m) (P := R) (k := 1) Nat.one_pos hm le_rfl hRdeg hRbnd).mp hR'_eq
  have hR_cos : ∀ t : ℝ, R.eval (Real.cos t) = Real.cos (m * t) := fun t => by
    rw [hR_eq]
    simp
  -- Show S vanishes at cos(j * π / m) for all j : Fin m
  have hS_zero_0 : S.eval 1 = 0 := by
    have hd_l : HasDerivAt (fun t => (polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t))
        ((polarForm m G θ₀)⁻¹ * (polarForm' m G (θ₀ + 0) * 1)) 0 :=
      ((hasDerivAt_polarForm m G (θ₀ + 0)).comp 0 ((hasDerivAt_id 0).const_add θ₀)).const_mul _
    have hd_r : HasDerivAt (fun t => R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t))
        ((derivative R).eval (Real.cos 0) * (-Real.sin 0) +
          (Real.cos 0 * S.eval (Real.cos 0) +
            Real.sin 0 * ((derivative S).eval (Real.cos 0) * (-Real.sin 0)))) 0 := by
      have h1 := (R.hasDerivAt (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0)
      have h2 := (Real.hasDerivAt_sin 0).mul ((S.hasDerivAt (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0))
      exact h1.add h2
    have hfun : (fun t => (polarForm m G θ₀)⁻¹ * polarForm m G (θ₀ + t)) =
        (fun t => R.eval (Real.cos t) + Real.sin t * S.eval (Real.cos t)) := funext hEq
    rw [hfun] at hd_l
    have hu := hd_l.unique hd_r
    simp only [add_zero, hg'0, mul_zero, zero_mul, Real.sin_zero, Real.cos_zero, neg_zero, one_mul,
      zero_add] at hu
    exact hu.symm
  have hS_roots : ∀ j : Fin m, S.eval (Real.cos ((j.val : ℝ) * Real.pi / m)) = 0 := by
    intro j
    by_cases hj : j.val = 0
    · simp [hj, hS_zero_0]
    · set t : ℝ := (j.val : ℝ) * Real.pi / m
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have ht_pos : 0 < t := by
        have hj_pos : (0 : ℝ) < j.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
        exact div_pos (mul_pos hj_pos Real.pi_pos) hm_pos
      have ht_lt : t < Real.pi := by
        have hjm : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
        exact (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
      have hcos_mt : Real.cos (m * t) = (-1 : ℝ) ^ j.val := by
        have hmt : (m : ℝ) * t = (j.val : ℝ) * Real.pi := by
          dsimp only [t]; field_simp [hm_pos.ne']
        rw [hmt]
        exact Real.cos_nat_mul_pi j.val
      have h1 := habs_h t
      have h2 := habs_h (-t)
      rw [hEq t, hR_cos t, hcos_mt] at h1
      rw [hEq (-t), Real.cos_neg, Real.sin_neg, hR_cos t, hcos_mt] at h2
      have hprod0 : Real.sin t * S.eval (Real.cos t) = 0 := by
        have hpm : (-1 : ℝ) ^ j.val = 1 ∨ (-1 : ℝ) ^ j.val = -1 := by
          clear h1 h2 hcos_mt hsin_pos ht_lt ht_pos hm_pos hj
          induction j.val with
          | zero => left; simp
          | succ k ih =>
            rcases ih with hk | hk
            · right; rw [pow_succ, hk]; norm_num
            · left; rw [pow_succ, hk]; norm_num
        rcases hpm with hp | hp <;> rw [hp] at h1 h2
        · have h1' := (abs_le.mp h1).2
          have h2' := (abs_le.mp h2).2
          linarith
        · have h1' := (abs_le.mp h1).1
          have h2' := (abs_le.mp h2).1
          linarith
      exact (mul_eq_zero.mp hprod0).resolve_left hsin_pos.ne'
  have hS_eq0 : S = 0 := by
    by_cases hS0 : S = 0
    · exact hS0
    · have hnd : S.natDegree < Fintype.card (Fin m) := by
        rw [Fintype.card_fin]
        rw [degree_eq_natDegree hS0] at hSdeg
        exact WithBot.coe_lt_coe.mp hSdeg
      have hinj : Function.Injective (fun j : Fin m => Real.cos ((j.val : ℝ) * Real.pi / m)) := by
        intro j1 j2 h
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hmem : ∀ j : Fin m, (j.val : ℝ) * Real.pi / m ∈ Set.Icc 0 Real.pi := fun j =>
          ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) hm_pos.le,
            (div_le_iff₀ hm_pos).mpr (by
              have hle : (j.val : ℝ) ≤ m := Nat.cast_le.mpr (le_of_lt j.isLt)
              nlinarith [Real.pi_pos])⟩
        have heq_arg := Real.strictAntiOn_cos.injOn (hmem j1) (hmem j2) h
        have heq_val : (j1.val : ℝ) = (j2.val : ℝ) := by
          have := congrArg (fun x => x * (m : ℝ) / Real.pi) heq_arg
          field_simp [hm_pos.ne', Real.pi_pos.ne'] at this
          linarith
        exact Fin.ext (Nat.cast_injective heq_val)
      exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero S hinj hS_roots hnd
  intro t
  have h := hEq t
  rw [hR_cos t, hS_eq0, Polynomial.eval_zero, mul_zero, add_zero] at h
  have := congrArg (fun x => polarForm m G θ₀ * x) h
  simpa [mul_inv_cancel_left₀ hg0] using this

/-! ### Section 5: Main theorems C2, C3, C4, C5 -/

/-- C2: Pseudohyperbolic clustering obstruction: for every real polynomial `P` of degree `n ≥ 2`
satisfying the global Laguerre inequality `D_P(x) ≥ 0` for all `x ∈ ℝ`, any multiset `S` of
upper-half-plane roots of `P` (counted up to their multiplicities), and any center `a` with
`0 < a.im`, `n ≤ (n - 2 |S|)^2 + 8 ∑_{z ∈ S} ρ(z, a) / (1 - ρ(z, a))^2`. -/
theorem cluster_bound {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    (hD : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
    {S : Multiset ℂ} (hS : S ≤ (P.map (algebraMap ℝ ℂ)).roots)
    (hUHP : ∀ z ∈ S, 0 < z.im) {a : ℂ} (ha : 0 < a.im) :
    (P.natDegree : ℝ) ≤
      ((P.natDegree : ℝ) - 2 * (S.card : ℝ)) ^ 2 +
        8 * (S.map fun z => pseudohypDist z a / (1 - pseudohypDist z a) ^ 2).sum := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hn
  set n := P.natDegree
  set Q := affineNormalize P a
  have hQdeg : Q.natDegree = n := affineNormalize_natDegree P ha
  have hQ0 : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQdeg; omega
  have hQD : ∀ x : ℝ, 0 ≤ (laguerrePoly Q).eval x := fun x => by
    rw [affineNormalize_laguerre_eval P ha x]
    exact mul_nonneg (sq_nonneg _) (hD _)
  set W : Multiset ℂ := S.map (fun z => (z - (a.re : ℂ)) / (a.im : ℂ))
  have hW_le : W ≤ (Q.map (algebraMap ℝ ℂ)).roots := affineNormalize_roots_le hP0 ha hS
  have hW_uhp : ∀ w ∈ W, 0 < w.im := by
    intro w hw
    rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
    have him : ((z - (a.re : ℂ)) / (a.im : ℂ)).im = z.im / a.im := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simp [div_eq_inv_mul]
    rw [him]
    exact div_pos (hUHP z hz) ha
  obtain ⟨G, hG0, h2W_le, hGdeg, hQ_fac⟩ := real_quad_factorization hQ0 hW_le hW_uhp
  set m := n - 2 * W.card
  have hm_eq : G.natDegree = m := by rw [hGdeg, hQdeg]
  have hW_card : W.card = S.card := Multiset.card_map _ _
  have hm_real : (m : ℝ) = (n : ℝ) - 2 * (S.card : ℝ) := by
    have h2 : 2 * W.card ≤ n := by omega
    rw [← hW_card]
    have : (m : ℝ) = ((n - 2 * W.card : ℕ) : ℝ) := rfl
    rw [this, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨θ₀, hg0, hg'0, hmax⟩ := exists_max_abs_polarForm hG0 (le_of_eq hm_eq)
  have hpol_Q := polar_laguerre_nonpos_of_laguerre_nonneg hQD θ₀
  rw [hQdeg] at hpol_Q
  -- Express `polarForm n Q` as `B * g`
  set B : ℝ → ℝ := fun u => (W.map fun w => bFactor w u).prod
  have hB_poly_deg_all : ∀ t : Multiset ℂ, ((t.map quadPoly).prod).natDegree ≤ 2 * t.card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      refine natDegree_mul_le.trans ?_
      rw [quadPoly_natDegree]
      omega
  have hB_poly_deg : ((W.map quadPoly).prod).natDegree ≤ 2 * W.card := hB_poly_deg_all W
  have hB_eq_homog : ∀ u, homogEval (2 * W.card) ((W.map quadPoly).prod) (Real.cos u) (Real.sin u) = B u := by
    intro u
    have haux : ∀ t : Multiset ℂ,
        homogEval (2 * t.card) ((t.map quadPoly).prod) (Real.cos u) (Real.sin u) =
          (t.map fun w => bFactor w u).prod := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp [homogEval]
      | cons w s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.card_cons]
        rw [show 2 * (s.card + 1) = 2 + 2 * s.card by ring,
          homogEval_mul_poly (le_of_eq (quadPoly_natDegree w)) (hB_poly_deg_all s), ih]
        rfl
    exact haux W
  have hf_eq : polarForm n Q = fun u => B u * polarForm m G u := by
    ext u
    unfold polarForm
    have hnm : 2 * W.card + m = n := by omega
    rw [hQ_fac, ← hnm, homogEval_mul_poly hB_poly_deg (le_of_eq hm_eq), hB_eq_homog]
  obtain ⟨hB0, hB_diff, B', B'', hB1, hB2, hB_bnd⟩ := prod_bFactor_bound hW_uhp θ₀
  have hg_diff : ∀ u, DifferentiableAt ℝ (polarForm m G) u :=
    fun u => (hasDerivAt_polarForm m G u).differentiableAt
  have hdg_eq : deriv (polarForm m G) = polarForm' m G := by
    ext u; exact (hasDerivAt_polarForm m G u).deriv
  have hdg2 : HasDerivAt (deriv (polarForm m G)) (polarForm'' m G θ₀) θ₀ := by
    rw [hdg_eq]; exact hasDerivAt_polarForm' m G θ₀
  obtain ⟨hf1, hf2, hlog_mul⟩ := logDeriv2_mul hB0.ne' hg0 hB1 (hasDerivAt_polarForm m G θ₀)
    hB2 hdg2 hB_diff hg_diff
  have hf'_eq : polarForm' n Q θ₀ = B' * polarForm m G θ₀ + B θ₀ * polarForm' m G θ₀ := by
    have h1 := hasDerivAt_polarForm n Q θ₀
    rw [hf_eq] at h1
    exact h1.unique hf1
  have hf''_eq : polarForm'' n Q θ₀ =
      B'' * polarForm m G θ₀ + 2 * B' * polarForm' m G θ₀ + B θ₀ * polarForm'' m G θ₀ := by
    have h1 := hasDerivAt_polarForm' n Q θ₀
    have hdeq : polarForm' n Q = deriv (fun u => B u * polarForm m G u) := by
      ext u; rw [← hf_eq]; exact (hasDerivAt_polarForm n Q u).deriv.symm
    rw [hdeq] at h1
    exact h1.unique hf2
  have hf0_ne : polarForm n Q θ₀ ≠ 0 := by
    rw [hf_eq]; exact mul_ne_zero hB0.ne' hg0
  have hlog_Q : (n : ℝ) + (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2) /
      polarForm n Q θ₀ ^ 2 ≤ 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < polarForm n Q θ₀ ^ 2 := sq_pos_of_ne_zero hf0_ne
    have hdrop : (n : ℝ) ^ 2 * polarForm n Q θ₀ ^ 2 +
        (n : ℝ) * (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2) ≤ 0 := by
      nlinarith [sq_nonneg (polarForm' n Q θ₀)]
    have hdiv : ((n : ℝ) ^ 2 * polarForm n Q θ₀ ^ 2 +
        (n : ℝ) * (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2)) /
        ((n : ℝ) * polarForm n Q θ₀ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdrop (by positivity)
    have hrew : ((n : ℝ) ^ 2 * polarForm n Q θ₀ ^ 2 +
        (n : ℝ) * (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2)) /
        ((n : ℝ) * polarForm n Q θ₀ ^ 2) =
        (n : ℝ) + (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2) /
          polarForm n Q θ₀ ^ 2 := by
      field_simp [hn_pos.ne', hsq_pos.ne']
    linarith
  have hlog_Q_split :
      (polarForm n Q θ₀ * polarForm'' n Q θ₀ - polarForm' n Q θ₀ ^ 2) / polarForm n Q θ₀ ^ 2 =
        (B θ₀ * B'' - B' ^ 2) / B θ₀ ^ 2 + polarForm'' m G θ₀ / polarForm m G θ₀ := by
    rw [hf_eq, hf'_eq, hf''_eq]
    dsimp only [B]
    rw [hlog_mul, hg'0]
    congr 1
    field_simp [hg0]
    ring
  have hg_bnd : -((m : ℝ) ^ 2) ≤ polarForm'' m G θ₀ / polarForm m G θ₀ :=
    markov_bound_at_max hg0 hmax
  have hsum_eq : (W.map fun w => pseudohypDist w Complex.I /
      (1 - pseudohypDist w Complex.I) ^ 2).sum =
      (S.map fun z => pseudohypDist z a / (1 - pseudohypDist z a) ^ 2).sum := by
    dsimp only [W]
    rw [Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun z _ => by
      dsimp only [Function.comp_apply]
      rw [← pseudohypDist_affine_shift z ha]
  rw [hsum_eq] at hB_bnd
  rw [← hm_real]
  linarith [hlog_Q, hlog_Q_split, hB_bnd, hg_bnd]

/-- C3: Universal complex root multiplicity bound: for every real polynomial `P` of degree `n ≥ 2`
satisfying `D_P(x) ≥ 0` for all `x ∈ ℝ`, if `z` in the upper half-plane is a root of `P` of
multiplicity at least `s ≥ 1`, then `n ≤ (n - 2 s)^2`. -/
theorem multiplicity_bound {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    (hD : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
    {z : ℂ} (hz : 0 < z.im) {s : ℕ} (hs : 1 ≤ s)
    (hmult : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z) :
    P.natDegree ≤ (P.natDegree - 2 * s) ^ 2 := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hn
  set S : Multiset ℂ := Multiset.replicate s z
  have hS : S ≤ (P.map (algebraMap ℝ ℂ)).roots := by
    rw [Multiset.le_iff_count]
    intro w
    rw [Polynomial.count_roots]
    by_cases hw : w = z
    · subst hw; simpa [S] using hmult
    · simp [S, Multiset.count_replicate, Ne.symm hw]
  have hUHP : ∀ w ∈ S, 0 < w.im := fun w hw => by
    rw [Multiset.eq_of_mem_replicate hw]; exact hz
  have hcb := cluster_bound hn hD hS hUHP hz
  have hcard : S.card = s := Multiset.card_replicate s z
  have hsum0 : (S.map fun w => pseudohypDist w z / (1 - pseudohypDist w z) ^ 2).sum = 0 := by
    have hzero : pseudohypDist z z = 0 := by simp [pseudohypDist]
    simp [S, hzero]
  rw [hcard, hsum0, mul_zero, add_zero] at hcb
  obtain ⟨_, _, h2s_le, _, _⟩ := real_quad_factorization hP0 hS hUHP
  rw [hcard] at h2s_le
  have hreal : (P.natDegree : ℝ) ≤ (((P.natDegree - 2 * s) ^ 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h2s_le]
    exact hcb
  exact_mod_cast hreal

private lemma arnoldForm_polar (s m : ℕ) (r t : ℝ) :
    arnoldForm s m (r * Real.cos t) (r * Real.sin t) = r ^ (2 * s + m) * Real.cos (m * t) := by
  unfold arnoldForm
  have h1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq t; nlinarith
  rw [h1, ← pow_mul, mul_comm 2 s]
  have h2 : (((r * Real.cos t : ℝ) : ℂ) + ((r * Real.sin t : ℝ) : ℂ) * Complex.I) ^ m =
      (r : ℂ) ^ m * ((Real.cos (m * t) : ℂ) + (Real.sin (m * t) : ℂ) * Complex.I) := by
    have hfac : ((r * Real.cos t : ℝ) : ℂ) + ((r * Real.sin t : ℝ) : ℂ) * Complex.I =
        (r : ℂ) * ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hfac, mul_pow]
    congr 1
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      apply Complex.ext <;>
        simp [Nat.cast_add, add_mul, Real.cos_add, Real.sin_add] <;> ring
  rw [h2]
  have hre : ((r : ℂ) ^ m * ((Real.cos (m * t) : ℂ) + (Real.sin (m * t) : ℂ) * Complex.I)).re =
      r ^ m * Real.cos (m * t) := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, ← mul_assoc, ← pow_add, mul_comm s 2]

private lemma polarForm_cos_laguerre {n m : ℕ} {Q : ℝ[X]} (hQdeg : Q.natDegree = n)
    {c φ : ℝ} (hpol : ∀ θ : ℝ, polarForm n Q θ = c * Real.cos (m * (θ - φ))) (θ : ℝ) :
    (n : ℝ) ^ 2 * polarForm n Q θ ^ 2 + (n : ℝ) * polarForm n Q θ * polarForm'' n Q θ -
      ((n : ℝ) - 1) * polarForm' n Q θ ^ 2 =
      c ^ 2 * ((n : ℝ) * ((n : ℝ) - (m : ℝ) ^ 2) * Real.cos (m * (θ - φ)) ^ 2 -
        ((n : ℝ) - 1) * (m : ℝ) ^ 2 * Real.sin (m * (θ - φ)) ^ 2) := by
  have hf_eq : polarForm n Q = fun u => c * Real.cos (m * (u - φ)) := funext hpol
  have hd1 : ∀ u, HasDerivAt (polarForm n Q)
      (-c * (m : ℝ) * Real.sin (m * (u - φ))) u := by
    intro u
    rw [hf_eq]
    have hlin : HasDerivAt (fun v : ℝ => (m : ℝ) * (v - φ)) (m : ℝ) u := by
      simpa using ((hasDerivAt_id u).sub_const φ).const_mul (m : ℝ)
    have h1 := ((Real.hasDerivAt_cos ((m : ℝ) * (u - φ))).comp u hlin).const_mul c
    have h2 : c * (-Real.sin ((m : ℝ) * (u - φ)) * (m : ℝ)) =
        -c * (m : ℝ) * Real.sin ((m : ℝ) * (u - φ)) := by ring
    rw [h2] at h1
    exact h1
  have hf'_eq : polarForm' n Q = fun u => -c * (m : ℝ) * Real.sin (m * (u - φ)) := by
    ext u; exact (hasDerivAt_polarForm n Q u).unique (hd1 u)
  have hd2 : HasDerivAt (polarForm' n Q) (-c * (m : ℝ) ^ 2 * Real.cos (m * (θ - φ))) θ := by
    rw [hf'_eq]
    have hlin : HasDerivAt (fun v : ℝ => (m : ℝ) * (v - φ)) (m : ℝ) θ := by
      simpa using ((hasDerivAt_id θ).sub_const φ).const_mul (m : ℝ)
    have h1 := ((Real.hasDerivAt_sin ((m : ℝ) * (θ - φ))).comp θ hlin).const_mul (-c * (m : ℝ))
    have h2 : -c * (m : ℝ) * (Real.cos ((m : ℝ) * (θ - φ)) * (m : ℝ)) =
        -c * (m : ℝ) ^ 2 * Real.cos ((m : ℝ) * (θ - φ)) := by ring
    rw [h2] at h1
    exact h1
  have hf''_eq : polarForm'' n Q θ = -c * (m : ℝ) ^ 2 * Real.cos (m * (θ - φ)) :=
    (hasDerivAt_polarForm' n Q θ).unique hd2
  rw [hpol θ, hf'_eq, hf''_eq]
  ring

/-- C4: Complete endpoint rigidity at `n = (n - 2 s)^2`: under `D_P ≥ 0`, normalizing `z` to `i`
by a real increasing affine change, homogenizing to degree `n`, and rotating coordinates yields a
nonzero constant multiple of `(X^2 + Y^2)^s Re((X + i Y)^m)`, and conversely. -/
theorem endpoint_rigidity {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    {z : ℂ} (hz : 0 < z.im) {s : ℕ} (hs : 1 ≤ s)
    (hmult : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z)
    (heq : P.natDegree = (P.natDegree - 2 * s) ^ 2) :
    (∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x) ↔
      ∃ (c φ : ℝ), c ≠ 0 ∧ ∀ X Y : ℝ,
        homogEval P.natDegree (affineNormalize P z)
          (X * Real.cos φ - Y * Real.sin φ) (X * Real.sin φ + Y * Real.cos φ) =
        c * arnoldForm s (P.natDegree - 2 * s) X Y := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hn
  set n := P.natDegree
  set m := n - 2 * s
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have : m ≤ 1 := by omega
    have : m ^ 2 ≤ 1 := by nlinarith
    omega
  set Q := affineNormalize P z
  have hQdeg : Q.natDegree = n := affineNormalize_natDegree P hz
  have hQ0 : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQdeg; omega
  constructor
  · intro hD
    have hQD : ∀ x : ℝ, 0 ≤ (laguerrePoly Q).eval x := fun x => by
      rw [affineNormalize_laguerre_eval P hz x]
      exact mul_nonneg (sq_nonneg _) (hD _)
    set S : Multiset ℂ := Multiset.replicate s z
    have hS : S ≤ (P.map (algebraMap ℝ ℂ)).roots := by
      rw [Multiset.le_iff_count]
      intro w
      rw [Polynomial.count_roots]
      by_cases hw : w = z
      · subst hw; simpa [S] using hmult
      · simp [S, Multiset.count_replicate, Ne.symm hw]
    set W : Multiset ℂ := S.map (fun w => (w - (z.re : ℂ)) / (z.im : ℂ))
    have hW_eq : W = Multiset.replicate s Complex.I := by
      have hz_shift : (z - (z.re : ℂ)) / (z.im : ℂ) = Complex.I := by
        have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
        rw [div_eq_iff him]
        apply Complex.ext <;> simp
      simp [W, S, hz_shift]
    have hW_le : W ≤ (Q.map (algebraMap ℝ ℂ)).roots := affineNormalize_roots_le hP0 hz hS
    have hW_uhp : ∀ w ∈ W, 0 < w.im := fun w hw => by
      rw [hW_eq] at hw; rw [Multiset.eq_of_mem_replicate hw]; simp
    obtain ⟨G, hG0, h2W_le, hGdeg, hQ_fac⟩ := real_quad_factorization hQ0 hW_le hW_uhp
    have hWcard : W.card = s := by rw [hW_eq, Multiset.card_replicate]
    have hm_eq : G.natDegree = m := by rw [hGdeg, hQdeg, hWcard]
    have h2s_le : 2 * s ≤ n := by omega
    have hB_one : ∀ u : ℝ,
        homogEval (2 * s) ((W.map quadPoly).prod) (Real.cos u) (Real.sin u) = 1 := by
      intro u
      have hquadI : quadPoly Complex.I = X ^ 2 + 1 := by
        unfold quadPoly; simp [Complex.normSq_I]
      have hdeg2 : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
        rw [← hquadI]; exact quadPoly_natDegree Complex.I
      have hprod : (W.map quadPoly).prod = (X ^ 2 + 1) ^ s := by
        rw [hW_eq, Multiset.map_replicate, Multiset.prod_replicate, hquadI]
      rw [hprod]
      have hpow_one : ∀ k : ℕ, homogEval (2 * k) ((X ^ 2 + 1) ^ k) (Real.cos u) (Real.sin u) = 1 := by
        intro k
        induction k with
        | zero => simp [homogEval]
        | succ j ih =>
          rw [pow_succ, show 2 * (j + 1) = 2 * j + 2 by ring,
            homogEval_mul_poly (natDegree_pow_le.trans (by rw [hdeg2]; omega))
              (le_of_eq hdeg2), ih, one_mul]
          rw [← hquadI]
          have := bFactor_eq Complex.I u
          unfold bFactor at this
          rw [this]
          simp [Real.cos_sq_add_sin_sq]
      exact hpow_one s
    have hf_eq_g : polarForm n Q = polarForm m G := by
      ext u
      unfold polarForm
      have hnm : 2 * s + m = n := by omega
      have hBdeg_all : ∀ t : Multiset ℂ, ((t.map quadPoly).prod).natDegree ≤ 2 * t.card := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons w r ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          exact natDegree_mul_le.trans (by rw [quadPoly_natDegree]; omega)
      have hBdeg : ((W.map quadPoly).prod).natDegree ≤ 2 * s := by
        rw [← hWcard]; exact hBdeg_all W
      rw [hQ_fac, ← hnm, homogEval_mul_poly hBdeg (le_of_eq hm_eq), hB_one u, one_mul]
    obtain ⟨θ₀, hg0, hg'0, hmax⟩ := exists_max_abs_polarForm hG0 (le_of_eq hm_eq)
    have hpol_Q := polar_laguerre_nonpos_of_laguerre_nonneg hQD θ₀
    rw [hQdeg] at hpol_Q
    have hf'eq : polarForm' n Q = polarForm' m G := by
      ext u
      have h1 := hasDerivAt_polarForm n Q u
      rw [hf_eq_g] at h1
      exact h1.unique (hasDerivAt_polarForm m G u)
    have hf''eq : polarForm'' n Q = polarForm'' m G := by
      ext u; unfold polarForm''; rw [hf'eq]
    rw [hf_eq_g, hf'eq, hf''eq, hg'0] at hpol_Q
    have hupper : polarForm'' m G θ₀ / polarForm m G θ₀ ≤ -((m : ℝ) ^ 2) := by
      have hn_eq : (n : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast heq
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < polarForm m G θ₀ ^ 2 := sq_pos_of_ne_zero hg0
      have h1 : (n : ℝ) ^ 2 * polarForm m G θ₀ ^ 2 +
          (n : ℝ) * polarForm m G θ₀ * polarForm'' m G θ₀ ≤ 0 := by nlinarith
      have h2 : (n : ℝ) + polarForm'' m G θ₀ / polarForm m G θ₀ ≤ 0 := by
        have hdiv := div_nonpos_of_nonpos_of_nonneg h1 (mul_pos hn_pos hsq_pos).le
        have hrew : ((n : ℝ) ^ 2 * polarForm m G θ₀ ^ 2 +
            (n : ℝ) * polarForm m G θ₀ * polarForm'' m G θ₀) /
            ((n : ℝ) * polarForm m G θ₀ ^ 2) =
            (n : ℝ) + polarForm'' m G θ₀ / polarForm m G θ₀ := by
          field_simp [hn_pos.ne', hg0]
        linarith
      linarith
    have hlower : -((m : ℝ) ^ 2) ≤ polarForm'' m G θ₀ / polarForm m G θ₀ :=
      markov_bound_at_max hg0 hmax
    have hsec_eq : polarForm'' m G θ₀ / polarForm m G θ₀ = -((m : ℝ) ^ 2) :=
      le_antisymm hupper hlower
    have hrigid := markov_rigidity_at_max (by omega : 1 ≤ m) hg0 hg'0 hmax hsec_eq
    refine ⟨polarForm m G θ₀, θ₀, hg0, fun X Y => ?_⟩
    set w : ℂ := (X : ℂ) + (Y : ℂ) * Complex.I
    set r : ℝ := ‖w‖
    set t : ℝ := Complex.arg w
    have hX : X = r * Real.cos t := by
      have := Complex.norm_mul_cos_arg w
      simpa [w, r, t] using this.symm
    have hY : Y = r * Real.sin t := by
      have := Complex.norm_mul_sin_arg w
      simpa [w, r, t] using this.symm
    have hrot1 : X * Real.cos θ₀ - Y * Real.sin θ₀ = r * Real.cos (θ₀ + t) := by
      rw [hX, hY, Real.cos_add]; ring
    have hrot2 : X * Real.sin θ₀ + Y * Real.cos θ₀ = r * Real.sin (θ₀ + t) := by
      rw [hX, hY, Real.sin_add]; ring
    rw [hrot1, hrot2, homogEval_scale]
    have hpol_t : homogEval n Q (Real.cos (θ₀ + t)) (Real.sin (θ₀ + t)) =
        polarForm m G θ₀ * Real.cos (m * t) := by
      change polarForm n Q (θ₀ + t) = _
      rw [hf_eq_g, hrigid t]
    rw [hpol_t, hX, hY, arnoldForm_polar, show 2 * s + m = n by omega]
    ring
  · rintro ⟨c, φ, _, hform⟩
    have hpol_Q : ∀ θ : ℝ, polarForm n Q θ = c * Real.cos (m * (θ - φ)) := by
      intro θ
      have h := hform (Real.cos (θ - φ)) (Real.sin (θ - φ))
      have hc1 : Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ = Real.cos θ := by
        rw [← Real.cos_add, sub_add_cancel]
      have hs1 : Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ = Real.sin θ := by
        rw [show Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ =
          Real.sin (θ - φ) * Real.cos φ + Real.cos (θ - φ) * Real.sin φ by ring,
          ← Real.sin_add, sub_add_cancel]
      rw [hc1, hs1] at h
      have harn := arnoldForm_polar s m 1 (θ - φ)
      simp only [one_mul, one_pow] at harn
      rw [harn] at h
      exact h
    have hQD : ∀ x : ℝ, 0 ≤ (laguerrePoly Q).eval x := by
      refine laguerre_nonneg_of_polar_nonpos fun θ => ?_
      rw [hQdeg, polarForm_cos_laguerre hQdeg hpol_Q θ]
      have hn_eq : (n : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast heq
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [hn_eq, sub_self, mul_zero, zero_mul, zero_sub]
      have hm1 : (0 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by linarith
      have hprod : 0 ≤ c ^ 2 * (((m : ℝ) ^ 2 - 1) * (m : ℝ) ^ 2 * Real.sin ((m : ℝ) * (θ - φ)) ^ 2) :=
        mul_nonneg (sq_nonneg c) (mul_nonneg (mul_nonneg hm1 (sq_nonneg _)) (sq_nonneg _))
      linarith
    intro y
    have h := hQD ((y - z.re) / z.im)
    rw [affineNormalize_laguerre_eval P hz] at h
    have hy : z.re + z.im * ((y - z.re) / z.im) = y := by field_simp [hz.ne']; ring
    rw [hy] at h
    exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos hz)

/-- C5: Quantitative pseudohyperbolic separation lower bound: under the hypotheses of
`cluster_bound` (a real polynomial `P` of degree `n ≥ 2` with `D_P(x) ≥ 0` for all `x ∈ ℝ`, a
multiset `S` of upper-half-plane roots of `P`, and a center `a` with `0 < a.im`), whenever
`n > (n - 2 |S|)^2`, setting `δ = (n - (n - 2 |S|)^2) / (8 |S|)`, at least one root `z ∈ S`
satisfies `ρ(z, a) ≥ 2 δ / (1 + 2 δ + √(1 + 4 δ))`. -/
theorem exists_far_root {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    (hD : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
    {S : Multiset ℂ} (hS : S ≤ (P.map (algebraMap ℝ ℂ)).roots)
    (hUHP : ∀ z ∈ S, 0 < z.im)
    (hgt : (P.natDegree - 2 * S.card) ^ 2 < P.natDegree)
    {a : ℂ} (ha : 0 < a.im) :
    let δ : ℝ :=
      ((P.natDegree : ℝ) - ((P.natDegree : ℝ) - 2 * (S.card : ℝ)) ^ 2) / (8 * (S.card : ℝ))
    ∃ z ∈ S, 2 * δ / (1 + 2 * δ + Real.sqrt (1 + 4 * δ)) ≤ pseudohypDist z a := by
  intro δ
  have hP0 : P ≠ 0 := by intro h; simp [h] at hn
  obtain ⟨_, _, h2S_le, _, _⟩ := real_quad_factorization hP0 hS hUHP
  have hScard_pos : 0 < S.card := by
    by_contra h0
    have hS0 : S.card = 0 := by omega
    rw [hS0, mul_zero, Nat.sub_zero] at hgt
    nlinarith
  have hScard_r : (0 : ℝ) < S.card := Nat.cast_pos.mpr hScard_pos
  have hnum_pos : 0 < (P.natDegree : ℝ) - ((P.natDegree : ℝ) - 2 * (S.card : ℝ)) ^ 2 := by
    have hcast : (((P.natDegree - 2 * S.card) ^ 2 : ℕ) : ℝ) < (P.natDegree : ℝ) := by
      exact_mod_cast hgt
    push_cast [Nat.cast_sub h2S_le] at hcast
    linarith
  have hδ_pos : 0 < δ := div_pos hnum_pos (by positivity)
  set r : ℝ := 2 * δ / (1 + 2 * δ + Real.sqrt (1 + 4 * δ))
  have hsq_pos : 0 < Real.sqrt (1 + 4 * δ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_sq : Real.sqrt (1 + 4 * δ) ^ 2 = 1 + 4 * δ := Real.sq_sqrt (by linarith)
  have hden_pos : 0 < 1 + 2 * δ + Real.sqrt (1 + 4 * δ) := by linarith
  have hr_pos : 0 < r := div_pos (by linarith) hden_pos
  have hr_lt_one : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have h1mr_pos : 0 < 1 - r := by linarith
  have hr_eq_δ : r / (1 - r) ^ 2 = δ := by
    have h1mr : 1 - r = (1 + Real.sqrt (1 + 4 * δ)) / (1 + 2 * δ + Real.sqrt (1 + 4 * δ)) := by
      dsimp only [r]; field_simp [hden_pos.ne']; ring
    rw [h1mr, div_pow]
    dsimp only [r]
    have hsq1 : (1 + Real.sqrt (1 + 4 * δ)) ^ 2 = 2 * (1 + 2 * δ + Real.sqrt (1 + 4 * δ)) := by
      nlinarith [hsq_sq]
    rw [hsq1]
    field_simp [hden_pos.ne']
  by_contra hnone
  push Not at hnone
  have hcb := cluster_bound hn hD hS hUHP ha
  have hterm_lt : ∀ z ∈ S, pseudohypDist z a / (1 - pseudohypDist z a) ^ 2 < δ := by
    intro z hz
    have hρ_nonneg : 0 ≤ pseudohypDist z a := norm_nonneg _
    have hρ_lt_r : pseudohypDist z a < r := hnone z hz
    have h1mρ_pos : 0 < 1 - pseudohypDist z a := by linarith
    rw [← hr_eq_δ]
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1mρ_pos) (sq_pos_of_pos h1mr_pos)]
    have hsq_lt : (1 - r) ^ 2 < (1 - pseudohypDist z a) ^ 2 := by nlinarith
    nlinarith
  have hsum_lt : (S.map fun z => pseudohypDist z a / (1 - pseudohypDist z a) ^ 2).sum <
      (S.card : ℝ) * δ := by
    have haux : ∀ t : Multiset ℂ, t ≠ 0 →
        (∀ z ∈ t, pseudohypDist z a / (1 - pseudohypDist z a) ^ 2 < δ) →
        (t.map fun z => pseudohypDist z a / (1 - pseudohypDist z a) ^ 2).sum < (t.card : ℝ) * δ := by
      intro t
      induction t using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | cons w s ih =>
        intro _ hall
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        by_cases hs0 : s = 0
        · subst hs0
          simpa using hall w (Multiset.mem_cons_self w 0)
        · have h1 := hall w (Multiset.mem_cons_self w s)
          have h2 := ih hs0 fun u hu => hall u (Multiset.mem_cons_of_mem hu)
          linarith
    exact haux S (Multiset.card_pos.mp hScard_pos) hterm_lt
  have h8 : 8 * ((S.card : ℝ) * δ) =
      (P.natDegree : ℝ) - ((P.natDegree : ℝ) - 2 * (S.card : ℝ)) ^ 2 := by
    dsimp only [δ]; field_simp [hScard_r.ne']
  linarith

/-! ### Section 6: Strict bound C7 and positive-coefficient existence C6, C8 -/

/-- C7: Strict Laguerre inequality excludes equality: for a real polynomial `P` of degree `n ≥ 2`
with `D_P(x) > 0` for all `x ∈ ℝ`, if `z` in the upper half-plane has root multiplicity at least
`s ≥ 1`, then `n < (n - 2 s)^2`. -/
theorem strict_multiplicity_bound {P : ℝ[X]} (hn : 2 ≤ P.natDegree)
    (hD : ∀ x : ℝ, 0 < (laguerrePoly P).eval x)
    {z : ℂ} (hz : 0 < z.im) {s : ℕ} (hs : 1 ≤ s)
    (hmult : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z) :
    P.natDegree < (P.natDegree - 2 * s) ^ 2 := by
  have hle := multiplicity_bound hn (fun x => (hD x).le) hz hs hmult
  refine lt_of_le_of_ne hle ?_
  intro heq
  set n := P.natDegree
  set m := n - 2 * s
  have hm2 : 2 ≤ m := by
    by_contra hlt; push Not at hlt
    have : m ≤ 1 := by omega
    have : m ^ 2 ≤ 1 := by nlinarith
    omega
  obtain ⟨c, φ, _, hform⟩ := (endpoint_rigidity hn hz hs hmult heq).mp (fun x => (hD x).le)
  set Q := affineNormalize P z
  have hQdeg : Q.natDegree = n := affineNormalize_natDegree P hz
  have hpol_Q : ∀ θ : ℝ, polarForm n Q θ = c * Real.cos (m * (θ - φ)) := by
    intro θ
    have h := hform (Real.cos (θ - φ)) (Real.sin (θ - φ))
    have hc1 : Real.cos (θ - φ) * Real.cos φ - Real.sin (θ - φ) * Real.sin φ = Real.cos θ := by
      rw [← Real.cos_add, sub_add_cancel]
    have hs1 : Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ = Real.sin θ := by
      rw [show Real.cos (θ - φ) * Real.sin φ + Real.sin (θ - φ) * Real.cos φ =
        Real.sin (θ - φ) * Real.cos φ + Real.cos (θ - φ) * Real.sin φ by ring,
        ← Real.sin_add, sub_add_cancel]
    rw [hc1, hs1] at h
    have harn := arnoldForm_polar s m 1 (θ - φ)
    simp only [one_mul, one_pow] at harn
    rw [harn] at h
    exact h
  have hθ_ex : ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ Real.sin ((m : ℝ) * (θ - φ)) = 0 := by
    by_cases hsinφ : Real.sin φ = 0
    · refine ⟨φ + Real.pi / m, ?_, ?_⟩
      · have hcos_ne : Real.cos φ ≠ 0 := by
          intro hc; have := Real.cos_sq_add_sin_sq φ; rw [hc, hsinφ] at this; norm_num at this
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
        have hlt : Real.pi / m < Real.pi := by
          have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
          exact (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
        rw [Real.sin_add, hsinφ, zero_mul, zero_add]
        exact mul_ne_zero hcos_ne (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
      · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hm_ne, Real.sin_pi]
    · exact ⟨φ, hsinφ, by simp⟩
  rcases hθ_ex with ⟨θ, hsin_ne, hsin_m⟩
  have hpol_id := polar_laguerre_identity (P := Q) hsin_ne
  rw [hQdeg, polarForm_cos_laguerre hQdeg hpol_Q θ] at hpol_id
  have hn_eq : (n : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast heq
  rw [hn_eq, sub_self, hsin_m] at hpol_id
  simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), sub_self] at hpol_id
  have hfac_ne : (Real.sin θ ^ n * (1 + (Real.cos θ / Real.sin θ) ^ 2)) ^ 2 ≠ 0 := by
    have : 0 < 1 + (Real.cos θ / Real.sin θ) ^ 2 := by positivity
    exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero n hsin_ne) this.ne')
  have hDQ0 : (laguerrePoly Q).eval (Real.cos θ / Real.sin θ) = 0 := by
    have : -(Real.sin θ ^ n * (1 + (Real.cos θ / Real.sin θ) ^ 2)) ^ 2 *
        (laguerrePoly Q).eval (Real.cos θ / Real.sin θ) = 0 := hpol_id.symm
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hfac_ne)
  rw [affineNormalize_laguerre_eval P hz] at hDQ0
  have hDP0 : (laguerrePoly P).eval (z.re + z.im * (Real.cos θ / Real.sin θ)) = 0 :=
    (mul_eq_zero.mp hDQ0).resolve_left (pow_ne_zero 2 hz.ne')
  exact absurd hDP0 (hD _).ne'

private def reImPoly : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | m + 1 =>
    let p := reImPoly m
    (X * p.1 - p.2, X * p.2 + p.1)

private lemma reImPoly_deg : ∀ m : ℕ,
    (reImPoly m).1.Monic ∧ (reImPoly m).1.natDegree = m ∧
      (m = 0 ∧ (reImPoly m).2 = 0 ∨ 1 ≤ m ∧ (reImPoly m).2.natDegree ≤ m - 1)
  | 0 => ⟨monic_one, natDegree_one, Or.inl ⟨rfl, rfl⟩⟩
  | m + 1 => by
    obtain ⟨hmon, hdeg1, hdeg2⟩ := reImPoly_deg m
    have hlt2 : (reImPoly m).2.degree < (X * (reImPoly m).1).degree := by
      have hX1 : (X * (reImPoly m).1).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X, degree_eq_natDegree hmon.ne_zero, hdeg1]
        change WithBot.some (1 : ℕ) + WithBot.some m = WithBot.some (m + 1)
        rw [← WithBot.coe_add]
        exact congrArg WithBot.some (by omega)
      rw [hX1]
      rcases hdeg2 with ⟨rfl, h0⟩ | ⟨hm1, hle⟩
      · simp [h0]
      · by_cases h20 : (reImPoly m).2 = 0
        · simp [h20]
        · rw [degree_eq_natDegree h20]
          exact WithBot.coe_lt_coe.mpr (show (reImPoly m).2.natDegree < m + 1 by omega)
    have hmon' : (X * (reImPoly m).1 - (reImPoly m).2).Monic :=
      (monic_X.mul hmon).sub_of_left hlt2
    have hdeg1' : (X * (reImPoly m).1 - (reImPoly m).2).natDegree = m + 1 := by
      have hX1 : (X * (reImPoly m).1).natDegree = m + 1 := by
        rw [monic_X.natDegree_mul hmon, natDegree_X, hdeg1]; omega
      have hlt2' : (reImPoly m).2.natDegree < (X * (reImPoly m).1).natDegree := by
        rw [hX1]
        rcases hdeg2 with ⟨_, h0⟩ | ⟨_, hle⟩
        · simp [h0]
        · omega
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), hX1]
    have hdeg2' : (X * (reImPoly m).2 + (reImPoly m).1).natDegree ≤ m := by
      refine natDegree_add_le _ _ |>.trans (max_le ?_ (le_of_eq hdeg1))
      rcases hdeg2 with ⟨_, h0⟩ | ⟨hm1, hle⟩
      · simp [h0]
      · exact (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    exact ⟨hmon', hdeg1', Or.inr ⟨Nat.succ_pos m, by
      change (X * (reImPoly m).2 + (reImPoly m).1).natDegree ≤ m
      exact hdeg2'⟩⟩

private lemma reImPoly_deriv : ∀ m : ℕ,
    (X ^ 2 + 1) * derivative (reImPoly m).1 = C (m : ℝ) * (X * (reImPoly m).1 + (reImPoly m).2) ∧
    (X ^ 2 + 1) * derivative (reImPoly m).2 = C (m : ℝ) * (X * (reImPoly m).2 - (reImPoly m).1)
  | 0 => by simp [reImPoly]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := reImPoly_deriv m
    simp only [reImPoly, derivative_sub, derivative_add, derivative_mul, derivative_X, one_mul,
      Nat.cast_add, Nat.cast_one, C_add, C_1]
    constructor
    · calc (X ^ 2 + 1) * ((reImPoly m).1 + X * derivative (reImPoly m).1 - derivative (reImPoly m).2)
          = (X ^ 2 + 1) * (reImPoly m).1 + X * ((X ^ 2 + 1) * derivative (reImPoly m).1) -
              (X ^ 2 + 1) * derivative (reImPoly m).2 := by ring
        _ = (X ^ 2 + 1) * (reImPoly m).1 +
              X * (C (m : ℝ) * (X * (reImPoly m).1 + (reImPoly m).2)) -
              C (m : ℝ) * (X * (reImPoly m).2 - (reImPoly m).1) := by rw [h1, h2]
        _ = (C (m : ℝ) + 1) * (X * (X * (reImPoly m).1 - (reImPoly m).2) +
              (X * (reImPoly m).2 + (reImPoly m).1)) := by ring
    · calc (X ^ 2 + 1) * ((reImPoly m).2 + X * derivative (reImPoly m).2 + derivative (reImPoly m).1)
          = (X ^ 2 + 1) * (reImPoly m).2 + X * ((X ^ 2 + 1) * derivative (reImPoly m).2) +
              (X ^ 2 + 1) * derivative (reImPoly m).1 := by ring
        _ = (X ^ 2 + 1) * (reImPoly m).2 +
              X * (C (m : ℝ) * (X * (reImPoly m).2 - (reImPoly m).1)) +
              C (m : ℝ) * (X * (reImPoly m).1 + (reImPoly m).2) := by rw [h1, h2]
        _ = (C (m : ℝ) + 1) * (X * (X * (reImPoly m).2 + (reImPoly m).1) -
              (X * (reImPoly m).1 - (reImPoly m).2)) := by ring

private lemma reImPoly_sq_sum (x : ℝ) : ∀ m : ℕ,
    ((reImPoly m).1.eval x) ^ 2 + ((reImPoly m).2.eval x) ^ 2 = (x ^ 2 + 1) ^ m
  | 0 => by simp [reImPoly]
  | m + 1 => by
    have ih := reImPoly_sq_sum x m
    simp only [reImPoly, eval_sub, eval_add, eval_mul, eval_X]
    rw [pow_succ (x ^ 2 + 1) m, ← ih]
    ring

private lemma reImPoly_map_complex : ∀ m : ℕ,
    (reImPoly m).1.map (algebraMap ℝ ℂ) + C Complex.I * (reImPoly m).2.map (algebraMap ℝ ℂ) =
      (X + C Complex.I) ^ m ∧
    (reImPoly m).1.map (algebraMap ℝ ℂ) - C Complex.I * (reImPoly m).2.map (algebraMap ℝ ℂ) =
      (X - C Complex.I) ^ m
  | 0 => by simp [reImPoly]
  | m + 1 => by
    obtain ⟨h1, h2⟩ := reImPoly_map_complex m
    simp only [reImPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, pow_succ']
    have hI2 : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
    constructor
    · rw [← h1]; linear_combination -((reImPoly m).2.map (algebraMap ℝ ℂ) * hI2)
    · rw [← h2]; linear_combination -((reImPoly m).2.map (algebraMap ℝ ℂ) * hI2)

private lemma arnoldPoly_laguerre {m s : ℕ} (hs : 1 ≤ s) :
    let P₀ : ℝ[X] := (X ^ 2 + 1) ^ s * (reImPoly m).1
    let n := m + 2 * s
    P₀.Monic ∧ P₀.natDegree = n ∧
    (∀ x : ℝ, (x ^ 2 + 1) ^ 2 * (laguerrePoly P₀).eval x =
      (x ^ 2 + 1) ^ (2 * s) *
        ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)) * ((reImPoly m).1.eval x) ^ 2 +
          ((n : ℝ) - 1) * (m : ℝ) ^ 2 * ((reImPoly m).2.eval x) ^ 2)) ∧
    (1 ≤ m → (P₀.map (algebraMap ℝ ℂ)).rootMultiplicity Complex.I = s) := by
  set R : ℝ[X] := X ^ 2 + 1
  set re : ℝ[X] := (reImPoly m).1
  set im : ℝ[X] := (reImPoly m).2
  set P₀ : ℝ[X] := R ^ s * re
  set n := m + 2 * s
  have hR_mon : R.Monic := by
    have h : (1 : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by rw [degree_X_pow]; simp
    exact (monic_X_pow 2).add_of_left h
  have hR_deg : R.natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  obtain ⟨hre_mon, hre_deg, _⟩ := reImPoly_deg m
  have hP0_mon : P₀.Monic := (hR_mon.pow s).mul hre_mon
  have hP0_deg : P₀.natDegree = n := by
    rw [hR_mon.pow s |>.natDegree_mul hre_mon, hR_mon.natDegree_pow, hR_deg, hre_deg]
    omega
  obtain ⟨hd_re, hd_im⟩ := reImPoly_deriv m
  have hd_R : derivative R = C 2 * X := by
    dsimp only [R]; simp [derivative_pow, C_ofNat]
  have hR_P0' : R * derivative P₀ = R ^ s * (C (n : ℝ) * X * re + C (m : ℝ) * im) := by
    have hpow : R * R ^ (s - 1) = R ^ s := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs]
    have h1 : derivative P₀ =
        C (s : ℝ) * R ^ (s - 1) * (C 2 * X) * re + R ^ s * derivative re := by
      dsimp only [P₀]
      rw [derivative_mul, derivative_pow, hd_R]
    calc R * derivative P₀
        = C (2 * (s : ℝ)) * (R * R ^ (s - 1)) * X * re + R ^ s * (R * derivative re) := by
          rw [h1, C_mul, C_ofNat]; ring
      _ = C (2 * (s : ℝ)) * R ^ s * X * re +
            R ^ s * (C (m : ℝ) * (X * re + im)) := by rw [hpow, hd_re]
      _ = R ^ s * (C (n : ℝ) * X * re + C (m : ℝ) * im) := by
          have hnC : C (n : ℝ) = C (m : ℝ) + C (2 * (s : ℝ)) := by
            simp [n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [hnC]; ring
  have hR2_P0'' : R ^ 2 * derivative (derivative P₀) =
      R ^ s * (C (2 * (s : ℝ) - 2) * X * (C (n : ℝ) * X * re + C (m : ℝ) * im) +
        C (n : ℝ) * R * re +
        C (n : ℝ) * C (m : ℝ) * X * (X * re + im) +
        C (m : ℝ) ^ 2 * (X * im - re)) := by
    have hdiff := congrArg derivative hR_P0'
    conv_lhs at hdiff => rw [derivative_mul, hd_R]
    conv_rhs at hdiff => rw [derivative_mul, derivative_pow, hd_R]
    have hpow : R * R ^ (s - 1) = R ^ s := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hs]
    have hRmul := congrArg (fun p => R * p) hdiff
    have h2X : R * (C 2 * X * derivative P₀ + R * derivative (derivative P₀)) =
        C 2 * X * (R * derivative P₀) + R ^ 2 * derivative (derivative P₀) := by ring
    rw [h2X, hR_P0'] at hRmul
    have hRHS : R * (C (s : ℝ) * R ^ (s - 1) * (C 2 * X) *
          (C (n : ℝ) * X * re + C (m : ℝ) * im) +
        R ^ s * derivative (C (n : ℝ) * X * re + C (m : ℝ) * im)) =
        R ^ s * (C (2 * (s : ℝ)) * X * (C (n : ℝ) * X * re + C (m : ℝ) * im) +
          C (n : ℝ) * R * re + C (n : ℝ) * X * (R * derivative re) +
          C (m : ℝ) * (R * derivative im)) := by
      have hd_in : derivative (C (n : ℝ) * X * re + C (m : ℝ) * im) =
          C (n : ℝ) * re + C (n : ℝ) * X * derivative re + C (m : ℝ) * derivative im := by
        simp [derivative_add, derivative_mul, derivative_X]
      rw [hd_in]
      calc R * (C (s : ℝ) * R ^ (s - 1) * (C 2 * X) *
              (C (n : ℝ) * X * re + C (m : ℝ) * im) +
            R ^ s * (C (n : ℝ) * re + C (n : ℝ) * X * derivative re +
              C (m : ℝ) * derivative im))
          = C (2 * (s : ℝ)) * (R * R ^ (s - 1)) * X *
              (C (n : ℝ) * X * re + C (m : ℝ) * im) +
            R ^ s * (C (n : ℝ) * R * re + C (n : ℝ) * X * (R * derivative re) +
              C (m : ℝ) * (R * derivative im)) := by rw [C_mul, C_ofNat]; ring
        _ = _ := by rw [hpow]; ring
    rw [hRHS, hd_re, hd_im] at hRmul
    have hCsub : C (2 * (s : ℝ) - 2) = C (2 * (s : ℝ)) - C 2 := by rw [C_sub]
    rw [hCsub]
    linear_combination hRmul
  refine ⟨hP0_mon, hP0_deg, fun x => ?_, fun hm1 => ?_⟩
  · have h1 := congrArg (Polynomial.eval x) hR_P0'
    have h2 := congrArg (Polynomial.eval x) hR2_P0''
    simp only [eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one, R, P₀] at h1 h2
    unfold laguerrePoly
    rw [hP0_deg]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_add, eval_X, eval_one, P₀, R]
    have hn_r : (n : ℝ) = (m : ℝ) + 2 * (s : ℝ) := by simp [n]
    have hcalc : (x ^ 2 + 1) ^ 2 *
        (((n : ℝ) - 1) * (derivative P₀).eval x ^ 2 -
          (n : ℝ) * ((x ^ 2 + 1) ^ s * re.eval x) * (derivative (derivative P₀)).eval x) =
        ((n : ℝ) - 1) * ((x ^ 2 + 1) * (derivative P₀).eval x) ^ 2 -
          (n : ℝ) * ((x ^ 2 + 1) ^ s * re.eval x) *
            ((x ^ 2 + 1) ^ 2 * (derivative (derivative P₀)).eval x) := by ring
    rw [hcalc, h1, h2]
    have hpow2 : ((x ^ 2 + 1) ^ s) ^ 2 = (x ^ 2 + 1) ^ (2 * s) := by
      rw [← pow_mul, mul_comm]
    rw [← hpow2, hn_r]
    ring
  · have hmap : P₀.map (algebraMap ℝ ℂ) =
        ((X - C Complex.I) ^ s * (X + C Complex.I) ^ s) * (re.map (algebraMap ℝ ℂ)) := by
      dsimp only [P₀, R]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]
      have hfac : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) := by
        have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
          rw [sq, ← C_mul, Complex.I_mul_I, C_neg, C_1]
        rw [show (X - C Complex.I) * (X + C Complex.I) = X ^ 2 - (C Complex.I) ^ 2 by ring,
          hI2, sub_neg_eq_add]
      rw [hfac, mul_pow]
    have hne : P₀.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hP0_mon.ne_zero
    rw [hmap] at hne ⊢
    rw [rootMultiplicity_mul hne, rootMultiplicity_mul (left_ne_zero_of_mul hne),
      rootMultiplicity_X_sub_C_pow]
    have hplus : (X + C Complex.I : ℂ[X]).eval Complex.I ≠ 0 := by
      simp only [eval_add, eval_X, eval_C]
      intro h
      have := congrArg Complex.im h
      simp at this
    have hrm1 : rootMultiplicity Complex.I ((X + C Complex.I : ℂ[X]) ^ s) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      exact fun h => absurd (by simpa [IsRoot, eval_pow] using h) (pow_ne_zero s hplus)
    have hreI : (re.map (algebraMap ℝ ℂ)).eval Complex.I ≠ 0 := by
      obtain ⟨hc1, hc2⟩ := reImPoly_map_complex m
      have h2re : C (2 : ℂ) * re.map (algebraMap ℝ ℂ) =
          (X + C Complex.I) ^ m + (X - C Complex.I) ^ m := by
        dsimp only [re]
        rw [C_ofNat, ← hc1, ← hc2]
        ring
      have hev := congrArg (Polynomial.eval Complex.I) h2re
      simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_sub, sub_self,
        zero_pow (by omega : m ≠ 0), add_zero] at hev
      intro h0
      rw [h0, mul_zero] at hev
      have h2I : Complex.I + Complex.I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      exact pow_ne_zero m h2I hev.symm
    have hrm2 : rootMultiplicity Complex.I (re.map (algebraMap ℝ ℂ)) = 0 := by
      rw [rootMultiplicity_eq_zero_iff]
      exact fun h => absurd h hreI
    rw [hrm1, hrm2, add_zero, add_zero]

private lemma exists_taylor_posCoeff {P₀ : ℝ[X]} (hmon : P₀.Monic) :
    ∃ L : ℝ, ∀ k ≤ P₀.natDegree, 0 < (Polynomial.taylor L P₀).coeff k := by
  have hsingle : ∀ k ≤ P₀.natDegree, ∃ L₀ : ℝ, ∀ L ≥ L₀, 0 < (hasseDeriv k P₀).eval L := by
    intro k hk
    have hdeg_le : (hasseDeriv k P₀).natDegree ≤ P₀.natDegree - k :=
      natDegree_hasseDeriv_le P₀ k
    have htop : (hasseDeriv k P₀).coeff (P₀.natDegree - k) = (P₀.natDegree.choose k : ℝ) := by
      rw [hasseDeriv_coeff, Nat.sub_add_cancel hk, hmon.coeff_natDegree, mul_one]
    have htop_pos : (0 : ℝ) < (P₀.natDegree.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hdeg_eq : (hasseDeriv k P₀).natDegree = P₀.natDegree - k := by
      refine le_antisymm hdeg_le (le_natDegree_of_ne_zero ?_)
      rw [htop]; exact htop_pos.ne'
    have hlc_pos : 0 < (hasseDeriv k P₀).leadingCoeff := by
      rw [leadingCoeff, hdeg_eq, htop]; exact htop_pos
    by_cases hkn : k = P₀.natDegree
    · subst hkn
      refine ⟨0, fun L _ => ?_⟩
      have h0 : (hasseDeriv P₀.natDegree P₀).natDegree = 0 := by rw [hdeg_eq, Nat.sub_self]
      rw [eq_C_of_natDegree_eq_zero h0, eval_C]
      have : (hasseDeriv P₀.natDegree P₀).coeff 0 = (hasseDeriv P₀.natDegree P₀).leadingCoeff := by
        rw [leadingCoeff, h0]
      rw [this]; exact hlc_pos
    · have hpos_deg : 0 < (hasseDeriv k P₀).degree := by
        have hne : hasseDeriv k P₀ ≠ 0 := by
          intro h0; rw [h0, leadingCoeff_zero] at hlc_pos; exact lt_irrefl 0 hlc_pos
        rw [degree_eq_natDegree hne, hdeg_eq]
        exact WithBot.coe_lt_coe.mpr (show 0 < P₀.natDegree - k by omega)
      have ht := (hasseDeriv k P₀).tendsto_atTop_of_leadingCoeff_nonneg hpos_deg hlc_pos.le
      rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht 1) with ⟨L₀, hL₀⟩
      exact ⟨L₀, fun L hL => lt_of_lt_of_le zero_lt_one (hL₀ L hL)⟩
  have hall : ∀ s : Finset ℕ, (∀ k ∈ s, ∃ L₀ : ℝ, ∀ L ≥ L₀, 0 < (hasseDeriv k P₀).eval L) →
      ∃ L : ℝ, ∀ k ∈ s, ∀ M ≥ L, 0 < (hasseDeriv k P₀).eval M := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
    | insert a t ha ih =>
      intro h
      obtain ⟨La, hLa⟩ := h a (Finset.mem_insert_self a t)
      obtain ⟨Lt, hLt⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
      refine ⟨max La Lt, fun k hk M hM => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hkt
      · exact hLa M (le_trans (le_max_left _ _) hM)
      · exact hLt k hkt M (le_trans (le_max_right _ _) hM)
  obtain ⟨L, hL⟩ := hall (Finset.range (P₀.natDegree + 1))
    (fun k hk => hsingle k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  refine ⟨L, fun k hk => ?_⟩
  rw [Polynomial.taylor_coeff]
  exact hL k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) L le_rfl

private lemma taylor_laguerre_eval (P₀ : ℝ[X]) (L x : ℝ) :
    (laguerrePoly (Polynomial.taylor L P₀)).eval x = (laguerrePoly P₀).eval (x + L) := by
  have h1 : derivative (Polynomial.taylor L P₀) = Polynomial.taylor L (derivative P₀) := by
    rw [Polynomial.taylor_apply, Polynomial.taylor_apply, derivative_comp]
    simp [derivative_add, derivative_X]
  have h2 : derivative (derivative (Polynomial.taylor L P₀)) =
      Polynomial.taylor L (derivative (derivative P₀)) := by
    rw [h1, Polynomial.taylor_apply, Polynomial.taylor_apply, derivative_comp]
    simp [derivative_add, derivative_X]
  unfold laguerrePoly
  rw [Polynomial.natDegree_taylor, h2, h1]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]

private lemma taylor_rootMultiplicity (P₀ : ℝ[X]) (L : ℝ) (z : ℂ) :
    ((Polynomial.taylor L P₀).map (algebraMap ℝ ℂ)).rootMultiplicity (z - (L : ℂ)) =
      (P₀.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hmap : (Polynomial.taylor L P₀).map (algebraMap ℝ ℂ) =
      (P₀.map (algebraMap ℝ ℂ)).comp (C (1 : ℂ) * X + C (L : ℂ)) := by
    rw [Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C, C_1, one_mul]
    rfl
  rw [hmap]
  have h := Polynomial.rootMultiplicity_comp_C_mul_X_add_C
    (P₀.map (algebraMap ℝ ℂ)) (1 : ℂ) (L : ℂ) (z - (L : ℂ)) isUnit_one
  simpa [one_mul, sub_add_cancel] using h

/-- C6: Sharp existence with strictly positive coefficients under `D_P ≥ 0`: for `n ≥ 2` and
`1 ≤ s ≤ n / 2`, a degree-`n` real polynomial with all coefficients strictly positive, `D_P ≥ 0`
on `ℝ`, and an upper-half-plane root of exact multiplicity `s` exists if and only if
`n ≤ (n - 2 s)^2`. -/
theorem exists_posCoeff_nonneg_iff {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (h2s : 2 * s ≤ n) :
    (∃ P : ℝ[X], P.natDegree = n ∧
      (∀ k ≤ n, 0 < P.coeff k) ∧
      (∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x) ∧
      ∃ z : ℂ, 0 < z.im ∧ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z = s) ↔
    n ≤ (n - 2 * s) ^ 2 := by
  constructor
  · rintro ⟨P, hdeg, _, hD, z, hz, hmult⟩
    rw [← hdeg]
    exact multiplicity_bound (by omega) hD hz hs (le_of_eq hmult.symm)
  · intro hle
    set m := n - 2 * s
    have hnm : m + 2 * s = n := Nat.sub_add_cancel h2s
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hle; norm_num at hle; omega
    set P₀ : ℝ[X] := (X ^ 2 + 1) ^ s * (reImPoly m).1
    obtain ⟨hmon, hdeg0, hlag0, hmult0⟩ := arnoldPoly_laguerre (m := m) hs
    rw [hnm] at hdeg0
    obtain ⟨L, hL⟩ := exists_taylor_posCoeff hmon
    refine ⟨Polynomial.taylor L P₀, by rw [Polynomial.natDegree_taylor, hdeg0],
      fun k hk => hL k (by omega), fun x => ?_, Complex.I - (L : ℂ), by simp, ?_⟩
    · rw [taylor_laguerre_eval]
      have h := hlag0 (x + L)
      rw [hnm] at h
      have hpos : 0 < ((x + L) ^ 2 + 1) ^ 2 := by positivity
      have hfac : 0 ≤ ((x + L) ^ 2 + 1) ^ (2 * s) := by positivity
      have hm2_ge : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hle
      have hn1_ge : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hrhs : 0 ≤ ((x + L) ^ 2 + 1) ^ (2 * s) *
          ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)) * ((reImPoly m).1.eval (x + L)) ^ 2 +
            ((n : ℝ) - 1) * (m : ℝ) ^ 2 * ((reImPoly m).2.eval (x + L)) ^ 2) := by
        refine mul_nonneg hfac (add_nonneg ?_ ?_)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
        · exact mul_nonneg (mul_nonneg hn1_ge (sq_nonneg _)) (sq_nonneg _)
      nlinarith
    · rw [taylor_rootMultiplicity]
      exact hmult0 hm1

/-- C8: Sharp existence with strictly positive coefficients under strict `D_P > 0`: for `n ≥ 2`
and `1 ≤ s ≤ n / 2`, a degree-`n` real polynomial with all coefficients strictly positive,
`D_P > 0` everywhere on `ℝ`, and an upper-half-plane root of exact multiplicity `s` exists if
and only if `n < (n - 2 s)^2`. -/
theorem exists_posCoeff_strict_iff {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (h2s : 2 * s ≤ n) :
    (∃ P : ℝ[X], P.natDegree = n ∧
      (∀ k ≤ n, 0 < P.coeff k) ∧
      (∀ x : ℝ, 0 < (laguerrePoly P).eval x) ∧
      ∃ z : ℂ, 0 < z.im ∧ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z = s) ↔
    n < (n - 2 * s) ^ 2 := by
  constructor
  · rintro ⟨P, hdeg, _, hD, z, hz, hmult⟩
    rw [← hdeg]
    exact strict_multiplicity_bound (by omega) hD hz hs (le_of_eq hmult.symm)
  · intro hlt
    set m := n - 2 * s
    have hnm : m + 2 * s = n := Nat.sub_add_cancel h2s
    have hm1 : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hlt; simp at hlt
    set P₀ : ℝ[X] := (X ^ 2 + 1) ^ s * (reImPoly m).1
    obtain ⟨hmon, hdeg0, hlag0, hmult0⟩ := arnoldPoly_laguerre (m := m) hs
    rw [hnm] at hdeg0
    obtain ⟨L, hL⟩ := exists_taylor_posCoeff hmon
    refine ⟨Polynomial.taylor L P₀, by rw [Polynomial.natDegree_taylor, hdeg0],
      fun k hk => hL k (by omega), fun x => ?_, Complex.I - (L : ℂ), by simp, ?_⟩
    · rw [taylor_laguerre_eval]
      have h := hlag0 (x + L)
      rw [hnm] at h
      have hpos : 0 < ((x + L) ^ 2 + 1) ^ 2 := by positivity
      have hfac : 0 < ((x + L) ^ 2 + 1) ^ (2 * s) := by positivity
      have hm2_gt : (n : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast hlt
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      have hc1 : 0 < (n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)) := mul_pos hn_pos (by linarith)
      have hc2 : 0 < ((n : ℝ) - 1) * (m : ℝ) ^ 2 := mul_pos hn1_pos hm_pos
      have hsq_sum : ((reImPoly m).1.eval (x + L)) ^ 2 + ((reImPoly m).2.eval (x + L)) ^ 2 =
          ((x + L) ^ 2 + 1) ^ m := reImPoly_sq_sum (x + L) m
      have hsum_pos : 0 < ((reImPoly m).1.eval (x + L)) ^ 2 + ((reImPoly m).2.eval (x + L)) ^ 2 := by
        rw [hsq_sum]; positivity
      have hrhs_pos : 0 < ((x + L) ^ 2 + 1) ^ (2 * s) *
          ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)) * ((reImPoly m).1.eval (x + L)) ^ 2 +
            ((n : ℝ) - 1) * (m : ℝ) ^ 2 * ((reImPoly m).2.eval (x + L)) ^ 2) := by
        refine mul_pos hfac ?_
        have hmin_pos : 0 < min ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ))) (((n : ℝ) - 1) * (m : ℝ) ^ 2) :=
          lt_min hc1 hc2
        have hge : min ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ))) (((n : ℝ) - 1) * (m : ℝ) ^ 2) *
            (((reImPoly m).1.eval (x + L)) ^ 2 + ((reImPoly m).2.eval (x + L)) ^ 2) ≤
            (n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)) * ((reImPoly m).1.eval (x + L)) ^ 2 +
              ((n : ℝ) - 1) * (m : ℝ) ^ 2 * ((reImPoly m).2.eval (x + L)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)))
            (((n : ℝ) - 1) * (m : ℝ) ^ 2)) (sq_nonneg ((reImPoly m).1.eval (x + L)))
          have h2 := mul_le_mul_of_nonneg_right (min_le_right ((n : ℝ) * ((m : ℝ) ^ 2 - (n : ℝ)))
            (((n : ℝ) - 1) * (m : ℝ) ^ 2)) (sq_nonneg ((reImPoly m).2.eval (x + L)))
          linarith
        exact lt_of_lt_of_le (mul_pos hmin_pos hsum_pos) hge
      nlinarith
    · rw [taylor_rootMultiplicity]
      exact hmult0 hm1

end HessianRigidity

end
