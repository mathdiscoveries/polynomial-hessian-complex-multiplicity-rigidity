/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sanity tests of the specification

Witnesses for the hypotheses of the compared theorems, and affirmative and negative tests of every
definition. No test uses a theorem stated in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

noncomputable section

namespace HessianRigidity.Sanity

open HessianRigidity

/-! ### Elementary witness computations -/

private def quarticP : ℝ[X] := X ^ 4 - 1

private lemma quarticP_natDegree : quarticP.natDegree = 4 := by
  unfold quarticP
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private lemma quarticP_laguerre (x : ℝ) : (laguerrePoly quarticP).eval x = 48 * x ^ 2 := by
  unfold laguerrePoly
  rw [quarticP_natDegree]
  unfold quarticP
  simp only [derivative_sub, derivative_pow, derivative_X, derivative_one, mul_one, sub_zero,
    derivative_mul, derivative_C, zero_mul, zero_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X, eval_one]
  ring

private lemma quarticP_rootMult_I :
    1 ≤ (quarticP.map (algebraMap ℝ ℂ)).rootMultiplicity Complex.I := by
  have hne : quarticP.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [quarticP] at h0
  rw [Nat.succ_le_iff, rootMultiplicity_pos hne]
  simp only [IsRoot, quarticP, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, eval_sub, eval_pow, eval_X, eval_one]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [hI4, sub_self]

private def sexticP : ℝ[X] := X ^ 6 - X ^ 4 + X ^ 2 - 1

private lemma sexticP_natDegree : sexticP.natDegree = 6 := by
  unfold sexticP
  have hrew : (X ^ 6 - X ^ 4 + X ^ 2 - 1 : ℝ[X]) = X ^ 6 + (-X ^ 4 + X ^ 2 - 1) := by ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 6
  · rw [natDegree_X_pow]
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by simp))
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [natDegree_neg, natDegree_X_pow]; norm_num
    · rw [natDegree_X_pow]; norm_num

private lemma sexticP_laguerre_pos (x : ℝ) : 0 < (laguerrePoly sexticP).eval x := by
  have heq : (laguerrePoly sexticP).eval x =
      (6 * x ^ 4 - 16 * x ^ 2 + 6) ^ 2 / 3 + 224 * x ^ 4 / 3 := by
    unfold laguerrePoly
    rw [sexticP_natDegree]
    unfold sexticP
    simp only [derivative_sub, derivative_add, derivative_pow, derivative_X, derivative_one,
      mul_one, sub_zero, derivative_mul, derivative_C, zero_mul, zero_add, eval_sub, eval_add,
      eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  rw [heq]
  by_cases hx : x = 0
  · subst hx; norm_num
  · have hx4 : 0 < x ^ 4 := by positivity
    nlinarith [sq_nonneg (6 * x ^ 4 - 16 * x ^ 2 + 6)]

private def rootZ1 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

private def rootZ2 : ℂ := ((-(1 / Real.sqrt 2) : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

private lemma rootZ1_im : 0 < rootZ1.im := by
  unfold rootZ1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add]
  positivity

private lemma rootZ2_im : 0 < rootZ2.im := by
  unfold rootZ2
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, mul_one, zero_add]
  positivity

private lemma rootZ1_ne_rootZ2 : rootZ1 ≠ rootZ2 := by
  intro h
  have hre := congrArg Complex.re h
  unfold rootZ1 rootZ2 at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero] at hre
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

private lemma sexticP_map_ne_zero : sexticP.map (algebraMap ℝ ℂ) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [sexticP] at h0

private lemma sexticP_isRoot_z1 : (sexticP.map (algebraMap ℝ ℂ)).IsRoot rootZ1 := by
  have hfac : sexticP.map (algebraMap ℝ ℂ) = (X ^ 2 - 1) * (X ^ 4 + 1) := by
    unfold sexticP
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    ring
  rw [IsRoot, hfac, eval_mul, eval_add, eval_pow, eval_X, eval_one]
  have hsq : rootZ1 ^ 2 = Complex.I := by
    unfold rootZ1
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    field_simp [hsne]
    rw [hs2]
    linear_combination Complex.I_sq
  have h4 : rootZ1 ^ 4 + 1 = 0 := by
    calc rootZ1 ^ 4 + 1 = (rootZ1 ^ 2) ^ 2 + 1 := by ring
      _ = Complex.I ^ 2 + 1 := by rw [hsq]
      _ = 0 := by rw [Complex.I_sq]; ring
  rw [h4, mul_zero]

private lemma sexticP_isRoot_z2 : (sexticP.map (algebraMap ℝ ℂ)).IsRoot rootZ2 := by
  have hfac : sexticP.map (algebraMap ℝ ℂ) = (X ^ 2 - 1) * (X ^ 4 + 1) := by
    unfold sexticP
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    ring
  rw [IsRoot, hfac, eval_mul, eval_add, eval_pow, eval_X, eval_one]
  have hsq : rootZ2 ^ 2 = -Complex.I := by
    unfold rootZ2
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hsne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    push_cast
    field_simp [hsne]
    rw [hs2]
    linear_combination Complex.I_sq
  have h4 : rootZ2 ^ 4 + 1 = 0 := by
    calc rootZ2 ^ 4 + 1 = (rootZ2 ^ 2) ^ 2 + 1 := by ring
      _ = (-Complex.I) ^ 2 + 1 := by rw [hsq]
      _ = 0 := by rw [neg_sq, Complex.I_sq]; ring
  rw [h4, mul_zero]

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- The hypotheses of `laguerre_nonneg_iff_hessianDet_nonpos` are satisfiable. -/
theorem laguerre_nonneg_iff_hessianDet_nonpos_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree), True :=
  ⟨quarticP, by rw [quarticP_natDegree]; norm_num, trivial⟩

/-- The hypotheses of `cluster_bound` are satisfiable. -/
theorem cluster_bound_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree) (_ : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
      (S : Multiset ℂ) (_ : S ≤ (P.map (algebraMap ℝ ℂ)).roots) (_ : ∀ z ∈ S, 0 < z.im)
      (a : ℂ) (_ : 0 < a.im), True := by
  refine ⟨quarticP, by rw [quarticP_natDegree]; norm_num,
    fun x => by rw [quarticP_laguerre]; positivity,
    {Complex.I}, ?_, fun z hz => by rw [Multiset.mem_singleton.mp hz]; simp,
    Complex.I, by simp, trivial⟩
  rw [Multiset.le_iff_count]
  intro w
  rw [Polynomial.count_roots]
  by_cases hw : w = Complex.I
  · subst hw; simpa using quarticP_rootMult_I
  · simp [hw]

/-- The hypotheses of `multiplicity_bound` are satisfiable. -/
theorem multiplicity_bound_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree) (_ : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
      (z : ℂ) (_ : 0 < z.im) (s : ℕ) (_ : 1 ≤ s)
      (_ : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z), True :=
  ⟨quarticP, by rw [quarticP_natDegree]; norm_num,
    fun x => by rw [quarticP_laguerre]; positivity,
    Complex.I, by simp, 1, le_rfl, quarticP_rootMult_I, trivial⟩

/-- The hypotheses of `endpoint_rigidity` are satisfiable. -/
theorem endpoint_rigidity_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree) (z : ℂ) (_ : 0 < z.im) (s : ℕ) (_ : 1 ≤ s)
      (_ : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z)
      (_ : P.natDegree = (P.natDegree - 2 * s) ^ 2), True :=
  ⟨quarticP, by rw [quarticP_natDegree]; norm_num, Complex.I, by simp, 1, le_rfl,
    quarticP_rootMult_I, by rw [quarticP_natDegree]; norm_num, trivial⟩

/-- The hypotheses of `exists_far_root` are satisfiable. -/
theorem exists_far_root_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree) (_ : ∀ x : ℝ, 0 ≤ (laguerrePoly P).eval x)
      (S : Multiset ℂ) (_ : S ≤ (P.map (algebraMap ℝ ℂ)).roots) (_ : ∀ z ∈ S, 0 < z.im)
      (_ : (P.natDegree - 2 * S.card) ^ 2 < P.natDegree)
      (a : ℂ) (_ : 0 < a.im), True := by
  refine ⟨sexticP, by rw [sexticP_natDegree]; norm_num,
    fun x => (sexticP_laguerre_pos x).le,
    {rootZ1, rootZ2}, ?_, ?_, ?_, Complex.I, by simp, trivial⟩
  · rw [Multiset.le_iff_count]
    intro w
    rw [Polynomial.count_roots]
    by_cases h1 : w = rootZ1
    · subst h1
      have hne : rootZ1 ≠ rootZ2 := rootZ1_ne_rootZ2
      have hcnt : Multiset.count rootZ1 ({rootZ1, rootZ2} : Multiset ℂ) = 1 := by
        simp [hne]
      rw [hcnt, Nat.succ_le_iff, rootMultiplicity_pos sexticP_map_ne_zero]
      exact sexticP_isRoot_z1
    · by_cases h2 : w = rootZ2
      · subst h2
        have hcnt : Multiset.count rootZ2 ({rootZ1, rootZ2} : Multiset ℂ) = 1 := by
          simp [rootZ1_ne_rootZ2.symm]
        rw [hcnt, Nat.succ_le_iff, rootMultiplicity_pos sexticP_map_ne_zero]
        exact sexticP_isRoot_z2
      · have hcnt : Multiset.count w ({rootZ1, rootZ2} : Multiset ℂ) = 0 := by
          simp [h1, h2]
        rw [hcnt]; exact Nat.zero_le _
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact rootZ1_im
    · exact rootZ2_im
  · rw [sexticP_natDegree]
    simp

/-- The hypotheses of `exists_posCoeff_nonneg_iff` are satisfiable. -/
theorem exists_posCoeff_nonneg_iff_nonvacuous :
    ∃ (n s : ℕ) (_ : 2 ≤ n) (_ : 1 ≤ s) (_ : 2 * s ≤ n), True :=
  ⟨4, 1, by norm_num, le_rfl, by norm_num, trivial⟩

/-- The hypotheses of `strict_multiplicity_bound` are satisfiable. -/
theorem strict_multiplicity_bound_nonvacuous :
    ∃ (P : ℝ[X]) (_ : 2 ≤ P.natDegree) (_ : ∀ x : ℝ, 0 < (laguerrePoly P).eval x)
      (z : ℂ) (_ : 0 < z.im) (s : ℕ) (_ : 1 ≤ s)
      (_ : s ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity z), True :=
  ⟨sexticP, by rw [sexticP_natDegree]; norm_num, sexticP_laguerre_pos,
    rootZ1, rootZ1_im, 1, le_rfl,
    by rw [Nat.succ_le_iff, rootMultiplicity_pos sexticP_map_ne_zero]; exact sexticP_isRoot_z1,
    trivial⟩

/-- The hypotheses of `exists_posCoeff_strict_iff` are satisfiable. -/
theorem exists_posCoeff_strict_iff_nonvacuous :
    ∃ (n s : ℕ) (_ : 2 ≤ n) (_ : 1 ≤ s) (_ : 2 * s ≤ n), True :=
  ⟨6, 1, by norm_num, le_rfl, by norm_num, trivial⟩

/-! ### Definition tests (affirmative and negative for all 6 definitions) -/

theorem sanity_pos_laguerrePoly : (laguerrePoly (X ^ 4 - 1)).eval 1 = 48 := by
  change (laguerrePoly quarticP).eval 1 = 48
  rw [quarticP_laguerre]; norm_num

theorem sanity_neg_laguerrePoly : ¬ (0 ≤ (laguerrePoly (X ^ 2 + 1)).eval 0) := by
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  unfold laguerrePoly
  rw [hdeg]
  simp only [derivative_add, derivative_pow, derivative_X, derivative_one, mul_one, add_zero,
    derivative_mul, derivative_C, zero_mul, zero_add, eval_sub, eval_mul, eval_pow, eval_C,
    eval_X]
  norm_num

theorem sanity_pos_homogEval : homogEval 2 (X ^ 2 + 1) 3 4 = 25 := by
  unfold homogEval
  simp [Finset.sum_range_succ, Polynomial.coeff_one]
  norm_num

theorem sanity_neg_homogEval : homogEval 2 (X ^ 2 + 1) 3 4 ≠ 10 := by
  rw [sanity_pos_homogEval]; norm_num

theorem sanity_pos_hessianDet : hessianDet (fun X Y => X ^ 2 + Y ^ 2) 0 0 = 4 := by
  unfold hessianDet
  have hx : ∀ Y : ℝ, (fun u : ℝ => deriv (fun v : ℝ => v ^ 2 + Y ^ 2) u) = fun u => 2 * u := by
    intro Y; ext u
    have h := ((hasDerivAt_pow 2 u).add (hasDerivAt_const u (Y ^ 2))).deriv
    simpa using h
  have hy : ∀ X : ℝ, (fun u : ℝ => deriv (fun v : ℝ => X ^ 2 + v ^ 2) u) = fun u => 2 * u := by
    intro X; ext u
    have h := ((hasDerivAt_const u (X ^ 2)).add (hasDerivAt_pow 2 u)).deriv
    simpa using h
  have hxx : deriv (fun u : ℝ => deriv (fun v : ℝ => v ^ 2 + (0 : ℝ) ^ 2) u) 0 = 2 := by
    rw [hx 0]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv
  have hyy : deriv (fun u : ℝ => deriv (fun v : ℝ => (0 : ℝ) ^ 2 + v ^ 2) u) 0 = 2 := by
    rw [hy 0]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv
  have hxy : deriv (fun u : ℝ => deriv (fun v : ℝ => v ^ 2 + u ^ 2) 0) 0 = 0 := by
    have : (fun u : ℝ => deriv (fun v : ℝ => v ^ 2 + u ^ 2) 0) = fun _ => 0 := by
      ext u; rw [show deriv (fun v : ℝ => v ^ 2 + u ^ 2) 0 = 2 * 0 from congrFun (hx u) 0]; norm_num
    rw [this]; exact deriv_const (0 : ℝ) (0 : ℝ)
  rw [hxx, hyy, hxy]; norm_num

theorem sanity_neg_hessianDet : ¬ (0 ≤ hessianDet (fun X Y => X * Y) 0 0) := by
  unfold hessianDet
  have hx : ∀ Y : ℝ, (fun u : ℝ => deriv (fun v : ℝ => v * Y) u) = fun _ => Y := by
    intro Y; ext u; simpa using ((hasDerivAt_id u).mul_const Y).deriv
  have hy : ∀ X : ℝ, (fun u : ℝ => deriv (fun v : ℝ => X * v) u) = fun _ => X := by
    intro X; ext u; simpa using ((hasDerivAt_id u).const_mul X).deriv
  have hxx : deriv (fun u : ℝ => deriv (fun v : ℝ => v * (0 : ℝ)) u) 0 = 0 := by
    rw [hx 0]; exact deriv_const (0 : ℝ) (0 : ℝ)
  have hyy : deriv (fun u : ℝ => deriv (fun v : ℝ => (0 : ℝ) * v) u) 0 = 0 := by
    rw [hy 0]; exact deriv_const (0 : ℝ) (0 : ℝ)
  have hxy : deriv (fun u : ℝ => deriv (fun v : ℝ => v * u) 0) 0 = 1 := by
    have : (fun u : ℝ => deriv (fun v : ℝ => v * u) 0) = fun u => u := by
      ext u; exact congrFun (hx u) 0
    rw [this]; exact (hasDerivAt_id (0 : ℝ)).deriv
  rw [hxx, hyy, hxy]; norm_num

theorem sanity_pos_affineNormalize :
    (affineNormalize (X ^ 2 + 1) (2 + 3 * Complex.I)).eval 0 = 5 := by
  unfold affineNormalize
  simp
  norm_num

theorem sanity_neg_affineNormalize :
    (affineNormalize (X ^ 2 + 1) (2 + 3 * Complex.I)).eval 0 ≠ 1 := by
  rw [sanity_pos_affineNormalize]; norm_num

theorem sanity_pos_arnoldForm : arnoldForm 1 2 1 0 = 1 := by
  unfold arnoldForm
  simp

theorem sanity_neg_arnoldForm : arnoldForm 1 2 0 1 ≠ 1 := by
  unfold arnoldForm
  simp [Complex.I_sq]
  norm_num

theorem sanity_pos_pseudohypDist : pseudohypDist Complex.I Complex.I = 0 := by
  unfold pseudohypDist
  simp

theorem sanity_neg_pseudohypDist : pseudohypDist (2 * Complex.I) Complex.I ≠ 0 := by
  unfold pseudohypDist
  rw [Complex.conj_I, sub_neg_eq_add, norm_ne_zero_iff]
  have hnum : (2 * Complex.I - Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  have hden : (2 * Complex.I + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  exact div_ne_zero hnum hden

end HessianRigidity.Sanity

end
