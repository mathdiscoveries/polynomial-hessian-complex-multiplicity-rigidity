# Nonreal Root Multiplicity, Endpoint Rigidity, and Clustering under the Degree-Normalized Laguerre Inequality

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, no umbrella import of Mathlib, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalization establishing the universal complex root multiplicity bound, complete endpoint rigidity, sharp positive-coefficient existence (both non-strict and strict), and quantitative pseudohyperbolic clustering obstruction for real polynomials satisfying the degree-`n` Laguerre inequality `D_P = (n - 1)(P')^2 - n P P'' >= 0` on `R`.

## Result Summary

Let `P` be a real polynomial of degree `n >= 2` and `D_P(x) = (n - 1)(P'(x))^2 - n P(x) P''(x)`. The degree-`n` Laguerre inequality is `D_P(x) >= 0` for all `x in R`; items 2, 3 and 5 assume it, item 7 assumes `D_P > 0`, and items 1 and 4 characterize when it holds. All 8 compared declarations in `Challenge.lean` / `Solution.lean` / `comparator.json` are proved unconditionally in `HessianRigidity/Basic.lean`:

1. `laguerre_nonneg_iff_hessianDet_nonpos`: `D_P >= 0` on `R` if and only if the Hessian determinant of the degree-`n` homogenization `F(X, Y) = sum_{k=0}^n P_k X^k Y^(n-k)` (equal to `Y^n P(X / Y)` for `Y != 0`) is nonpositive everywhere on `R^2`.
2. `cluster_bound`: under `D_P >= 0` on `R`, for any multiset `S` of upper-half-plane roots of `P` (counted up to multiplicity) and any center `a` with `Im a > 0`, `n <= (n - 2|S|)^2 + 8 sum_{z in S} rho(z, a) / (1 - rho(z, a))^2` where `rho(z, a) = |(z - a) / (z - conj a)|`.
3. `multiplicity_bound`: under `D_P >= 0` on `R`, if `z` in the upper half-plane has root multiplicity at least `s >= 1`, then `n <= (n - 2s)^2`.
4. `endpoint_rigidity`: for `P` of degree `n >= 2` with an upper-half-plane root `z` of multiplicity at least `s >= 1` and `n = (n - 2s)^2`, `D_P >= 0` on `R` holds if and only if normalizing `z` to `i` by a real increasing affine change, homogenizing to degree `n`, and rotating coordinates yields a nonzero scalar multiple of `(X^2 + Y^2)^s Re((X + i Y)^(n-2s))`.
5. `exists_far_root`: under `D_P >= 0` on `R`, for any multiset `S` of upper-half-plane roots of `P` (counted up to multiplicity) with `n > (n - 2|S|)^2` and any center `a` with `Im a > 0`, setting `delta = (n - (n - 2|S|)^2) / (8|S|)` implies at least one `z in S` satisfies `rho(z, a) >= 2 delta / (1 + 2 delta + sqrt(1 + 4 delta))`.
6. `exists_posCoeff_nonneg_iff`: for `n >= 2` and `1 <= s <= n / 2`, a degree-`n` real polynomial with all coefficients strictly positive, `D_P >= 0` on `R`, and an upper-half-plane root of exact multiplicity `s` exists if and only if `n <= (n - 2s)^2`.
7. `strict_multiplicity_bound`: under strict `D_P(x) > 0` for all `x in R`, if `z` in the upper half-plane has root multiplicity at least `s >= 1`, then `n < (n - 2s)^2`.
8. `exists_posCoeff_strict_iff`: for `n >= 2` and `1 <= s <= n / 2`, a degree-`n` real polynomial with all coefficients strictly positive, strict `D_P > 0` on `R`, and an upper-half-plane root of exact multiplicity `s` exists if and only if `n < (n - 2s)^2`.

## Conventions for the two substitutions

In both `Challenge.lean` and `HessianRigidity/Defs.lean`, `homogEval` sums the terms through index `n`, omitting higher coefficients. If `P.natDegree ≤ n` and `Y ≠ 0`, the sum equals `Y^n P(X/Y)`. At `Y = 0` it is `P.coeff n * X^n`.

The function `affineNormalize` composes `P` with `x ↦ Re a + (Im a)x`. For `Im a > 0` this substitution is increasing on the real line and its complex extension takes `i` to `a`. Its inverse therefore takes the root coordinate `a` to `i`.

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 6 definitions and 8 compared theorem statements (intentional Palomar Comparator `sorry` placeholders).
- `HessianRigidity/Defs.lean`: core definitions matching `Challenge.lean` verbatim.
- `HessianRigidity/Basic.lean`: complete proofs of all 8 compared theorems.
- `HessianRigidity/Sanity.lean`: affirmative and negative tests covering all 6 definitions, plus 8 hypothesis-satisfiability witnesses for the 8 compared theorems.
- `HessianRigidity/Verify.lean`: `#print axioms` audit over all 8 public proved theorems.
- `HessianRigidity.lean`: umbrella library entrypoint exporting `Defs.lean` and `Basic.lean`.
- `Solution.lean` and `comparator.json`: Palomar Comparator entrypoint and comparison manifest.

## Build and Verification Commands

```bash
lake build
lake build HessianRigidity && lake env lean HessianRigidity/Verify.lean
lake build HessianRigidity.Sanity && lake env lean HessianRigidity/Sanity.lean
```

## Prior Work and References

Conjecture 11 of Boris Shapiro, *Problems around polynomials: the good, the bad and the ugly...*, *Arnold Math. J.* **1** (2015), 91-99, `doi:10.1007/s40598-015-0008-4` (read in [arXiv:1503.05295v1](https://arxiv.org/abs/1503.05295), p. 7), says that for every real polynomial `p` of degree `n` with simple real zeros, `(n - 1)(p')^2 - n p p''` has at most as many real zeros as `p` has nonreal zeros. Tyaglov and Atia, who count zeros with multiplicity, disprove it with the quartic family in their eq. (5.2). Katkova, Tyaglov and Vishnyakova give the same family in their eq. (3.15). The counterexamples to Lachaume's Conjecture 3 require a translation of the cited family. For real `a` outside `{-1, 0, 1}`, the quartic `p(x) = (x^2 + a^2)(x + a^2)(x - 1)` has `p(0) = -a^4 < 0`. For sufficiently large `L > 0`, all coefficients of `p(x + L)` are positive by Taylor expansion at `L`. Translation preserves the two nonreal roots up to shift and the sign of the Laguerre polynomial.

- Adriana Ortiz-Rodríguez and Federico Sánchez-Bringas, *On the Arnold's conjecture on hyperbolic homogeneous polynomials*, `arXiv:1301.2364v2` (2013; read in full; Proposition 10 on p. 9 and eqs. (3)-(4) on p. 10 apply the polar hyperbolicity criterion, which the authors credit to Arnold, to the concentrated binary family).
- Xavier Lachaume, *On the concavity of a sum of elementary symmetric polynomials*, `arXiv:1712.10327v1` (read in full; motivating Conjecture 3 on p. 5 and Theorem 2.4 on p. 6; bare counterexamples are prior work, not claimed here).
- Olga Katkova, Mikhail Tyaglov, and Anna Vishnyakova, *On the number of real zeroes of a homogeneous differential polynomial and a generalization of the Hawaii conjecture*, `arXiv:2406.00686v1` (published in *Complex Anal. Oper. Theory* **19**, Art. 39, 2025; read in full; Section 3, eqs. (3.15)-(3.16)). The quartics in (3.15) have negative constant term. Their translates p(x + L) for sufficiently large L > 0 give counterexamples to Lachaume's Conjecture 3.
- Vinicio A. Gómez-Gutiérrez and Adriana Ortiz-Rodríguez, *On an Arnold's Conjecture Concerning the Space of Hyperbolic Homogeneous Polynomials*, *RACSAM* **120**:109 (2026), `doi:10.1007/s13398-026-01897-3` and `arXiv:2503.12219v3` (read in full). Eq. (2) (p. 3 in RACSAM, p. 2 in arXiv) records, with credit to Arnold, sufficiency of Arnold's family for `n < m^2`, which is prior work. Theorem 2.1 and Theorem 2.3 (p. 8 in arXiv; proof of part (i) on pp. 9–10) concern connected components and other hyperbolic polynomials.
- Mikhail Tyaglov and Mohamed J. Atia, *On the number of non-real zeroes of a homogeneous differential polynomial and a generalization of the Laguerre inequalities*, `arXiv:1912.04951v5`, §5, eq. (5.2), p. 23 (earlier quartic family). The same translation applies to (5.2).
- Vladimir I. Arnold, *Astroidal geometry of hypocycloids and the Hessian topology of hyperbolic polynomials*, *Russian Math. Surveys* **56**:6 (2001), 1019-1083, `doi:10.1070/RM2001v056n06ABEH000452`, `Zbl 1058.58018`. On 2026-12-18 the English text of §§5–7 (pp. 1035–1043) was checked directly at MathNet. Section 5 computes the normalized Hessian of the cosine example, including the nonpositive case at equality on p. 1036. Section 6 gives its polynomial form on p. 1037. Section 7 studies the phase vector and indices. The examples, including the sign at equality, are prior work. The rigidity question concerns every possible remaining factor.

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- Miguel Angel Guadarrama-García, Adriana Ortiz-Rodríguez, "On the geometric structure of certain real algebraic surfaces" ([arXiv:1609.07446](https://arxiv.org/abs/1609.07446)).
- Adriana Ortiz-Rodríguez, Federico Sánchez-Bringas, "On some combinatorial formulae coming from Hessian Topology" ([arXiv:1611.08226](https://arxiv.org/abs/1611.08226)).
- Miguel Angel Guadarrama-García, "On the non-existence of certain real algebraic surfaces" ([arXiv:2510.04025](https://arxiv.org/abs/2510.04025)).
- Lande Ma, Zhaokun Ma, "Complete Resolution of B.Shapiro's Conjecture 12" ([arXiv:2510.08957](https://arxiv.org/abs/2510.08957)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
