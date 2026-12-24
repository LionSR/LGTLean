/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingBlocks
import LGTLean.Net.SchriefferWolff.SplittingInvariance

/-!
# The effective generator on the slow space, without self-adjointness

Let `G` be an element of a complete normed algebra over `ℂ`, a dissipative generator for instance,
`z` a semisimple isolated eigenvalue of `G`, `p` the projection onto its eigenspace along the other
part, and `R` the reduced resolvent, `R (G - z) = (G - z) R = 1 - p`
(`ManyBody.IsReducedResolvent`). Then `L X = R X p - p X R` inverts `[G, ·]` between `p` and
`1 - p`, with `‖L‖ ≤ 2 ‖R‖ ‖p‖`, and the Schrieffer–Wolff transformation of `G + V` exists for
`5 (1 + q) (2 ‖R‖ ‖p‖) ‖V‖ ≤ 1` with `q = max 1 (2 ‖p‖ ‖1 - p‖)`
(`ManyBody.IsReducedResolvent.exists_effectiveGenerator`): `e^S (G + V) e^{-S} = G + K`, where `K`
commutes with `p`. For `z = 0` the evolution on the slow space is that of the effective generator
`p K p`, `p e^{t (G + K)} = p e^{t p K p}`, and its first three orders are

`p V p`, `-p V R V p`, `p V R V R V p - (1 / 2) {p V p, p V R² V p}`

(`ManyBody.IsReducedResolvent.proj_effectiveCoeff_two`,
`ManyBody.IsReducedResolvent.proj_effectiveCoeff_three`).

For the generator `T` of a bounded semigroup on a finite-dimensional space the eigenvalue `0` is
semisimple, and `p` and `R` exist (`ManyBody.exists_isReducedResolvent_of_bounded`); `T` need not be
diagonalizable. If `φ T = 0` and `φ V = 0`, for the trace `φ` in the case of generators of
trace-preserving evolutions, then `φ e^S = φ` and `φ K = 0`: the effective generator preserves the
trace (`ManyBody.IsReducedResolvent.comp_effective`).

The file states no gauge theory and belongs in QICLean.

Source: Kessler, Phys. Rev. A 86 (2012) 012126, arXiv:1205.5440, `Lindblad_SW.tex`: the operator
`R_0`, line 210; the orders of `S`, lines 257–263; the effective generator, lines 264–284. The
source assumes a complete biorthogonal set of eigenvectors, line 120, which is not needed here. It
gives no proof of convergence. The condition `Δ > 2 ε ‖V‖` with the smallest nonzero modulus `Δ` of
an eigenvalue, line 168, is not sufficient for generators that are not normal; the norm of `R`
replaces `1 / Δ`. See `docs/paper-gaps/kessler12_nonnormal_gap.tex`.

## Main definitions

* `ManyBody.IsReducedResolvent` — `p` and `R` for an eigenvalue `z`.
* `ManyBody.IsReducedResolvent.splitting` — the splitting for `p`, `1 - p`.
-/

open Finset

namespace ManyBody

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {p G R V : 𝔸} {z : ℂ}

/-- **The reduced resolvent** `R` of `G` at a semisimple isolated eigenvalue `z` with projection
`p`: `R` is zero on the range of `p` and the inverse of `G - z` on that of `1 - p`. For `z = 0` this
is the operator `L_0⁻¹` of arXiv:1205.5440, lines 209–213. -/
structure IsReducedResolvent (p G : 𝔸) (z : ℂ) (R : 𝔸) : Prop where
  isIdempotentElem : IsIdempotentElem p
  mul_proj : G * p = z • p
  proj_mul : p * G = z • p
  res_mul_proj : R * p = 0
  proj_mul_res : p * R = 0
  mul_res : G * R = 1 - p + z • R
  res_mul : R * G = 1 - p + z • R

/-- The reduced resolvent exists if `G - z + p` is invertible. -/
theorem IsReducedResolvent.of_isUnit (hp : IsIdempotentElem p) (h1 : G * p = z • p)
    (h2 : p * G = z • p) (hu : IsUnit (G - z • 1 + p)) : ∃ R, IsReducedResolvent p G z R := by
  obtain ⟨u, hu⟩ := hu
  have hup : (u : 𝔸) * p = p := by
    rw [hu, add_mul, sub_mul, h1, smul_one_mul, sub_self, zero_add, hp.eq]
  have hpu : p * (u : 𝔸) = p := by
    rw [hu, mul_add, mul_sub, h2, mul_smul_comm, mul_one, sub_self, zero_add, hp.eq]
  have hvp : (↑u⁻¹ : 𝔸) * p = p := by rw [Units.inv_mul_eq_iff_eq_mul, hup]
  have hpv : p * (↑u⁻¹ : 𝔸) = p := by rw [Units.mul_inv_eq_iff_eq_mul, hpu]
  have hG : G = u - p + z • 1 := by rw [hu]; abel
  refine ⟨↑u⁻¹ - p, hp, h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [sub_mul, hvp, hp.eq, sub_self]
  · rw [mul_sub, hpv, hp.eq, sub_self]
  · rw [hG]
    simp only [add_mul, sub_mul, mul_sub, u.mul_inv, hup, hpv, hp.eq, smul_one_mul, smul_sub]
    abel
  · rw [hG]
    simp only [sub_mul, mul_sub, mul_add, u.inv_mul, hvp, hpu, hp.eq, mul_smul_comm, mul_one,
      smul_sub]
    abel

namespace IsReducedResolvent

variable (h : IsReducedResolvent p G z R)
include h

/-- **The inverse of `[G, ·]` between `p` and `1 - p`**, `L X = R X p - p X R`. Source:
arXiv:1205.5440, line 210. -/
theorem isGapInverse : IsGapInverse p G (2 * (‖R‖ * ‖p‖))
    (ContinuousLinearMap.mulLeftRight ℂ 𝔸 R p - ContinuousLinearMap.mulLeftRight ℂ 𝔸 p R) := by
  have hL : ∀ X, (ContinuousLinearMap.mulLeftRight ℂ 𝔸 R p -
      ContinuousLinearMap.mulLeftRight ℂ 𝔸 p R) X = R * X * p - p * X * R := fun X ↦ by simp
  have hpp : p * p = p := h.isIdempotentElem
  refine ⟨fun X ↦ ?_, fun X ↦ mem_graph_innerDerivation.mpr ?_, fun {Y Z} hY hZ ↦ ?_, fun X ↦ ?_⟩
  · rw [hL, IsOffDiag]
    calc p * (R * X * p - p * X * R) + (R * X * p - p * X * R) * p
        = (p * R) * X * p - (p * p) * X * R + R * X * (p * p) - p * X * (R * p) := by noncomm_ring
      _ = R * X * p - p * X * R := by
          rw [h.proj_mul_res, h.res_mul_proj, hpp, zero_mul, zero_mul, mul_zero]
          abel
  · rw [hL, Ring.lie_def, offDiag]
    calc G * (R * X * p - p * X * R) - (R * X * p - p * X * R) * G
        = (G * R) * X * p - (G * p) * X * R - R * X * (p * G) + p * X * (R * G) := by noncomm_ring
      _ = p * X * (1 - p) + (1 - p) * X * p := by
          rw [h.mul_res, h.mul_proj, h.proj_mul, h.res_mul]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          abel
  · rw [hL, ← mem_graph_innerDerivation.mp hZ, Ring.lie_def]
    calc R * (G * Y - Y * G) * p - p * (G * Y - Y * G) * R
        = (R * G) * Y * p - R * Y * (G * p) - (p * G) * Y * R + p * Y * (G * R) := by noncomm_ring
      _ = p * Y * (1 - p) + (1 - p) * Y * p := by
          rw [h.mul_res, h.mul_proj, h.proj_mul, h.res_mul]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
          abel
      _ = Y := hY.offDiag_eq h.isIdempotentElem
  · rw [hL]
    have h1 := (norm_mul_le (R * X) p).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le R X) (norm_nonneg p))
    have h2 := (norm_mul_le (p * X) R).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le p X) (norm_nonneg R))
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    ring

/-- **The splitting for the slow and the fast space**, `𝒟 X = p X p + (1 - p) X (1 - p)` and
`L X = R X p - p X R`. -/
noncomputable def splitting : BlockSplitting (innerDerivation G) :=
  .ofInverse h.isGapInverse

theorem splitting_diag (X : 𝔸) : h.splitting.diag X = p * X * p + (1 - p) * X * (1 - p) :=
  BlockSplitting.ofInverse_diag _ X

theorem splitting_prim (X : 𝔸) : h.splitting.prim X = R * X * p - p * X * R := by
  rw [splitting, BlockSplitting.ofInverse_prim]
  simp

theorem isReduced_splitting : h.splitting.IsReduced :=
  BlockSplitting.isReduced_ofInverse _ h.isIdempotentElem (isClosedDerivation_inner G)
    (mem_graph_innerDerivation.mpr <| by
      rw [Ring.lie_def, h.mul_proj, h.proj_mul, sub_self])

omit h [NormedAlgebra ℂ 𝔸] in
theorem _root_.ManyBody.norm_diag_le_of_norm (p X : 𝔸) :
    ‖ManyBody.diag p X‖ ≤ (‖p‖ ^ 2 + ‖1 - p‖ ^ 2) * ‖X‖ := by
  have h1 : ∀ a : 𝔸, ‖a * X * a‖ ≤ ‖a‖ ^ 2 * ‖X‖ := fun a ↦
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans_eq (by ring))
  rw [ManyBody.diag, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 _) (h1 _))

omit h [NormedAlgebra ℂ 𝔸] in
theorem _root_.ManyBody.norm_offDiag_le_of_norm (p X : 𝔸) :
    ‖offDiag p X‖ ≤ 2 * (‖p‖ * ‖1 - p‖) * ‖X‖ := by
  have h1 : ∀ a b : 𝔸, ‖a * X * b‖ ≤ ‖a‖ * ‖b‖ * ‖X‖ := fun a b ↦
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans_eq (by ring))
  rw [offDiag]
  refine (norm_add_le _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans_eq (by ring))

/-- The constants: `q = max 1 (2 ‖p‖ ‖1 - p‖)` and `ℓ = 2 ‖R‖ ‖p‖`. -/
theorem hasBounds_splitting :
    h.splitting.HasBounds (max 1 (2 * (‖p‖ * ‖1 - p‖))) (2 * (‖R‖ * ‖p‖)) where
  one_le := le_max_left _ _
  nonneg := by positivity
  norm_sub_diag_le X := by
    rw [splitting, BlockSplitting.ofInverse_diag,
      sub_eq_iff_eq_add'.mpr (diag_add_offDiag p X).symm]
    exact (norm_offDiag_le_of_norm p X).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg X))
  norm_prim_le := h.isGapInverse.norm_le

/-! ### The orders of the effective generator -/

private theorem diag_lie (X Y : 𝔸) :
    h.splitting.diag ⁅h.splitting.prim X, h.splitting.diag Y⁆ = 0 := by
  have hp : IsIdempotentElem p := h.isIdempotentElem
  have hc : ∀ Y i, Commute ((![p, 1 - p] : Fin 2 → 𝔸) i) (h.splitting.diag Y) := fun Y i ↦
    commute_pinching (.of_isIdempotentElem hp) i Y
  exact h.splitting.diag_lie_prim_diag h.isReduced_splitting
    (fun X Y ↦ pinching_mul_left (hc Y) X) (fun X Y ↦ pinching_mul_right (hc Y) X) X Y

/-- `p 𝒟(X) p = p X p`. -/
theorem proj_diag (X : 𝔸) : p * h.splitting.diag X * p = p * X * p := by
  have hpp : p * p = p := h.isIdempotentElem
  rw [splitting_diag]
  calc p * (p * X * p + (1 - p) * X * (1 - p)) * p
      = (p * p) * X * (p * p) + (p - p * p) * X * (p - p * p) := by noncomm_ring
    _ = p * X * p := by rw [hpp, sub_self, zero_mul, zero_mul, add_zero]

/-- **The first order of the effective generator**, `p V p`. Source: arXiv:1205.5440, line 277. -/
theorem proj_effectiveCoeff_one (V : 𝔸) :
    p * h.splitting.effectiveCoeff V 1 * p = p * V * p := by
  rw [BlockSplitting.effectiveCoeff_one, h.proj_diag]

/-- **The second order of the effective generator**, `-p V R V p`. Source: arXiv:1205.5440,
line 278. -/
theorem proj_effectiveCoeff_two (V : 𝔸) :
    p * h.splitting.effectiveCoeff V 2 * p = -(p * V * R * V * p) := by
  have hpp : p * p = p := h.isIdempotentElem
  have h1 : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hpp]
  have h2 : ∀ x, p * (R * x) = 0 := fun x ↦ by rw [← mul_assoc, h.proj_mul_res, zero_mul]
  have h3 : ∀ x, R * (p * x) = 0 := fun x ↦ by rw [← mul_assoc, h.res_mul_proj, zero_mul]
  rw [BlockSplitting.effectiveCoeff_two V h.diag_lie, mul_smul_comm, smul_mul_assoc, h.proj_diag,
    BlockSplitting.generatorCoeff_one, h.splitting_prim, h.splitting_diag, Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hpp, h1, h2, h3,
    h.res_mul_proj, mul_zero, zero_mul]
  module

/-- **The third order of the effective generator**,
`p V R V R V p - (1 / 2) {p V p, p V R² V p}`. Source: arXiv:1205.5440, lines 279–280. -/
theorem proj_effectiveCoeff_three (V : 𝔸) :
    p * h.splitting.effectiveCoeff V 3 * p = p * V * R * V * R * V * p -
      (1 / 2 : ℂ) • (p * V * p * V * R ^ 2 * V * p + p * V * R ^ 2 * V * p * V * p) := by
  have hpp : p * p = p := h.isIdempotentElem
  have h1 : ∀ x, p * (p * x) = p * x := fun x ↦ by rw [← mul_assoc, hpp]
  have h2 : ∀ x, p * (R * x) = 0 := fun x ↦ by rw [← mul_assoc, h.proj_mul_res, zero_mul]
  have h3 : ∀ x, R * (p * x) = 0 := fun x ↦ by rw [← mul_assoc, h.res_mul_proj, zero_mul]
  rw [BlockSplitting.effectiveCoeff_three V h.diag_lie, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, h.proj_diag, mul_smul_comm, smul_mul_assoc, h.proj_diag,
    BlockSplitting.generatorCoeff_one, BlockSplitting.generatorCoeff, BlockSplitting.coeff_two,
    BlockSplitting.generatorCoeff_one, BlockSplitting.effectiveCoeff_one, map_smul]
  simp only [h.splitting_prim, h.splitting_diag, Ring.lie_def]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc, hpp, h1, h2, h3,
    h.res_mul_proj, h.proj_mul_res, mul_zero, zero_mul, sq, mul_smul_comm, smul_mul_assoc]
  module

end IsReducedResolvent

/-! ### The evolution on the slow space -/

/-- For `a` commuting with the idempotent `p`, `p e^a = p e^{p a p}`. -/
theorem mul_exp_eq_mul_exp_compress [CompleteSpace 𝔸] {a : 𝔸} (hp : IsIdempotentElem p)
    (ha : Commute p a) : p * NormedSpace.exp a = p * NormedSpace.exp (p * a * p) := by
  have h1 : p * a * p = p * a := by rw [ha.eq, mul_assoc, hp.eq]
  have h2 : ∀ n : ℕ, p * a ^ n = p * (p * a * p) ^ n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih =>
      rw [pow_succ', pow_succ' (p * a * p), ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, hp.eq,
        ha.eq, mul_assoc a, ih, ← mul_assoc, h1, ← ha.eq]
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_left p
  have h4 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (p * a * p)).mul_left p
  refine h3.unique (h4.congr_fun fun n ↦ ?_)
  rw [mul_smul_comm, mul_smul_comm, h2]

/-- **The effective generator on the slow space**, in a Banach algebra. Let `R` be the reduced
resolvent of `G` at `z`, with the projection `p`, and `θ = 10 (1 + q) ‖R‖ ‖p‖ ‖V‖ ≤ 1` with
`q = max 1 (2 ‖p‖ ‖1 - p‖)`. There are `S` and `K` with `e^S (G + V) e^{-S} = G + K`, where `K`
commutes with `p`. The evolution generated by `G + V` is similar to that generated by `G + K`, which
on the slow space is generated by `z p + p K p`, and up to an error of order `4`

`p K p = p V p - p V R V p + p V R V R V p - (1 / 2) {p V p, p V R² V p}`.

Source: arXiv:1205.5440, lines 157–180 and 264–284, for `z = 0` and a finite-dimensional
diagonalizable generator, without the convergence and the error. -/
theorem IsReducedResolvent.exists_effectiveGenerator [CompleteSpace 𝔸]
    (h : IsReducedResolvent p G z R)
    (hV : 10 * (1 + max 1 (2 * (‖p‖ * ‖1 - p‖))) * (‖R‖ * ‖p‖) * ‖V‖ ≤ 1) :
    ∃ S K : 𝔸, ‖S‖ ≤ 4 * (‖R‖ * ‖p‖) * ‖V‖ ∧ Commute p K ∧
      NormedSpace.exp S * (G + V) * NormedSpace.exp (-S) = G + K ∧
      (∀ t : ℂ, NormedSpace.exp (t • (G + V)) =
        NormedSpace.exp (-S) * NormedSpace.exp (t • (G + K)) * NormedSpace.exp S) ∧
      (∀ t : ℂ, p * NormedSpace.exp (t • (G + K)) =
        p * NormedSpace.exp (t • (z • p + p * K * p))) ∧
      ‖p * K * p - (p * V * p - p * V * R * V * p + (p * V * R * V * R * V * p -
          (1 / 2 : ℂ) • (p * V * p * V * R ^ 2 * V * p + p * V * R ^ 2 * V * p * V * p)))‖ ≤
        2 * ‖p‖ ^ 2 * (‖p‖ ^ 2 + ‖1 - p‖ ^ 2) * ‖V‖ *
          (10 * (1 + max 1 (2 * (‖p‖ * ‖1 - p‖))) * (‖R‖ * ‖p‖) * ‖V‖) ^ 3 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  set q := max 1 (2 * (‖p‖ * ‖1 - p‖)) with hq
  have hθ : 5 * (1 + q) * (2 * (‖R‖ * ‖p‖)) * ‖V‖ * ‖(1 : ℂ)‖ =
      10 * (1 + q) * (‖R‖ * ‖p‖) * ‖V‖ := by
    rw [norm_one]
    ring
  have h1 := hθ.trans_le hV
  have hB := h.hasBounds_splitting
  have hS := h.splitting.norm_generator_smul_le hB h1
  have hconj := BlockSplitting.exp_generator_conj h1 h.splitting hB
  have hd : ∀ X, ‖h.splitting.diag X‖ ≤ (‖p‖ ^ 2 + ‖1 - p‖ ^ 2) * ‖X‖ := fun X ↦ by
    rw [h.splitting_diag]
    exact norm_diag_le_of_norm p X
  have hK := h.splitting.norm_effective_sub_sum_le hB h1 (by positivity) hd 3
  have hcK : Commute p (h.splitting.effective (Pi.single 1 V) 1) :=
    commute_pinching (.of_isIdempotentElem h.isIdempotentElem) 0 _
  set S := h.splitting.generator (Pi.single 1 V) 1
  set K := h.splitting.effective (Pi.single 1 V) 1
  rw [one_smul] at hconj
  have he : ∀ S : 𝔸, NormedSpace.exp S * NormedSpace.exp (-S) = 1 := fun S ↦ by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have he' : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by simpa using he (-S)
  have hpp : p * p = p := h.isIdempotentElem
  refine ⟨S, K, hS.trans_eq ?_, hcK, hconj, fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [norm_one]
    ring
  · set u : 𝔸ˣ := ⟨NormedSpace.exp S, NormedSpace.exp (-S), he S, he'⟩ with hu
    have h2 := NormedSpace.exp_units_conj' u (t • (G + K))
    refine Eq.trans (congrArg _ ?_) h2
    change t • (G + V) = NormedSpace.exp (-S) * t • (G + K) * NormedSpace.exp S
    rw [← hconj, mul_smul_comm, smul_mul_assoc]
    refine congrArg _ ?_
    calc G + V = (NormedSpace.exp (-S) * NormedSpace.exp S) * (G + V) *
          (NormedSpace.exp (-S) * NormedSpace.exp S) := by rw [he', one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  · have h2 : Commute p (t • (G + K)) :=
      ((show Commute p G from h.proj_mul.trans h.mul_proj.symm).add_right hcK).smul_right t
    rw [mul_exp_eq_mul_exp_compress h.isIdempotentElem h2, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul, h.proj_mul, smul_mul_assoc, hpp]
  · have h2 : ∑ n ∈ range (3 + 1), (1 : ℂ) ^ n •
        h.splitting.diag (h.splitting.coeff (Pi.single 1 V) n) =
        h.splitting.effectiveCoeff V 1 + h.splitting.effectiveCoeff V 2 +
          h.splitting.effectiveCoeff V 3 := by
      simp only [one_pow, one_smul]
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
        h.splitting.coeff_zero (Pi.single_eq_of_ne zero_ne_one _), map_zero, zero_add]
      rfl
    rw [h2, hθ, norm_one, mul_one] at hK
    have h3 : p * K * p - (p * V * p - p * V * R * V * p + (p * V * R * V * R * V * p -
        (1 / 2 : ℂ) • (p * V * p * V * R ^ 2 * V * p + p * V * R ^ 2 * V * p * V * p))) =
        p * (K - (h.splitting.effectiveCoeff V 1 + h.splitting.effectiveCoeff V 2 +
          h.splitting.effectiveCoeff V 3)) * p := by
      rw [← h.proj_effectiveCoeff_three, mul_sub, sub_mul, mul_add, mul_add, add_mul, add_mul,
        h.proj_effectiveCoeff_one, h.proj_effectiveCoeff_two, ← sub_eq_add_neg]
    rw [h3]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg p)).trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (norm_nonneg p))
      (norm_nonneg p)).trans_eq ?_
    ring

/-! ### Conserved functionals, and generators of bounded semigroups -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q T Q W : E →L[ℂ] E}

/-- **The effective generator preserves the trace**: if a bounded linear map `φ`, such as the trace,
satisfies `φ T = 0` and `φ V = 0`, then `φ K = 0` and `φ e^S = φ` for the generator `S` and the
block-diagonal perturbation `K` of the transformation at the eigenvalue `0`. This does not say that
the evolution generated by `K` is completely positive. -/
theorem IsReducedResolvent.comp_effective [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (h : IsReducedResolvent q T 0 Q) (φ : E →L[ℂ] F) (h1 : φ ∘L T = 0)
    (h2 : φ ∘L W = 0) (ε : ℂ) :
    φ ∘L h.splitting.effective (Pi.single 1 W) ε = 0 ∧
      φ ∘L NormedSpace.exp (h.splitting.generator (Pi.single 1 W) ε) = φ := by
  set J : Submodule ℂ (E →L[ℂ] E) :=
    LinearMap.ker (ContinuousLinearMap.compL ℂ E E F φ : (E →L[ℂ] E) →ₗ[ℂ] E →L[ℂ] F) with hJ
  have hmem : ∀ X, X ∈ J ↔ φ ∘L X = 0 := fun X ↦ Iff.rfl
  have hc : IsClosed (J : Set (E →L[ℂ] E)) := (ContinuousLinearMap.compL ℂ E E F φ).isClosed_ker
  have hr : ∀ X ∈ J, ∀ Y, X * Y ∈ J := fun X hX Y ↦ by
    rw [hmem] at hX ⊢
    change (φ ∘L X) ∘L Y = 0
    rw [hX, ContinuousLinearMap.zero_comp]
  have hq : 1 - q ∈ J := by
    have h3 := h.mul_res
    rw [zero_smul, add_zero] at h3
    exact h3 ▸ hr T h1 Q
  have hl : ∀ X ∈ J, q * X ∈ J := fun X hX ↦ by
    have h3 := J.sub_mem hX (hr _ hq X)
    rwa [sub_mul, one_mul, sub_sub_cancel] at h3
  have hQ : Q ∈ J := by
    have h3 := hr _ hq Q
    rwa [sub_mul, one_mul, h.proj_mul_res, sub_zero] at h3
  have hlie : ∀ X ∈ J, ∀ Y ∈ J, ⁅X, Y⁆ ∈ J := fun X hX Y hY ↦ by
    rw [Ring.lie_def]
    exact J.sub_mem (hr X hX Y) (hr Y hY X)
  have hd : ∀ X ∈ J, h.splitting.diag X ∈ J := fun X hX ↦ by
    rw [h.splitting_diag]
    exact J.add_mem (hr _ (hl X hX) q) (hr _ (hr _ hq X) _)
  have hp : ∀ X ∈ J, h.splitting.prim X ∈ J := fun X hX ↦ by
    rw [h.splitting_prim]
    exact J.sub_mem (hr _ (hr _ hQ X) q) (hr _ (hl X hX) Q)
  have hW : ∀ n, (Pi.single 1 W : ℕ → E →L[ℂ] E) n ∈ J := fun n ↦ by
    by_cases hn : n = 1
    · rw [hn, Pi.single_eq_same]
      exact h2
    · rw [Pi.single_eq_of_ne hn]
      exact J.zero_mem
  refine ⟨BlockSplitting.effective_mem hlie hd hp hW hc ε, ?_⟩
  have hS := BlockSplitting.generator_mem hlie hd hp hW hc ε
  set S := h.splitting.generator (Pi.single 1 W) ε
  have h3 : NormedSpace.exp S - 1 ∈ J := by
    have h4 := (hasSum_nat_add_iff' 1).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S)
    rw [sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at h4
    refine hc.mem_of_tendsto h4 (.of_forall fun s ↦ J.sum_mem fun n _ ↦ J.smul_mem _ ?_)
    rw [pow_succ']
    exact hr S hS _
  rw [hmem, ContinuousLinearMap.comp_sub, sub_eq_zero] at h3
  exact h3.trans (ContinuousLinearMap.comp_id φ)

/-- If `T y = x` and `T x = 0`, then `e^{t T} y = y + t x`. -/
private theorem exp_smul_apply_of_apply_apply_eq_zero [CompleteSpace E] {x y : E} (h1 : T y = x)
    (h2 : T x = 0) (t : ℂ) : NormedSpace.exp (t • T) y = y + t • x := by
  have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • T)).mapL
    (ContinuousLinearMap.apply ℂ E y)
  have h4 : ∀ n ∉ range 2, ContinuousLinearMap.apply ℂ E y
      (((n.factorial : ℂ)⁻¹) • (t • T) ^ n) = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp fun h ↦ hn (mem_range.mpr h))
    have h5 : ((t • T) ^ (2 + m)) y = ((t • T) ^ m) ((t • T) ((t • T) y)) := by
      rw [add_comm, pow_add, sq]
      rfl
    have h6 : (t • T) ((t • T) y) = 0 := by simp [h1, h2]
    change (((2 + m).factorial : ℂ)⁻¹) • ((t • T) ^ (2 + m)) y = 0
    rw [h5, h6, map_zero, smul_zero]
  have h7 := h3.unique (hasSum_sum_of_ne_finset_zero h4)
  refine h7.trans ?_
  simp [sum_range_succ, h1]

/-- **The kernel of the generator of a bounded semigroup is semisimple**: it meets the range in zero
only. -/
theorem disjoint_ker_range_of_bounded [CompleteSpace E] {C : ℝ}
    (hT : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • T)‖ ≤ C) :
    Disjoint (LinearMap.ker (T : E →ₗ[ℂ] E)) (LinearMap.range (T : E →ₗ[ℂ] E)) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, hy⟩
  by_contra hne
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hne
  have h1 : ∀ t : ℝ, 0 ≤ t → t * ‖x‖ ≤ (C + 1) * ‖y‖ := fun t ht ↦ by
    have h2 := exp_smul_apply_of_apply_apply_eq_zero (T := T) hy hx t
    have h3 : (t : ℂ) • x = NormedSpace.exp ((t : ℂ) • T) y - y := by rw [h2, add_sub_cancel_left]
    have h4 := congrArg norm h3
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht] at h4
    rw [h4, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hT t ht) (norm_nonneg y))) le_rfl)
  have h2 : 0 ≤ (C + 1) * ‖y‖ := by simpa using h1 0 le_rfl
  have h3 := h1 (((C + 1) * ‖y‖ + 1) / ‖x‖) (by positivity)
  rw [div_mul_cancel₀ _ hx0.ne'] at h3
  linarith

/-- **The slow space of a bounded semigroup** in finite dimension: the generator `T` has a reduced
resolvent at `0`, with a projection `p` onto the kernel of `T`. The generator need not be
diagonalizable. Source: arXiv:1205.5440, lines 122–136, with the assumption of a complete set of
eigenvectors, line 120. -/
theorem exists_isReducedResolvent_of_bounded [FiniteDimensional ℂ E] {C : ℝ}
    (hT : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • T)‖ ≤ C) :
    ∃ p R : E →L[ℂ] E, IsReducedResolvent p T 0 R ∧ ∀ x, p x = x ↔ T x = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have hdis := disjoint_ker_range_of_bounded hT
  have hcompl : IsCompl (LinearMap.ker (T : E →ₗ[ℂ] E)) (LinearMap.range (T : E →ₗ[ℂ] E)) := by
    refine ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hdis)⟩
    rw [add_comm]
    exact (LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[ℂ] E)).ge
  set p : E →L[ℂ] E := LinearMap.toContinuousLinearMap (Submodule.projection _ _ hcompl) with hp
  have hpx : ∀ x, T (p x) = 0 := fun x ↦ Submodule.projection_apply_mem hcompl x
  have hpT : ∀ x, p (T x) = 0 := fun x ↦
    (Submodule.projection_apply_eq_zero_iff hcompl).mpr ⟨x, rfl⟩
  have hker : ∀ x, T x = 0 → p x = x := fun x hx ↦
    Submodule.projection_apply_of_mem_left hcompl hx
  have hinj : Function.Injective ((T + p : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : T x + p x = 0 := hx
    have h2 : p x = 0 := by
      have h3 := congrArg p h1
      rwa [map_add, hpT, zero_add, map_zero, hker _ (hpx x)] at h3
    rw [h2, add_zero] at h1
    rw [← hker x h1, h2]
  have hu : IsUnit (T - (0 : ℂ) • 1 + p) := by
    rw [zero_smul, sub_zero]
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv.toUnit, ?_⟩
    ext x
    rfl
  obtain ⟨R, hR⟩ := IsReducedResolvent.of_isUnit (p := p) (G := T) (z := 0)
    (ContinuousLinearMap.ext fun x ↦ hker _ (hpx x))
    (ContinuousLinearMap.ext fun x ↦ (hpx x).trans (zero_smul ℂ (p x)).symm)
    (ContinuousLinearMap.ext fun x ↦ (hpT x).trans (zero_smul ℂ (p x)).symm) hu
  exact ⟨p, R, hR, fun x ↦ ⟨fun hx ↦ hx ▸ hpx x, hker x⟩⟩

end Operators

end ManyBody
