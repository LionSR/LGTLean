/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlockSchurTest
import LGTLean.Net.SchriefferWolff.RelativelyBounded
import LGTLean.Net.SchriefferWolff.ResolventOperator
import LGTLean.Net.SchriefferWolff.SplittingBlocks
import LGTLean.Net.SchriefferWolff.Sylvester

/-!
# The Schrieffer–Wolff transformation for infinitely many clusters

Let `T` be self-adjoint, and let `P_j`, for an arbitrary index set, be mutually orthogonal
projections with sum `1` that commute with `T`, such that `‖(T - ω_j) x‖ ≤ r_j ‖x‖` on the range of
`P_j` (`ManyBody.IsClusterSplitting`). The clusters are pairwise separated,
`r_j + r_k < |ω_j - ω_k|`, and `c` is a real point with `|ω_j - c| ≥ r_j + m` for all `j`,
`m > 0`. With `e_j = ω_j - c`, let

`w_jk = min (|e_j| + r_j, |e_k| + r_k) / (|e_j - e_k| - r_j - r_k)` for `j ≠ k`

(`ManyBody.clusterWeight`) and assume that every row of `w` has a sum of at most `C`. Let `V` be
symmetric on the domain of `T` with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`, and let `v = a / m + b`. If
`15 (C + 2) v ≤ 1`, there are a bounded antihermitian `S` with `P_j S P_j = 0` and a symmetric `K`
that commutes with every `P_j`, with `e^S (T + V) e^{-S} = T + K` and

`‖S‖ ≤ 2 (C + 2) v`,  `‖K x‖ ≤ 2 v ‖(T - c) x‖`,
`‖K x - P_j V x‖ ≤ 30 (C + 2) v² ‖(T - c) x‖` for `P_j x = x`

(`ManyBody.IsClusterSplitting.exists_isDomainConjugation`). The clusters may have any degeneracy.

**The condition on the gaps.** The block-diagonal part `𝒟` is bounded by `1` without a condition on
the gaps. The inverse `L` of the commutator is bounded if the rows of `w` are summable with a common
bound, by the block Schur test. This holds if the distances `|e_n|` grow geometrically, with
`C = 2 λ / (λ - 1)²` for `|e_{n+1}| ≥ λ |e_n|`, and for increasing simple levels geometric growth is
necessary; both statements are in `LGTLean.Net.SchriefferWolff.ClusterGrowth`. The weight has the
minimum of `|e_j|` and `|e_k|` because `V R` and `R V`, `R = (T - c)⁻¹`, are both bounded for a
symmetric `V`; with a bound of `V R` alone the statement is false, see
`LGTLean.Net.SchriefferWolff.TriangularTruncation`.

The file states no gauge theory and belongs in QICLean. The statement is not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`.

## Main definitions

* `ManyBody.IsClusterSplitting` — the hypothesis on `T` and `P`.
* `ManyBody.clusterWeight` — the Schur weight of two clusters.
* `ManyBody.relativeClusterPinching` — the block-diagonal part on the bimodule.

## Main results

* `ManyBody.exists_cluster_inverse` — the inverse of the commutator.
* `ManyBody.IsClusterSplitting.exists_isDomainConjugation` — the transformation.
-/

open scoped InnerProductSpace

namespace ManyBody

section Algebra

variable {𝓑 : Type*} [NormedRing 𝓑] [NormedAlgebra ℂ 𝓑]

/-- **The lower bound of a commutator between two clusters**: `‖a S - S b‖ ≥ (|e - f| - r - s) ‖S‖`
if `‖a - e‖ ≤ r` and `‖b - f‖ ≤ s`. -/
theorem sub_mul_norm_le_norm_sylvester {a b S : 𝓑} {e f : ℂ} {r s : ℝ}
    (ha : ‖a - e • 1‖ ≤ r) (hb : ‖b - f • 1‖ ≤ s) :
    (‖e - f‖ - r - s) * ‖S‖ ≤ ‖a * S - S * b‖ := by
  have h1 : (e - f) • S = (a * S - S * b) - (a - e • 1) * S + S * (b - f • 1) := by
    rw [sub_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  have h2 := norm_add_le ((a * S - S * b) - (a - e • 1) * S) (S * (b - f • 1))
  rw [← h1, norm_smul] at h2
  have h3 := _root_.norm_sub_le (a * S - S * b) ((a - e • 1) * S)
  have h4 : ‖(a - e • 1) * S‖ ≤ r * ‖S‖ := (norm_mul_le _ _).trans (by gcongr)
  have h5 : ‖S * (b - f • 1)‖ ≤ s * ‖S‖ :=
    (norm_mul_le _ _).trans ((mul_comm _ _).trans_le (by gcongr))
  linarith [sub_mul (‖e - f‖ - r) s ‖S‖, sub_mul ‖e - f‖ r ‖S‖]

/-- Between two separated clusters the equation `a S - S b = M` has a solution. -/
theorem exists_sylvester_of_norm_sub_le [CompleteSpace 𝓑] [NormOneClass 𝓑] {a b : 𝓑} {e f : ℂ}
    {r s : ℝ} (ha : ‖a - e • 1‖ ≤ r) (hb : ‖b - f • 1‖ ≤ s) (h : r + s < ‖e - f‖) (M : 𝓑) :
    ∃ S, a * S - S * b = M := by
  have key : ∀ {c : 𝓑} {g z : ℂ} {t : ℝ}, ‖c - g • 1‖ ≤ t → z ∈ spectrum ℂ c → ‖z - g‖ ≤ t :=
    fun {c g z t} hc hz ↦ by
      have h1 : z - g ∈ spectrum ℂ (c - g • 1) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq]
        exact Set.sub_mem_sub hz rfl
      exact (spectrum.norm_le_norm_of_mem h1).trans hc
  have hd : Disjoint (spectrum ℂ a) (spectrum ℂ b) := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have h3 := _root_.norm_sub_le (z - f) (z - e)
    rw [sub_sub_sub_cancel_left] at h3
    linarith [key ha h1, key hb h2]
  obtain ⟨F, h1, -⟩ := exists_sylvester_inverse hd
  exact ⟨F M, h1 M⟩

end Algebra

section Clusters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*} {P : κ → E →L[ℂ] E} {R : E →L[ℂ] E}

/-- For a finite index set, the block-diagonal part is the finite sum `ManyBody.pinching`. -/
theorem IsProjectionFamily.pinching_eq [Fintype κ] (hP : IsProjectionFamily P) (Y : E →L[ℂ] E) :
    hP.pinching Y = ManyBody.pinching P Y := by
  classical
  have hid : ∀ j, P j * P j = P j := fun j ↦ (hP.isStarProjection j).isIdempotentElem
  have h1 : ∀ j k, P j * ManyBody.pinching P Y * P k = if j = k then P j * Y * P j else 0 :=
    fun j k ↦ by
      rw [pinching_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [← mul_assoc, ← mul_assoc, hid, mul_assoc]
        split_ifs with h
        · rw [← h, hid]
        · rw [hP.mul_eq_zero h, mul_zero]
      · intro l _ hl
        rw [← mul_assoc, ← mul_assoc, hP.mul_eq_zero hl.symm, zero_mul, zero_mul, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
  exact (hP.eq_pinching (fun j ↦ (h1 j j).trans (ite_eq_left rfl))
    fun j k h ↦ (h1 j k).trans (ite_eq_right h)).symm

/-- **The block-diagonal part of the relatively bounded operators**, `(Y, Y') ↦ (𝒟 Y, 𝒟 Y')`. -/
noncomputable def relativeClusterPinching (hP : IsProjectionFamily P)
    (hR : ∀ j, Commute (P j) R) : relativeBimodule R →L[ℂ] relativeBimodule R :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ⟨(hP.pinching X.val.1, hP.pinching X.val.2),
        hP.mul_pinching_eq hR X.property⟩
      map_add' := fun X Y ↦ Subtype.ext (Prod.ext (map_add hP.pinching X.val.1 Y.val.1)
        (map_add hP.pinching X.val.2 Y.val.2))
      map_smul' := fun a X ↦ Subtype.ext (Prod.ext (map_smul hP.pinching a X.val.1)
        (map_smul hP.pinching a X.val.2)) } 1 fun X ↦ by
    rw [one_mul]
    exact max_le_max (hP.norm_pinching_le _) (hP.norm_pinching_le _)

variable (hP : IsProjectionFamily P) (hR : ∀ j, Commute (P j) R)

theorem relativeClusterPinching_val (X : relativeBimodule R) :
    (relativeClusterPinching hP hR X).val = (hP.pinching X.val.1, hP.pinching X.val.2) := rfl

theorem norm_relativeClusterPinching_le (X : relativeBimodule R) :
    ‖relativeClusterPinching hP hR X‖ ≤ ‖X‖ :=
  max_le_max (hP.norm_pinching_le _) (hP.norm_pinching_le _)

theorem relativeClusterPinching_mem_symmetricRelative {X : relativeBimodule R}
    (hX : X ∈ symmetricRelative R) : relativeClusterPinching hP hR X ∈ symmetricRelative R := by
  change star (hP.pinching X.val.1) = hP.pinching X.val.2
  rw [hP.star_pinching, show star X.val.1 = X.val.2 from hX]

/-- **The Schur weight of two clusters** at the distances `e_j` from the point `c`, with the radii
`r_j`: `min (|e_j| + r_j, |e_k| + r_k) / (|e_j - e_k| - r_j - r_k)`, and `0` for `j = k`. -/
noncomputable def clusterWeight [DecidableEq κ] (e r : κ → ℝ) (j k : κ) : ℝ :=
  if j = k then 0 else min (|e j| + r j) (|e k| + r k) / (|e j - e k| - r j - r k)

theorem clusterWeight_comm [DecidableEq κ] (e r : κ → ℝ) (j k : κ) :
    clusterWeight e r j k = clusterWeight e r k j := by
  rw [clusterWeight, clusterWeight, min_comm, abs_sub_comm, sub_right_comm]
  simp only [eq_comm]

section Inverse

variable [DecidableEq κ] {e r : κ → ℝ} {a : κ → E →L[ℂ] E}
  (ha : ∀ j, ‖a j‖ ≤ r j) (haP : ∀ j, a j * P j = a j) (hPa : ∀ j, P j * a j = a j)
  (htR : ∀ j, (a j + (e j : ℂ) • P j) * R = P j) (hRt : ∀ j, R * (a j + (e j : ℂ) • P j) = P j)
  (hsep : ∀ j k, j ≠ k → r j + r k < |e j - e k|)
include hP hR ha haP hPa htR hRt hsep

omit hR in
/-- One block of the solution. -/
private theorem exists_block (X : relativeBimodule R) {j k : κ} (hjk : j ≠ k) :
    ∃ S : E →L[ℂ] E, P j * S * P k = S ∧ S * R - R * S = R * (P j * X.val.1 * P k) ∧
      ‖S‖ ≤ clusterWeight e r j k * ‖X‖ := by
  have hid : ∀ j, P j * P j = P j := fun j ↦ (hP.isStarProjection j).isIdempotentElem
  have hn : ∀ j, ‖P j‖ ≤ 1 := fun j ↦ (hP.isStarProjection j).norm_le
  obtain ⟨t, ht⟩ : ∃ t : κ → E →L[ℂ] E, ∀ j, t j = a j + (e j : ℂ) • P j := ⟨_, fun _ ↦ rfl⟩
  simp only [← ht] at htR hRt
  have htn : ∀ j, ‖t j‖ ≤ |e j| + r j := fun j ↦ by
    rw [ht, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ha j))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hn j)
  have hPt : ∀ j, P j * t j = t j := fun j ↦ by rw [ht, mul_add, hPa, mul_smul_comm, hid]
  have htP : ∀ j, t j * P j = t j := fun j ↦ by rw [ht, add_mul, haP, smul_mul_assoc, hid]
  set M := P j * X.val.1 * t k with hM
  have hM' : M = t j * X.val.2 * P k := by
    rw [hM, ← htR j, mul_assoc (t j), show R * X.val.1 = X.val.2 * R from X.property, mul_assoc,
      mul_assoc X.val.2, hRt, mul_assoc]
  have hg := hsep j k hjk
  have hsub : ∀ l, ‖(a l + (e l : ℂ) • 1) - (e l : ℂ) • 1‖ ≤ r l := fun l ↦ by
    rw [add_sub_cancel_right]
    exact ha l
  have hen : ‖(e j : ℂ) - e k‖ = |e j - e k| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  obtain hE | hE := subsingleton_or_nontrivial E
  · refine ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    rw [norm_zero, clusterWeight, ite_eq_right hjk]
    have h1 := (norm_nonneg _).trans (htn j)
    have h2 := (norm_nonneg _).trans (htn k)
    have h3 : 0 < |e j - e k| - r j - r k := by linarith
    positivity
  obtain ⟨S', hS'⟩ := exists_sylvester_of_norm_sub_le (hsub j) (hsub k) (by rwa [hen]) M
  obtain ⟨S, hS⟩ : ∃ S, S = P j * S' * P k := ⟨_, rfl⟩
  have hSP : P j * S * P k = S := by
    rw [hS, ← mul_assoc, ← mul_assoc, hid, mul_assoc, hid]
  have h1 : (a j + (e j : ℂ) • 1) * P j = t j := by
    rw [add_mul, haP, smul_mul_assoc, one_mul, ht]
  have h1' : P j * (a j + (e j : ℂ) • 1) = t j := by
    rw [mul_add, hPa, mul_smul_comm, mul_one, ht]
  have h2 : P k * (a k + (e k : ℂ) • 1) = t k := by
    rw [mul_add, hPa, mul_smul_comm, mul_one, ht]
  have h2' : (a k + (e k : ℂ) • 1) * P k = t k := by
    rw [add_mul, haP, smul_mul_assoc, one_mul, ht]
  have h3 : (a j + (e j : ℂ) • 1) * S - S * (a k + (e k : ℂ) • 1) = M := by
    have h4 : (a j + (e j : ℂ) • 1) * S = P j * ((a j + (e j : ℂ) • 1) * S') * P k := by
      rw [hS, ← mul_assoc, ← mul_assoc, h1, ← h1']
      simp only [mul_assoc]
    have h5 : S * (a k + (e k : ℂ) • 1) = P j * (S' * (a k + (e k : ℂ) • 1)) * P k := by
      rw [hS, mul_assoc, h2, ← h2']
      simp only [mul_assoc]
    rw [h4, h5, ← sub_mul, ← mul_sub, hS', hM, ← mul_assoc, ← mul_assoc, hid, mul_assoc, htP]
  have h4 : t j * S - S * t k = M := by
    rw [← h1, ← h2, mul_assoc, ← mul_assoc S, ← h3]
    congr 2
    · rw [hS, ← mul_assoc, ← mul_assoc, hid]
    · rw [hS, mul_assoc, hid]
  refine ⟨S, hSP, ?_, ?_⟩
  · have h5 := congrArg (fun A ↦ R * A * R) h4
    have h6 : R * (t j * S - S * t k) * R = P j * S * R - R * S * P k := by
      rw [mul_sub, sub_mul, ← mul_assoc, hRt, ← mul_assoc, mul_assoc (R * S), htR]
    have h7 : R * M * R = R * (P j * X.val.1 * P k) := by
      rw [hM, mul_assoc, mul_assoc (P j * X.val.1), htR]
    have h8 : P j * S = S := by rw [hS, ← mul_assoc, ← mul_assoc, hid]
    have h9 : S * P k = S := by rw [hS, mul_assoc, hid]
    change R * (t j * S - S * t k) * R = R * M * R at h5
    rw [h6, h7, h8, mul_assoc, h9] at h5
    exact h5
  · have h5 := sub_mul_norm_le_norm_sylvester (S := S) (hsub j) (hsub k)
    rw [h3, hen] at h5
    have h6 : ‖M‖ ≤ (|e k| + r k) * ‖X‖ := by
      rw [hM, mul_comm]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ (htn k) (norm_nonneg _) (norm_nonneg _))
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hn j)).trans ?_)
      exact norm_fst_le X.val
    have h7 : ‖M‖ ≤ (|e j| + r j) * ‖X‖ := by
      rw [hM', mul_assoc]
      refine (norm_mul_le _ _).trans (mul_le_mul (htn j) ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (htn j)))
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn k)).trans ?_)
      exact norm_snd_le X.val
    have h8 : 0 < |e j - e k| - r j - r k := by linarith
    rw [clusterWeight, ite_eq_right hjk, div_mul_eq_mul_div, le_div_iff₀ h8,
      min_mul_of_nonneg _ _ (norm_nonneg X), mul_comm ‖S‖]
    exact le_min (h5.trans h7) (h5.trans h6)

omit [DecidableEq κ] hR in
/-- An operator with vanishing diagonal blocks that commutes with `R` is zero. -/
private theorem eq_zero_of_commute {S : E →L[ℂ] E} (h0 : ∀ j, P j * S * P j = 0)
    (hS : S * R = R * S) : S = 0 := by
  have hid : ∀ j, P j * P j = P j := fun j ↦ (hP.isStarProjection j).isIdempotentElem
  refine hP.ext_blocks fun j k ↦ ?_
  rw [mul_zero, zero_mul]
  rcases eq_or_ne j k with rfl | hjk
  · exact h0 j
  have h1 : (a j + (e j : ℂ) • P j) * S * P k = P j * S * (a k + (e k : ℂ) • P k) := by
    have h2 := congrArg (fun A ↦ (a j + (e j : ℂ) • P j) * A * (a k + (e k : ℂ) • P k)) hS
    change (a j + (e j : ℂ) • P j) * (S * R) * (a k + (e k : ℂ) • P k) =
      (a j + (e j : ℂ) • P j) * (R * S) * (a k + (e k : ℂ) • P k) at h2
    rwa [← mul_assoc, mul_assoc _ R, hRt, ← mul_assoc, htR] at h2
  have h3 := sub_mul_norm_le_norm_sylvester (S := P j * S * P k)
    (a := a j + (e j : ℂ) • 1) (b := a k + (e k : ℂ) • 1) (e := e j) (f := e k)
    (r := r j) (s := r k)
    (by rw [add_sub_cancel_right]; exact ha j) (by rw [add_sub_cancel_right]; exact ha k)
  have h4 : (a j + (e j : ℂ) • 1) * (P j * S * P k) = (a j + (e j : ℂ) • P j) * S * P k := by
    rw [← mul_assoc, ← mul_assoc, add_mul, haP, smul_mul_assoc, one_mul]
  have h5 : P j * S * P k * (a k + (e k : ℂ) • 1) = P j * S * (a k + (e k : ℂ) • P k) := by
    rw [mul_assoc, mul_add, hPa, mul_smul_comm, mul_one]
  rw [h4, h5, h1, sub_self, norm_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h3
  have h6 : 0 < |e j - e k| - r j - r k := by linarith [hsep j k hjk]
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h3 h6) (norm_nonneg _))

/-- **The inverse of the commutator for many clusters.** If all finite sums of a row of the weights
`ManyBody.clusterWeight` are at most `C`, there is a bounded linear `L₀` with
`(L₀ X) R - R (L₀ X) = R (X - 𝒟 X) R` and `‖L₀ X‖ ≤ C ‖X‖`, with vanishing diagonal blocks, and with
antihermitian values on the symmetric elements. -/
theorem exists_cluster_inverse (hRs : star R = R) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ j (s : Finset κ), ∑ k ∈ s, clusterWeight e r j k ≤ C) :
    ∃ L₀ : relativeBimodule R →L[ℂ] (E →L[ℂ] E),
      (∀ X, L₀ X * R - R * L₀ X = R * (X - relativeClusterPinching hP hR X).val.1) ∧
      (∀ X, ‖L₀ X‖ ≤ C * ‖X‖) ∧ (∀ X j, P j * L₀ X * P j = 0) ∧
      ∀ X ∈ symmetricRelative R, star (L₀ X) = -L₀ X := by
  have hex : ∀ X : relativeBimodule R, ∃ S : E →L[ℂ] E, ‖S‖ ≤ C * ‖X‖ ∧
      (∀ j, P j * S * P j = 0) ∧
      S * R - R * S = R * (X - relativeClusterPinching hP hR X).val.1 := fun X ↦ by
    have h1 : ∀ j k, ∃ S : E →L[ℂ] E, P j * S * P k = S ∧ (j = k → S = 0) ∧
        (j ≠ k → S * R - R * S = R * (P j * X.val.1 * P k)) ∧
        ‖S‖ ≤ clusterWeight e r j k * ‖X‖ := fun j k ↦ by
      rcases eq_or_ne j k with rfl | hjk
      · exact ⟨0, by rw [mul_zero, zero_mul], fun _ ↦ rfl, fun h ↦ absurd rfl h, by
          rw [norm_zero, clusterWeight, ite_eq_left rfl, zero_mul]⟩
      · obtain ⟨S, h1, h2, h3⟩ := exists_block hP ha haP hPa htR hRt hsep X hjk
        exact ⟨S, h1, fun h ↦ absurd h hjk, fun _ ↦ h2, h3⟩
    choose B hB hB0 hBe hBn using h1
    obtain ⟨S, hS, hSB⟩ := hP.exists_of_blocks hB hBn (C := C * ‖X‖)
      (fun j s ↦ by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw j s) (norm_nonneg _))
      (fun k s ↦ by
        rw [← Finset.sum_mul]
        simp only [clusterWeight_comm e r _ k]
        exact mul_le_mul_of_nonneg_right (hw k s) (norm_nonneg _)) (by positivity)
    refine ⟨S, hS, fun j ↦ (hSB j j).trans (hB0 j j rfl), hP.ext_blocks fun j k ↦ ?_⟩
    have h2 : P j * (S * R - R * S) * P k = B j k * R - R * B j k := by
      rw [← hSB, mul_sub, sub_mul, ← mul_assoc (P j) R, (hR j).eq]
      simp only [mul_assoc, (hR k).eq]
    have h3 : P j * (R * (X - relativeClusterPinching hP hR X).val.1) * P k =
        R * (P j * X.val.1 * P k - P j * hP.pinching X.val.1 * P k) := by
      change P j * (R * (X.val.1 - hP.pinching X.val.1)) * P k = _
      rw [← mul_assoc, (hR j).eq, ← sub_mul, ← mul_sub]
      simp only [mul_assoc]
    rw [h2, h3]
    rcases eq_or_ne j k with rfl | hjk
    · rw [hB0 j j rfl, hP.pinching_block, sub_self, mul_zero, zero_mul, sub_self]
    · rw [hBe j k hjk, hP.pinching_block_of_ne _ hjk, sub_zero]
  choose L hLn hL0 hL using hex
  have huniq : ∀ {S S' : E →L[ℂ] E}, (∀ j, P j * S * P j = 0) → (∀ j, P j * S' * P j = 0) →
      S * R - R * S = S' * R - R * S' → S = S' := fun {S S'} h1 h2 h3 ↦ by
    refine sub_eq_zero.mp (eq_zero_of_commute hP ha haP hPa htR hRt hsep (fun j ↦ ?_) ?_)
    · rw [mul_sub, sub_mul, h1, h2, sub_self]
    · rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, h3]
  refine ⟨LinearMap.mkContinuous
    { toFun := L
      map_add' := fun X Y ↦ huniq (hL0 _) (fun j ↦ ?_) ?_
      map_smul' := fun z X ↦ huniq (hL0 _) (fun j ↦ ?_) ?_ } C hLn, hL, hLn, hL0, fun X hX ↦ ?_⟩
  · rw [mul_add, add_mul, hL0, hL0, add_zero]
  · rw [hL, add_mul, mul_add, add_sub_add_comm, hL, hL, ← mul_add, map_add, add_sub_add_comm]
    rfl
  · rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, hL0, smul_zero]
  · rw [hL, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, hL, map_smul, ← smul_sub,
      ← mul_smul_comm]
    rfl
  · change star (L X) = -L X
    refine huniq (fun j ↦ ?_) (fun j ↦ ?_) ?_
    · have h1 := congrArg star (hL0 X j)
      rwa [star_mul, star_mul, (hP.isStarProjection j).isSelfAdjoint.star_eq, star_zero,
        ← mul_assoc] at h1
    · rw [mul_neg, neg_mul, hL0, neg_zero]
    · have h1 := congrArg star (hL X)
      have h2 : star (X - relativeClusterPinching hP hR X).val.1 =
          (X - relativeClusterPinching hP hR X).val.2 := (symmetricRelative R).sub_mem hX
        (relativeClusterPinching_mem_symmetricRelative hP hR hX)
      rw [star_mul, h2, hRs, ← (X - relativeClusterPinching hP hR X).property, ← hL, star_sub,
        star_mul, star_mul, hRs] at h1
      rw [neg_mul, mul_neg, sub_neg_eq_add, ← neg_sub (R * star (L X)), h1]
      abel

end Inverse

end Clusters

/-! ### Operators with a domain -/

section Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {κ : Type*}

/-- **A decomposition of an unbounded operator into clusters.** The projections `P_j`, for an
arbitrary index set, are mutually orthogonal with sum `1` and commute with `T`, and
`‖(T - ω_j) x‖ ≤ r_j ‖x‖` on the range of `P_j`. -/
structure IsClusterSplitting (T : E →ₗ.[ℂ] E) (P : κ → E →L[ℂ] E) (ω r : κ → ℝ) : Prop where
  /-- The projections are a resolution of the identity. -/
  isProjectionFamily : IsProjectionFamily P
  /-- `P_j` maps the domain to itself and commutes with `T`. -/
  map_mem (j : κ) {x y : E} (h : (x, y) ∈ T.graph) : (P j x, P j y) ∈ T.graph
  /-- The radii are nonnegative. -/
  nonneg (j : κ) : 0 ≤ r j
  /-- `T - ω_j` is bounded by `r_j` on the range of `P_j`. -/
  norm_sub_le (j : κ) {x y : E} (h : (x, y) ∈ T.graph) (hx : P j x = x) :
    ‖y - (ω j : ℂ) • x‖ ≤ r j * ‖x‖

namespace IsClusterSplitting

variable {T : E →ₗ.[ℂ] E} {P : κ → E →L[ℂ] E} {ω r : κ → ℝ} (h : IsClusterSplitting T P ω r)
include h

/-- `‖(T - c) x‖ ≥ m ‖x‖` for a point `c` at the distance at least `m` from every cluster. -/
theorem le_norm_sub {c m : ℝ} (hm : 0 ≤ m) (hc : ∀ j, r j + m ≤ |ω j - c|) {x y : E}
    (hxy : (x, y) ∈ T.graph) : m * ‖x‖ ≤ ‖y - (c : ℂ) • x‖ := by
  have hP := h.isProjectionFamily
  have h1 : ∀ j, m * ‖P j x‖ ≤ ‖P j (y - (c : ℂ) • x)‖ := fun j ↦ by
    have h2 := h.norm_sub_le j (h.map_mem j hxy) (hP.apply_apply j x)
    have h3 := _root_.norm_sub_le (P j (y - (c : ℂ) • x)) (P j y - (ω j : ℂ) • P j x)
    rw [show P j (y - (c : ℂ) • x) - (P j y - (ω j : ℂ) • P j x) =
      ((ω j - c : ℝ) : ℂ) • P j x by
        rw [map_sub, map_smul, Complex.ofReal_sub, sub_smul]; abel, norm_smul, Complex.norm_real,
      Real.norm_eq_abs] at h3
    nlinarith [mul_le_mul_of_nonneg_right (hc j) (norm_nonneg (P j x))]
  have h4 := hasSum_le (fun j ↦ show m ^ 2 * ‖P j x‖ ^ 2 ≤ ‖P j (y - (c : ℂ) • x)‖ ^ 2 by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (h1 j) 2) ((hP.hasSum_norm_sq x).mul_left (m ^ 2))
    (hP.hasSum_norm_sq _)
  rw [← mul_pow] at h4
  exact le_of_sq_le_sq h4 (norm_nonneg _)

/-- **The Schrieffer–Wolff transformation for infinitely many clusters.** Let the self-adjoint `T`
have the clusters `P_j` at `ω_j` with the radii `r_j`, pairwise separated, and let `c` be a real
point with `|ω_j - c| ≥ r_j + m` for all `j`. Let `C` bound the row sums of the weights
`min (|ω_j - c| + r_j, |ω_k - c| + r_k) / (|ω_j - ω_k| - r_j - r_k)`, `k ≠ j`
(`ManyBody.clusterWeight`). Let `V` be symmetric on the domain of `T` with
`‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`. If `v = a / m + b` satisfies `15 (C + 2) v ≤ 1`, there are a
bounded antihermitian `S` with `P_j S P_j = 0` and a symmetric `K` on the domain that commutes with
every `P_j`, with `e^S (T + V) e^{-S} = T + K`. The bounds are `‖S‖ ≤ 2 (C + 2) v`,
`‖K x‖ ≤ 2 v ‖(T - c) x‖`, and on every block `K` differs from `P_j V P_j` by at most
`30 (C + 2) v² ‖(T - c) x‖`. -/
theorem exists_isDomainConjugation [DecidableEq κ] (hT : IsSelfAdjoint T) {c m : ℝ} (hm : 0 < m)
    (hsep : ∀ j k, j ≠ k → r j + r k < |ω j - ω k|) (hc : ∀ j, r j + m ≤ |ω j - c|) {C : ℝ}
    (hC : 0 ≤ C)
    (hw : ∀ j (s : Finset κ), ∑ k ∈ s, clusterWeight (fun l ↦ ω l - c) r j k ≤ C)
    {V : T.domain →ₗ[ℂ] E} (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hv : 15 * (C + 2) * (a / m + b) ≤ 1) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsDomainConjugation T V S K ∧
      (∀ j, P j * S * P j = 0) ∧
      (∀ j (x : T.domain) (hx : P j x ∈ T.domain), K ⟨P j x, hx⟩ = P j (K x)) ∧
      ‖S‖ ≤ 2 * (C + 2) * (a / m + b) ∧
      (∀ x, ‖K x‖ ≤ 2 * (a / m + b) * ‖T x - (c : ℂ) • (x : E)‖) ∧
      ∀ j (x : T.domain), P j x = x →
        ‖K x - P j (V x)‖ ≤ 30 * (C + 2) * (a / m + b) ^ 2 * ‖T x - (c : ℂ) • (x : E)‖ := by
  have hP := h.isProjectionFamily
  obtain ⟨R, hR, hRs, hRn⟩ := exists_isResolventAt hT hm
    fun x ↦ h.le_norm_sub hm.le hc (T.mem_graph x)
  have hcR : ∀ j, Commute (P j) R := fun j ↦ hR.commute (h.map_mem j)
  have hsp : ∀ j, IsSpectralSeparation T (P j) (ω j) (r j) (-r j) := fun j ↦
    ⟨h.map_mem j, h.norm_sub_le j, fun _ _ ↦ by
      rw [add_neg_cancel, zero_mul]
      exact norm_nonneg _⟩
  choose A hAn hAT using fun j ↦ (hsp j).exists_inner hT (hP.isStarProjection j) (h.nonneg j)
  have hA := fun j ↦ (hsp j).apply_inner (hP.isStarProjection j) (hAT j)
  have htR : ∀ j, (A j + ((ω j - c : ℝ) : ℂ) • P j) * R = P j := fun j ↦
    ContinuousLinearMap.ext fun w ↦ by
      have h1 := (hA j).2.2 (hR.mem_graph w)
      rw [map_add, map_smul] at h1
      change A j (R w) + ((ω j - c : ℝ) : ℂ) • P j (R w) = P j w
      rw [eq_sub_of_add_eq h1, Complex.ofReal_sub, sub_smul]
      abel
  have hRt : ∀ j, R * (A j + ((ω j - c : ℝ) : ℂ) • P j) = P j := fun j ↦
    ContinuousLinearMap.ext fun w ↦ by
      have h1 := hR.apply_eq (hAT j w)
      change R (A j w + ((ω j - c : ℝ) : ℂ) • P j w) = P j w
      rw [← h1, h1, Complex.ofReal_sub, sub_smul, ← add_sub_assoc]
      exact h1
  obtain ⟨L₀, h1, h2, h3, h4⟩ := exists_cluster_inverse (e := fun l ↦ ω l - c) (r := r) hP hcR hAn
    (fun j ↦ ContinuousLinearMap.ext (hA j).2.1) (fun j ↦ ContinuousLinearMap.ext (hA j).1) htR hRt
    (fun j k hjk ↦ by rw [sub_sub_sub_cancel_right]; exact hsep j k hjk) hRs hC hw
  obtain ⟨X, hXs, rfl, hXn⟩ := exists_eq_mulSub hR hRs hs ha hb hV hRn
  rw [← div_eq_mul_inv] at hXn
  set v := a / m + b with hvdef
  obtain ⟨Z, hZ, h5, h6, h7⟩ :=
    _root_.ManyBody.exists_isDomainConjugation hR hRs hT h1
    (fun Y hY ↦ relativeClusterPinching_mem_symmetricRelative hP hcR hY) h4 one_le_two hC
    (fun Y ↦ by
      rw [two_mul]
      exact (_root_.norm_sub_le _ _).trans
        (add_le_add le_rfl (norm_relativeClusterPinching_le hP hcR Y))) h2
    (norm_relativeClusterPinching_le hP hcR) hXs (by
      refine le_trans ?_ hv
      rw [show (5 : ℝ) * (1 + 2) = 15 by norm_num]
      gcongr)
  have hproj : ∀ j (x : T.domain) (hx : P j x ∈ T.domain),
      T ⟨P j x, hx⟩ - (c : ℂ) • P j x = P j (T x - (c : ℂ) • (x : E)) := fun j x hx ↦ by
    rw [map_sub, map_smul,
      T.mem_graph_snd_inj (T.mem_graph ⟨P j x, hx⟩) (h.map_mem j (T.mem_graph x)) rfl]
  refine ⟨L₀ Z, _, hZ, h3 Z, fun j x hx ↦ ?_, h5.trans (by gcongr), fun x ↦ ?_, fun j x hx ↦ ?_⟩
  · rw [mulSub_apply, mulSub_apply, hproj]
    exact (congrArg (fun B : E →L[ℂ] E ↦ B (T x - (c : ℂ) • (x : E)))
      (hP.commute_pinching Z.val.1 j).eq).symm
  · refine (norm_mulSub_le _ x).trans ?_
    gcongr
    exact ((norm_fst_le _).trans h6).trans (by linarith)
  · have hx' : P j x ∈ T.domain := by rw [hx]; exact x.property
    have h8 := hproj j x hx'
    have h9 : (⟨P j x, hx'⟩ : T.domain) = x := Subtype.ext hx
    rw [h9, hx] at h8
    have h10 : P j (mulSub T c X.val.1 x) =
        mulSub T c (relativeClusterPinching hP hcR X).val.1 x := by
      rw [mulSub_apply, mulSub_apply, h8]
      have h11 := congrArg (fun B : E →L[ℂ] E ↦ B (T x - (c : ℂ) • (x : E)))
        (hP.pinching_block X.val.1 j)
      have h12 := congrArg (fun B : E →L[ℂ] E ↦ B (P j (T x - (c : ℂ) • (x : E))))
        (hP.commute_pinching X.val.1 j).eq
      change P j (hP.pinching X.val.1 (P j _)) = P j (X.val.1 (P j _)) at h11
      change P j (hP.pinching X.val.1 (P j _)) = hP.pinching X.val.1 (P j (P j _)) at h12
      rw [← h11, h12, hP.apply_apply]
      rfl
    rw [h10, mulSub_apply, mulSub_apply, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    refine (norm_fst_le (relativeClusterPinching hP hcR Z -
      relativeClusterPinching hP hcR X).val).trans (h7.trans ?_)
    calc 2 * ‖X‖ * (5 * (1 + 2) * (C + 2) * ‖X‖) = 30 * (C + 2) * ‖X‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

end IsClusterSplitting

end Domain

end ManyBody
