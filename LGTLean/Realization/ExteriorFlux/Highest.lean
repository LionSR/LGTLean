/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Residue
import LGTLean.Realization.FundamentalUniqueness

/-!
# A lower bound on the electric energy of a link with a given central charge

Setting: the representative functions `f` on `SU(N)` (`Space D₀`, with `D₀` the defining
representation), the states of one link. `E_{ij}` denotes the generator of the left translations
for the traceless matrix unit `e_{ij} - δ_{ij}/N`, and the electric energy is the Casimir operator
for generators with `tr(T_a T_b) = δ_{ab}/2`. Let `z₀ = e^{2πi/N} · 1` be the generator of the
centre, acting by left translation.

Let `p ≠ 0` be a finite-dimensional space of states, invariant under all `E_{ij}`, on which `z₀`
acts by `e^{2πi k/N}`, `0 ≤ k < N`, and the Casimir operator by the number `c`. Then

`c ≥ C_k`, `C_k = (N + 1) k (N - k) / (2 N)` (`exteriorCasimir N k`),

the value for the `k`-th exterior power of the defining representation. If equality holds, `p`
contains a highest vector with the weight of this power (`exteriorWeight k`). The normalization is
that of arXiv:hep-lat/0107007v2, (56)–(59).

*Idea of the proof.* `p` contains a highest vector `f`: `E_{ii} f = r_i f` and `E_{ij} f = 0` for
`i < j`. Its Casimir number is `½ ∑ r_i² + ¼ ∑_{i,j} |r_i - r_j|`. The action of `z₀` forces
`r_i ∈ ℤ - k/N`, with `∑ r_i = 0`, and for such `r` the number is at least
`C_k + ½ ∑ (r_i - w_i)²`, with `w` the weight of the exterior power.

## Main definitions

* `LGT.RepFunctions.IsHighest`

## Main results

* `LGT.RepFunctions.exists_highest_cost`, `LGT.RepFunctions.exteriorCasimir_le_of_invariant`
-/

open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N k : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)


/-- The function `f` satisfies the equations of a highest vector of weight `r` for the left
translations: `E_{ii} f = r_i f` for all `i` and `E_{ij} f = 0` for `i < j`. The case `f = 0` is
not excluded. -/
def IsHighest (f : Space D₀) (r : Fin N → ℝ) : Prop :=
  (∀ i, E₀ i i f = (r i : ℂ) • f) ∧ (∀ i j, i < j → E₀ i j f = 0)

/-- **The Casimir number of a highest vector**: if `f` is a highest vector of weight `r` and
`r_1 ≥ r_2 ≥ …`, then the Casimir operator multiplies `f` by `½ ∑ r_i² + ¼ ∑_{i,j} |r_i - r_j|`.
-/
theorem IsHighest.casimir_eq {f : Space D₀} {r : Fin N → ℝ} (h : IsHighest f r)
    (hr : Antitone r) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra D₀} (hT : IsColourBasis T) :
    casimir T f = (weightNumber r : ℂ) • f := by
  let e := E₀
  have he : IsUnits e := isUnits_tracelessUnit
  have hdiag : ∀ i, e i i f = (r i : ℂ) • f := h.1
  have hlt : ∀ i j, i < j → e i j (e j i f) = ((|r i - r j| : ℝ) : ℂ) • f := by
    intro i j hij
    have hu : e i j f = 0 := h.2 _ _ hij
    rw [he.comm_apply, hu, map_zero, zero_add, ite_eq_left rfl, ite_eq_left rfl, hdiag,
      hdiag, ← sub_smul, abs_of_nonneg (sub_nonneg.mpr (hr hij.le)), Complex.ofReal_sub]
  have hterm : ∀ i j, e i j (e j i f) + e j i (e i j f) =
      (((if i = j then 2 * r i ^ 2 else 0) + |r i - r j| : ℝ) : ℂ) • f := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h0 : e i j f = 0 := h.2 _ _ hij
      rw [h0, map_zero, add_zero, ite_eq_right hij.ne, zero_add, hlt i j hij]
    · rw [hdiag, map_smul, hdiag, smul_smul, ← add_smul, ite_eq_left rfl, sub_self,
        abs_zero, add_zero]
      push_cast
      congr 1
      ring
    · have h0 : e j i f = 0 := h.2 _ _ hij
      rw [h0, map_zero, zero_add, ite_eq_right hij.ne', zero_add, abs_sub_comm, hlt j i hij]
  have htotal := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ ↦
    sum_congr (s₁ := univ) (s₂ := univ) rfl fun j _ ↦ hterm i j
  simp only [sum_add_distrib, ← sum_smul, ← Complex.ofReal_sum] at htotal
  rw [sum_comm (f := fun i j ↦ e j i (e i j f)), ← two_smul ℂ] at htotal
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum] at htotal
  rw [casimir_eq_units hT]
  change (1 / 2 : ℂ) • ∑ i, ∑ j, e i j (e j i f) = _
  apply (smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0))
  dsimp only
  rw [smul_smul, show (4 : ℂ) * (1 / 2) = 2 by norm_num, htotal, smul_smul]
  congr 1
  unfold weightNumber
  push_cast
  ring

variable [NeZero N]
variable {z₀ : specialUnitaryGroup (Fin N) ℂ}

/-- If `f ≠ 0` has the eigenvalue `e^{2πi k/N}` under the central element `e^{2πi/N} · 1`, then
every eigenvalue of `E_{ii}` on `f` lies in `ℤ - k/N`. -/
theorem diagonal_residue (hz₀ : D₀ z₀ = rootN N • 1) {f : Space D₀} (hf : f ≠ 0)
    (hc : leftHom D₀ z₀ f = rootN N ^ k • f)
    {i : Fin N} {w : ℂ} (hw : E₀ i i f = w • f) :
    ∃ z : ℤ, w = z - (k : ℂ) / N := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨l, hl, hω⟩ := exists_joint_eigenvalue (p := fun l : ℤ ↦ (l : ℂ) / N)
    (q := fun l : ℤ ↦ rootN N ^ (-l)) (fun l m h ↦ by
      have h' := (div_left_inj₀ hn).mp h
      exact_mod_cast h') (iSup_weight_inf_centre hz₀ i) hf hw hc
  have hd : rootN N ^ ((k : ℤ) - -l) = 1 := by
    rw [zpow_sub₀ rootN_ne_zero, zpow_natCast, hω, div_self (zpow_ne_zero _ rootN_ne_zero)]
  obtain ⟨m, hm⟩ := (isPrimitiveRoot_rootN.zpow_eq_one_iff_dvd _).mp hd
  refine ⟨m, ?_⟩
  have hs : l = (N : ℤ) * m - k := by omega
  rw [hl, hs]
  push_cast
  field_simp

/-- A nonzero finite-dimensional space that is invariant under all `E_{ij}`, and on which the
central element `e^{2πi/N} · 1` acts by `e^{2πi k/N}`, contains a nonzero highest vector of weight
`r_i = z_i - k/N`, with integers `z_1 ≥ z_2 ≥ …` of sum `k`. -/
theorem exists_highest_residue (hz₀ : D₀ z₀ = rootN N • 1)
    {p : Submodule ℂ (Space D₀)} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, E₀ i j f ∈ p)
    (hc : ∀ f ∈ p, leftHom D₀ z₀ f = rootN N ^ k • f) :
    ∃ f ∈ p, f ≠ 0 ∧ ∃ z : Fin N → ℝ, Antitone z ∧ ∑ i, z i = k ∧
      (∀ i, ∃ l : ℤ, z i = l) ∧ IsHighest f (fun i ↦ z i - k / (N : ℝ)) := by
  obtain ⟨f, hfp, hf, ⟨m, hm⟩, hu⟩ := isUnits_tracelessUnit.exists_highest_weight hp hinv
  choose v hv using fun i ↦ diagonal_residue hz₀ hf (hc f hfp) (hm i)
  let z : Fin N → ℝ := fun i ↦ v i
  have hm' : ∀ i, m i = ((z i - k / (N : ℝ) : ℝ) : ℂ) := by
    intro i
    unfold z
    push_cast
    exact hv i
  refine ⟨f, hfp, hf, z, ?_, ?_, fun i ↦ ⟨v i, rfl⟩, fun i ↦ ?_, hu⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    obtain ⟨a, ha⟩ := isUnits_tracelessUnit.exists_nat_of_primitive h.ne hinv hfp hf
      (c := m i - m j) (by rw [hm, hm, sub_smul]) (hu i j h)
    rw [hm' i, hm' j, ← Complex.ofReal_sub, sub_sub_sub_cancel_right,
      ← Complex.ofReal_natCast] at ha
    exact sub_nonneg.mp ((Complex.ofReal_injective ha).symm ▸ (a.cast_nonneg : (0 : ℝ) ≤ a))
  · have hs := LinearMap.congr_fun (sum_leftGen_tracelessUnit (n := Fin N)) f
    simp only [LinearMap.sum_apply, hm, ← sum_smul, LinearMap.zero_apply] at hs
    have h := (smul_eq_zero.mp hs).resolve_right hf
    simp only [hm', ← Complex.ofReal_sum, Complex.ofReal_eq_zero, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [mul_div_cancel₀ _ hn] at h
    exact sub_eq_zero.mp h
  · rw [← hm']
    exact hm i

/-- **Lower bound with a remainder.** Let `0 ≤ k < N`, and let `p ≠ 0` be a finite-dimensional
space, invariant under all `E_{ij}`, on which the central element `e^{2πi/N} · 1` acts by
`e^{2πi k/N}` and the Casimir operator by `c`. Then `p` contains a nonzero highest vector of some
weight `r` with `C_k + ½ ∑_i (r_i - w_i)² ≤ c`, where `C_k = exteriorCasimir N k` and
`w = exteriorWeight k`. -/
theorem exists_highest_cost (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    {p : Submodule ℂ (Space D₀)} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, E₀ i j f ∈ p)
    (hc : ∀ f ∈ p, leftHom D₀ z₀ f = rootN N ^ k • f)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T)
    {c : ℝ} (hcas : ∀ f ∈ p, casimir T f = (c : ℂ) • f) :
    ∃ f ∈ p, f ≠ 0 ∧ ∃ r : Fin N → ℝ, IsHighest f r ∧
      exteriorCasimir N k + (∑ i, (r i - exteriorWeight k i) ^ 2) / 2 ≤ c := by
  obtain ⟨f, hfp, hf, z, hz, hs, hi, hfh⟩ := exists_highest_residue hz₀ hp hinv hc
  have hanti : Antitone (fun i ↦ z i - k / (N : ℝ)) :=
    fun _ _ hij ↦ sub_le_sub (hz hij) le_rfl
  have h := hfh.casimir_eq hanti hT
  rw [hcas f hfp, ← sub_eq_zero, ← sub_smul] at h
  have he := Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hf))
  refine ⟨f, hfp, hf, _, hfh, ?_⟩
  rw [he]
  simp only [exteriorWeight, sub_sub_sub_cancel_right]
  apply exteriorCasimir_stability hk hz hs
  intro i
  obtain ⟨l, hl⟩ := hi i
  rw [hl]
  rcases le_or_gt l 0 with hle | hgt
  · exact Or.inl (by exact_mod_cast hle)
  exact Or.inr (by exact_mod_cast (show 1 ≤ l by omega))

/-- **The exterior power has the least Casimir number for its central character.** Under the
hypotheses of `exists_highest_cost`, `C_k ≤ c`, and if `c ≤ C_k`, then `p` contains a nonzero
highest vector with the weight of the `k`-th exterior power. The space `p` need not be
irreducible. -/
theorem exteriorCasimir_le_of_invariant (hk : k < N) (hz₀ : D₀ z₀ = rootN N • 1)
    {p : Submodule ℂ (Space D₀)} [FiniteDimensional ℂ p] (hp : p ≠ ⊥)
    (hinv : ∀ i j, ∀ f ∈ p, E₀ i j f ∈ p)
    (hc : ∀ f ∈ p, leftHom D₀ z₀ f = rootN N ^ k • f)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D₀} (hT : IsColourBasis T)
    {c : ℝ} (hcas : ∀ f ∈ p, casimir T f = (c : ℂ) • f) :
    exteriorCasimir N k ≤ c ∧
      (c ≤ exteriorCasimir N k → ∃ f ∈ p, f ≠ 0 ∧ IsHighest f (exteriorWeight k)) := by
  obtain ⟨f, hfp, hf, r, hr, hcost⟩ := exists_highest_cost hk hz₀ hp hinv hc hT hcas
  have hnn : 0 ≤ ∑ i, (r i - exteriorWeight k i) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, fun h ↦ ⟨f, hfp, hf, ?_⟩⟩
  have hs : ∑ i, (r i - exteriorWeight k i) ^ 2 = 0 := by linarith
  have he : r = exteriorWeight k := by
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs i (mem_univ i)))
  exact he ▸ hr

end LGT.RepFunctions

end
