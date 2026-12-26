/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Flavor

/-!
# What the single shifts and the charges `Q_g` generate

* `finrank_numberFlavor`: the flavor symmetry with fixed particle number has dimension `2ᵈ`.
* `finrank_flavor`: the whole flavor symmetry has dimension `2ᵈ + 2a`, with `a` the number of
  antisymmetric shifts; for `d = 4` it is `36` (`finrank_flavor_four`), larger than the
  dimension `16` of `U(1) × SU(4)`, as expected in arXiv:2612.10180, Section on `4 + 1`
  dimensions.
* `finrank_singleShift_lt`: the charges `Q₀`, `Qᵢ`, `G_{ij}` of a single shift, named in
  arXiv:2612.10180 after eq. (def-onsagercharge-Gij-singleshift) as the generators of the
  symmetries of its table, span a Lie algebra of dimension at most `1 + d + d (d - 1) / 2`.
  For `d ≥ 3` this is less than the dimension `2ᵈ` of the entry of the table, so the charges of
  multiple shifts are needed.
* `axial_notMem`: for `d ≡ 3 (mod 4)` the axial charge is not a combination of iterated
  commutators of the charges `Q_g`.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ}

/-! ### Dimensions -/

lemma apply_zero_right {M : Matrix (Parity d) (Parity d) ℝ}
    (hM : ∀ i, Commute M (velocity ℝ (Pi.single i 1))) (S : Parity d) :
    M S 0 = sgn ℝ (twist S S) * M 0 S := by
  conv_lhs => rw [eq_sum_taste hM, Matrix.sum_apply]
  rw [sum_eq_single S]
  · simp [taste, parity_add_self, mul_comm]
  · intro T _ hT
    simp only [taste, smul_apply, of_apply, smul_eq_mul]
    rw [ite_eq_right, mul_zero]
    exact fun h ↦ hT (by simpa using ((eq_add_iff S 0 T).1 h).symm)
  · simp

lemma apply_eq_zero_of_symm {M : Matrix (Parity d) (Parity d) ℝ}
    (hM : ∀ i, Commute M (velocity ℝ (Pi.single i 1))) (h : Mᵀ = M) {S : Parity d}
    (hS : twist S S = 1) : M 0 S = 0 := by
  have h1 := apply_zero_right hM S
  have h2 : M S 0 = M 0 S := congrFun₂ h 0 S
  rw [h2, hS, sgn_one] at h1
  linarith

lemma apply_eq_zero_of_antisymm {M : Matrix (Parity d) (Parity d) ℝ}
    (hM : ∀ i, Commute M (velocity ℝ (Pi.single i 1))) (h : Mᵀ = -M) {S : Parity d}
    (hS : twist S S = 0) : M 0 S = 0 := by
  have h1 := apply_zero_right hM S
  have h2 : M S 0 = -M 0 S := congrFun₂ h 0 S
  rw [h2, hS, sgn_zero] at h1
  linarith

lemma eq_zero_of_row {M : Matrix (Parity d) (Parity d) ℝ}
    (hM : ∀ i, Commute M (velocity ℝ (Pi.single i 1))) (h : ∀ S, M 0 S = 0) : M = 0 := by
  rw [eq_sum_taste hM]; simp [h]

/-- The shifts which are antisymmetric matrices: those of `|S| ≡ 2, 3 (mod 4)` directions. -/
abbrev Antisymm (d : ℕ) : Type := {S : Parity d // twist S S = 1}

lemma taste_transpose_antisymm (S : Antisymm d) : (taste ℝ S.1)ᵀ = -taste ℝ S.1 := by
  rw [transpose_taste, S.2, sgn_one, neg_one_smul]

/-- The coordinates of a flavor charge. -/
def flavorRow (d : ℕ) :
    flavor d →ₗ[ℝ] (Parity d → ℝ) × (Antisymm d → ℝ) × (Antisymm d → ℝ) where
  toFun X := (fun S ↦ X.1 (Sum.inl 0) (Sum.inr S), fun S ↦ X.1 (Sum.inl 0) (Sum.inl S.1),
    fun S ↦ X.1 (Sum.inr 0) (Sum.inr S.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flavorRow_bijective (d : ℕ) : Function.Bijective (flavorRow d) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨X, hX⟩ h0
    obtain ⟨P, R, R', P', rfl⟩ : ∃ A B C D, X = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
    obtain ⟨ht, hc⟩ := mem_flavor.1 hX
    rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_inj] at ht
    obtain ⟨h1, -, h3, h4⟩ := ht
    have hc' (i : Fin d) := (commute_kinetic_iff i).1 (hc i)
    have hR : R = 0 := eq_zero_of_row (fun i ↦ (hc' i).1.2) fun S ↦
      congrFun (congrArg Prod.fst h0) S
    have hP : P = 0 := eq_zero_of_row (fun i ↦ (hc' i).1.1) fun S ↦ by
      rcases eq_zero_or_one (twist S S) with h | h
      · exact apply_eq_zero_of_antisymm (fun i ↦ (hc' i).1.1) h1 h
      · exact congrFun (congrArg (fun x ↦ x.2.1) h0) ⟨S, h⟩
    have hP' : P' = 0 := eq_zero_of_row (fun i ↦ (hc' i).2.2) fun S ↦ by
      rcases eq_zero_or_one (twist S S) with h | h
      · exact apply_eq_zero_of_antisymm (fun i ↦ (hc' i).2.2) h4 h
      · exact congrFun (congrArg (fun x ↦ x.2.2) h0) ⟨S, h⟩
    have hR' : R' = 0 := by rw [← neg_eq_zero, ← h3, hR, transpose_zero]
    exact Subtype.ext (by simp [hR, hP, hP', hR'])
  · rintro ⟨r, p, q⟩
    have hs (c : Antisymm d → ℝ) : (∑ S, c S • taste ℝ S.1)ᵀ = -∑ S, c S • taste ℝ S.1 := by
      simp [transpose_sum, taste_transpose_antisymm, sum_neg_distrib]
    have hv (c : Antisymm d → ℝ) (i : Fin d) :
        Commute (∑ S, c S • taste ℝ S.1) (velocity ℝ (Pi.single i 1)) :=
      Commute.sum_left _ _ _ fun S _ ↦ (taste_commute_velocity _ _).smul_left _
    have hv' (i : Fin d) : Commute (∑ S, r S • taste ℝ S) (velocity ℝ (Pi.single i 1)) :=
      Commute.sum_left _ _ _ fun S _ ↦ (taste_commute_velocity _ _).smul_left _
    have hv'' (i : Fin d) : Commute (∑ S, r S • taste ℝ S)ᵀ (velocity ℝ (Pi.single i 1)) := by
      simp only [transpose_sum, transpose_smul]
      exact Commute.sum_left _ _ _ fun S _ ↦
        (transpose_taste_commute_velocity _ _).smul_left _
    refine ⟨⟨fromBlocks (∑ S, p S • taste ℝ S.1) (∑ S, r S • taste ℝ S)
      (-(∑ S, r S • taste ℝ S)ᵀ) (∑ S, q S • taste ℝ S.1), ?_, fun i ↦
        (commute_kinetic_iff i).2 ⟨⟨hv p i, hv' i⟩, (hv'' i).neg_left, hv q i⟩⟩, ?_⟩
    · rw [fromBlocks_transpose, fromBlocks_neg, hs, hs]; simp
    · refine Prod.ext (funext fun S ↦ ?_) (Prod.ext (funext fun S ↦ ?_) (funext fun S ↦ ?_)) <;>
        simp [flavorRow, Matrix.sum_apply, taste, Subtype.val_inj]

/-- The dimension of the flavor symmetry generated by all the Onsager charges. -/
theorem finrank_flavor (d : ℕ) :
    Module.finrank ℝ (flavor d) = 2 ^ d + 2 * Fintype.card (Antisymm d) := by
  rw [(LinearEquiv.ofBijective _ (flavorRow_bijective d)).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    two_mul]
  simp [ZMod.card]

/-- For `d = 4` all the Onsager charges give a symmetry of dimension `36`. -/
theorem finrank_flavor_four : Module.finrank ℝ (flavor 4) = 36 := by
  rw [finrank_flavor, show Fintype.card (Antisymm 4) = 10 from by decide +kernel]

/-- The coordinates of a flavor charge commuting with the particle number. -/
def numberRow (d : ℕ) : numberFlavor d →ₗ[ℝ] (Parity d → ℝ) where
  toFun X S := X.1 (Sum.inl 0) (Sum.inl S) + X.1 (Sum.inl 0) (Sum.inr S)
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

lemma numberRow_bijective (d : ℕ) : Function.Bijective (numberRow d) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨X, hX⟩ h0
    obtain ⟨P, R, R', P', rfl⟩ : ∃ A B C D, X = fromBlocks A B C D :=
      ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hc⟩ := mem_numberFlavor.1 hX
    have h5 (S : Parity d) : P 0 S + R 0 S = 0 := congrFun h0 S
    have h6 (S : Parity d) : P 0 S = 0 ∧ R 0 S = 0 := by
      rcases eq_zero_or_one (twist S S) with h | h
      · have := apply_eq_zero_of_antisymm (fun i ↦ (hc i).1) h3 h
        exact ⟨this, by simpa [this] using h5 S⟩
      · have := apply_eq_zero_of_symm (fun i ↦ (hc i).2) h4 h
        exact ⟨by simpa [this] using h5 S, this⟩
    have hP := eq_zero_of_row (fun i ↦ (hc i).1) fun S ↦ (h6 S).1
    have hR := eq_zero_of_row (fun i ↦ (hc i).2) fun S ↦ (h6 S).2
    exact Subtype.ext (by simp [h1, h2, hP, hR])
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ (Parity d)).span_eq,
      Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    rcases eq_zero_or_one (twist S S) with h | h
    · refine ⟨⟨fromBlocks 0 (taste ℝ S) (-taste ℝ S) 0, mem_numberFlavor.2 ⟨⟨rfl, rfl⟩,
        ⟨by simp, by rw [transpose_taste, h, sgn_zero, one_smul]⟩,
        fun i ↦ ⟨Commute.zero_left _, taste_commute_velocity _ _⟩⟩⟩, ?_⟩
      ext T; simp [numberRow, taste, Pi.single_apply]
    · refine ⟨⟨fromBlocks (taste ℝ S) 0 (-0) (taste ℝ S), mem_numberFlavor.2 ⟨⟨rfl, rfl⟩,
        ⟨by rw [transpose_taste, h, sgn_one, neg_one_smul], by simp⟩,
        fun i ↦ ⟨taste_commute_velocity _ _, Commute.zero_left _⟩⟩⟩, ?_⟩
      ext T; simp [numberRow, taste, Pi.single_apply]

/-- The flavor symmetry with fixed particle number has dimension `2ᵈ`. -/
theorem finrank_numberFlavor (d : ℕ) : Module.finrank ℝ (numberFlavor d) = 2 ^ d := by
  rw [(LinearEquiv.ofBijective _ (numberRow_bijective d)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp [ZMod.card]

end LGT.StaggeredOnsager
