/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternMassDensity

/-!
# The electric energy of a link in a state of low energy

The low states of quarks with a small mass are obtained by two successive transformations: one
removes the flux, and the other, which is quasi-local relative to the energies of the walls and of
the mass, leads to the fillings of the sublattices. The two lemmas bound the mean of an energy,
which is an unbounded observable, before each of them.

* `LGT.YangMills.MatterSites.IsPatternEnergy.tsum_patternEnergy_le`: every energy of the walls in a
  state `w`, from the energy of the state `U₂ w`;
* `LGT.YangMills.MatterSites.tsum_electric_le`: the electric energy of a link in a state `U₁* w`,
  from the energies of the walls in the state `w`.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {n : Type*} [Fintype n] {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ}

/-- **The electric energy of a link in the state `U* χ`**, if the energies of the walls are at most
`ρ` in the state `χ` and `U` is quasi-local. -/
theorem tsum_electric_le {ev : κ → ℝ} {a ρ c₁ c₂ q : ℝ} (hJ : 0 ≤ J) (hJi : 0 ≤ Ji) (hJe : 0 < Je)
    (hu : ∀ f e k, 0 ≤ u f e k) (hadd : ∀ e k, u false e k + u true e k = a * ev k) (ha : 0 < a)
    (hev : ∀ k, 0 ≤ ev k) (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hq : 0 ≤ q)
    {𝒞 : Finset (E ⊕ V) →
      Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hQ : IsQuasiLocal (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je 𝒞 c₁ c₂ q U)
    (h𝒞 : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)) (g : (E × Bool ⊕ (E ⊕ V) → ℝ) → ℂ),
      (∀ ψ x, D ψ x = g (energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X x) * ψ x) →
        D * A ∈ 𝒞 X) {e : E} (h1 : 1 ∈ 𝒞 (hopSites Λ e)) {χ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hχ : ‖χ‖ = 1) (hρ : 0 ≤ ρ)
    (hen : ∀ b, Summable (fun x ↦ patternEnergy Λ o u J Ji b x * ‖χ x‖ ^ 2) ∧
      ∑' x, patternEnergy Λ o u J Ji b x * ‖χ x‖ ^ 2 ≤ ρ) :
    Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖star U χ x‖ ^ 2) ∧
      a * ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖star U χ x‖ ^ 2 ≤
        9 * ρ + q * Real.exp (c₁ * 3) * (3 * ρ / c₂ + Je) := by
  classical
  have hnn : ∀ J' : ℝ, 0 ≤ J' → ∀ b' x, 0 ≤ patternEnergy (n := n) Λ o u J' Ji b' x := by
    rintro J' hJ' (⟨e', _ | _⟩ | s') x
    · exact add_nonneg (hu _ _ _) (mul_nonneg hJ'
        (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
    · exact hu _ _ _
    · rw [patternEnergy]; split_ifs; exacts [le_rfl, hJi]
  have hle : ∀ b' x, patternEnergy (n := n) Λ o u 0 Ji b' x ≤ patternEnergy Λ o u J Ji b' x := by
    rintro (⟨e', _ | _⟩ | s') x
    · change _ + 0 * _ ≤ _ + J * _
      rw [zero_mul]
      exact add_le_add le_rfl (mul_nonneg hJ
        (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
    · exact le_rfl
    · exact le_rfl
  have h3 : ∀ b', Summable (fun x ↦ patternEnergy Λ o u 0 Ji b' x * ‖χ x‖ ^ 2) ∧
      ∑' x, patternEnergy Λ o u 0 Ji b' x * ‖χ x‖ ^ 2 ≤ ρ * ‖χ‖ ^ 2 := fun b' ↦ by
    obtain ⟨h4, h5⟩ := hen b'
    have h6 := fun x ↦ mul_le_mul_of_nonneg_right (hle b' x) (sq_nonneg ‖χ x‖)
    have h7 := Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg (hnn 0 le_rfl b' x) (sq_nonneg _)) h6 h4
    refine ⟨h7, (h7.tsum_le_tsum h6 h4).trans ?_⟩
    rw [hχ, one_pow, mul_one]
    exact h5
  have hcard : ((hopSites Λ e).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
  obtain ⟨h4, h5⟩ := hQ.tsum_labelEnergy_le hJe (hnn 0 le_rfl) hc₂ h𝒞 card_patternSupport_le
    (X₀ := hopSites Λ e) ⟨.inl e, inl_mem_hopSites.2 rfl⟩ h1 hρ (fun b' ↦ (h3 b').1)
    fun b' ↦ (h3 b').2
  have h6 : ∀ x : E ⊕ V → κ × Finset n, a * ev (x (.inl e)).1 ≤
      ∑ b', if patternSupport Λ b' ⊆ hopSites Λ e then patternEnergy Λ o u 0 Ji b' x else 0 := by
    intro x
    have h7 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({.inl (e, true), .inl (e, false)} : Finset (E × Bool ⊕ (E ⊕ V))))
      (f := fun b' ↦ if patternSupport Λ b' ⊆ hopSites Λ e then
        patternEnergy Λ o u 0 Ji b' x else 0) fun b' _ _ ↦ by
          split_ifs
          exacts [hnn 0 le_rfl b' x, le_rfl]
    rw [Finset.sum_pair (by simp)] at h7
    refine le_trans (le_of_eq ?_) h7
    rw [ite_eq_left (show patternSupport Λ (.inl (e, true)) ⊆ hopSites Λ e from subset_rfl),
      ite_eq_left (show patternSupport Λ (.inl (e, false)) ⊆ hopSites Λ e from subset_rfl), ← hadd]
    change _ = u true e _ + (u false e _ + 0 * _)
    ring
  have h7 := fun x ↦ mul_le_mul_of_nonneg_right (h6 x) (sq_nonneg ‖star U χ x‖)
  have h8 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (mul_nonneg
    ha.le (hev _)) (sq_nonneg _)) h7 h4
  have h9 : Summable (fun x : E ⊕ V → κ × Finset n ↦
      ev (x (.inl e)).1 * ‖star U χ x‖ ^ 2) := by
    refine (h8.mul_left a⁻¹).congr fun x ↦ ?_
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  refine ⟨h9, ?_⟩
  rw [← tsum_mul_left]
  simp only [← mul_assoc]
  refine (h8.tsum_le_tsum h7 h4).trans (h5.trans ?_)
  rw [hχ, one_pow, mul_one]
  have h10 : ((Finset.univ.filter fun b' ↦ patternSupport Λ b' ⊆ hopSites Λ e).card : ℝ) ≤ 9 :=
    (card_patternSupport_le _).trans (by linarith)
  have h11 : 0 ≤ 3 * ρ / c₂ + Je := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_right h10 hρ) ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq) h11
  exact mul_le_mul_of_nonneg_left hcard hc₁

variable [LinearOrder n] [Nonempty n] {s : V → Bool}
  {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
  {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
  {q : V → Finset n → ℂ} {r : V ↪ ℕ}

/-- **The energies of the walls in a state `w`**, if every single energy has a mean of at
most `D` in the state `U₂ w`. -/
theorem IsPatternEnergy.tsum_patternEnergy_le_of_local [Nontrivial V]
    (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) {U₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {c c' ρ D : ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hρ : 0 ≤ ρ)
    (hU₂ : U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hQ : IsQuasiLocal (massEnergy Λ o u J Ji m s) (massSupport Λ) (J / Fintype.card n)
      (massSpace Λ o u J Ji q r 𝒲 C) c c' ρ U₂) {w : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hw : ‖w‖ = 1) (hD0 : 0 ≤ D)
    (hbs : ∀ b, Summable fun x ↦ massEnergy Λ o u J Ji m s b x * ‖U₂ w x‖ ^ 2)
    (hD : ∀ b, ∑' x, massEnergy Λ o u J Ji m s b x * ‖U₂ w x‖ ^ 2 ≤ D)
    (b : E × Bool ⊕ (E ⊕ V)) :
    Summable (fun x ↦ patternEnergy Λ o u J Ji b x * ‖w x‖ ^ 2) ∧
      ∑' x, patternEnergy Λ o u J Ji b x * ‖w x‖ ^ 2 ≤
        12 * D + ρ * Real.exp (c * 3) * (4 * D / c' + J / Fintype.card n) := by
  classical
  have hJ := hE.div_pos
  have hCC := Unitary.mem_iff.1 hC.mem_unitary
  have hspace := hE.isVacuumSpace (Λ := Λ) (q := q) (r := r) h𝒲 hC hs hconn hm
  have hpos : ∀ (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) (x : E ⊕ V → κ × Finset n),
      0 ≤ massEnergy Λ o u J Ji m s b x := by
    rintro (b | v) x
    exacts [hE.nonneg b x, mul_nonneg hm.le (defect_nonneg v x)]
  have hU2 : ∀ ψ, star U₂ (U₂ ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU₂).1
  have hφ : ‖U₂ w‖ = 1 := by
    rw [← hw, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
      ← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun z ↦ √(RCLike.re ⟪w, z⟫_ℂ)) (hU2 w)
  -- a link whose sites contain the support
  obtain ⟨e, he⟩ : ∃ e, patternSupport Λ b ⊆ hopSites Λ e := by
    rcases b with ⟨e, f⟩ | e | v
    · exact ⟨e, subset_rfl⟩
    · exact ⟨e, Finset.singleton_subset_iff.2 (inl_mem_hopSites.2 rfl)⟩
    · obtain ⟨e, he⟩ := exists_link_of_connected hconn v
      exact ⟨e, Finset.singleton_subset_iff.2 (inr_mem_hopSites.2 he)⟩
  have hcard : ((hopSites Λ e).card : ℝ) ≤ 3 := by exact_mod_cast Finset.card_le_three
  obtain ⟨h4, h5⟩ := hQ.tsum_labelEnergy_le hJ hpos hc'
    (fun X O hO D' g hD' ↦ hspace.diagonal_mul X O hO D' g hD') card_massSupport_le
    (X₀ := hopSites Λ e) ⟨.inl e, inl_mem_hopSites.2 rfl⟩
    (one_mem_massSpace hCC.2 (hopSites_mem_linkSupports e)) hD0 hbs fun b ↦ by
      rw [hφ, one_pow, mul_one]
      exact hD b
  rw [hU2, hφ, one_pow, mul_one] at h5
  rw [hU2] at h4
  have h6 : ∀ x, patternEnergy Λ o u J Ji b x * ‖w x‖ ^ 2 ≤
      (∑ b', if massSupport Λ b' ⊆ hopSites Λ e then
        massEnergy Λ o u J Ji m s b' x else 0) * ‖w x‖ ^ 2 := fun x ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun b' ↦
      if massSupport Λ b' ⊆ hopSites Λ e then massEnergy Λ o u J Ji m s b' x else 0)
      (fun b' _ ↦ ?_) (Finset.mem_univ (Sum.inl b)))
    · exact (ite_eq_left (show massSupport Λ (.inl b) ⊆ hopSites Λ e from he)).symm
    · split_ifs
      exacts [hpos b' x, le_rfl]
  have h7 := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hE.nonneg b x) (sq_nonneg _)) h6 h4
  refine ⟨h7, (h7.tsum_le_tsum h6 h4).trans (h5.trans ?_)⟩
  have h10 : ((Finset.univ.filter fun b' ↦ massSupport Λ b' ⊆ hopSites Λ e).card : ℝ) ≤ 12 :=
    (card_massSupport_le _).trans (by linarith)
  have h11 : 0 ≤ 4 * D / c' + J / Fintype.card n := by positivity
  refine add_le_add (mul_le_mul_of_nonneg_right h10 hD0) ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hρ) h11
  exact mul_le_mul_of_nonneg_left hcard hc

/-- **The energies of the walls in a state `w`**, if the state `U₂ w` has the energy `D`. -/
theorem IsPatternEnergy.tsum_patternEnergy_le [Nontrivial V] (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hm : 0 < m) {U₂ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {c c' ρ D : ℝ} (hc : 0 ≤ c) (hc' : 0 < c') (hρ : 0 ≤ ρ)
    (hU₂ : U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)))
    (hQ : IsQuasiLocal (massEnergy Λ o u J Ji m s) (massSupport Λ) (J / Fintype.card n)
      (massSpace Λ o u J Ji q r 𝒲 C) c c' ρ U₂) {w : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hw : ‖w‖ = 1) (hsum : Summable fun x ↦ (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ w x‖ ^ 2)
    (hD : ∑' x, (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ w x‖ ^ 2 ≤ D)
    (b : E × Bool ⊕ (E ⊕ V)) :
    Summable (fun x ↦ patternEnergy Λ o u J Ji b x * ‖w x‖ ^ 2) ∧
      ∑' x, patternEnergy Λ o u J Ji b x * ‖w x‖ ^ 2 ≤
        12 * D + ρ * Real.exp (c * 3) * (4 * D / c' + J / Fintype.card n) := by
  classical
  have hpos : ∀ (b : (E × Bool ⊕ (E ⊕ V)) ⊕ V) (x : E ⊕ V → κ × Finset n),
      0 ≤ massEnergy Λ o u J Ji m s b x := by
    rintro (b | v) x
    exacts [hE.nonneg b x, mul_nonneg hm.le (defect_nonneg v x)]
  have hD0 : 0 ≤ D := (tsum_nonneg fun x ↦ mul_nonneg
    (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _)).trans hD
  have hle : ∀ b x, massEnergy Λ o u J Ji m s b x * ‖U₂ w x‖ ^ 2 ≤
      (∑ b, massEnergy Λ o u J Ji m s b x) * ‖U₂ w x‖ ^ 2 := fun b x ↦
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun b _ ↦ hpos b x) (Finset.mem_univ b))
      (sq_nonneg _)
  have hbs : ∀ b, Summable fun x ↦ massEnergy Λ o u J Ji m s b x * ‖U₂ w x‖ ^ 2 := fun b ↦
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hpos b x) (sq_nonneg _)) (hle b) hsum
  exact hE.tsum_patternEnergy_le_of_local h𝒲 hC hs hconn hm hc hc' hρ hU₂ hQ hw hD0 hbs
    (fun b ↦ ((hbs b).tsum_le_tsum (hle b) hsum).trans hD) b

end MatterSites

end YangMills

end LGT

end
