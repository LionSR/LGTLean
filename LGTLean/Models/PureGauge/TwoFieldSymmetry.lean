/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldSplitting

/-!
# The positive ground state has the symmetries of the lattice

The theory in two fields of a finite group on a finite lattice, `a > 0`, `b, J, h ≥ 0`.

* `LGT.TwoFieldSymmetry.eq_of_positive`: the positive eigenvector of `C - H` with the norm one is
  unique.
* `LGT.TwoFieldSymmetry.LatticeSymmetry`: permutations of the links, the vertices and the plaquettes
  that preserve the ends of the links and the holonomies.
* `LGT.TwoFieldSymmetry.LatticeSymmetry.comp_eq`: **the positive eigenvector is invariant under
  every symmetry of the lattice.**
* `LGT.TwoFieldSymmetry.comp_eq_of_isLowest`: so is every lowest state, since there is one only.
-/

open Finset Matrix Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.TwoFieldSymmetry

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x} {a b J h : ℝ}

/-- **The positive eigenvector is unique.** -/
theorem eq_of_positive (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l l' : ℝ}
    {Ω Ω' : (E → G) → ℝ} (hΩ : ∀ g, 0 < Ω g) (h1 : Ω ⬝ᵥ Ω = 1)
    (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω) (hΩ' : ∀ g, 0 < Ω' g) (h1' : Ω' ⬝ᵥ Ω' = 1)
    (hl' : eventMatrix Λ plaq a b J h *ᵥ Ω' = l' • Ω') : Ω' = Ω := by
  classical
  have hpos : 0 < Ω ⬝ᵥ Ω' := sum_pos (fun g _ ↦ mul_pos (hΩ g) (hΩ' g)) ⟨1, mem_univ _⟩
  have hll : l' = l := by
    have h2 : Ω ⬝ᵥ eventMatrix Λ plaq a b J h *ᵥ Ω' = (eventMatrix Λ plaq a b J h *ᵥ Ω) ⬝ᵥ Ω' := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      congr 2
      exact (conjTranspose_eq_transpose_of_trivial _).symm.trans isHermitian_eventMatrix
    rw [hl, hl', dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h2
    exact mul_right_cancel₀ hpos.ne' h2
  subst hll
  set u := Ω' - (Ω ⬝ᵥ Ω') • Ω with hu
  have hu0 : u = 0 := by
    by_contra hne
    have h3 : Ω ⬝ᵥ u = 0 := by
      rw [hu, dotProduct_sub, dotProduct_smul, h1, smul_eq_mul, mul_one, sub_self]
    have h4 : eventMatrix Λ plaq a b J h *ᵥ u = l' • u := by
      rw [hu, mulVec_sub, mulVec_smul, hl, hl', smul_sub, smul_comm]
    have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    have h5 := PositiveSplitting.eigenvalue_sub_le (t := 1)
      (c := (Fintype.card E).factorial * (a * (Fintype.card G : ℝ)⁻¹) ^ Fintype.card E)
      (eventMatrix_nonneg ha.le hb hJ hh) hΩ h1 hl h4 hne h3 (n := Fintype.card E) (by positivity)
      (fun g g' ↦ TwoFieldSplitting.le_pow_apply ha.le hb hJ hh _ univ card_univ g g'
        fun e he ↦ absurd (mem_univ e) he) one_pos
    have h6 : 0 < (Fintype.card E).factorial * (a * (Fintype.card G : ℝ)⁻¹) ^ Fintype.card E *
        1 ^ Fintype.card E / (Fintype.card E).factorial * Real.exp (-(1 * l')) / 1 := by
      positivity
    linarith
  have h3 : Ω' = (Ω ⬝ᵥ Ω') • Ω := sub_eq_zero.1 hu0
  have h4 : (Ω ⬝ᵥ Ω') ^ 2 = 1 := by
    have h5 := h1'
    rw [h3, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at h5
    rw [sq, h5]
  have h5 : Ω ⬝ᵥ Ω' = 1 := by nlinarith
  rw [h3, h5, one_smul]

variable (G Λ plaq) in
/-- **A symmetry of the lattice.** -/
structure LatticeSymmetry where
  /-- The permutation of the links. -/
  link : Equiv.Perm E
  /-- The permutation of the vertices. -/
  vertex : Equiv.Perm V
  /-- The permutation of the plaquettes. -/
  square : Equiv.Perm P
  src_link : ∀ e, Λ.src (link e) = vertex (Λ.src e)
  dst_link : ∀ e, Λ.dst (link e) = vertex (Λ.dst e)
  holonomy_eq : ∀ p (g : E → G), (plaq p).2.holonomy (g ∘ link) = (plaq (square p)).2.holonomy g

namespace LatticeSymmetry

variable (σ : LatticeSymmetry G Λ plaq)

/-- The operator commutes with the symmetry. -/
theorem eventMatrix_comp (F : (E → G) → ℝ) (g : E → G) :
    (eventMatrix Λ plaq a b J h *ᵥ fun g ↦ F (g ∘ σ.link)) g =
      (eventMatrix Λ plaq a b J h *ᵥ F) (g ∘ σ.link) := by
  classical
  rw [eventMatrix_mulVec, eventMatrix_mulVec]
  congr 1
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp σ.link]
      refine sum_congr rfl fun e _ ↦ congrArg _ (sum_congr rfl fun x _ ↦ congrArg F ?_)
      rw [update_comp_equiv, Equiv.symm_apply_apply]
    · congr 1
      rw [← Equiv.sum_comp σ.square]
      simp only [σ.holonomy_eq]
  · congr 1
    · congr 1
      rw [← Equiv.sum_comp σ.vertex]
      refine sum_congr rfl fun v _ ↦ congrArg _ (sum_congr rfl fun x _ ↦ congrArg F ?_)
      funext e
      have h1 : ∀ u, (Pi.mulSingle (σ.vertex v) x : V → G) (σ.vertex u) =
          (Pi.mulSingle v x : V → G) u := fun u ↦ by
        simp only [Pi.mulSingle_apply, σ.vertex.injective.eq_iff]
      simp only [Function.comp_apply, gaugeAct, σ.src_link, σ.dst_link, h1]
    · congr 1
      rw [← Equiv.sum_comp σ.link]
      rfl

/-- **The positive eigenvector is invariant.** -/
theorem comp_eq (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ} {Ω : (E → G) → ℝ}
    (hΩ : ∀ g, 0 < Ω g) (h1 : Ω ⬝ᵥ Ω = 1) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    (g : E → G) : Ω (g ∘ σ.link) = Ω g := by
  have h2 := eq_of_positive ha hb hJ hh hΩ h1 hl (Ω' := fun g ↦ Ω (g ∘ σ.link)) (l' := l)
    (fun g ↦ hΩ _) ?_ ?_
  · exact congrFun h2 g
  · rw [← h1]
    exact Equiv.sum_comp (Equiv.arrowCongr σ.link.symm (Equiv.refl G)) fun g ↦ Ω g * Ω g
  · funext g
    rw [eventMatrix_comp, hl]
    rfl

end LatticeSymmetry

/-- **The positive eigenvector with the norm one.** -/
theorem exists_unit_eigenvector (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    ∃ (l : ℝ) (Ω : (E → G) → ℝ), (∀ g, 0 < Ω g) ∧ Ω ⬝ᵥ Ω = 1 ∧
      eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω := by
  classical
  obtain ⟨l, Ω₀, hΩ₀, hl₀⟩ := exists_pos_eigenvector (Λ := Λ) (plaq := plaq) (G := G) ha hb hJ hh
  have hS : 0 < Ω₀ ⬝ᵥ Ω₀ := sum_pos (fun g _ ↦ mul_pos (hΩ₀ g) (hΩ₀ g)) ⟨1, mem_univ _⟩
  have hr0 : 0 < (√(Ω₀ ⬝ᵥ Ω₀))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hS)
  refine ⟨l, (√(Ω₀ ⬝ᵥ Ω₀))⁻¹ • Ω₀, fun g ↦ mul_pos hr0 (hΩ₀ g), ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hS.le, inv_mul_cancel₀ hS.ne']
  · rw [mulVec_smul, hl₀, smul_comm]

/-- **Every lowest state is a multiple of a positive function with all symmetries of the
lattice.** -/
theorem exists_eq_smul (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {E₀ : ℝ}
    {f : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f) :
    ∃ (c : ℂ) (Ω : (E → G) → ℝ), (∀ g, f g = c * Ω g) ∧
      ∀ (σ : LatticeSymmetry G Λ plaq) (g : E → G), Ω (g ∘ σ.link) = Ω g := by
  classical
  obtain ⟨E₁, f₁, hf₁, hgap⟩ :=
    TwoFieldSplitting.hasGap (G := G) (Λ := Λ) (plaq := plaq) ha hb hJ hh
  obtain ⟨l, Ω, hΩ, h1, hl⟩ := exists_unit_eigenvector (G := G) (Λ := Λ) (plaq := plaq) ha hb hJ hh
  have hg : 0 < a * ((Fintype.card G : ℝ)⁻¹) ^ Fintype.card E *
      Real.exp (-(totalCoupling V E P a b J h / a)) := by
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    positivity
  -- all lowest states are multiples of `f₁`
  have key : ∀ {x : ℝ} {F : EuclideanSpace ℂ (E → G)}, IsLowestTwoField Λ plaq a b J h x F →
      ∃ c : ℂ, F = c • f₁ := fun {x F} hF ↦ by
    have hn : ⟪f₁, f₁⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hf₁.ne_zero
    set c := ⟪f₁, F⟫_ℂ / ⟪f₁, f₁⟫_ℂ with hc
    refine ⟨c, sub_eq_zero.1 (by_contra fun hne ↦ ?_)⟩
    obtain rfl := hF.energy_unique hf₁
    have h2 : ⟪f₁, F - c • f₁⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hn, sub_self]
    have h3 := hgap _ h2
    have h4 : twoFieldHamiltonian Λ plaq a b J h (F - c • f₁) = (x : ℂ) • (F - c • f₁) := by
      rw [map_sub, map_smul, hF.energy, hf₁.energy, smul_sub, smul_comm]
    rw [eigenvalue_mul_norm h4] at h3
    have h5 : 0 < ‖F - c • f₁‖ ^ 2 := by have := norm_pos_iff.2 hne; positivity
    nlinarith
  obtain ⟨c, hc⟩ := key hf
  obtain ⟨c', hc'⟩ := key (TwoFieldCut.isLowest_realState ha.le hb hJ hh hΩ hl)
  have hc0 : c' ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun F : EuclideanSpace ℂ (E → G) ↦ F 1) hc'
    rw [h0, zero_smul] at h2
    exact (hΩ 1).ne' (Complex.ofReal_eq_zero.1 h2)
  refine ⟨c * c'⁻¹, Ω, fun g ↦ ?_, fun σ g ↦ σ.comp_eq ha hb hJ hh hΩ h1 hl g⟩
  have h2 : (Ω g : ℂ) = c' * f₁ g := congrArg (fun F : EuclideanSpace ℂ (E → G) ↦ F g) hc'
  rw [hc, h2, mul_assoc, inv_mul_cancel_left₀ hc0]
  rfl

/-- **A lowest state has all symmetries of the lattice.** -/
theorem comp_eq_of_isLowest (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {E₀ : ℝ}
    {f : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    (σ : LatticeSymmetry G Λ plaq) (g : E → G) : f (g ∘ σ.link) = f g := by
  obtain ⟨c, Ω, h1, h2⟩ := exists_eq_smul ha hb hJ hh hf
  rw [h1, h1, h2]

end LGT.TwoFieldSymmetry

end
