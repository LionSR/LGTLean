/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterMatter

/-!
# The charge of the ground state of weakly coupled matter and links

Let `H = c₀ + Σ_w μ_w(y_w) + Σ_e φ(l_e) + Σ_i A_i` be weakly coupled matter and links with a
conserved charge `σ` (`LGTLean/Reduction/ClusterMatter.lean`). The ground state over all charges has
charge zero, and there are two gaps: the gap `Δ - 2 e n v` in the space of all charges, and the gap
`κ` in the space of charge zero, which is larger if every excited configuration of charge zero has
several excitations (`LGT.IsWeaklyCoupledMatter.exists_isGappedGroundStateIn`). In a lattice gauge
theory the charge is the static charge.

*The proof.* The operator that multiplies the configurations of nonzero charge by `-1` commutes with
`H` and preserves the component on the vacuum configuration, so that it fixes the gapped vacua on
finite sets of configurations (`LGT.IsGappedVacuum.apply_eq`), which have therefore charge zero.
Hence the least energies on both spaces agree, and the ground state of charge zero is that of the
whole space.

The statements are the library's own and mention no gauge theory; the file moves to QICLean with
`LGTLean/Reduction/ClusterMatter.lean`.

## Main results

* `LGT.IsWeaklyCoupledMatter.groundEnergyOn_charge_eq` — the least energy is that of charge zero.
* `LGT.IsWeaklyCoupledMatter.exists_isGappedGroundStateIn` — **the ground state of all charges has
  charge zero, is unique and has a gap**; the gap for charge zero.
* `LGT.IsWeaklyCoupledMatter.extend_eq_of_isGappedGroundStateIn` — the symmetries of the ground
  state.
-/

open scoped lp InnerProductSpace

noncomputable section

namespace LGT

open Finset ManyBody FluxTail

namespace IsWeaklyCoupledMatter

variable {V E B Z M 𝒬 ι : Type*} [DecidableEq V] [DecidableEq E] [AddCommGroup M] [Module ℂ M]
  [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] [AddCommGroup 𝒬] [Fintype ι]
  {b : Module.Basis ((V → B) × (E → Z)) ℂ M} {A : ι → Module.End ℂ M}
  {θ : (V → B) × (E → Z) → ℂ} {S : ι → Finset V} {S' : ι → Finset E} {μ : V → B → ℝ} {φ : Z → ℝ}
  {σ : (V → B) × (E → Z) → 𝒬} {y₀ : V → B} {z₀ : Z} {v Δ : ℝ} {n k : ℕ}
  {d : (V → B) × (E → Z) → ℝ} {c₀ : ℝ}

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
/-- The vacuum configuration has charge zero. -/
theorem charge_vacuum (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k) :
    σ (y₀, fun _ ↦ z₀) = 0 := by
  have h1 := h.charge_add (y₀, fun _ ↦ z₀) ∅ ∅
  simpa using h1

omit [Fintype B] in
/-- The gap over all charges. -/
theorem sub_le_of_ne (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    {x : (V → B) × (E → Z)} (hx : x ≠ (y₀, fun _ ↦ z₀)) :
    Δ - 2 * Real.exp 1 * n * v ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x := by
  have h1 := h.mul_sub_le (one_le_excitationNumber hx)
  rwa [Nat.cast_one, one_mul] at h1

omit [Fintype V] [Fintype E] [Fintype B] [DecidableEq B] [DecidableEq Z] in
/-- A function of the charge commutes with the Hamiltonian. -/
theorem commute_diagOp_charge (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    (f : 𝒬 → ℝ) : Commute (diagOp b fun x ↦ f (σ x)) (diagOp b d + ∑ i, A i) := by
  refine b.ext fun x' ↦ b.repr.injective (Finsupp.ext fun x ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_diagOp, diagOp_basis, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul, LinearMap.add_apply, map_add, Finsupp.add_apply, repr_diagOp,
    LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · by_cases h1 : x = x'
    · rw [h1]
    · rw [b.repr_self, Finsupp.single_eq_of_ne h1]
      ring
  · refine sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : b.repr (A i (b x')) x = 0
    · rw [h1, mul_zero, mul_zero]
    · rw [h.charge_eq i x x' h1]

/-- **The least energy over all charges is that of charge zero.** -/
theorem groundEnergyOn_charge_eq [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e)))
    (hφ : ∀ C, {z | φ z ≤ C}.Finite) :
    groundEnergyOn b (diagOp b d + ∑ i, A i) {x | σ x = 0} =
      groundEnergyOn b (diagOp b d + ∑ i, A i) Set.univ := by
  classical
  have : Nonempty ((V → B) × (E → Z)) := ⟨(y₀, fun _ ↦ z₀)⟩
  obtain ⟨e₀, he₀⟩ := exists_lower_bound h.isL2Bounded_sum (h.tendsto_energy hd hφ)
  have hH : IsAdjoint b (diagOp b d + ∑ i, A i) (diagOp b d + ∑ i, A i) :=
    (isAdjoint_diagOp d).add (IsAdjoint.sum _ fun i _ ↦ h.isAdjoint i)
  refine le_antisymm (le_groundEnergyOn ⟨(y₀, fun _ ↦ z₀), Set.mem_univ _⟩ fun y _ ↦ ?_)
    (le_groundEnergyOn ⟨(y₀, fun _ ↦ z₀), h.charge_vacuum⟩ fun y _ ↦
      groundEnergyOn_mul_le he₀ fun x hx ↦ absurd (Set.mem_univ x) hx)
  -- a gapped vacuum on a finite set of labels that contains those of `y`
  obtain ⟨F, -, hF, Ω, E₁, hΩ⟩ := h.forget.exists_isGappedVacuum_of_finset hd
    (fun x hx _ ↦ h.forget.sub_le_of_ne hx) (G := fun _ ↦ True) (fun F ↦ ⟨F, subset_rfl, trivial⟩)
    (b.repr y).support fun x _ ↦ rfl
  have h1 := hΩ.mul_le hH h.sub_pos.le (y := y) fun x hx ↦
    hF (mem_coe.2 (Finsupp.mem_support_iff.2 hx))
  -- it has charge zero
  have h2 := hΩ.apply_eq h.sub_pos
    (h.commute_diagOp_charge (d := d) fun q ↦ if q = 0 then 1 else 0)
    (fun x x' hx ↦ by
      rw [diagOp_basis, map_smul, Finsupp.smul_apply, b.repr_self] at hx
      by_contra h3
      refine hx ?_
      rw [Finsupp.single_eq_of_ne, smul_zero]
      exact fun h4 ↦ h3 (h4 ▸ Iff.rfl))
    fun y ↦ by rw [repr_diagOp, h.charge_vacuum]; simp
  have h3 : ∀ x ∉ {x | σ x = 0}, b.repr Ω x = 0 := fun x hx ↦ by
    have h4 := congrArg (fun y ↦ b.repr y x) h2
    have h5 : σ x ≠ 0 := hx
    simp only [repr_diagOp, h5, ite_false, Complex.ofReal_zero, zero_mul] at h4
    exact h4.symm
  have h4 := groundEnergyOn_mul_le he₀ h3
  rw [hΩ.energy_eq] at h4
  exact (mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right h4 hΩ.re_basisInner_self_pos)
    (re_basisInner_self_nonneg (b := b) y)).trans h1

/-- **The ground state of weakly coupled matter and links has charge zero, is unique and has a gap,
uniformly in the volume.** There is one function `ψ` that is the ground state on all configurations,
with the gap `Δ - 2 e n v`, and the ground state on the configurations of charge zero, with the gap
`κ`, for every lower bound `κ > 0` of `Σ_w μ_w(y_w) + Σ_e φ(l_e) - 2 e n v |x|` over the
configurations `x = (y, l)` of charge zero other than the vacuum. -/
theorem exists_isGappedGroundStateIn [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) (hφ : ∀ C, {z | φ z ≤ C}.Finite)
    {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ x ≠ (y₀, fun _ ↦ z₀), σ x = 0 → κ ≤ ∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e) -
      2 * Real.exp 1 * n * v * excitationNumber y₀ z₀ x) :
    ∃ ψ, IsGappedGroundStateIn b (diagOp b d + ∑ i, A i) Set.univ
        (Δ - 2 * Real.exp 1 * n * v) ψ ∧
      IsGappedGroundStateIn b (diagOp b d + ∑ i, A i) {x | σ x = 0} κ ψ := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := h.exists_gapped_groundState hd hφ hκ0 hκ
  obtain ⟨ψ', h1', -, h3', h4', h5'⟩ := h.forget.exists_gapped_groundState hd hφ h.sub_pos
    fun x hx _ ↦ h.forget.sub_le_of_ne hx
  have hu : {x : (V → B) × (E → Z) | (0 : ℤ) = 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [hu] at h3' h4' h5'
  have h' : IsGappedGroundStateIn b (diagOp b d + ∑ i, A i) Set.univ
      (Δ - 2 * Real.exp 1 * n * v) ψ' :=
    ⟨h1', fun x hx ↦ absurd (Set.mem_univ x) hx, h3', fun y _ ↦ h4' y fun _ _ ↦ rfl,
      fun u _ ↦ h5' u fun x hx ↦ absurd rfl hx⟩
  exact ⟨ψ, h'.of_eigen h1 (fun x hx ↦ absurd (Set.mem_univ x) hx)
    fun x ↦ by rw [h3 x, h.groundEnergyOn_charge_eq hd hφ], ⟨h1, h2, h3, h4, h5⟩⟩

/-- **The ground state is fixed by the unitary symmetries that preserve the vacuum component**, and
that map the configurations with the states of the links in `F` to each other, for the sets `F` of a
cofinal family `G`. -/
theorem extend_eq_of_isGappedGroundStateIn [Nonempty B]
    (h : IsWeaklyCoupledMatter b A θ S S' μ φ σ y₀ z₀ v Δ n k)
    (hd : ∀ x, d x = c₀ + (∑ w, μ w (x.1 w) + ∑ e, φ (x.2 e))) {G : Finset Z → Prop}
    (hG : ∀ F, ∃ F', F ⊆ F' ∧ G F') (U : (Module.End ℂ M)ˣ)
    (hU : IsAdjoint b (U : Module.End ℂ M) (U⁻¹ : (Module.End ℂ M)ˣ))
    (hcomm : Commute (U : Module.End ℂ M) (diagOp b d + ∑ i, A i))
    (hU0 : ∀ y, b.repr ((U : Module.End ℂ M) y) (y₀, fun _ ↦ z₀) = b.repr y (y₀, fun _ ↦ z₀))
    (hUG : ∀ F, G F → ∀ x x', b.repr ((U : Module.End ℂ M) (b x')) x ≠ 0 →
      ∀ e, x.2 e ∈ F ↔ x'.2 e ∈ F) {ψ : ℓ²((V → B) × (E → Z), ℂ)}
    (hψ : IsGappedGroundStateIn b (diagOp b d + ∑ i, A i) Set.univ
      (Δ - 2 * Real.exp 1 * n * v) ψ) :
    extendL2 b (U : Module.End ℂ M) ψ = ψ := by
  have hu : {x : (V → B) × (E → Z) | (0 : ℤ) = 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hψ
  rw [← hu] at h3 h4 h5
  exact h.forget.extend_eq hd h.sub_pos (fun x hx _ ↦ h.forget.sub_le_of_ne hx) hG U hU hcomm hU0
    (fun _ _ _ ↦ rfl) hUG (fun x hx ↦ absurd rfl hx) h3 h4
    fun u _ ↦ h5 u fun x hx ↦ absurd (Set.mem_univ x) (hu ▸ hx)

end IsWeaklyCoupledMatter

end LGT
