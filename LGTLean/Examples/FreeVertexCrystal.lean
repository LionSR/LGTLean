/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWallTerms

/-!
# The two crystal states on a ring

Fermions with a free sublattice `A` on a ring, `LGTLean/Examples/FreeVertexWalls.lean`, without
plaquettes, for a gauge group whose centre contains a primitive `N`-th root of unity, `N ≥ 3`, and
matrices of determinant one, with a chemical potential `ξ`. Suppose that the energies of the
fillings in the orders two to four are, with the chemical potential,

`Φ(ν) - ξ N K(ν) = const + ∑_z w(n_z)`, `w(0) = h / 2`, `w(1) = 0`, `w(2) = W - h / 2`,

`n_z` the number of the full neighbours of the vertex `z` of the other sublattice, and
`0 < h < 2 W`. If the terms of the fifth order are small compared to `J₂ = min(h / 2, W - h / 2)`,
the Hamiltonian has on the gauge-invariant states, for all numbers of fermions together, two low
energies, in a window that is exponentially small in the length of the ring, and the gap
`2 (1 - ε) J₂` above them (`LGT.YangMills.MatterSites.exists_crystal`).

The first step is `LGT.YangMills.MatterSites.exists_wall_terms`.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

/-- **Two Hamiltonians that agree on `K`** up to the constant `E'` have the same low states. -/
theorem IsGappedGroundSpaceOn.congr_on {X ι : Type*} {d d₂ : X → ℝ}
    {T V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ}
    {E₀ δ Δ E' : ℝ} (h : IsGappedGroundSpaceOn K d₂ V Ψ E E₀ δ Δ)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    IsGappedGroundSpaceOn K d T Ψ (fun j ↦ E j + E') (E₀ + E') δ Δ where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen j x := by
    rw [hQ _ (h.mem j) x, h.eigen j x]
    push_cast
    ring
  le_energy j := by linarith [h.le_energy j]
  energy_le j := by linarith [h.energy_le j]
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    obtain ⟨η₂, hη₂⟩ := exists_diag_of_finite (d := d₂) hfin
    have h2 : η + T y = η₂ + V y + (E' : ℂ) • y := lp.ext (funext fun x ↦ by
      change η x + T y x = η₂ x + V y x + E' * y x
      rw [hη, hη₂, hQ y hy])
    have h3 := congrArg (fun z ↦ (⟪y, z⟫_ℂ).re) h2
    simp only [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h3
    have h4 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h4] at h3
    rw [tsum_diag_eq_inner hη₂] at h1
    rw [tsum_diag_eq_inner hη, h3]
    linarith

end FluxTail

namespace PatternGap

/-- The adjoint of a unitary operator preserves the norm. -/
theorem norm_star_apply {X : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (ψ : ℓ²(X, ℂ)) : ‖star U ψ‖ = ‖ψ‖ := by
  have h1 : U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2 ψ
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    show ⟪star U ψ, star U ψ⟫_ℂ = ⟪ψ, U (star U ψ)⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_left U _ ψ, h1]

/-- The adjoint of a unitary operator preserves orthonormal families. -/
theorem orthonormal_star {X ι : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hU : U ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) {φ : ι → ℓ²(X, ℂ)} (hφ : Orthonormal ℂ φ) :
    Orthonormal ℂ fun i ↦ star U (φ i) := by
  refine ⟨fun i ↦ (norm_star_apply hU _).trans (hφ.1 i), fun i j hij ↦ ?_⟩
  have h1 : U (star U (φ j)) = φ j := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2 _
  change ⟪star U (φ i), star U (φ j)⟫_ℂ = 0
  rw [show ⟪star U (φ i), star U (φ j)⟫_ℂ = ⟪φ i, U (star U (φ j))⟫_ℂ from
    ContinuousLinearMap.adjoint_inner_left U _ _, h1]
  exact hφ.2 hij

/-- The operators of larger local spaces have fewer commuting operators. -/
theorem IsNearlyLocal.of_le {𝔼 κ : Type*} [DecidableEq 𝔼]
    {𝒞 𝒞' : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {s : ℝ}
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : IsNearlyLocal 𝒞 s U) (h : ∀ X, 𝒞 X ≤ 𝒞' X) :
    IsNearlyLocal 𝒞' s U := fun X₀ A hA ↦ hU X₀ A fun X hX T hT ↦ hA X hX T (h X hT)

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- A configuration without energy of both scales is one of the two alternating states. -/
theorem IsRing.eq_or_eq_univ {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype ι] [TopologicalSpace G] {Λ : Lattice V E} {o : κ}
    {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W : ℝ} {s : V → Bool} {ev : κ → ℝ}
    {T : ι → lieAlgebra D} {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool}
    (hR : IsRing Λ s σ e₁ e₂ ν₀) (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hD₀ : D₀ ≠ 0)
    (hh : 0 < h / 2) (hW : 0 < W - h / 2) (hA : ∃ v, s v = false) {x : E ⊕ V → κ × Finset n}
    (hx : ∀ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0) :
    x = alternatingState n E o s ν₀ false ∨ x = alternatingState n E o s ν₀ true := by
  obtain ⟨v₀, hv₀⟩ := hA
  have h1 := hm.eq_fillingState_of_wall (X := Finset.univ) hD₀ fun i _ ↦ hx i
  have hstep : ∀ v, s v = false → isOff false x (σ v) = !isOff false x v := fun v hv ↦ by
    have h2 := hx (.inr (.inr (fullEnd Λ s (e₁ v))))
    change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x = 0 at h2
    rw [hR.wallEnergy_eq hm.bipartite hv] at h2
    exact eq_not_of_wallValue hh hW h2
  have hall : ∀ v, s v = false →
      (ν₀ v ^^ isOff false x v) = (ν₀ v₀ ^^ isOff false x v₀) := fun v hv ↦ by
    obtain ⟨k, rfl⟩ := hR.transitive v₀ v hv₀ hv
    have h2 : ∀ k : ℕ, s (σ^[k] v₀) = false ∧ (ν₀ (σ^[k] v₀) ^^ isOff false x (σ^[k] v₀)) =
        (ν₀ v₀ ^^ isOff false x v₀) := fun k ↦ by
      induction k with
      | zero => exact ⟨hv₀, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', hR.sublattice, hR.alternating _ ih.1, hstep _ ih.1,
          ← ih.2]
        refine ⟨ih.1, ?_⟩
        cases ν₀ (σ^[k] v₀) <;> cases isOff false x (σ^[k] v₀) <;> rfl
    exact (h2 k).2
  have key : ∀ a, (ν₀ v₀ ^^ isOff false x v₀) = a → x = alternatingState n E o s ν₀ a :=
    fun a ha ↦ funext fun c ↦ by
      rw [h1 c (Finset.mem_univ c)]
      rcases c with e | v
      · rfl
      · change (o, fill n (s v || isOff false x v)) = (o, fill n (s v || (ν₀ v ^^ a)))
        cases hv : s v
        · rw [← ha, ← hall v hv]
          cases ν₀ v <;> cases isOff false x v <;> rfl
        · rfl
  cases h2 : (ν₀ v₀ ^^ isOff false x v₀)
  exacts [.inl (key _ h2), .inr (key _ h2)]

/-- **Walls come in pairs**: if there is a wall on a ring, there is a second one. -/
theorem IsRing.exists_second_wall {V E : Type*} [Fintype V] {Λ : Lattice V E} {s : V → Bool}
    {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool} (hR : IsRing Λ s σ e₁ e₂ ν₀) (ν : V → Bool)
    {v : V} (hv : s v = false) (h : ν (σ v) = ν v) :
    ∃ v', s v' = false ∧ v' ≠ v ∧ ν (σ v') = ν v' := by
  classical
  let k : V → Bool := fun w ↦ ν₀ w ^^ ν w
  have hk : ∀ w, s w = false → (ν (σ w) = ν w ↔ k (σ w) = !k w) := fun w hw ↦ by
    simp only [k, hR.alternating w hw]
    cases ν₀ w <;> cases ν w <;> cases ν (σ w) <;> decide
  set A := Finset.univ.filter fun w ↦ s w = false ∧ k w = true with hA
  set A' := Finset.univ.filter fun w ↦ s w = false ∧ k (σ w) = true with hA'
  have h1 : A'.card = A.card := Finset.card_equiv σ fun w ↦ by
    simp only [hA, hA', Finset.mem_filter, Finset.mem_univ, true_and, hR.sublattice]
  have h2 : (A' \ A).card = (A \ A').card := Finset.card_sdiff_comm h1
  have h3 := (hk v hv).1 h
  cases h4 : k v
  · rw [h4, Bool.not_false] at h3
    have h5 : v ∈ A' \ A := by simp [hA, hA', hv, h3, h4]
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (h2 ▸ Finset.card_pos.2 ⟨v, h5⟩)
    simp only [hA, hA', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Bool.not_eq_true] at hw
    refine ⟨w, hw.1.1, fun h6 ↦ ?_, (hk w hw.1.1).2 ?_⟩
    · rw [h6, h4] at hw; exact Bool.false_ne_true hw.1.2
    · rw [hw.2 hw.1.1, hw.1.2]; rfl
  · rw [h4, Bool.not_true] at h3
    have h5 : v ∈ A \ A' := by simp [hA, hA', hv, h3, h4]
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (h2.symm ▸ Finset.card_pos.2 ⟨v, h5⟩)
    simp only [hA, hA', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      Bool.not_eq_true] at hw
    have h7 := hw.2 hw.1.1
    refine ⟨w, hw.1.1, fun h6 ↦ ?_, (hk w hw.1.1).2 ?_⟩
    · rw [h6, h4] at h7; exact Bool.false_ne_true h7.symm
    · rw [h7, hw.1.2]; rfl

/-- **The energy above the two alternating states** is at least that of two walls, on the
configurations that occur in gauge-invariant states. -/
theorem IsRing.two_mul_le_energy {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {o : κ} {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W J₂ : ℝ} {s : V → Bool} {ev : κ → ℝ}
    {T : ι → lieAlgebra D} {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c)
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
    {σ : Equiv.Perm V} {e₁ e₂ : V → E} {ν₀ : V → Bool} (hR : IsRing Λ s σ e₁ e₂ ν₀)
    (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hA : ∃ v, s v = false) (hJ₂ : 0 < J₂)
    (hD₀ : J₂ ≤ D₀) (hh : J₂ ≤ h / 2) (hW : J₂ ≤ W - h / 2) (hJ : 2 * J₂ ≤ J)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) (h₀ : x ≠ alternatingState n E o s ν₀ false)
    (h₁ : x ≠ alternatingState n E o s ν₀ true) :
    2 * J₂ ≤ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := by
  classical
  have hle : ∀ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x = 0 ∨
      J₂ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦ by
    rcases i with i | i
    · exact (hm.eq_zero_or_le i x).imp id fun h ↦ by
        change _ ≤ freeEnergy o u s m₀ Ji i x
        linarith
    · exact wallEnergy_eq_zero_or_le hD₀ hh hW i x
  have hpos : ∀ i, 0 ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦
    (hle i).elim (fun h ↦ h.ge) fun h ↦ hJ₂.le.trans h
  by_cases h0 : ∀ i, freeEnergy o u s m₀ Ji i x = 0
  swap
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine (hJ.trans ((hm.eq_zero_or_le i x).resolve_left hi)).trans ?_
    exact Finset.single_le_sum (f := fun i ↦ Sum.elim (freeEnergy o u s m₀ Ji)
      (wallEnergy Λ s D₀ h W) i x) (fun j _ ↦ hpos j) (Finset.mem_univ (.inl i))
  -- no energy of the first scale
  have h2 : ∀ v, (x (.inr v)).2 = fill n (s v || fillingOf x v) := fun v ↦ congrArg Prod.snd
    (eq_fillingState_of_mem hm hU hb hζ hz₀ hψ hx (X := Finset.univ)
      (energyLabel_eq_zero_iff.2 fun i _ ↦ h0 i) (Finset.mem_univ _))
  have hh0 : 0 < h / 2 := hJ₂.trans_le hh
  have hW0 : 0 < W - h / 2 := hJ₂.trans_le hW
  have hwall : ∀ v, s v = false → isOff false x (σ v) = isOff false x v →
      J₂ ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W)
        (.inr (.inr (fullEnd Λ s (e₁ v)))) x := fun v hv h3 ↦ by
    refine (hle _).resolve_left fun h4 ↦ ?_
    change wallEnergy Λ s D₀ h W (.inr (fullEnd Λ s (e₁ v))) x = 0 at h4
    rw [hR.wallEnergy_eq hm.bipartite hv] at h4
    have h5 := eq_not_of_wallValue hh0 hW0 h4
    rw [h3] at h5
    revert h5
    cases isOff false x v <;> simp
  obtain ⟨v, hv, h3⟩ : ∃ v, s v = false ∧ isOff false x (σ v) = isOff false x v := by
    by_contra h4
    push Not at h4
    refine (hR.eq_or_eq_univ hm (D₀ := D₀) (hJ₂.trans_le hD₀).ne' hh0 hW0 hA
      fun i ↦ ?_).elim h₀ h₁
    rcases i with i | v | z
    · exact h0 i
    · change (if s v = false ∧ (x (.inr v)).2.card ≠ 0 ∧ (x (.inr v)).2.card ≠ Fintype.card n
        then D₀ else 0) = 0
      rw [ite_eq_right]
      rintro ⟨-, h6, h7⟩
      rw [h2] at h6 h7
      revert h6 h7
      cases (s v || fillingOf x v) <;> simp [fill]
    · change wallEnergy Λ s D₀ h W (.inr z) x = 0
      cases hz : s z
      · simp only [wallEnergy, hz]; rfl
      · obtain ⟨v, hv, rfl⟩ := hR.exists_eq z hz
        rw [hR.wallEnergy_eq hm.bipartite hv]
        have h5 := h4 v hv
        revert h5
        cases isOff false x v <;> cases isOff false x (σ v) <;> simp [wallValue]
  obtain ⟨v', hv', hne, h4⟩ := hR.exists_second_wall _ hv h3
  have hne' : (.inr (.inr (fullEnd Λ s (e₁ v'))) : (E × Bool ⊕ (V ⊕ (E ⊕ V))) ⊕ (V ⊕ V)) ≠
      .inr (.inr (fullEnd Λ s (e₁ v))) := fun h5 ↦
    hne (hR.injective _ _ hv' hv (Sum.inr.inj (Sum.inr.inj h5)))
  calc 2 * J₂ ≤ _ := by linarith [hwall v' hv' h4, hwall v hv h3]
    _ = ∑ i ∈ {.inr (.inr (fullEnd Λ s (e₁ v'))), .inr (.inr (fullEnd Λ s (e₁ v)))},
        Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x :=
      (Finset.sum_pair hne').symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hpos i

section Diagonal

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ ι V E : Type*} [Fintype ι] [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {Λ : Lattice V E}
  {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J J₂ h W : ℝ} {s : V → Bool}

/-- **The phases of the energies of both scales** preserve the gauge-invariant states. -/
theorem phase_wall_mem_physicalSubspace (hb : IsLinkBasis μ hD hU T b ev o c)
    (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
      Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) (θ : ℝ)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    phase (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x) θ ψ ∈
      physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := by
  classical
  have : Nonempty κ := ⟨o⟩
  have hsym := fun U hU' ↦ isNumberSymmetry_of_mem_freeSymmetries (Λ := Λ) (o := o) (u := u) hU hb
    htr (U := U) hU'
  have hgauge : ∀ g, gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g ∈
      freeSymmetries (n := n) b Λ o := fun g ↦ .inl (.inr (.inl ⟨g, rfl⟩))
  refine mul_mem_physicalSubspace (phase_apply _ θ) (fun g x y hxy ↦ ?_) hψ
  have h1 : ∀ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x =
      Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i y := fun i ↦ by
    rcases i with i | i
    · exact (hsym _ (hgauge g)).freeEnergy_eq i hxy
    · exact wallEnergy_congr i fun v _ ↦ (hsym _ (hgauge g)).card_eq x y hxy v
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i]

/-- **The energies of both scales tend to infinity**, together with the energies of the idle
factors at the vertices. -/
theorem tendsto_wall_energy (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hmod : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hJ₂0 : 0 ≤ J₂) (hJh : J₂ ≤ h / 2)
    (hJW : J₂ ≤ W - h / 2) :
    Tendsto (fun x : E ⊕ V → κ × Finset n ↦
      ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x +
        ∑ v, ev (x (.inr v)).1) cofinite atTop := by
  have hJ := hmod.pos
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_idleEnergy (E := E) (V := V) (m := Finset n)
    (a := fun _ ↦ a₀) (M := fun _ _ ↦ 0) (M₁ := 0) hmod.coupling_pos (fun _ ↦ le_rfl) (by simp)
    hev hb.finite)
  refine add_le_add_left ?_ _
  have h1 : ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x =
      ∑ i, freeEnergy o u s m₀ Ji i x + ∑ i, wallEnergy Λ s J₂ h W i x :=
    Fintype.sum_sum_type _
  have h2 : 0 ≤ ∑ v, (if s v then m₀ * (Fintype.card n - ((x (.inr v)).2.card : ℝ)) else 0) :=
    Finset.sum_nonneg fun v _ ↦ by
      split_ifs
      · refine mul_nonneg (hJ.le.trans hmod.le_mass) (sub_nonneg.2 ?_)
        exact_mod_cast (x (.inr v)).2.card_le_univ
      · exact le_rfl
  have h3 : 0 ≤ ∑ c, if idleValue o ∅ c x = 1 then 0 else Ji := Finset.sum_nonneg fun c _ ↦ by
    split_ifs
    exacts [le_rfl, hJ.le.trans hmod.le_idle]
  have h4 : 0 ≤ ∑ i, wallEnergy Λ s J₂ h W i x := Finset.sum_nonneg fun i _ ↦
    wallEnergy_nonneg hJ₂0 hJh hJW i x
  rw [MatterLattice.latticeEnergy, h1, sum_freeEnergy hmod.add_eq]
  simp only [Finset.sum_const_zero, add_zero]
  linarith

end Diagonal

/-- **The low states of the second problem**: terms of the size `a₃` relative to the energies of
both scales leave two low states with the gap `2 (1 - ε) J₂`. -/
theorem exists_crystal_scale {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₃ : ℝ, 0 < a₃ ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
      {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {u : Bool → E → κ → ℝ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ),
      IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J →
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E}
        {ν₀ : V → Bool}, MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP →
      (∀ g e k, u g (σE e) k = u g e k) → IsRing Λ s σV e₁ e₂ ν₀ → (∃ v, s v = false) →
      ∀ {J₂ h W : ℝ}, 0 < J₂ → 2 * J₂ ≤ J → J₂ ≤ h / 2 → J₂ ≤ W - h / 2 →
      ∀ {Vt : OpFamily (E ⊕ V) (κ × Finset n)} {v : Finset (E ⊕ V) → ℝ},
      IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W))
        (Sum.elim freeSupport (scaleSupport Λ s)) J₂ (wallSpace b Λ o u Ji m₀ s J₂ h W r) Vt v →
      (∀ Y, IsSelfAdjoint (Vt Y)) →
      conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) Vt = Vt →
      HasWeight 1 v a₃ → ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) → 2 * η < (1 - ε) * (2 * J₂) →
      ∃ (Ψ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s J₂ h W) i x)
          (∑ Y, Vt Y) Ψ E' E₀ (2 * η) ((1 - ε) * (2 * J₂)) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
          (Fintype.card n * fullNumber s ν₀)) ∧
        ∃ (U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
          (φ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)),
          U ∈ unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) ∧
          IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) ε U ∧ Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ i, ‖φ i - star U (ketL2 (![alternatingState n E o s ν₀ false,
            alternatingState n E o s ν₀ true] i))‖ ≤ 4 * η / ((1 - ε) * (2 * J₂)) := by
  obtain ⟨a₂, C₂, ha₂, hC₂, -, H⟩ :=
    exists_isGappedGroundSpaceOn_of_balancedPair (κ₀ := 1) one_pos (1 + q) (1 + 2 * q)
  set a₃ := min a₂ (ε / (C₂ + 1)) with ha₃
  have ha₃0 : 0 < a₃ := lt_min ha₂ (by positivity)
  have hCa₃ : C₂ * a₃ ≤ ε := by
    calc C₂ * a₃ ≤ (C₂ + 1) * (ε / (C₂ + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) ha₃0.le (by linarith)
      _ = ε := by field_simp
  refine ⟨a₃, ha₃0, ?_⟩
  intro V E P _ _ _ _ Λ plaq u Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ ν₀ hσ hu hR hA J₂ h W
    hJ₂0 hJ₂J hJh hJW Vt v hV hVs hVi hvw' η hη hη2
  classical
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hmod.pos
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hh0 : 0 < h / 2 := hJ₂0.trans_le hJh
  have hW0 : 0 < W - h / 2 := hJ₂0.trans_le hJW
  -- the gauge-invariant states
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hKc : IsClosed (K : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hfree : ∀ {X : Finset (E ⊕ V)} {A}, A ∈ wallSpace b Λ o u Ji m₀ s J₂ h W r X →
      A ∈ freeSpace b Λ o u Ji m₀ s r X := fun {X A} hA ↦ by
    exact mem_freeSpace_of_wallSpace r hA
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  set h₂ := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s J₂ h W) with hh₂
  have hphaseK : ∀ s, ∀ ψ ∈ K, phase (fun x ↦ ∑ b, h₂ b x) s ψ ∈ K := fun s ψ hψ ↦
    phase_wall_mem_physicalSubspace hb htr s hψ
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  let d' : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ b, h₂ b x + ∑ v, ev (x (.inr v)).1
  have hd' : Tendsto d' cofinite atTop := tendsto_wall_energy hc hb hmod hJ₂0.le hJh hJW
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o},
      d' x = ∑ b, h₂ b x := by
    intro x hx
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    change _ + _ = _
    rw [h1, add_zero]
  have hket : ∀ a, (ketL2 (alternatingState n E o s ν₀ a) :
      ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ K := fun a ↦ (ketL2_fillingState_mem hU hb hdet _).1
  have hketn : ∀ a, (ketL2 (alternatingState n E o s ν₀ a) :
      ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
        (Fintype.card n * fullNumber s ν₀) := fun a ↦ by
    rw [← hR.fullNumber_xor a]
    exact (ketL2_fillingState_mem (Λ := Λ) hU hb hdet _).2
  have hle : ∀ i x, h₂ i x = 0 ∨ J₂ ≤ h₂ i x := fun i x ↦ by
    rcases i with i | i
    · exact (hmod.eq_zero_or_le i x).imp id fun h ↦ (by linarith : J₂ ≤ J).trans h
    · exact wallEnergy_eq_zero_or_le le_rfl hJh hJW i x
  have hne : alternatingState (κ := κ) n E o s ν₀ false ≠ alternatingState n E o s ν₀ true := by
    obtain ⟨v, hv⟩ := hA
    exact fun h ↦ alternatingState_ne (κ := κ) (E := E) (n := n) (o := o) (ν₀ := ν₀) hv false
      (congrFun h (.inr v))
  have hC1 := mul_le_mul_of_nonneg_right hCa₃ hJ₂0.le
  obtain ⟨Ψ, E', E₀, h1, -, hF, hφ⟩ := H (I := Sum.elim freeSupport (scaleSupport Λ s)) (F := K)
    (d' := d') (S := {x | ∀ v, (x (.inr v)).1 = o}) (D := MatterLattice.energyBox E V (Finset n) ev)
    (Δ₀ := 2 * J₂) (η := η) hJ₂0 (Fintype.card_pos_iff.2 (hA.elim fun v hv ↦ ⟨⟨v, hv⟩⟩)) hle
    (fun i ↦ by
      rcases i with i | i
      exacts [freeSupport_nonempty i, scaleSupport_nonempty i])
    (isPatternSpace_wall r hU hb htr) (isEnergySymmetry_wall r hU hσ hR.sublattice hu)
    (hR.isBalancedPair r hU hb htr hmod hσ hq hJ₂0.ne' hh0 hW0)
    hV hVs hVi hvw' ha₃0.le (min_le_left _ _) hne
    (fun x hx ↦ hR.eq_or_eq_univ hmod hJ₂0.ne' hh0 hW0 hA hx) hKc (hket false) (hket true)
    (fun X A hA ψ hψ ↦ freeSpace_apply_mem_physicalSubspace hl hr hU r (hfree hA) hψ)
    hphaseK hd' hdd (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ hψ hx) hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) (by linarith)
    (fun χ hχ h0 h0' hsum ↦ by
      rw [← tsum_norm_sq, ← tsum_mul_left]
      refine ((FluxTail.summable_norm_sq χ).mul_left (2 * J₂)).tsum_le_tsum (fun x ↦ ?_) hsum
      by_cases hx : χ x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_right (hR.two_mul_le_energy hb hζ hz₀ hmod hA hJ₂0 le_rfl hJh
          hJW hJ₂J hχ hx (fun h ↦ hx (h ▸ h0)) fun h ↦ hx (h ▸ h0')) (sq_nonneg _))
    hη (by linarith)
  refine ⟨Ψ, E', E₀, ⟨h1.mem, h1.orthonormal, h1.eigen, h1.le_energy, h1.energy_le,
    fun y hy hfin h0 ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (h1.gap y hy hfin h0)⟩, hF hbox _ (hnum _) (hketn false) (hketn true)
        (fun X A hA ψ hψ ↦ freeSpace_apply_mem_numberSubspace hl r (hfree hA) hψ)
        fun s ψ hψ x hx ↦ by rw [phase_apply, hψ x hx, mul_zero], ?_⟩
  obtain ⟨U, φ, h2, h3, h4, h5, h6⟩ := hφ hbox
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  exact ⟨U, φ, h2, (IsNearlyLocal.mono h3 hCa₃).of_le fun X A hA ↦ hfree hA, h4, h5, fun i ↦
    (h6 i).trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))⟩

/-- **The two crystal states on a ring.** See the module docstring. The constants depend on the
number `N`, the largest number `q` of links at a vertex, and `ε`. The hypotheses are:

* a ring without plaquettes (`LGT.YangMills.MatterSites.IsRing`), whose translation `σ` by one
  vertex of the free sublattice `A` preserves the hopping amplitudes, not only their moduli, and the
  electric energies;
* couplings that are a bounded family of the size `a ≤ a₁` with the exponential weight `c₀`;
* `N |ξ| ≤ a₁ J`, `0 < J₂ ≤ a₁ J`, `a⁵ J ≤ a₁ J₂` and `J₂ ≤ min(h / 2, W - h / 2)`;
* the form of the energies of the fillings;
* a long ring: `2 η < 2 (1 - ε) J₂` for `η = 3 J₂ (|E| + |V|) e^{-|A| / 2}`.

On all gauge-invariant states the operator `H₀ + ∑_i t_i - ξ n`, `n` the number of the fermions, has
two orthonormal eigenvectors with energies in `[E₀, E₀ + 2 η]`, and it is at least
`E₀ + 2 (1 - ε) J₂` on the vectors that are orthogonal to both: walls come in pairs
(`LGT.YangMills.MatterSites.IsRing.exists_second_wall`), and one costs at least `J₂`. The two
eigenvectors have exactly the number of fermions of the alternating filling. Their span has an
orthonormal basis `φ₀, φ₁` such that the matrix elements of every bounded operator `A` that commutes
with the local operators away from a set `X₀` differ from those between the two alternating states
by at most `(2 ε |X₀| + 4 η / ((1 - ε) J₂)) ‖A‖`. -/
theorem exists_crystal {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E}
        {ν₀ : V → Bool}, MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      IsRing Λ s σV e₁ e₂ ν₀ → (∃ v, s v = false) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) → 2 * η < (1 - ε) * (2 * J₂) →
      ∃ (Ψ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ (2 * η) ((1 - ε) * (2 * J₂)) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ)
          (Fintype.card n * fullNumber s ν₀)) ∧
        ∃ φ : Fin 2 → ConfigL2 (E ⊕ V) (κ × Finset n), Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ (X₀ : Finset (E ⊕ V))
            (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)),
            (∀ X, ¬(X ∩ X₀).Nonempty → ∀ T ∈ freeSpace b Λ o u Ji m₀ s r X, Commute T A) →
            ∀ i j, ‖⟪φ i, A (φ j)⟫_ℂ -
              ⟪ketL2 (![alternatingState n E o s ν₀ false, alternatingState n E o s ν₀ true] i),
                A (ketL2 (![alternatingState n E o s ν₀ false,
                  alternatingState n E o s ν₀ true] j))⟫_ℂ‖ ≤
                (2 * ε * X₀.card + 2 * (4 * η / ((1 - ε) * (2 * J₂)))) * ‖A‖ := by
  obtain ⟨a₃, ha₃, H₂⟩ := exists_crystal_scale hT hc hb hdet hζ hz₀ q hε
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H₁⟩ := exists_wall_terms hb hUl hζ hz₀ hN q ha₃
  refine ⟨min a₁ (ε / 7), c₀, by positivity, hc₀, (min_le_left _ _).trans ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ ν₀ hσ hu ht hR
    hA τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ η hη hη2
  classical
  have hJ := hmod.pos
  have hmin : min a₁ (ε / 7) ≤ a₁ := min_le_left _ _
  have hJ₂J' : 2 * J₂ ≤ J := by
    have h1 : min a₁ (ε / 7) ≤ 1 / 2 := hmin.trans (ha₁'.trans (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right h1 hJ.le
    linarith
  obtain ⟨U, T₁, Q, Vt, v, hV, hVs, hVi, hvw, hUeq, hUN₁, hUF, hback, hagree⟩ :=
    H₁ r hmod htr hq hσ hR.sublattice hu ht hTb hτ ha0 (ha.trans hmin)
      (hξ.trans (mul_le_mul_of_nonneg_right hmin hJ.le)) hJ₂0
      (hJ₂J.trans (mul_le_mul_of_nonneg_right hmin hJ.le)) hJh hJW
      (haJ₂.trans (mul_le_mul_of_nonneg_right hmin hJ₂0.le)) hΦ
  obtain ⟨Ψ, E', E₀, hE₀, hΨn, U₂, φ, hU₂, hUN₂, hφ, hφs, hφn⟩ :=
    H₂ r hmod htr hq hσ hu hR hA hJ₂0 hJ₂J' hJh hJW hV hVs hVi hvw hη hη2
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  have hnum : ∀ M₁, IsClosed (numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ :
      Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_numberSubspace
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  have hUN' : ∀ M₁, ∀ ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁,
      star U ψ ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) M₁ := fun M₁ ↦
    (hUF _ (hnum M₁) fun X A hA ψ hψ ↦
      freeSpace_apply_mem_numberSubspace hl r hA hψ).2
  obtain ⟨hUK, hUK'⟩ := hUF K isClosed_physicalSubspace fun X A hA ψ hψ ↦
    freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ
  have hE₁ := hE₀.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) hagree
  -- the original Hamiltonian
  have hE₂ := hE₁.of_isEquivalent hUeq hUK hUK' hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hbox
  refine ⟨_, _, _, hE₂.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x -
    ξ * (totalNumber Finset.card x : ℕ)) (T := ∑ i, quarkTerm b Λ plaq β t r i)
      fun ψ _ x ↦ hback ψ x, fun i ↦ hUN' _ _ (hΨn i), fun i ↦ star U (φ i),
    orthonormal_star hUeq.mem_unitary hφ, fun i ↦ ?_, fun X₀ A hA i j ↦ ?_⟩
  · have h1 := Submodule.mem_map_of_mem (f := (star U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)).toLinearMap) (hφs i)
    rwa [Submodule.map_span, ← Set.range_comp] at h1
  · have hN : IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) (2 * ε) (U₂ * U) :=
      (hUN₂.mul hUN₁ (norm_le_one_of_mem_unitary hUeq.mem_unitary)
        (norm_le_one_of_mem_unitary hU₂)).mono (by
          have h1 := ha.trans (min_le_right _ _)
          linarith)
    have hφn' : ∀ i, ‖star U (φ i) - star (U₂ * U) (ketL2 (![alternatingState n E o s ν₀ false,
        alternatingState n E o s ν₀ true] i))‖ ≤ 4 * η / ((1 - ε) * (2 * J₂)) := fun i ↦ by
      rw [star_mul]
      change ‖star U (φ i) - star U (star U₂ _)‖ ≤ _
      rw [← map_sub, norm_star_apply hUeq.mem_unitary]
      exact hφn i
    exact hN.norm_inner_sub_le (mul_mem hU₂ hUeq.mem_unitary) hA (norm_ketL2_eq_one _)
      (norm_ketL2_eq_one _) (by rw [norm_star_apply hUeq.mem_unitary]; exact hφ.1 i) (hφn' i)
      (hφn' j)

end MatterSites

end YangMills

end LGT

end
