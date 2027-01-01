/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.MatterLatticeMeanEnergy

/-!
# Symmetries of the lattice in a gauge theory with fermions, and the mean electric energy

Consider the Hamiltonian of a compact matrix group with **fermions** on a finite lattice, with the
Jordan–Wigner strings of an order `r` of the vertices (`LGT.YangMills.MatterSites.fermionCoupling`).
A symmetry of the lattice, such as a translation of a torus, does not preserve the order. It maps
the fermion operators with the strings of `r` to those with the strings of the order carried along
(`LGT.YangMills.MatterLattice.IsLatticeSymmetry.conj_fermionTerm`), and the sign of the reordering
(`LGT.YangMills.MatterSites.reorderL2`) maps them back. **The product of the permutation of the
sites and of this sign** (`LGT.YangMills.MatterLattice.fermionSymmetry`) is a unitary operator that
preserves the physical states and commutes with the Hamiltonian
(`LGT.YangMills.MatterLattice.IsLatticeSymmetry.fermionSymmetry_sum`). The sign depends on the
configuration only, so the probabilities of the configurations are those of the permutation.

**The mean electric energy**
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.mean_electric_energy_fermions_le`). For a
ground state with a gap `Δ > 0` on the gauge-invariant states, a family of symmetries `w ∈ W` with
`|V| ≤ q |W|`, and a gauge-invariant vector `χ_v ≠ 0` at every vertex, the mean electric energy of a
link is at most `2 q (M₁ + 2 N B c) / a₀`, as for commuting matter
(`LGTLean/Models/YangMills/MatterLatticeMeanEnergy.lean`). For fermions `χ_v` may be the empty
state. The order of the vertices is arbitrary, the mass may have any sign, and there is no condition
on the gauge group.
-/

open ManyBody LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

open LGT.YangMills.MatterSites (fermionSites)

namespace LGT

/-- **The order carried along by a permutation** `σ`: the vertex `σ v` has the rank of `v`. -/
def movedRank {V : Type*} (r : V ↪ ℕ) (σ : Equiv.Perm V) : V ↪ ℕ := σ.symm.toEmbedding.trans r

theorem rankBelow_movedRank {V : Type*} [Fintype V] (r : V ↪ ℕ) (σ : Equiv.Perm V) (v : V) :
    rankBelow (movedRank r σ) (σ v) = (rankBelow r v).map σ.toEmbedding := by
  ext w
  simp only [rankBelow, movedRank, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  constructor
  · intro h
    exact ⟨σ.symm w, h, σ.apply_symm_apply w⟩
  · rintro ⟨w, h, rfl⟩
    rwa [σ.symm_apply_apply]

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}

variable (b bm Λ matter τ) in
/-- **The symmetry of the theory with fermions**: the permutation of the sites, and then the sign
of the change from the order carried along to the order `r`. -/
def fermionSymmetry (r : V ↪ ℕ) (σV : Equiv.Perm V) (σE : Equiv.Perm E) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  reorderL2 b bm Λ matter τ (movedRank r σV) r ∘L relabelL2 (siteEquiv σV σE)

namespace IsLatticeSymmetry

variable {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm Pq}
  (h : IsLatticeSymmetry Λ pl σV σE σP) (hm : ∀ v, matter (σV v) = matter v)
  (hτσ : ∀ v, τ (σV v) = τ v) (r : V ↪ ℕ)

local notation "Φ" => LinearEquiv.conjAlgEquiv ℂ (relabelEquiv (κ × m) (siteEquiv σV σE))

local notation "𝐒" => siteSystem b bm Λ matter

include hτσ

omit [Fintype V] in
/-- The strings go to the strings on the image of the set of vertices. -/
theorem conj_jwStringOn (s : Finset V) :
    Φ ((𝐒).jwStringOn τ s) = (𝐒).jwStringOn τ (s.map σV.toEmbedding) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, jwStringOn_empty, map_one]
  | insert v s hv ih =>
    have h1 : σV v ∉ s.map σV.toEmbedding := fun h0 ↦ hv ((Finset.mem_map' σV.toEmbedding).1 h0)
    have h2 : Φ ((𝐒).matterEmb v (τ v)) = (𝐒).matterEmb (σV v) (τ (σV v)) := by
      rw [hτσ]
      exact conj_matterAlg v (τ v)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, Finset.insert_eq, Finset.insert_eq,
      (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 hv),
      (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 h1), map_mul, ih,
      jwStringOn_singleton, jwStringOn_singleton, h2]

include h hm

/-- **A symmetry of the lattice permutes the terms, with the strings of the order carried
along.** -/
theorem conj_fermionTerm (p : Pq ⊕ E) :
    Φ (fermionTerm b bm Λ matter τ r pl p) =
        fermionTerm b bm Λ matter τ (movedRank r σV) pl (Equiv.sumCongr σP σE p) ∧
      Φ (fermionTermAdjoint b bm Λ matter τ r pl p) =
        fermionTermAdjoint b bm Λ matter τ (movedRank r σV) pl (Equiv.sumCongr σP σE p) := by
  rcases p with p | e
  · exact h.conj_loopEnd (b := b) (bm := bm) hm (.inl p)
  · have h1 (v : V) (A : Module.End ℂ Mm) :
        Φ ((𝐒).jwStringOn τ (rankBelow r v) * matterAlg E b bm v A) =
          (𝐒).jwStringOn τ (rankBelow (movedRank r σV) (σV v)) * matterAlg E b bm (σV v) A := by
      rw [map_mul, conj_jwStringOn hτσ, conj_matterAlg, rankBelow_movedRank]
    -- the hopping terms, written out
    have hf (r : V ↪ ℕ) (e : E) : fermionTerm b bm Λ matter τ r pl (.inr e) =
        ∑ i, ((𝐒).jwStringOn τ (rankBelow r (Λ.src e)) *
          matterAlg E b bm (Λ.src e) ((matter (Λ.src e)).ψdag i)) * ∑ j,
            linkAlg V b bm e (linkU D i j) * ((𝐒).jwStringOn τ (rankBelow r (Λ.dst e)) *
              matterAlg E b bm (Λ.dst e) ((matter (Λ.dst e)).ψ j)) := by
      let _ := rankOrder r
      change (𝐒).fermionHopping τ (.forward e (.nil _)) = _
      rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
        mul_one]
      rfl
    have hb (r : V ↪ ℕ) (e : E) : fermionTermAdjoint b bm Λ matter τ r pl (.inr e) =
        ∑ i, ((𝐒).jwStringOn τ (rankBelow r (Λ.dst e)) *
          matterAlg E b bm (Λ.dst e) ((matter (Λ.dst e)).ψdag i)) * ∑ j,
            linkAlg V b bm e (linkUrev D i j) * ((𝐒).jwStringOn τ (rankBelow r (Λ.src e)) *
              matterAlg E b bm (Λ.src e) ((matter (Λ.src e)).ψ j)) := by
      let _ := rankOrder r
      change (𝐒).fermionHopping τ (.backward e (.nil _)) = _
      rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
        mul_one]
      rfl
    have h2 : Equiv.sumCongr σP σE (.inr e) = .inr (σE e) := rfl
    rw [h2, hf, hf, hb, hb]
    constructor
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, h1, map_sum, h.src, h.dst, hm, hm]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_mul, h1, conj_linkAlg]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, h1, map_sum, h.src, h.dst, hm, hm]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_mul, h1, conj_linkAlg]

variable [Fintype E] [Fintype Pq] {f : κ → ℕ} {q : V → m → ℂ}
  (hF : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

include hF hU

omit [Fintype Pq] in
/-- **The symmetry permutes the plaquettes and the hopping terms.** -/
theorem fermionSymmetry_fermionCoupling {β : Pq → ℂ} {t : E → ℂ} (hβ : ∀ p, β (σP p) = β p)
    (ht : ∀ e, t (σE e) = t e) (p : Pq ⊕ E) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    fermionSymmetry b bm Λ matter τ r σV σE (fermionCoupling b bm Λ matter τ r pl β t p ψ) =
      fermionCoupling b bm Λ matter τ r pl β t (Equiv.sumCongr σP σE p)
        (fermionSymmetry b bm Λ matter τ r σV σE ψ) := by
  have hz : Sum.elim β t (Equiv.sumCongr σP σE p) = Sum.elim β t p := by
    rcases p with p | e
    exacts [hβ p, ht e]
  obtain ⟨h2, h3⟩ := h.conj_fermionTerm (b := b) (bm := bm) hm hτσ r p
  have h4 : Φ (Sum.elim β t p • fermionTerm b bm Λ matter τ r pl p +
      star (Sum.elim β t p) • fermionTermAdjoint b bm Λ matter τ r pl p) =
        Sum.elim β t p • fermionTerm b bm Λ matter τ (movedRank r σV) pl
          (Equiv.sumCongr σP σE p) + star (Sum.elim β t p) •
            fermionTermAdjoint b bm Λ matter τ (movedRank r σV) pl (Equiv.sumCongr σP σE p) := by
    rw [map_add, map_smul, map_smul, h2, h3]
  have h5 := hF.isL2Bounded_smul_add (Λ := Λ) (plaq := pl) hU (movedRank r σV) (Sum.elim β t p)
    (Equiv.sumCongr σP σE p)
  rw [← h4] at h5
  have h6 : relabelL2 (siteEquiv σV σE) (fermionCoupling b bm Λ matter τ r pl β t p ψ) =
      fermionCoupling b bm Λ matter τ (movedRank r σV) pl β t (Equiv.sumCongr σP σE p)
        (relabelL2 (siteEquiv σV σE) ψ) := by
    rw [fermionCoupling, fermionCoupling, hermitianTerm, hermitianTerm, hz,
      relabelL2_extendL2 _ (hF.isL2Bounded_smul_add hU r _ p) h5, h4]
  have h7 := DFunLike.congr_fun (hF.fermionCoupling_reorderL2 (Λ := Λ) (plaq := pl) (β := β)
    (t := t) hU (movedRank r σV) r (Equiv.sumCongr σP σE p)) (relabelL2 (siteEquiv σV σE) ψ)
  change reorderL2 b bm Λ matter τ (movedRank r σV) r (relabelL2 _ _) = _
  rw [h6]
  exact h7.symm

/-- **The symmetry commutes with the sum of the plaquettes and the hopping terms.** -/
theorem fermionSymmetry_sum {β : Pq → ℂ} {t : E → ℂ} (hβ : ∀ p, β (σP p) = β p)
    (ht : ∀ e, t (σE e) = t e) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    fermionSymmetry b bm Λ matter τ r σV σE
        ((∑ p, fermionCoupling b bm Λ matter τ r pl β t p) ψ) =
      (∑ p, fermionCoupling b bm Λ matter τ r pl β t p)
        (fermionSymmetry b bm Λ matter τ r σV σE ψ) := by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum,
    ← Equiv.sum_comp (Equiv.sumCongr σP σE) fun p ↦ fermionCoupling b bm Λ matter τ r pl β t p _]
  exact Finset.sum_congr rfl fun p _ ↦
    h.fermionSymmetry_fermionCoupling hm hτσ r hF hU hβ ht p ψ

end IsLatticeSymmetry

omit [Fintype V] in
/-- A symmetry of the lattice moves the sites of a term to those of the moved term. -/
theorem IsLatticeSymmetry.fermionSites_sumCongr {P : Type*} {plaq : P → Σ x : V, Λ.Path x x}
    {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
    (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (p : P ⊕ E) :
    fermionSites plaq (Equiv.sumCongr σP σE p) =
      (fermionSites plaq p).map (siteEquiv σV σE).toEmbedding := by
  have hlinks : ∀ p, ((plaq p).2.steps.map Prod.fst).toFinset = (plaq p).2.links := fun p ↦ by
    ext e
    rw [List.mem_toFinset]
    refine ⟨fun h ↦ ?_, mem_map_steps_of_mem_links _⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    exact Lattice.Path.mem_links_of_mem_steps _ hs
  rcases p with p | e
  · change ((plaq (σP p)).2.links).map _ = ((plaq p).2.links.map _).map _
    rw [← hlinks, ← hlinks, hσ.steps, List.map_map]
    ext s
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map, Function.Embedding.inl_apply,
      Function.comp_apply, Prod.map_fst]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · change hopSites Λ (σE e) = (hopSites Λ e).map _
    rw [hopSites, hopSites, hσ.src, hσ.dst, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    rfl

section Symmetry

variable {q : V → m → ℂ} (hF : IsFermionMatter bm matter τ q)

include hF

/-- The change of the order does not change the probabilities of the configurations. -/
theorem norm_reorderL2_apply (r r' : V → ℕ) (ψ : ConfigL2 (E ⊕ V) (κ × m)) (k : E ⊕ V → κ × m) :
    ‖reorderL2 b bm Λ matter τ r r' ψ k‖ = ‖ψ k‖ := by
  have h1 := congrArg norm (orderValue_mul_self (E := E) (κ := κ)
    (string_value_mul_self hF.string_apply hF.mul_self) r r' k)
  rw [norm_mul, norm_one] at h1
  have h2 : ‖orderValue q r r' k‖ = 1 := by nlinarith [norm_nonneg (orderValue q r r' k)]
  rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, norm_mul, h2, one_mul]

theorem norm_reorderL2 (r r' : V → ℕ) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    ‖reorderL2 b bm Λ matter τ r r' ψ‖ = ‖ψ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    reorderL2_isometry hF.string_apply hF.mul_self hF.isAdjoint_string]

/-- **The change of the order preserves the physical states.** -/
theorem reorderL2_mem_physicalSubspace [Fintype E]
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r r' : V → ℕ) {o : κ} {μ₀ : m}
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    reorderL2 b bm Λ matter τ r r' ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · have h6 := isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) hF.mul_self
      hF.isAdjoint_string r r'
    have h7 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hF.unitary g
    have h8 : gaugeL2 b bm Λ matter g * reorderL2 b bm Λ matter τ r r' =
        reorderL2 b bm Λ matter τ r r' * gaugeL2 b bm Λ matter g := by
      change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
      rw [← extendL2_mul zero_le_one h7 h6, ← extendL2_mul zero_le_one h6 h7,
        ((siteSystem b bm Λ matter).commute_reorderSign_gauge hF.string r r' g).eq]
    have h9 := DFunLike.congr_fun h8 ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ.1 g] at h9
    exact h9
  · rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, hψ.2 k s hk, mul_zero]

end Symmetry

/-- **The mean electric energy of a link in a gauge theory with fermions.** Let `Ω` be a ground
state with a gap `Δ > 0` on the physical states, for canonical fermions with the strings `τ` in any
order `r` of the vertices. Let the lattice, the couplings, the fermions and the mass have a finite
family of symmetries `w ∈ W` with `|V| ≤ q |W|` such that the images of the link `e` are different,
and let there be at most `c` plaquettes and links for every vertex and a gauge-invariant vector
`χ_v ≠ 0` at every vertex. Then the mean electric energy of `e` is finite, and at most
`2 q (M₁ + 2 N B c) / a₀`. -/
theorem IsBoundedLatticeMatter.mean_electric_energy_fermions_le [Finite m] [Fintype E] [Fintype Pq]
    {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ} {a₀ a₁ B M₁ : ℝ} {ev : κ → ℝ} {o : κ}
    {μ₀ : m} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ} {W : Type*} [Fintype W]
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) {par : V → m → ℂ}
    (hF : IsFermionMatter bm matter τ par) (r : V ↪ ℕ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) (hev0 : ev o = 0) (hevn : ∀ k, 0 ≤ ev k)
    (hfin : ∀ r, {k | ev k ≤ r}.Finite) (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {σV : W → Equiv.Perm V} {σE : W → Equiv.Perm E} {σP : W → Equiv.Perm Pq}
    (hσ : ∀ w, IsLatticeSymmetry Λ pl (σV w) (σE w) (σP w))
    (hm : ∀ w v, matter (σV w v) = matter v) (hτσ : ∀ w v, τ (σV w v) = τ v)
    (ha : ∀ w e, a (σE w e) = a e) (hβ : ∀ w p, β (σP w p) = β p) (ht : ∀ w e, t (σE w e) = t e)
    (hMσ : ∀ w v, M (σV w v) = M v) {q c : ℝ} (hq : (Fintype.card V : ℝ) ≤ q * Fintype.card W)
    (hc : (Fintype.card (Pq ⊕ E) : ℝ) ≤ c * Fintype.card V)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, fermionCoupling b bm Λ matter τ r pl β t p) Ω E₀ Δ)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * q * (M₁ + 2 * Fintype.card n * B * c) / a₀ := by
  have hM := h.unitary
  set S := ∑ p, fermionCoupling b bm Λ matter τ r pl β t p with hS
  have hSs : IsSelfAdjoint S := isSelfAdjoint_sum
    (R := ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) _ fun p _ ↦
      hF.isSelfAdjoint hf r p
  have hSn : ‖S‖ ≤ 2 * Fintype.card n * B * c * Fintype.card V := by
    have h1 (p : Pq ⊕ E) :
        ‖fermionCoupling b bm Λ matter τ r pl β t p‖ ≤ 2 * Fintype.card n * B := by
      refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ p)).trans ?_
      have h2 := IsFermionMatter.norm_coupling_le h.plaquette_le h.hopping_le p
      calc 2 * ‖(Sum.elim β t p : ℂ)‖ * Fintype.card n ≤ 2 * B * Fintype.card n := by gcongr
        _ = _ := by ring
    refine (norm_sum_le_of_le _ fun p _ ↦ h1 p).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_assoc _ c]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine mean_electric_energy_le_of_norm_comp h.le_electric h.mass_le hM hl hr hT hev ho hev0 hevn
    hfin ha₀ hΔ.le hχ0 hχ hSs hSn hΩ (σV := σV) (fun v k ↦ ?_) hq e he
  exact norm_comp_eq_of_symmetry hl hr hM hT hev hevn hfin hΔ hSs hΩ
    (U := fermionSymmetry b bm Λ matter τ r (σV v) (σE v))
    (fun ψ ↦ (norm_reorderL2 hF _ _ _).trans (norm_relabelL2 _ ψ))
    (fun ψ hψ ↦ reorderL2_mem_physicalSubspace hF hl hr _ _
      ((hσ v).relabelL2_mem_physicalSubspace (hm v) hl hr hM hψ))
    (fun ψ k ↦ (norm_reorderL2_apply hF _ _ _ k).trans
      (congrArg norm (relabelL2_apply _ ψ k)))
    (fun k ↦ IsLatticeSymmetry.latticeEnergy_comp (ha v) (hMσ v) k)
    (fun ψ ↦ (hσ v).fermionSymmetry_sum (hm v) (hτσ v) r hF hf (hβ v) (ht v) ψ) k

end MatterLattice

end YangMills

end LGT

end
