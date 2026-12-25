/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermionAreaLaw
import LGTLean.Examples.PlacedFermionTerms

/-!
# The gap of a gauge theory with fermions with a field on the edges of the plane

* `LGT.PositionParity.exists_mem_sector`: a ground state with a gap on a subspace lies in one sector
  of the parities of the positions, if the terms change the parities by the boundary of a set of
  edges.
* `LGT.YangMills.MatterLattice.isPlanarHamiltonian_enlarged`: the dressed Hamiltonian is a planar
  Hamiltonian, with bounds that depend on the bounds of the couplings and the placement only.
* `LGT.YangMills.MatterLattice.isGappedGroundStateOn_enlarged`: the gap on the physical states of a
  sector is a gap of the dressed Hamiltonian on the states without strings.
* `LGT.YangMills.MatterLattice.IsPlaneGraph.card_crossing_le`: the number of edges between a set of
  positions and its complement.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PositionParity
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

open YangMills.MatterSites

variable {S α P F : Type*} [Fintype F] [DecidableEq P] {Γ : Lattice P F}
  {w : P → (S → α) → ℂ}

/-- An operator that connects a configuration in a set with configurations in the set only commutes
with the restriction to the set. -/
theorem cut_comm_of_ketL2 {X : Type*} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A : Set X}
    (h : ∀ k j, T (ketL2 k) j ≠ 0 → (j ∈ A ↔ k ∈ A)) (ψ : ℓ²(X, ℂ)) :
    cut A (T ψ) = T (cut A ψ) := by
  classical
  refine DFunLike.congr_fun (ext_ketL2 (S := cut A ∘L T) (T := T ∘L cut A) fun k ↦ ?_) ψ
  change cut A (T (ketL2 k)) = T (cut A (ketL2 k))
  have h1 : cut A (ketL2 k) = if k ∈ A then ketL2 k else 0 := by
    refine lp.ext (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      split_ifs with h7
      exacts [cut_apply_of_mem h7 _, cut_apply_of_notMem h7 _]
    · have h8 : ketL2 k j = 0 := by rw [ketL2_apply, ite_eq_right hj]
      have h9 : cut A (ketL2 k) j = 0 := by
        by_cases h7 : j ∈ A
        exacts [(cut_apply_of_mem h7 _).trans h8, cut_apply_of_notMem h7 _]
      rw [h9]
      split_ifs
      exacts [h8.symm, rfl]
  refine lp.ext (funext fun j ↦ ?_)
  rw [h1]
  by_cases hk : k ∈ A
  · rw [ite_eq_left hk]
    by_cases hj : j ∈ A
    · exact cut_apply_of_mem hj _
    · rw [cut_apply_of_notMem hj]
      by_contra h0
      exact hj ((h k j (Ne.symm h0)).2 hk)
  · rw [ite_eq_right hk, map_zero]
    by_cases hj : j ∈ A
    · rw [cut_apply_of_mem hj]
      by_contra h0
      exact hk ((h k j h0).1 hj)
    · exact cut_apply_of_notMem hj _

/-- **An operator that shifts the parities commutes with the restriction to the sector.** -/
theorem ShiftsParity.cut_sector {δ : F → Bool} {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    (h : ShiftsParity Γ w δ T) (ψ : ConfigL2 S α) :
    cut {k | ∃ ε, IsSolution Γ w ε k} (T ψ) = T (cut {k | ∃ ε, IsSolution Γ w ε k} ψ) := by
  refine cut_comm_of_ketL2 (fun k j hj ↦ ?_) ψ
  have h1 := h k j hj
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨addBits ε δ, fun x ↦ ?_⟩
    rw [vertexSign_addBits, hε x, h1 x]
    linear_combination w x k * vertexSign_mul_self (Λ := Γ) δ x
  · rintro ⟨ε, hε⟩
    refine ⟨addBits ε δ, fun x ↦ ?_⟩
    rw [vertexSign_addBits, hε x, h1 x, mul_comm]

theorem mem_sector_iff {ψ : ConfigL2 S α} :
    ψ ∈ sector Γ w ↔ cut {k | ∃ ε, IsSolution Γ w ε k} ψ = ψ := by
  constructor
  · intro h
    refine lp.ext (funext fun k ↦ ?_)
    by_cases hk : k ∈ {k | ∃ ε, IsSolution Γ w ε k}
    · exact cut_apply_of_mem hk _
    · rw [cut_apply_of_notMem hk, h k (not_exists.1 hk)]
  · intro h k hk
    rw [← h]
    exact cut_apply_of_notMem (B := {k | ∃ ε, IsSolution Γ w ε k}) (not_exists.2 hk) _

/-- The restriction to a set of configurations preserves the sector. -/
theorem cut_mem_sector {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) (A : Set (S → α)) :
    cut A ψ ∈ sector Γ w := fun k hk ↦ by
  by_cases h1 : k ∈ A
  · rw [cut_apply_of_mem h1, hψ k hk]
  · exact cut_apply_of_notMem h1 _

/-- The two operators of a term that shift the parities by the same edges. -/
theorem shiftsParity_hermitianTerm [Fintype S] {δ : F → Bool}
    {X X' : Module.End ℂ ((S → α) →₀ ℂ)} {C C' : ℝ}
    (hX : IsL2Bounded (configBasisL2 S α) X C) (hX' : IsL2Bounded (configBasisL2 S α) X' C')
    (h : ShiftsParity Γ w δ (extendL2 (configBasisL2 S α) X))
    (h' : ShiftsParity Γ w δ (extendL2 (configBasisL2 S α) X')) (z : ℂ) :
    ShiftsParity Γ w δ (hermitianTerm z X X') := by
  intro k j hj
  have h1 : hermitianTerm z X X' (ketL2 k) j = z * extendL2 (configBasisL2 S α) X (ketL2 k) j +
      star z * extendL2 (configBasisL2 S α) X' (ketL2 k) j := by
    rw [hermitianTerm, extendL2_add (hX.smul z) (hX'.smul (star z)), extendL2_smul hX,
      extendL2_smul hX']
    rfl
  by_cases h2 : extendL2 (configBasisL2 S α) X (ketL2 k) j = 0
  · refine h' k j fun h3 ↦ hj ?_
    rw [h1, h2, h3, mul_zero, mul_zero, add_zero]
  · exact h k j h2

/-- **A ground state with a gap lies in one sector.** Let the parities be `σ_x w⁰_x(k)`, with any
signs `σ`. There are signs for which the ground state lies in the sector. -/
theorem exists_mem_sector {w₀ : P → (S → α) → ℂ} (hw₀ : ∀ x k, w₀ x k * w₀ x k = 1)
    {K : Submodule ℂ (ConfigL2 S α)} {d : (S → α) → ℝ} {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    {Ω : ConfigL2 S α} {E₀ Δ : ℝ} (hΩ : IsGappedGroundStateOn K d T Ω E₀ Δ) (hΔ : 0 < Δ)
    (hT : ∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → ∀ ψ,
      cut {k | ∃ ε, IsSolution Γ (fun x k ↦ σ x * w₀ x k) ε k} (T ψ) =
        T (cut {k | ∃ ε, IsSolution Γ (fun x k ↦ σ x * w₀ x k) ε k} ψ))
    (hK : ∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → ∀ ψ ∈ K,
      cut {k | ∃ ε, IsSolution Γ (fun x k ↦ σ x * w₀ x k) ε k} ψ ∈ K)
    {A : ℕ → Set (S → α)} (hA : ∀ j, (A j).Finite) (hmono : Monotone A)
    (hex : ∀ k, ∃ j, k ∈ A j) (hAK : ∀ j, ∀ ψ ∈ K, cut (A j) ψ ∈ K) :
    ∃ σ : P → ℂ, (∀ x, σ x * σ x = 1) ∧ Ω ∈ sector Γ fun x k ↦ σ x * w₀ x k := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, Ω k ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : Ω = 0 := lp.ext (funext h0)
    have h2 := hΩ.norm_eq_one
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2
  refine ⟨fun x ↦ w₀ x k₀, fun x ↦ hw₀ x k₀, fun k hk ↦ ?_⟩
  refine hΩ.eq_zero_of_notMem hΔ (F := fun j ↦ (hA j).toFinset) (x₀ := k₀)
    (hT _ fun x ↦ hw₀ x k₀) (hK _ fun x ↦ hw₀ x k₀) (fun i j hij x hx ↦ ?_) (fun x ↦ ?_)
    (fun j ψ hψ ↦ ?_) ⟨fun _ ↦ false, fun x ↦ ?_⟩ hk₀ (not_exists.2 hk)
  · rw [Set.Finite.mem_toFinset] at hx ⊢
    exact hmono hij hx
  · obtain ⟨j, hj⟩ := hex x
    exact ⟨j, (hA j).mem_toFinset.2 hj⟩
  · rw [Set.Finite.coe_toFinset]
    exact hAK j ψ hψ
  · rw [vertexSign_zero]
    exact (hw₀ x k₀).symm

end PositionParity

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

variable {κ m V E Pq P F Q : Type*} [DecidableEq E] [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq F]

/-! ### The planar Hamiltonian -/

/-- The electric energies of the sites, and of the idle state of an edge. -/
def fieldEnergy (a : E → ℝ) (a₀ : ℝ) (ev : κ → ℝ) (y : (E ⊕ V) ⊕ F) (l : (κ × m) × Bool) : ℝ :=
  Sum.elim (fun s (x : κ × m) ↦ electricWeight a a₀ s * ev x.1 + 0)
    (fun _ (x : κ × m) ↦ a₀ * ev x.1 + 0) y l.1

omit [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] [DecidableEq F] in
theorem fieldEnergy_eq (a : E → ℝ) (a₀ : ℝ) (ev : κ → ℝ) (y : (E ⊕ V) ⊕ F) (l : (κ × m) × Bool) :
    fieldEnergy a a₀ ev y l =
      Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y * ev l.1.1 := by
  rcases y with s | f <;> simp [fieldEnergy]

/-- **The dressed Hamiltonian is a planar Hamiltonian**, for terms made of operators on single sites
and edges that are close to each other. -/
theorem isPlanarHamiltonian_enlarged [Fintype m] [DecidableEq V] {Pt : Type*} [Fintype Pt]
    {Λ' : Finset (ℤ × ℤ)} {ps : (E ⊕ V) ⊕ F → ↥Λ'} {b₁ d R N₀ N' : ℕ}
    (hpos : ∀ v, (Finset.univ.filter fun y ↦ ps y = v).card ≤ b₁)
    {S : Pt → Finset ((E ⊕ V) ⊕ F)}
    {X X' : Pt → Module.End ℂ (((E ⊕ V) ⊕ F → (κ × m) × Bool) →₀ ℂ)} {z : Pt → ℂ} {a : E → ℝ}
    {a₀ a₁ B : ℝ} {ev : κ → ℝ} {o : κ} {μ₀ : m} (ha : ∀ e, a₀ ≤ a e ∧ a e ≤ a₁)
    (hz : ∀ p, ‖z p‖ ≤ B) (hev : ∀ k, 0 ≤ ev k) (hev0 : ev o = 0) {C Z : ℝ} (hC : 0 < C)
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hX : ∀ p, IsSiteTerm (fun l : (κ × m) × Bool ↦ casimirHeight C (ev l.1.1)) (S p) (X p) (X' p)
      N₀ N')
    (hdeg : ∀ y, (Finset.univ.filter fun p ↦ y ∈ S p).card ≤ d)
    (hdist : ∀ p, ∀ y ∈ S p, ∀ y' ∈ S p, (planeDomainGraph Λ').edist (ps y) (ps y') ≤ R)
    (hZ : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(a₀ * ev k)) ≤ Z) :
    IsPlanarHamiltonian (matterBounds b₁ N₀ (2 * Fintype.card m) d R hC ha₀ ha₁ hB (M₁ := 0)
        le_rfl Z) ps (fun p ↦ hermitianTerm (z p) (X p) (X' p)) S
      (fun l : (κ × m) × Bool ↦ casimirHeight C (ev l.1.1)) (fieldEnergy a a₀ ev)
      ((o, μ₀), false) := by
  have hw : ∀ y : (E ⊕ V) ⊕ F, a₀ ≤ Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y ∧
      Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y ≤ a₁ := by
    rintro ((e | v) | f)
    exacts [ha e, ⟨le_rfl, ha₁⟩, ⟨le_rfl, ha₁⟩]
  exact
  { toIsLocalInteraction := isLocalInteraction_hermitianTerm hX hz hdeg
    card_pos_le := hpos
    edist_le := hdist
    energy_nonneg := fun y l ↦ by
      rw [fieldEnergy_eq]
      exact mul_nonneg (ha₀.le.trans (hw y).1) (hev _)
    energy_vacuum := fun y ↦ by rw [fieldEnergy_eq, hev0, mul_zero]
    growth_le := fun y l ↦ by
      rw [fieldEnergy_eq]
      exact mul_sq_le_of_casimirHeight hC ha₀.le (hw y).1 (hev l.1.1)
    energy_le := fun y l ↦ by
      rw [fieldEnergy_eq]
      have h1 : ev l.1.1 ≤ C * (casimirHeight C (ev l.1.1) : ℝ) ^ 2 :=
        (casimirHeight_le_iff hC).1 le_rfl
      have h2 : (0 : ℝ) ≤ casimirHeight C (ev l.1.1) := Nat.cast_nonneg _
      have h3 : 0 ≤ a₁ := ha₀.le.trans ha₁
      have h6 : (casimirHeight C (ev l.1.1) : ℝ) ^ 2 ≤
          (1 + (casimirHeight C (ev l.1.1) : ℝ)) ^ 2 := pow_le_pow_left₀ h2 (by linarith) 2
      calc _ ≤ a₁ * (C * (casimirHeight C (ev l.1.1) : ℝ) ^ 2) :=
            mul_le_mul (hw y).2 h1 (hev _) h3
        _ ≤ a₁ * (C * (1 + (casimirHeight C (ev l.1.1) : ℝ)) ^ 2) := by gcongr
        _ = _ := by simp only [matterBounds]; ring
    sum_exp_le := fun y s ↦ by
      classical
      have h1 : ∀ l ∈ s, Real.exp (-(1 * fieldEnergy a a₀ ev y l)) ≤
          Real.exp (-(a₀ * ev l.1.1)) := fun l _ ↦ Real.exp_le_exp.2 (neg_le_neg (by
        rw [one_mul, fieldEnergy_eq]
        exact mul_le_mul_of_nonneg_right (hw y).1 (hev _)))
      refine (Finset.sum_le_sum h1).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (t := (s.image fun l ↦ l.1.1) ×ˢ (Finset.univ : Finset (m × Bool)) |>.map
          (Equiv.prodAssoc κ m Bool).symm.toEmbedding) (fun l hl ↦ ?_)
          fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
      · exact Finset.mem_map.2 ⟨(l.1.1, (l.1.2, l.2)), Finset.mem_product.2
          ⟨Finset.mem_image_of_mem _ hl, Finset.mem_univ _⟩, rfl⟩
      · rw [Finset.sum_map, Finset.sum_product]
        simp only [Equiv.coe_toEmbedding, Equiv.prodAssoc_symm_apply, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (hZ _) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        simp only [matterBounds]
        push_cast
        ring }

/-! ### The boundary -/

/-- **The number of edges between a set of positions and its complement.** -/
theorem IsPlaneGraph.card_crossing_le [DecidableEq P] [Fintype Q] {Λ' : Finset (ℤ × ℤ)}
    {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'} {d' : ℕ}
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (A : Finset ↥Λ') (A' : Finset P)
    (hA' : ∀ x, x ∈ A' ↔ φ x ∈ A) :
    (Γ.crossing A').card ≤ 2 * d' * (edgeBoundary (planeDomainGraph Λ') A).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun f ↦ s(φ (Γ.src f), φ (Γ.dst f))) (fun f hf ↦ ?_) (2 * d') fun y _ ↦ ?_
  · have h1 := Lattice.mem_crossing.1 hf
    rw [hA', hA'] at h1
    exact mk_mem_edgeBoundary_iff.2 ⟨hΓ.adj f, by tauto⟩
  · induction y using Sym2.ind with
    | _ x x' =>
      refine (Finset.card_le_card (t := (Finset.univ.filter fun f ↦ Γ.src f = φ.symm x) ∪
        (Finset.univ.filter fun f ↦ Γ.src f = φ.symm x')) fun f hf ↦ ?_).trans
          ((Finset.card_union_le _ _).trans (by
            have := hΓ.card_edge_le (φ.symm x); have := hΓ.card_edge_le (φ.symm x'); omega))
      have h1 := (Finset.mem_filter.1 hf).2
      have h3 : ∀ {u : P} {v : ↥Λ'}, φ u = v → u = φ.symm v := fun h ↦ by
        rw [← h, φ.symm_apply_apply]
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, -⟩
      exacts [.inl ⟨Finset.mem_univ _, h3 h2⟩, .inr ⟨Finset.mem_univ _, h3 h2⟩]

/-! ### The gap -/

section Gap

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [LinearOrder V] [LinearOrder P] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {pos : E ⊕ V → P} {o : κ} {μ₀ : m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-- **The gap of the dressed Hamiltonian.** -/
theorem isGappedGroundStateOn_enlarged {Pt : Type*} [Fintype Pt]
    (hF : IsFermionMatter bm matter τ q) {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hfill : IsFilledBy Γ plaq)
    {X X' Y Y' : Pt → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {R Z : Pt → Finset F} {z : Pt → ℂ}
    (hD : ∀ p, IsDressed Γ (positionParity κ σ pos q) (R p) (Z p) (X p) (X' p) (Y p) (Y' p))
    {f : κ × m → ℕ} {A : Pt → Finset (E ⊕ V)} {C : ℝ} {N : ℕ}
    (hY : ∀ p, IsSiteTerm f (A p) (Y p) (Y' p) C N) {C' : ℝ}
    (hX : ∀ p, IsL2Bounded 𝐁 (X p) C' ∧ IsL2Bounded 𝐁 (X' p) C') {a : E → ℝ} {a₀ : ℝ}
    {ev : κ → ℝ} (hev0 : ev o = 0) {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓
        PositionParity.sector Γ (positionParity κ σ pos q))
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ p, hermitianTerm (z p) (X p) (X' p)) Ω E₀ Δ) (hM : ∀ v, IsUnitaryMatter bm (matter v)) :
    IsGappedGroundStateOn (dressedSubspace Γ (positionParity κ σ pos q) (o, μ₀) plaq
        fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
          extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1))
      (fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y))
      (∑ p, hermitianTerm (z p) (liftEnd F (Y p) * edgeEnd (E ⊕ V) (κ × m) (R p) (Z p))
        (liftEnd F (Y' p) * edgeEndAdjoint (E ⊕ V) (κ × m) (R p) (Z p)))
      (dress Γ (lift Γ (positionParity κ σ pos q) (o, μ₀) Ω)) E₀ Δ := by
  have hsym := shiftsParity_symmetryFamily (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) hF hσ hl hr o μ₀
  refine isGappedGroundStateOn_dress_lift
    (U := fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦ extendL2 𝐁 i.2.val.1) hfill
    (fun i ψ ↦ ?_) (fun i ↦ (hsym i.1 _ i.2.property).2) (fun ψ ↦ ?_) (fun ε k ↦ ?_)
    (fun ψ ↦ ?_) hΩ
  · refine lift_comm (hsym i.1 _ i.2.property).2 (fun ε ψ ↦ ?_) ψ
    rw [addBits_zero, addEdges_eq_frameEmb]
    exact extendL2_liftEnd_embedL2 zero_le_one (hsym i.1 _ i.2.property).1 _ ψ
  · rw [mem_physicalSubspace_iff hl hr hM o μ₀]
    exact ⟨fun h i ↦ h i.1 _ i.2.property, fun h i a ha ↦ h ⟨i, a, ha⟩⟩
  · rw [Fintype.sum_sum_type]
    have h1 : ∑ f : F, fieldEnergy (V := V) a a₀ ev (.inr f) 
        (addEdges (S := E ⊕ V) (o, μ₀) ε k (.inr f)) =
        0 := Finset.sum_eq_zero fun f _ ↦ by
      rw [fieldEnergy_eq, addEdges_inr, hev0, mul_zero]
    rw [h1, add_zero]
    rfl
  · have h1 : (∑ p, hermitianTerm (z p) (liftEnd F (Y p) * edgeEnd (E ⊕ V) (κ × m) (R p) (Z p))
        (liftEnd F (Y' p) * edgeEndAdjoint (E ⊕ V) (κ × m) (R p) (Z p)))
          (dress Γ (lift Γ (positionParity κ σ pos q) (o, μ₀) ψ)) =
        dress Γ (lift Γ (positionParity κ σ pos q) (o, μ₀)
          ((∑ p, hermitianTerm (z p) (X p) (X' p)) ψ)) := by
      rw [_root_.sum_apply, _root_.sum_apply, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦
        (hD p).hermitianTerm_dress_lift (hY p) (hX p).1 (hX p).2 (z p) ψ
    rw [h1, dress_dress]

end Gap

end MatterLattice

end YangMills

end LGT

end
