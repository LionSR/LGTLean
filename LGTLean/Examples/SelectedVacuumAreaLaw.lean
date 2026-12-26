/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AddedFermionAreaLaw
import LGTLean.Examples.SelectedVacuum

/-!
# The area law for a selected vacuum of a gauge theory with fermions

Let `H` be the Hamiltonian of a compact matrix group with canonical fermions on a lattice that is
placed in the plane, on the untruncated link spaces, with a gap on the gauge-invariant states above
finitely many nearly degenerate states `Ψ_j` with the span `W`, and let a local order parameter be
diagonal in an orthonormal basis `v_j` of `W` with separate values.

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected`: **for every `j` there is a bounded
local term `h` such that `H + h` has a unique gauge-invariant ground state `χ` near `v_j`, and `χ`
satisfies the area law.** This puts together the selection of a vacuum
(`LGT.YangMills.IsLinkBasis.exists_selected_vacuum`) and the area law for a Hamiltonian with
additional local terms (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph`).
The sites on which `h` acts are close to each other, since they are reached from the order parameter
in a bounded number of steps (`LGT.exists_path_of_mem_reach`).

**This is not the area law for the vacua themselves.** `χ` is near `v_j` in norm, which does not
bound the entropy of `v_j`. The step from `χ` to the states in `W` is in
`docs/conjectures/degenerate_vacua.md`, "Step 3 with infinitely many states at a site", and is not
proved in Lean.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

open YangMills MatterSites MatterLattice

/-! ### Paths between the sites of the terms -/

section Paths

variable {V E Pq : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

omit [DecidableEq V] in
/-- A path passes by the first vertex of every one of its links. -/
theorem Lattice.Path.exists_path_src {x y : V} (p : Λ.Path x y) {e : E} (he : e ∈ p.links) :
    ∃ p' : Λ.Path x (Λ.src e), p'.length ≤ p.length := by
  induction p with
  | nil v => simp [Lattice.Path.links] at he
  | forward e' p ih =>
    rw [Lattice.Path.links, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨.nil _, Nat.zero_le _⟩
    · obtain ⟨p', hp'⟩ := ih he
      exact ⟨.forward e' p', Nat.succ_le_succ hp'⟩
  | backward e' p ih =>
    rw [Lattice.Path.links, Finset.mem_insert] at he
    rcases he with rfl | he
    · exact ⟨.backward e (.nil _), Nat.succ_le_succ (Nat.zero_le _)⟩
    · obtain ⟨p', hp'⟩ := ih he
      exact ⟨.backward e' p', Nat.succ_le_succ hp'⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Lattice.Path.exists_reverse {x y : V} (p : Λ.Path x y) :
    ∃ p' : Λ.Path y x, p'.length ≤ p.length := by
  induction p with
  | nil v => exact ⟨.nil _, le_rfl⟩
  | forward e p ih =>
    obtain ⟨p', hp'⟩ := ih
    exact ⟨p'.append (.backward e (.nil _)), by
      rw [Lattice.Path.length_append]
      exact Nat.add_le_add hp' (le_refl 1)⟩
  | backward e p ih =>
    obtain ⟨p', hp'⟩ := ih
    exact ⟨p'.append (.forward e (.nil _)), by
      rw [Lattice.Path.length_append]
      exact Nat.add_le_add hp' (le_refl 1)⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Lattice.exists_path_trans {x y z : V} {a c : ℕ} (h : ∃ p : Λ.Path x y, p.length ≤ a)
    (h' : ∃ p : Λ.Path y z, p.length ≤ c) : ∃ p : Λ.Path x z, p.length ≤ a + c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  exact ⟨p.append p', by rw [Lattice.Path.length_append]; exact Nat.add_le_add hp hp'⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Lattice.exists_path_symm {x y : V} {a : ℕ} (h : ∃ p : Λ.Path x y, p.length ≤ a) :
    ∃ p : Λ.Path y x, p.length ≤ a := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := p.exists_reverse
  exact ⟨p', hp'.trans hp⟩

variable {pl : Pq → Σ x : V, Λ.Path x x}

/-- Two sites of a plaquette or of a hopping term are connected by a path of at most eight links. -/
theorem exists_path_of_mem_fermionSites (hΛ : IsSquareLattice Λ pl) (i : Pq ⊕ E) {s s' : E ⊕ V}
    (hs : s ∈ fermionSites pl i) (hs' : s' ∈ fermionSites pl i) :
    ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ 8 := by
  rcases i with q | e
  · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.1 hs'
    have h1 := (pl q).2.exists_path_src he
    have h2 := (pl q).2.exists_path_src he'
    rw [hΛ.length_eq q] at h1 h2
    exact Lattice.exists_path_trans (Lattice.exists_path_symm h1) h2
  · have h0 : ∀ s ∈ fermionSites pl (.inr e : Pq ⊕ E),
        ∃ p : Λ.Path (Λ.src e) (siteVertex Λ s), p.length ≤ 4 := fun s hs ↦ by
      have h1 : s ∈ hopSites Λ e := hs
      simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact ⟨.nil _, Nat.zero_le _⟩
      · exact ⟨.nil _, Nat.zero_le _⟩
      · exact ⟨.forward e (.nil _), by simp [Lattice.Path.length]⟩
    exact Lattice.exists_path_trans (Lattice.exists_path_symm (h0 s hs)) (h0 s' hs')

variable [Fintype E] [Fintype Pq] [DecidableEq Pq]

/-- **The sites that are reached in `r` steps** are connected to the initial region by a path of at
most `8 (r + 1)` links. -/
theorem exists_path_of_mem_reach (hΛ : IsSquareLattice Λ pl) (Y : Finset (E ⊕ V)) (r : ℕ) :
    ∀ i ∈ reach (fermionSites pl) Y r, ∀ s ∈ fermionSites pl i, ∃ s' ∈ Y,
      ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ 8 * (r + 1) := by
  induction r with
  | zero =>
    intro i hi s hs
    obtain ⟨s', h1, h2⟩ := Finset.not_disjoint_iff.1 (mem_reach_zero.1 hi)
    exact ⟨s', h2, exists_path_of_mem_fermionSites hΛ i hs h1⟩
  | succ r ih =>
    intro i hi s hs
    obtain ⟨i', h1, h2⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨s₁, h3, h4⟩ := Finset.not_disjoint_iff.1 (mem_near.1 h2)
    obtain ⟨s', h5, h6⟩ := ih i' h1 s₁ h3
    refine ⟨s', h5, ?_⟩
    obtain ⟨p, hp⟩ := Lattice.exists_path_trans (exists_path_of_mem_fermionSites hΛ i hs h4) h6
    exact ⟨p, hp.trans (by omega)⟩

/-- The sites that are reached in fewer than `R` steps are close to each other. -/
theorem exists_path_of_mem_ball (hΛ : IsSquareLattice Λ pl) {Y : Finset (E ⊕ V)} {R₀ : ℕ}
    (hY : ∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ R₀) (R : ℕ)
    {s s' : E ⊕ V}
    (hs : s ∈ Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl))
    (hs' : s' ∈ Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)) :
    ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ 8 * R + (R₀ + 8 * R) := by
  have h0 : ∀ s ∈ Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl), ∃ s' ∈ Y,
      ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ 8 * R := fun s hs ↦ by
    rcases Finset.mem_union.1 hs with h1 | h1
    · exact ⟨s, h1, .nil _, Nat.zero_le _⟩
    · obtain ⟨i, h2, h3⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨r, h4, h5⟩ := mem_ball.1 h2
      obtain ⟨s', h6, p, hp⟩ := exists_path_of_mem_reach hΛ Y r i h5 s h3
      exact ⟨s', h6, p, hp.trans (by omega)⟩
  obtain ⟨y, hy, h1⟩ := h0 s hs
  obtain ⟨y', hy', h2⟩ := h0 s' hs'
  exact Lattice.exists_path_trans h1 (Lattice.exists_path_trans (hY y hy y' hy')
    (Lattice.exists_path_symm h2))

omit [DecidableEq Pq] in
/-- The number of the terms at a site of a placed lattice. -/
theorem YangMills.MatterLattice.IsPlacedLattice.card_fermionSites_filter_le [Fintype V]
    {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ d : ℕ} (h : IsPlacedLattice Λ pl pos b₀ d)
    (s : E ⊕ V) :
    (Finset.univ.filter fun i ↦ s ∈ fermionSites pl i).card ≤ d + 1 := by
  classical
  rcases s with e | v
  · have h1 : (Finset.univ.filter fun i ↦ (.inl e : E ⊕ V) ∈ fermionSites pl i) ⊆
        ((Finset.univ.filter fun p ↦ e ∈ (pl p).2.links).map .inl) ∪ {.inr e} := by
      intro i hi
      have h2 := (Finset.mem_filter.1 hi).2
      rcases i with p | e'
      · obtain ⟨e', h3, h4⟩ := Finset.mem_map.1 h2
        have h5 : e' = e := Sum.inl_injective h4
        subst h5
        exact Finset.mem_union_left _
          (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩))
      · have h3 : (.inl e : E ⊕ V) ∈ hopSites Λ e' := h2
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          Sum.inl.injEq, or_false, false_or] at h3
        rw [h3]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map, Finset.card_singleton]
    exact Nat.add_le_add_right (h.card_loop_le e) 1
  · have h1 : (Finset.univ.filter fun i ↦ (.inr v : E ⊕ V) ∈ fermionSites pl i) ⊆
        (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).map .inr := by
      intro i hi
      have h2 := (Finset.mem_filter.1 hi).2
      rcases i with p | e'
      · obtain ⟨e', -, h4⟩ := Finset.mem_map.1 h2
        cases h4
      · have h3 : (.inr v : E ⊕ V) ∈ hopSites Λ e' := h2
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          Sum.inr.injEq, false_or] at h3
        exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          h3.imp Eq.symm Eq.symm⟩)
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_map]
    exact (h.card_link_le v).trans (Nat.le_succ d)

end Paths

/-! ### The area law -/

namespace YangMills

open RepFunctions

/-- **The area law for a selected vacuum.** For all numbers `b₀`, `d`, `d'` and all bounds
`0 < a₀ ≤ a₁`, `B`, `M₁`, `Δ > 0`, `q`, `n₀`, `R₀`, `ε > 0`, `ε_M` and `θ > 0` there are `C ≥ 0`,
`J₀`, `N` and `δ₀ > 0` with the following property. Let the lattice be placed in the plane, and let
the couplings and the matter be as in
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph`. Let

* `H` have a gap `Δ` on the gauge-invariant states above at most `q` states `Ψ_j` with energies in
  `[E₀, E₀ + δ]`, `δ ≤ δ₀`, and let `W` be their span;
* `P(ev(k_e) > ε_M) ≤ 1/4` for every link `e` in every normalized state of `W`;
* `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and vertices `Y` that
  paths of at most `R₀` links connect, and diagonal in an orthonormal basis `v_j` of `W`, with
  values at mutual distances of at least `ε`.

Then for every `j` there are a self-adjoint, gauge-invariant and even operator `h` on at most `N`
links and vertices, `‖h‖ ≤ J₀`, and a normalized ground state `χ` of `H + h` on the gauge-invariant
states with the gap `Δ / 2`, such that `1 - |⟨v_j, χ⟩|² ≤ θ`, and for every set `A'` of positions
the entropy in `χ` of the fermions at the vertices in `A'` and of the links that begin there is at
most `C |∂A'|`.

**The gap, the bound of the electric energies and the order parameter are hypotheses.** The theorem
does not bound the entropy of `v_j`. -/
theorem IsLinkBasis.exists_fermionEntropy_le_selected {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ ε θ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hε : 0 < ε)
    (hθ : 0 < θ) (q n₀ R₀ : ℕ) (εM : ℝ) :
    ∃ (C J₀ δ₀ : ℝ) (N : ℕ), 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ {V E Pq P F Q J : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] [Fintype J] [DecidableEq J]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {qf : V → m → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ qf →
      ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J ≤ q →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ‖cut {x : E ⊕ V → κ × m | εM < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4) →
      ∀ {Y : Finset (E ⊕ V)} {A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        Y.card = n₀ → (∀ s ∈ Y, ∀ s' ∈ Y,
          ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ R₀) →
        A ∈ (evenNet (E := E) κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm Λ matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {v : J → ConfigL2 (E ⊕ V) (κ × m)} {mv : J → ℝ}, Orthonormal ℂ v →
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) →
        (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (mv j : ℂ) else 0) →
        (∀ i j, i ≠ j → ε ≤ |mv i - mv j|) → ∀ j,
        ∃ (Z : Finset (E ⊕ V))
          (h : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
          (χ : ConfigL2 (E ⊕ V) (κ × m)) (E₁ : ℝ),
          (Z.card ≤ N ∧ h ∈ (evenNet (E := E) κ qf μ₀ r).region Z ∧ IsSelfAdjoint h ∧
            IsPhysicalOperator b bm Λ matter o μ₀ h ∧ ‖h‖ ≤ J₀) ∧
          IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
            (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
              (fermionTermAdjoint b bm Λ matter τ r pl) β t i + h) χ E₁ (Δ / 2) ∧
          1 - ‖⟪v j, χ⟫_ℂ‖ ^ 2 ≤ θ ∧
          ∀ A' : Finset ↥Λ',
            fermionEntropy Λ qf r χ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A') ≤
              ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A').card) := by
  classical
  obtain ⟨R, N, J₀, ε₁, ε₂, δ₀, hδ₀, H⟩ := hb.exists_selected_vacuum hT hTh bm μ₀ (d + 4) hB hΔ
    ha₀ hε hθ q n₀ εM
  obtain ⟨C, hC, HA⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph (M₁ := M₁) hT hTh bm μ₀
    b₀ d d' ha₀ ha₁ hB (half_pos hΔ) ε₂ J₀ ε₁ N 1 (8 * R + (R₀ + 8 * R))
  refine ⟨C, J₀, δ₀, N, hC, hδ₀, ?_⟩
  intro V E Pq P F Q J _ _ _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' pos φ Γ plaq ctr matter a β t M τ qf Ψ En
    E₀ δ hconn hΛ hΓ h hF r hΨ hδ hJ hM Y A hY hYp hA hAp hAs hA1 v mv hv hvΨ hdiag hsep j
  obtain ⟨hZ, hop, ch, χ, E₁, ⟨h1, h2, h3, h4, h5, h6⟩, hχ, hov, hen⟩ := H h hF
    (fun i ↦ (card_loopSites_le hΛ.toIsSquareLattice i).trans (Nat.le_add_left 4 d))
    (fun x ↦ (hΛ.card_fermionSites_filter_le x).trans (by omega)) hΛ.nodup r hΨ hδ hJ hM hY hA hAp
    hAs hA1 hv hvΨ hdiag hsep j
  refine ⟨_, hop, χ, E₁, ⟨hZ, h1, h2, h3, h4⟩, hχ, hov, fun A' ↦ ?_⟩
  -- one additional term
  refine HA (I := Unit) (E₀ := E₁) (hh := fun _ ↦ hop) (ch := fun _ ↦ ch)
    (S := fun _ ↦ Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)) hconn hΛ hΓ h hF r
    { mem := fun _ ↦ h1
      isSelfAdjoint := fun _ ↦ h2
      norm_le := fun _ ↦ h4
      physical := fun _ ↦ h3
      card_le := fun _ ↦ hZ
      card_filter_le := fun _ ↦ (Finset.card_filter_le _ _).trans (by simp)
      exists_path := fun _ s hs s' hs' ↦
        exists_path_of_mem_ball hΛ.toIsSquareLattice hYp R hs hs'
      constant_le := fun _ ↦ h5
      energy_le := fun _ x y hxy e he ↦ ⟨(h6 x y hxy).1 _ he, (h6 x y hxy).2 _ he⟩ } ?_ hen A'
  have h7 : ∑ _i : Unit, hop = hop := Fintype.sum_unique _
  rw [h7]
  exact hχ

end YangMills

end LGT

end
