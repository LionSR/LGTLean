/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBoxes
import LGTLean.Models.YangMills.LoopOperator
import LGTLean.Net.Leakage.Window

/-!
# Commutators of local operators with the Hamiltonian of the infinite lattice

The Yang–Mills Hamiltonian on `ℤ^d`, `H = a Σ_t E_t² + Σ_p (β tr U_p + β̄ tr U_p†)`, is not an
operator, but for an operator `O` on a finite set `B` of links only the electric energies of the
links in `B` and the finitely many plaquettes with a link in `B` contribute to `[H, O]`. The
electric energy is unbounded; `O` is in the domain of the commutator if `[a Σ_{t ∈ B} E_t², O]` is
bounded. `LGT.YangMills.IsLinkBasis.IsLocalCommutator` is the relation `C = [H, O]` between local
bounded operators. It does not depend on `B`, it is linear, and it determines `C`. Every operator
`O` on finitely many links between states of bounded electric energy is in the domain
(`LGT.YangMills.IsLinkBasis.exists_isLocalCommutator`).

On a finite lattice that agrees with `ℤ^d` near `B`, with arbitrary boundary conditions, `C` is the
commutator of `O` with the Hamiltonian of the lattice
(`LGT.YangMills.IsLinkBasis.isBoundedCommutator_latticeOperator`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsFiniteMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}

/-! ### The plaquettes at a set of links -/

/-- The steps of the plaquette `(y, μ, ν)` of `ℤ^d`. -/
abbrev plaquetteSteps (q : (Fin d → ℤ) × Fin d × Fin d) : List (IntLink d × Bool) :=
  intPlaquetteSteps q.1 q.2.1 q.2.2

/-- **The plaquettes of `ℤ^d` with a link in `B`.** -/
def plaquettesAt (B : Finset (IntLink d)) : Finset ((Fin d → ℤ) × Fin d × Fin d) :=
  ((B ×ˢ Finset.univ).biUnion fun p : IntLink d × Fin d × Fin d ↦
      {(p.1.1, p.2), (p.1.1 - Pi.single p.2.1 1, p.2), (p.1.1 - Pi.single p.2.2 1, p.2)}).filter
    fun q ↦ q.2.1 < q.2.2 ∧ ∃ s ∈ plaquetteSteps q, s.1 ∈ B

theorem mem_plaquettesAt {B : Finset (IntLink d)} {q : (Fin d → ℤ) × Fin d × Fin d} :
    q ∈ plaquettesAt B ↔ q.2.1 < q.2.2 ∧ ∃ s ∈ plaquetteSteps q, s.1 ∈ B := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨-, s, hs, hB⟩ := h
  refine Finset.mem_biUnion.2 ⟨(s.1, q.2), Finset.mem_product.2 ⟨hB, Finset.mem_univ _⟩, ?_⟩
  simp only [plaquetteSteps, intPlaquetteSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hs with rfl | rfl | rfl | rfl <;> simp

/-- The links of the plaquettes with a link in `B`, and those in `B`. -/
def linksNear (B : Finset (IntLink d)) : Finset (IntLink d) :=
  B ∪ (plaquettesAt B).biUnion fun q ↦ ((plaquetteSteps q).map Prod.fst).toFinset

theorem subset_linksNear (B : Finset (IntLink d)) : B ⊆ linksNear B := Finset.subset_union_left

theorem mem_linksNear {B : Finset (IntLink d)} {q : (Fin d → ℤ) × Fin d × Fin d}
    (hq : q ∈ plaquettesAt B) {s : IntLink d × Bool} (hs : s ∈ plaquetteSteps q) :
    s.1 ∈ linksNear B :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2
    (List.mem_map_of_mem hs)⟩)

/-! ### The commutator with the Hamiltonian -/

variable (hb : IsLinkBasis μ hD hU T b ev o c)

/-- The commutator of the electric energy `a Σ_{t ∈ B} E_t²` with `O` is the bounded operator
`K`. -/
def IsElectricCommutator {𝔼 : Type*} (ev : κ → ℝ) (a : ℝ) (B : Finset 𝔼)
    (O K : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ x y, K (ketL2 y) x = ((a * ∑ t ∈ B, (ev (x t) - ev (y t)) : ℝ) : ℂ) * O (ketL2 y) x

/-- **`C` is the commutator `[H, O]`** of the local operator `O` with the Hamiltonian on `ℤ^d`: for
a finite set `B` of links with `O` on `B`,
`C = [a Σ_{t ∈ B} E_t², O] + Σ_p [β tr U_p + β̄ tr U_p†, O]`, where the first commutator is bounded
and `p` ranges over the plaquettes with a link in `B`. -/
def IsLinkBasis.IsLocalCommutator (a : ℝ) (β : ℂ)
    (O C : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) : Prop :=
  ∃ B : Finset (IntLink d), O ∈ (configNet (IntLink d) κ).region B ∧
    ∃ K, IsElectricCommutator ev a B O K ∧ C = K + ∑ q ∈ plaquettesAt B,
      (hb.magneticOperator β (plaquetteSteps q) * O - O * hb.magneticOperator β (plaquetteSteps q))

namespace IsElectricCommutator

variable {𝔼 : Type*} {a : ℝ} {B : Finset 𝔼} {O K : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

theorem mem_region (h : IsElectricCommutator ev a B O K) (hO : O ∈ (configNet 𝔼 κ).region B) :
    K ∈ (configNet 𝔼 κ).region B := by
  rw [mem_configNet_region_iff] at hO ⊢
  refine ⟨fun x y hxy ↦ by rw [h, hO.1 x y hxy, mul_zero], fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  rw [h, h, hO.2 x y x' y' hx hy hxy hxy', Finset.sum_congr rfl fun t ht ↦ by rw [hx t ht, hy t ht]]

/-- The links outside `B` do not contribute. -/
theorem mono (h : IsElectricCommutator ev a B O K) (hO : O ∈ (configNet 𝔼 κ).region B)
    {B' : Finset 𝔼} (hB : B ⊆ B') : IsElectricCommutator ev a B' O K := fun x y ↦ by
  rw [h]
  by_cases hxy : ∃ t ∉ B, x t ≠ y t
  · rw [(mem_configNet_region_iff.1 hO).1 x y hxy, mul_zero, mul_zero]
  · push Not at hxy
    rw [Finset.sum_subset hB fun t _ ht ↦ by rw [hxy t ht, sub_self]]

end IsElectricCommutator

namespace IsLinkBasis.IsLocalCommutator

variable {hb} {a : ℝ} {β : ℂ} {O C O' C' : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
private theorem disjoint_links {B : Finset (IntLink d)} {q : (Fin d → ℤ) × Fin d × Fin d}
    (hμν : q.2.1 < q.2.2) (hq : q ∉ plaquettesAt B) :
    Disjoint ((plaquetteSteps q).map Prod.fst).toFinset B := by
  refine Finset.disjoint_left.2 fun t ht hB ↦ hq (mem_plaquettesAt.2 ⟨hμν, ?_⟩)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  exact ⟨s, hs, hB⟩

/-- **The set of links can be enlarged.** -/
theorem exists_of_subset (h : hb.IsLocalCommutator a β O C) : ∃ B, ∀ B', B ⊆ B' →
    O ∈ (configNet (IntLink d) κ).region B' ∧ ∃ K, IsElectricCommutator ev a B' O K ∧
      C = K + ∑ q ∈ plaquettesAt B', (hb.magneticOperator β (plaquetteSteps q) * O -
        O * hb.magneticOperator β (plaquetteSteps q)) := by
  obtain ⟨B, hO, K, hK, rfl⟩ := h
  refine ⟨B, fun B' hB ↦ ⟨(configNet _ κ).mono hB hO, K, hK.mono hO hB, ?_⟩⟩
  congr 1
  refine Finset.sum_subset (fun q hq ↦ ?_) fun q hq hq' ↦ ?_
  · obtain ⟨h1, s, hs, hsB⟩ := mem_plaquettesAt.1 hq
    exact mem_plaquettesAt.2 ⟨h1, s, hs, hB hsB⟩
  · rw [sub_eq_zero]
    exact ((configNet _ κ).commute_of_disjoint (disjoint_links (mem_plaquettesAt.1 hq).1 hq')
      (hb.magneticOperator_mem (fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) β) hO).eq

theorem mem_region_linksNear {B : Finset (IntLink d)} {K} (hO : O ∈ (configNet _ κ).region B)
    (hK : IsElectricCommutator ev a B O K) :
    K + ∑ q ∈ plaquettesAt B, (hb.magneticOperator β (plaquetteSteps q) * O -
      O * hb.magneticOperator β (plaquetteSteps q)) ∈
      (configNet (IntLink d) κ).region (linksNear B) := by
  have hO' := (configNet _ κ).mono (subset_linksNear B) hO
  refine Subalgebra.add_mem _ ((configNet _ κ).mono (subset_linksNear B) (hK.mem_region hO))
    (Subalgebra.sum_mem _ fun q hq ↦ ?_)
  have h1 := hb.magneticOperator_mem (fun t ht ↦ mem_linksNear hq ht) β
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 hO') (Subalgebra.mul_mem _ hO' h1)

/-- `O` is an operator on finitely many links. -/
theorem left_mem (h : hb.IsLocalCommutator a β O C) :
    O ∈ (configNet (IntLink d) κ).quasiLocal :=
  LocalNet.region_le_quasiLocal _ _ h.choose_spec.1

/-- `C` is an operator on finitely many links. -/
theorem right_mem (h : hb.IsLocalCommutator a β O C) :
    C ∈ (configNet (IntLink d) κ).quasiLocal := by
  obtain ⟨B, hO, K, hK, rfl⟩ := h
  exact LocalNet.region_le_quasiLocal _ _ (mem_region_linksNear hO hK)

/-- **The commutator is determined by the operator.** -/
theorem unique (h : hb.IsLocalCommutator a β O C) (h' : hb.IsLocalCommutator a β O C') :
    C = C' := by
  classical
  obtain ⟨B, hB⟩ := h.exists_of_subset
  obtain ⟨B', hB'⟩ := h'.exists_of_subset
  obtain ⟨-, K, hK, rfl⟩ := hB (B ∪ B') Finset.subset_union_left
  obtain ⟨-, K', hK', rfl⟩ := hB' _ (Finset.subset_union_right (s₁ := B))
  congr 1
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [hK, hK']

theorem add (h : hb.IsLocalCommutator a β O C) (h' : hb.IsLocalCommutator a β O' C') :
    hb.IsLocalCommutator a β (O + O') (C + C') := by
  classical
  obtain ⟨B, hB⟩ := h.exists_of_subset
  obtain ⟨B', hB'⟩ := h'.exists_of_subset
  obtain ⟨hO, K, hK, rfl⟩ := hB (B ∪ B') Finset.subset_union_left
  obtain ⟨hO', K', hK', rfl⟩ := hB' _ (Finset.subset_union_right (s₁ := B))
  refine ⟨B ∪ B', Subalgebra.add_mem _ hO hO', K + K', fun x y ↦ ?_, ?_⟩
  · rw [_root_.add_apply, _root_.add_apply, lp.coeFn_add, lp.coeFn_add, Pi.add_apply,
      Pi.add_apply, hK, hK', mul_add]
  · rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_add, add_mul]; abel

theorem smul (h : hb.IsLocalCommutator a β O C) (r : ℂ) :
    hb.IsLocalCommutator a β (r • O) (r • C) := by
  obtain ⟨B, hO, K, hK, rfl⟩ := h
  refine ⟨B, Subalgebra.smul_mem _ hO r, r • K, fun x y ↦ ?_, ?_⟩
  · rw [_root_.smul_apply, _root_.smul_apply, lp.coeFn_smul, lp.coeFn_smul,
      Pi.smul_apply, Pi.smul_apply, hK, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · rw [smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_sub, mul_smul_comm, smul_mul_assoc]

end IsLinkBasis.IsLocalCommutator

/-- **The operators between states of bounded electric energy are in the domain** of the commutator:
operators on the links in `B` whose matrix elements vanish unless the links of `B` are in one of
finitely many states. -/
theorem IsLinkBasis.exists_isLocalCommutator (a : ℝ) (β : ℂ) {B : Finset (IntLink d)}
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region B) (s : Finset κ)
    (hs : ∀ x y, O (ketL2 y) x ≠ 0 → ∀ t ∈ B, x t ∈ s ∧ y t ∈ s) :
    ∃ C, hb.IsLocalCommutator a β O C := by
  classical
  let g : (IntLink d → κ) → ℂ := fun x ↦ ((a * ∑ t ∈ B, if x t ∈ s then ev (x t) else 0 : ℝ) : ℂ)
  have hg : ∀ x, ‖g x‖ ≤ |a| * ∑ _t ∈ B, ∑ k ∈ s, |ev k| := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ ?_)) (abs_nonneg a)
    split_ifs with h
    · exact Finset.single_le_sum (f := fun k ↦ |ev k|) (fun k _ ↦ abs_nonneg _) h
    · rw [abs_zero]
      exact Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  refine ⟨_, B, hO, diagonalL2 g * O - O * diagonalL2 g, fun x y ↦ ?_, rfl⟩
  have h1 : diagonalL2 g (ketL2 y) = g y • ketL2 y := by
    ext z
    rw [diagonalL2_apply hg, lp.coeFn_smul, Pi.smul_apply, ketL2_apply]
    by_cases hz : z = y
    · rw [hz, smul_eq_mul]
    · rw [ite_eq_right hz, mul_zero, smul_zero]
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h1, map_smul,
    diagonalL2_apply hg, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← sub_mul]
  by_cases h0 : O (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 1
    rw [← Complex.ofReal_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [ite_eq_left (hs x y h0 t ht).1, ite_eq_left (hs x y h0 t ht).2]

/-! ### The commutator in a finite lattice -/

section Finite

variable {V E P : Type*} [DecidableEq E] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d} {u : Fin d → ℤ} {L : ℕ}
  {B : Finset (IntLink d)}

/-- The links of the interior of the box are links of the lattice. -/
theorem mem_range_of_inBox (h : AgreesOnBox plaq η u L) {t : IntLink d} (ht : InBox u L 1 t.1) :
    t ∈ Set.range η :=
  h.link t.1 t.2 (ht.mono zero_le_one) (by simpa using (ht t.2).2)

/-- The plaquettes at links of the interior are plaquettes of the lattice. -/
theorem exists_steps_eq_of_mem_plaquettesAt (h : AgreesOnBox plaq η u L)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) {q : (Fin d → ℤ) × Fin d × Fin d} (hq : q ∈ plaquettesAt B) :
    ∃ p, (plaq p).2.steps.map (Prod.map η id) = plaquetteSteps q := by
  obtain ⟨hμν, s, hs, hsB⟩ := mem_plaquettesAt.1 hq
  have hbox : ∀ s' ∈ plaquetteSteps q, InBox u L 0 s'.1.1 := fun s' hs' ↦
    InBox.of_abs_sub_le (hB _ hsB) fun i ↦ abs_sub_le_of_mem_intPlaquetteSteps hs hs' i
  have h1 := hbox ((q.1, q.2.1), false) (by simp [plaquetteSteps, intPlaquetteSteps])
  have h2 := hbox ((q.1 + Pi.single q.2.1 1, q.2.2), false)
    (by simp [plaquetteSteps, intPlaquetteSteps]) q.2.1
  have h3 := hbox ((q.1 + Pi.single q.2.2 1, q.2.1), true)
    (by simp [plaquetteSteps, intPlaquetteSteps]) q.2.2
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_zero, add_zero] at h2 h3
  exact h.plaquette _ _ _ hμν h1 h2.2 h3.2

/-- **The plaquettes at links of the interior**, in `ℤ^d` and in the lattice. -/
theorem sum_plaquettesAt [Fintype P] {A : Type*} [AddCommMonoid A] (h : AgreesOnBox plaq η u L)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) (f : List (IntLink d × Bool) → A)
    (hf : ∀ p, (∀ s ∈ (plaq p).2.steps, η s.1 ∉ B) →
      f ((plaq p).2.steps.map (Prod.map η id)) = 0) :
    ∑ q ∈ plaquettesAt B, f (plaquetteSteps q) =
      ∑ p, f ((plaq p).2.steps.map (Prod.map η id)) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ ∃ s ∈ (plaq p).2.steps, η s.1 ∈ B) fun p _ hp ↦ by
    by_contra hne
    push Not at hne
    exact hp (hf p hne)]
  have key := fun q (hq : q ∈ plaquettesAt B) ↦ exists_steps_eq_of_mem_plaquettesAt h hB hq
  refine Finset.sum_bij (fun q hq ↦ (key q hq).choose) (fun q hq ↦ ?_) (fun q hq q' hq' he ↦ ?_)
    (fun p hp ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨-, s, hs, hsB⟩ := mem_plaquettesAt.1 hq
    rw [← (key q hq).choose_spec] at hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, s', hs', hsB⟩
  · have h1 := (key q hq).choose_spec
    rw [he, (key q' hq').choose_spec] at h1
    obtain ⟨h2, h3, h4⟩ := intPlaquetteSteps_injective h1
    exact Prod.ext h2.symm (Prod.ext h3.symm h4.symm)
  · obtain ⟨-, s, hs, hsB⟩ := Finset.mem_filter.1 hp
    have hse : s.1 ∈ (plaq p).2.links := by
      rw [Lattice.Path.mem_links_iff, Lattice.Path.linkList]
      exact List.mem_map_of_mem hs
    obtain ⟨y, μ, ν, hμν, -, -, -, hst⟩ := h.interior p s.1 hse (hB _ hsB)
    have hq : (y, μ, ν) ∈ plaquettesAt B := mem_plaquettesAt.2 ⟨hμν, Prod.map η id s,
      by
        change _ ∈ intPlaquetteSteps y μ ν
        rw [← hst]
        exact List.mem_map_of_mem hs, hsB⟩
    refine ⟨_, hq, h.injective _ _ ?_⟩
    have hinj : Function.Injective (Prod.map η (id : Bool → Bool)) :=
      η.injective.prodMap Function.injective_id
    exact hinj.list_map ((key _ hq).choose_spec.trans hst.symm)
  · rw [(key q hq).choose_spec]

variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype P]

omit [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E] in
theorem latticeOperator_apply {𝔼 : Type*} {η : E ↪ 𝔼} (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (f : ℓ²((V → Unit) × (E → κ), ℂ)) (j : (V → Unit) × (E → κ)) :
    latticeOperator o V η X f j = X (embedL2 (placeLinks o V η) f) (placeLinks o V η j) := by
  rw [latticeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inner_embedL2_ketL2, LinearIsometry.coe_toContinuousLinearMap]

omit [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E] in
/-- **Operators on links of the lattice preserve the states of the lattice.** -/
theorem embedL2_latticeOperator {𝔼 : Type*} {η : E ↪ 𝔼} {B : Finset 𝔼}
    (hB : ∀ t ∈ B, t ∈ Set.range η) {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : X ∈ (configNet 𝔼 κ).region B) (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    embedL2 (placeLinks o V η) (latticeOperator o V η X f) = X (embedL2 (placeLinks o V η) f) := by
  have key : (embedL2 (placeLinks o V η)).toContinuousLinearMap ∘L latticeOperator o V η X =
      X ∘L (embedL2 (placeLinks o V η)).toContinuousLinearMap := by
    refine ext_ketL2 fun k ↦ ?_
    change embedL2 (placeLinks o V η) (latticeOperator o V η X (ketL2 k)) =
      X (embedL2 (placeLinks o V η) (ketL2 k))
    rw [embedL2_ketL2]
    ext z
    by_cases hz : ∃ j, placeLinks o V η j = z
    · obtain ⟨j, rfl⟩ := hz
      rw [embedL2_apply_map, latticeOperator_apply, embedL2_ketL2]
    · rw [embedL2_apply_of_notMem _ _ fun j hj ↦ hz ⟨j, hj⟩]
      refine ((mem_configNet_region_iff.1 hX).1 _ _ ?_).symm
      by_contra hne
      push Not at hne
      refine hz ⟨(fun _ ↦ (), fun e ↦ z (η e)), funext fun t ↦ ?_⟩
      by_cases ht : t ∈ Set.range η
      · obtain ⟨e, rfl⟩ := ht
        exact extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η _ e
      · rw [hne t fun h ↦ ht (hB t h)]
        exact (extend_of_notMem (X := fun _ ↦ κ) (fun _ ↦ o) η _ fun e he ↦ ht ⟨e, he⟩).trans
          (extend_of_notMem (X := fun _ ↦ κ) (fun _ ↦ o) η _ fun e he ↦ ht ⟨e, he⟩).symm
  exact DFunLike.congr_fun key f

omit [Fintype P] in
/-- The matrix elements of the Hamiltonian in terms of the operators on `ℓ²(𝔼 → κ)`. -/
private theorem inner_loopTerm {β : P → ℂ} (p : P) (j : (V → Unit) × (E → κ))
    (hsymm : ∀ x y, basisInner (pureBasis b V E) (loopTerm (noMatter V D) β plaq p x) y =
      basisInner (pureBasis b V E) x (loopTerm (noMatter V D) β plaq p y))
    (g : ℓ²((V → Unit) × (E → κ), ℂ)) :
    ⟪toL2 (pureBasis b V E) (loopTerm (noMatter V D) β plaq p (pureBasis b V E j)), g⟫_ℂ =
      hb.magneticOperator (β p) ((plaq p).2.steps.map (Prod.map η id))
        (embedL2 (placeLinks o V η) g) (placeLinks o V η j) := by
  simp only [← latticeOperator_apply (o := o) (η := η)]
  rw [← inner_ketL2]
  refine (denseRange_toL2 (pureBasis b V E)).induction_on (p := fun g ↦
    ⟪toL2 (pureBasis b V E) (loopTerm (noMatter V D) β plaq p (pureBasis b V E j)), g⟫_ℂ =
      ⟪ketL2 j, latticeOperator o V η (hb.magneticOperator (β p)
        ((plaq p).2.steps.map (Prod.map η id))) g⟫_ℂ) g
    (isClosed_eq (by fun_prop) (by fun_prop)) fun y ↦ ?_
  rw [inner_toL2, hsymm, ← inner_toL2, toL2_basis_eq_ketL2, inner_ketL2, inner_ketL2,
    latticeOperator_apply]
  exact ((congrArg (fun f : ConfigL2 (IntLink d) κ ↦ f (placeLinks o V η j))
    (hb.magneticOperator_stateEmb plaq β p y)).trans (embedL2_apply_map _ _ _)).symm

/-- **The commutator in a finite lattice.** On a finite lattice that agrees with `ℤ^d` on a box,
with arbitrary boundary conditions, the commutator of the Hamiltonian of the lattice with an
operator on links of the interior of the box is the commutator in `ℤ^d`. -/
theorem IsLinkBasis.isBoundedCommutator_latticeOperator {μ : Measure G} [IsProbabilityMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (h : AgreesOnBox plaq η u L)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) {a : ℝ} {β : ℂ}
    {O K : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region B) (hK : IsElectricCommutator ev a B O K) :
    IsBoundedCommutator (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β)
      (latticeOperator o V η O) (latticeOperator o V η (K + ∑ q ∈ plaquettesAt B,
        (hb.magneticOperator β (plaquetteSteps q) * O -
          O * hb.magneticOperator β (plaquetteSteps q)))) := by
  classical
  have hH := isDiagonalAddTerms_couplingHamiltonian (noMatterBasis V) μ hD hU (noMatter V D)
    (fun _ ↦ β) plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  have hBη : ∀ t ∈ B, t ∈ Set.range η := fun t ht ↦ mem_range_of_inBox h (hB t ht)
  refine isBoundedCommutator_of_basis fun j k ↦ ?_
  set J := embedL2 (placeLinks o V η) with hJ
  set W : P → ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ := fun p ↦
    hb.magneticOperator β ((plaq p).2.steps.map (Prod.map η id)) with hWdef
  set x := placeLinks o V η j with hx
  set y := placeLinks o V η k with hy
  have hJk : J (ketL2 k) = ketL2 y := embedL2_ketL2 _ _
  -- the terms of the plaquettes
  have hsum := sum_plaquettesAt h hB (fun l ↦ hb.magneticOperator β l * O -
    O * hb.magneticOperator β l) fun p hp ↦ by
      rw [sub_eq_zero]
      refine ((configNet _ κ).commute_of_disjoint
        (D := (((plaq p).2.steps.map (Prod.map η id)).map Prod.fst).toFinset)
        (Finset.disjoint_left.2 fun t ht htB ↦ ?_)
        (hb.magneticOperator_mem (fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) β) hO).eq
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      exact hp s' hs' htB
  have h1 : ⟪toL2 (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq (fun _ ↦ β)
      (pureBasis b V E j)), latticeOperator o V η O (ketL2 k)⟫_ℂ =
      ((∑ e, a * ev (j.2 e) : ℝ) : ℂ) * O (ketL2 y) x + ∑ p, (W p * O) (ketL2 y) x := by
    rw [hH.apply_basis, map_add, map_sum, map_smul, inner_add_left, inner_smul_left, sum_inner,
      toL2_basis_eq_ketL2, inner_ketL2, latticeOperator_apply, embedL2_ketL2, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_loopTerm hb p j (hH.symm p), embedL2_latticeOperator hBη hO, embedL2_ketL2]
    rfl
  have h2 : latticeOperator o V η O (toL2 (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq
      (fun _ ↦ β) (pureBasis b V E k))) j =
      ((∑ e, a * ev (k.2 e) : ℝ) : ℂ) * O (ketL2 y) x + ∑ p, (O * W p) (ketL2 y) x := by
    have h3 : ∀ p, J (toL2 (pureBasis b V E) (loopTerm (noMatter V D) (fun _ ↦ β) plaq p
        (pureBasis b V E k))) = W p (ketL2 y) := fun p ↦ by
      rw [← stateEmb_pureBasis (b := b) (o := o) (η := η) k]
      exact (hb.magneticOperator_stateEmb plaq (fun _ ↦ β) p _).symm
    rw [hH.apply_basis, latticeOperator_apply, map_add, map_sum, map_smul, map_add, map_sum,
      map_smul, map_add, map_sum, map_smul, toL2_basis_eq_ketL2, ← hJ, hJk]
    simp only [h3]
    rw [← inner_ketL2, inner_add_right, inner_smul_right, inner_sum, inner_ketL2]
    simp only [inner_ketL2]
    rfl
  have h4 : ((a * ∑ t ∈ B, (ev (x t) - ev (y t)) : ℝ) : ℂ) * O (ketL2 y) x =
      (((∑ e, a * ev (j.2 e) : ℝ) : ℂ) - ((∑ e, a * ev (k.2 e) : ℝ) : ℂ)) * O (ketL2 y) x := by
    by_cases hxy : ∃ t ∉ B, x t ≠ y t
    · rw [(mem_configNet_region_iff.1 hO).1 x y hxy, mul_zero, mul_zero]
    · push Not at hxy
      congr 1
      rw [← Complex.ofReal_sub, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 2
      have h5 : B ⊆ Finset.univ.map η := fun t ht ↦ by
        obtain ⟨e, rfl⟩ := hBη t ht
        exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
      rw [Finset.sum_subset h5 fun t _ ht ↦ by rw [hxy t ht, sub_self], Finset.sum_map]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hx, hy, show placeLinks o V η j (η e) = j.2 e from
        extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η j.2 e,
        show placeLinks o V η k (η e) = k.2 e from
        extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η k.2 e]
  rw [h1, h2, latticeOperator_apply, embedL2_ketL2, hsum, _root_.add_apply, lp.coeFn_add,
    Pi.add_apply, hK, h4, _root_.sum_apply, ← inner_ketL2 _ (∑ p, _), inner_sum]
  simp only [inner_ketL2, sub_apply, lp.coeFn_sub, Pi.sub_apply, Finset.sum_sub_distrib]
  change _ + (∑ p, (W p * O) (ketL2 y) x - ∑ p, (O * W p) (ketL2 y) x) = _
  ring

end Finite


end YangMills

end LGT

end
