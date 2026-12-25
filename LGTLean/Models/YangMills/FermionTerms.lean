/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionCut
import LGTLean.Models.YangMills.FermionLocality

/-!
# The Hamiltonian of a lattice gauge theory with fermions on a finite lattice

The Wilson loops of the plaquettes and the hopping terms `ψ†_x U_e ψ_y` of the links, on any finite
lattice, with canonical fermions at the vertices and the Jordan–Wigner strings of an order `r` of
the vertices (`LGT.YangMills.MatterSites.fermionTerm`), as bounded operators

`β_p tr U_p + h.c.`, `t_e ψ†_x U_e ψ_y + h.c.`

on the square-summable functions of the configurations of the links and vertices
(`LGT.YangMills.MatterSites.fermionCoupling`). For a representation by `N × N` unitary matrices,
plaquettes with four different links and couplings of at most `B`, every term

* is self-adjoint of norm at most `2 N² B`
  (`LGT.YangMills.MatterSites.IsFermionMatter.norm_fermionCoupling_le`);
* is local on its links and vertices for the exchange factor of the fermions
  (`LGT.YangMills.MatterSites.IsFermionMatter.isLocalFor`);
* has norm at most `4 · 2 N² B` in the trace norm of the blocks for every cut
  (`LGT.YangMills.MatterSites.IsFermionMatter.isCutBounded`);
* commutes with the gauge transformations and with the signs of the idle factors;
* for two orders of the vertices is conjugate by the sign of the reordering.

The conditions on the fermions (`LGT.YangMills.MatterSites.IsFermionMatter`) do not include an
element of the gauge group that acts as their parity: `SU(N)` with odd `N` is covered.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The terms -/

section Defs

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **The Wilson loops of the plaquettes and the hopping terms `ψ†_x U_e ψ_y` of the links**, with
the Jordan–Wigner strings `τ` in the order `r` of the vertices. -/
def fermionTerm : P ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (plaq p).2)
    fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _))

/-- The adjoints of the terms: the loops and the hopping terms in the opposite direction. -/
def fermionTermAdjoint : P ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (plaq p).2.reverse)
    fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))

/-- **The plaquettes and the hopping terms** as bounded operators, `β_p tr U_p + h.c.` and
`t_e ψ†_x U_e ψ_y + h.c.` -/
def fermionCoupling [Fintype E] (β : P → ℂ) (t : E → ℂ) (p : P ⊕ E) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  hermitianTerm (Sum.elim β t p) (fermionTerm b bm Λ matter τ r plaq p)
    (fermionTermAdjoint b bm Λ matter τ r plaq p)

variable {Λ}

omit [Fintype V] in
/-- The links and vertices of a term: the links of a plaquette, and a link and its two ends for a
hopping term. -/
def fermionSites (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (plaq p).2.links.map Function.Embedding.inl) (hopSites Λ)

omit [Fintype V] in
theorem card_fermionSites_le {plaq : P → Σ x : V, Λ.Path x x}
    (h4 : ∀ p, (plaq p).2.links.card = 4) (p : P ⊕ E) : (fermionSites plaq p).card ≤ 4 := by
  rcases p with p | e
  · exact ((Finset.card_map _).trans (h4 p)).le
  · exact (Finset.card_le_three).trans (by norm_num)

/-- **Canonical fermions at the vertices**, unitary for the basis `bm`: the operators satisfy the
canonical anticommutation relations, `τ_v` is their parity, diagonal in the basis with the
eigenvalues `t_v`, and the gauge group acts by unitary operators. There is no condition on the
gauge group. -/
structure IsFermionMatter (t : V → m → ℂ) : Prop where
  /-- The string elements are fermion parities. -/
  string : ∀ v, (matter v).IsJWString (τ v)
  /-- The canonical anticommutation relations. -/
  car : ∀ v, (matter v).IsCAR
  /-- The parities are self-adjoint. -/
  isAdjoint_string : ∀ v, IsAdjoint bm (τ v) (τ v)
  /-- The parities are diagonal. -/
  string_apply : ∀ v μ, τ v (bm μ) = t v μ • bm μ
  /-- The matter is unitary. -/
  unitary : ∀ v, IsUnitaryMatter bm (matter v)

end Defs

/-! ### The properties of the terms -/

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [DecidableEq κ] [DecidableEq m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {B : ℝ}
  (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (r : V ↪ ℕ)

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

include h

omit [DecidableEq κ] [DecidableEq m] [DecidableEq V] [Fintype V] in
theorem mul_self (v : V) : τ v * τ v = 1 :=
  (h.string v).mul_self

include hU

omit [DecidableEq κ] [DecidableEq m] [Fintype V] [Fintype E] in
theorem isUnitary : (𝐒).IsUnitary τ 𝐁 where
  link_adjoint e i j := isAdjoint_linkAlg e (hU.isAdjoint i j)
  link_invertible _ := gaugeLink_isInvertible D
  link_transpose e := by
    obtain ⟨h1, h2⟩ := transpose_linkU_mul D
    constructor
    · have h3 := congrArg (linkAlg V b bm e).mapMatrix h1
      rwa [map_mul, map_one] at h3
    · have h3 := congrArg (linkAlg V b bm e).mapMatrix h2
      rwa [map_mul, map_one] at h3
  matter_adjoint v a := isAdjoint_matterAlg v ((h.unitary v).annihilation a).isAdjoint
  string_adjoint v := isAdjoint_matterAlg v (h.isAdjoint_string v)
  string := h.string
  car := h.car

omit [DecidableEq κ] [DecidableEq m] [Fintype E] in
/-- The terms have norm at most the size of the matrices. -/
theorem isL2Bounded_fermionTerm (p : P ⊕ E) :
    IsL2Bounded 𝐁 (fermionTerm b bm Λ matter τ r plaq p) (Fintype.card n) ∧
      IsL2Bounded 𝐁 (fermionTermAdjoint b bm Λ matter τ r plaq p) (Fintype.card n) ∧
      IsAdjoint 𝐁 (fermionTerm b bm Λ matter τ r plaq p)
        (fermionTermAdjoint b bm Λ matter τ r plaq p) := by
  let _ := rankOrder r
  have hS := h.isUnitary (Λ := Λ) hU
  rcases p with p | e
  · exact ⟨hS.isL2Bounded_wilsonLoop _, hS.isL2Bounded_wilsonLoop _, hS.isAdjoint_wilsonLoop _⟩
  · refine ⟨hS.isL2Bounded_fermionHopping _, hS.isL2Bounded_fermionHopping _, ?_⟩
    exact hS.isAdjoint_fermionHopping (.forward e (.nil _))

omit [DecidableEq κ] [DecidableEq m] [Fintype E] in
theorem isL2Bounded_smul_add (z : ℂ) (p : P ⊕ E) :
    IsL2Bounded 𝐁 (z • fermionTerm b bm Λ matter τ r plaq p +
      star z • fermionTermAdjoint b bm Λ matter τ r plaq p) (2 * ‖z‖ * Fintype.card n) := by
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hU r p
  exact ((h1.smul z).add (h2.smul (star z))).mono (by rw [norm_star]; linarith)

omit [DecidableEq κ] [DecidableEq m] in
theorem isSelfAdjoint (p : P ⊕ E) :
    IsSelfAdjoint (fermionCoupling b bm Λ matter τ r plaq β t p) := by
  have h1 := (h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hU r p).2.2
  have h2 := (h1.smul (Sum.elim β t p)).add (h1.symm.smul (star (Sum.elim β t p)))
  rw [star_star, add_comm (star (Sum.elim β t p) • fermionTermAdjoint b bm Λ matter τ r plaq p)]
    at h2
  exact adjoint_extendL2 (by positivity) (h.isL2Bounded_smul_add hU r _ p) h2

omit [DecidableEq κ] [DecidableEq m] h hU in
theorem norm_coupling_le (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (p : P ⊕ E) :
    ‖(Sum.elim β t p : ℂ)‖ ≤ B := by
  rcases p with p | e
  exacts [hβ p, ht e]

omit [DecidableEq κ] [DecidableEq m] in
theorem norm_fermionCoupling_le [Nonempty n] (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B)
    (p : P ⊕ E) : ‖fermionCoupling b bm Λ matter τ r plaq β t p‖ ≤
      2 * (Fintype.card n : ℝ) ^ 2 * B := by
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hB := norm_coupling_le hβ ht p
  refine (norm_extendL2_le (by positivity) (h.isL2Bounded_smul_add hU r _ p)).trans ?_
  calc 2 * ‖(Sum.elim β t p : ℂ)‖ * Fintype.card n ≤ 2 * B * (Fintype.card n : ℝ) ^ 2 := by
        have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
        gcongr
        exact le_self_pow₀ hN1 two_ne_zero
    _ = _ := by ring

/-- **The terms are local for the exchange factor of the fermions** in the order `r`. -/
theorem isLocalFor (o : κ) (μ₀ : m) :
    letI := rankOrder r
    IsLocalFor (exchange q o μ₀)
      (parity (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀)) (fermionSites plaq)
      (fermionCoupling b bm Λ matter τ r plaq β t) := by
  let _ := rankOrder r
  refine isLocalFor_extendL2 (Λ := Λ) (matter := matter) (b := b) h.string_apply h.mul_self
    (fun p ↦ ⟨_, h.isL2Bounded_smul_add hU r _ p⟩) (fun p ↦ ?_) fun p ↦ ?_
  · refine add_mem (Subalgebra.smul_mem _ ?_ _) (Subalgebra.smul_mem _ ?_ _)
    · rcases p with p | e
      · exact wilsonLoop_mem_localAlgebra _ fun e he ↦ Finset.mem_map_of_mem _ he
      · refine fermionHopping_mem_localAlgebra h.string_apply h.mul_self h.string _ ?_ ?_
          fun e' he' ↦ ?_
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rcases p with p | e
      · exact wilsonLoop_mem_localAlgebra _ fun e he ↦ Finset.mem_map_of_mem _
          (by rwa [Lattice.Path.links_reverse] at he)
      · refine fermionHopping_mem_localAlgebra h.string_apply h.mul_self h.string _ ?_ ?_
          fun e' he' ↦ ?_
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_insert_self _ _
        · obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · refine ((Commute.smul_right ?_ _).add_right (Commute.smul_right ?_ _))
    · rcases p with p | e
      · exact MatterSites.commute_jwStringOn_wilsonLoop _
      · exact MatterSites.commute_jwStringOn_fermionHopping h.string _
    · rcases p with p | e
      · exact MatterSites.commute_jwStringOn_wilsonLoop _
      · exact MatterSites.commute_jwStringOn_fermionHopping h.string _

/-- **The terms in the trace norm across a cut**: the norm is at most `4 · 2 N² B`, whatever the cut
and the order of the vertices. -/
theorem isCutBounded [Nonempty n] (hp : ∀ p, (plaq p).2.linkList.Nodup)
    (h4 : ∀ p, (plaq p).2.links.card = 4) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B)
    (A : Finset (E ⊕ V)) (o : κ × m) (p : P ⊕ E) :
    IsCutBounded A o (fermionCoupling b bm Λ matter τ r plaq β t p)
      (√2 ^ 4 * (2 * (Fintype.card n : ℝ) ^ 2 * B)) := by
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hU r p
  have h3 : IsCutBounded A o (extendL2 𝐁 (fermionTerm b bm Λ matter τ r plaq p))
      (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) ∧
        IsCutBounded A o (extendL2 𝐁 (fermionTermAdjoint b bm Λ matter τ r plaq p))
          (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) := by
    rcases p with p | e
    · refine ⟨isCutBounded_wilsonLoop hU _ (hp p) (h4 p), isCutBounded_wilsonLoop hU _ ?_ ?_⟩
      · refine Lattice.Path.nodup_linkList_of_card ?_
        have h5 := List.toFinset_card_of_nodup (hp p)
        rw [← Lattice.Path.links_eq_toFinset_linkList, Lattice.Path.length_linkList] at h5
        rw [Lattice.Path.links_reverse, Lattice.Path.length_reverse, h5]
      · rw [Lattice.Path.links_reverse, h4]
    · exact isCutBounded_fermionHopping h.string_apply h.mul_self h.isAdjoint_string hU h.unitary
        r e
  have h5 : fermionCoupling b bm Λ matter τ r plaq β t p =
      (Sum.elim β t p : ℂ) • extendL2 𝐁 (fermionTerm b bm Λ matter τ r plaq p) +
        star (Sum.elim β t p : ℂ) • extendL2 𝐁 (fermionTermAdjoint b bm Λ matter τ r plaq p) := by
    rw [fermionCoupling, hermitianTerm, extendL2_add (h1.smul _) (h2.smul _), extendL2_smul h1,
      extendL2_smul h2]
  rw [h5]
  have hB := norm_coupling_le hβ ht p
  refine ((h3.1.smul _).add (h3.2.smul _)).mono ?_
  rw [norm_star]
  have h6 : 0 ≤ √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 := by positivity
  calc _ = 2 * (‖(Sum.elim β t p : ℂ)‖ * (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2)) := by ring
    _ ≤ 2 * (B * (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

/-! ### The symmetries -/

omit [DecidableEq κ] [DecidableEq m] in
/-- An operator that commutes with the terms and their adjoints and extends to a contraction. -/
theorem commute_fermionCoupling {W : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hW : IsL2Bounded 𝐁 W 1) (p : P ⊕ E)
    (h1 : Commute W (fermionTerm b bm Λ matter τ r plaq p))
    (h2 : Commute W (fermionTermAdjoint b bm Λ matter τ r plaq p)) :
    Commute (extendL2 𝐁 W) (fermionCoupling b bm Λ matter τ r plaq β t p) := by
  have h3 := h.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hU r (Sum.elim β t p) p
  have h4 := (h1.smul_right (Sum.elim β t p)).add_right (h2.smul_right (star (Sum.elim β t p)))
  rw [Commute, SemiconjBy, fermionCoupling, hermitianTerm, ← extendL2_mul zero_le_one hW h3, h4.eq,
    extendL2_mul (by positivity) h3 hW]

omit [DecidableEq κ] [DecidableEq m] in
/-- **The terms are gauge invariant.** -/
theorem commute_gaugeL2 (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (g : V → G) (p : P ⊕ E) :
    Commute (gaugeL2 b bm Λ matter g) (fermionCoupling b bm Λ matter τ r plaq β t p) := by
  let _ := rankOrder r
  have h1 : ∀ v, τ v ∈ ((𝐒).matter v).invariants := fun v ↦ (h.string v).mem_invariants
  refine h.commute_fermionCoupling hU r (isL2Bounded_gauge hl hr h.unitary g) p ?_ ?_ <;>
    refine commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ?_
  · rcases p with p | e
    · exact GaugeSystem.conj_gauge_wilsonLoop _ g _
    · exact GaugeSystem.conj_gauge_fermionHopping _ h1 g _
  · rcases p with p | e
    · exact GaugeSystem.conj_gauge_wilsonLoop _ g _
    · exact GaugeSystem.conj_gauge_fermionHopping _ h1 g _

omit [DecidableEq κ] [DecidableEq m] in
/-- **The terms commute with the signs of the idle factors.** -/
theorem commute_idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) (p : P ⊕ E) :
    Commute (extendL2 𝐁 (idleSign b bm o μ₀ s))
      (fermionCoupling b bm Λ matter τ r plaq β t p) := by
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
  have hadj := isAdjoint_idleSign (b := b) (bm := bm) (V := V) (E := E) o μ₀ s
  let 𝔖 : Subalgebra ℂ (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s}
  have key : ∀ X ∈ 𝔖, Commute (idleSign b bm o μ₀ s) X := fun X hX ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 hX _ rfl
  have hl : ∀ e A, linkAlg V b bm e A ∈ 𝔖 := fun e A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h1 e A).eq)
  have hm : ∀ v A, matterAlg E b bm v A ∈ 𝔖 := fun v A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h2 v A).eq)
  have hs : ∀ I, (𝐒).jwStringOn τ I ∈ 𝔖 := fun I ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by
      rintro _ rfl
      exact (Finset.noncommProd_commute _ _ _ _ fun v _ ↦ h2 v _ :
        Commute (idleSign b bm o μ₀ s) ((𝐒).jwStringOn τ I)).eq)
  have hhop : ∀ {x y : V} (p : Λ.Path x y), (𝐒).fermionHopping τ p ∈ 𝔖 := fun p ↦
    sum_mem fun _ _ ↦ mul_mem (mul_mem (hs _) (hm _ _)) (sum_mem fun _ _ ↦
      mul_mem (wilsonLine_mem hl p _ _) (mul_mem (hs _) (hm _ _)))
  have hloop : ∀ {x : V} (p : Λ.Path x x), (𝐒).wilsonLoop p ∈ 𝔖 := fun p ↦
    sum_mem fun _ _ ↦ wilsonLine_mem hl p _ _
  refine h.commute_fermionCoupling hU r
    (isL2Bounded_of_mem_isometrySubmonoid (hadj.1.mem_isometrySubmonoid hadj.2)) p ?_ ?_
  · rcases p with p | e
    exacts [key _ (hloop _), key _ (hhop _)]
  · rcases p with p | e
    exacts [key _ (hloop _), key _ (hhop _)]

omit [DecidableEq κ] [DecidableEq m] in
/-- **The terms in two orders of the vertices** are conjugate by the sign of the reordering. -/
theorem fermionCoupling_reorderL2 (r' : V ↪ ℕ) (p : P ⊕ E) :
    fermionCoupling b bm Λ matter τ r' plaq β t p * reorderL2 b bm Λ matter τ r r' =
      reorderL2 b bm Λ matter τ r r' * fermionCoupling b bm Λ matter τ r plaq β t p := by
  have hR2 := (𝐒).reorderSign_mul_self h.mul_self r r'
  have hloop : ∀ {x} (p : Λ.Path x x), (𝐒).reorderSign τ r r' * (𝐒).wilsonLoop p *
      (𝐒).reorderSign τ r r' = (𝐒).wilsonLoop p := fun p ↦ by
    have h1 : Commute ((𝐒).reorderSign τ r r') ((𝐒).wilsonLoop p) :=
      Commute.sum_right _ _ _ fun i _ ↦ (𝐒).commute_reorderSign_wilsonLine r r' p i i
    rw [h1.eq, mul_assoc, hR2, mul_one]
  refine hermitianTerm_reorderL2 h.mul_self h.isAdjoint_string ?_ ?_ (by positivity) _
    (h.isL2Bounded_smul_add hU r (Sum.elim β t p) p)
  · rcases p with p | e
    · exact hloop _
    · exact (𝐒).reorderSign_mul_fermionHopping h.mul_self r r' h.string _
  · rcases p with p | e
    · exact hloop _
    · exact (𝐒).reorderSign_mul_fermionHopping h.mul_self r r' h.string _

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
