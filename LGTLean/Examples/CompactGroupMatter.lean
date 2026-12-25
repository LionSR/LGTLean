/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupAreaLaw
import LGTLean.Models.YangMills.MatterSites
import LGTLean.Net.EntropyZeroRows
import LGTLean.Realization.HardCoreMultiplet

/-!
# The area law for a compact gauge group with massive matter at strong coupling

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`
be the Hamiltonian of a compact matrix group with matter on the square lattice, on the untruncated
link spaces. The matter has finitely many states at a vertex, operators at different vertices
commute (spins, hard-core bosons), and the mass `M_v` is diagonal and gauge invariant with one
lowest state `μ₀`, which is gauge invariant. Let the electric energy of a link have a gap `c > 0`
above the constant functions. Then for

`320 e N B < Δ₀`, `|β_p| ≤ B`, `|t_e| ≤ B`, `Δ₀ ≤ a₀ c ≤ a_e c`, `Δ₀ ≤ M_v(μ)` for `μ ≠ μ₀`,

with `N` the dimension of the representation, **`H` has a ground state with a gap of at least `(4/5)
Δ₀` on all states, it is gauge invariant, and it satisfies the area law**, with constants that do
not depend on the size of the lattice (`LGT.YangMills.IsLinkBasis.exists_groundState_matter`).
**There is no hypothesis on the gap and no penalty for the violation of Gauss' law.** The condition
is one of strong coupling **and** heavy matter. It is sufficient and not sharp.

*The space.* The sites are the links and the vertices, all with the states `κ × m`
(`LGTLean/Models/YangMills/MatterSites.lean`): `κ` for the gauge field and `m` for the matter. The
factor `m` of a link and the factor `κ` of a vertex are idle. They have an energy of their own, `Δ₀`
or `a₀ ev(k)`, that vanishes on one state only. The ground state vanishes on the configurations with
an idle factor in another state, which is part of the theorem. So it is a state of the links and the
matter times a product state of the idle factors, and its entropies are those without the idle
factors (`LGT.YangMills.MatterSites.configEntropy_eq_active`).

*The lattice.* `Link L` are the links that begin at the vertices of an `L × L` square, as in
`LGTLean/States/PEPS/StrongCouplingPEPS.lean`, with their ends among `(L + 1) × (L + 1)` vertices.
The vertex in the last corner has no link.

*Proof.* The Hamiltonian is a weak perturbation of a product state
(`LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling_symm`), and a planar Hamiltonian
whose terms are sums of few products (`LGT.LocalCutoff.exists_configEntropy_le`).

*An example*: hard-core bosons in the representation of the gauge group, with a mass
(`LGT.YangMills.MatterSites.isMassive_hardCore`).

*Other terms.* The gap and the area law are proved for any terms that act on few sites close to
each other (`LGT.YangMills.IsLinkBasis.exists_groundState_closeTerms`). The theorem above is one
case, and fermions are another (`LGTLean/Examples/CompactGroupFermionAreaLaw.lean`).

**Not covered**: matter without a unique gauge-invariant lowest state at a vertex, and light matter;
see `docs/conjectures/area_law_matter.md`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}

/-- The vertices of the lattice. -/
abbrev Vertex (L : ℕ) : Type := Fin (L + 1) × Fin (L + 1)

/-! ### The Hamiltonian -/

/-- The factor of the electric energy at a site: `a_e` on a link and `a₀` on the idle factor of a
vertex. -/
def electricWeight {E V : Type*} (a : E → ℝ) (a₀ : ℝ) : E ⊕ V → ℝ := Sum.elim a fun _ ↦ a₀

open Classical in
/-- The energy of the matter factor of a site: the mass at a vertex, and `Δ₀` for the states other
than `μ₀` of the idle factor of a link. -/
def matterWeight {E V : Type*} (Δ₀ : ℝ) (μ₀ : m) (M : V → m → ℝ) : E ⊕ V → m → ℝ :=
  Sum.elim (fun _ μ ↦ if μ = μ₀ then 0 else Δ₀) M

/-- **The energies of the sites**, for the links `E` and the vertices `V` of any lattice. -/
def siteWeight {E V : Type*} (ev : κ → ℝ) (a : E → ℝ) (a₀ Δ₀ : ℝ) (μ₀ : m) (M : V → m → ℝ)
    (s : E ⊕ V) (x : κ × m) : ℝ :=
  electricWeight a a₀ s * ev x.1 + matterWeight Δ₀ μ₀ M s x.2

/-- The bounded operators `z_p X_p + z̄_p X'_p` with the couplings `β` of the plaquettes and `t` of
the links. -/
def couplingTerm (X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ))
    (β : Corner L → ℂ) (t : Link L → ℂ) (p : Corner L ⊕ Link L) :
    ConfigL2 (Link L ⊕ Vertex L) (κ × m) →L[ℂ] ConfigL2 (Link L ⊕ Vertex L) (κ × m) :=
  hermitianTerm (Sum.elim β t p) (X p) (X' p)

section Terms

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
  (matter : Vertex L → Matter D (Module.End ℂ Mm))

/-- The Wilson loops of the plaquettes and the hopping terms of the links. -/
def termEnd : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm (squareLinks L) matter).wilsonLoop (plaquette p))
    fun e ↦ (siteSystem b bm (squareLinks L) matter).hopping (.forward e (.nil _))

/-- The adjoints of the terms. -/
def termEndAdjoint : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm (squareLinks L) matter).wilsonLoop (plaquette p).reverse)
    fun e ↦ (siteSystem b bm (squareLinks L) matter).hopping (.backward e (.nil _))

/-- **The plaquettes and the hopping terms** as bounded operators, `β_p tr U_p + h.c.` and
`t_e ψ†_x U_e ψ_y + h.c.` -/
def matterTerm (β : Corner L → ℂ) (t : Link L → ℂ) (p : Corner L ⊕ Link L) :
    ConfigL2 (Link L ⊕ Vertex L) (κ × m) →L[ℂ] ConfigL2 (Link L ⊕ Vertex L) (κ × m) :=
  couplingTerm (termEnd b bm matter) (termEndAdjoint b bm matter) β t p

end Terms

/-- The sites of a term. -/
def termSites : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L) :=
  Sum.elim (fun p ↦ (plaquette p).links.map Function.Embedding.inl) (hopSites (squareLinks L))

/-- The position of a site: a link is at the vertex where it begins. -/
def sitePos (s : Link L ⊕ Vertex L) : ↥(rectangularDomain (L + 1) (L + 1)) :=
  rectangleSiteEquiv (L + 1) (L + 1) (Sum.elim (squareLinks L).src id s)

/-- **The conditions on the couplings and on the matter.** -/
structure IsMassive (bm : Module.Basis m ℂ Mm) (matter : Vertex L → Matter D (Module.End ℂ Mm))
    (a : Link L → ℝ) (β : Corner L → ℂ) (t : Link L → ℂ) (M : Vertex L → m → ℝ) (μ₀ : m)
    (a₀ a₁ B Δ₀ M₁ : ℝ) : Prop where
  /-- The lower bound of the electric couplings. -/
  le_electric : ∀ e, a₀ ≤ a e
  /-- The upper bound of the electric couplings. -/
  electric_le : ∀ e, a e ≤ a₁
  /-- The magnetic couplings. -/
  plaquette_le : ∀ p, ‖β p‖ ≤ B
  /-- The hopping amplitudes. -/
  hopping_le : ∀ e, ‖t e‖ ≤ B
  /-- The state `μ₀` of a vertex has no energy. -/
  mass_vacuum : ∀ x, M x μ₀ = 0
  /-- The other states have an energy of at least `Δ₀`. -/
  le_mass : ∀ x, ∀ μ ≠ μ₀, Δ₀ ≤ M x μ
  /-- The upper bound of the mass. -/
  mass_le : ∀ x μ, M x μ ≤ M₁
  /-- The matter is unitary. -/
  unitary : ∀ x, IsUnitaryMatter bm (matter x)
  /-- The state `μ₀` is gauge invariant. -/
  charge_vacuum : ∀ x g, ((matter x).charge g).val (bm μ₀) = bm μ₀
  /-- The mass is gauge invariant. -/
  mass_invariant : ∀ x g, Commute ((matter x).charge g).val (diagonalEnd bm fun μ ↦ (M x μ : ℂ))

/-- **Terms made of operators on few sites that are close to each other.** `X_p` and its adjoint
`X'_p` are sums of at most `N'` products over the sites in `S_p`, have norm at most `N`, and raise
the heights by at most one. A term acts on at most `k` sites, at most `d` terms act at a site, and
the positions of the sites of a term are within distance `R`. The theorems of this file on the gap
and the entropy use these properties of the plaquettes and the hopping terms only. -/
structure IsCloseTerms {P : Type*} [Fintype P] (f : κ → ℕ) (S : P → Finset (Link L ⊕ Vertex L))
    (X X' : P → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ))
    (N N' k d R : ℕ) : Prop where
  /-- The terms are made of operators on single sites. -/
  isSiteTerm : ∀ p, IsSiteTerm (fun x : κ × m ↦ f x.1) (S p) (X p) (X' p) N N'
  /-- The number of sites of a term. -/
  card_le : ∀ p, (S p).card ≤ k
  /-- The number of terms at a site. -/
  degree_le : ∀ s, (Finset.univ.filter fun p ↦ s ∈ S p).card ≤ d
  /-- The diameter of a term. -/
  edist_le : ∀ p, ∀ s ∈ S p, ∀ s' ∈ S p,
    (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos s) (sitePos s') ≤ R

/-! ### The geometry -/

theorem src_ne_dst (e : Link L) : (squareLinks L).src e ≠ (squareLinks L).dst e := by
  rcases e with ⟨⟨i, j⟩, d⟩
  simp only [squareLinks]
  split_ifs <;> simp [Prod.ext_iff, Fin.ext_iff]

theorem card_termSites_le (p : Corner L ⊕ Link L) : (termSites p).card ≤ 4 := by
  classical
  rcases p with p | e
  · rw [termSites, Sum.elim_inl, Finset.card_map, ← toFinset_map_fst_steps_plaquette]
    refine (List.toFinset_card_le _).trans (le_of_eq ?_)
    rw [List.length_map, Lattice.Path.length_steps, length_plaquette]
  · exact Finset.card_le_three.trans (by norm_num)

theorem card_filter_mem_termSites_le (s : Link L ⊕ Vertex L) :
    (Finset.univ.filter fun p ↦ s ∈ termSites p).card ≤ 4 := by
  classical
  rcases s with e | x
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Corner L ↦
      e ∈ (plaquette p).links).disjSum {e}) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e'
      · refine Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩)
        obtain ⟨e', he', h⟩ := Finset.mem_map.1 h1
        exact Sum.inl_injective h ▸ he'
      · refine Finset.inr_mem_disjSum.2 (Finset.mem_singleton.2 ?_)
        have h2 : Sum.inl e ∈ hopSites (squareLinks L) e' := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          or_false, Sum.inl.injEq] at h2
        exact h2.symm
    · rw [Finset.card_disjSum, Finset.card_singleton]
      have := card_filter_mem_links_plaquette_le e
      omega
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun e : Link L ↦
      (squareLinks L).src e = x ∨ (squareLinks L).dst e = x).map Function.Embedding.inr)
        fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e
      · obtain ⟨e', -, h⟩ := Finset.mem_map.1 h1
        exact absurd h Sum.inl_ne_inr
      · refine Finset.mem_map.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩, rfl⟩
        have h2 : Sum.inr x ∈ hopSites (squareLinks L) e := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at h2
        exact h2.imp Eq.symm Eq.symm
    · rw [Finset.card_map, Finset.filter_or]
      exact (Finset.card_union_le _ _).trans (linkDegree_squareLinks_le x)

theorem adj_src_dst (e : Link L) : (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).Adj
    (rectangleSiteEquiv (L + 1) (L + 1) ((squareLinks L).src e))
      (rectangleSiteEquiv (L + 1) (L + 1) ((squareLinks L).dst e)) := by
  rcases e with ⟨⟨i, j⟩, d⟩
  simp only [planeDomainGraph, rectangleSiteEquiv_val, squareLinks, rectangleEmbedding]
  split_ifs <;> simp

/-- The sites of a term are at positions within distance one of a common vertex. -/
theorem exists_edist_le_one (p : Corner L ⊕ Link L) :
    ∃ w, ∀ s ∈ termSites p,
      (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist w (sitePos s) ≤ 1 := by
  classical
  have hadj (e : Link L) := (SimpleGraph.edist_eq_one_iff_adj.2 (adj_src_dst e)).le
  rcases p with p | e
  · refine ⟨sitePos (.inl (p.val, 0)), fun s hs ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    rw [links_plaquette] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have h0 := hadj (p.val, 0)
    have h1 := hadj (p.val, 1)
    rcases he with rfl | rfl | rfl | rfl
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · have h2 : (squareLinks L).src (p.right, 1) = (squareLinks L).dst (p.val, 0) := by
        rw [squareLinks_dst_zero]; rfl
      change SimpleGraph.edist _ _ (rectangleSiteEquiv _ _ ((squareLinks L).src (p.right, 1))) ≤ 1
      rw [h2]
      exact h0
    · have h2 : (squareLinks L).src (p.up, 0) = (squareLinks L).dst (p.val, 1) := by
        rw [squareLinks_dst_one]; rfl
      change SimpleGraph.edist _ _ (rectangleSiteEquiv _ _ ((squareLinks L).src (p.up, 0))) ≤ 1
      rw [h2]
      exact h1
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
  · refine ⟨sitePos (.inl e), fun s hs ↦ ?_⟩
    have h1 : s ∈ hopSites (squareLinks L) e := hs
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact hadj e

theorem edist_termSites_le (p : Corner L ⊕ Link L) : ∀ s ∈ termSites p, ∀ s' ∈ termSites p,
    (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos s) (sitePos s') ≤
      (2 : ℕ) := by
  obtain ⟨w, hw⟩ := exists_edist_le_one p
  intro s hs s' hs'
  have h1 := hw s hs
  rw [SimpleGraph.edist_comm] at h1
  exact SimpleGraph.edist_triangle.trans ((add_le_add h1 (hw s' hs')).trans
    (by norm_num [one_add_one_eq_two]))

theorem card_sitePos_le (v : ↥(rectangularDomain (L + 1) (L + 1))) :
    (Finset.univ.filter fun s : Link L ⊕ Vertex L ↦ sitePos s = v).card ≤ 3 := by
  classical
  refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Option (Fin 2))))
    (Sum.elim (fun e ↦ some e.2) fun _ ↦ none) (fun _ _ ↦ Finset.mem_univ _) fun s hs s' hs' h ↦ ?_
  have h1 := (rectangleSiteEquiv (L + 1) (L + 1)).injective
    ((Finset.mem_filter.1 hs).2.trans (Finset.mem_filter.1 hs').2.symm)
  rcases s with ⟨⟨i, j⟩, d⟩ | x <;> rcases s' with ⟨⟨i', j'⟩, d'⟩ | x'
  · simp only [Sum.elim_inl, Option.some.injEq] at h
    simp only [Sum.elim_inl, squareLinks, Prod.mk.injEq, Fin.castSucc_inj] at h1
    rw [h, h1.1, h1.2]
  · simp at h
  · simp at h
  · exact congrArg _ h1

/-! ### The conditions of the general theory -/

section Conditions

variable {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {bm : Module.Basis m ℂ Mm} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
  {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {μ₀ : m} {a₀ a₁ B Δ₀ M₁ : ℝ}

/-- The number of products of a term. -/
def termProducts (N : ℕ) : ℕ := max (N * N ^ 4) (N * N)

/-- **Every term is made of operators on single sites.** -/
theorem isSiteTerm_termEnd {f : κ → ℕ} (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hM : ∀ x, IsUnitaryMatter bm (matter x)) (p : Corner L ⊕ Link L) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) (termSites p) (termEnd b bm matter p)
      (termEndAdjoint b bm matter p) (Fintype.card n) (termProducts (Fintype.card n)) := by
  rcases p with p | e
  · have h1 := isSiteTerm_wilsonLoop (bm := bm) (matter := matter) hf (plaquette p)
      (nodup_map_fst_steps_plaquette p)
    rw [length_plaquette] at h1
    exact h1.mono le_rfl (le_max_left _ _)
  · exact (isSiteTerm_hopping hf hM e (src_ne_dst e)).mono le_rfl (le_max_right _ _)

/-- The plaquettes and the hopping terms act on at most four sites within distance two, and at most
four of them act at a site. -/
theorem isCloseTerms_termEnd {f : κ → ℕ} (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hM : ∀ x, IsUnitaryMatter bm (matter x)) :
    IsCloseTerms f termSites (termEnd b bm matter) (termEndAdjoint b bm matter) (Fintype.card n)
      (termProducts (Fintype.card n)) 4 4 2 where
  isSiteTerm := isSiteTerm_termEnd hf hM
  card_le := card_termSites_le
  degree_le := card_filter_mem_termSites_le
  edist_le := edist_termSites_le

/-- **The bounds of the Hamiltonian**, with at most `d` terms at a site of diameter at most `R`.
They do not depend on the lattice. -/
def matterBounds (N K d R : ℕ) {C a₀ a₁ B M₁ : ℝ} (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁)
    (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁) (Z : ℝ) : PlanarBounds where
  b := 3
  R := R
  n := d
  τ := 2 * N * B
  growth j := a₀ * C * ((j : ℝ) - 1) ^ 2 - a₀ * C
  c := a₁ * C + M₁
  a := 2
  β := 1
  Z := K * Z
  tendsto_growth := tendsto_mul_sq_casimirHeight hC ha₀
  τ_nonneg := by positivity
  c_nonneg := add_nonneg (mul_nonneg (ha₀.le.trans ha₁) hC.le) hM₁
  β_nonneg := zero_le_one

variable (h : IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁)
  {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
  {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)} {N' k d R : ℕ}

include h

theorem IsMassive.norm_le (p : Corner L ⊕ Link L) : ‖(Sum.elim β t p : ℂ)‖ ≤ B := by
  rcases p with p | e
  exacts [h.plaquette_le p, h.hopping_le e]

/-- The matter energies are between `0` and `M₁`. -/
theorem IsMassive.matterWeight_mem (hΔ₀ : 0 ≤ Δ₀) (hM₁ : Δ₀ ≤ M₁) (s : Link L ⊕ Vertex L)
    (ν : m) : 0 ≤ matterWeight Δ₀ μ₀ M s ν ∧ matterWeight Δ₀ μ₀ M s ν ≤ M₁ ∧
      (ν ≠ μ₀ → Δ₀ ≤ matterWeight Δ₀ μ₀ M s ν) ∧ matterWeight Δ₀ μ₀ M s μ₀ = 0 := by
  rcases s with e | x
  · simp only [matterWeight, Sum.elim_inl, ite_true]
    refine ⟨?_, ?_, fun hν ↦ ?_, trivial⟩
    · split_ifs <;> [exact le_rfl; exact hΔ₀]
    · split_ifs <;> [exact hΔ₀.trans hM₁; exact hM₁]
    · rw [ite_eq_right hν]
  · refine ⟨?_, h.mass_le x ν, h.le_mass x ν, h.mass_vacuum x⟩
    by_cases hν : ν = μ₀
    · rw [hν]
      exact (h.mass_vacuum x).ge
    · exact hΔ₀.trans (h.le_mass x ν hν)

theorem IsMassive.electricWeight_mem (ha₁ : a₀ ≤ a₁) (s : Link L ⊕ Vertex L) :
    a₀ ≤ electricWeight a a₀ s ∧ electricWeight a a₀ s ≤ a₁ := by
  rcases s with e | x
  exacts [⟨h.le_electric e, h.electric_le e⟩, ⟨le_rfl, ha₁⟩]

omit h [DecidableEq n] in
/-- **A gauge theory with matter is a planar Hamiltonian**, with bounds that do not depend on the
size of the lattice: the electric energy `w_s ev(k)` of a site with `a₀ ≤ w_s ≤ a₁`, an energy
`0 ≤ r_s ≤ M₁` of the matter factor that vanishes at `μ₀`, and any terms that are close
(`IsCloseTerms`), with coefficients of at most `B`. -/
theorem isPlanarHamiltonian_of_isCloseTerms [Fintype m] {N₀ : ℕ} {P : Type*} [Fintype P]
    {S : P → Finset (Link L ⊕ Vertex L)}
    {X X' : P → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)} {z : P → ℂ}
    {w : Link L ⊕ Vertex L → ℝ} {r : Link L ⊕ Vertex L → m → ℝ}
    (hw : ∀ s, a₀ ≤ w s ∧ w s ≤ a₁) (hr : ∀ s ν, 0 ≤ r s ν ∧ r s ν ≤ M₁) (hr0 : ∀ s, r s μ₀ = 0)
    (hz : ∀ p, ‖z p‖ ≤ B) (hev : ∀ k, 0 ≤ ev k) (hev0 : ev o = 0) {C Z : ℝ}
    (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁)
    (hX : IsCloseTerms (fun k ↦ casimirHeight C (ev k)) S X X' N₀ N' k d R)
    (hZ : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(a₀ * ev k)) ≤ Z) :
    IsPlanarHamiltonian (matterBounds N₀ (Fintype.card m) d R hC ha₀ ha₁ hB hM₁ Z)
      (sitePos (L := L)) (fun p ↦ hermitianTerm (z p) (X p) (X' p)) S
      (fun x : κ × m ↦ casimirHeight C (ev x.1)) (fun s x ↦ w s * ev x.1 + r s x.2) (o, μ₀) where
  toIsLocalInteraction := isLocalInteraction_hermitianTerm hX.isSiteTerm hz hX.degree_le
  card_pos_le := card_sitePos_le
  edist_le := hX.edist_le
  energy_nonneg s x := add_nonneg
    (mul_nonneg (ha₀.le.trans (hw s).1) (hev _))
      (hr s _).1
  energy_vacuum s := by
    rw [hev0, mul_zero, hr0 s, add_zero]
  growth_le s x := (mul_sq_le_of_casimirHeight hC ha₀.le (hw s).1
    (hev x.1)).trans (le_add_of_nonneg_right (hr s _).1)
  energy_le s x := by
    have h1 : ev x.1 ≤ C * (casimirHeight C (ev x.1) : ℝ) ^ 2 := (casimirHeight_le_iff hC).1 le_rfl
    have h2 : (0 : ℝ) ≤ casimirHeight C (ev x.1) := Nat.cast_nonneg _
    have h3 : 0 ≤ a₁ := ha₀.le.trans ha₁
    have h5 : (1 : ℝ) ≤ (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
    have h6 : (casimirHeight C (ev x.1) : ℝ) ^ 2 ≤ (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ h2 (by linarith) 2
    calc w s * ev x.1 + r s x.2 ≤
          a₁ * (C * (casimirHeight C (ev x.1) : ℝ) ^ 2) + M₁ :=
          add_le_add (mul_le_mul (hw s).2 h1 (hev _) h3)
            (hr s _).2
      _ ≤ a₁ * (C * (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2) +
          M₁ * (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2 :=
          add_le_add (by gcongr) (le_mul_of_one_le_right hM₁ h5)
      _ = _ := by simp only [matterBounds]; ring
  sum_exp_le s S := by
    classical
    have h1 : ∀ x ∈ S, Real.exp (-(1 * (w s * ev x.1 + r s x.2))) ≤
        Real.exp (-(a₀ * ev x.1)) := fun x _ ↦ Real.exp_le_exp.2 (neg_le_neg (by
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right (hw s).1 (hev _)).trans
        (le_add_of_nonneg_right (hr s _).1)))
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := S.image Prod.fst ×ˢ Finset.univ)
      (fun x hx ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩)
        fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hZ _) (Nat.cast_nonneg _)

/-- **The gauge theory with massive matter is a planar Hamiltonian**, with bounds that do not depend
on the size of the lattice. The terms are any terms that are close (`IsCloseTerms`). -/
theorem IsMassive.isPlanarHamiltonian [Fintype m] (hev : ∀ k, 0 ≤ ev k) (hev0 : ev o = 0) {C Z : ℝ}
    (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 ≤ Δ₀) (hM₁ : Δ₀ ≤ M₁)
    (hX : IsCloseTerms (fun k ↦ casimirHeight C (ev k)) S X X' (Fintype.card n) N' k d R)
    (hZ : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(a₀ * ev k)) ≤ Z) :
    IsPlanarHamiltonian (matterBounds (Fintype.card n) (Fintype.card m) d R hC ha₀ ha₁ hB
        (hΔ₀.trans hM₁) Z) (sitePos (L := L)) (couplingTerm X X' β t) S
      (fun x : κ × m ↦ casimirHeight C (ev x.1)) (siteWeight ev a a₀ Δ₀ μ₀ M) (o, μ₀) :=
  isPlanarHamiltonian_of_isCloseTerms (h.electricWeight_mem ha₁)
    (fun s ν ↦ ⟨(h.matterWeight_mem hΔ₀ hM₁ s ν).1, (h.matterWeight_mem hΔ₀ hM₁ s ν).2.1⟩)
    (fun s ↦ (h.matterWeight_mem hΔ₀ hM₁ s μ₀).2.2.2) h.norm_le hev hev0 hC ha₀ ha₁ hB
    (hΔ₀.trans hM₁) hX hZ

/-- **The condition of weak coupling of the sites.** -/
theorem IsMassive.isWeakCoupling {f : κ → ℕ} (hX : IsCloseTerms f S X X' (Fintype.card n) N' k d R)
    (hk : 1 ≤ k) (hev0 : ev o = 0) (hevc : ∀ k ≠ o, c ≤ ev k)
    (hev : ∀ k, 0 ≤ ev k) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hΔ₀ : 0 < Δ₀) (hc : Δ₀ ≤ a₀ * c)
    (hM₁ : Δ₀ ≤ M₁) {v : ℝ} (hv : 0 ≤ v)
    (hweak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ₀) :
    ProductVacuum.IsWeakCoupling (fun _ : Link L ⊕ Vertex L ↦ (o, μ₀))
      (siteWeight ev a a₀ Δ₀ μ₀ M) S Δ₀ (√2 ^ k * v) k d where
  energy_vacuum s := by
    rw [siteWeight, hev0, mul_zero, (h.matterWeight_mem hΔ₀.le hM₁ s μ₀).2.2.2, add_zero]
  le_energy s x hx := by
    obtain ⟨h1, -, h2, -⟩ := h.matterWeight_mem hΔ₀.le hM₁ s x.2
    have h3 := (h.electricWeight_mem ha₁ s).1
    have h4 := mul_nonneg (ha₀.le.trans h3) (hev x.1)
    by_cases h5 : x.1 = o
    · have h6 : x.2 ≠ μ₀ := fun h6 ↦ hx (Prod.ext h5 h6)
      exact (h2 h6).trans (le_add_of_nonneg_left h4)
    · exact ((hc.trans (mul_le_mul_of_nonneg_left (hevc _ h5) ha₀.le)).trans
        (mul_le_mul_of_nonneg_right h3 (hev _))).trans (le_add_of_nonneg_right h1)
  gap_pos := hΔ₀
  card_support_le := hX.card_le
  one_le := hk
  card_terms_le := hX.degree_le
  nonneg := by positivity
  weak := hweak

/-- A vector is **fixed by the symmetries** of the Hamiltonian `Σ_s u_s + Σ_p T_p`: by every
isometry that commutes with the energies of the sites and with every term and fixes the product
state with all sites in the state `v`. -/
def IsFixedBySymmetries {𝔼 X P : Type*} [Fintype 𝔼] (u : 𝔼 → X → ℝ)
    (T : P → ConfigL2 𝔼 X →L[ℂ] ConfigL2 𝔼 X) (v : X) (Ω : ConfigL2 𝔼 X) : Prop :=
  ∀ W : ConfigL2 𝔼 X →L[ℂ] ConfigL2 𝔼 X, (∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) →
    (∀ (r : ℝ) ψ, cut {k | ∑ s, u s (k s) = r} (W ψ) = W (cut {k | ∑ s, u s (k s) = r} ψ)) →
    (∀ p, Commute W (T p)) → W (ketL2 fun _ ↦ v) = ketL2 (fun _ ↦ v) → W Ω = Ω

/-- **The gap at strong coupling with massive matter**, on all states, and the symmetries of the
ground state. The terms are any terms that act on at most `k` sites, with at most `d` terms at a
site. The condition is `4 e 2^{k/2} d (k + 1) N B < Δ₀`, and the gap is at least
`k / (k + 1) Δ₀`. -/
theorem IsMassive.exists_groundState {f : κ → ℕ}
    (hX : IsCloseTerms f S X X' (Fintype.card n) N' k d R) (hk : 1 ≤ k) (hev0 : ev o = 0)
    (hevc : ∀ k ≠ o, c ≤ ev k) (hev : ∀ k, 0 ≤ ev k) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hΔ₀ : 0 < Δ₀) (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 4 * Real.exp 1 * √2 ^ k * d * (k + 1) * Fintype.card n * B < Δ₀) :
    ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
      FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
        (∑ p, couplingTerm X X' β t p) Ω E₀ (k / (k + 1) * Δ₀) ∧
      IsFixedBySymmetries (siteWeight ev a a₀ Δ₀ μ₀ M) (couplingTerm X X' β t) (o, μ₀) Ω := by
  set x := 4 * Real.exp 1 * √2 ^ k * d * (k + 1) * Fintype.card n * B / Δ₀ with hx
  have hx1 : x < 1 := (div_lt_one hΔ₀).2 hstrong
  set ρ := max x (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := max_lt hx1 (by norm_num)
  set v := 2 * Fintype.card n * B / ρ with hv
  have hv0 : 0 ≤ v := by positivity
  have hweak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ₀ := by
    have h1 : 4 * Real.exp 1 * √2 ^ k * d * (k + 1) * Fintype.card n * B ≤ ρ * Δ₀ :=
      (div_le_iff₀ hΔ₀).1 (le_max_left _ _)
    have h2 : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) =
        4 * Real.exp 1 * √2 ^ k * d * (k + 1) * Fintype.card n * B / ρ := by
      rw [hv]; ring
    rw [h2, div_le_iff₀ hρ0]
    linarith
  have hloc := isLocalInteraction_hermitianTerm hX.isSiteTerm h.norm_le hX.degree_le
  obtain ⟨Ω, E₀, hΩ, hsymm⟩ := exists_isGappedGroundState_of_isWeakCoupling_symm
    (T := couplingTerm X X' β t) hρ0 hρ1
    (h.isWeakCoupling hX hk hev0 hevc hev ha₀ ha₁ hΔ₀ hc hM₁ hv0 hweak) hloc.mem
    hloc.isSelfAdjoint fun p ↦ (hloc.norm_le p).trans (le_of_eq (by
      rw [hv, mul_div_cancel₀ _ hρ0.ne']))
  have hgap : k / (k + 1) * Δ₀ ≤ Δ₀ - 2 * Real.exp 1 * (√2 ^ k * v) * d := by
    have h1 : (0 : ℝ) < k + 1 := by positivity
    have h2 := (le_div_iff₀ h1).2 hweak
    have h3 : (k : ℝ) / (k + 1) * Δ₀ = Δ₀ - Δ₀ / (k + 1) := by field_simp; ring
    linarith
  refine ⟨Ω, E₀, ⟨hΩ.norm_eq_one, hΩ.eigen, fun y hy hy0 ↦ (mul_le_mul_of_nonneg_right
    (by linarith) (sq_nonneg _)).trans (hΩ.gap y hy hy0)⟩, fun W h1 h2 h3 h4 ↦ ?_⟩
  exact hsymm W h1 h2 (.sum_right _ _ _ fun p _ ↦ h3 p) h4

end Conditions

/-! ### The symmetries -/

section Symmetry

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Vertex L → Matter D (Module.End ℂ Mm)} {f : κ × m → ℕ}

/-- A contraction that commutes with `X` and `X'` commutes with the bounded operator
`z X + z̄ X'`. -/
theorem commute_extendL2_hermitianTerm {𝔼 : Type*} [Fintype 𝔼] {S : Finset 𝔼}
    {A X X' : Module.End ℂ ((𝔼 → κ × m) →₀ ℂ)} {C : ℝ} {N : ℕ} (h : IsSiteTerm f S X X' C N)
    (hA : IsL2Bounded (configBasisL2 𝔼 (κ × m)) A 1) (hX : Commute A X) (hX' : Commute A X')
    (z : ℂ) : Commute (extendL2 (configBasisL2 𝔼 (κ × m)) A) (hermitianTerm z X X') := by
  have h2 := h.isL2Bounded_smul_add z
  have h3 : Commute A (z • X + star z • X') := (hX.smul_right z).add_right (hX'.smul_right _)
  have h4 : 0 ≤ 2 * C * ‖z‖ := mul_nonneg (mul_nonneg zero_le_two h.nonneg) (norm_nonneg z)
  rw [Commute, SemiconjBy, hermitianTerm, ← extendL2_mul zero_le_one hA h2, h3.eq,
    extendL2_mul h4 h2 hA]

/-- **The gauge transformations commute with the plaquettes and the hopping terms.** -/
theorem conj_gauge_termEnd (g : Vertex L → G) (p : Corner L ⊕ Link L) :
    conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (termEnd b bm matter p) =
        termEnd b bm matter p ∧
      conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
        (termEndAdjoint b bm matter p) = termEndAdjoint b bm matter p := by
  rcases p with p | e
  · exact ⟨GaugeSystem.conj_gauge_wilsonLoop _ g _, GaugeSystem.conj_gauge_wilsonLoop _ g _⟩
  · exact ⟨GaugeSystem.conj_gauge_hopping _ g _, GaugeSystem.conj_gauge_hopping _ g _⟩

/-- The signs of the idle factors commute with the plaquettes and the hopping terms. -/
theorem commute_idleSign_termEnd (o : κ) (μ₀ : m) (s : Link L ⊕ Vertex L) (p : Corner L ⊕ Link L) :
    Commute (idleSign b bm o μ₀ s) (termEnd b bm matter p) ∧
      Commute (idleSign b bm o μ₀ s) (termEndAdjoint b bm matter p) := by
  obtain ⟨h1, h2⟩ := commute_idleSign (b := b) (bm := bm) o μ₀ s
  have hl : ∀ e A, linkAlg (Vertex L) b bm e A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun e A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h1 e A).eq)
  have hm : ∀ v A, matterAlg (Link L) b bm v A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun v A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h2 v A).eq)
  have key : ∀ X ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s},
      Commute (idleSign b bm o μ₀ s) X := fun X hX ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 hX _ rfl
  rcases p with p | e
  · exact ⟨key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i),
      key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i)⟩
  · exact ⟨key _ (hopping_mem hl hm _), key _ (hopping_mem hl hm _)⟩

/-- **The properties of the sign of an idle factor as a symmetry**: it is an isometry, commutes with
every function of the configuration, and fixes the state with all factors in the states `o`,
`μ₀`. -/
theorem idleSign_symmetry {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (o : κ) (μ₀ : m) (s : E ⊕ V) :
    let W := extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s)
    (∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧ (∀ (S : Set _) ψ, cut S (W ψ) = W (cut S ψ)) ∧
      W (ketL2 fun _ ↦ (o, μ₀)) = ketL2 fun _ ↦ (o, μ₀) := by
  classical
  intro W
  obtain ⟨h1, h2⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
  have hmem := h1.mem_isometrySubmonoid h2
  have h3 := isL2Bounded_of_mem_isometrySubmonoid hmem
  refine ⟨fun ψ φ ↦ ?_, fun S ψ ↦ cut_extendL2 h3 (fun k k' h ↦ ?_) ψ, ?_⟩
  · refine (denseRange_toL2 (configBasisL2 (E ⊕ V) (κ × m))).induction_on₂
      (p := fun ψ φ ↦ ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) ψ φ
    rw [extendL2_toL2 h3, extendL2_toL2 h3, inner_toL2, inner_toL2]
    exact hmem x y
  · rw [idleSign_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at h
    have h4 : k = k' := by
      by_contra h5
      exact h (by rw [ite_eq_right h5, smul_zero])
    rw [h4]
  · have h4 : idleValue o μ₀ s (fun _ ↦ (o, μ₀)) = 1 := by
      rcases s with e | x <;> simp [idleValue]
    rw [← toL2_configBasisL2, extendL2_toL2 h3, idleSign_basis, h4, one_smul]

end Symmetry

/-- The translations of a link are unitary. -/
theorem _root_.LGT.YangMills.IsLinkBasis.isAdjoint_translations [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*}
    [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (g : G) :
    IsAdjoint b (leftHom D g) (leftHom D g⁻¹) ∧ IsAdjoint b (rightHom D g) (rightHom D g⁻¹) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  constructor <;> intro f f'
  · have h1 := haarInner_leftRight μ hD hU (g, 1) f f'
    rw [hb.haarInner_eq, hb.haarInner_eq] at h1
    change basisInner b ((leftHom D g * rightHom D 1) f) f' =
      basisInner b f ((leftHom D g⁻¹ * rightHom D 1⁻¹) f') at h1
    rwa [inv_one, map_one, mul_one, mul_one] at h1
  · have h1 := haarInner_leftRight μ hD hU (1, g) f f'
    rw [hb.haarInner_eq, hb.haarInner_eq] at h1
    change basisInner b ((leftHom D 1 * rightHom D g) f) f' =
      basisInner b f ((leftHom D 1⁻¹ * rightHom D g⁻¹) f') at h1
    rwa [inv_one, map_one, one_mul, one_mul] at h1

section Consequences

variable {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {bm : Module.Basis m ℂ Mm}
  {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
  {t : Link L → ℂ} {M : Vertex L → m → ℝ} {μ₀ : m} {a₀ a₁ B Δ₀ M₁ : ℝ}
  {f : κ → ℕ} {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
  {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)} {N' k d R : ℕ}
  (hX : IsCloseTerms f S X X' (Fintype.card n) N' k d R)
  {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
  (hsymm : IsFixedBySymmetries (siteWeight ev a a₀ Δ₀ μ₀ M) (couplingTerm X X' β t) (o, μ₀) Ω)

include hX hsymm

/-- **The Gauss law**: the ground state is fixed by the gauge transformations, if the terms are
gauge invariant. -/
theorem IsMassive.gaugeL2_eq (h : IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁)
    (hg : ∀ (g : Vertex L → G) p,
      conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (X p) = X p ∧
        conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (X' p) = X' p)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    (g : Vertex L → G) : gaugeL2 b bm (squareLinks L) matter g Ω = Ω := by
  refine hsymm _ (gaugeL2_isometry hl hr h.unitary g) (fun r ψ ↦ ?_) (fun p ↦ ?_)
    (gaugeL2_vacuum hl hr h.unitary ho h.charge_vacuum g)
  · exact cut_gaugeL2 hl hr h.unitary hT hev (electricWeight a a₀) (matterWeight Δ₀ μ₀ M)
      h.mass_invariant g r ψ
  · exact commute_gaugeL2_hermitianTerm hl hr h.unitary (hX.isSiteTerm p) _ g (hg g p).1 (hg g p).2

/-- **The idle factors of the ground state are in their idle states**, if the terms commute with the
signs of the idle factors. -/
theorem IsFixedBySymmetries.eq_zero_of_idleValue
    (hi : ∀ s p, Commute (idleSign b bm o μ₀ s) (X p) ∧ Commute (idleSign b bm o μ₀ s) (X' p))
    {k : Link L ⊕ Vertex L → κ × m} {s : Link L ⊕ Vertex L}
    (hk : idleValue o μ₀ s k ≠ 1) : Ω k = 0 := by
  obtain ⟨h1, h2, h3⟩ := idleSign_symmetry (b := b) (bm := bm) o μ₀ s
  refine eq_zero_of_idleSign (hsymm _ h1 (fun c ψ ↦ h2 _ ψ) (fun p ↦ ?_) h3) hk
  obtain ⟨h4, h5⟩ := hi s p
  obtain ⟨h6, h7⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
  exact commute_extendL2_hermitianTerm (hX.isSiteTerm p)
    (isL2Bounded_of_mem_isometrySubmonoid (h6.mem_isometrySubmonoid h7)) h4 h5 _

end Consequences

/-! ### The theorem -/

/-- **The gap and the area law for close terms.** There is a height of the states of a link, a
function of the electric energy that the link variable raises by at most one, with the following
property. For all numbers `N'`, `k ≥ 1`, `d` and `R` and all bounds with
`4 e 2^{k/2} d (k + 1) N B < Δ₀` there is `C ≥ 0` such that for every `L` and every Hamiltonian with
these bounds and close terms (`LGT.YangMills.MatterSites.IsCloseTerms`) there is a normalized ground
state with a gap of at least `k / (k + 1) Δ₀` on all states, fixed by the symmetries, with an
entropy of at most `C |∂A|` for every set `A` of vertices. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_groundState_closeTerms [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      IsUnitaryLink b (fun k ↦ casimirHeight C₁ (ev k)) (linkU D) (linkUrev D) ∧
      ∀ {a₀ a₁ B Δ₀ M₁ : ℝ} (N' : ℕ) {k : ℕ} (d R : ℕ), 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → 0 < Δ₀ →
        Δ₀ ≤ a₀ * c → Δ₀ ≤ M₁ → 1 ≤ k →
        4 * Real.exp 1 * √2 ^ k * d * (k + 1) * Fintype.card n * B < Δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)}
          {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ}
          {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
          {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)},
          IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
          IsCloseTerms (fun k ↦ casimirHeight C₁ (ev k)) S X X' (Fintype.card n) N' k d R →
          ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
            FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
              (∑ p, couplingTerm X X' β t p) Ω E₀ (k / (k + 1) * Δ₀) ∧
            IsFixedBySymmetries (siteWeight ev a a₀ Δ₀ μ₀ M) (couplingTerm X X' β t) (o, μ₀) Ω ∧
            ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
              configEntropy Ω (sitesOver sitePos A) ≤ ENNReal.ofReal
                (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card)
    := by
  have _ := Fintype.ofFinite m
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  refine ⟨C₁, hC₁, isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD,
    fun {a₀ a₁ B Δ₀ M₁} N' {k} d R ha₀ ha₁ hB hΔ₀ hc hM₁ hk hstrong ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le (matterBounds (Fintype.card n) (Fintype.card m) d R
    hC₁ ha₀ ha₁ hB (hΔ₀.le.trans hM₁) Z) B (2 * N') (Δ := k / (k + 1) * Δ₀) (by positivity)
  refine ⟨C, hC, fun {L matter a β t M S X X'} h hX ↦ ?_⟩
  obtain ⟨Ω, E₀, hΩ, hsymm⟩ := h.exists_groundState hX hk hb.ev_vacuum hb.le_ev hev ha₀ ha₁ hB
    hΔ₀ hc hM₁ hstrong
  refine ⟨Ω, E₀, hΩ, hsymm, fun A ↦ ?_⟩
  refine H (preconnected_rectangularDomain (L + 1)) (h.isPlanarHamiltonian hev hb.ev_vacuum hC₁
    ha₀ ha₁ hB hΔ₀.le hM₁ hX hZ') (fun p ↦ ?_) hΩ A
  exact ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h.norm_le p) le_rfl

/-- **The gap and the area law for a compact gauge group with massive matter at strong coupling.**
Let `b` be an eigenbasis of the electric energy of a link with a gap `c > 0` above the constant
function, `0 < a₀ ≤ a₁`, `0 < Δ₀ ≤ a₀ c`, `Δ₀ ≤ M₁` and `320 e N B < Δ₀`. There is `C ≥ 0` with the
following property. For every `L` and all couplings and matter that satisfy
`LGT.YangMills.MatterSites.IsMassive` with these numbers, there is a vector `Ω` that

* is a normalized ground state of the Hamiltonian, with a gap of at least `(4/5) Δ₀` on all states;
* is fixed by all gauge transformations;
* vanishes on the configurations in which an idle factor is not in its idle state;
* has an entropy of at most `C |∂A|` on the sites in `A`, for every set `A` of vertices: the matter
  at the vertices in `A` and the links that begin there. `|∂A|` is the number of edges between `A`
  and its complement in the `(L + 1) × (L + 1)` square.

The gap is not a hypothesis. The condition is one of strong coupling and heavy matter. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_groundState_matter [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 320 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ},
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
      ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, matterTerm b bm matter β t p) Ω E₀ (4 / 5 * Δ₀) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
          ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C₁, hC₁, hf, H⟩ := hb.exists_groundState_closeTerms hT hTh bm μ₀
  have h4 : 4 * Real.exp 1 * √2 ^ 4 * (4 : ℕ) * ((4 : ℕ) + 1) * Fintype.card n * B < Δ₀ := by
    have h2 : (√2 : ℝ) ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2]
    push_cast
    linarith
  obtain ⟨C, hC, H⟩ := H (termProducts (Fintype.card n)) 4 2 ha₀ ha₁ hB hΔ₀ hc hM₁ (by norm_num) h4
  refine ⟨C, hC, fun {L matter a β t M} h ↦ ?_⟩
  obtain ⟨Ω, E₀, hΩ, hsymm, hA⟩ := H h (isCloseTerms_termEnd hf h.unitary)
  have h5 : ((4 : ℕ) : ℝ) / ((4 : ℕ) + 1) = 4 / 5 := by norm_num
  rw [h5] at hΩ
  have hX := isCloseTerms_termEnd (bm := bm) hf h.unitary
  exact ⟨Ω, E₀, hΩ, h.gaugeL2_eq hX hsymm conj_gauge_termEnd
      (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2) hT
      hb.casimir_eq hb.vacuum,
    fun k s hk ↦ IsFixedBySymmetries.eq_zero_of_idleValue hX hsymm
      (commute_idleSign_termEnd (b := b) (bm := bm) o μ₀) hk, hA⟩

/-! ### The entropy without the idle factors -/

/-- The states of a site without the idle factor: those of the gauge field on a link and those of
the matter at a vertex. -/
def ActiveState.{uκ, um} (κ : Type uκ) (m : Type um) {L : ℕ} :
    Link L ⊕ Vertex L → Type (max uκ um) :=
  Sum.elim (fun _ ↦ ULift.{um} κ) fun _ ↦ ULift.{uκ} m

/-- A state of a site, with the idle factor in its idle state. -/
def withIdle (o : κ) (μ₀ : m) : ∀ s : Link L ⊕ Vertex L, ActiveState κ m s → κ × m
  | .inl _, k => (ULift.down k, μ₀)
  | .inr _, μ => (o, ULift.down μ)

theorem withIdle_injective (o : κ) (μ₀ : m) (s : Link L ⊕ Vertex L) :
    Function.Injective (withIdle (κ := κ) (m := m) o μ₀ s) := by
  rcases s with e | v
  · exact fun x y hxy ↦ ULift.down_injective (Prod.ext_iff.1 hxy).1
  · exact fun x y hxy ↦ ULift.down_injective (Prod.ext_iff.1 hxy).2

theorem mem_range_withIdle {o : κ} {μ₀ : m} {s : Link L ⊕ Vertex L}
    {k : Link L ⊕ Vertex L → κ × m} (hk : idleValue o μ₀ s k = 1) :
    k s ∈ Set.range (withIdle (κ := κ) (m := m) o μ₀ s) := by
  rcases s with e | v
  · refine ⟨⟨(k (.inl e)).1⟩, Prod.ext rfl ?_⟩
    by_contra hne
    simp only [idleValue, Sum.elim_inl] at hk
    split_ifs at hk with h1
    · exact hne h1.symm
    · norm_num at hk
  · refine ⟨⟨(k (.inr v)).2⟩, Prod.ext ?_ rfl⟩
    by_contra hne
    simp only [idleValue, Sum.elim_inr] at hk
    split_ifs at hk with h1
    · exact hne h1.symm
    · norm_num at hk

/-- A part of a configuration on which `Ω` does not vanish has its idle factors in the idle
states. -/
theorem mem_range_withIdle_pi {o : κ} {μ₀ : m} {Ω : (Link L ⊕ Vertex L → κ × m) → ℂ}
    (h : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) {P : Link L ⊕ Vertex L → Prop}
    {k : Link L ⊕ Vertex L → κ × m} (hk : Ω k ≠ 0) {x : {s // P s} → κ × m}
    (hx : ∀ s : {s // P s}, k s.val = x s) :
    x ∈ Set.range fun (a : ∀ s : {s // P s}, ActiveState κ m s.val) s ↦
      withIdle o μ₀ s.val (a s) := by
  have h1 (s : {s // P s}) : ∃ a, withIdle o μ₀ s.val a = x s := by
    rw [← hx s]
    exact mem_range_withIdle (not_not.1 fun h2 ↦ hk (h k s.val h2))
  choose a ha using h1
  exact ⟨a, funext ha⟩

/-- **The idle factors do not change the entropy.** If `Ω` vanishes unless all idle factors are in
their idle states, its entropy on a set `S` of sites is that of the vector with the coefficients
`Ω(k, μ)`, `k` the states of the gauge field on the links and `μ` those of the matter at the
vertices, without idle factors. -/
theorem configEntropy_eq_active {o : κ} {μ₀ : m} {Ω : (Link L ⊕ Vertex L → κ × m) → ℂ}
    (h : ∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) (S : Finset (Link L ⊕ Vertex L)) :
    configEntropy Ω S = SiteEntropy.entanglementEntropy
      fun (x : ∀ s : {s // s ∈ S}, ActiveState κ m s.val)
        (y : ∀ s : {s // s ∉ S}, ActiveState κ m s.val) ↦
          splitMatrix Ω S (fun s ↦ withIdle o μ₀ s.val (x s))
            fun s ↦ withIdle o μ₀ s.val (y s) := by
  let i : (∀ s : {s // s ∈ S}, ActiveState κ m s.val) → {s // s ∈ S} → κ × m :=
    fun x s ↦ withIdle o μ₀ s.val (x s)
  let j : (∀ s : {s // s ∉ S}, ActiveState κ m s.val) → {s // s ∉ S} → κ × m :=
    fun y s ↦ withIdle o μ₀ s.val (y s)
  have hi : Function.Injective i := fun x y hxy ↦
    funext fun s ↦ withIdle_injective o μ₀ s.val (congrFun hxy s)
  have hj : Function.Injective j := fun x y hxy ↦
    funext fun s ↦ withIdle_injective o μ₀ s.val (congrFun hxy s)
  have h1 : ∀ x, x ∉ Set.range i → ∀ y, splitMatrix Ω S x y = 0 := fun x hx y ↦ by
    by_contra hne
    exact hx (mem_range_withIdle_pi h hne fun s ↦ dite_eq_left s.property)
  have h2 : ∀ y, y ∉ Set.range j → ∀ x, splitMatrix Ω S x y = 0 := fun y hy x ↦ by
    by_contra hne
    exact hy (mem_range_withIdle_pi h hne fun s ↦ dite_eq_right s.property)
  exact (SiteEntropy.entanglementEntropy_comp (splitMatrix Ω S) hi hj h1 h2).symm

/-- **Hard-core bosons in the representation of the gauge group**, with a mass `M ≥ Δ₀` of a boson,
satisfy the conditions on the matter: the hypotheses of
`LGT.YangMills.IsLinkBasis.exists_groundState_matter` are met for every compact matrix group with a
gap of the electric energy of a link. -/
theorem isMassive_hardCore (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : Link L → ℝ}
    {β : Corner L → ℂ} {t : Link L → ℂ} {M a₀ a₁ B Δ₀ : ℝ} (h0 : ∀ e, a₀ ≤ a e)
    (h1 : ∀ e, a e ≤ a₁) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (hΔ₀ : 0 ≤ Δ₀) (hM : Δ₀ ≤ M) :
    IsMassive (HardCoreMultiplet.basis n) (fun _ : Vertex L ↦ HardCoreMultiplet.matter D) a β t
      (fun _ i ↦ if i = none then 0 else M) none a₀ a₁ B Δ₀ M where
  le_electric := h0
  electric_le := h1
  plaquette_le := hβ
  hopping_le := ht
  mass_vacuum _ := ite_eq_left rfl
  le_mass _ μ hμ := by rwa [ite_eq_right hμ]
  mass_le _ μ := by
    split_ifs
    exacts [hΔ₀.trans hM, le_rfl]
  unitary _ :=
    { charge := HardCoreMultiplet.isAdjoint_charge hU
      annihilation := HardCoreMultiplet.hasDefect_ψ D
      creation := HardCoreMultiplet.hasDefect_ψdag D }
  charge_vacuum _ := HardCoreMultiplet.charge_vacuum D
  mass_invariant _ g := by
    have h2 := HardCoreMultiplet.commute_charge_number D (M : ℂ) g
    convert h2 using 3 with i
    split_ifs <;> simp

end MatterSites

end YangMills

end LGT

end
