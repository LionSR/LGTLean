/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSitesSymmetry
import LGTLean.Net.SiteRelabelling
import LGTLean.Reduction.GroundStateInvariance
import LGTLean.Reduction.ProductState

/-!
# A compact gauge group with matter on any finite lattice: symmetries of the lattice

Let `Λ` be a finite lattice with a family of closed paths, the plaquettes. The Hamiltonian is

`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

on the untruncated link spaces, with finitely many states of the matter at a vertex and with matter
operators at different vertices that commute, on the sites `E ⊕ V` of
`LGTLean/Models/YangMills/MatterSites.lean`.

* `LGT.YangMills.MatterLattice.latticeTerm`, `LGT.YangMills.MatterLattice.latticeEnergy` — the
  bounded terms and the energy of a configuration.
* `LGT.YangMills.MatterLattice.IsLatticeSymmetry` — a permutation of the vertices, the links and the
  plaquettes that preserves the ends of the links and the steps of the plaquettes, as a translation
  of a torus does.
* For couplings and matter that are invariant under the symmetry, the unitary operator of the
  permutation of the sites preserves the physical states
  (`LGT.YangMills.MatterLattice.IsLatticeSymmetry.relabelL2_mem_physicalSubspace`), the energy of
  the configurations and the sum of the bounded terms
  (`LGT.YangMills.MatterLattice.IsLatticeSymmetry.relabelL2_sum_latticeTerm`).
-/

open ManyBody LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

/-! ### Terms with few sites that are close to each other -/

namespace MatterSites

open RepFunctions

variable {κ m V E Pq : Type*}

/-- The bounded operators `z_p X_p + z̄_p X'_p` with the couplings `β` of the plaquettes and `t` of
the links. -/
def couplingTerm (X X' : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) (β : Pq → ℂ) (t : E → ℂ)
    (p : Pq ⊕ E) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  hermitianTerm (Sum.elim β t p) (X p) (X' p)

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- **Terms made of operators on few sites that are close to each other**, for links and vertices
with the positions `pos` in a region of the plane. `X_p` and its adjoint `X'_p` are sums of at most
`N'` products over the sites in `S_p`, have norm at most `N`, and raise the heights by at most one.
A term acts on at most `k` sites, at most `d` terms act at a site, and the positions of the sites of
a term are within distance `R`. The theorems on the gap and the entropy use these properties of the
plaquettes and the hopping terms only. -/
structure IsCloseTerms {P : Type*} [Fintype P] {Λ' : Finset (ℤ × ℤ)} (pos : E ⊕ V → ↥Λ')
    (f : κ → ℕ) (S : P → Finset (E ⊕ V)) (X X' : P → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))
    (N N' k d R : ℕ) : Prop where
  /-- The terms are made of operators on single sites. -/
  isSiteTerm : ∀ p, IsSiteTerm (fun x : κ × m ↦ f x.1) (S p) (X p) (X' p) N N'
  /-- The number of sites of a term. -/
  card_le : ∀ p, (S p).card ≤ k
  /-- The number of terms at a site. -/
  degree_le : ∀ s, (Finset.univ.filter fun p ↦ s ∈ S p).card ≤ d
  /-- The diameter of a term. -/
  edist_le : ∀ p, ∀ s ∈ S p, ∀ s' ∈ S p, (planeDomainGraph Λ').edist (pos s) (pos s') ≤ R

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **Gauge-invariant close terms**: close terms (`LGT.YangMills.MatterSites.IsCloseTerms`) that
commute with the gauge transformations and do not act on the idle factors. -/
structure IsGaugeCloseTerms (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) {P : Type*}
    [Fintype P] {Λ' : Finset (ℤ × ℤ)} (pos : E ⊕ V → ↥Λ')
    (f : κ → ℕ) (S : P → Finset (E ⊕ V)) (X X' : P → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))
    (N N' k d R : ℕ) : Prop extends IsCloseTerms pos f S X X' N N' k d R where
  /-- The terms are gauge invariant. -/
  gauge : ∀ g p, LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (X p) = X p ∧
    LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (X' p) = X' p
  /-- The terms do not act on the idle factors. -/
  idle : ∀ s p, Commute (idleSign b bm o μ₀ s) (X p) ∧ Commute (idleSign b bm o μ₀ s) (X' p)

theorem IsGaugeCloseTerms.mono_degree {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
    {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {o : κ} {μ₀ : m} {P : Type*}
    [Fintype P] {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {f : κ → ℕ} {S : P → Finset (E ⊕ V)}
    {X X' : P → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {N N' k d d' R : ℕ}
    (h : IsGaugeCloseTerms b bm Λ matter o μ₀ pos f S X X' N N' k d R) (hd : d ≤ d') :
    IsGaugeCloseTerms b bm Λ matter o μ₀ pos f S X X' N N' k d' R :=
  { h with degree_le := fun s ↦ (h.degree_le s).trans hd }

end MatterSites

namespace MatterLattice

open RepFunctions MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E]

/-! ### The Hamiltonian -/

section Terms

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (pl : Pq → Σ x : V, Λ.Path x x) (matter : V → Matter D (Module.End ℂ Mm))

/-- The Wilson loops of the plaquettes and the hopping terms of the links. -/
def loopEnd : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
    fun e ↦ (siteSystem b bm Λ matter).hopping (.forward e (.nil _))

/-- The adjoints of the terms. -/
def loopEndAdjoint : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
    fun e ↦ (siteSystem b bm Λ matter).hopping (.backward e (.nil _))

/-- **The plaquettes and the hopping terms** as bounded operators, `β_p tr U_p + h.c.` and
`t_e ψ†_x U_e ψ_y + h.c.` -/
def latticeTerm (β : Pq → ℂ) (t : E → ℂ) (p : Pq ⊕ E) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  couplingTerm (loopEnd b bm Λ pl matter) (loopEndAdjoint b bm Λ pl matter) β t p

end Terms

/-- The sites of a term. -/
def loopSites (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) : Pq ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (pl p).2.links.map Function.Embedding.inl) (hopSites Λ)

/-- **The energy of a configuration**: the electric energy of the links and the mass of the matter
at the vertices. -/
def latticeEnergy [Fintype V] [Fintype E] (ev : κ → ℝ) (a : E → ℝ) (M : V → m → ℝ)
    (k : E ⊕ V → κ × m) : ℝ :=
  ∑ e, a e * ev (k (.inl e)).1 + ∑ v, M v (k (.inr v)).2

/-- **The conditions on the couplings and on the matter**: bounds, unitary matter and a
gauge-invariant mass. -/
structure IsBoundedLatticeMatter (bm : Module.Basis m ℂ Mm)
    (matter : V → Matter D (Module.End ℂ Mm)) (a : E → ℝ) (β : Pq → ℂ) (t : E → ℂ)
    (M : V → m → ℝ) (a₀ a₁ B M₁ : ℝ) : Prop where
  /-- The lower bound of the electric couplings. -/
  le_electric : ∀ e, a₀ ≤ a e
  /-- The upper bound of the electric couplings. -/
  electric_le : ∀ e, a e ≤ a₁
  /-- The magnetic couplings. -/
  plaquette_le : ∀ p, ‖β p‖ ≤ B
  /-- The hopping amplitudes. -/
  hopping_le : ∀ e, ‖t e‖ ≤ B
  /-- The bound of the mass. -/
  mass_le : ∀ x μ, |M x μ| ≤ M₁
  /-- The matter is unitary. -/
  unitary : ∀ x, IsUnitaryMatter bm (matter x)
  /-- The mass is gauge invariant. -/
  mass_invariant : ∀ x g, Commute ((matter x).charge g).val (diagonalEnd bm fun μ ↦ (M x μ : ℂ))

/-- The number of products of a plaquette or a hopping term. -/
def loopProducts (N : ℕ) : ℕ := max (N * N ^ 4) (N * N)

/-- **The conditions on the plaquettes and the links**: a plaquette has four different links, and a
link two different ends. -/
structure IsSquareLattice (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) : Prop where
  /-- A link has two different ends. -/
  src_ne_dst : ∀ e, Λ.src e ≠ Λ.dst e
  /-- A plaquette has four links. -/
  length_eq : ∀ p, (pl p).2.length = 4
  /-- The links of a plaquette are different. -/
  nodup : ∀ p, ((pl p).2.steps.map Prod.fst).Nodup

section

variable [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)}

omit [Fintype V] [Fintype E] in
theorem card_loopSites_le (hΛ : IsSquareLattice Λ pl) (p : Pq ⊕ E) :
    (loopSites Λ pl p).card ≤ 4 := by
  classical
  rcases p with p | e
  · rw [loopSites, Sum.elim_inl, Finset.card_map, ← hΛ.length_eq p, ← Lattice.Path.length_steps,
      ← List.length_map (f := Prod.fst)]
    refine (Finset.card_le_card (t := ((pl p).2.steps.map Prod.fst).toFinset) fun e he ↦ ?_).trans
      (List.toFinset_card_le _)
    exact List.mem_toFinset.2 (mem_map_steps_of_mem_links _ he)
  · exact Finset.card_le_three.trans (by norm_num)

/-- **Every term is made of operators on single sites.** -/
theorem isSiteTerm_loopEnd (hΛ : IsSquareLattice Λ pl) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hM : ∀ x, IsUnitaryMatter bm (matter x)) (p : Pq ⊕ E) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) (loopSites Λ pl p) (loopEnd b bm Λ pl matter p)
      (loopEndAdjoint b bm Λ pl matter p) (Fintype.card n) (loopProducts (Fintype.card n)) := by
  rcases p with p | e
  · have h1 := isSiteTerm_wilsonLoop (bm := bm) (matter := matter) hf (pl p).2 (hΛ.nodup p)
    rw [hΛ.length_eq p] at h1
    exact h1.mono le_rfl (le_max_left _ _)
  · exact (isSiteTerm_hopping hf hM e (hΛ.src_ne_dst e)).mono le_rfl (le_max_right _ _)

/-- **The gauge transformations commute with the plaquettes and the hopping terms.** -/
theorem conj_gauge_loopEnd (g : V → G) (p : Pq ⊕ E) :
    LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (loopEnd b bm Λ pl matter p) =
        loopEnd b bm Λ pl matter p ∧
      LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (loopEndAdjoint b bm Λ pl matter p) =
        loopEndAdjoint b bm Λ pl matter p := by
  rcases p with p | e
  · exact ⟨GaugeSystem.conj_gauge_wilsonLoop _ g _, GaugeSystem.conj_gauge_wilsonLoop _ g _⟩
  · exact ⟨GaugeSystem.conj_gauge_hopping _ g _, GaugeSystem.conj_gauge_hopping _ g _⟩

omit [Fintype V] [Fintype E] in
/-- The signs of the idle factors commute with the plaquettes and the hopping terms. -/
theorem commute_idleSign_loopEnd (o : κ) (μ₀ : m) (s : E ⊕ V) (p : Pq ⊕ E) :
    Commute (idleSign b bm o μ₀ s) (loopEnd b bm Λ pl matter p) ∧
      Commute (idleSign b bm o μ₀ s) (loopEndAdjoint b bm Λ pl matter p) := by
  obtain ⟨h1, h2⟩ := commute_idleSign (b := b) (bm := bm) o μ₀ s
  have hl : ∀ e A, linkAlg V b bm e A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun e A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h1 e A).eq)
  have hm : ∀ v A, matterAlg E b bm v A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun v A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h2 v A).eq)
  have key : ∀ X ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s},
      Commute (idleSign b bm o μ₀ s) X := fun X hX ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 hX _ rfl
  rcases p with p | e
  · exact ⟨key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i),
      key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i)⟩
  · exact ⟨key _ (hopping_mem hl hm _), key _ (hopping_mem hl hm _)⟩

end

/-! ### Symmetries of the lattice -/

/-- **A symmetry of the lattice** given by permutations `σV`, `σE`, `σP` of the vertices, the links
and the plaquettes: the orientation of the links is preserved, and the steps of a plaquette go to
the steps of its image, in the same order. -/
structure IsLatticeSymmetry (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) (σV : Equiv.Perm V)
    (σE : Equiv.Perm E) (σP : Equiv.Perm Pq) : Prop where
  /-- The first vertex of a link. -/
  src : ∀ e, Λ.src (σE e) = σV (Λ.src e)
  /-- The second vertex of a link. -/
  dst : ∀ e, Λ.dst (σE e) = σV (Λ.dst e)
  /-- The steps of a plaquette. -/
  steps : ∀ p, (pl (σP p)).2.steps = (pl p).2.steps.map (Prod.map σE id)

/-- The permutation of the sites. -/
def siteEquiv (σV : Equiv.Perm V) (σE : Equiv.Perm E) : Equiv.Perm (E ⊕ V) := Equiv.sumCongr σE σV

namespace IsLatticeSymmetry

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {σV : Equiv.Perm V}
  {σE : Equiv.Perm E} {σP : Equiv.Perm Pq} (h : IsLatticeSymmetry Λ pl σV σE σP)
  (hm : ∀ v, matter (σV v) = matter v)

local notation "Φ" => LinearEquiv.conjAlgEquiv ℂ (relabelEquiv (κ × m) (siteEquiv σV σE))

omit h in
/-- An operator on a link goes to the operator on the image of the link. -/
theorem conj_linkAlg (e : E) (A : Module.End ℂ (Space D)) :
    Φ (linkAlg V b bm e A) = linkAlg V b bm (σE e) A := by
  have h1 : siteEquiv σV σE (.inl e) = .inl (σE e) := rfl
  rw [linkAlg, linkAlg, AlgHom.comp_apply, AlgHom.comp_apply, conj_relabelEquiv_siteAction, h1]

omit h in
/-- An operator of the matter at a vertex goes to the operator at the image of the vertex. -/
theorem conj_matterAlg (v : V) (A : Module.End ℂ Mm) :
    Φ (matterAlg E b bm v A) = matterAlg E b bm (σV v) A := by
  have h1 : siteEquiv σV σE (.inr v) = .inr (σV v) := rfl
  rw [matterAlg, matterAlg, AlgHom.comp_apply, AlgHom.comp_apply, conj_relabelEquiv_siteAction, h1]

omit h in
/-- A path and its image under a symmetry of the links. -/
private theorem wilsonLine_map {x y x' y' : V} (p : Λ.Path x y)
    (q : Λ.Path x' y') (hq : q.steps = p.steps.map (Prod.map σE id)) (i j : n) :
    Φ ((siteSystem b bm Λ matter).wilsonLine p i j) =
      (siteSystem b bm Λ matter).wilsonLine q i j := by
  have h1 (e : E) (i j : n) : Φ ((siteSystem b bm Λ matter).U e i j) =
      (siteSystem b bm Λ matter).U (σE e) i j := conj_linkAlg e _
  have h2 (e : E) (i j : n) : Φ ((siteSystem b bm Λ matter).Urev e i j) =
      (siteSystem b bm Λ matter).Urev (σE e) i j := conj_linkAlg e _
  rw [GaugeSystem.wilsonLine_eq_prod_steps, GaugeSystem.wilsonLine_eq_prod_steps, hq, List.map_map]
  generalize p.steps = l
  induction l generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [map_one _, map_zero _]
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum, map_mul, ih]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * _) ?_
    rcases s with ⟨e, _ | _⟩
    exacts [h1 e i k, h2 e i k]

include h hm

/-- **A symmetry of the lattice permutes the plaquettes and the hopping terms.** -/
theorem conj_loopEnd (p : Pq ⊕ E) :
    Φ (loopEnd b bm Λ pl matter p) = loopEnd b bm Λ pl matter (Equiv.sumCongr σP σE p) ∧
      Φ (loopEndAdjoint b bm Λ pl matter p) =
        loopEndAdjoint b bm Λ pl matter (Equiv.sumCongr σP σE p) := by
  rcases p with p | e
  · simp only [loopEnd, loopEndAdjoint, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl,
      GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag_apply, map_sum]
    refine ⟨Finset.sum_congr rfl fun i _ ↦ wilsonLine_map _ _ (h.steps p) i i,
      Finset.sum_congr rfl fun i _ ↦ wilsonLine_map _ _ ?_ i i⟩
    rw [Lattice.Path.steps_reverse, Lattice.Path.steps_reverse, h.steps p, List.map_reverse,
      List.map_map, List.map_map]
    rfl
  · simp only [loopEnd, loopEndAdjoint, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
    rw [hopping_forward_nil, hopping_forward_nil, hopping_backward_nil, hopping_backward_nil]
    simp only [map_sum, map_mul, conj_linkAlg, conj_matterAlg, h.src, h.dst, hm, true_and]

variable [Fintype V] [Fintype E]

omit [DecidableEq V] [DecidableEq E] h hm in
/-- **The energy of a configuration is invariant.** -/
theorem latticeEnergy_comp {ev : κ → ℝ} {a : E → ℝ} {M : V → m → ℝ} (ha : ∀ e, a (σE e) = a e)
    (hM : ∀ v, M (σV v) = M v) (k : E ⊕ V → κ × m) :
    latticeEnergy ev a M (k ∘ siteEquiv σV σE) = latticeEnergy ev a M k := by
  rw [latticeEnergy, latticeEnergy, ← Equiv.sum_comp σE fun e ↦ a e * ev (k (.inl e)).1,
    ← Equiv.sum_comp σV fun v ↦ M v (k (.inr v)).2]
  simp only [ha, hM]
  rfl

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

/-- A symmetry of the lattice permutes the gauge transformations. -/
theorem relabelL2_gaugeL2 (g : V → G) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    relabelL2 (siteEquiv σV σE) (gaugeL2 b bm Λ matter (g ∘ σV) ψ) =
      gaugeL2 b bm Λ matter g (relabelL2 (siteEquiv σV σE) ψ) := by
  have h1 : Φ ((siteSystem b bm Λ matter).gauge (g ∘ σV)).val =
      ((siteSystem b bm Λ matter).gauge g).val := by
    refine ((isSiteProduct_gauge (g ∘ σV)).relabel (siteEquiv σV σE) fun s ↦ ?_).unique
      (isSiteProduct_gauge g)
    rcases s with e | v
    · change (leftHom D (g (Λ.src (σE e))) * rightHom D (g (Λ.dst (σE e)))).rTensor Mm =
        (leftHom D (g (σV (Λ.src e))) * rightHom D (g (σV (Λ.dst e)))).rTensor Mm
      rw [h.src, h.dst]
    · change ((matter (σV v)).charge (g (σV v))).val.lTensor (Space D) =
        ((matter v).charge (g (σV v))).val.lTensor (Space D)
      rw [hm]
  have h6 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM g
  rw [← h1] at h6
  rw [gaugeL2, relabelL2_extendL2 _ (isL2Bounded_gauge hl hr hM _) h6, h1, gaugeL2]

/-- **A symmetry of the lattice preserves the physical states.** -/
theorem relabelL2_mem_physicalSubspace {o : κ} {μ₀ : m} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    relabelL2 (siteEquiv σV σE) ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · rw [← h.relabelL2_gaugeL2 hm hl hr hM, hψ.1]
  · rw [relabelL2_apply]
    refine hψ.2 _ ((siteEquiv σV σE).symm s) ?_
    rcases s with e | v
    · have h1 : (k ∘ siteEquiv σV σE) (.inl (σE.symm e)) = k (.inl e) :=
        congrArg (fun e ↦ k (.inl e)) (σE.apply_symm_apply e)
      change idleValue o μ₀ (Sum.inl (σE.symm e)) _ ≠ 1
      simp only [idleValue, Sum.elim_inl] at hk ⊢
      rwa [h1]
    · have h1 : (k ∘ siteEquiv σV σE) (.inr (σV.symm v)) = k (.inr v) :=
        congrArg (fun v ↦ k (.inr v)) (σV.apply_symm_apply v)
      change idleValue o μ₀ (Sum.inr (σV.symm v)) _ ≠ 1
      simp only [idleValue, Sum.elim_inr] at hk ⊢
      rwa [h1]

omit hl hr [Fintype V] in
/-- **A symmetry of the lattice preserves the sum of the bounded terms.** -/
theorem relabelL2_sum_latticeTerm [Finite V] [Fintype Pq] (hΛ : IsSquareLattice Λ pl) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {β : Pq → ℂ} {t : E → ℂ}
    (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    relabelL2 (siteEquiv σV σE) ((∑ p, latticeTerm b bm Λ pl matter β t p) ψ) =
      (∑ p, latticeTerm b bm Λ pl matter β t p) (relabelL2 (siteEquiv σV σE) ψ) := by
  have := Fintype.ofFinite V
  rw [_root_.sum_apply, _root_.sum_apply, map_sum,
    ← Equiv.sum_comp (Equiv.sumCongr σP σE) fun p ↦ latticeTerm b bm Λ pl matter β t p _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hz : Sum.elim β t (Equiv.sumCongr σP σE p) = Sum.elim β t p := by
    rcases p with p | e
    exacts [hβ p, ht e]
  have h1 := isSiteTerm_loopEnd (bm := bm) (matter := matter) hΛ hf hM
  obtain ⟨h2, h3⟩ := h.conj_loopEnd (b := b) (bm := bm) hm p
  have h4 : Φ (Sum.elim β t p • loopEnd b bm Λ pl matter p +
      star (Sum.elim β t p) • loopEndAdjoint b bm Λ pl matter p) =
        Sum.elim β t p • loopEnd b bm Λ pl matter (Equiv.sumCongr σP σE p) +
          star (Sum.elim β t p) • loopEndAdjoint b bm Λ pl matter (Equiv.sumCongr σP σE p) := by
    rw [map_add, map_smul, map_smul, h2, h3]
  have h5 := (h1 (Equiv.sumCongr σP σE p)).isL2Bounded_smul_add (Sum.elim β t p)
  rw [← h4] at h5
  rw [latticeTerm, latticeTerm, couplingTerm, couplingTerm, hermitianTerm, hermitianTerm, hz,
    relabelL2_extendL2 _ ((h1 p).isL2Bounded_smul_add _) h5, h4]

end IsLatticeSymmetry

end MatterLattice

end YangMills

end LGT

end
