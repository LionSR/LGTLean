/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.YangMills.LocalInteraction
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.Reduction.ChirpedGaussLaw
import LGTLean.Reduction.GroundStateSymmetry
import LGTLean.Reduction.SiteTerms

/-!
# A compact gauge group with matter, with the links and the vertices as sites

Let `Λ` be a finite lattice, `D` a matrix representation of a group `G`, `b` a basis of the
representative functions `Space D` indexed by `κ`, and `Mm` a space of matter states with a basis
`bm` indexed by `m`. The matter operators at different vertices **commute** (spins, hard-core
bosons). The sites are the links and the vertices, `E ⊕ V`.

**Idle factors.** The theorems on local Hamiltonians use the same set of states for all sites. So
every site gets the states `Space D ⊗ Mm`, with the basis indexed by `κ × m`: a link uses the first
factor and a vertex the second. The other factor is idle: no term of the interaction acts on it. The
gauge system on this space is `LGT.YangMills.MatterSites.siteSystem`. It is a `LGT.GaugeSystem`, so
that the Wilson loops, the hopping terms, the gauge transformations and their commutation relations
are those of the general theory.

## Main results

* `LGT.YangMills.MatterSites.isSiteTerm_wilsonLoop`: the Wilson loop of a path that visits `ℓ`
  different links is a sum of `N^(ℓ + 1)` products of contractions, has norm at most `N`, and raises
  the height of every site by at most one.
* `LGT.YangMills.MatterSites.isSiteTerm_hopping`: the hopping term `ψ†_x U_e ψ_y` of a link is a sum
  of `N²` products, has norm at most `N`, and raises the heights by at most one.
* `LGT.YangMills.MatterSites.gaugeL2_isometry`,
  `LGT.YangMills.MatterSites.commute_gaugeL2_hermitianTerm`,
  `LGT.YangMills.MatterSites.cut_gaugeL2`: the gauge transformations are isometries that commute
  with these terms and with the energies of the sites.
* `LGT.YangMills.MatterSites.eq_zero_of_idleSign`: a vector fixed by the signs of the idle factors
  has all idle factors in their idle states.

**Hypotheses on the matter** (`LGT.YangMills.MatterSites.IsUnitaryMatter`): the gauge group acts by
unitary operators, `ψ†_a` is the adjoint of `ψ_a`, and both are contractions, in the form of
`ManyBody.HasDefect`. The operators at different vertices commute here; for fermions see
`LGTLean/Models/YangMills/FermionSites.lean`.
-/

open ManyBody MeasureTheory LGT.LocalCutoff
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E]

/-! ### The gauge system -/

section System

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)

variable (V) in
/-- An operator of the gauge field on the link `e`. -/
def linkAlg (e : E) : Module.End ℂ (Space D) →ₐ[ℂ] Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  (siteAction (b.tensorProduct bm) (.inl e)).comp (Module.End.rTensorAlgHom ℂ (Space D) Mm)

variable (E) in
/-- A matter operator at the vertex `v`. -/
def matterAlg (v : V) : Module.End ℂ Mm →ₐ[ℂ] Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  (siteAction (b.tensorProduct bm) (.inr v)).comp (Module.End.lTensorAlgHom ℂ Mm (Space D))

theorem commute_linkAlg {e e' : E} (h : e ≠ e') (A B : Module.End ℂ (Space D)) :
    Commute (linkAlg V b bm e A) (linkAlg V b bm e' B) := by
  rw [linkAlg, linkAlg, AlgHom.comp_apply, AlgHom.comp_apply]
  exact commute_siteAction _ (fun h' ↦ h (Sum.inl_injective h')) _ _

theorem commute_matterAlg {v v' : V} (h : v ≠ v') (A B : Module.End ℂ Mm) :
    Commute (matterAlg E b bm v A) (matterAlg E b bm v' B) := by
  rw [matterAlg, matterAlg, AlgHom.comp_apply, AlgHom.comp_apply]
  exact commute_siteAction _ (fun h' ↦ h (Sum.inr_injective h')) _ _

theorem commute_linkAlg_matterAlg (e : E) (v : V) (A : Module.End ℂ (Space D))
    (B : Module.End ℂ Mm) : Commute (linkAlg V b bm e A) (matterAlg E b bm v B) := by
  rw [linkAlg, matterAlg, AlgHom.comp_apply, AlgHom.comp_apply]
  exact commute_siteAction _ Sum.inl_ne_inr _ _

/-- **The gauge theory with matter on the sites `E ⊕ V`**, every site with the states
`Space D ⊗ Mm`, of which one factor is idle. -/
def siteSystem (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) :
    GaugeSystem Λ D (fun _ : E ↦ Module.End ℂ (Space D)) (fun _ : V ↦ Module.End ℂ Mm)
      (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) where
  linkEmb := linkAlg V b bm
  matterEmb := matterAlg E b bm
  link _ := gaugeLink D
  matter := matter
  link_commute _ _ h := commute_linkAlg b bm h
  matter_commute _ _ h := commute_matterAlg b bm h
  link_matter_commute := commute_linkAlg_matterAlg b bm

variable {b bm}

theorem isAdjoint_linkAlg (e : E) {A A' : Module.End ℂ (Space D)} (h : IsAdjoint b A A') :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) (linkAlg V b bm e A) (linkAlg V b bm e A') :=
  (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).isAdjoint (h.rTensor bm)

theorem isAdjoint_matterAlg (v : V) {A A' : Module.End ℂ Mm} (h : IsAdjoint bm A A') :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) (matterAlg E b bm v A) (matterAlg E b bm v A') :=
  (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).isAdjoint h.lTensor

variable [Fintype V] [Fintype E]

theorem isProductSum_linkAlg (e : E) {A A' : Module.End ℂ (Space D)} (h : HasDefect b A A') :
    IsProductSum {Sum.inl e} (linkAlg V b bm e A) 1 :=
  (h.map (b' := b.tensorProduct bm) (Module.End.rTensorAlgHom ℂ (Space D) Mm)
    fun h ↦ h.rTensor bm).isProductSum _

theorem isProductSum_matterAlg (v : V) {A A' : Module.End ℂ Mm} (h : HasDefect bm A A') :
    IsProductSum {Sum.inr v} (matterAlg E b bm v A) 1 :=
  (h.map (b' := b.tensorProduct bm) (Module.End.lTensorAlgHom ℂ Mm (Space D))
    fun h ↦ h.lTensor).isProductSum _

omit [Fintype V] [Fintype E] in
/-- An operator of the gauge field raises the height of its link as on the link, and no other. -/
theorem raisesBy_linkAlg {f : κ → ℕ} {j : ℕ} (e : E) {A : Module.End ℂ (Space D)}
    (h : RaisesBy b f j A) (s : E ⊕ V) :
    RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k s).1) (if s = .inl e then j else 0)
      (linkAlg V b bm e A) := by
  classical
  split_ifs with hs
  · subst hs
    refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).raisesBy
      (f := fun x : κ × m ↦ f x.1) (A := A.rTensor Mm) ?_
    rintro ⟨k, μ⟩ ⟨l, ν⟩ hkl
    refine h k l fun h0 ↦ hkl ?_
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, h0]
    simp
  · exact (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).raisesBy_zero
      (f := fun k ↦ f (k s).1) (fun k a ↦ by rw [Function.update_of_ne hs]) _

omit [Fintype V] [Fintype E] in
/-- A matter operator raises no height. -/
theorem raisesBy_matterAlg {f : κ → ℕ} (v : V) (A : Module.End ℂ Mm) (s : E ⊕ V) :
    RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k s).1) 0 (matterAlg E b bm v A) := by
  classical
  by_cases hs : s = .inr v
  · subst hs
    refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).raisesBy
      (f := fun x : κ × m ↦ f x.1) (A := A.lTensor (Space D)) ?_
    rintro ⟨k, μ⟩ ⟨l, ν⟩ hkl
    by_cases hkl' : k = l
    · simp [hkl']
    · refine (hkl ?_).elim
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
        Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, Finsupp.single_apply,
        ite_eq_right (Ne.symm hkl')]
      simp
  · exact (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).raisesBy_zero
      (f := fun k ↦ f (k s).1) (fun k a ↦ by rw [Function.update_of_ne hs]) _

end System

/-! ### The matter -/

/-- **Unitary matter**, in the inner product in which the basis `bm` is orthonormal: the gauge group
acts by unitary operators, and the creation and annihilation operators are contractions and each
other's adjoints. -/
structure IsUnitaryMatter (bm : Module.Basis m ℂ Mm) (M : Matter D (Module.End ℂ Mm)) : Prop where
  /-- The gauge transformations of the matter are unitary. -/
  charge : ∀ g, IsAdjoint bm (M.charge g).val (M.charge g⁻¹).val
  /-- The annihilation operators. -/
  annihilation : ∀ a, HasDefect bm (M.ψ a) (M.ψdag a)
  /-- The creation operators. -/
  creation : ∀ a, HasDefect bm (M.ψdag a) (M.ψ a)

/-! ### The terms -/

section Terms

variable [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {f : κ → ℕ}
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

local notation "𝐒" => siteSystem b bm Λ matter

include hU

omit [Fintype V] [Fintype E] in
theorem isAdjoint_wilsonLine {x y : V} (p : Λ.Path x y) : ∀ i j,
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).wilsonLine p i j)
      ((𝐒).wilsonLine p.reverse j i) := by
  have hmul {W₁ W₁' W₂ W₂' : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))}
      (h1 : ∀ i j, IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) (W₁ i j) (W₁' j i))
      (h2 : ∀ i j, IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) (W₂ i j) (W₂' j i)) (i j : n) :
      IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) ((W₁ * W₂) i j) ((W₂' * W₁') j i) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact .sum _ fun k _ ↦ (h1 i k).mul (h2 k j)
  induction p with
  | nil v =>
    intro i j
    change IsAdjoint _ ((1 : Matrix n n _) i j) ((1 : Matrix n n _) j i)
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact .one
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
      intro x y; simp
  | forward e p ih =>
    rw [GaugeSystem.wilsonLine_reverse_forward, GaugeSystem.wilsonLine_forward]
    exact hmul (fun i j ↦ isAdjoint_linkAlg e (hU.isAdjoint i j)) ih
  | backward e p ih =>
    rw [GaugeSystem.wilsonLine_reverse_backward, GaugeSystem.wilsonLine_backward]
    exact hmul (fun i j ↦ isAdjoint_linkAlg e (hU.isAdjoint j i).symm) ih

omit hU [Fintype V] [Fintype E] [DecidableEq V] in
theorem mem_map_steps_of_mem_links {x y : V} (p : Λ.Path x y) {e : E} (h : e ∈ p.links) :
    e ∈ p.steps.map Prod.fst := by
  induction p with
  | nil v => exact absurd h (Finset.notMem_empty e)
  | forward e' p ih =>
    rcases Finset.mem_insert.1 h with rfl | h
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (ih h)]
  | backward e' p ih =>
    rcases Finset.mem_insert.1 h with rfl | h
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (ih h)]

/-- **An entry of a Wilson line** along `ℓ` different links is a sum of `N^ℓ` products of
contractions of these links. -/
theorem isProductSum_wilsonLine {x y : V} (p : Λ.Path x y) (hp : (p.steps.map Prod.fst).Nodup) :
    ∀ i j, IsProductSum (p.links.map Function.Embedding.inl) ((𝐒).wilsonLine p i j)
      (Fintype.card n ^ p.length) := by
  classical
  have hone : ∀ (S : Finset (E ⊕ V)) (i j : n), IsProductSum S
      ((1 : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))) i j) 1 := fun S i j ↦ by
    have h1 : IsProductSum S (1 : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) 1 :=
      ⟨⟨1, zero_le_one, .one⟩, by
        rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
        exact HasSiteProducts.one.mono (Finset.empty_subset _) le_rfl le_rfl⟩
    by_cases hij : i = j
    · subst hij; rwa [Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hij]
      have h2 := IsProductSum.sum (∅ : Finset Unit) (A := fun _ ↦ (0 : Module.End ℂ
        ((E ⊕ V → κ × m) →₀ ℂ))) (S := S) (N := 1) fun i hi ↦ absurd hi (Finset.notMem_empty i)
      rw [Finset.sum_empty] at h2
      exact h2.mono subset_rfl (by simp)
  have hstep : ∀ (e : E) {W : Matrix n n (Module.End ℂ (Space D))}
      {L : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))} {S : Finset E} {N : ℕ},
      e ∉ S → (∀ i j, ∃ A', HasDefect b (W i j) A') →
      (∀ i j, IsProductSum (S.map Function.Embedding.inl) (L i j) N) → ∀ i j,
        IsProductSum ((insert e S).map Function.Embedding.inl)
          (((linkAlg V b bm e).mapMatrix W * L) i j) (Fintype.card n * N) :=
    fun e W L S N he hW hL i j ↦ by
      rw [Matrix.mul_apply, ← Finset.card_univ]
      refine .sum _ fun k _ ↦ ?_
      obtain ⟨A', hA⟩ := hW i k
      have h1 := (isProductSum_linkAlg (V := V) (bm := bm) e hA).mul (hL k j)
        (Finset.disjoint_singleton_left.2 fun h ↦ by
          obtain ⟨e', he', h⟩ := Finset.mem_map.1 h
          exact he (Sum.inl_injective h ▸ he'))
      refine h1.mono ?_ (one_mul N).le
      rw [Finset.map_insert]
      rfl
  induction p with
  | nil v => exact fun i j ↦ hone _ i j
  | forward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    rw [Lattice.Path.length, pow_succ']
    refine hstep e (W := linkU D) (fun h ↦ hp.1 ?_)
      (fun i j ↦ ⟨_, HasDefect.of_unitary hU.isAdjoint hU.inv_mul i j⟩) (ih hp.2)
    exact mem_map_steps_of_mem_links p h
  | backward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    rw [Lattice.Path.length, pow_succ']
    refine hstep e (W := linkUrev D) (fun h ↦ hp.1 ?_)
      (fun i j ↦ ⟨_, HasDefect.of_unitary hU.symm.isAdjoint hU.mul_inv i j⟩) (ih hp.2)
    exact mem_map_steps_of_mem_links p h

omit [Fintype V] [Fintype E] in
theorem raisesBy_wilsonLine {x y : V} (p : Λ.Path x y) (s : E ⊕ V) : ∀ i j,
    RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k s).1)
      ((p.steps.map fun t ↦ (Sum.inl t.1 : E ⊕ V)).count s) ((𝐒).wilsonLine p i j) := by
  induction p with
  | nil v =>
    intro i j
    change RaisesBy _ _ 0 ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact .one
    · rw [Matrix.one_apply_ne hij]; exact .zero
  | forward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.count_cons, add_comm]
    refine RaisesBy.matrix_mul (fun i j ↦ ?_) ih
    refine (raisesBy_linkAlg (V := V) (bm := bm) e (hU.raisesBy i j) s).mono (le_of_eq ?_)
    by_cases h : s = .inl e
    · subst h; simp
    · simp [h, Ne.symm h]
  | backward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.count_cons, add_comm]
    refine RaisesBy.matrix_mul (fun i j ↦ ?_) ih
    refine (raisesBy_linkAlg (V := V) (bm := bm) e (hU.raisesBy_inv i j) s).mono (le_of_eq ?_)
    by_cases h : s = .inl e
    · subst h; simp
    · simp [h, Ne.symm h]

/-- **The Wilson loop of a path that visits no link twice** is a term made of operators on single
links. -/
theorem isSiteTerm_wilsonLoop {x : V} (p : Λ.Path x x) (hp : (p.steps.map Prod.fst).Nodup) :
    IsSiteTerm (fun a : κ × m ↦ f a.1) (p.links.map Function.Embedding.inl) ((𝐒).wilsonLoop p)
      ((𝐒).wilsonLoop p.reverse) (Fintype.card n) (Fintype.card n * Fintype.card n ^ p.length) := by
  classical
  have hinv : ∀ e, ((𝐒).link e).IsInvertible := fun _ ↦ gaugeLink_isInvertible D
  have hrev : (p.reverse.steps.map Prod.fst) = (p.steps.map Prod.fst).reverse := by
    rw [Lattice.Path.steps_reverse, List.map_reverse, List.map_map]
    rfl
  have hprev : (p.reverse.steps.map Prod.fst).Nodup := by
    rw [hrev]
    exact List.nodup_reverse.2 hp
  have hlinks : p.reverse.links = p.links := Lattice.Path.links_reverse p
  have hlen : p.reverse.length = p.length := Lattice.Path.length_reverse p
  have hraise : ∀ (q : Λ.Path x x), (q.steps.map Prod.fst).Nodup → ∀ s,
      RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k s).1) 1 ((𝐒).wilsonLoop q) :=
    fun q hq s ↦ .sum _ fun i _ ↦ (raisesBy_wilsonLine hU q s i i).mono <| by
      refine List.nodup_iff_count_le_one.1 ?_ s
      have h1 := hq.map (f := (Sum.inl : E → E ⊕ V)) Sum.inl_injective
      rwa [List.map_map] at h1
  have hsum : ∀ (q : Λ.Path x x), (q.steps.map Prod.fst).Nodup →
      IsProductSum (q.links.map Function.Embedding.inl) ((𝐒).wilsonLoop q)
        (Fintype.card n * Fintype.card n ^ q.length) := fun q hq ↦ by
    rw [← Finset.card_univ (α := n)]
    exact .sum _ fun i _ ↦ by
      rw [Finset.card_univ]
      exact isProductSum_wilsonLine hU q hq i i
  exact
    { isAdjoint := .sum _ fun i _ ↦ isAdjoint_wilsonLine hU p i i
      nonneg := Nat.cast_nonneg _
      isL2Bounded := isL2Bounded_trace (isAdjoint_wilsonLine hU p)
        ((𝐒).wilsonLine_reverse_mul hinv p)
      products := hsum p hp
      products_adjoint := by
        have h1 := hsum p.reverse hprev
        rwa [hlinks, hlen] at h1
      raisesBy := hraise p hp
      raisesBy_adjoint := hraise p.reverse hprev }

omit hU [Fintype V] [Fintype E] in
/-- The path along one link, and the same path backwards. -/
theorem hopping_forward_nil (e : E) : (𝐒).hopping (.forward e (.nil _)) =
    ∑ i, matterAlg E b bm (Λ.src e) ((matter (Λ.src e)).ψdag i) * ∑ j,
      linkAlg V b bm e (linkU D i j) * matterAlg E b bm (Λ.dst e) ((matter (Λ.dst e)).ψ j) := by
  rw [GaugeSystem.hopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil, mul_one]
  rfl

omit hU [Fintype V] [Fintype E] in
theorem hopping_backward_nil (e : E) : (𝐒).hopping (.backward e (.nil _)) =
    ∑ i, matterAlg E b bm (Λ.dst e) ((matter (Λ.dst e)).ψdag i) * ∑ j,
      linkAlg V b bm e (linkUrev D i j) * matterAlg E b bm (Λ.src e) ((matter (Λ.src e)).ψ j) := by
  rw [GaugeSystem.hopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil, mul_one]
  rfl

/-- The sites of the hopping term of a link: the link and its two ends. -/
def hopSites (Λ : Lattice V E) (e : E) : Finset (E ⊕ V) :=
  {.inr (Λ.src e), .inl e, .inr (Λ.dst e)}

/-- The sites of a term. -/
def fermionSites {Pq : Type*} {Λ : Lattice V E} (plaq : Pq → Σ x : V, Λ.Path x x) :
    Pq ⊕ E → Finset (E ⊕ V) :=
  Sum.elim (fun p ↦ (plaq p).2.links.map Function.Embedding.inl) (hopSites Λ)

/-- **The hopping term of a link** `ψ†_x U_e ψ_y` is a term made of operators on single sites. -/
theorem isSiteTerm_hopping (hM : ∀ v, IsUnitaryMatter bm (matter v)) (e : E)
    (he : Λ.src e ≠ Λ.dst e) :
    IsSiteTerm (fun a : κ × m ↦ f a.1) (hopSites Λ e) ((𝐒).hopping (.forward e (.nil _)))
      ((𝐒).hopping (.backward e (.nil _))) (Fintype.card n)
        (Fintype.card n * Fintype.card n) := by
  classical
  -- sums of products over three different sites
  have key : ∀ {v w : V}, v ≠ w → ∀ {A : n → Module.End ℂ Mm} {B : n → Module.End ℂ Mm}
      {W W' : Matrix n n (Module.End ℂ (Space D))}, (∀ i, ∃ A', HasDefect bm (A i) A') →
      (∀ i, ∃ B', HasDefect bm (B i) B') → (∀ i j, IsAdjoint b (W i j) (W' j i)) → W' * W = 1 →
      (∀ i j, RaisesBy b f 1 (W i j)) →
      let X := ∑ i, matterAlg E b bm v (A i) * ∑ j,
        linkAlg V b bm e (W i j) * matterAlg E b bm w (B j)
      IsProductSum {.inr v, .inl e, .inr w} X (Fintype.card n * Fintype.card n) ∧
        ∀ s, RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k s).1) 1 X := by
    intro v w hvw A B W W' hA hB hW hW1 hWr X
    constructor
    · have h1 : IsProductSum {.inr v, .inl e, .inr w} X
          ((Finset.univ : Finset n).card * (1 * ((Finset.univ : Finset n).card * (1 * 1)))) := by
        refine .sum _ fun i _ ↦ ?_
        obtain ⟨A', hA'⟩ := hA i
        refine ((isProductSum_matterAlg (E := E) (b := b) v hA').mul (.sum _ fun j _ ↦ ?_) ?_).mono
          (S := {Sum.inr v} ∪ {.inl e, .inr w}) (Finset.insert_eq _ _).symm.subset le_rfl
        · obtain ⟨B', hB'⟩ := hB j
          exact (isProductSum_linkAlg e (.of_unitary hW hW1 i j)).mul (isProductSum_matterAlg w hB')
            (by simp)
        · simp [hvw]
      simpa using h1
    · refine fun s ↦ .sum _ fun i _ ↦ (raisesBy_matterAlg v (A i) s).mul_zero_left
        (.sum _ fun j _ ↦ ?_)
      refine ((raisesBy_linkAlg (V := V) (bm := bm) e (hWr i j) s).mul
        (raisesBy_matterAlg w (B j) s)).mono ?_
      split_ifs <;> simp
  set x := Λ.src e with hx
  set y := Λ.dst e with hy
  obtain ⟨h1, h2⟩ := key he (fun i ↦ ⟨_, (hM x).creation i⟩)
    (fun i ↦ ⟨_, (hM y).annihilation i⟩) hU.isAdjoint hU.inv_mul hU.raisesBy
  obtain ⟨h3, h4⟩ := key he.symm (fun i ↦ ⟨_, (hM y).creation i⟩)
    (fun i ↦ ⟨_, (hM x).annihilation i⟩) hU.symm.isAdjoint hU.mul_inv hU.raisesBy_inv
  refine ⟨?_, Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hopping_forward_nil, hopping_backward_nil]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ matterAlg E b bm (Λ.dst e) ((matter (Λ.dst e)).ψdag i) *
      (linkAlg V b bm e (linkUrev D i j) * matterAlg E b bm (Λ.src e) ((matter (Λ.src e)).ψ j)))]
    refine .sum _ fun i _ ↦ .sum _ fun j _ ↦ ?_
    have h5 := (isAdjoint_matterAlg (E := E) (b := b) x ((hM x).creation i).isAdjoint).mul
      ((isAdjoint_linkAlg (V := V) (bm := bm) e (hU.isAdjoint i j)).mul
        (isAdjoint_matterAlg (E := E) (b := b) y ((hM y).annihilation j).isAdjoint))
    rwa [mul_assoc] at h5
  · refine isL2Bounded_dotProduct_mulVec (isAdjoint_wilsonLine hU _)
      ((𝐒).wilsonLine_reverse_mul (fun _ ↦ gaugeLink_isInvertible D) _) (fun i ↦ ?_) fun i ↦ ?_
    · exact (((hM (Λ.src e)).creation i).map (b' := configBasisL2 (E ⊕ V) (κ × m))
        (matterAlg E b bm (Λ.src e)) (isAdjoint_matterAlg _)).isL2Bounded
    · exact (((hM (Λ.dst e)).annihilation i).map (b' := configBasisL2 (E ⊕ V) (κ × m))
        (matterAlg E b bm (Λ.dst e)) (isAdjoint_matterAlg _)).isL2Bounded
  · rw [hopping_forward_nil]; exact h1
  · rw [hopping_backward_nil]
    exact h3.mono (by intro s; simp only [hopSites, Finset.mem_insert, Finset.mem_singleton]; tauto)
      le_rfl
  · rw [hopping_forward_nil]; exact h2
  · rw [hopping_backward_nil]; exact h4

end Terms

/-! ### The gauge transformations -/

section Gauge

variable [Fintype V] [Fintype E] (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
  (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))

local notation "𝐒" => siteSystem b bm Λ matter

/-- **The gauge transformation `g`** on the square-summable functions of the configurations. -/
def gaugeL2 (g : V → G) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).gauge g).val

variable {b bm Λ matter}

/-- Gauge transformations lie in every submonoid that contains those of the links and of the
matter. -/
theorem gauge_mem_submonoid (N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)))
    (hl : ∀ e g h, linkAlg V b bm e (leftHom D g * rightHom D h) ∈ N)
    (hm : ∀ v g, matterAlg E b bm v ((matter v).charge g).val ∈ N) (g : V → G) :
    ((𝐒).gauge g).val ∈ N := by
  rw [GaugeSystem.coe_gauge]
  refine mul_mem ?_ ?_
  · exact Submonoid.noncommProd_mem N Finset.univ
      (fun e ↦ (𝐒).linkUnitHom e ((𝐒).linkAct e g))
      (fun _ _ _ _ h ↦ (𝐒).linkUnitHom_pairwise h _ _) fun e _ ↦ hl e _ _
  · exact Submonoid.noncommProd_mem N Finset.univ
      (fun v ↦ (𝐒).matterUnitHom v ((𝐒).matterAct v g))
      (fun _ _ _ _ h ↦ (𝐒).matterUnitHom_pairwise h _ _) fun v _ ↦ hm v _

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem gauge_mem_isometrySubmonoid (g : V → G) :
    ((𝐒).gauge g).val ∈ isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) := by
  refine gauge_mem_submonoid _ (fun e g h ↦ ?_) (fun v g ↦ ?_) g
  · rw [map_mul]
    exact mul_mem ((isAdjoint_linkAlg e (hl g)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
      ((isAdjoint_linkAlg e (hr h)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
  · exact (isAdjoint_matterAlg v ((hM v).charge g)).mem_isometrySubmonoid
      (by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        map_one])

theorem isL2Bounded_gauge (g : V → G) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).gauge g).val 1 :=
  isL2Bounded_of_mem_isometrySubmonoid (gauge_mem_isometrySubmonoid hl hr hM g)

/-- **The gauge transformations are isometries.** -/
theorem gaugeL2_isometry (g : V → G) (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪gaugeL2 b bm Λ matter g ψ, gaugeL2 b bm Λ matter g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  refine (denseRange_toL2 (configBasisL2 (E ⊕ V) (κ × m))).induction_on₂
    (p := fun ψ φ ↦ ⟪gaugeL2 b bm Λ matter g ψ, gaugeL2 b bm Λ matter g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) ψ φ
  rw [gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM g),
    extendL2_toL2 (isL2Bounded_gauge hl hr hM g), inner_toL2, inner_toL2]
  exact gauge_mem_isometrySubmonoid hl hr hM g x y

/-- **The gauge transformations commute with the gauge-invariant terms.** -/
theorem commute_gaugeL2_hermitianTerm {X X' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {f : κ × m → ℕ}
    {S : Finset (E ⊕ V)} {C : ℝ} {N : ℕ} (h : IsSiteTerm f S X X' C N) (z : ℂ) (g : V → G)
    (hX : conjAlgEquiv ℂ ((𝐒).gauge g) X = X) (hX' : conjAlgEquiv ℂ ((𝐒).gauge g) X' = X') :
    Commute (gaugeL2 b bm Λ matter g) (hermitianTerm z X X') := by
  have h1 := isL2Bounded_gauge (Λ := Λ) (matter := matter) hl hr hM g
  have h2 := h.isL2Bounded_smul_add z
  have h3 : Commute ((𝐒).gauge g).val (z • X + star z • X') :=
    ((commute_of_conjAlgEquiv_apply_eq hX).smul_right z).add_right
      ((commute_of_conjAlgEquiv_apply_eq hX').smul_right _)
  have h4 : 0 ≤ 2 * C * ‖z‖ := mul_nonneg (mul_nonneg zero_le_two h.nonneg) (norm_nonneg z)
  rw [Commute, SemiconjBy, gaugeL2, hermitianTerm, ← extendL2_mul zero_le_one h1 h2, h3.eq,
    extendL2_mul h4 h2 h1]

/-- **The gauge transformations fix the state without flux and with the matter in an invariant
state.** -/
theorem gaugeL2_vacuum {o : κ} (ho : ∃ r, b o = algebraMap ℂ (Space D) r) {μ₀ : m}
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) (g : V → G) :
    gaugeL2 b bm Λ matter g (ketL2 fun _ ↦ (o, μ₀)) = ketL2 fun _ ↦ (o, μ₀) := by
  set x := configBasisL2 (E ⊕ V) (κ × m) fun _ ↦ (o, μ₀) with hx
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A | A x = x}
      one_mem' := rfl
      mul_mem' := fun {A B} hA hB ↦ by
        change A (B x) = x
        rw [show B x = x from hB, show A x = x from hA] }
  have hsite : ∀ (s : E ⊕ V) (A : Module.End ℂ (Space D ⊗[ℂ] Mm)),
      A (b o ⊗ₜ[ℂ] bm μ₀) = b o ⊗ₜ[ℂ] bm μ₀ → siteAction (b.tensorProduct bm) s A x = x := by
    intro s A hA
    rw [hx, siteAction_basis, Module.Basis.tensorProduct_apply, hA,
      ← Module.Basis.tensorProduct_apply, placeSite_basis, Function.update_eq_self_iff.2 rfl]
  have h1 : ((𝐒).gauge g).val ∈ N := by
    refine gauge_mem_submonoid (Λ := Λ) (matter := matter) N (fun e g h ↦ hsite _ _ ?_)
      (fun v g ↦ hsite _ _ ?_) g
    · obtain ⟨r, hr⟩ := ho
      change (leftHom D g * rightHom D h) (b o) ⊗ₜ[ℂ] bm μ₀ = _
      congr 1
      rw [hr]
      exact RepFunctions.ext fun x ↦ rfl
    · change b o ⊗ₜ[ℂ] ((matter v).charge g).val (bm μ₀) = _
      rw [hμ]
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM g)]
  exact congrArg _ h1

/-- **The gauge transformations commute with the energies of the sites**, for energies of the form
`w_s ev(k) + r_s(μ)` with `ev` the eigenvalues of the Casimir operator, if the energy `r_v` of the
matter at a vertex is gauge invariant. -/
theorem cut_gaugeL2 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (w : E ⊕ V → ℝ) (r : E ⊕ V → m → ℝ)
    (hmass : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd bm fun μ ↦ (r (.inr v) μ : ℂ))) (g : V → G) (c : ℝ)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    FluxTail.cut {k : E ⊕ V → κ × m | ∑ s, (w s * ev (k s).1 + r s (k s).2) = c}
        (gaugeL2 b bm Λ matter g ψ) =
      gaugeL2 b bm Λ matter g
        (FluxTail.cut {k | ∑ s, (w s * ev (k s).1 + r s (k s).2) = c} ψ) := by
  classical
  let Y : E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Mm) := fun s ↦
    (w s : ℂ) • (casimir T).rTensor Mm + (diagonalEnd bm fun μ ↦ (r s μ : ℂ)).lTensor (Space D)
  let H : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
    ∑ s, siteAction (b.tensorProduct bm) s (Y s)
  have hlr : ∀ (A : Module.End ℂ (Space D)) (B : Module.End ℂ Mm),
      Commute (A.rTensor Mm) (B.lTensor (Space D)) := fun A B ↦ by
    rw [Commute, SemiconjBy]
    exact TensorProduct.ext' fun x y ↦ rfl
  have hY : ∀ s (a : κ × m), Y s (b.tensorProduct bm a) =
      ((w s * ev a.1 + r s a.2 : ℝ) : ℂ) • b.tensorProduct bm a := fun s a ↦ by
    rw [Module.Basis.tensorProduct_apply]
    change (w s : ℂ) • (casimir T (b a.1) ⊗ₜ[ℂ] bm a.2) +
      b a.1 ⊗ₜ[ℂ] (diagonalEnd bm fun μ ↦ (r s μ : ℂ)) (bm a.2) = _
    rw [hev, diagonalEnd_basis, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
      ← TensorProduct.smul_tmul', ← add_smul]
    push_cast
    rfl
  have hH : ∀ k, H (configBasisL2 (E ⊕ V) (κ × m) k) =
      ((∑ s, (w s * ev (k s).1 + r s (k s).2) : ℝ) : ℂ) • configBasisL2 (E ⊕ V) (κ × m) k :=
    fun k ↦ by
      rw [LinearMap.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun s _ ↦
        (isFactorAction_siteAction (b.tensorProduct bm) s).apply_of_eigen (hY s) k
  have hcomm : Commute H ((𝐒).gauge g).val := by
    refine .sum_left _ _ _ fun s _ ↦ ?_
    have h1 : ((𝐒).gauge g).val ∈
        Submonoid.centralizer {siteAction (b.tensorProduct bm) s (Y s)} := by
      refine gauge_mem_submonoid _ (fun e g h ↦ ?_) (fun v g ↦ ?_) g
      · refine Submonoid.mem_centralizer_iff.2 ?_
        rintro _ rfl
        by_cases hs : s = .inl e
        · subst hs
          have h2 : Commute (casimir T) (leftHom D g * rightHom D h) :=
            (commute_casimir_leftHom hT g).mul_right (commute_casimir_rightHom T h)
          have h3 : Commute (Y (.inl e)) ((leftHom D g * rightHom D h).rTensor Mm) :=
            ((h2.map (Module.End.rTensorAlgHom ℂ (Space D) Mm)).smul_left _).add_left
              (hlr _ _).symm
          exact (h3.map (siteAction (b.tensorProduct bm) (Sum.inl e))).eq
        · exact (commute_siteAction _ hs _ _).eq
      · refine Submonoid.mem_centralizer_iff.2 ?_
        rintro _ rfl
        by_cases hs : s = .inr v
        · subst hs
          have h3 : Commute (Y (.inr v)) (((matter v).charge g).val.lTensor (Space D)) :=
            ((hlr _ _).smul_left _).add_left
              ((hmass v g).symm.map (Module.End.lTensorAlgHom ℂ Mm (Space D)))
          exact (h3.map (siteAction (b.tensorProduct bm) (Sum.inr v))).eq
        · exact (commute_siteAction _ hs _ _).eq
    exact Submonoid.mem_centralizer_iff.1 h1 _ rfl
  refine cut_extendL2 (isL2Bounded_gauge hl hr hM g) (fun k k' h ↦ ?_) ψ
  have h1 := repr_apply_of_eigenbasis (configBasisL2 (E ⊕ V) (κ × m)) hH
    (((𝐒).gauge g).val (configBasisL2 (E ⊕ V) (κ × m) k)) k'
  rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hH, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 := Complex.ofReal_injective (mul_right_cancel₀ h h1)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]

end Gauge

/-! ### The idle factors -/

section Idle

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐒" => siteSystem b bm Λ matter

/-- The Wilson lines lie in every algebra that contains the operators of the links. -/
theorem wilsonLine_mem {𝔖 : Subalgebra ℂ (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))}
    (hl : ∀ e A, linkAlg V b bm e A ∈ 𝔖) {x y : V} (p : Λ.Path x y) :
    ∀ i j, (𝐒).wilsonLine p i j ∈ 𝔖 := by
  induction p with
  | nil v =>
    intro i j
    rw [GaugeSystem.wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  | forward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hl e _) (ih k j)
  | backward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hl e _) (ih k j)

theorem hopping_mem {𝔖 : Subalgebra ℂ (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))}
    (hl : ∀ e A, linkAlg V b bm e A ∈ 𝔖) (hm : ∀ v A, matterAlg E b bm v A ∈ 𝔖) {x y : V}
    (p : Λ.Path x y) : (𝐒).hopping p ∈ 𝔖 :=
  sum_mem fun _ _ ↦ mul_mem (hm x _) (sum_mem fun _ _ ↦ mul_mem (wilsonLine_mem hl p _ _) (hm y _))

variable (b bm) in
/-- The operator that is `1` on the idle state of the site `s` and `-1` on the other states of the
idle factor: the matter factor of a link and the link factor of a vertex. -/
def idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) := by
  classical
  exact siteAction (b.tensorProduct bm) s (Sum.elim
    (fun _ ↦ (diagonalEnd bm fun μ ↦ if μ = μ₀ then 1 else -1).lTensor (Space D))
    (fun _ ↦ (diagonalEnd b fun k ↦ if k = o then 1 else -1).rTensor Mm) s)

/-- The sign of the idle factor of a configuration at the site `s`. -/
def idleValue (o : κ) (μ₀ : m) (s : E ⊕ V) (k : E ⊕ V → κ × m) : ℂ := by
  classical
  exact Sum.elim (fun _ ↦ if (k s).2 = μ₀ then 1 else -1) (fun _ ↦ if (k s).1 = o then 1 else -1) s

theorem idleSign_basis (o : κ) (μ₀ : m) (s : E ⊕ V) (k : E ⊕ V → κ × m) :
    idleSign b bm o μ₀ s (configBasisL2 (E ⊕ V) (κ × m) k) =
      idleValue o μ₀ s k • configBasisL2 (E ⊕ V) (κ × m) k := by
  classical
  rcases s with e | v
  · refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).apply_of_eigen
      (a := fun x ↦ if x.2 = μ₀ then 1 else -1) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply]
    change b x.1 ⊗ₜ[ℂ] (diagonalEnd bm _) (bm x.2) = _
    rw [diagonalEnd_basis, TensorProduct.tmul_smul]
  · refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).apply_of_eigen
      (a := fun x ↦ if x.1 = o then 1 else -1) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply]
    change (diagonalEnd b _) (b x.1) ⊗ₜ[ℂ] bm x.2 = _
    rw [diagonalEnd_basis, TensorProduct.smul_tmul']

omit [DecidableEq V] [DecidableEq E] in
theorem idleValue_cases (o : κ) (μ₀ : m) (s : E ⊕ V) (k : E ⊕ V → κ × m) :
    idleValue o μ₀ s k = 1 ∨ idleValue o μ₀ s k = -1 := by
  classical
  rcases s with e | v
  · exact ite_eq_or_eq _ _ _
  · exact ite_eq_or_eq _ _ _

/-- The sign of an idle factor commutes with the operators of the gauge field and of the matter. -/
theorem commute_idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) :
    (∀ e A, Commute (idleSign b bm o μ₀ s) (linkAlg V b bm e A)) ∧
      ∀ v A, Commute (idleSign b bm o μ₀ s) (matterAlg E b bm v A) := by
  classical
  have hlr : ∀ (A : Module.End ℂ (Space D)) (B : Module.End ℂ Mm),
      Commute (A.rTensor Mm) (B.lTensor (Space D)) := fun A B ↦ by
    rw [Commute, SemiconjBy]
    exact TensorProduct.ext' fun x y ↦ rfl
  refine ⟨fun e A ↦ ?_, fun v A ↦ ?_⟩
  · by_cases hs : s = .inl e
    · subst hs
      exact (hlr _ _).symm.map (siteAction (b.tensorProduct bm) (Sum.inl e))
    · exact commute_siteAction _ hs _ _
  · by_cases hs : s = .inr v
    · subst hs
      exact (hlr _ _).map (siteAction (b.tensorProduct bm) (Sum.inr v))
    · exact commute_siteAction _ hs _ _

theorem isAdjoint_idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) (idleSign b bm o μ₀ s) ∧
      idleSign b bm o μ₀ s * idleSign b bm o μ₀ s = 1 := by
  classical
  constructor
  · refine isAdjoint_iff.2 fun k j ↦ ?_
    rw [idleSign_basis, idleSign_basis, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : k = j
    · subst h
      rcases idleValue_cases o μ₀ s k with h1 | h1 <;> simp [h1]
    · simp [h, Ne.symm h]
  · refine (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦ ?_
    rw [mul_apply_eq_comp, idleSign_basis, map_smul, idleSign_basis, smul_smul, one_apply_eq_self]
    rcases idleValue_cases o μ₀ s k with h1 | h1 <;> simp [h1]

/-- The signs of the idle factors are bounded on the square-summable functions. -/
theorem isL2Bounded_idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) 1 :=
  isL2Bounded_of_mem_isometrySubmonoid
    ((isAdjoint_idleSign o μ₀ s).1.mem_isometrySubmonoid (isAdjoint_idleSign o μ₀ s).2)

/-- The sign of an idle factor multiplies every component by its value. -/
theorem extendL2_idleSign_apply (o : κ) (μ₀ : m) (s : E ⊕ V) (ψ : ConfigL2 (E ⊕ V) (κ × m))
    (k : E ⊕ V → κ × m) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) ψ k =
      idleValue o μ₀ s k * ψ k := by
  have h3 : idleSign b bm o μ₀ s =
      diagonalEnd (configBasisL2 (E ⊕ V) (κ × m)) (idleValue o μ₀ s) :=
    (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦ by rw [idleSign_basis, diagonalEnd_basis]
  rw [h3, extendL2_diagonalEnd_apply (C := 1) zero_le_one fun k ↦ ?_]
  rcases idleValue_cases o μ₀ s k with h | h <;> simp [h]

/-- **A vector that is fixed by the signs of the idle factors vanishes unless every idle factor is
in its idle state.** -/
theorem eq_zero_of_idleSign {o : κ} {μ₀ : m} {s : E ⊕ V} {Ω : ConfigL2 (E ⊕ V) (κ × m)}
    (h : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) Ω = Ω)
    {k : E ⊕ V → κ × m} (hk : idleValue o μ₀ s k ≠ 1) : Ω k = 0 := by
  obtain ⟨h1, h2⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
  have h3 := isL2Bounded_of_mem_isometrySubmonoid (h1.mem_isometrySubmonoid h2)
  have h4 : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) (ketL2 k) =
      -ketL2 k := by
    rw [← toL2_configBasisL2, extendL2_toL2 h3, idleSign_basis,
      (idleValue_cases o μ₀ s k).resolve_left hk, neg_one_smul, map_neg]
  have h5 : Ω k = -Ω k := by
    conv_lhs => rw [← h, ← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_extendL2 zero_le_one h3 h1, h4, inner_neg_left, inner_ketL2]
  exact self_eq_neg.1 h5

end Idle

end MatterSites

end YangMills

end LGT

end
