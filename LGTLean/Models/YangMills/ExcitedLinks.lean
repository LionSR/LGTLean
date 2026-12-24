/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCut
import LGTLean.Gauge.LinkSupport
import LGTLean.Models.YangMills.HaarInner

/-!
# The excited links of a gauge-invariant state of a matrix group

Let the link space of a matrix group have a basis `b_k` of eigenfunctions of the electric energy,
`E² b_k = λ_k b_k`, for which `λ_k = 0` only on the constant functions. A state of the lattice
theory is a finite combination of the product states of this basis, and in such a product state the
links with `λ ≠ 0` are the excited ones (`LGT.YangMills.excitedLinks`). The Gauss law restricts the
sets of excited links that occur in a gauge-invariant state:

* at a vertex without charge there is never exactly one end of an excited link
  (`LGT.YangMills.linkDegree_excitedLinks_ne_one`);
* if a central element `z` of the group multiplies the matter of a region `A` by a number other than
  one, an excited link crosses the boundary of `A`
  (`LGT.YangMills.exists_mem_excitedLinks_cut`); hence between two isolated charges of nontrivial
  `N`-ality there are at least as many excited links as a shortest path has
  (`LGT.YangMills.le_card_excitedLinks`).

The sets of links on which a gauge-invariant state can have all its electric energy are those of
`LGT.YangMills.IsFluxSupport`; the excited links of a product state are such a set.

The proofs decompose a state according to its set of excited links. This decomposition commutes with
the Gauss-law generators and with the gauge transformations, because they commute with the electric
energy of every link.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1127–1137: "in order to respect
Gauss's law" the eigenstates of the electric energy contain a line of excited links between the
charges.

## Main definitions

* `ManyBody.diagProj` — the projection onto the span of the basis vectors with a property.
* `LGT.YangMills.excitedLinks` — the excited links of a product basis state.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Projections diagonal in a basis -/

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (B : Module.Basis κ ℂ M)

/-- The projection onto the span of the basis vectors `B k` with `p k`, along the others. -/
def diagProj (p : κ → Prop) [DecidablePred p] : Module.End ℂ M :=
  B.constr ℂ fun k ↦ if p k then B k else 0

theorem diagProj_basis (p : κ → Prop) [DecidablePred p] (k : κ) :
    diagProj B p (B k) = if p k then B k else 0 :=
  B.constr_basis ℂ _ _

theorem repr_diagProj (p : κ → Prop) [DecidablePred p] (u : M) (k : κ) :
    B.repr (diagProj B p u) k = if p k then B.repr u k else 0 :=
  repr_map_apply_of_basis B (diagProj_basis B p) u k

/-- An operator whose matrix elements connect only basis vectors that both have the property `p`
or both lack it commutes with the projection. -/
theorem commute_diagProj {p : κ → Prop} [DecidablePred p] {A : Module.End ℂ M}
    (h : ∀ k l, B.repr (A (B k)) l ≠ 0 → (p k ↔ p l)) : Commute A (diagProj B p) := by
  refine B.ext fun k ↦ B.repr.injective (Finsupp.ext fun l ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_diagProj, diagProj_basis]
  by_cases hl : B.repr (A (B k)) l = 0
  · split_ifs <;> simp [hl]
  · have := h k l hl
    by_cases hk : p k
    · simp [hk, this.1 hk]
    · simp [hk, mt this.2 hk]

/-- An operator commuting with a diagonal operator connects only basis vectors with equal
eigenvalues. -/
theorem eq_of_repr_ne_zero {A C : Module.End ℂ M} {ev : κ → ℝ} (hAC : Commute A C)
    (hC : ∀ k, C (B k) = (ev k : ℂ) • B k) {k l : κ} (h : B.repr (A (B k)) l ≠ 0) :
    ev k = ev l := by
  have h1 := repr_apply_of_eigenbasis B hC (A (B k)) l
  rw [← mul_apply_eq_comp, ← hAC.eq, mul_apply_eq_comp, hC, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h1
  exact_mod_cast mul_right_cancel₀ h h1

/-- If an operator `A` commutes with the projection onto the span of the basis vectors with the
property `p` and is a number `c ≠ 1` there, a vector fixed by `A` has no component along them. -/
theorem repr_eq_zero_of_diagProj {p : κ → Prop} [DecidablePred p] {A : Module.End ℂ M}
    (hA : Commute A (diagProj B p)) {c : ℂ} (hc : c ≠ 1) (hAp : ∀ k, p k → A (B k) = c • B k)
    {u : M} (hu : A u = u) {k : κ} (hk : p k) : B.repr u k = 0 := by
  have h1 : A * diagProj B p = c • diagProj B p := B.ext fun l ↦ by
    rw [mul_apply_eq_comp, LinearMap.smul_apply, diagProj_basis]
    split_ifs with h
    · exact hAp l h
    · rw [map_zero, smul_zero]
  have h2 : A (diagProj B p u) = diagProj B p u := by
    rw [← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp, hu]
  have h3 : diagProj B p u = c • diagProj B p u :=
    h2.symm.trans (LinearMap.congr_fun h1 u)
  have h4 : (1 - c) • diagProj B p u = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
  have h5 := repr_diagProj B p u k
  rw [(smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hc.symm), ite_eq_left hk, map_zero] at h5
  exact h5.symm

end ManyBody

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} {κ : Type*}

omit [DecidableEq E] in
variable (E) in
/-- **The excited links** of the product state with the labels `y`: those with a nonzero
eigenvalue of the electric energy. -/
def excitedLinks (ev : κ → ℝ) (y : E → κ) : Finset E :=
  Finset.univ.filter fun e ↦ ev (y e) ≠ 0

omit [DecidableEq E] in
@[simp]
theorem mem_excitedLinks {ev : κ → ℝ} {y : E → κ} {e : E} :
    e ∈ excitedLinks E ev y ↔ ev (y e) ≠ 0 := by
  simp [excitedLinks]

variable (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

omit [Fintype E] in
/-- The electric energy of a link is diagonal in the product basis. -/
theorem linkEmb_casimir_productBasis [Finite V] [Finite E]
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (e : E)
    (p : (∀ v, κM v) × (E → κ)) :
    (system Λ matter).linkEmb e (casimir T) (productBasis bM (fun _ ↦ b) p) =
      (ev (p.2 e) : ℂ) • productBasis bM (fun _ ↦ b) p := by
  rw [productBasis_apply]
  exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _ (hev _)

/-- An operator commuting with the electric energy of every link commutes with the projections onto
the sets of excited links. -/
theorem commute_diagProj_excitedLinks [Finite V] (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hA : ∀ e, Commute A ((system Λ matter).linkEmb e (casimir T))) (S : Finset E) :
    Commute A (diagProj (productBasis bM fun _ : E ↦ b)
      fun p ↦ excitedLinks E ev p.2 = S) := by
  refine commute_diagProj _ fun p q h ↦ ?_
  have h1 : excitedLinks E ev p.2 = excitedLinks E ev q.2 := by
    ext e
    have h2 : ev (p.2 e) = ev (q.2 e) :=
      eq_of_repr_ne_zero (productBasis bM fun _ : E ↦ b) (A := A)
        (C := (system Λ matter).linkEmb e (casimir T)) (ev := fun p ↦ ev (p.2 e)) (hA e)
        (linkEmb_casimir_productBasis Λ matter bM hev e) h
    rw [mem_excitedLinks, mem_excitedLinks, h2]
  rw [h1]

/-- An operator annihilating the constants annihilates the states in which its link is not
excited. -/
theorem linkEmb_diagProj_eq_zero [Finite V]
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c)
    {K : Module.End ℂ (Space D)} (hK : ∀ c, K (algebraMap ℂ (Space D) c) = 0) {S : Finset E} {e : E}
    (he : e ∉ S) (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (system Λ matter).linkEmb e K (diagProj (productBasis bM fun _ : E ↦ b)
      (fun p ↦ excitedLinks E ev p.2 = S) Ψ) = 0 := by
  have h : ((system Λ matter).linkEmb e K : Module.End ℂ _) *
      diagProj (productBasis bM fun _ : E ↦ b) (fun p ↦ excitedLinks E ev p.2 = S) = 0 := by
    refine (productBasis bM fun _ : E ↦ b).ext fun p ↦ ?_
    rw [mul_apply_eq_comp, diagProj_basis, LinearMap.zero_apply]
    split_ifs with hp
    · have h0 : ev (p.2 e) = 0 := by
        by_contra h0
        exact he (hp ▸ mem_excitedLinks.2 h0)
      obtain ⟨c, hc⟩ := hev0 _ h0
      rw [productBasis_apply]
      refine (GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _ (c := 0) ?_).trans
        (zero_smul _ _)
      rw [hc, hK, zero_smul]
    · rw [map_zero]
  exact LinearMap.congr_fun h Ψ

/-- The Gauss-law generators commute with the electric energy of every link. -/
theorem commute_gauss_linkEmb_casimir [DecidableEq ι] (hT : IsColourBasis T)
    (Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)) (v : V) (X : lieAlgebra D) (e : E) :
    Commute (gauss Λ matter Q v X) ((system Λ matter).linkEmb e (casimir T)) := by
  rw [gauss_apply]
  exact GaugeSystem.commute_gauss_linkEmb v (commute_casimir_leftGen hT X).symm
    (commute_casimir_rightGen T X).symm

/-- **The Gauss law at a vertex without charge**: in a state annihilated by the Gauss-law generators
of the vertex `v`, no product basis state occurs in which `v` has exactly one end of an excited
link. -/
theorem linkDegree_excitedLinks_ne_one [Finite V] [DecidableEq ι] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c)
    {Q : ∀ v, lieAlgebra D →ₗ[ℂ] Module.End ℂ (MM v)} {v : V} (hQ : Q v = 0)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : ∀ a, gauss Λ matter Q v (T a) Ψ = 0) {p : (∀ v, κM v) × (E → κ)}
    (hp : (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0) :
    Λ.linkDegree (excitedLinks E ev p.2) v ≠ 1 := by
  intro hone
  set S := excitedLinks E ev p.2 with hS
  set Φ := diagProj (productBasis bM fun _ : E ↦ b) (fun p ↦ excitedLinks E ev p.2 = S) Ψ with hΦ
  have hΦp : (productBasis bM fun _ : E ↦ b).repr Φ p ≠ 0 := by
    rwa [hΦ, repr_diagProj, ite_eq_left rfl]
  have hG : ∀ a, gauss Λ matter Q v (T a) Φ = 0 := fun a ↦ by
    have h1 := commute_diagProj_excitedLinks Λ matter bM hev (A := gauss Λ matter Q v (T a))
      (commute_gauss_linkEmb_casimir Λ matter hT Q v (T a)) S
    rw [hΦ, ← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, hΨ, map_zero]
  -- a contradiction from one link carrying the whole divergence
  have hfin : ∀ e ∈ S, (system Λ matter).linkEmb e (casimir T) Φ ≠ 0 := fun e he h0 ↦ by
    have h1 := repr_apply_of_eigenbasis (productBasis bM fun _ : E ↦ b)
      (linkEmb_casimir_productBasis Λ matter bM hev e) Φ p
    rw [h0, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h1
    exact h1.elim (fun h ↦ mem_excitedLinks.1 he (by exact_mod_cast h)) hΦp
  have hL : ∀ (s : Finset E) a, ∑ e ∈ s, (system Λ matter).linkEmb e (leftGen D (T a)) Φ =
      ∑ e ∈ s.filter (· ∈ S), (system Λ matter).linkEmb e (leftGen D (T a)) Φ := fun s a ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · rfl
    · exact linkEmb_diagProj_eq_zero Λ matter bM hev0 (leftGen_algebraMap (T a)) he Ψ
  have hR : ∀ (s : Finset E) a, ∑ e ∈ s, (system Λ matter).linkEmb e (rightGen D (T a)) Φ =
      ∑ e ∈ s.filter (· ∈ S), (system Λ matter).linkEmb e (rightGen D (T a)) Φ := fun s a ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · rfl
    · exact linkEmb_diagProj_eq_zero Λ matter bM hev0 (rightGen_algebraMap (T a)) he Ψ
  have hGa : ∀ a, ∑ e ∈ S with Λ.src e = v, (system Λ matter).linkEmb e (leftGen D (T a)) Φ +
      ∑ e ∈ S with Λ.dst e = v, (system Λ matter).linkEmb e (rightGen D (T a)) Φ = 0 := fun a ↦ by
    have h1 := hG a
    rw [gauss_apply, GaugeSystem.gauss] at h1
    simp only [hQ, LinearMap.zero_apply, map_zero, add_zero, LinearMap.add_apply,
      LinearMap.sum_apply] at h1
    rw [hL, hR, Finset.filter_filter, Finset.filter_filter] at h1
    convert h1 using 3 <;> ext e <;> simp [and_comm]
  rw [Lattice.linkDegree] at hone
  rcases Nat.add_eq_one_iff.1 hone with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
    rw [Finset.card_eq_zero] at h0
    simp only [h0, he, Finset.sum_empty, Finset.sum_singleton, zero_add] at hGa
    have heS : e ∈ S := (Finset.mem_filter.1 (he ▸ Finset.mem_singleton_self e :
      e ∈ S.filter fun e ↦ Λ.dst e = v)).1
    refine hfin e heS ?_
    rw [← sum_rightGen_mul_self hT, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, hGa, map_zero]
  · obtain ⟨e, he⟩ := Finset.card_eq_one.1 h1
    rw [Finset.card_eq_zero] at h0
    simp only [h0, he, Finset.sum_empty, Finset.sum_singleton, add_zero] at hGa
    have heS : e ∈ S := (Finset.mem_filter.1 (he ▸ Finset.mem_singleton_self e :
      e ∈ S.filter fun e ↦ Λ.src e = v)).1
    refine hfin e heS ?_
    rw [casimir, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, hGa, map_zero]

/-- **The excited links of the pure theory contain a cycle**: a state annihilated by the Gauss-law
generators without charges involves only product basis states without excited links or with at least
as many as a shortest cycle of the lattice has. -/
theorem excitedLinks_eq_empty_or_girth_le_of_gauss [Finite V] [DecidableEq ι]
    (hT : IsColourBasis T) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : ∀ v a, gauss Λ matter 0 v (T a) Ψ = 0) {p : (∀ v, κM v) × (E → κ)}
    (hp : (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0) :
    excitedLinks E ev p.2 = ∅ ∨ Λ.girth ≤ (excitedLinks E ev p.2).card := by
  rcases Finset.eq_empty_or_nonempty (excitedLinks E ev p.2) with h | h
  · exact Or.inl h
  · exact Or.inr (Lattice.IsLeafless.girth_le_card
      (Lattice.isLeafless_iff_linkDegree_ne_one.mpr fun v ↦
        linkDegree_excitedLinks_ne_one Λ matter bM hT hev hev0 (Q := 0) rfl (hΨ v) hp) h)

/-! ### Charges of nontrivial `N`-ality -/

/-- A translation of a link by a central element on both sides, or on a constant function, is
trivial. -/
theorem leftRight_apply_eq_self {z : G} (hz : z ∈ Subgroup.center G) {f : Space D} {g h : G}
    (hg : g = z ∨ g = 1) (hh : h = z ∨ h = 1)
    (hf : g = h ∨ ∃ c, f = algebraMap ℂ (Space D) c) :
    ((gaugeLink D).leftRight (g, h) : Module.End ℂ (Space D)) f = f := by
  refine RepFunctions.ext fun x ↦ ?_
  change f.val (g⁻¹ * x * h) = f.val x
  rcases hf with rfl | ⟨c, rfl⟩
  · rcases hg with rfl | rfl
    · rw [Subgroup.mem_center_iff.1 (inv_mem hz) x |>.symm, inv_mul_cancel_right]
    · simp
  · rfl

/-- The gauge transformations commute with the electric energy of every link. -/
theorem commute_gauge_linkEmb_casimir [Fintype V] [DecidableEq ι] (hT : IsColourBasis T)
    (g : V → G) (e : E) :
    Commute ((system Λ matter).gauge g).val ((system Λ matter).linkEmb e (casimir T)) := by
  have h := (system Λ matter).conj_gauge_linkEmb_of_mem_invariants g e (casimir_mem_invariants hT)
  exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) h

/-- The gauge transformation by a central element `z` on a region `A` multiplies a product basis
state without excited links on the boundary of `A` by the charge of the region. -/
theorem gauge_region_productBasis [Fintype V]
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c) {z : G}
    (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m)
    (A : Finset V) (q : (∀ v, κM v) × (E → κ))
    (hcut : ∀ e, ev (q.2 e) ≠ 0 → (Λ.src e ∈ A ↔ Λ.dst e ∈ A)) :
    ((system Λ matter).gauge fun v ↦ if v ∈ A then z else 1).val (productBasis bM (fun _ ↦ b) q) =
      (∏ v ∈ A, χ v) • productBasis bM (fun _ ↦ b) q := by
  set g : V → G := fun v ↦ if v ∈ A then z else 1 with hg
  have hM : (fun v ↦ ((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (q.1 v))) =
      fun v ↦ (if v ∈ A then χ v else 1) • bM v (q.1 v) := by
    funext v
    by_cases hv : v ∈ A
    · simp only [g, hv, ↓reduceIte, hχ]
    · simp only [g, hv, ↓reduceIte, map_one, one_smul]
      rfl
  have hL : (fun e ↦ ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) :
      Module.End ℂ (Space D)) (b (q.2 e))) = fun e ↦ b (q.2 e) := by
    funext e
    refine leftRight_apply_eq_self hz (by simp only [g]; split_ifs <;> simp)
      (by simp only [g]; split_ifs <;> simp) ?_
    by_cases h0 : ev (q.2 e) = 0
    · exact Or.inr (hev0 _ h0)
    · exact Or.inl (if_congr (hcut e h0) rfl rfl)
  rw [productBasis_apply]
  refine (GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g _ _).trans ?_
  rw [hM, hL, MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [← TensorProduct.smul_tmul', Finset.prod_ite_mem,
    Finset.univ_inter]

/-- **An excited link crosses the boundary of a charged region**: if the central element `z`
multiplies the matter of the vertex `v` by `χ v` and the product of the `χ v` over the region `A`
is not one, then in a gauge-invariant state only product basis states occur in which an excited
link has one end in `A` and the other outside. -/
theorem exists_mem_excitedLinks_cut [Fintype V] [DecidableEq ι] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c) {z : G}
    (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m)
    (A : Finset V) (hA : ∏ v ∈ A, χ v ≠ 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ (system Λ matter).physical)
    {p : (∀ v, κM v) × (E → κ)} (hp : (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0) :
    ∃ e ∈ excitedLinks E ev p.2, (Λ.src e ∈ A ↔ Λ.dst e ∉ A) := by
  by_contra! hcut
  refine hp (repr_eq_zero_of_diagProj (productBasis bM fun _ : E ↦ b)
    (p := fun q ↦ excitedLinks E ev q.2 = excitedLinks E ev p.2)
    (commute_diagProj_excitedLinks Λ matter bM hev (commute_gauge_linkEmb_casimir Λ matter hT
      fun v ↦ if v ∈ A then z else 1) _) hA (fun q hq ↦ ?_)
    (((system Λ matter).mem_physical_iff Ψ).1 hΨ _) rfl)
  refine gauge_region_productBasis Λ matter bM hev0 hz hχ A q fun e he ↦ ?_
  have h4 := hcut e (hq ▸ mem_excitedLinks.2 he)
  tauto

/-- **The flux between two charges of nontrivial `N`-ality**: if the central element `z` acts on the
matter of `x` by a number other than one and trivially on the matter of the vertices other than `x`
and `y`, and every path from `x` to `y` has at least `R` links, then every product basis state in a
gauge-invariant state has at least `R` excited links.
Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem le_card_excitedLinks [Fintype V] [DecidableEq ι] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c) {z : G}
    (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ (system Λ matter).physical)
    {R : ℕ} (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    {p : (∀ v, κM v) × (E → κ)} (hp : (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0) :
    R ≤ (excitedLinks E ev p.2).card := by
  classical
  refine Λ.le_card_of_forall_cut _ hR fun A hxA hyA ↦ ?_
  have h := exists_mem_excitedLinks_cut Λ matter bM hT hev hev0 hz hχ A.toFinset ?_ hΨ hp
  · simpa using h
  · rw [Finset.prod_eq_single x (fun v hvA hvx ↦ hv v hvx fun h ↦ hyA (by simpa [h] using hvA))
      fun h ↦ absurd (Set.mem_toFinset.2 hxA) h]
    exact hx

/-! ### The links that carry flux -/

omit [Fintype E] in
/-- **A set of links supports the flux of a gauge-invariant state**: some nonzero gauge-invariant
state has no electric energy on the links outside `A`. The least number of links of such a set is a
property of the lattice and of the matter at its vertices. -/
def IsFluxSupport [Fintype V] [Finite E] (T : ι → lieAlgebra D) (A : Finset E) : Prop :=
  ∃ Ψ ∈ (system Λ matter).physical, Ψ ≠ 0 ∧
    ∀ e ∉ A, (system Λ matter).linkEmb e (casimir T) Ψ = 0

/-- The excited links of every product basis state in a gauge-invariant state support the flux of a
gauge-invariant state. -/
theorem isFluxSupport_excitedLinks [Fintype V] [DecidableEq ι] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ (system Λ matter).physical)
    {p : (∀ v, κM v) × (E → κ)} (hp : (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0) :
    IsFluxSupport Λ matter T (excitedLinks E ev p.2) := by
  refine ⟨diagProj (productBasis bM fun _ : E ↦ b)
    (fun q ↦ excitedLinks E ev q.2 = excitedLinks E ev p.2) Ψ, ?_, fun h ↦ ?_, fun e he ↦
      linkEmb_diagProj_eq_zero Λ matter bM hev0 (casimir_algebraMap T) he Ψ⟩
  · refine ((system Λ matter).mem_physical_iff _).2 fun g ↦ ?_
    rw [← mul_apply_eq_comp, (commute_diagProj_excitedLinks Λ matter bM hev
      (commute_gauge_linkEmb_casimir Λ matter hT g) _).eq, mul_apply_eq_comp,
      ((system Λ matter).mem_physical_iff Ψ).1 hΨ g]
  · have h1 := repr_diagProj (productBasis bM fun _ : E ↦ b)
      (fun q ↦ excitedLinks E ev q.2 = excitedLinks E ev p.2) Ψ p
    rw [h, ite_eq_left rfl, map_zero] at h1
    exact hp h1.symm

/-- **The flux between two charges of nontrivial `N`-ality needs the links of a path**: if the
central element `z` acts on the matter of `x` by a number other than one and trivially on the matter
of the vertices other than `x` and `y`, and every path from `x` to `y` has at least `R` links, every
set of links that supports the flux of a gauge-invariant state has at least `R` links. -/
theorem IsFluxSupport.le_card_of_center [Fintype V] [DecidableEq ι] {A : Finset E}
    (h : IsFluxSupport Λ matter T A) (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ (Space D) c) {z : G}
    (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length) : R ≤ A.card := by
  obtain ⟨Ψ, hΨ, hne, hA⟩ := h
  let bM := fun v ↦ Module.Free.chooseBasis ℂ (MM v)
  obtain ⟨p, hp⟩ : ∃ p, (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0 := by
    by_contra! h0
    exact hne ((productBasis bM fun _ : E ↦ b).repr.injective
      (by rw [map_zero]; exact Finsupp.ext h0))
  refine (le_card_excitedLinks Λ matter bM hT hev hev0 hz hχ hx hv hΨ hR hp).trans
    (Finset.card_le_card fun e he ↦ ?_)
  by_contra heA
  have h1 := repr_apply_of_eigenbasis (productBasis bM fun _ : E ↦ b)
    (linkEmb_casimir_productBasis Λ matter bM hev e) Ψ p
  rw [hA e heA, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h1
  exact h1.elim (fun h ↦ mem_excitedLinks.1 he (by exact_mod_cast h)) hp

end YangMills

end LGT

end
