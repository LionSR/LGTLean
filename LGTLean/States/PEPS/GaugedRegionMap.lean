/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauging
import TNLean.Algebra.GInjective

/-!
# The boundary-to-bulk map of a gauged region, with corners

Let `A_Γ : W → M` be the blocked tensor of a region `Γ` of a projected entangled pair state, from
the boundary legs to the matter, with `U_Γ(g) A_Γ = A_Γ V(g)`. The tensors of the gauged state,
blocked over `Γ` and the links inside `Γ`, map a boundary vector `α ⊗ |κ⟩`, with one group element
`κ_i` on every boundary leg `i`, to

`B_Γ (α ⊗ |κ⟩) = |G|^{-|Γ|} Σ_k U(k) A_Γ α ⊗ |k(src e) k(dst e)⁻¹⟩_e`,

the sum over the labellings `k` of the vertices of `Γ` with `k(foot i) = κ_i` for every leg `i`,
where `foot i` is the vertex of the leg. This is `LGT.PEPS.gaugedRegionMap`; that it is the
blocked tensor of the gauged state is proved in `LGTLean/States/PEPS/GaugedRegion.lean`.

Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete derive that `B_Γ` is `G`-injective for
`V(g) ⊗ R'(g)` on a region where every boundary vertex has one boundary leg, and set aside in a
footnote the corners, vertices with several boundary legs, which cannot be avoided on the square
lattice. This file settles that case, for a connected region `Γ` and injective `A_Γ`:

* `B_Γ` is `G`-injective if and only if no vertex has two boundary legs
  (`LGT.PEPS.isGInjective_gaugedRegionMap_iff`), so the source's hypothesis is necessary for
  `G`-injectivity on the legs;
* with one label for every boundary *vertex* instead of every leg, `G`-injectivity holds with
  corners as well (`LGT.PEPS.isGInjective_gaugedRegionMap_comp_mergeLabels`): `B_Γ` is preceded by
  the isometry `|k⟩ ↦ |k … k⟩` onto the legs at each vertex;
* a region that contains its boundary links is `G`-injective on the legs also with corners
  (`LGT.PEPS.isGInjective_withBoundaryLinks`);
* the rank of `B_Γ` is `|G|^{|ΔΓ|-1} dim W`, with `ΔΓ` the set of vertices with a boundary leg,
  while the invariant boundary vectors have dimension `|G|^{|∂Γ|-1} dim W`
  (`LGT.PEPS.finrank_range_gaugedRegionMap`, `LGT.PEPS.finrank_invariants_boundaryRep`);
* the range of `B_Γ`, with or without corners, consists of the bulk states that have no flux in
  `Γ`, satisfy the Gauss law at the vertices without boundary legs, and lie in the gauged range of
  `A_Γ` (`LGT.PEPS.mem_range_gaugedRegionMap_iff`): the ground states of the gauged parent
  Hamiltonian term of the source.

**Scope restriction (finite gauge group):** the source allows a compact group. Recorded in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`.

Source: arXiv:1407.1025v2, lines 189–212: the claim of `G`-injectivity (line 189), the region and
the footnote on corners (line 193), the orthogonality of the bulk states (lines 200–204), and the
parent Hamiltonian (lines 209–218). The definition of `G`-injectivity is on line 1273. The proof of
`G`-injectivity through `G_Γ† G_Γ`, for a connected region and without mention of corners, is in
arXiv:1412.5604v3, lines 1339–1370; its first steps are those of
`LGT.PEPS.gaugedRegionMap_gaugeAct`.

## Main definitions

* `LGT.PEPS.boundaryRep` — the action `V(g) ⊗ R'(g)^{⊗ι}` on boundary vectors.
* `LGT.PEPS.gaugedRegionMap` — the boundary-to-bulk map.
* `LGT.PEPS.mergeLabels` — the isometry copying the label of a vertex to its legs.
-/

open TNLean.PEPS Representation

namespace LGT

namespace PEPS

variable {G : Type*} [Group G] {V E ι W M : Type*}
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]

/-! ### The group action on the boundary -/

/-- The action `V(g) ⊗ R'(g)^{⊗ι}` of `G` on boundary vectors with one label in `G` for every
`i : ι`: on functions of the labels, `(g · f)(κ) = V(g) f(κ g)`. Source: arXiv:1407.1025v2,
line 189, the representation `V_e ⊗ R'_e` on the boundary legs. -/
def boundaryRep (ι : Type*) (ρ : Representation ℂ G W) : Representation ℂ G ((ι → G) → W) where
  toFun g :=
    { toFun f κ := ρ g (f fun i ↦ κ i * g)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  map_one' := by ext; simp
  map_mul' g h := by
    refine LinearMap.ext fun f ↦ funext fun κ ↦ ?_
    simp [mul_assoc]

@[simp]
theorem boundaryRep_apply (ρ : Representation ℂ G W) (g : G) (f : (ι → G) → W) (κ : ι → G) :
    boundaryRep ι ρ g f κ = ρ g (f fun i ↦ κ i * g) :=
  rfl

/-- An invariant boundary vector is determined by its values at the labels with `κ i₀ = 1`. -/
noncomputable def invariantsBoundaryRepEquiv [DecidableEq ι] (ρ : Representation ℂ G W) (i₀ : ι) :
    (boundaryRep ι ρ).invariants ≃ₗ[ℂ] (({j // j ≠ i₀} → G) → W) where
  toFun f ζ := f.val ((Equiv.funSplitAt i₀ G).symm (1, ζ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun κ ↦ ρ (κ i₀)⁻¹ (w fun j ↦ κ j.val * (κ i₀)⁻¹), fun g ↦ funext fun κ ↦ by
    simp only [boundaryRep_apply, mul_inv_rev]
    rw [← mul_apply_eq_comp, ← map_mul]
    simp [mul_assoc]⟩
  left_inv f := by
    refine Subtype.ext (funext fun κ ↦ ?_)
    have h := congrFun (f.property (κ i₀)⁻¹) κ
    rw [boundaryRep_apply] at h
    refine Eq.trans ?_ h
    refine congrArg (fun x ↦ ρ (κ i₀)⁻¹ (f.val x)) (funext fun i ↦ ?_)
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  right_inv w := by
    funext ζ
    simp only [Equiv.funSplitAt_symm_apply, dite_true, inv_one, map_one, one_apply_eq_self,
      mul_one]
    congr 1
    funext j
    simp [j.property]

/-- The invariant boundary vectors with labels `ι` have dimension `|G|^{|ι|-1} dim W`. -/
theorem finrank_invariants_boundaryRep [Fintype G] [Fintype ι] [Nonempty ι]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G W) :
    Module.finrank ℂ (boundaryRep ι ρ).invariants =
      Fintype.card G ^ (Fintype.card ι - 1) * Module.finrank ℂ W := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [(invariantsBoundaryRepEquiv ρ i₀).finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_subtype_compl]

/-! ### The gauged map -/

section Map

variable [Fintype G] [Fintype V] [DecidableEq V] [DecidableEq G] [Fintype E]
  (Λ : Lattice V E) (U : (V → G) →* Module.End ℂ M) (T : W →ₗ[ℂ] M) (foot : ι → V)

/-- **The boundary-to-bulk map of the gauged region**, on functions `f` of the labels `κ : ι → G`
with values in the boundary space `W` of `A_Γ = T`, with values the functions of the link labels
`τ` in the matter space:
`(B f)(τ) = |G|^{-|V|} Σ_k [τ_e = k(src e) k(dst e)⁻¹ ∀ e] U(k) T f(k ∘ foot)`.
Source: arXiv:1407.1025v2, lines 194–199, the states `Φ_{i,{g_v}}`. -/
noncomputable def gaugedRegionMap : ((ι → G) → W) →ₗ[ℂ] ((E → G) → M) where
  toFun f τ := (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V •
    ∑ k : V → G, if τ = GroupElement.gaugeAct (Λ := Λ) k 1 then U k (T (f (k ∘ foot))) else 0
  map_add' f f' := by
    funext τ
    simp only [Pi.add_apply, map_add, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  map_smul' c f := by
    funext τ
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    rw [smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    simp only [smul_ite, smul_zero]

theorem gaugedRegionMap_apply (f : (ι → G) → W) (τ : E → G) :
    gaugedRegionMap Λ U T foot f τ = (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V •
      ∑ k : V → G, if τ = GroupElement.gaugeAct (Λ := Λ) k 1 then U k (T (f (k ∘ foot))) else 0 :=
  rfl

variable {Λ U T foot}

omit [Fintype G] [Fintype V] [DecidableEq V] [DecidableEq G] [Fintype E] in
/-- On a connected region the link labels determine the vertex labels up to a common right
factor. -/
theorem gaugeAct_one_eq_gaugeAct_one_iff [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    (k k' : V → G) :
    GroupElement.gaugeAct (Λ := Λ) k 1 = GroupElement.gaugeAct (Λ := Λ) k' 1 ↔
      ∃ c : G, k' = fun v ↦ k v * c := by
  constructor
  · intro h
    have h' : GroupElement.gaugeAct (Λ := Λ) (k⁻¹ * k') 1 = 1 := by
      rw [← GroupElement.gaugeAct_gaugeAct, ← h, GroupElement.gaugeAct_gaugeAct, inv_mul_cancel]
      funext e
      simp [GroupElement.gaugeAct]
    rw [GroupElement.gaugeAct_one_eq_one_iff Λ hΛ] at h'
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨(k⁻¹ * k') x, funext fun v ↦ by rw [h' x v]; simp⟩
  · rintro ⟨c, rfl⟩
    funext e
    simp [GroupElement.gaugeAct]

/-- The value of the gauged map at the link labels of a gauge transformation `k`: the sum over
the remaining global factor. -/
theorem gaugedRegionMap_gaugeAct [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (f : (ι → G) → W) (k : V → G) :
    gaugedRegionMap Λ U T foot f (GroupElement.gaugeAct (Λ := Λ) k 1) =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V •
        U k (T (∑ c : G, boundaryRep ι ρ c f (k ∘ foot))) := by
  rw [gaugedRegionMap_apply]
  congr 1
  simp_rw [gaugeAct_one_eq_gaugeAct_one_iff hΛ]
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter fun k' : V → G ↦ ∃ c : G, k' = fun v ↦ k v * c) =
      Finset.univ.image fun (c : G) (v : V) ↦ k v * c := by
    ext k'
    simp [eq_comm]
  rw [hs, Finset.sum_image]
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [boundaryRep_apply, ← hU, ← mul_apply_eq_comp, ← map_mul]
    rfl
  · intro c _ c' _ h
    obtain ⟨x⟩ := ‹Nonempty V›
    exact mul_left_cancel (congrFun h x)

omit [DecidableEq V] in
/-- The gauged map is invariant under the group action on the boundary. -/
theorem gaugedRegionMap_comp_boundaryRep [DecidableEq V] {ρ : Representation ℂ G W}
    (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w)) (g : G) :
    gaugedRegionMap Λ U T foot ∘ₗ boundaryRep ι ρ g = gaugedRegionMap Λ U T foot := by
  refine LinearMap.ext fun f ↦ funext fun τ ↦ ?_
  rw [LinearMap.comp_apply, gaugedRegionMap_apply, gaugedRegionMap_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight fun _ ↦ g) _ _ fun k ↦ ?_
  have h1 : GroupElement.gaugeAct (Λ := Λ) (k * fun _ ↦ g) 1 =
      GroupElement.gaugeAct (Λ := Λ) k 1 := by
    funext e
    simp [GroupElement.gaugeAct]
  simp only [Equiv.coe_mulRight, h1]
  refine if_congr Iff.rfl ?_ rfl
  rw [boundaryRep_apply, ← hU, ← mul_apply_eq_comp, ← map_mul]
  rfl

/-- **`G`-injectivity with one label for every boundary vertex**, on a connected region: if the
feet of the legs are distinct, the gauged map is `G`-injective. This is the case of the source,
arXiv:1407.1025v2, lines 193–209. -/
theorem isGInjective_gaugedRegionMap [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) (hfoot : Function.Injective foot) :
    IsGInjective (boundaryRep ι ρ) (gaugedRegionMap Λ U T foot) where
  invariant := gaugedRegionMap_comp_boundaryRep hU
  injOn_invariants f hf h := by
    funext κ
    obtain ⟨k, rfl⟩ : ∃ k : V → G, k ∘ foot = κ :=
      ⟨Function.extend foot κ 1, Function.extend_comp hfoot κ 1⟩
    have h0 := congrFun h (GroupElement.gaugeAct (Λ := Λ) k 1)
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [gaugedRegionMap_gaugeAct hΛ hU, Pi.zero_apply,
      smul_eq_zero_iff_right (pow_ne_zero _ (inv_ne_zero hc))] at h0
    have h1 := congrArg (U k⁻¹) h0
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero,
      ← map_zero T] at h1
    have h2 := hT h1
    simp only [hf _, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at h2
    simpa [hc] using h2

/-- A boundary vector that vanishes at the labels equal on all legs at one vertex is killed. -/
theorem gaugedRegionMap_eq_zero_of_corner {f : (ι → G) → W}
    (hf : ∀ k : V → G, f (k ∘ foot) = 0) : gaugedRegionMap Λ U T foot f = 0 := by
  funext τ
  rw [gaugedRegionMap_apply]
  simp [hf]

/-- **On the legs, `G`-injectivity holds exactly without corners**: on a connected region with
injective `A_Γ` the gauged map is `G`-injective for `V(g) ⊗ R'(g)` on the boundary legs if and only
if no vertex has two boundary legs. The hypothesis in the footnote of arXiv:1407.1025v2, line 193,
is therefore necessary. -/
theorem isGInjective_gaugedRegionMap_iff [Nonempty V] [Nontrivial G] [Nontrivial W]
    (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) :
    IsGInjective (boundaryRep ι ρ) (gaugedRegionMap Λ U T foot) ↔ Function.Injective foot := by
  classical
  refine ⟨fun h i j hij ↦ ?_, isGInjective_gaugedRegionMap hΛ hU hT⟩
  by_contra hne
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  -- The vector that is `V(κ i)⁻¹ w` where the labels of the legs `i`, `j` differ.
  let f : (ι → G) → W := fun κ ↦ if κ i = κ j then 0 else ρ (κ i)⁻¹ w
  have hf : f ∈ (boundaryRep ι ρ).invariants := fun g ↦ funext fun κ ↦ by
    simp only [boundaryRep_apply, f, mul_left_inj]
    split_ifs
    · simp
    · rw [mul_inv_rev, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have h0 := h.injOn_invariants f hf
    (gaugedRegionMap_eq_zero_of_corner fun k ↦ by simp [f, hij])
  have h1 := congrFun h0 (Pi.mulSingle j a)
  simp only [f, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, ha.symm, ite_false, inv_one,
    map_one, one_apply_eq_self, Pi.zero_apply] at h1
  exact hw h1

/-! ### Merging the legs at a vertex -/

section Merge

variable {S : Type*} [Fintype S] [DecidableEq S] [Fintype ι] (r : ι → S)

/-- The map `J : |κ⟩ ↦ |κ ∘ r⟩` that copies the label of every `s : S` to the legs over `s`. -/
def mergeLabels : ((S → G) → W) →ₗ[ℂ] ((ι → G) → W) where
  toFun f κ := ∑ κ' : S → G, if κ = κ' ∘ r then f κ' else 0
  map_add' f f' := by
    funext κ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> simp
  map_smul' c f := by
    funext κ
    simp [Finset.smul_sum]

omit [Group G] [Fintype V] [DecidableEq V] [Fintype E] in
theorem mergeLabels_comp {r : ι → S} (hr : Function.Surjective r) (f : (S → G) → W)
    (κ : S → G) : mergeLabels r f (κ ∘ r) = f κ := by
  simp [mergeLabels, hr.injective_comp_right.eq_iff]

/-- After merging, the gauged map is the one with a label for every `s : S`. -/
theorem gaugedRegionMap_comp_mergeLabels {r : ι → S} (hr : Function.Surjective r)
    (foot' : S → V) (hf : foot' ∘ r = foot) :
    gaugedRegionMap Λ U T foot ∘ₗ mergeLabels r = gaugedRegionMap Λ U T foot' := by
  refine LinearMap.ext fun f ↦ funext fun τ ↦ ?_
  subst hf
  simp only [LinearMap.comp_apply, gaugedRegionMap_apply, ← Function.comp_assoc,
    mergeLabels_comp hr]

/-- **`G`-injectivity with corners.** On a connected region with injective `A_Γ`, the gauged map
preceded by the isometry that copies the label of every boundary vertex to its legs is
`G`-injective. No condition on the number of legs at a vertex is needed. This covers the case set
aside in the footnote of arXiv:1407.1025v2, line 193. -/
theorem isGInjective_gaugedRegionMap_comp_mergeLabels [Nonempty V]
    (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) {r : ι → S} (hr : Function.Surjective r) {foot' : S → V}
    (hf : foot' ∘ r = foot) (hfoot' : Function.Injective foot') :
    IsGInjective (boundaryRep S ρ) (gaugedRegionMap Λ U T foot ∘ₗ mergeLabels r) := by
  rw [gaugedRegionMap_comp_mergeLabels hr foot' hf]
  exact isGInjective_gaugedRegionMap hΛ hU hT hfoot'

end Merge

/-! ### Regions that contain their boundary links -/

/-- The region with its boundary links: every leg `i` becomes a link from its vertex `foot i` to a
new vertex `i`. -/
def withBoundaryLinks (Λ : Lattice V E) (foot : ι → V) : Lattice (V ⊕ ι) (E ⊕ ι) where
  src := Sum.elim (Sum.inl ∘ Λ.src) (Sum.inl ∘ foot)
  dst := Sum.elim (Sum.inl ∘ Λ.dst) Sum.inr

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A connected region stays connected with its boundary links. -/
theorem nonempty_path_withBoundaryLinks (hΛ : ∀ x y : V, Nonempty (Λ.Path x y)) (foot : ι → V)
    (x y : V ⊕ ι) : Nonempty ((withBoundaryLinks Λ foot).Path x y) := by
  -- Links to and from the new vertices, and paths inside the region.
  have out : ∀ {z} (i : ι), (withBoundaryLinks Λ foot).Path (.inr i) z →
      (withBoundaryLinks Λ foot).Path (.inl (foot i)) z := fun i p ↦
    .forward (Λ := withBoundaryLinks Λ foot) (.inr i) p
  have back : ∀ {z} (i : ι), (withBoundaryLinks Λ foot).Path (.inl (foot i)) z →
      (withBoundaryLinks Λ foot).Path (.inr i) z := fun i p ↦
    .backward (Λ := withBoundaryLinks Λ foot) (.inr i) p
  have lift : ∀ {a b : V} {z}, Λ.Path a b → (withBoundaryLinks Λ foot).Path (.inl b) z →
      Nonempty ((withBoundaryLinks Λ foot).Path (.inl a) z) := by
    intro a b z p q
    induction p with
    | nil _ => exact ⟨q⟩
    | forward e _ ih =>
      obtain ⟨p'⟩ := ih q
      exact ⟨.forward (Λ := withBoundaryLinks Λ foot) (.inl e) p'⟩
    | backward e _ ih =>
      obtain ⟨p'⟩ := ih q
      exact ⟨.backward (Λ := withBoundaryLinks Λ foot) (.inl e) p'⟩
  have toEnd : ∀ a : V, Nonempty ((withBoundaryLinks Λ foot).Path (.inl a) y) := by
    intro a
    rcases y with b | j
    · exact lift (hΛ a b).some (.nil _)
    · exact lift (hΛ a (foot j)).some (out j (.nil _))
  rcases x with a | i
  · exact toEnd a
  · exact ⟨back i (toEnd (foot i)).some⟩

/-- The labels of the vertices of the region among those of the region with its legs. -/
def restrictLabels (ι : Type*) : (V ⊕ ι → G) →* (V → G) where
  toFun k := k ∘ Sum.inl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **A region that contains its boundary links is `G`-injective on the legs, with or without
corners.** The link of the leg `i` carries `k(foot i) κ_i⁻¹`, with `κ_i` the label of the leg, and
the matter is acted on by the labels `k` of the vertices only. This is the variant of
arXiv:1412.5604v3, line 1342, in which the edge degrees of freedom are doubled and absorbed into
the vertices, with all boundary links oriented outwards. The factor in front is
`|G|^{-(|V|+|ι|)}`. -/
theorem isGInjective_withBoundaryLinks [Fintype ι] [DecidableEq ι] [Nonempty V]
    (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) (foot : ι → V) :
    IsGInjective (boundaryRep ι ρ)
      (gaugedRegionMap (withBoundaryLinks Λ foot)
        (U.comp (restrictLabels ι)) T Sum.inr) :=
  isGInjective_gaugedRegionMap (nonempty_path_withBoundaryLinks hΛ foot)
    (fun g w ↦ hU g w) hT Sum.inr_injective

/-! ### The range -/

/-- The bulk states depend only on the set of vertices with a boundary leg. -/
theorem range_gaugedRegionMap_le {ι' : Type*} {foot' : ι' → V}
    (h : Set.range foot ⊆ Set.range foot') :
    LinearMap.range (gaugedRegionMap Λ U T foot) ≤
      LinearMap.range (gaugedRegionMap Λ U T foot') := by
  rintro _ ⟨f, rfl⟩
  choose r hr using fun i ↦ h ⟨i, rfl⟩
  refine ⟨fun κ ↦ f (κ ∘ r), funext fun τ ↦ ?_⟩
  simp only [gaugedRegionMap_apply]
  have : ∀ k : V → G, (k ∘ foot') ∘ r = k ∘ foot := fun k ↦ funext fun i ↦ by simp [hr]
  simp only [this]

/-- **The rank of the gauged region** is `|G|^{|ΔΓ|-1} dim W`, where `ΔΓ` is the set of vertices
with a boundary leg. -/
theorem finrank_range_gaugedRegionMap [Nonempty ι] [FiniteDimensional ℂ W]
    (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) :
    Module.finrank ℂ (LinearMap.range (gaugedRegionMap Λ U T foot)) =
      Fintype.card G ^ ((Set.range foot).ncard - 1) * Module.finrank ℂ W := by
  classical
  have : Nonempty V := ‹Nonempty ι›.map foot
  have : Nonempty (Set.range foot) := (Set.range_nonempty foot).to_subtype
  have hr : LinearMap.range (gaugedRegionMap Λ U T foot) =
      LinearMap.range (gaugedRegionMap Λ U T (Subtype.val : Set.range foot → V)) :=
    le_antisymm (range_gaugedRegionMap_le Subtype.range_coe.ge)
      (range_gaugedRegionMap_le Subtype.range_coe.le)
  have hG := isGInjective_gaugedRegionMap hΛ hU hT
    (foot := (Subtype.val : Set.range foot → V)) Subtype.val_injective
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)
  set B := gaugedRegionMap Λ U T (Subtype.val : Set.range foot → V)
  set I := (boundaryRep (Set.range foot) ρ).invariants
  have hI : LinearMap.range B = LinearMap.range (B ∘ₗ I.subtype) := by
    refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨f, rfl⟩
    exact ⟨⟨_, (boundaryRep _ ρ).averageMap_invariant f⟩,
      apply_averageMap_of_forall_comp_eq hG.invariant f⟩
  rw [hr, hI, LinearMap.finrank_range_of_inj, finrank_invariants_boundaryRep,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [injective_iff_map_eq_zero]
  exact fun x hx ↦ Subtype.ext (hG.injOn_invariants x.val x.property hx)

/-- **The bulk states of the gauged region**, with or without corners. On a connected region with
injective `A_Γ`, a state `Ψ` is in the range of the gauged map if and only if it is supported on
the link labels without flux, is invariant under the gauge transformations at the vertices without
boundary legs, and its value at the link labels of `k` lies in `U(k)` applied to the range of
`A_Γ`. These are the states annihilated by the gauged parent Hamiltonian term
`1 - 𝒢_Γ[1 - h_Γ] ∏_{v ∈ Γ°} P_v` of arXiv:1407.1025v2, lines 209–222. -/
theorem mem_range_gaugedRegionMap_iff [Nonempty V] (hΛ : ∀ x y : V, Nonempty (Λ.Path x y))
    {ρ : Representation ℂ G W} (hU : ∀ g w, U (fun _ ↦ g) (T w) = T (ρ g w))
    (hT : Function.Injective T) (Ψ : (E → G) → M) :
    Ψ ∈ LinearMap.range (gaugedRegionMap Λ U T foot) ↔
      (∀ τ, (∀ k : V → G, τ ≠ GroupElement.gaugeAct (Λ := Λ) k 1) → Ψ τ = 0) ∧
      (∀ h : V → G, (∀ i, h (foot i) = 1) → ∀ τ,
        Ψ (GroupElement.gaugeAct (Λ := Λ) h τ) = U h (Ψ τ)) ∧
      ∀ k : V → G, U k⁻¹ (Ψ (GroupElement.gaugeAct (Λ := Λ) k 1)) ∈ LinearMap.range T := by
  classical
  have hUinv : ∀ (k : V → G) (m : M), U k⁻¹ (U k m) = m := fun k m ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hUinv' : ∀ (k : V → G) (m : M), U k (U k⁻¹ m) = m := fun k m ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun τ hτ ↦ ?_, fun h hh τ ↦ ?_, fun k ↦ ?_⟩
    · rw [gaugedRegionMap_apply]
      simp [hτ]
    · simp only [gaugedRegionMap_apply, map_smul, map_sum]
      congr 1
      refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k ↦ ?_).symm
      have h1 : GroupElement.gaugeAct (Λ := Λ) h τ = GroupElement.gaugeAct (Λ := Λ) (h * k) 1 ↔
          τ = GroupElement.gaugeAct (Λ := Λ) k 1 := by
        rw [← GroupElement.gaugeAct_gaugeAct]
        refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]⟩
        have := congrArg (GroupElement.gaugeAct (Λ := Λ) h⁻¹) e
        rw [GroupElement.gaugeAct_gaugeAct, GroupElement.gaugeAct_gaugeAct, inv_mul_cancel] at this
        simpa only [show ∀ τ' : E → G, GroupElement.gaugeAct (Λ := Λ) (1 : V → G) τ' = τ' from
          fun τ' ↦ funext fun e ↦ by simp [GroupElement.gaugeAct]] using this
      have h2 : (h * k) ∘ foot = k ∘ foot := funext fun i ↦ by simp [hh i]
      simp only [Equiv.coe_mulLeft, h1, h2, map_mul, mul_apply_eq_comp]
      split_ifs <;> simp
    · rw [gaugedRegionMap_gaugeAct hΛ hU, map_smul, hUinv, ← map_smul]
      exact ⟨_, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    choose w hw using h3
    have hw' : ∀ k, Ψ (GroupElement.gaugeAct (Λ := Λ) k 1) = U k (T (w k)) := fun k ↦ by
      rw [hw, hUinv']
    -- `w k` depends only on the labels at the feet of the legs.
    have hdep : ∀ k k' : V → G, k ∘ foot = k' ∘ foot → w k = w k' := by
      intro k k' hkk
      apply hT
      have := h2 (k * k'⁻¹) (fun i ↦ by
        have := congrFun hkk i
        simp only [Function.comp_apply] at this
        simp [this]) (GroupElement.gaugeAct (Λ := Λ) k' 1)
      rw [GroupElement.gaugeAct_gaugeAct, inv_mul_cancel_right, hw', hw', ← mul_apply_eq_comp,
        ← map_mul, inv_mul_cancel_right] at this
      simpa only [hUinv] using congrArg (U k⁻¹) this
    have hwc : ∀ (k : V → G) (c : G), ρ c (w fun v ↦ k v * c) = w k := by
      intro k c
      apply hT
      have := hw' fun v ↦ k v * c
      have e : GroupElement.gaugeAct (Λ := Λ) (fun v ↦ k v * c) 1 =
          GroupElement.gaugeAct (Λ := Λ) k 1 :=
        ((gaugeAct_one_eq_gaugeAct_one_iff hΛ _ _).mpr ⟨c, rfl⟩).symm
      rw [e, hw', show (fun v ↦ k v * c) = k * fun _ ↦ c from rfl, map_mul, mul_apply_eq_comp,
        hU] at this
      have h4 := (congrArg (U k⁻¹) this).symm
      rw [hUinv, hUinv] at h4
      exact h4
    let f : (ι → G) → W := fun κ ↦
      if h : ∃ k : V → G, k ∘ foot = κ then w h.choose else 0
    have hf : ∀ k : V → G, f (k ∘ foot) = w k := fun k ↦ by
      have h : ∃ k' : V → G, k' ∘ foot = k ∘ foot := ⟨k, rfl⟩
      simp only [f, h, dite_true]
      exact hdep _ _ h.choose_spec
    have hc' : (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
    refine ⟨((Fintype.card G : ℂ)⁻¹ ^ Fintype.card V)⁻¹ • (Fintype.card G : ℂ)⁻¹ • f,
      funext fun τ ↦ ?_⟩
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    by_cases hτ : ∃ k : V → G, τ = GroupElement.gaugeAct (Λ := Λ) k 1
    · obtain ⟨k, rfl⟩ := hτ
      have hs : ∀ c : G, boundaryRep ι ρ c f (k ∘ foot) = w k := fun c ↦ by
        rw [boundaryRep_apply, ← hwc k c, ← hf fun v ↦ k v * c]
        rfl
      rw [gaugedRegionMap_gaugeAct hΛ hU, hw']
      simp only [hs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, map_smul,
        smul_smul]
      rw [show _ * _ = (1 : ℂ) by field_simp, one_smul]
    · push Not at hτ
      rw [h1 τ hτ, gaugedRegionMap_apply]
      simp [hτ]

end Map

end PEPS

end LGT
