/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexEmbedding
import LGTLean.Models.YangMills.StringTerms

/-!
# The terms of a part of a finite or infinite lattice with fermions

Let `Λ'` be a part of the lattice `Λ`, finite or infinite, for example a torus with its vertices in
a fundamental domain of `ℤ^D` and with links across its boundary that are added to `Λ`. The
configurations of `Λ'` are extended by a fixed configuration `y` in which the vertices of `Λ`
outside `Λ'` that are in strings of vertices of `Λ'` are even. Let the string of every vertex of
`Λ'` in `Λ` meet `Λ'` in its string in `Λ'`. It may pass through other vertices. Then the plaquettes and the hopping terms of `Λ'` in `Λ`
map the extended states to the extensions of their images in `Λ'`
(`LGT.YangMills.MatterSites.IsFermionMatter.stringCoupling_extend`).

So the ground state of a torus, extended to `ℤ^D`, is an eigenvector of the sum of its terms on
`ℤ^D`, and it is the same operator on all tori that contain its strings.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff LGT.PatternGap
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P V' E' P' : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {Λ' : Lattice V' E'} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {plaq' : P' → Σ x : V', Λ'.Path x x}
  {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {β' : P' → ℂ} {t' : E' → ℂ} {N : V → Finset V}
  {N' : V' → Finset V'} {iV : V' ↪ V} {iE : E' ↪ E} {y : E ⊕ V → κ × m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐒'" => siteSystem b bm Λ' fun v ↦ matter (iV v)

local notation "𝐉" => extendFinsupp (siteEmb iV iE) y

omit [DecidableEq V] [DecidableEq V'] in
/-- The fermions at the vertices of a part of the lattice. -/
theorem comap (h : IsFermionMatter bm matter τ q) (iV : V' ↪ V) :
    IsFermionMatter bm (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) fun v ↦ q (iV v) where
  string _ := h.string _
  car _ := h.car _
  isAdjoint_string _ := h.isAdjoint_string _
  string_apply _ := h.string_apply _
  unitary _ := h.unitary _

/-- A string on a configuration. -/
theorem jwStringOn_basis_eq_prod (h : IsFermionMatter bm matter τ q) (T : Finset V)
    (k : E ⊕ V → κ × m) :
    (𝐒).jwStringOn τ T (𝐁 k) = (∏ v ∈ T, q v (k (.inr v)).2) • 𝐁 k := by
  induction T using Finset.induction_on with
  | empty => rw [jwStringOn_empty, Finset.prod_empty, one_smul]; rfl
  | insert v T hv ih =>
    have h0 : (𝐒).matterEmb v (τ v) (𝐁 k) = q v (k (.inr v)).2 • 𝐁 k := by
      have h1 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
          q v a.2 • b.tensorProduct bm a := fun a ↦ by
        rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, h.string_apply,
          TensorProduct.tmul_smul]
      have h2 : (𝐒).matterEmb v (τ v) =
          siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
      rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]
    rw [Finset.insert_eq, (𝐒).jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, h0, smul_smul, ← Finset.insert_eq,
      Finset.prod_insert hv, mul_comm]

/-- **The string of a vertex of the part.** -/
theorem jwStringOn_extend (h : IsFermionMatter bm matter τ q)
    {T : Finset V} (hy : ∀ w ∈ T, w ∉ Set.range iV → q w (y (.inr w)).2 = 1) {T' : Finset V'}
    (hT : ∀ v, iV v ∈ T ↔ v ∈ T') (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    (𝐒).jwStringOn τ T (𝐉 x) = 𝐉 ((𝐒').jwStringOn (fun v ↦ τ (iV v)) T' x) := by
  classical
  have h3 : (𝐒).jwStringOn τ T ∘ₗ 𝐉 = 𝐉 ∘ₗ (𝐒').jwStringOn (fun v ↦ τ (iV v)) T' := by
    refine (configBasisL2 (E' ⊕ V') (κ × m)).ext fun z ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extendFinsupp_basis,
      h.jwStringOn_basis_eq_prod, (h.comap iV).jwStringOn_basis_eq_prod, map_smul,
      extendFinsupp_basis]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not T fun w ↦ w ∈ Set.range iV]
    have h4 : ∏ w ∈ T with w ∉ Set.range iV,
        q w (extendEmb (siteEmb iV iE) y z (.inr w)).2 = 1 :=
      Finset.prod_eq_one fun w hw ↦ by
        have h1 : ¬∃ c', siteEmb iV iE c' = (.inr w : E ⊕ V) := by
          rintro ⟨e | v', h⟩
          · cases h
          · exact (Finset.mem_filter.1 hw).2 ⟨v', Sum.inr.inj h⟩
        rw [extendEmb_apply_of_notMem _ _ _ h1]
        exact hy w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2
    have h5 : T.filter (fun w ↦ w ∈ Set.range iV) = T'.map iV := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨h, w', rfl⟩
        exact ⟨w', (hT w').1 h, rfl⟩
      · rintro ⟨w', h, rfl⟩
        exact ⟨(hT w').2 h, w', rfl⟩
    rw [h4, mul_one, h5, Finset.prod_map]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h2 : extendEmb (siteEmb iV iE) y z (.inr (iV w)) = z (.inr w) :=
      extendEmb_apply (siteEmb iV iE) y z (.inr w)
    rw [h2]
  exact LinearMap.congr_fun h3 x

/-- An operator of a link of the part. -/
theorem linkAlg_extendFinsupp (e : E') (A : Module.End ℂ (Space D))
    (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    linkAlg V b bm (iE e) A (𝐉 x) = 𝐉 (linkAlg V' b bm e A x) :=
  siteAction_extendFinsupp (b.tensorProduct bm) (siteEmb iV iE) y (.inl e) _ x

/-- An operator of a vertex of the part. -/
theorem matterAlg_extendFinsupp (v : V') (A : Module.End ℂ Mm) (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    matterAlg E b bm (iV v) A (𝐉 x) = 𝐉 (matterAlg E' b bm v A x) :=
  siteAction_extendFinsupp (b.tensorProduct bm) (siteEmb iV iE) y (.inr v) _ x

/-- **A hop along a link of the part.** -/
theorem hopThrough_extend (h : IsFermionMatter bm matter τ q)
    (hy : ∀ v, ∀ w ∈ N (iV v), w ∉ Set.range iV → q w (y (.inr w)).2 = 1)
    (hN : ∀ v w, iV w ∈ N (iV v) ↔ w ∈ N' v) (e : E') (v w : V')
    (U : Matrix n n (Module.End ℂ (Space D))) (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    hopThrough b bm Λ matter τ N (iE e) (iV v) (iV w) U (𝐉 x) =
      𝐉 (hopThrough b bm Λ' (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) N' e v w U x) := by
  rw [hopThrough, hopThrough, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ j, (linkAlg V b bm (iE e) (U i j) * ((𝐒).jwStringOn τ (N (iV w)) *
      matterAlg E b bm (iV w) ((matter (iV w)).ψ j))) (𝐉 x) =
        𝐉 ((linkAlg V' b bm e (U i j) * ((𝐒').jwStringOn (fun v ↦ τ (iV v)) (N' w) *
          matterAlg E' b bm w ((matter (iV w)).ψ j))) x) := fun j ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, matterAlg_extendFinsupp,
      h.jwStringOn_extend (Λ' := Λ') (hy w) (hN w), linkAlg_extendFinsupp]
    rfl
  rw [mul_apply_eq_comp, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ ↦ h1 j, ← map_sum,
    mul_apply_eq_comp, matterAlg_extendFinsupp, h.jwStringOn_extend (Λ' := Λ') (hy v) (hN v),
    mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sum_apply]

/-- **A Wilson line of the part.** -/
theorem wilsonLine_extend {l : List (E × Bool)} {l' : List (E' × Bool)}
    (hl : l = l'.map (Prod.map iE id)) (i j : n) (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    (l.map fun s ↦ if s.2 then (𝐒).Urev s.1 else (𝐒).U s.1).prod i j (𝐉 x) =
      𝐉 ((l'.map fun s ↦ if s.2 then (𝐒').Urev s.1 else (𝐒').U s.1).prod i j x) := by
  subst hl
  induction l' generalizing i j x with
  | nil =>
    rw [List.map_nil, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  | cons s l' ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Matrix.mul_apply, Matrix.mul_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rcases s with ⟨e, _ | _⟩
    · exact linkAlg_extendFinsupp e (linkU D i a) _
    · exact linkAlg_extendFinsupp e (linkUrev D i a) _

/-- A Wilson loop of the part. -/
theorem wilsonLoop_extend {v : V} {v' : V'} (p : Λ.Path v v) (p' : Λ'.Path v' v')
    (hp : p.steps = p'.steps.map (Prod.map iE id)) (x : (E' ⊕ V' → κ × m) →₀ ℂ) :
    (𝐒).wilsonLoop p (𝐉 x) = 𝐉 ((𝐒').wilsonLoop p' x) := by
  have h1 : (𝐒).wilsonLoop p = ∑ i, (𝐒).wilsonLine p i i := rfl
  have h2 : (𝐒').wilsonLoop p' = ∑ i, (𝐒').wilsonLine p' i i := rfl
  rw [h1, h2, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [wilsonLine_eq_prod_steps, wilsonLine_eq_prod_steps]
  exact wilsonLine_extend (matter := matter) (Λ' := Λ') hp i i x

/-- **The plaquettes and the hopping terms of a part of the lattice** map the extension of a state
of the part to the extension of its image: the part `Λ'` of `Λ` has the plaquettes `iP p`, the
string of a vertex of `Λ'` in `Λ` meets `Λ'` in its string in `Λ'`, and the other vertices of the
string are even in the configuration `y`. -/
theorem stringCoupling_extend (h : IsFermionMatter bm matter τ q)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hΛ : IsSublattice Λ Λ' iV iE) {iP : P' → P}
    (hP : ∀ p, (plaq (iP p)).2.steps = (plaq' p).2.steps.map (Prod.map iE id))
    (hβ : ∀ p, β (iP p) = β' p) (ht : ∀ e, t (iE e) = t' e)
    (hy : ∀ v, ∀ w ∈ N (iV v), w ∉ Set.range iV → q w (y (.inr w)).2 = 1)
    (hN : ∀ v w, iV w ∈ N (iV v) ↔ w ∈ N' v) (hN0 : ∀ v, v ∉ N v) (i : P' ⊕ E') :
    Extends (siteEmb iV iE) y (stringCoupling b bm Λ matter τ N plaq β t (Sum.map iP iE i))
      (stringCoupling b bm Λ' (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) N' plaq' β' t' i) := by
  have hN0' : ∀ v, v ∉ N' v := fun v hv ↦ hN0 _ ((hN v v).2 hv)
  have h' := h.comap iV
  have hrev : ∀ p, (plaq (iP p)).2.reverse.steps =
      (plaq' p).2.reverse.steps.map (Prod.map iE id) := fun p ↦ by
    rw [Lattice.Path.steps_reverse, Lattice.Path.steps_reverse, hP, List.map_reverse,
      List.map_map, List.map_map]
    rfl
  have h1 : ∀ x, stringTerm b bm Λ matter τ N plaq (Sum.map iP iE i) (𝐉 x) =
        𝐉 (stringTerm b bm Λ' (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) N' plaq' i x) ∧
      stringTermAdjoint b bm Λ matter τ N plaq (Sum.map iP iE i) (𝐉 x) =
        𝐉 (stringTermAdjoint b bm Λ' (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) N' plaq' i
          x) := fun x ↦ by
    rcases i with p | e
    · exact ⟨wilsonLoop_extend _ _ (hP p) x, wilsonLoop_extend _ _ (hrev p) x⟩
    · simp only [Sum.map_inr, stringTerm, stringTermAdjoint, Sum.elim_inr, hΛ.src, hΛ.dst]
      exact ⟨h.hopThrough_extend hy hN e _ _ _ x, h.hopThrough_extend hy hN e _ _ _ x⟩
  have hz : (Sum.elim β t (Sum.map iP iE i) : ℂ) = Sum.elim β' t' i := by
    rcases i with p | e
    exacts [hβ p, ht e]
  have key : ∀ φ, stringCoupling b bm Λ matter τ N plaq β t (Sum.map iP iE i)
      (extendL2ᵢ (siteEmb iV iE) y φ) = extendL2ᵢ (siteEmb iV iE) y
        (stringCoupling b bm Λ' (fun v ↦ matter (iV v)) (fun v ↦ τ (iV v)) N' plaq' β' t' i φ) :=
    extendL2_extendL2ᵢ (siteEmb iV iE) y (h.isL2Bounded_smul_stringTerm hU hN0 _ _)
      (h'.isL2Bounded_smul_stringTerm hU hN0' _ i) fun x ↦ by
        rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul, (h1 x).1,
          (h1 x).2, hz]
  exact ⟨key, fun φ ↦ by
    rw [(h.isSelfAdjoint_stringCoupling hU hN0 _).star_eq,
      (h'.isSelfAdjoint_stringCoupling hU hN0' i).star_eq]
    exact key φ⟩

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
