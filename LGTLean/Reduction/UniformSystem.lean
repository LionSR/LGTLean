/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import LGTLean.Gauge.TensorSystem
import LGTLean.Reduction.EnergyDensityGauge

/-!
# Uniform gauge systems, and the order of the vertices

A gauge system is uniform in a product basis (`LGT.GaugeSystem.IsUniform`) if every link carries the
same link algebra and every vertex the same matter, and an operator of a link or a vertex changes
only the label of this link or vertex, with matrix elements that do not depend on the link or the
vertex.

The hopping terms `ψ†_x U ψ_y` of fermions contain the Jordan–Wigner strings `∏_{l < x} τ_l`, for
which a linear order of the vertices is chosen. **The ground state energy does not depend on this
order** (`LGT.GaugeSystem.groundEnergyOn_interactionOp_eq_of_order`), as is well known: two orders
are related by the diagonal unitary that multiplies a basis state by `-1` for every pair of vertices
with odd occupation whose order is different.

## Main definitions

* `LGT.GaugeSystem.IsUniform` — the gauge systems considered.
* `LGT.GaugeSystem.orderSign` — the sign of a basis state that relates two orders.

## Main results

* `LGT.GaugeSystem.isUniform_tensor` — tensor products of the same link and matter spaces.
* `LGT.GaugeSystem.orderOp_mul_interactionOp_mul` — the magnetic and hopping terms for two orders.
* `LGT.GaugeSystem.groundEnergyOn_interactionOp_eq_of_order` — **the energy does not depend on the
  order of the vertices**.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

/-- A diagonal operator with real entries is symmetric. -/
theorem isAdjoint_diagOp {X M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M}
    (s : X → ℝ) : IsAdjoint b (diagOp b s) (diagOp b s) := isAdjoint_iff_repr.2 fun x x' ↦ by
  classical
  rw [repr_diagOp, repr_diagOp, b.repr_self, b.repr_self]
  by_cases h : x = x'
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The ground state energy does not change under the conjugation by a diagonal operator of signs.
-/
theorem groundEnergyOn_diagOp_conj {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis X ℂ M} {s : X → ℝ} (hs : ∀ x, s x * s x = 1) (H : Module.End ℂ M)
    (T : Set X) :
    groundEnergyOn b (diagOp b s * H * diagOp b s) T = groundEnergyOn b H T := by
  have hK : diagOp b s * diagOp b s = 1 := b.ext fun x ↦ by
    rw [Module.End.mul_apply, diagOp_basis, map_smul, diagOp_basis, smul_smul, ← Complex.ofReal_mul,
      hs, Complex.ofReal_one, one_smul, Module.End.one_apply]
  have hK' : ∀ y, diagOp b s (diagOp b s y) = y := fun y ↦ LinearMap.congr_fun hK y
  have hadj : ∀ u v, basisInner b (diagOp b s u) v = basisInner b u (diagOp b s v) :=
    isAdjoint_diagOp s
  rw [groundEnergyOn, groundEnergyOn]
  congr 1
  ext r
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨diagOp b s y, ⟨fun x hx ↦ by rw [repr_diagOp, h1 x hx, mul_zero], ?_⟩, ?_⟩
    · rw [hadj, hK', h2]
    · dsimp only
      rw [hadj]
      rfl
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨diagOp b s y, ⟨fun x hx ↦ by rw [repr_diagOp, h1 x hx, mul_zero], ?_⟩, ?_⟩
    · rw [hadj, hK', h2]
    · dsimp only
      rw [hadj, Module.End.mul_apply, Module.End.mul_apply, hK', hK']

end FluxTail

namespace GaugeSystem

open FluxTail

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {AL AM Y Z M : Type*} [Ring AL]
  [Algebra ℂ AL] [Ring AM] [Algebra ℂ AM] [AddCommGroup M] [Module ℂ M]

/-- **A gauge system with the same link at every link and the same matter at every vertex, in a
product basis**: an operator `a` of a link changes the label of this link only, with the matrix
elements `ρ a` that do not depend on the link, and an operator of a vertex likewise. -/
structure IsUniform (S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M))
    (b : Module.Basis ((V → Y) × (E → Z)) ℂ M) (ℓ : GaugeLink D AL) (μ : Matter D AM)
    (ρ : AL → Z → Z →₀ ℂ) (η : AM → Y → Y →₀ ℂ) : Prop where
  link : ∀ e, S.link e = ℓ
  matter : ∀ v, S.matter v = μ
  linkEmb : ∀ e a x, S.linkEmb e a (b x) =
    (ρ a (x.2 e)).sum fun z c ↦ c • b (x.1, Function.update x.2 e z)
  matterEmb : ∀ v a x, S.matterEmb v a (b x) =
    (η a (x.1 v)).sum fun y c ↦ c • b (Function.update x.1 v y, x.2)

/-- **Tensor products of the same link and matter spaces** are uniform in the product of bases. -/
theorem isUniform_tensor [Finite V] [Finite E] {ML MM : Type*} [AddCommGroup ML] [Module ℂ ML]
    [AddCommGroup MM] [Module ℂ MM] (Λ : Lattice V E) (ℓ : GaugeLink D (Module.End ℂ ML))
    (μ : Matter D (Module.End ℂ MM)) (bM : Module.Basis Y ℂ MM) (bL : Module.Basis Z ℂ ML) :
    (tensor Λ (fun _ ↦ ℓ) (fun _ ↦ μ)).IsUniform
      ((Basis.piTensorProduct fun _ : V ↦ bM).tensorProduct
        (Basis.piTensorProduct fun _ : E ↦ bL)) ℓ μ
      (fun a z ↦ bL.repr (a (bL z))) (fun a y ↦ bM.repr (a (bM y))) := by
  have hb : ∀ x : (V → Y) × (E → Z), (Basis.piTensorProduct fun _ : V ↦ bM).tensorProduct
      (Basis.piTensorProduct fun _ : E ↦ bL) x = PiTensorProduct.tprod ℂ (fun v ↦ bM (x.1 v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun e ↦ bL (x.2 e)) := fun x ↦ by
    rw [Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun e a x ↦ ?_, fun v a x ↦ ?_⟩
  · rw [hb, tensor_linkEmb_tprod]
    conv_lhs => rw [← bL.linearCombination_repr (a (bL (x.2 e))), Finsupp.linearCombination_apply]
    rw [Finsupp.sum, MultilinearMap.map_update_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    beta_reduce
    rw [MultilinearMap.map_update_smul, TensorProduct.tmul_smul, hb]
    congr 3
    exact (Function.comp_update (fun s ↦ bL s) x.2 e z).symm
  · rw [hb, tensor_matterEmb_tprod]
    conv_lhs => rw [← bM.linearCombination_repr (a (bM (x.1 v))), Finsupp.linearCombination_apply]
    rw [Finsupp.sum, MultilinearMap.map_update_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    beta_reduce
    rw [MultilinearMap.map_update_smul, ← TensorProduct.smul_tmul', hb]
    congr 3
    exact (Function.comp_update (fun s ↦ bM s) x.1 v y).symm

namespace IsUniform

variable {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} (hS : S.IsUniform b ℓ μ ρ η)

include hS

theorem U_apply (e : E) (j k : n) : S.U e j k = S.linkEmb e (ℓ.U j k) :=
  congrArg (fun ℓ' : GaugeLink D AL ↦ S.linkEmb e (ℓ'.U j k)) (hS.link e)

theorem Urev_apply (e : E) (j k : n) : S.Urev e j k = S.linkEmb e (ℓ.Urev j k) :=
  congrArg (fun ℓ' : GaugeLink D AL ↦ S.linkEmb e (ℓ'.Urev j k)) (hS.link e)

theorem creation_apply (v : V) (j : n) : S.creation v j = S.matterEmb v (μ.ψdag j) :=
  congrArg (fun μ' : Matter D AM ↦ S.matterEmb v (μ'.ψdag j)) (hS.matter v)

theorem annihilation_apply (v : V) (j : n) : S.annihilation v j = S.matterEmb v (μ.ψ j) :=
  congrArg (fun μ' : Matter D AM ↦ S.matterEmb v (μ'.ψ j)) (hS.matter v)

/-- An operator of a link without matrix element between two states with the label `z₀`. -/
theorem indexUnit_mul_linkEmb_mul [DecidableEq Z] {a : AL} {z₀ : Z} (ha : ρ a z₀ z₀ = 0) (e : E) :
    indexUnit b e z₀ z₀ * S.linkEmb e a * indexUnit b e z₀ z₀ = 0 := b.ext fun x ↦ by
  rw [Module.End.mul_apply, Module.End.mul_apply, indexUnit_basis, LinearMap.zero_apply]
  split_ifs with hx
  · rw [← hx, Function.update_eq_self, hS.linkEmb, map_finsuppSum]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have h0 : z ≠ x.2 e := by
      rintro rfl
      rw [← hx] at ha
      exact Finsupp.mem_support_iff.1 hz ha
    beta_reduce
    rw [map_smul, indexUnit_basis, ite_eq_right (by simpa using h0), smul_zero]
  · rw [map_zero, map_zero]

variable {τ : AM} {ε : Y → ℂ} (hτ : ∀ y, η τ y = Finsupp.single y (ε y))

include hτ

/-- A string multiplies a basis state by the product of the signs of the labels. -/
theorem jwStringOn_basis (s : Finset V)
    (x : (V → Y) × (E → Z)) :
    S.jwStringOn (fun _ ↦ τ) s (b x) = (∏ v ∈ s, ε (x.1 v)) • b x := by
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert v s hv ih =>
    rw [Finset.insert_eq, S.jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, Module.End.mul_apply, ih, map_smul, hS.matterEmb, hτ,
      Finsupp.sum_single_index (by simp), Function.update_eq_self, smul_smul, ← Finset.insert_eq,
      Finset.prod_insert hv, mul_comm]

omit hτ in
/-- The matrix elements of an operator of a vertex. -/
theorem repr_matterEmb_basis (v : V) (a : AM) (x : (V → Y) × (E → Z)) (y : Y) :
    b.repr (S.matterEmb v a (b x)) (Function.update x.1 v y, x.2) = η a (x.1 v) y := by
  classical
  rw [hS.matterEmb, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single y (fun y' _ hy' ↦ ?_) fun h ↦ ?_]
  · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    intro h
    exact hy' (by simpa using (congrFun (congrArg Prod.fst h) v).symm)
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul, map_zero, Finsupp.zero_apply]

/-- An operator of a vertex that anticommutes with the string element changes the sign of the label.
-/
theorem sign_eq_neg {v : V} {a : AM} (ha : τ * a = -(a * τ)) {x : (V → Y) × (E → Z)} {y : Y}
    (hy : η a (x.1 v) y ≠ 0) : ε y = -ε (x.1 v) := by
  have hd : ∀ x, S.matterEmb v τ (b x) = ε (x.1 v) • b x := fun x ↦ by
    simpa [jwStringOn_singleton] using hS.jwStringOn_basis hτ {v} x
  have h := congrArg (fun A : Module.End ℂ M ↦ b.repr (A (b x)) (Function.update x.1 v y, x.2))
    (congrArg (S.matterEmb v) ha)
  simp only [map_mul, map_neg, Module.End.mul_apply, LinearMap.neg_apply, hd, map_smul,
    Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hS.repr_matterEmb_basis] at h
  rw [← neg_mul, repr_of_diagonal (a := fun x ↦ ε (x.1 v)) hd, hS.repr_matterEmb_basis,
    show (Function.update x.1 v y, x.2).1 v = y from Function.update_self ..] at h
  exact mul_right_cancel₀ hy h

end IsUniform

/-! ### Two orders of the vertices -/

section Order

/-- The sign `-1` for two labels of negative sign. -/
def pairSign (ε : Y → ℂ) (y y' : Y) : ℝ := by
  classical exact if ε y = 1 ∨ ε y' = 1 then 1 else -1

open Classical in
/-- **The sign that relates two orders of the vertices**: `-1` for every pair of vertices with
labels of negative sign whose order is different. -/
def orderSign [Fintype V] (o o' : LinearOrder V) (ε : Y → ℂ) (m : V → Y) : ℝ :=
  ∏ u, ∏ w, if o.lt u w ∧ o'.lt w u then pairSign ε (m u) (m w) else 1

omit [DecidableEq V] in
theorem pairSign_mul_self (ε : Y → ℂ) (y y' : Y) : pairSign ε y y' * pairSign ε y y' = 1 := by
  rw [pairSign]
  split_ifs <;> norm_num

omit [DecidableEq V] in
theorem orderSign_mul_self [Fintype V] (o o' : LinearOrder V) (ε : Y → ℂ) (m : V → Y) :
    orderSign o o' ε m * orderSign o o' ε m = 1 := by
  simp only [orderSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun u _ ↦ Finset.prod_eq_one fun w _ ↦ ?_
  split_ifs
  · exact pairSign_mul_self _ _ _
  · exact one_mul 1

/-- If the sign of one label changes, the sign of the pair changes by that of the other label. -/
theorem pairSign_mul_pairSign {ε : Y → ℂ} (hε : ∀ y, ε y * ε y = 1) {y y₁ : Y} (h : ε y₁ = -ε y)
    (y' : Y) : ((pairSign ε y₁ y' : ℝ) : ℂ) * (pairSign ε y y' : ℝ) = ε y' := by
  rcases mul_self_eq_one_iff.1 (hε y) with h1 | h1 <;>
    rcases mul_self_eq_one_iff.1 (hε y') with h2 | h2 <;>
      simp [pairSign, h, h1, h2, neg_eq_iff_add_eq_zero]

theorem pairSign_comm (ε : Y → ℂ) (y y' : Y) : pairSign ε y y' = pairSign ε y' y := by
  simp only [pairSign, or_comm]

open Classical in
/-- If the sign of the label of `v` changes, the sign that relates two orders changes by the signs
of the vertices whose order relative to `v` is different. -/
theorem orderSign_update_mul [Fintype V] (o o' : LinearOrder V) {ε : Y → ℂ}
    (hε : ∀ y, ε y * ε y = 1) (m : V → Y) (v : V) {y : Y} (h : ε y = -ε (m v)) :
    ((orderSign o o' ε (Function.update m v y) : ℝ) : ℂ) * (orderSign o o' ε m : ℝ) =
      (∏ w with o.lt w v, ε (m w)) * ∏ w with o'.lt w v, ε (m w) := by
  have hirr : ∀ (o : LinearOrder V) (w : V), ¬o.lt w w := fun o w ↦ by
    let := o
    exact lt_irrefl w
  have hlt : ∀ (o : LinearOrder V) (w : V), w ≠ v → (o.lt w v ↔ ¬o.lt v w) := fun o w hw ↦ by
    let := o
    exact ⟨fun h1 ↦ lt_asymm h1, fun h1 ↦ (lt_or_gt_of_ne hw).resolve_right h1⟩
  have h1 : ∀ u w, (((if o.lt u w ∧ o'.lt w u then
      pairSign ε (Function.update m v y u) (Function.update m v y w) else 1 : ℝ)) : ℂ) *
        ((if o.lt u w ∧ o'.lt w u then pairSign ε (m u) (m w) else 1 : ℝ) : ℂ) =
      (if u = v then if o.lt v w ∧ o'.lt w v then ε (m w) else 1 else 1) *
        if w = v then if o.lt u v ∧ o'.lt v u then ε (m u) else 1 else 1 := fun u w ↦ by
    by_cases h2 : o.lt u w ∧ o'.lt w u
    · have huw : u ≠ w := fun h3 ↦ by subst h3; exact hirr o _ h2.1
      by_cases hu : u = v
      · subst hu
        have h3 : ((pairSign ε y (m w) : ℝ) : ℂ) * (pairSign ε (m u) (m w) : ℝ) = ε (m w) :=
          pairSign_mul_pairSign hε h (m w)
        simpa [h2, huw, Ne.symm huw] using h3
      · by_cases hw : w = v
        · subst hw
          have h3 : ((pairSign ε (m u) y : ℝ) : ℂ) * (pairSign ε (m u) (m w) : ℝ) = ε (m u) := by
            rw [pairSign_comm ε _ y, pairSign_comm ε _ (m w)]
            exact pairSign_mul_pairSign hε h (m u)
          simpa [h2, huw] using h3
        · have h3 := pairSign_mul_self ε (m u) (m w)
          simp only [h2, hu, hw, and_self, ite_true, ite_false, Function.update_of_ne, ne_eq,
            not_false_eq_true, mul_one]
          exact_mod_cast h3
    · rw [ite_eq_right h2, ite_eq_right h2]
      have h3 : u = v → ¬(o.lt v w ∧ o'.lt w v) := fun h3 ↦ h3 ▸ h2
      have h4 : w = v → ¬(o.lt u v ∧ o'.lt v u) := fun h4 ↦ h4 ▸ h2
      by_cases hu : u = v <;> by_cases hw : w = v <;> simp_all
  rw [orderSign, orderSign, Complex.ofReal_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp only [Complex.ofReal_prod, ← Finset.prod_mul_distrib, h1]
  simp only [Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single v (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp only [ite_true, Finset.prod_ite_eq', Finset.mem_univ, Finset.prod_filter]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  by_cases hw : w = v
  · subst hw
    rw [ite_eq_right (hirr o w), ite_eq_right (hirr o' w)]
    split_ifs with h2
    · exact absurd h2.1 (hirr o w)
    · rfl
  · have h5 := hlt o w hw
    have h6 := hlt o' w hw
    by_cases h7 : o.lt v w <;> by_cases h8 : o'.lt v w <;> simp [h5, h6, h7, h8, hε]

variable {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} (hS : S.IsUniform b ℓ μ ρ η) {τ : AM} {ε : Y → ℂ}
  (hτ : ∀ y, η τ y = Finsupp.single y (ε y)) (hε : ∀ y, ε y * ε y = 1) [Fintype V]

variable (b ε) in
/-- The diagonal operator of the signs that relate two orders. -/
def orderOp (o o' : LinearOrder V) : Module.End ℂ M :=
  diagOp b fun x ↦ orderSign o o' ε x.1

omit [DecidableEq V] [DecidableEq E] in
theorem orderOp_mul_self (o o' : LinearOrder V) : orderOp b ε o o' * orderOp b ε o o' = 1 :=
  b.ext fun x ↦ by
    rw [orderOp, Module.End.mul_apply, diagOp_basis, map_smul, diagOp_basis, smul_smul,
      ← Complex.ofReal_mul, orderSign_mul_self, Complex.ofReal_one, one_smul, Module.End.one_apply]

include hS

/-- The signs that relate two orders commute with the operators of the links. -/
theorem commute_orderOp_linkEmb (o o' : LinearOrder V) (e : E) (a : AL) :
    Commute (orderOp b ε o o') (S.linkEmb e a) := b.ext fun x ↦ by
  rw [orderOp, Module.End.mul_apply, Module.End.mul_apply, diagOp_basis, map_smul, hS.linkEmb,
    map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun z _ ↦ ?_
  rw [map_smul, diagOp_basis, smul_comm]

theorem commute_orderOp_wilsonLine (o o' : LinearOrder V) {x y : V} (p : Λ.Path x y) (j k : n) :
    Commute (orderOp b ε o o') (S.wilsonLine p j k) := by
  rw [S.wilsonLine_eq_prod_steps]
  generalize p.steps = l
  induction l generalizing j with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply]
    split_ifs
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply]
    refine Commute.sum_right _ _ _ fun k' _ ↦ (Commute.mul_right ?_ (ih k'))
    split_ifs
    · rw [hS.Urev_apply]
      exact commute_orderOp_linkEmb hS o o' _ _
    · rw [hS.U_apply]
      exact commute_orderOp_linkEmb hS o o' _ _

include hτ hε

/-- **The operators of a vertex that change the sign of its label, dressed with the strings of two
orders**, are related by the signs. -/
theorem orderOp_mul_jwString_mul (o o' : LinearOrder V) (v : V) {a : AM}
    (ha : τ * a = -(a * τ)) :
    orderOp b ε o o' * (@jwString _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o _ v *
      S.matterEmb v a) * orderOp b ε o o' =
        @jwString _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o' _ v *
          S.matterEmb v a := b.ext fun x ↦ by
  have hs : ∀ (o : LinearOrder V) (y : Y), ∏ w with o.lt w v, ε (Function.update x.1 v y w) =
      ∏ w with o.lt w v, ε (x.1 w) := fun o y ↦ Finset.prod_congr rfl fun w hw ↦ by
    rw [Function.update_of_ne]
    rintro rfl
    let := o
    exact lt_irrefl w (Finset.mem_filter.1 hw).2
  have hs2 : ∀ o : LinearOrder V, (∏ w with o.lt w v, ε (x.1 w)) *
      ∏ w with o.lt w v, ε (x.1 w) = 1 := fun o ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun w _ ↦ hε _
  have h1 : ∀ (o : LinearOrder V) (y : Y), @jwString _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S
      (fun _ ↦ τ) o _ v (b (Function.update x.1 v y, x.2)) =
        (∏ w with o.lt w v, ε (x.1 w)) • b (Function.update x.1 v y, x.2) := fun o y ↦ by
    rw [← hs o y]
    exact hS.jwStringOn_basis hτ _ _
  simp only [Module.End.mul_apply, orderOp, diagOp_basis, map_smul, hS.matterEmb, map_finsuppSum,
    h1, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [smul_smul]
  congr 1
  have h2 := orderSign_update_mul o o' hε x.1 v
    (hS.sign_eq_neg hτ ha (Finsupp.mem_support_iff.1 hy))
  set p : LinearOrder V → ℂ := fun o ↦ ∏ w with o.lt w v, ε (x.1 w) with hp
  have h3 : (orderSign o o' ε (Function.update x.1 v y) : ℂ) * (orderSign o o' ε x.1 : ℝ) =
      p o * p o' := by
    rw [h2]
    congr!
  have h4 : p o * p o = 1 := hs2 o
  change (orderSign o o' ε x.1 : ℂ) * (η a (x.1 v) y * (p o * (orderSign o o' ε _ : ℝ))) =
    η a (x.1 v) y * p o'
  linear_combination (η a (x.1 v) y * p o) * h3 + (η a (x.1 v) y * p o') * h4

/-- **The hopping terms for two orders of the vertices are related by the signs.** -/
theorem orderOp_mul_fermionHopping_mul (hJ : μ.IsJWString τ) (o o' : LinearOrder V) {x y : V}
    (p : Λ.Path x y) :
    orderOp b ε o o' * @fermionHopping _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o _ _ _
        p * orderOp b ε o o' =
      @fermionHopping _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o' _ _ _ p := by
  have hK : orderOp b ε o o' * orderOp b ε o o' = 1 := orderOp_mul_self o o'
  have h1 : ∀ v j, orderOp b ε o o' * @jwCreation _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S
      (fun _ ↦ τ) o _ v j * orderOp b ε o o' =
        @jwCreation _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o' _ v j := fun v j ↦ by
    simp only [jwCreation, hS.creation_apply]
    exact orderOp_mul_jwString_mul hS hτ hε o o' v (hJ.anticomm_ψdag j)
  have h2 : ∀ v j, orderOp b ε o o' * @jwAnnihilation _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S
      (fun _ ↦ τ) o _ v j * orderOp b ε o o' =
        @jwAnnihilation _ _ _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S (fun _ ↦ τ) o' _ v j :=
    fun v j ↦ by
      simp only [jwAnnihilation, hS.annihilation_apply]
      exact orderOp_mul_jwString_mul hS hτ hε o o' v (hJ.anticomm_ψ j)
  have h3 := commute_orderOp_wilsonLine (ε := ε) hS o o' p
  simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← h1, ← h2]
  simp only [mul_assoc]
  rw [← mul_assoc (orderOp b ε o o') (S.wilsonLine p j k), (h3 j k).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (orderOp b ε o o') (orderOp b ε o o'), hK, one_mul]

variable {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- **The magnetic and hopping terms for two orders of the vertices are related by the signs.** -/
theorem orderOp_mul_interactionOp_mul (hJ : μ.IsJWString τ) (o o' : LinearOrder V) (k : P ⊕ E) :
    orderOp b ε o o' * @interactionOp _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S o _ (fun _ ↦ τ) _ plaq β
        t k * orderOp b ε o o' =
      @interactionOp _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S o' _ (fun _ ↦ τ) _ plaq β t k := by
  have hK : orderOp b ε o o' * orderOp b ε o o' = 1 := orderOp_mul_self o o'
  cases k with
  | inl p =>
    have h : ∀ {v : V} (p : Λ.Path v v),
        orderOp b ε o o' * S.wilsonLoop p * orderOp b ε o o' = S.wilsonLoop p := fun p ↦ by
      have h1 : Commute (orderOp b ε o o') (S.wilsonLoop p) :=
        Commute.sum_right _ _ _ fun j _ ↦ commute_orderOp_wilsonLine hS o o' p j j
      rw [h1.eq, mul_assoc, hK, mul_one]
    simp only [interactionOp, Sum.elim_inl, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h]
  | inr e =>
    simp only [interactionOp, Sum.elim_inr, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      orderOp_mul_fermionHopping_mul hS hτ hε hJ]

/-- **The ground state energy does not depend on the order of the vertices** in the Jordan–Wigner
strings, for every diagonal energy `d` and every set `T` of basis states. -/
theorem groundEnergyOn_interactionOp_eq_of_order [Fintype E] [Fintype P] (hJ : μ.IsJWString τ)
    (o o' : LinearOrder V) (d : (V → Y) × (E → Z) → ℝ) (T : Set ((V → Y) × (E → Z))) :
    groundEnergyOn b (diagOp b d + ∑ k, @interactionOp _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S o _
        (fun _ ↦ τ) _ plaq β t k) T =
      groundEnergyOn b (diagOp b d + ∑ k, @interactionOp _ _ _ _ _ _ _ Λ D _ _ _ _ _ _ _ _ _ S o' _
        (fun _ ↦ τ) _ plaq β t k) T := by
  rw [← groundEnergyOn_diagOp_conj (b := b) (s := fun x ↦ orderSign o o' ε x.1)
    (fun x ↦ orderSign_mul_self o o' ε x.1)]
  congr 1
  change orderOp b ε o o' * _ * orderOp b ε o o' = _
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine b.ext fun x ↦ ?_
    rw [orderOp, Module.End.mul_apply, Module.End.mul_apply, diagOp_basis, map_smul, diagOp_basis,
      map_smul, map_smul, diagOp_basis, smul_smul, smul_smul, mul_right_comm, ← Complex.ofReal_mul,
      orderSign_mul_self, Complex.ofReal_one, one_mul]
  · exact Finset.sum_congr rfl fun k _ ↦ orderOp_mul_interactionOp_mul hS hτ hε hJ o o' k

end Order

end GaugeSystem

end LGT
