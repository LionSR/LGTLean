/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Models.YangMills.GaugeElectric

/-!
# The Kogut–Susskind Hamiltonian after the removal of the gauge field

On a connected lattice with a spanning tree, any Kogut–Susskind Hamiltonian with fermionic matter
whose electric operators are multiples `c_e E_e²` of the quadratic Casimir operator acts on the
states `W χ` of `LGTLean.Models.YangMills.GaugeReduction` as an operator of the matter and of the
loops outside the tree (`LGT.YangMills.fermionicHamiltonian_embed`):

`H_red = Σ_e c_e Σ_a J_e(T_a)² + Σ_v M_v + Σ_p λ_p Tr W(p̂) + Σ_h ε_h ψ†_x W(ĥ) ψ_y`,

with `J_e` the charge of the link (`LGT.YangMills.linkCharge`) and `p̂` the path in the lattice with
the tree contracted. On a tree nothing of the gauge field remains
(`LGT.YangMills.fermionicHamiltonian_removal_symm_constant`): the electric energy is
`Σ_e c_e Σ_a (Σ_v flow_v(e) Q_v(T_a))²`, the hopping terms are `ψ†_x ψ_y`, and every Wilson loop is
the dimension `N` of the defining representation.

**The Coulomb form** (`LGT.YangMills.treeElectric_apply_eq_coulomb`). On the states without total
charge the electric energy of a tree is the interaction of all pairs of charges

`-(1/2) Σ_{v,w} d(v, w) Σ_a Q_v(T_a) Q_w(T_a)`,  `d(v, w) = Σ_e c_e (flow_v(e) - flow_w(e))²`,

where `d(v, w)` is the length of the path from `v` to `w` in the tree, a link `e` counting `c_e`.

Source: arXiv:1805.05190, `HQT` and `He` (lines 236–241), for `SU(N)` on the open chain.

## Main definitions

* `LGT.YangMills.reducedHamiltonian` — the operator `H_red`.
* `LGT.YangMills.treeElectric`, `LGT.YangMills.treeHamiltonian` — the operators of the matter on a
  tree.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

/-- **The Coulomb form of a square of partial charges**: for commuting operators `q_v` whose sum
annihilates `x`, `(Σ_v f_v q_v)² x = -(1/2) Σ_{v,w} (f_v - f_w)² q_v q_w x`. -/
theorem sum_smul_mul_self_apply {𝕜 M V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [Fintype V] {q : V → Module.End 𝕜 M} (hq : ∀ v w, Commute (q v) (q w))
    (f : V → 𝕜) {x : M} (hx : (∑ v, q v) x = 0) :
    ((∑ v, f v • q v) * ∑ v, f v • q v) x =
      -(1 / 2 : 𝕜) • ∑ v, ∑ w, (f v - f w) ^ 2 • (q v * q w) x := by
  have h1 : ∑ v, ∑ w, f v ^ 2 • (q v * q w) x = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      rw [← Finset.smul_sum]
      simp only [Module.End.mul_apply]
      rw [← map_sum, ← LinearMap.sum_apply, hx, map_zero, smul_zero]
  have h2 : ∑ v, ∑ w, f w ^ 2 • (q v * q w) x = 0 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [(hq w v).eq]
  have h3 : ((∑ v, f v • q v) * ∑ v, f v • q v) x = ∑ v, ∑ w, (f v * f w) • (q v * q w) x := by
    simp only [Finset.sum_mul_sum, LinearMap.sum_apply, smul_mul_smul_comm, LinearMap.smul_apply]
  have h4 : ∑ v, ∑ w, (f v - f w) ^ 2 • (q v * q w) x =
      ∑ v, ∑ w, f v ^ 2 • (q v * q w) x - (2 : 𝕜) • ∑ v, ∑ w, (f v * f w) • (q v * q w) x +
        ∑ v, ∑ w, f w ^ 2 • (q v * q w) x := by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by module
  rw [h3, h4, h1, h2, zero_sub, add_zero, smul_neg, neg_smul, neg_neg, smul_smul]
  norm_num

namespace YangMills

open RepFunctions

section Electric

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}
  {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  {ι : Type*} [Fintype ι]

/-- **The electric energy on a tree**, `Σ_e c_e Σ_a (Σ_v flow_v(e) Q_v(T_a))²`. -/
def treeElectric (Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)) (c : E → 𝕜)
    (t : ι → lieAlgebra D) : Module.End 𝕜 (⨂[𝕜] v, MM v) :=
  ∑ e, c e • ∑ a, (∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) *
    ∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))

variable {Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)}

omit [Fintype V] in
theorem commute_siteEnd_charge (Y : lieAlgebra D) (v w : V) :
    Commute (siteEnd v (Q v Y)) (siteEnd w (Q w Y)) := by
  by_cases h : v = w
  · subst h
    exact Commute.refl _
  · exact commute_siteEnd h _ _

variable [CharZero 𝕜]

/-- **The Coulomb interaction on a tree**: on a state of the matter without total charge the
electric energy is `-(1/2) Σ_{v,w} d(v, w) Σ_a Q_v(T_a) Q_w(T_a)`, with
`d(v, w) = Σ_e c_e (flow_v(e) - flow_w(e))²` the length of the path of the tree from `v` to `w`.
Source: arXiv:1805.05190, `He`, line 241, for the open chain. -/
theorem treeElectric_apply_eq_coulomb (hQ : ∀ v, IsCharge (matter v).representation (Q v))
    (c : E → 𝕜) (t : ι → lieAlgebra D) {m : ⨂[𝕜] v, MM v} (hm : m ∈ matterInvariants matter) :
    treeElectric T Q c t m =
      -(1 / 2 : 𝕜) • ∑ v, ∑ w,
        (∑ e, c e * (((T.path v).flow e : 𝕜) - ((T.path w).flow e : 𝕜)) ^ 2) •
          (∑ a, siteEnd v (Q v (t a)) * siteEnd w (Q w (t a))) m := by
  have h1 : ∀ e a, ((∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) *
      ∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) m = _ := fun e a ↦
    sum_smul_mul_self_apply (commute_siteEnd_charge (Q := Q) (t a)) (fun v ↦ (T.path v).flow e)
      (sum_charge_apply_eq_zero hQ hm (t a))
  simp only [treeElectric, LinearMap.sum_apply, LinearMap.smul_apply, h1]
  simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  congr 1
  ring

end Electric

/-! ### A lattice without links -/

section NoLinks

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [IsEmpty E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] {Λ : Lattice V E}
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

omit [DecidableEq V] [DecidableEq E] in
theorem holonomy_eq_one_of_isEmpty {x y : V} (p : Λ.Path x y) (u : E → G) : p.holonomy u = 1 := by
  rw [Subsingleton.elim u 1]
  exact p.holonomy_map (1 : G →* G) (1 : E → G)

omit [IsEmpty E] in
theorem matterEmb_constant [Finite E] (v : V) (B : Module.End 𝕜 (MM v)) (m : ⨂[𝕜] v, MM v) :
    (system Λ matter).matterEmb v B (constant m) = constant (siteEnd v B m) := by
  cases nonempty_fintype E
  exact value_ext fun u ↦ by rw [value_matterEmb, value_constant, value_constant]

/-- Without links a Wilson loop is the dimension of the defining representation. -/
theorem wilsonLoop_constant {x : V} (p : Λ.Path x x) (m : ⨂[𝕜] v, MM v) :
    (system Λ matter).wilsonLoop p (constant m) = constant ((Fintype.card n : 𝕜) • m) := by
  have : Fintype E := Fintype.ofIsEmpty
  exact value_ext fun u ↦ by
    rw [value_wilsonLoop, value_constant, value_constant, holonomy_eq_one_of_isEmpty, map_one,
      Matrix.trace_one]

/-- Without links a contraction along a path is the contraction at its ends. -/
theorem contract_constant (a b : n → Module.End 𝕜 (⨂[𝕜] v, MM v)) {x y : V} (p : Λ.Path x y)
    (m : ⨂[𝕜] v, MM v) : contract matter Λ a b p (constant m) = constant ((a ⬝ᵥ b) m) := by
  have : Fintype E := Fintype.ofIsEmpty
  exact value_ext fun u ↦ by
    rw [value_contract, value_constant, value_constant, holonomy_eq_one_of_isEmpty, map_one,
      map_one, one_mulVec]

end NoLinks

section Hamiltonian

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  {ι : Type*} [Fintype ι] {P H : Type*} [Fintype P] [Fintype H]
  (K : (system Λ matter).KogutSusskind P H) (τ : ∀ v, Module.End 𝕜 (MM v))
  (Q : ∀ v, lieAlgebra D →ₗ[𝕜] Module.End 𝕜 (MM v)) (c : E → 𝕜) (t : ι → lieAlgebra D)

/-- **The Hamiltonian of the matter and of the loops outside the tree**:
`Σ_e c_e Σ_a J_e(T_a)² + Σ_v M_v + Σ_p λ_p Tr W(p̂) + Σ_h ε_h ψ†_x W(ĥ) ψ_y`. -/
def reducedHamiltonian :
    Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :=
  ∑ e, c e • ∑ a, linkCharge T matter Q e (t a) * linkCharge T matter Q e (t a) +
    (∑ v, (system T.bouquet matter).matterEmb v (K.mass v) +
      (∑ p, K.plaquetteCoupling p •
          (system T.bouquet matter).wilsonLoop (T.collapse (K.plaquette p).2) +
        ∑ h, K.hopCoupling h • contract matter T.bouquet
          ((matterSystem matter).jwCreation τ (K.hop h).1)
          ((matterSystem matter).jwAnnihilation τ (K.hop h).2.1) (T.collapse (K.hop h).2.2)))

/-- **The Hamiltonian of the matter on a tree**: the electric energy of the charges, the masses,
the constant `N Σ_p λ_p` of the closed paths, and the hopping terms `ε_h ψ†_x ψ_y` without link
variables. -/
def treeHamiltonian : Module.End 𝕜 (⨂[𝕜] v, MM v) :=
  treeElectric T Q c t + (∑ v, siteEnd v (K.mass v) +
    (((∑ p, K.plaquetteCoupling p) * Fintype.card n) • 1 +
      ∑ h, K.hopCoupling h • ((matterSystem matter).jwCreation τ (K.hop h).1 ⬝ᵥ
        (matterSystem matter).jwAnnihilation τ (K.hop h).2.1)))

variable [DecidableEq ι] (hρ : ∀ v, IsRegularRep D (matter v).representation) {K τ Q c t}
  (hQ : ∀ v, IsCharge (matter v).representation (Q v)) (ht : IsColourBasis t)
  (hK : ∀ e, K.electric e = c e • casimir t) (hτ : ∀ v, τ v ∈ (matter v).invariants)

include hQ ht hK hτ in
/-- **The elimination of the gauge field along a spanning tree**: `H W χ = W (H_red χ)`, for every
group, every matter and every connected lattice. Source: arXiv:1805.05190, `HQT`, line 236, for the
open chain. -/
theorem fermionicHamiltonian_embed (χ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : T.Cotree, Space D)) :
    K.fermionicHamiltonian τ (embed T hρ χ) =
      embed T hρ (reducedHamiltonian T K τ Q c t χ) := by
  have h1 : ∀ e, (system Λ matter).linkEmb e (K.electric e) (embed T hρ χ) = embed T hρ
      ((c e • ∑ a, linkCharge T matter Q e (t a) * linkCharge T matter Q e (t a)) χ) := fun e ↦ by
    rw [hK, map_smul, LinearMap.smul_apply, casimir_embed T hρ hQ ht, LinearMap.smul_apply,
      map_smul]
  have h2 := fun v ↦ matterEmb_embed T hρ (K.mass_mem v) χ
  have h3 := fun p ↦ wilsonLoop_embed T hρ (K.plaquette p).2 χ
  have h4 := fun h ↦ fermionHopping_embed T hρ τ hτ (K.hop h).2.2 χ
  rw [K.fermionicHamiltonian_eq, reducedHamiltonian]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, h1, h2]
  simp only [LinearMap.smul_apply, map_smul, h3, h4]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- On a tree the reduced Hamiltonian acts on the matter alone. -/
theorem reducedHamiltonian_constant (hT : ∀ e, e ∈ T.links) (m : ⨂[𝕜] v, MM v) :
    reducedHamiltonian T K τ Q c t (constant m) = constant (treeHamiltonian T K τ Q c t m) := by
  have := T.isEmpty_cotree hT
  have h1 : ∀ e, (c e • ∑ a, linkCharge T matter Q e (t a) * linkCharge T matter Q e (t a))
      (constant m) = constant ((c e • ∑ a, (∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) *
        ∑ v, ((T.path v).flow e : 𝕜) • siteEnd v (Q v (t a))) m) := fun e ↦ by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by
      rw [Module.End.mul_apply, Module.End.mul_apply, linkCharge_constant T hT,
        linkCharge_constant T hT])
  rw [reducedHamiltonian, treeHamiltonian, treeElectric]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, h1, matterEmb_constant]
  simp only [LinearMap.smul_apply, map_smul, wilsonLoop_constant, contract_constant,
    Module.End.one_apply, ← Finset.sum_smul, mul_smul]

include hQ ht hK hτ in
/-- **The elimination of the gauge field on a tree**: `H Θ⁻¹(m ⊗ 1) = Θ⁻¹(H_tree m ⊗ 1)`, with an
operator `H_tree` of the matter alone. Source: arXiv:1805.05190, `HQT`, line 236, for the open
chain. -/
theorem fermionicHamiltonian_removal_symm_constant (hT : ∀ e, e ∈ T.links) (m : ⨂[𝕜] v, MM v) :
    K.fermionicHamiltonian τ ((removal T hρ).symm (constant m)) =
      (removal T hρ).symm (constant (treeHamiltonian T K τ Q c t m)) := by
  rw [← embed_constant, fermionicHamiltonian_embed T hρ hQ ht hK hτ, ← embed_constant,
    reducedHamiltonian_constant T hT]

include hQ ht hK hτ hρ in
/-- The Hamiltonian of the matter on a tree is invariant under the constant gauge
transformations. -/
theorem commute_gauge_treeHamiltonian (hT : ∀ e, e ∈ T.links) (g : G) :
    Commute ((matterSystem matter).gauge fun _ ↦ g : Module.End 𝕜 (⨂[𝕜] v, MM v))
      (treeHamiltonian T K τ Q c t) := by
  refine LinearMap.ext fun m ↦ ?_
  have h := LinearMap.congr_fun (K.commute_gauge_fermionicHamiltonian τ hτ fun _ ↦ g).eq
    ((removal T hρ).symm (constant m))
  rw [Module.End.mul_apply, Module.End.mul_apply, gauge_removal_symm_constant,
    fermionicHamiltonian_removal_symm_constant T hρ hQ ht hK hτ hT,
    fermionicHamiltonian_removal_symm_constant T hρ hQ ht hK hτ hT,
    gauge_removal_symm_constant] at h
  have h1 := congrArg (value 1) ((removal T hρ).symm.injective h)
  rwa [value_constant, value_constant] at h1

end Hamiltonian

end YangMills

end LGT

end
