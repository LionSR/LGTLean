/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Finset.NoncommProd

/-!
# Global symmetry of projected entangled pair states

Zohar and Burrello (arXiv:1511.08426, lines 300–322) first build a projected entangled pair state
with a *global* symmetry: the matter tensors satisfy the vertex condition `eqsym1` (lines
306–311) and the bond states are invariant (`eqinv`, lines 291–298); then
`Θ_g = ⊗_x Θ^p_g(x)` fixes the state (lines 316–322). Here the bonds carry arbitrary matrices
`M_e`, and the invariance of the bond state is `Wh_e(g) M_e Wt_e(g) = M_e`; the maximally entangled
bonds of the source are `M_e = 1` with `Wh_e(g) Wt_e(g) = 1`.

For the gauged state the global transformation is the gauge transformation by a constant
function, which the gauge transformations at the single vertices compose to: when the left and
right transformations on each link commute (arXiv:2410.18947, lines 332–333), `k ↦ gaugeOp k` is
multiplicative, so the global transformation is the product over all vertices of the
transformations at one vertex, and a state fixed by each of these is fixed by every gauge
transformation.

**Scope restriction (finite virtual and physical alphabets):** as in `LGT.PEPS.gaugeOp_gpeps`;
see `docs/paper-gaps/zb15_finite_alphabets.tex`.

## Main results

* `LGT.PEPS.network_physicalMap_eq_self` — a product of operators on the sites fixes the state
  when it moves onto the bonds and the bond matrices absorb it.
* `LGT.PEPS.network_global_invariant`, `LGT.PEPS.network_one_global_invariant` — the global
  symmetry of arXiv:1511.08426, lines 316–322.
* `LGT.PEPS.applyProduct_applyProduct`, `LGT.PEPS.gaugeOp_gaugeOp` — products of operators on the
  sites and links, and of gauge transformations, compose.
* `LGT.PEPS.gaugeOp_const_eq_noncommProd` — the global transformation is the product of the
  transformations at the single vertices.
* `LGT.PEPS.gaugeOp_eq_self_of_forall_mulSingle` — invariance under the transformations at the
  single vertices gives invariance under every gauge transformation.
* `LGT.PEPS.gaugeOp_const_gpeps` — the gauge-invariant state is invariant under the global
  transformation.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) (D : E → Type*) [∀ e, Fintype (D e)]
  {P : V → Type*} {K : E → Type*} [∀ v, Fintype (P v)] [∀ e, Fintype (K e)]

/-! ### Global symmetry without gauge field -/

/-- **A product of operators on the sites fixes the state** of the vertex tensors `A` and the bond
matrices `M` if at every vertex `U_v A_v = endpointAction Wh Wt A_v` and on every bond
`Wh_e M_e Wt_e = M_e`. This is the computation of arXiv:1511.08426, lines 316–322, for arbitrary
operators and bond matrices. -/
theorem network_physicalMap_eq_self
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (M : (e : E) → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    {Wh Wt : (e : E) → Matrix (D e) (D e) ℂ} (hM : ∀ e, Wh e * M e * Wt e = M e)
    (hA : ∀ v η s, ∑ s', U v s s' * A v η s' =
      ∑ η', endpointAction Λ D Wh Wt v η η' * A v η' s) (σ : (v : V) → P v) :
    ∑ σ', (∏ v, U v (σ v) (σ' v)) * network Λ.src Λ.dst D A M σ' =
      network Λ.src Λ.dst D A M σ := by
  rw [network_physicalMap]
  simp_rw [hA]
  rw [network_endpointAction]
  simp_rw [hM]

variable [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] {G : Type*} [Group G]

/-- **Global symmetry of a projected entangled pair state** (arXiv:1511.08426, lines 316–322).
If the vertex tensors satisfy `Q_v(g) A_v = gaugeAction Wh Wt g A_v` (`eqsym1`, lines 306–311)
and the bond matrices are invariant, `Wh_e(g) M_e Wt_e(g) = M_e` (`eqinv`, lines 291–298), then
the state is invariant under the global transformation `⊗_v Q_v(g)`. -/
theorem network_global_invariant (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (M : (e : E) → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hM : ∀ e g, Wh e g * M e * Wt e g = M e)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s) (g : G) (σ : (v : V) → P v) :
    ∑ σ', (∏ v, Q v g (σ v) (σ' v)) * network Λ.src Λ.dst D A M σ' =
      network Λ.src Λ.dst D A M σ :=
  network_physicalMap_eq_self Λ D A M _ (fun e ↦ hM e g) (fun v η s ↦ hA v g η s) σ

/-- **Global symmetry with maximally entangled bonds**: the bond matrices are the identity, as
for the states `|H⟩`, `|V⟩` of arXiv:1511.08426 (`Hstate`, `Vstate`, lines 260–267), whose
invariance `eqinv` (lines 291–298) is `Wh_e(g) Wt_e(g) = 1`. -/
theorem network_one_global_invariant [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s) (g : G) (σ : (v : V) → P v) :
    ∑ σ', (∏ v, Q v g (σ v) (σ' v)) * network Λ.src Λ.dst D A (fun _ ↦ 1) σ' =
      network Λ.src Λ.dst D A (fun _ ↦ 1) σ :=
  network_global_invariant Λ D A _ Q (fun e g ↦ by rw [Matrix.mul_one, hW]) hA g σ

/-! ### Composition of gauge transformations -/

omit [DecidableEq V] [DecidableEq E] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **Products of operators on the sites and links compose** factor by factor. -/
theorem applyProduct_applyProduct (U U' : (v : V) → Matrix (P v) (P v) ℂ)
    (W W' : (e : E) → Matrix (K e) (K e) ℂ) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    applyProduct U W (applyProduct U' W' Ψ) =
      applyProduct (fun v ↦ U v * U' v) (fun e ↦ W e * W' e) Ψ := by
  classical
  funext σ τ
  simp only [applyProduct_apply, Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, d, 2, a]; rw [Finset.sum_comm]
  conv_rhs => enter [2, d]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun τ' _ ↦
    Finset.sum_congr rfl fun σ'' _ ↦ Finset.sum_congr rfl fun τ'' _ ↦ ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- The product over the factors of the entries of identity matrices is the indicator of equal
configurations. -/
private theorem prod_one_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, DecidableEq (X i)]
    (x y : (i : ι) → X i) :
    ∏ i, (1 : Matrix (X i) (X i) ℂ) (x i) (y i) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [DecidableEq V] [DecidableEq E] [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] in
/-- The product of identity operators acts as the identity. -/
theorem applyProduct_one (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    applyProduct (fun _ ↦ 1) (fun _ ↦ 1) Ψ = Ψ := by
  funext σ τ
  simp only [applyProduct, prod_one_apply]
  rw [finsum_eq_single _ σ fun σ' h ↦ by simp [Ne.symm h],
    finsum_eq_single _ τ fun τ' h ↦ by simp [Ne.symm h]]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- **Gauge transformations compose** when on every link the left and right transformations
commute, as in arXiv:2410.18947, lines 332–333: `gaugeOp k ∘ gaugeOp k' = gaugeOp (k * k')`. -/
theorem gaugeOp_gaugeOp (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h))
    (k k' : V → G) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    gaugeOp Λ Q Lk Rk k (gaugeOp Λ Q Lk Rk k' Ψ) = gaugeOp Λ Q Lk Rk (k * k') Ψ := by
  simp only [gaugeOp_eq_applyProduct]
  rw [applyProduct_applyProduct]
  congr 1
  · funext v
    simp only [Pi.mul_apply, map_mul]
  · funext e
    simp only [Pi.mul_apply, map_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Rk e _), ← (hcomm e _ _).eq]
    simp only [Matrix.mul_assoc]

omit [DecidableEq V] [DecidableEq E] in
/-- The trivial gauge transformation acts as the identity. -/
theorem gaugeOp_one (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    gaugeOp Λ Q Lk Rk 1 Ψ = Ψ := by
  simp only [gaugeOp_eq_applyProduct, Pi.one_apply, map_one, Matrix.one_mul]
  exact applyProduct_one Ψ

/-- Gauge transformations as a homomorphism from the gauge group `V → G` to the maps of the
coefficients, when the left and right transformations on every link commute. -/
private noncomputable def gaugeOpHom (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h)) :
    (V → G) →* Function.End (((v : V) → P v) → ((e : E) → K e) → ℂ) where
  toFun k := gaugeOp Λ Q Lk Rk k
  map_one' := funext fun Ψ ↦ gaugeOp_one Λ Q Lk Rk Ψ
  map_mul' k k' := funext fun Ψ ↦ (gaugeOp_gaugeOp Λ Q Lk Rk hcomm k k' Ψ).symm

omit [DecidableEq E] in
/-- Gauge transformations at different vertices commute, as maps of the coefficients. -/
theorem commute_gaugeOp_mulSingle (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h))
    (k : V → G) (v w : V) :
    Commute (M := Function.End (((v : V) → P v) → ((e : E) → K e) → ℂ))
      (gaugeOp Λ Q Lk Rk (Pi.mulSingle v (k v))) (gaugeOp Λ Q Lk Rk (Pi.mulSingle w (k w))) :=
  (Pi.mulSingle_apply_commute k v w).map (gaugeOpHom Λ Q Lk Rk hcomm)

omit [DecidableEq E] in
/-- **Every gauge transformation is the product of its transformations at the single vertices**,
`gaugeOp k = ∏_v gaugeOp (k_v at v)`, composed in any order, when on every link the left and
right transformations commute (arXiv:2410.18947, lines 332–333). -/
theorem gaugeOp_eq_noncommProd (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h))
    (k : V → G) :
    gaugeOp Λ Q Lk Rk k = Finset.univ.noncommProd
      (β := Function.End (((v : V) → P v) → ((e : E) → K e) → ℂ))
      (fun v ↦ gaugeOp Λ Q Lk Rk (Pi.mulSingle v (k v)))
      fun v _ w _ _ ↦ commute_gaugeOp_mulSingle Λ Q Lk Rk hcomm k v w := by
  have h := Finset.map_noncommProd Finset.univ (fun v ↦ Pi.mulSingle v (k v))
    (fun v _ w _ _ ↦ Pi.mulSingle_apply_commute k v w) (gaugeOpHom Λ Q Lk Rk hcomm)
  rw [Finset.noncommProd_mulSingle] at h
  exact h

omit [DecidableEq E] in
/-- **The global transformation is the product of the transformations at the single vertices**:
`gaugeOp (fun _ ↦ g) = ∏_v gaugeOp (g at v)`, when on every link the left and right
transformations commute. With `Q_v` the matter transformation, this relates the global symmetry
`Θ_g = ⊗_x Θ^p_g(x)` of arXiv:1511.08426 (lines 316–322) to its Gauss operators (`GaussOp`,
lines 393–400). -/
theorem gaugeOp_const_eq_noncommProd (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h))
    (g : G) :
    gaugeOp Λ Q Lk Rk (fun _ ↦ g) = Finset.univ.noncommProd
      (β := Function.End (((v : V) → P v) → ((e : E) → K e) → ℂ))
      (fun v ↦ gaugeOp Λ Q Lk Rk (Pi.mulSingle v g))
      fun v _ w _ _ ↦ commute_gaugeOp_mulSingle Λ Q Lk Rk hcomm (fun _ ↦ g) v w :=
  gaugeOp_eq_noncommProd Λ Q Lk Rk hcomm (fun _ ↦ g)

omit [DecidableEq E] in
/-- **Invariance at every vertex gives invariance under every gauge transformation**, when on
every link the left and right transformations commute. -/
theorem gaugeOp_eq_self_of_forall_mulSingle (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) (hcomm : ∀ e g h, Commute (Lk e g) (Rk e h))
    {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : ∀ v g, gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) Ψ = Ψ) (k : V → G) :
    gaugeOp Λ Q Lk Rk k Ψ = Ψ := by
  let S : Submonoid (Function.End (((v : V) → P v) → ((e : E) → K e) → ℂ)) :=
    { carrier := {f | f Ψ = Ψ}
      mul_mem' := fun {f f'} (hf : f Ψ = Ψ) (hf' : f' Ψ = Ψ) ↦ by
        change f (f' Ψ) = Ψ
        rw [hf', hf]
      one_mem' := rfl }
  have hk : gaugeOp Λ Q Lk Rk k ∈ S := by
    rw [gaugeOp_eq_noncommProd Λ Q Lk Rk hcomm k]
    exact S.noncommProd_mem _ _ _ fun v _ ↦ h v (k v)
  exact hk

/-- **Global invariance of the gauge-invariant state.** Under the local conditions of
`LGT.PEPS.gaugeOp_gpeps`, the state is invariant under the global transformation, the gauge
transformation by the same `g` at every vertex. Source: arXiv:1511.08426, lines 316–322 for the
state before gauging, and `Lsym` (line 344), verified in lines 414–432. -/
theorem gaugeOp_const_gpeps [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Vt e g)
    (hR : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = Vh e g * B e τ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s) (g : G) :
    gaugeOp Λ Q Lk Rk (fun _ ↦ g) (gpeps Λ D A B) = gpeps Λ D A B :=
  gaugeOp_gpeps Λ D A B Q Lk Rk hVt hVh hL hR hA _

end PEPS

end LGT
