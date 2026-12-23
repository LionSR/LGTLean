/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.RowFiniteUnitary
import LGTLean.States.PEPS.StateVector

/-!
# Square-summable gauge-invariant projected entangled pair states

The coefficients of a projected entangled pair state form a function on the configurations
`(σ, τ)` of the matter and the links (`LGT.PEPS.gpeps`), of which infinitely many may be nonzero
when the index sets are infinite. If this function is square summable, the state is a vector of
the Hilbert space `ℓ²((Π v, P v) × (Π e, K e), ℂ)`. On this space the gauge transformations
are a unitary representation of the gauge group `V → G`, when the transformations of the matter and
of the links are given by unitary matrices with finite rows, as those of a compact group in
the representation basis are (`LGT.PEPS.gaugeL2`). Their values on a vector are those of
`LGT.PEPS.rowGaugeOp` on its coefficients. So a state with gauge-invariant coefficients that are
square summable is a vector of the physical subspace of the Hilbert space
(`LGT.PEPS.l2State_mem_physicalL2_iff`).

The vectors with finitely many nonzero coefficients form a dense subspace, the state space
`(⨂ v, MM v) ⊗ (⨂ e, ML e)` of the algebraic theory, on which the gauge transformations of
`LGT.GaugeSystem.tensor` are the restrictions of the unitary ones (`LGT.PEPS.gaugeL2_toL2`).
The state defined there by finitely many coefficients (`LGT.PEPS.basisState`) goes to the
square-summable state with the same coefficients (`LGT.PEPS.toL2_basisState`).

**Scope restriction (square-summable coefficients):** a statement about the vector of a state has
the hypothesis that its coefficients are square summable, which the source does not state; see
`docs/paper-gaps/zb15_finite_alphabets.tex`. Conditions on the weights which imply it are in
`LGTLean/Examples/PEPS/RepresentationBasisL2.lean`, `LGTLean/Examples/PEPS/U1Normalizable.lean` and
`LGTLean/Examples/PEPS/SU2Normalizable.lean`; for them `LGT.PEPS.sum_prod_le` bounds the sum of a
product over configurations.

Source: Zohar and Burrello, arXiv:1511.08426, `GaussOp` (lines 393–400) and `Lsym` (lines 341–345).
The source does not say in which space the states of an untruncated compact group lie.

## Main definitions

* `LGT.PEPS.gaugeUnitary`, `LGT.PEPS.gaugeL2` — the gauge transformations as unitary matrices and
  as linear isometry equivalences of the Hilbert space.
* `LGT.PEPS.physicalL2` — the closed subspace of the gauge-invariant vectors.
* `LGT.PEPS.l2State` — the vector with given square-summable coefficients.

## Main results

* `LGT.PEPS.gaugeL2_apply` — the coefficients of a transformed vector.
* `LGT.PEPS.l2State_mem_physicalL2_iff` — a square-summable state is a physical vector exactly when
  its coefficients are invariant under every `LGT.PEPS.rowGaugeOp`.
* `LGT.PEPS.toL2_basisState`, `LGT.PEPS.gaugeL2_toL2`, `LGT.PEPS.toL2_mem_physicalL2_iff` —
  agreement with the algebraic theory.
-/

open scoped TensorProduct lp
open Function TNLean.Network.DependentBondNetwork

noncomputable section

namespace LGT

namespace PEPS

/-! ### Sums of products over configurations -/

/-- **The sum of a product over finitely many configurations** is at most the product of the bounds
of the sums of the factors. -/
theorem sum_prod_le {ι : Type*} [Fintype ι] {X : ι → Type*} {f : ∀ i, X i → ℝ} {C : ι → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hC : ∀ i, ∀ s : Finset (X i), ∑ x ∈ s, f i x ≤ C i)
    (s : Finset (∀ i, X i)) : ∑ x ∈ s, ∏ i, f i (x i) ≤ ∏ i, C i := by
  classical
  calc ∑ x ∈ s, ∏ i, f i (x i)
      ≤ ∑ x ∈ Fintype.piFinset fun i ↦ s.image (· i), ∏ i, f i (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image_of_mem _ hx)
          fun x _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf i _
    _ = ∏ i, ∑ x ∈ s.image (· i), f i x := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, C i := by
        gcongr
        · exact fun i _ ↦ Finset.sum_nonneg fun x _ ↦ hf i x
        · exact hC _ _

/-- A product of summable nonnegative functions of the components of a configuration is summable. -/
theorem summable_prod_pi {ι : Type*} [Fintype ι] {X : ι → Type*} {f : ∀ i, X i → ℝ}
    (hf : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable fun x : ∀ i, X i ↦ ∏ i, f i (x i) :=
  summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf i _)
    (sum_prod_le hf fun i s ↦ (hs i).sum_le_tsum s fun x _ ↦ hf i x)

/-! ### Square-summable states -/

section State

variable {V E : Type*} {P : V → Type*} {K : E → Type*}

/-- **The state with square-summable coefficients** `Ψ`, as a vector of the Hilbert space of the
configurations of the matter and the links. -/
def l2State (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ)
    (h : Memℓp (fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2) 2) :
    ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ) :=
  ⟨fun q ↦ Ψ q.1 q.2, h⟩

variable {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
  (h : Memℓp (fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2) 2)

@[simp]
theorem l2State_apply (q : ((v : V) → P v) × ((e : E) → K e)) : l2State Ψ h q = Ψ q.1 q.2 :=
  rfl

theorem l2State_eq_zero_iff : l2State Ψ h = 0 ↔ Ψ = 0 := by
  rw [lp.eq_zero_iff_coeFn_eq_zero]
  exact ⟨fun h0 ↦ funext fun σ ↦ funext fun τ ↦ congrFun h0 (σ, τ), fun h0 ↦ funext fun q ↦
    congrFun (congrFun h0 q.1) q.2⟩

/-- A function of the configurations is square summable when the squares of its values are
summable. -/
theorem memℓp_two_iff {X : Type*} {f : X → ℂ} : Memℓp f 2 ↔ Summable fun x ↦ ‖f x‖ ^ 2 := by
  rw [memℓp_gen_iff (by simp)]
  simp

/-- The squared norm of a square-summable function. -/
theorem norm_sq_eq_tsum {X : Type*} (ψ : ℓ²(X, ℂ)) : ‖ψ‖ ^ 2 = ∑' x, ‖ψ x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) ψ
  simpa using h

end State

/-! ### The gauge transformations of the Hilbert space -/

section Gauge

variable {V E : Type*} [Fintype V] [Fintype E] (Λ : Lattice V E)
  {P : V → Type*} {K : E → Type*} [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]
  {G : Type*} [Group G] (Q : (v : V) → G →* RowFiniteUnitary (P v))
  (L R : (e : E) → G →* RowFiniteUnitary (K e)) (hLR : ∀ e g h, Commute (L e g) (R e h))

/-- **The gauge transformations as unitary matrices** on the configurations of the matter and the
links: `Q v (k v)` at every vertex, and on every link the left transformation by `k (src e)` times
the right transformation by `k (dst e)`. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
def gaugeUnitary : (V → G) →* RowFiniteUnitary (((v : V) → P v) × ((e : E) → K e)) where
  toFun k := RowFiniteUnitary.prod (RowFiniteUnitary.pi fun v ↦ Q v (k v),
    RowFiniteUnitary.pi fun e ↦ L e (k (Λ.src e)) * R e (k (Λ.dst e)))
  map_one' := by
    simp only [Pi.one_apply, map_one, mul_one]
    exact map_one (RowFiniteUnitary.prod.comp
      (MonoidHom.prodMap RowFiniteUnitary.pi RowFiniteUnitary.pi))
  map_mul' k k' := by
    rw [← map_mul, Prod.mk_mul_mk, ← map_mul, ← map_mul]
    congr 3
    · funext v
      exact map_mul (Q v) _ _
    · funext e
      rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul]
      exact (hLR e _ _).symm.mul_mul_mul_comm _ _ |>.symm

theorem gaugeUnitary_matrix_apply (k : V → G) (q q' : ((v : V) → P v) × ((e : E) → K e)) :
    (gaugeUnitary Λ Q L R hLR k).matrix q q' =
      (∏ v, (Q v (k v)).matrix (q.1 v) (q'.1 v)) *
        ∏ e, finMul (L e (k (Λ.src e))).matrix (R e (k (Λ.dst e))).matrix (q.2 e) (q'.2 e) :=
  rfl

/-- **The unitary representation of the gauge group** `V → G` on the Hilbert space of the
configurations of the matter and the links. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
def gaugeL2 : (V → G) →* (ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ) ≃ₗᵢ[ℂ]
    ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ)) :=
  RowFiniteUnitary.l2.comp (gaugeUnitary Λ Q L R hLR)

/-- **The coefficients of a transformed vector** are the transforms of its coefficients by
`LGT.PEPS.rowGaugeOp`. -/
theorem gaugeL2_apply (k : V → G) (ψ : ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ))
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    gaugeL2 Λ Q L R hLR k ψ (σ, τ) =
      rowGaugeOp Λ (fun v g ↦ (Q v g).matrix) (fun e g ↦ (L e g).matrix)
        (fun e g ↦ (R e g).matrix) k (fun σ τ ↦ ψ (σ, τ)) σ τ := by
  rw [gaugeL2, MonoidHom.comp_apply, RowFiniteUnitary.l2_apply]
  exact finsum_curry _ (((gaugeUnitary Λ Q L R hLR k).rowFinite (σ, τ)).subset
    fun q hq ↦ left_ne_zero_of_mul hq)

/-- **The physical subspace of the Hilbert space**: the vectors fixed by every gauge
transformation. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
def physicalL2 : Submodule ℂ ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ) where
  carrier := {ψ | ∀ k, gaugeL2 Λ Q L R hLR k ψ = ψ}
  add_mem' hψ hφ k := by rw [map_add, hψ k, hφ k]
  zero_mem' k := map_zero _
  smul_mem' c ψ hψ k := by rw [map_smul, hψ k]

theorem mem_physicalL2_iff {ψ : ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ)} :
    ψ ∈ physicalL2 Λ Q L R hLR ↔ ∀ k, gaugeL2 Λ Q L R hLR k ψ = ψ :=
  Iff.rfl

/-- The physical subspace is closed, so it is a Hilbert space. -/
theorem isClosed_physicalL2 :
    IsClosed (physicalL2 Λ Q L R hLR : Set ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ)) := by
  have h : (physicalL2 Λ Q L R hLR : Set ℓ²(((v : V) → P v) × ((e : E) → K e), ℂ)) =
      ⋂ k, {ψ | gaugeL2 Λ Q L R hLR k ψ = ψ} := by
    ext ψ
    simp only [SetLike.mem_coe, mem_physicalL2_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun k ↦
    isClosed_eq (gaugeL2 Λ Q L R hLR k).continuous continuous_id

/-- **Square-summable states with gauge-invariant coefficients are physical vectors**: the vector
with the coefficients `Ψ` is fixed by every gauge transformation exactly when `Ψ` is invariant
under every `LGT.PEPS.rowGaugeOp`. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem l2State_mem_physicalL2_iff {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : Memℓp (fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2) 2) :
    l2State Ψ h ∈ physicalL2 Λ Q L R hLR ↔
      ∀ k, rowGaugeOp Λ (fun v g ↦ (Q v g).matrix) (fun e g ↦ (L e g).matrix)
        (fun e g ↦ (R e g).matrix) k Ψ = Ψ := by
  refine forall_congr' fun k ↦ ⟨fun hk ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun hk ↦ ?_⟩
  · exact (gaugeL2_apply Λ Q L R hLR k (l2State Ψ h) σ τ).symm.trans
      (congrFun (congrArg (fun ψ : ℓ²(_, ℂ) ↦ ⇑ψ) hk) (σ, τ))
  · exact lp.ext (funext fun q ↦ (gaugeL2_apply Λ Q L R hLR k (l2State Ψ h) q.1 q.2).trans
      (congrFun (congrFun hk q.1) q.2))

/-! ### Agreement with the algebraic theory -/

section Algebraic

variable {MM : V → Type*} {ML : E → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] (bM : (v : V) → Module.Basis (P v) ℂ (MM v))
  (bL : (e : E) → Module.Basis (K e) ℂ (ML e))

omit [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **A state with finitely many nonzero coefficients**: the vector of the algebraic state space
goes to the square-summable state with the same coefficients. -/
theorem toL2_basisState {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    toL2 (productBasis bM bL) (basisState bM bL Ψ h) = l2State Ψ (memℓp_two_of_finite h) :=
  lp.ext (funext fun q ↦ repr_basisState bM bL h q.1 q.2)

variable [DecidableEq V] [DecidableEq E] {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : G →* Matrix n n ℂ}
  {link : ∀ e, GaugeLink ρ (Module.End ℂ (ML e))} {matter : ∀ v, Matter ρ (Module.End ℂ (MM v))}
  (hQ : ∀ v g, basisMatrix (bM v) ((matter v).charge g : Module.End ℂ (MM v)) = (Q v g).matrix)
  (hL : ∀ e g, basisMatrix (bL e) ((link e).left g : Module.End ℂ (ML e)) = (L e g).matrix)
  (hR : ∀ e g, basisMatrix (bL e) ((link e).right g : Module.End ℂ (ML e)) = (R e g).matrix)
include hQ hL hR

/-- **The unitary gauge transformations extend the algebraic ones**: on the vectors with finitely
many nonzero coefficients they are the gauge transformations of the gauge system. -/
theorem gaugeL2_toL2 (k : V → G) (u : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    gaugeL2 Λ Q L R hLR k (toL2 (productBasis bM bL) u) =
      toL2 (productBasis bM bL)
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) u) := by
  have hf : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦
      (productBasis bM bL).repr u (q.1, q.2)).Finite :=
    ((productBasis bM bL).repr u).support.finite_toSet.subset fun q hq ↦
      Finsupp.mem_support_iff.mpr hq
  have hu : u = basisState bM bL (fun σ τ ↦ (productBasis bM bL).repr u (σ, τ)) hf :=
    (productBasis bM bL).repr.injective (Finsupp.ext fun q ↦
      (repr_basisState bM bL (Ψ := fun σ τ ↦ (productBasis bM bL).repr u (σ, τ)) hf q.1 q.2).symm)
  refine lp.ext (funext fun q ↦ ?_)
  refine (gaugeL2_apply Λ Q L R hLR k _ q.1 q.2).trans ?_
  conv_rhs => rw [hu]
  refine Eq.trans ?_ (repr_gauge_basisState Λ bM bL link matter hf k q.1 q.2).symm
  simp only [hQ, hL, hR]
  rfl

/-- A vector of the algebraic state space is physical exactly when it is a physical vector of the
Hilbert space. -/
theorem toL2_mem_physicalL2_iff (u : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    toL2 (productBasis bM bL) u ∈ physicalL2 Λ Q L R hLR ↔
      u ∈ (GaugeSystem.tensor Λ link matter).physical := by
  rw [mem_physicalL2_iff, GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ?_
  rw [gaugeL2_toL2 Λ Q L R hLR bM bL hQ hL hR]
  exact (toL2_injective _).eq_iff

end Algebraic

end Gauge

end PEPS

end LGT

end
