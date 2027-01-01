/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TensorNetwork.Transfer
import LGTLean.Realization.FermionExpectation
import LGTLean.Realization.LinkMPO
import LGTLean.Realization.MultilinearIntegral
import LGTLean.States.PEPS.Fermionic.GaugedCompact

/-!
# The transfer operators of a gauged fermionic projected entangled pair state

Let `|ψ(𝒢)⟩ = ∏_e ω(e) ∏_e 𝒰_{𝒢(e)}(e) ∏_x A(x) |Ω⟩` be the states in a background field of a
fermionic projected entangled pair state on any finite lattice, for a group `G` with a probability
measure `μ` (`LGTLean/States/PEPS/Fermionic/Defs.lean`). For even operators `O_x` of the physical
modes of the vertices,

`⟨ψ(𝒢)| ∏_x O_x |ψ(𝒢)⟩ = tr(∏_x O_x A(x) Ω(x) A(x)† ∏_e 𝒰_{𝒢(e)}(e)† ω(e)† ω(e) 𝒰_{𝒢(e)}(e))`

(`LGT.FermionicPEPS.fockInner_vertexObservable`), with `Ω(x)` the projector onto the empty state of
the modes at `x`. Every factor is an even operator of the modes of one vertex or of one link, and
the gauge field of a link occurs in the factor of that link only.

A function of the gauge field that is a sum over labels of products of one factor for each link and
each vertex, `W(𝒢) = Σ_c ∏_x v_x(c) ∏_e w_e(c, 𝒢(e))` (`LGT.LinkMPO`), can therefore be integrated
link by link: `∫ D𝒢 W(𝒢) ⟨ψ(𝒢)| ∏_x O_x |ψ(𝒢)⟩` is the contraction of the network with the averaged
link operators `∫ w_e(c, g) 𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e) dμ(g)`
(`LGT.FermionicPEPS.integral_eval_mul_fockInner`), and the contraction is the product of the
transfer operators along any increasing sequence of sets of vertices
(`LGT.FermionicPEPS.integral_eval_mul_fockInner_eq_sweep`). A Wilson loop is such a function, with
one label for each vertex of the loop (`LGT.LinkMPO.wilsonLoop`): these labels are the indices of
the matrix product operators of the source, by which the gauge field is inserted in the rows that
the loop meets. Its expectation value is the quotient of two products of transfer operators
(`LGT.FermionicPEPS.expect_wilsonLoop_eq_sweep`).

Nothing is assumed about the lattice: the rows of the square lattice, on a cylinder or a torus, are
one choice of the sequence. The representations of the virtual modes are arbitrary
finite-dimensional ones. The measure is not required to be invariant.

Sources: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`: `transfer`,
`contract-transfer`, `corr` (lines 1227–1250), `Wline2`, `transfer3` (lines 1389–1396); for `U(1)`:
Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 1502–1548.

## Main definitions

* `LGT.FermionicPEPS.vertexWeight`, `LGT.FermionicPEPS.linkWeight` — the factors of the norm.
* `LGT.FermionicPEPS.averagedLink` — the link operators integrated over the gauge field.
* `LGT.FermionicPEPS.network` — the tensor network; `LGT.FermionicPEPS.contraction` — its value by
  transfer operators.
-/

open Matrix MeasureTheory ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

/-- The adjoint of a product of commuting operators is the product of the adjoints. -/
private theorem star_noncommProd {β A : Type*} [Monoid A] [StarMul A] {f : β → A} (t : Finset β)
    (h : (t : Set β).Pairwise fun x y ↦ Commute (f x) (f y))
    (h' : (t : Set β).Pairwise fun x y ↦ Commute (star (f x)) (star (f y))) :
    star (t.noncommProd f h) = t.noncommProd (fun x ↦ star (f x)) h' := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem t a f h ha,
      Finset.noncommProd_insert_of_notMem' t a _ h' ha, star_mul, ih]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  (T : FermionicPEPS Λ Dm Dout Din)

open scoped FermionFock

/-! ### The factors of the norm -/

/-- **The operator of a vertex**: `O A(x) Ω(x) A(x)†`, with `Ω(x)` the projector onto the empty
state of the modes at `x`. -/
def vertexWeight (x : V) (O : Module.End ℂ (Fock (Mode n r s))) :
    Module.End ℂ (Fock (Mode n r s)) :=
  O * (T.A x * emptyProj (vertexModes Λ x) * star (T.A x))

variable (Dout) in
theorem gaugingOp_mem_evenModeAlgebra (e : E) (g : G) :
    gaugingOp (n := n) (s := s) Dout e g ∈ evenModeAlgebra (linkModes e) := by
  refine secondQ_mem_evenModeAlgebra (isOneOn_localMatrix (fun _ _ _ ↦ rfl) (fun e' i h ↦ ?_)
    fun _ _ _ ↦ rfl)
  have he : e' ≠ e := fun h' ↦ h (congrArg some h')
  simp [he]

/-- **The operator of a link in the gauge field `g`**: `𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e)`. -/
def linkWeight (e : E) (g : G) : Module.End ℂ (Fock (Mode n r s)) :=
  star (T.ω e * gaugingOp Dout e g) * (T.ω e * gaugingOp Dout e g)

theorem linkWeight_mem (e : E) (g : G) : T.linkWeight e g ∈ evenModeAlgebra (linkModes e) :=
  have h := mul_mem (T.ω_mem e) (gaugingOp_mem_evenModeAlgebra Dout e g)
  mul_mem (star_mem_evenModeAlgebra h) h

theorem vertexWeight_mem {x : V} {O : Module.End ℂ (Fock (Mode n r s))}
    (hO : O ∈ vertexAlgebra n r s x) :
    T.vertexWeight x O ∈ evenModeAlgebra (vertexModes Λ x) :=
  mul_mem (evenModeAlgebra_mono (by rintro _ ⟨i, rfl⟩; rfl) hO)
    (mul_mem (mul_mem (T.A_mem x) (emptyProj_mem_evenModeAlgebra _))
      (star_mem_evenModeAlgebra (T.A_mem x)))

/-- Even operators of the modes of different vertices commute. -/
theorem commute_of_mem_vertexModes {x y : V} (h : x ≠ y) {X Y : Module.End ℂ (Fock (Mode n r s))}
    (hX : X ∈ evenModeAlgebra (vertexModes Λ x)) (hY : Y ∈ evenModeAlgebra (vertexModes Λ y)) :
    Commute X Y :=
  commute_of_mem_evenModeAlgebra (disjoint_vertexModes Λ h) hX (mem_evenModeAlgebra_iff.mp hY).1

/-- Even operators of the modes of different links commute. -/
theorem commute_of_mem_linkModes {e e' : E} (h : e ≠ e') {X Y : Module.End ℂ (Fock (Mode n r s))}
    (hX : X ∈ evenModeAlgebra (linkModes e)) (hY : Y ∈ evenModeAlgebra (linkModes e')) :
    Commute X Y :=
  commute_of_mem_evenModeAlgebra (disjoint_linkModes h) hX (mem_evenModeAlgebra_iff.mp hY).1

/-- **The product of observables of the vertices**, in any order. -/
def vertexObservable (O : ∀ x, vertexAlgebra n r s x) : Module.End ℂ (Fock (Mode n r s)) :=
  Finset.univ.noncommProd (fun x ↦ (O x : Module.End ℂ (Fock (Mode n r s))))
    fun x _ y _ h ↦ commute_vertexAlgebra h (O x) (O y)

/-- The product of the operators `𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e)` of all links. -/
theorem noncommProd_linkWeight (g : E → G) :
    Finset.univ.noncommProd (fun e ↦ T.linkWeight e (g e)) (fun e _ e' _ h ↦
      commute_of_mem_linkModes h (T.linkWeight_mem e _) (T.linkWeight_mem e' _)) =
      star (T.linkProduct * gaugingOps Dout g) * (T.linkProduct * gaugingOps Dout g) := by
  have hU : ∀ e, gaugingOp (n := n) (s := s) Dout e (g e) ∈ evenModeAlgebra (linkModes e) :=
    fun e ↦ gaugingOp_mem_evenModeAlgebra Dout e (g e)
  have h1 : T.linkProduct * gaugingOps Dout g =
      Finset.univ.noncommProd (fun e ↦ T.ω e * gaugingOp Dout e (g e)) (fun e _ e' _ h ↦
        commute_of_mem_linkModes h (mul_mem (T.ω_mem e) (hU e))
          (mul_mem (T.ω_mem e') (hU e'))) := by
    rw [linkProduct, ← gaugingOps_eq_noncommProd Dout g fun e _ e' _ h ↦
      commute_of_mem_linkModes h (hU e) (hU e')]
    exact (Finset.noncommProd_mul_distrib (s := Finset.univ) T.ω
      (fun e ↦ gaugingOp Dout e (g e)) _ _ fun e _ e' _ h ↦
        commute_of_mem_linkModes h (hU e) (T.ω_mem e')).symm
  have h2 : ∀ e, T.ω e * gaugingOp Dout e (g e) ∈ evenModeAlgebra (linkModes e) := fun e ↦
    mul_mem (T.ω_mem e) (hU e)
  have h3 : star (Finset.univ.noncommProd (fun e ↦ T.ω e * gaugingOp Dout e (g e))
      (fun e _ e' _ h ↦ commute_of_mem_linkModes h (h2 e) (h2 e'))) =
      Finset.univ.noncommProd (fun e ↦ star (T.ω e * gaugingOp Dout e (g e)))
        (fun e _ e' _ h ↦ commute_of_mem_linkModes h (star_mem_evenModeAlgebra (h2 e))
          (star_mem_evenModeAlgebra (h2 e'))) := star_noncommProd _ _ _
  rw [h1, h3]
  exact Finset.noncommProd_mul_distrib (s := Finset.univ) _ _ _ _ fun e _ e' _ h ↦
    commute_of_mem_linkModes h (h2 e) (star_mem_evenModeAlgebra (h2 e'))

/-- The projectors onto the empty states of the vertices multiply to that onto the vacuum. -/
private theorem noncommProd_emptyProj (h : ((Finset.univ : Finset V) : Set V).Pairwise fun x y ↦
    Commute (emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x))
      (emptyProj (vertexModes Λ y))) :
    Finset.univ.noncommProd (fun x ↦ emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x)) h =
      emptyProj Set.univ := by
  have key : ∀ (t : Finset V) (h : (t : Set V).Pairwise fun x y ↦
      Commute (emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x))
        (emptyProj (vertexModes Λ y))),
      t.noncommProd (fun x ↦ emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x)) h =
        emptyProj (modeVertex Λ ⁻¹' t) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      intro h
      rw [Finset.noncommProd_empty, emptyProj, ← secondQ_one]
      congr 1
      simp [offDiag]
    | insert a t ha ih =>
      intro h
      rw [Finset.noncommProd_insert_of_notMem t a _ h ha, ih, emptyProj_mul_emptyProj,
        Finset.coe_insert, Set.insert_eq, Set.preimage_union]
      rfl
  rw [key, Finset.coe_univ, Set.preimage_univ]

/-- The product of the operators `O_x A(x) Ω(x) A(x)†` of all vertices. -/
theorem noncommProd_vertexWeight (O : ∀ x, vertexAlgebra n r s x) :
    Finset.univ.noncommProd (fun x ↦ T.vertexWeight x (O x)) (fun x _ y _ h ↦
      commute_of_mem_vertexModes h (T.vertexWeight_mem (O x).property)
        (T.vertexWeight_mem (O y).property)) =
      vertexObservable O * (T.vertexProduct * emptyProj Set.univ * star T.vertexProduct) := by
  have hO : ∀ x, (O x : Module.End ℂ (Fock (Mode n r s))) ∈ evenModeAlgebra (vertexModes Λ x) :=
    fun x ↦ evenModeAlgebra_mono (by rintro _ ⟨i, rfl⟩; rfl) (O x).property
  have hP : ∀ x, emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x) ∈
      evenModeAlgebra (vertexModes Λ x) := fun x ↦ emptyProj_mem_evenModeAlgebra _
  have hS := fun x ↦ star_mem_evenModeAlgebra (T.A_mem x)
  have h3 : star T.vertexProduct = Finset.univ.noncommProd (fun x ↦ star (T.A x))
      (fun x _ y _ h ↦ commute_of_mem_vertexModes h (hS x) (hS y)) := star_noncommProd _ _ _
  have hAP : ∀ x, T.A x * emptyProj (vertexModes Λ x) ∈ evenModeAlgebra (vertexModes Λ x) :=
    fun x ↦ mul_mem (T.A_mem x) (hP x)
  have h4 : T.vertexProduct * Finset.univ.noncommProd
      (fun x ↦ emptyProj (vertexModes (n := n) (r := r) (s := s) Λ x))
        (fun x _ y _ h ↦ commute_of_mem_vertexModes h (hP x) (hP y)) =
      Finset.univ.noncommProd (fun x ↦ T.A x * emptyProj (vertexModes Λ x))
        (fun x _ y _ h ↦ commute_of_mem_vertexModes h (hAP x) (hAP y)) :=
    (Finset.noncommProd_mul_distrib (s := Finset.univ) _ _ _ _ fun x _ y _ h ↦
      commute_of_mem_vertexModes h (hP x) (T.A_mem y)).symm
  have h5 : Finset.univ.noncommProd (fun x ↦ T.A x * emptyProj (vertexModes Λ x))
        (fun x _ y _ h ↦ commute_of_mem_vertexModes h (hAP x) (hAP y)) *
      Finset.univ.noncommProd (fun x ↦ star (T.A x))
        (fun x _ y _ h ↦ commute_of_mem_vertexModes h (hS x) (hS y)) =
      Finset.univ.noncommProd (fun x ↦ T.A x * emptyProj (vertexModes Λ x) * star (T.A x))
        (fun x _ y _ h ↦ commute_of_mem_vertexModes h (mul_mem (hAP x) (hS x))
          (mul_mem (hAP y) (hS y))) :=
    (Finset.noncommProd_mul_distrib (s := Finset.univ) _ _ _ _ fun x _ y _ h ↦
      commute_of_mem_vertexModes h (hS x) (hAP y)).symm
  rw [h3, ← noncommProd_emptyProj (Λ := Λ) fun x _ y _ h ↦
    commute_of_mem_vertexModes h (hP x) (hP y), h4, h5]
  exact Finset.noncommProd_mul_distrib (s := Finset.univ) _ _ _ _ fun x _ y _ h ↦
      commute_of_mem_vertexModes h (mul_mem (hAP x) (hS x)) (hO y)

omit [Group G] in
/-- An even operator of the physical modes of a vertex commutes with the operators of a link. -/
theorem commute_vertexAlgebra_linkModes {x : V} {e : E} {X Y : Module.End ℂ (Fock (Mode n r s))}
    (hX : X ∈ vertexAlgebra n r s x) (hY : Y ∈ evenModeAlgebra (linkModes e)) : Commute X Y := by
  refine commute_of_mem_evenModeAlgebra ?_ hX (mem_evenModeAlgebra_iff.mp hY).1
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ h
  exact absurd h (by simp [linkModes, modeLink])

/-- **The norm and the vertex observables as a trace**: `⟨ψ(𝒢)| ∏_x O_x |ψ(𝒢)⟩` is the trace of the
product of the operators `O_x A(x) Ω(x) A(x)†` of the vertices and `𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e)` of
the links. Source: arXiv:1607.08115, `transfer` and `contract-transfer`, lines 1229–1244, before the
integration over the gauge field. -/
theorem fockInner_vertexObservable (O : ∀ x, vertexAlgebra n r s x) (g : E → G) :
    fockInner _ (T.backgroundState g) (vertexObservable O (T.backgroundState g)) =
      LinearMap.trace ℂ _
        (Finset.univ.noncommProd (fun x ↦ T.vertexWeight x (O x)) (fun x _ y _ h ↦
            commute_of_mem_vertexModes h (T.vertexWeight_mem (O x).property)
              (T.vertexWeight_mem (O y).property)) *
          Finset.univ.noncommProd (fun e ↦ T.linkWeight e (g e)) (fun e _ e' _ h ↦
            commute_of_mem_linkModes h (T.linkWeight_mem e _) (T.linkWeight_mem e' _))) := by
  rw [noncommProd_vertexWeight, noncommProd_linkWeight]
  set L := T.linkProduct * gaugingOps Dout g with hL
  set A := T.vertexProduct
  set P : Module.End ℂ (Fock (Mode n r s)) := emptyProj Set.univ
  set B := vertexObservable O with hB
  have hc : Commute B L := by
    have hω : ∀ x, Commute (O x : Module.End ℂ (Fock (Mode n r s))) L := fun x ↦ by
      refine Commute.mul_right (Finset.noncommProd_commute _ _ _ _ fun e _ ↦
        commute_vertexAlgebra_linkModes (O x).property (T.ω_mem e)) ?_
      rw [← gaugingOps_eq_noncommProd Dout g fun e _ e' _ h ↦ commute_of_mem_linkModes h
        (gaugingOp_mem_evenModeAlgebra Dout e _) (gaugingOp_mem_evenModeAlgebra Dout e' _)]
      exact Finset.noncommProd_commute _ _ _ _ fun e _ ↦
        commute_vertexAlgebra_linkModes (O x).property (gaugingOp_mem_evenModeAlgebra Dout e _)
    exact (Finset.noncommProd_commute _ _ _ _ fun x _ ↦ (hω x).symm).symm
  have hψ : T.backgroundState g = (L * A) 1 := rfl
  calc fockInner _ (T.backgroundState g) (B (T.backgroundState g))
      = fockInner _ 1 ((star (L * A) * (B * (L * A))) 1) := by
        rw [hψ, mul_apply_eq_comp (star (L * A)), ← fockInner_star_left (star (L * A)), star_star]
        rfl
    _ = LinearMap.trace ℂ _ (star (L * A) * (B * (L * A)) * P) :=
        (trace_mul_emptyProj_univ _).symm
    _ = LinearMap.trace ℂ _ (star A * (star L * L * B * A * P)) := by
        rw [star_mul, ← mul_assoc B L, hc.eq]
        simp only [mul_assoc]
    _ = LinearMap.trace ℂ _ (star L * L * (B * A * P * star A)) := by
        rw [LinearMap.trace_mul_comm]
        simp only [mul_assoc]
    _ = _ := by
        rw [LinearMap.trace_mul_comm]
        simp only [mul_assoc]

/-! ### Integration over the gauge field of a link -/

/-- The operators of the Fock space as continuous operators, as a linear equivalence. -/
private abbrev toC : Module.End ℂ (Fock (Mode n r s)) ≃ₐ[ℂ]
    (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) :=
  Module.End.toContinuousLinearMap (Fock (Mode n r s))

section Integral

variable [MeasurableSpace G] (μ : Measure G)

/-- **The operator of a link integrated over the gauge field** with a weight `w`:
`∫ w(g) 𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e) dμ(g)`. Source: arXiv:1607.08115, the integration in `transfer`
and `transfer3`, lines 1229–1233 and 1393–1396. -/
def averagedLink (e : E) (w : G → ℂ) : Module.End ℂ (Fock (Mode n r s)) :=
  toC.symm (∫ g, w g • toC (T.linkWeight e g) ∂μ)

variable {μ}

/-- A linear map of operators applied to the integrated operator of a link is the integral of its
values. -/
theorem map_averagedLink {e : E} {w : G → ℂ}
    (hw : Integrable (fun g ↦ w g • Module.End.toContinuousLinearMap _ (T.linkWeight e g)) μ)
    (φ : Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))) :
    φ (T.averagedLink μ e w) = (Module.End.toContinuousLinearMap (Fock (Mode n r s))).symm
      (∫ g, w g • Module.End.toContinuousLinearMap _ (φ (T.linkWeight e g)) ∂μ) := by
  let Φ := LinearMap.toContinuousLinearMap
    (toC.toLinearMap ∘ₗ φ ∘ₗ toC.symm.toLinearMap :
      (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) →ₗ[ℂ] _)
  refine toC.injective ?_
  have h := Φ.integral_comp_comm hw
  rw [AlgEquiv.apply_symm_apply]
  refine h.symm.trans (integral_congr_ae (.of_forall fun g ↦ ?_))
  change toC (φ (toC.symm (w g • toC (T.linkWeight e g)))) = _
  rw [map_smul, AlgEquiv.symm_apply_apply, map_smul, map_smul]

/-- Two linear maps that agree on the operators of a link in every gauge field agree on the
integrated operator. -/
theorem map_averagedLink_eq {e : E} {w : G → ℂ}
    {φ φ' : Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))}
    (h : ∀ g, φ (T.linkWeight e g) = φ' (T.linkWeight e g)) :
    φ (T.averagedLink μ e w) = φ' (T.averagedLink μ e w) := by
  by_cases hw : Integrable (fun g ↦ w g • toC (T.linkWeight e g)) μ
  · rw [T.map_averagedLink hw, T.map_averagedLink hw]
    simp only [h]
  · rw [averagedLink, integral_undef hw, map_zero, map_zero, map_zero]

/-- The integrated operator of a link is supported on the modes of the link. -/
theorem averagedLink_mem (e : E) (w : G → ℂ) :
    T.averagedLink μ e w ∈ (modeExpectations (Mode n r s)).supported (linkModes e) :=
  fun i hi ↦ T.map_averagedLink_eq (φ := modeAverage i) (φ' := 1) fun g ↦
    evenModeAlgebra_le_supported _ (T.linkWeight_mem e g) i hi

/-- An operator that commutes with the operator of a link in every gauge field commutes with the
integrated operator. -/
theorem commute_averagedLink {e : E} {w : G → ℂ} {X : Module.End ℂ (Fock (Mode n r s))}
    (h : ∀ g, Commute X (T.linkWeight e g)) : Commute X (T.averagedLink μ e w) :=
  T.map_averagedLink_eq (φ := LinearMap.mulLeft ℂ X) (φ' := LinearMap.mulRight ℂ X) h

theorem commute_averagedLink_averagedLink {e e' : E} (h : e ≠ e') (w w' : G → ℂ) :
    Commute (T.averagedLink μ e w) (T.averagedLink μ e' w') :=
  T.commute_averagedLink fun _ ↦ (T.commute_averagedLink fun _ ↦
    commute_of_mem_linkModes h.symm (T.linkWeight_mem e' _) (T.linkWeight_mem e _)).symm

/-! ### The network -/

variable {P : Type*} [DecidableEq P] {m : P → Type*} [∀ p, Fintype (m p)] [∀ p, Nonempty (m p)]

variable (μ) in
/-- **The tensor network of the norm** with observables `O_x` of the vertices and a function `W` of
the gauge field given by labels: the operator `v_x(c) O_x A(x) Ω(x) A(x)†` at every vertex and
`∫ w_e(c, g) 𝒰_g(e)† ω(e)† ω(e) 𝒰_g(e) dμ(g)` on every link, as functions of the labels `c`. Its
transfer operators are those of the source, with the labels on the cut as the indices of the matrix
product operators. Source: arXiv:1607.08115, `transfer` and `transfer3`, lines 1229–1233 and
1393–1396. -/
def network (O : ∀ x, vertexAlgebra n r s x) (W : LinkMPO V E G P m) :
    TensorNetwork ((modeExpectations (Mode n r s)).withLabels m) V E where
  vertexOf := Sum.elim (modeVertex Λ) W.pos
  legs e := {j | Sum.elim (· ∈ linkModes e) (· ∈ W.labels e) j}
  a x c := W.v x c • T.vertexWeight x (O x)
  q e c := T.averagedLink μ e (W.w e c)
  a_mem x := SiteExpectations.mem_supported_withLabels
    (fun c ↦ Subalgebra.smul_mem _
      (evenModeAlgebra_le_supported _ (T.vertexWeight_mem (O x).property)) _)
    fun c c' h ↦ by rw [W.v_congr x c c' h]
  q_mem e := SiteExpectations.mem_supported_withLabels
    (fun c ↦ T.averagedLink_mem e _) fun c c' h ↦ by rw [W.w_congr e c c' h]
  commute_a x y := Pi.commute_iff.mpr fun c ↦ by
    by_cases h : x = y
    · subst h
      exact .refl _
    · exact ((commute_of_mem_vertexModes h (T.vertexWeight_mem (O x).property)
        (T.vertexWeight_mem (O y).property)).smul_left _).smul_right _
  commute_q e e' := Pi.commute_iff.mpr fun c ↦ by
    by_cases h : e = e'
    · subst h
      exact .refl _
    · exact T.commute_averagedLink_averagedLink h _ _
  commute_a_q x e h := Pi.commute_iff.mpr fun c ↦ (T.commute_averagedLink fun g ↦
    commute_of_mem_evenModeAlgebra (Set.disjoint_left.mpr fun i hi hi' ↦
        Set.disjoint_left.mp h (show Sum.inl i ∈ {j | Sum.elim (· ∈ linkModes e) (· ∈ W.labels e) j}
          from hi') hi)
      (T.vertexWeight_mem (O x).property)
        (mem_evenModeAlgebra_iff.mp (T.linkWeight_mem e g)).1).smul_left _

/-- A product of multiples of commuting operators. -/
private theorem noncommProd_smul {β : Type*} (t : Finset β) (z : β → ℂ) {A : Type*} [Ring A]
    [Algebra ℂ A] (f : β → A) (h : (t : Set β).Pairwise fun x y ↦ Commute (f x) (f y))
    (h' : (t : Set β).Pairwise fun x y ↦ Commute (z x • f x) (z y • f y)) :
    t.noncommProd (fun x ↦ z x • f x) h' = (∏ x ∈ t, z x) • t.noncommProd f h := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem t a f h ha,
      Finset.noncommProd_insert_of_notMem t a _ h' ha, Finset.prod_insert ha, ih,
      smul_mul_smul_comm]

variable [Fintype P]

section Contraction

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [MeasurableSpace G] in
/-- The operators of a product in the algebra of functions of the labels, for fixed labels. -/
private theorem noncommProd_apply {β C A : Type*} [Monoid A] (t : Finset β) (f : β → C → A)
    (h : (t : Set β).Pairwise fun x y ↦ Commute (f x) (f y)) (c : C) :
    t.noncommProd f h c = t.noncommProd (fun x ↦ f x c)
      (fun _ hx _ hy hxy ↦ Pi.commute_iff.mp (h hx hy hxy) c) :=
  Finset.map_noncommProd t f h (Pi.evalMonoidHom (fun _ : C ↦ A) c)

variable [SigmaFinite μ]

omit [CompactSpace G] [BorelSpace G] [MeasurableSpace G] [SigmaFinite μ] in
/-- The operator of a link is a continuous function of the gauge field. -/
theorem continuous_linkWeight (hDout : ∀ e, Continuous (Dout e)) (e : E) :
    Continuous fun g ↦ Module.End.toContinuousLinearMap _ (T.linkWeight e g) := by
  have hU : ∀ v : Fock (Mode n r s), Continuous fun g ↦ gaugingOp (n := n) (s := s) Dout e g v :=
    fun v ↦ (continuous_modeAct_out v).comp
      ((continuous_mulSingle e).comp ((hDout e).comp continuous_inv))
  have hU' : Continuous fun g ↦ toC (gaugingOp (n := n) (s := s) Dout e g) :=
    continuous_clm_apply.mpr hU
  have hS : ∀ X : Module.End ℂ (Fock (Mode n r s)), toC (star X) = star (toC X) := fun X ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪u, star X v⟫_ℂ = ⟪X u, v⟫_ℂ
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  have h : (fun g ↦ toC (T.linkWeight e g)) = fun g ↦
      star (toC (T.ω e) * toC (gaugingOp Dout e g)) *
        (toC (T.ω e) * toC (gaugingOp Dout e g)) := funext fun g ↦ by
    rw [linkWeight, map_mul, hS, map_mul]
  rw [h]
  exact (continuous_const.mul hU').star.mul (continuous_const.mul hU')

omit [SigmaFinite μ] in
/-- The operator of a link is a bounded function of the gauge field, so that its product with an
integrable weight is integrable. -/
theorem integrable_smul_linkWeight (hDout : ∀ e, Continuous (Dout e)) (e : E) {w : G → ℂ}
    (hw : Integrable w μ) :
    Integrable (fun g ↦ w g • Module.End.toContinuousLinearMap _ (T.linkWeight e g)) μ := by
  have hc := T.continuous_linkWeight hDout e
  have := FiniteDimensional.proper ℂ (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s))
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  exact hw.smul_bdd C hc.stronglyMeasurable.aestronglyMeasurable (.of_forall fun g ↦ hC ⟨g, rfl⟩)

/-- **The gauge field is integrated link by link**: for a function `W` of the gauge field given by
labels, `∫ D𝒢 W(𝒢) ⟨ψ(𝒢)| ∏_x O_x |ψ(𝒢)⟩` is the contraction of the network of the integrated link
operators, summed over the labels. Source: arXiv:1607.08115, `contract-transfer` and `corr`, lines
1242–1250. -/
theorem integral_eval_mul_fockInner (hDout : ∀ e, Continuous (Dout e))
    (O : ∀ x, vertexAlgebra n r s x) (W : LinkMPO V E G P m)
    (hW : ∀ e c, Integrable (W.w e c) μ) :
    ∫ g, W.eval g * fockInner _ (T.backgroundState g) (vertexObservable O (T.backgroundState g))
        ∂(Measure.pi fun _ : E ↦ μ) =
      SiteExpectations.sumLabels m (LinearMap.trace ℂ (Fock (Mode n r s)))
        ((T.network μ O W).vertexProd Finset.univ * (T.network μ O W).bondProd Finset.univ) := by
  let X : Module.End ℂ (Fock (Mode n r s)) :=
    Finset.univ.noncommProd (fun x ↦ T.vertexWeight x (O x)) (fun x _ y _ h ↦
      commute_of_mem_vertexModes h (T.vertexWeight_mem (O x).property)
        (T.vertexWeight_mem (O y).property))
  let φ : (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ X ∘ₗ toC.symm.toLinearMap
  let f : ((p : P) → m p) → E → G → (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) := fun c e g ↦
    W.w e c g • toC (T.linkWeight e g)
  have hf : ∀ c e, Integrable (f c e) μ := fun c e ↦
    T.integrable_smul_linkWeight hDout e (hW e c)
  have h0 : ∀ g : E → G, ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (toC (T.linkWeight e (g e))) (toC (T.linkWeight e' (g e'))) := fun g e _ e' _ h ↦
    (commute_of_mem_linkModes h (T.linkWeight_mem e _) (T.linkWeight_mem e' _)).map toC
  have h1 : ∀ c (g : E → G), ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (f c e (g e)) (f c e' (g e')) := fun c g e he e' he' h ↦
    ((h0 g he he' h).smul_left _).smul_right _
  have h2 : ∀ c, ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
      Commute (∫ g, f c e g ∂μ) (∫ g, f c e' g ∂μ) := fun c e _ e' _ h ↦ by
    have := (T.commute_averagedLink_averagedLink (μ := μ) h (W.w e c) (W.w e' c)).map toC
    simpa only [averagedLink, AlgEquiv.apply_symm_apply] using this
  have hL (g : E → G) : W.eval g *
      fockInner _ (T.backgroundState g) (vertexObservable O (T.backgroundState g)) =
        ∑ c, (∏ x, W.v x c) * φ (Finset.univ.noncommProd (fun e ↦ f c e (g e)) (h1 c g)) := by
    rw [LinkMPO.eval, Finset.sum_mul, fockInner_vertexObservable]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_assoc, noncommProd_smul _ (fun e ↦ W.w e c (g e)) _ (h0 g), map_smul, smul_eq_mul]
    congr 2
    change _ = LinearMap.trace ℂ _ (X * toC.symm _)
    rw [Finset.map_noncommProd]
    simp only [AlgEquiv.symm_apply_apply]
    rfl
  simp only [hL]
  rw [integral_finsetSum _ fun c _ ↦ (integrable_apply_noncommProd φ (hf c) (h1 c)).const_mul _,
    SiteExpectations.sumLabels_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hv : (T.network μ O W).vertexProd Finset.univ c = (∏ x, W.v x c) • X :=
    (noncommProd_apply _ _ _ c).trans (noncommProd_smul _ (fun x ↦ W.v x c)
      (fun x ↦ T.vertexWeight x (O x)) _ _)
  have hb : (T.network μ O W).bondProd Finset.univ c =
      toC.symm (Finset.univ.noncommProd (fun e ↦ ∫ g, f c e g ∂μ) (h2 c)) :=
    (noncommProd_apply _ _ _ c).trans (Finset.map_noncommProd _ _ _ toC.symm).symm
  rw [integral_const_mul, integral_apply_noncommProd φ (hf c) (h1 c) (h2 c), Pi.mul_apply, hv, hb,
    smul_mul_assoc, map_smul, smul_eq_mul]
  rfl

/-- **The integral over the gauge field as a product of transfer operators**: for any increasing
sequence `S 0 ⊆ S 1 ⊆ … ⊆ S N` of sets of vertices ending with all of them,

`∫ D𝒢 W(𝒢) ⟨ψ(𝒢)| ∏_x O_x |ψ(𝒢)⟩ = Σ_c tr((𝒯_{N-1} ⋯ 𝒯_0 X₀)(c))`,

with `𝒯_j` the transfer operator from `S j` to `S (j + 1)` and `X₀` the environment of `S 0`, on
operators that depend on the labels. Source: arXiv:1607.08115, `contract-transfer`, `corr` and
`Wline2`, lines 1242–1250 and 1389–1391, for the rows of the square lattice. -/
theorem integral_eval_mul_fockInner_eq_sweep (hDout : ∀ e, Continuous (Dout e))
    (O : ∀ x, vertexAlgebra n r s x) (W : LinkMPO V E G P m)
    (hW : ∀ e c, Integrable (W.w e c) μ) {S : ℕ → Finset V} (hS : Monotone S) {N : ℕ}
    (hN : S N = Finset.univ) :
    ∫ g, W.eval g * fockInner _ (T.backgroundState g) (vertexObservable O (T.backgroundState g))
        ∂(Measure.pi fun _ : E ↦ μ) =
      SiteExpectations.sumLabels m (LinearMap.trace ℂ (Fock (Mode n r s)))
        ((T.network μ O W).sweep S N ((T.network μ O W).environment (S 0))) := by
  rw [T.integral_eval_mul_fockInner hDout O W hW]
  exact (TensorNetwork.apply_sweep _
    (SiteExpectations.sumLabels_single fun i X ↦ trace_modeAverage i X) hS hN).symm

variable (n r s) in
/-- No observable at any vertex. -/
def noObservable : ∀ x, vertexAlgebra n r s x := fun _ ↦ 1

omit [Group G] [MeasurableSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [BorelSpace G] in
@[simp]
theorem vertexObservable_noObservable :
    vertexObservable (noObservable n r s) = 1 :=
  (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ rfl).trans (one_pow _)

end Contraction

section Expectation

open ManyBody.FibreL2

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {l : Type*} [Fintype l] [DecidableEq l]
  {D : G →* Matrix l l ℂ}

variable (μ) in
/-- **The contraction of the network by transfer operators** along the sets of vertices `S`, up to
`S N`, for a function `W` of the gauge field given by labels, without observables of the
vertices. -/
def contraction (W : LinkMPO V E G P m) (S : ℕ → Finset V) (N : ℕ) : ℂ :=
  SiteExpectations.sumLabels m (LinearMap.trace ℂ (Fock (Mode n r s)))
    ((T.network μ (noObservable n r s) W).sweep S N
      ((T.network μ (noObservable n r s) W).environment (S 0)))

/-- **The expectation value of a function of the gauge field by transfer operators.** For a function
`W` given by labels, the average of `W` over the probability density
`p(𝒢) = ‖ψ(𝒢)‖² / ∫ ‖ψ‖²` is a quotient of two contractions, along any two increasing sequences of
sets of vertices that exhaust the lattice. Source: arXiv:1607.08115, `corr`, lines 1245–1250. -/
theorem integral_eval_mul_density (hDout : ∀ e, Continuous (Dout e)) (W : LinkMPO V E G P m)
    (hW : ∀ e c, Integrable (W.w e c) μ) {S S' : ℕ → Finset V} (hS : Monotone S)
    (hS' : Monotone S') {N N' : ℕ} (hN : S N = Finset.univ) (hN' : S' N' = Finset.univ) :
    ∫ g, W.eval g * (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)
        ∂(Measure.pi fun _ : E ↦ μ) =
      T.contraction μ W S N / T.contraction μ (LinkMPO.one V E G) S' N' := by
  have hn : ∀ g, fockInner _ (T.backgroundState g) (T.backgroundState g) =
      ((‖T.backgroundState g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T.backgroundState g)
  have h1 := T.integral_eval_mul_fockInner_eq_sweep hDout (noObservable n r s) W hW hS hN
  have h2 := T.integral_eval_mul_fockInner_eq_sweep hDout (noObservable n r s)
    (LinkMPO.one V E G) (fun _ _ ↦ integrable_const (μ := μ) (1 : ℂ)) hS' hN'
  simp only [vertexObservable_noObservable, one_apply_eq_self, hn, LinkMPO.eval_one,
    one_mul] at h1 h2
  rw [integral_complex_ofReal] at h2
  rw [contraction, contraction, ← h1, ← h2, ← integral_div]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [density, Complex.ofReal_div, mul_div_assoc]

/-- **The expectation value of a Wilson loop by transfer operators**, for any gauged fermionic
projected entangled pair state with a compact gauge group on any finite lattice: the quotient of
the contraction with the labels of the loop inserted by the contraction for the norm. Source:
arXiv:1607.08115, `transfer3` and lines 1516–1523. -/
theorem expect_wilsonLoop_eq_sweep [Nonempty l] (hD : Continuous D)
    (hDout : ∀ e, Continuous (Dout e)) {x : V} (p : Λ.Path x x) {S S' : ℕ → Finset V}
    (hS : Monotone S) (hS' : Monotone S') {N N' : ℕ} (hN : S N = Finset.univ)
    (hN' : S' N' = Finset.univ) :
    expect ((compactSystem r s Λ Dm μ hD).wilsonLoop p) (T.gaugedStateL2 μ hDout) =
      T.contraction μ (LinkMPO.wilsonLoop D p) S N /
        T.contraction μ (LinkMPO.one V E G) S' N' := by
  rw [T.expect_wilsonLoop, ← T.integral_eval_mul_density hDout (LinkMPO.wilsonLoop D p)
    (fun e c ↦ (LinkMPO.continuous_path hD p _ _ e c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hS hS' hN hN']
  simp only [LinkMPO.eval_wilsonLoop]

end Expectation

end Integral

end FermionicPEPS

end LGT

end
