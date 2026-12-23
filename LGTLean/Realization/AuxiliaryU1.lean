/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.AuxiliaryField
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.FermionFock
import LGTLean.Gauge.Forest
import LGTLean.Net.WeightVectors
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The auxiliary `U(1)` gauge field in the flux basis

Zohar and Cirac embed an `SU(N)` lattice gauge theory into a `U(N)` one by an auxiliary `U(1)`
gauge field on every link, without dynamics, with the link variables `U' = U e^{iφ}`
(arXiv:1905.00652, lines 766–772). This file realizes that field in the flux basis, where its
link space is the space `ℤ →₀ ℂ` of finitely supported wave functions of an integer flux and
`e^{iφ}` raises the flux by one (`LGT.AbelianFlux.integerLink`), and the coupling of a fermion
site to it, `θ ↦ θ^{n}` with `n` the number of fermions.

The source compares the two theories through the configuration `|{φ = 0}⟩` of the auxiliary
field (lines 770–776). In the flux basis `|φ = 0⟩ = Σ_l |l⟩` is not a finitely supported wave
function; the source's normalization `δ(0)^{N_L - N_V}` (lines 805–812) is the trace of this.
What is defined on finitely supported wave functions is the functional `⟨φ = 0|`, the sum of
the coefficients in the flux basis (`LGT.AuxiliaryU1.phiZero`), and the relation
`⟨φ = 0| e^{iφ} = ⟨φ = 0|` holds for it exactly. Every statement of this library about the
configuration `φ = 0` is stated through this functional, or through the rank-one operator
`|{l = 0}⟩⟨{φ = 0}|` built from it (`LGT.AuxiliaryU1.phiZeroOp`).

## Main definitions

* `LGT.AuxiliaryU1.circleRep` — the defining character of `U(1)` as a one-dimensional
  representation.
* `LGT.AuxiliaryU1.link` — the auxiliary link, the untruncated integer link of `U(1)`.
* `LGT.AuxiliaryU1.phiZero`, `LGT.AuxiliaryU1.phiZeroAll` — the functionals `⟨φ = 0|` of one
  link and `⟨{φ = 0}|` of all links.
* `LGT.AuxiliaryU1.phiZeroOp` — the operator `|{l = 0}⟩⟨{φ = 0}|` of the auxiliary field.
* `LGT.AuxiliaryU1.fockCharge` — the coupling `θ ↦ Λ(θ 1) = θ^{n}` of a fermion site of
  `N` colours to the auxiliary `U(1)`.
* `LGT.AuxiliaryU1.chargeChar`, `LGT.AuxiliaryU1.chargeCharUnits` — the character
  `a ↦ ∏_v a_v^{q_v}` of the auxiliary gauge group of charges `q : V → ℤ`, and the same as a
  homomorphism to `ℂˣ`.

## Main results

* `LGT.AuxiliaryU1.phiZero_comp_raise`, `LGT.AuxiliaryU1.phiZero_comp_lower` —
  `⟨φ = 0| e^{±iφ} = ⟨φ = 0|`.
* `LGT.AuxiliaryU1.phiZeroOp_mul_fluxSite_U`, `LGT.AuxiliaryU1.phiZeroOp_mul_fluxSite_Urev` —
  the operator `|{l = 0}⟩⟨{φ = 0}|` absorbs `e^{±iφ_ℓ}` on every link.
* `LGT.AuxiliaryU1.span_fockCharge_eq_top` — the Fock space of a site is spanned by states of
  definite auxiliary charge, the products of one-particle vectors.
* `LGT.AuxiliaryU1.chargeChar_injective` — distinct charges have distinct characters.
* `LGT.AuxiliaryU1.auxFlux_basisVec` — the auxiliary gauge transformation `a` multiplies the flux
  state `|k⟩` by `(∏_v a_v^{div_v k})⁻¹`: the flux basis diagonalizes it, with the charges the
  divergence of the flux.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace AuxiliaryU1

/-- **The defining character of `U(1)`**, `θ ↦ θ`, as a one-dimensional representation: the
auxiliary `U(1)` of arXiv:1905.00652, line 768, under which `e^{iφ}` has charge one. -/
abbrev circleRep : Circle →* Matrix Unit Unit ℂ :=
  AbelianFlux.charRep Circle.toUnits

@[simp]
theorem circleRep_apply (θ : Circle) (i j : Unit) : circleRep θ i j = θ :=
  rfl

/-- **The auxiliary `U(1)` link** in the flux basis: the link space `ℤ →₀ ℂ`, the flux `l`
carrying the character `θ ↦ θ^l`, and `V = e^{iφ}` raising the flux by one. Source:
arXiv:1905.00652, lines 766–768 ("an additional `U(1)` gauge field, with electric field `E` and
phase operator `φ`"), with the flux basis of lines 85–97. -/
abbrev link : GaugeLink circleRep (Module.End ℂ (ℤ →₀ ℂ)) :=
  AbelianFlux.integerLink Circle.toUnits

@[simp]
theorem link_U : link.U () () = AbelianFlux.raise (𝕜 := ℂ) (1 : ℤ) :=
  rfl

@[simp]
theorem link_Urev : link.Urev () () = AbelianFlux.lower (𝕜 := ℂ) (1 : ℤ) :=
  rfl

/-! ### The functional `⟨φ = 0|` -/

/-- **The functional `⟨φ = 0|`** on the finitely supported wave functions of an integer flux:
the sum of the coefficients, `⟨φ = 0|l⟩ = 1` for every flux `l`. The state `|φ = 0⟩ = Σ_l |l⟩`
is not finitely supported; its pairing with finitely supported wave functions is. -/
def phiZero : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun _ ↦ 1

@[simp]
theorem phiZero_single (l : ℤ) (a : ℂ) : phiZero (Finsupp.single l a) = a := by
  simp [phiZero]

/-- `⟨φ = 0| e^{iφ} = ⟨φ = 0|`: the source's `⟨φ = 0|U'|φ = 0⟩ = U` (arXiv:1905.00652,
line 770) on one link. -/
theorem phiZero_comp_raise : phiZero ∘ₗ AbelianFlux.raise (𝕜 := ℂ) (1 : ℤ) = phiZero :=
  Finsupp.lhom_ext fun l a ↦ by simp

/-- `⟨φ = 0| e^{-iφ} = ⟨φ = 0|`. -/
theorem phiZero_comp_lower : phiZero ∘ₗ AbelianFlux.lower (𝕜 := ℂ) (1 : ℤ) = phiZero :=
  Finsupp.lhom_ext fun l a ↦ by simp

/-! ### The auxiliary field on all links -/

variable (E : Type*)

/-- The state space of the auxiliary field: the wave functions of an integer flux on every
link. -/
abbrev FluxSpace : Type _ :=
  ⨂[ℂ] _ : E, (ℤ →₀ ℂ)

/-- The additive group of `FluxSpace E`, stated for this space so that instance search finds
the ring `Module.End ℂ (FluxSpace E)`: the general instance on a tensor product of `Finsupp`
spaces is not found by unification. -/
noncomputable instance : AddCommGroup (FluxSpace E) :=
  PiTensorProduct.instAddCommGroup

section Sites

variable [DecidableEq E]

/-- The operators of the auxiliary link `e`, acting on its factor. -/
abbrev fluxSite (e : E) : Module.End ℂ (ℤ →₀ ℂ) →ₐ[ℂ] Module.End ℂ (FluxSpace E) :=
  ManyBody.siteEnd (M := fun _ : E ↦ ℤ →₀ ℂ) e

theorem fluxSite_commute :
    Pairwise fun e e' ↦ ∀ a b, Commute (fluxSite E e a) (fluxSite E e' b) :=
  fun _ _ h _ _ ↦ ManyBody.commute_siteEnd h _ _

end Sites

variable [Fintype E]

/-- **The functional `⟨{φ = 0}|`** of the auxiliary field on all links: the product of the
functionals `⟨φ = 0|` of the links. -/
def phiZeroAll : FluxSpace E →ₗ[ℂ] ℂ :=
  PiTensorProduct.dualDistrib (⨂ₜ[ℂ] _ : E, phiZero)

theorem phiZeroAll_tprod (l : E → ℤ →₀ ℂ) :
    phiZeroAll E (PiTensorProduct.tprod ℂ l) = ∏ e, phiZero (l e) :=
  PiTensorProduct.dualDistrib_apply _ _

/-- `⟨{φ = 0}|` takes the value one on every product basis state of the fluxes. -/
theorem phiZeroAll_basisVec (k : E → ℤ) : phiZeroAll E (ManyBody.basisVec ℂ k) = 1 := by
  simp [ManyBody.basisVec, phiZeroAll_tprod]

/-- **`⟨{φ = 0}|` absorbs every operator of a link that `⟨φ = 0|` absorbs.** -/
theorem phiZeroAll_comp_fluxSite [DecidableEq E] {e : E} {K : Module.End ℂ (ℤ →₀ ℂ)}
    (hK : phiZero ∘ₗ K = phiZero) : phiZeroAll E ∘ₗ fluxSite E e K = phiZeroAll E := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    ManyBody.siteEnd_tprod, phiZeroAll_tprod]
  refine Finset.prod_congr rfl fun e' _ ↦ ?_
  by_cases h : e' = e
  · subst h
    rw [Function.update_self, ← LinearMap.comp_apply, hK]
  · rw [Function.update_of_ne h]

/-- **The operator `|{l = 0}⟩⟨{φ = 0}|`** of the auxiliary field: the projection-like rank-one
operator sending every wave function to its pairing with `⟨{φ = 0}|` times the configuration
without flux. It is the finitely supported substitute for `|{φ = 0}⟩⟨{φ = 0}|`. -/
def phiZeroOp : Module.End ℂ (FluxSpace E) :=
  LinearMap.smulRight (phiZeroAll E) (ManyBody.basisVec ℂ (0 : E → ℤ))

theorem phiZeroOp_apply (x : FluxSpace E) :
    phiZeroOp E x = phiZeroAll E x • ManyBody.basisVec ℂ (0 : E → ℤ) :=
  rfl

theorem phiZeroOp_mul_fluxSite [DecidableEq E] {e : E} {K : Module.End ℂ (ℤ →₀ ℂ)}
    (hK : phiZero ∘ₗ K = phiZero) : phiZeroOp E * fluxSite E e K = phiZeroOp E := by
  refine LinearMap.ext fun x ↦ ?_
  rw [Module.End.mul_apply, phiZeroOp_apply, phiZeroOp_apply, ← LinearMap.comp_apply,
    phiZeroAll_comp_fluxSite E hK]

/-- `|{l = 0}⟩⟨{φ = 0}| e^{iφ_ℓ} = |{l = 0}⟩⟨{φ = 0}|`. -/
theorem phiZeroOp_mul_fluxSite_U [DecidableEq E] (e : E) :
    phiZeroOp E * fluxSite E e (link.U () ()) = phiZeroOp E :=
  phiZeroOp_mul_fluxSite E phiZero_comp_raise

/-- `|{l = 0}⟩⟨{φ = 0}| e^{-iφ_ℓ} = |{l = 0}⟩⟨{φ = 0}|`. -/
theorem phiZeroOp_mul_fluxSite_Urev [DecidableEq E] (e : E) :
    phiZeroOp E * fluxSite E e (link.Urev () ()) = phiZeroOp E :=
  phiZeroOp_mul_fluxSite E phiZero_comp_lower

/-! ### Fermion sites coupled to the auxiliary field -/

section Fock

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The scalar representation `θ ↦ θ 1` of `U(1)` on the colours. -/
def scalarRep : Circle →* Matrix n n ℂ :=
  (Matrix.scalar n : ℂ →+* Matrix n n ℂ).toMonoidHom.comp Circle.coeHom

theorem scalarRep_apply (θ : Circle) : scalarRep n θ = Matrix.scalar n (θ : ℂ) :=
  rfl

variable {n} {G : Type*} [Group G] (Dj : G →* Matrix n n ℂ)

/-- **The coupling of a fermion site of `N` colours to the auxiliary `U(1)`**: `θ` acts by the
second quantization `Λ(θ 1) = θ^{n}`, `n` the number of fermions of the site, the charge `Q_0`
of the `U(1)` part of `U(N)` (arXiv:1905.00652, lines 508–513, without the staggering constant,
which is a static charge). -/
def fockCharge : (FermionFock.matter Dj).AuxCharge circleRep where
  charge := (FermionFock.matter (scalarRep n)).charge
  commute g θ := Commute.units_of_val (by
    change FermionFock.secondQ (Dj g) * FermionFock.secondQ (scalarRep n θ) =
      FermionFock.secondQ (scalarRep n θ) * FermionFock.secondQ (Dj g)
    rw [← FermionFock.secondQ_mul, ← FermionFock.secondQ_mul, scalarRep_apply,
      (Matrix.scalar_commute (θ : ℂ) (Commute.all _) (Dj g)).eq])
  charge_ψdag θ i := by
    have h := congrFun ((FermionFock.matter (scalarRep n)).charge_ψdag θ) i
    rw [Function.comp_apply] at h
    change conjAlgEquiv ℂ _ (FermionFock.cdag i) = (θ : ℂ) • FermionFock.cdag i
    refine h.trans ?_
    simp only [Matrix.vecMul, dotProduct, scalarRep_apply, Matrix.scalar_apply, liftMatrix_apply,
      Matrix.diagonal_apply, Algebra.smul_def, Algebra.commutes]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
    rfl
  charge_ψ θ i := by
    have h := congrFun ((FermionFock.matter (scalarRep n)).charge_ψ θ) i
    rw [Function.comp_apply] at h
    change conjAlgEquiv ℂ _ (FermionFock.c i) = ((θ⁻¹ : Circle) : ℂ) • FermionFock.c i
    refine h.trans ?_
    simp only [Matrix.mulVec, dotProduct, scalarRep_apply, Circle.coe_inv, Matrix.scalar_apply,
      liftMatrix_apply, Matrix.diagonal_apply, Algebra.smul_def]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
    rfl

/-- **A product of `k` one-particle vectors has auxiliary charge `k`**:
`Λ(θ 1) (v₁ ∧ ⋯ ∧ v_k) = θ^k v₁ ∧ ⋯ ∧ v_k`. -/
theorem fockCharge_ιMulti (θ : Circle) {k : ℕ} (x : Fin k → n → ℂ) :
    ((fockCharge Dj).charge θ : Module.End ℂ (FermionFock.Fock n))
        (ExteriorAlgebra.ιMulti ℂ k x) = (θ : ℂ) ^ k • ExteriorAlgebra.ιMulti ℂ k x := by
  change FermionFock.secondQ (scalarRep n θ) (ExteriorAlgebra.ιMulti ℂ k x) = _
  have hx : Matrix.toLin' (scalarRep n θ) ∘ x = fun i ↦ (θ : ℂ) • x i := by
    funext i
    ext j
    simp [scalarRep_apply, Matrix.mulVec_diagonal]
  rw [FermionFock.secondQ_apply, ExteriorAlgebra.map_apply_ιMulti, hx,
    AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The Fock space is spanned by states of definite auxiliary charge**: the coupling
`θ ↦ θ^{n}` is diagonalizable, with the products of one-particle vectors as eigenvectors. This
is the property of the source's fermions used in arXiv:1905.00652, lines 806–810. -/
theorem span_fockCharge_eq_top :
    Submodule.span ℂ {x : FermionFock.Fock n | ∃ k : ℤ, ∀ θ : Circle,
      ((fockCharge Dj).charge θ : Module.End ℂ (FermionFock.Fock n)) x =
        ((θ ^ k : Circle) : ℂ) • x} = ⊤ := by
  refine eq_top_iff.2 ((ExteriorAlgebra.ιMulti_span (R := ℂ) (M := n → ℂ)).symm.le.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨⟨k, x⟩, rfl⟩
  exact ⟨k, fun θ ↦ by rw [fockCharge_ιMulti, zpow_natCast, Circle.coe_pow]⟩

/-- The parity of a fermion site commutes with its coupling to the auxiliary `U(1)`. -/
theorem commute_parity_fockCharge (θ : Circle) :
    Commute FermionFock.parity ((fockCharge Dj).charge θ : Module.End ℂ (FermionFock.Fock n)) :=
  FermionFock.commute_parity_secondQ _

end Fock

end AuxiliaryU1

/-! ### Products of operators acting as scalars -/

namespace AuxiliaryU1

/-! ### Charges and fluxes of the auxiliary field on a lattice -/

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The character of a charge distribution** `q : V → ℤ` of the auxiliary `U(1)`:
`a ↦ ∏_v a_v^{q_v}` on the configurations `a : V → U(1)` of the auxiliary gauge group. -/
def chargeChar (q : V → ℤ) (a : V → Circle) : Circle :=
  ∏ v, a v ^ q v

theorem chargeChar_mulSingle (q : V → ℤ) (v : V) (θ : Circle) :
    chargeChar q (Pi.mulSingle v θ) = θ ^ q v := by
  rw [chargeChar, Finset.prod_eq_single v (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp

omit [DecidableEq V] in
theorem chargeChar_const (q : V → ℤ) (θ : Circle) :
    chargeChar q (fun _ ↦ θ) = θ ^ ∑ v, q v := by
  classical
  rw [chargeChar]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | insert v s hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, zpow_add]

omit [DecidableEq V] in
theorem chargeChar_add (q r : V → ℤ) (a : V → Circle) :
    chargeChar (q + r) a = chargeChar q a * chargeChar r a := by
  simp only [chargeChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

omit [DecidableEq V] in
@[simp]
theorem chargeChar_zero (a : V → Circle) : chargeChar 0 a = 1 := by
  simp [chargeChar]

omit [DecidableEq V] in
/-- **The character of a charge distribution** as a homomorphism from the auxiliary gauge group
`U(1)^V` to the units of `ℂ`, `a ↦ ∏_v a_v^{q_v}`. -/
def chargeCharUnits (q : V → ℤ) : (V → Circle) →* ℂˣ where
  toFun a := Circle.toUnits (chargeChar q a)
  map_one' := by simp [chargeChar]
  map_mul' a b := by
    change Circle.toUnits _ = Circle.toUnits _ * Circle.toUnits _
    rw [← map_mul]
    congr 1
    simp only [chargeChar, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

omit [DecidableEq V] in
@[simp]
theorem coe_chargeCharUnits (q : V → ℤ) (a : V → Circle) :
    ((chargeCharUnits q a : ℂˣ) : ℂ) = chargeChar q a :=
  rfl

omit [DecidableEq V] in
@[simp]
theorem chargeCharUnits_zero : chargeCharUnits (0 : V → ℤ) = 1 :=
  MonoidHom.ext fun a ↦ Units.ext (by simp)

/-- Every nonzero integer power is nontrivial on `U(1)`: `θ = e^{iπ/n}` has `θ^n = -1`. -/
theorem exists_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : ∃ θ : Circle, θ ^ n ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / n), ?_⟩
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn)]
  exact Circle.exp_pi_ne_one

omit [DecidableEq V] in
/-- **Distinct charge distributions have distinct characters.** -/
theorem chargeChar_injective : Function.Injective (chargeChar (V := V)) := by
  classical
  intro q q' h
  by_contra hne
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
  obtain ⟨θ, hθ⟩ := exists_zpow_ne_one (sub_ne_zero.2 hv)
  have h' := congrFun h (Pi.mulSingle v θ)
  rw [chargeChar_mulSingle, chargeChar_mulSingle] at h'
  exact hθ (by rw [zpow_sub, h', mul_inv_cancel])

/-- The translations `μᴸ(x) μᴿ(y)` of the auxiliary link multiply the flux state `|l⟩` by
`(y / x)^l`. -/
theorem link_leftRight_single (x y : Circle) (l : ℤ) :
    (link.leftRight (x, y) : Module.End ℂ (ℤ →₀ ℂ)) (Finsupp.single l 1) =
      Finsupp.single l (((y / x) ^ l : Circle) : ℂ) := by
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change diagEnd (AbelianFlux.fluxChar _ x⁻¹)
    (diagEnd (AbelianFlux.fluxChar _ y) (Finsupp.single l 1)) = _
  simp [diagEnd_single, AbelianFlux.fluxChar, AbelianFlux.integerPairing,
    div_eq_mul_inv, mul_zpow, mul_comm]

variable (Λ : Lattice V E)

/-- **The auxiliary flux transformation on a flux basis state**: the transformation `(1, a)`
multiplies `|k⟩` by `∏_e (a_{dst e} / a_{src e})^{k_e} = (∏_v a_v^{div_v k})⁻¹`, the electric
part of the Gauss law of the auxiliary field. -/
theorem auxFlux_basisVec (a : V → Circle) (k : E → ℤ) :
    GaugeSystem.auxFlux Λ link (fluxSite E) (fluxSite_commute E) a (ManyBody.basisVec ℂ k) =
      (((chargeChar (Λ.divergence k) a)⁻¹ : Circle) : ℂ) • ManyBody.basisVec ℂ k := by
  rw [GaugeSystem.auxFlux_apply]
  erw [MonoidHom.noncommPiCoprod_apply]
  rw [noncommProd_apply_eq_smul _ _ _ _
    (fun e ↦ (((a (Λ.dst e) / a (Λ.src e)) ^ k e : Circle) : ℂ)) fun e _ ↦ by
      simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_ofClass]
      rw [ManyBody.siteEnd_basisVec e _ k (k e) _ (link_leftRight_single _ _ _),
        Function.update_eq_self]]
  have h := congrArg Additive.toMul
    (Lattice.sum_divergence_zsmul (Λ := Λ) k fun v ↦ Additive.ofMul (a v))
  simp only [toMul_sum, toMul_zsmul, toMul_sub, toMul_ofMul] at h
  have key : ∏ e, (a (Λ.dst e) / a (Λ.src e)) ^ k e = (chargeChar (Λ.divergence k) a)⁻¹ := by
    rw [chargeChar, h, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← inv_zpow, inv_div]
  rw [← key]
  exact congrArg (· • ManyBody.basisVec ℂ k)
    (map_prod Circle.coeHom (fun e ↦ (a (Λ.dst e) / a (Λ.src e)) ^ k e) Finset.univ).symm

end Lattice

end AuxiliaryU1

end LGT
