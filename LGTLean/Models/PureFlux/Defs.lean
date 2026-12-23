/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.SystemMap
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.AbelianFlux
import Mathlib.Algebra.Module.BigOperators

/-!
# Pure abelian gauge theory in the flux basis

On an arbitrary finite lattice, every link carries a flux in an additive group `F` and there is
no matter. The gauge group acts through a character `c`: the flux `l` carries the character `χ_l`
and the link variable raises the flux by `u` with `χ_u = c`. For `F = ℤ` and `u = 1` this is
compact QED, untruncated; for `F = ℤ_N` it is the `ℤ_N` gauge theory.

The gauge system is the tensor-product system `LGT.GaugeSystem.tensor` of the flux links of
`LGT.AbelianFlux.gaugeLink`, with no matter (`LGT.Matter.trivial` on a one-dimensional space at
every vertex), transported along the identification of the tensor product of the link spaces
with the finitely supported functions of the flux configuration, `(E → F) →₀ 𝕜`
(`LGT.PureFlux.fluxEquiv`), which sends the product basis state of `l` to `|l⟩`. On this carrier
an operator of the link `e` acts on the flux of `e` alone, the Wilson loop of a closed path
shifts the fluxes by `u` times its flow, and the Kogut–Susskind Hamiltonian of the library
(`LGT.GaugeSystem.KogutSusskind.interaction`) is the diagonal electric energy plus the shifts of
its plaquettes (`LGT.PureFlux.hamiltonian_eq`).

Source: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390) and `electricp`
(lines 403–406), with no matter; for compact QED, Zohar, Cirac and Reznik, arXiv:1503.02312v2,
`eq:abKS` (line 726).

## Main definitions

* `LGT.PureFlux.fluxEquiv` — the tensor product of the link spaces as functions of the flux.
* `LGT.PureFlux.system` — the gauge system of the pure theory on `(E → F) →₀ 𝕜`.
* `LGT.PureFlux.couplings`, `LGT.PureFlux.hamiltonian` — the Kogut–Susskind couplings and the
  Hamiltonian.
* `LGT.PureFlux.withReverse` — a family of closed paths together with their reverses, the
  plaquette terms of a Hermitian Hamiltonian.

## Main results

* `LGT.PureFlux.linkEmb_single`, `LGT.PureFlux.linkEmb_fluxOperator`,
  `LGT.PureFlux.wilsonLoop_eq` — link operators, electric terms and Wilson loops on the flux
  basis.
* `LGT.PureFlux.wilsonLine_eq_raise` — Wilson lines as shifts, in any system whose link variables
  are shifts.
* `LGT.PureFlux.hamiltonian_eq` — the Hamiltonian as a diagonal operator plus shifts.
* `LGT.PureFlux.commute_gauge_hamiltonian` — gauge invariance.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

variable (𝕜 : Type*) [CommRing 𝕜] (F V E : Type*) [Finite V] [Finite E]

/-- **The link spaces as functions of the flux**: the tensor product of the one-dimensional
spaces of the vertices and of the link spaces `F →₀ 𝕜` is the space of finitely supported
functions of the flux configuration, the product basis state of `l` going to `|l⟩`
(`LGT.PureFlux.fluxEquiv_tensorBasis`). -/
def fluxEquiv :
    ((⨂[𝕜] _ : V, (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (F →₀ 𝕜))) ≃ₗ[𝕜] ((E → F) →₀ 𝕜) :=
  (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ F)).repr ≪≫ₗ
    Finsupp.domLCongr (Equiv.uniqueProd (E → F) (V → Unit))

variable {𝕜 F V E}

@[simp]
theorem fluxEquiv_tensorBasis (m : V → Unit) (l : E → F) :
    fluxEquiv 𝕜 F V E (tensorBasis 𝕜 m l) = Finsupp.single l 1 := by
  rw [fluxEquiv, LinearEquiv.trans_apply, ← tensorBasisBasis_apply (m, l), Module.Basis.repr_self,
    Finsupp.domLCongr_single]
  rfl

theorem fluxEquiv_symm_single (l : E → F) (a : 𝕜) :
    (fluxEquiv 𝕜 F V E).symm (Finsupp.single l a) = a • tensorBasis 𝕜 (fun _ ↦ ()) l := by
  rw [LinearEquiv.symm_apply_eq, map_smul, fluxEquiv_tensorBasis, Finsupp.smul_single_one]

variable {G : Type*} [Group G] [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ)
  (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E)

/-- **The gauge system of the pure abelian gauge theory in the flux basis**: the links of
`LGT.AbelianFlux.gaugeLink` and no matter, on the finitely supported functions of the flux
configuration. -/
def system : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (Unit →₀ 𝕜)) (Module.End 𝕜 ((E → F) →₀ 𝕜)) :=
  (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜) Λ
    (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ Matter.trivial (charRep c) _)).map
      ((fluxEquiv 𝕜 F V E).conjAlgEquiv 𝕜).toAlgHom

/-! ### Link operators and Wilson loops on the flux basis -/

/-- A link operator sending `|l e⟩` to `a |y⟩` sends `|l⟩` to `a |l'⟩`, with `l'` equal to `l`
except for the flux `y` on `e`. -/
theorem linkEmb_single (e : E) (K : Module.End 𝕜 (F →₀ 𝕜)) (l : E → F) (y : F) (a : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (system χ u hc Λ).linkEmb e K (Finsupp.single l 1) =
      Finsupp.single (Function.update l e y) a := by
  change fluxEquiv 𝕜 F V E (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜)
    Λ (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ Matter.trivial (charRep c) _) |>.linkEmb e K
      ((fluxEquiv 𝕜 F V E).symm (Finsupp.single l 1))) = _
  rw [fluxEquiv_symm_single, one_smul, GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F)
    (XM := fun _ ↦ Unit) _ _ _ e K _ l y a hK, map_smul, fluxEquiv_tensorBasis,
    Finsupp.smul_single_one]

/-- **An electric term is diagonal in the flux basis**: the function `f` of the flux of `e`. -/
theorem linkEmb_fluxOperator (e : E) (f : F → 𝕜) :
    (system χ u hc Λ).linkEmb e (fluxOperator f) = diagEnd fun l ↦ f (l e) :=
  Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagEnd_single, mul_one]
    rw [linkEmb_single χ u hc Λ e _ l (l e) (f (l e))
      (by simp only [fluxOperator, diagEnd_single, mul_one]), Function.update_eq_self]

/-- The link variable of `e` raises the flux of `e` by `u`. -/
theorem linkEmb_raise (e : E) :
    (system χ u hc Λ).linkEmb e (raise u) = raise (Pi.single e u) :=
  Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, raise_single]
    rw [linkEmb_single χ u hc Λ e _ l (l e + u) 1 (raise_single _ _ _)]
    congr 1
    funext e'
    by_cases h : e' = e
    · subst h
      simp
    · simp [h]

/-- The inverse link variable of `e` lowers the flux of `e` by `u`. -/
theorem linkEmb_lower (e : E) :
    (system χ u hc Λ).linkEmb e (lower u) = lower (Pi.single e u) :=
  Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, lower_single]
    rw [linkEmb_single χ u hc Λ e _ l (l e - u) 1 (lower_single _ _ _)]
    congr 1
    funext e'
    by_cases h : e' = e
    · subst h
      simp
    · simp [h]

/-- Raising by `w` and then by `w'` is raising by `w + w'`. -/
theorem raise_mul_raise {X : Type*} [AddCommGroup X] (w w' : X) :
    raise (𝕜 := 𝕜) w * raise w' = raise (w' + w) :=
  Finsupp.lhom_ext fun l a ↦ by
    simp only [Module.End.mul_apply, raise_single, add_assoc]

/-- Raising by `-w` is lowering by `w`. -/
theorem raise_neg {X : Type*} [AddCommGroup X] (w : X) :
    raise (𝕜 := 𝕜) (-w) = lower w :=
  Finsupp.lhom_ext fun l a ↦ by
    simp only [raise_single, lower_single, sub_eq_add_neg]

omit [Finite V] [Finite E] [DecidableEq V] in
/-- **Wilson lines are shifts when the link variables are**: in any gauge system on the finitely
supported functions of configurations in an additive group `X`, whose link variable of `e` is the
shift by `ι (u δ_e)` for a homomorphism `ι` from the fluxes to `X`, the Wilson line of a path is
the shift by `ι` of `u` times its flow. For the theory without matter `ι` is the identity; with
matter it is the inclusion of the fluxes in the configurations of charges and fluxes. -/
theorem wilsonLine_eq_raise {X : Type*} [AddCommGroup X] {AL : E → Type*} {AM : V → Type*}
    [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
    (S : GaugeSystem Λ (charRep c) AL AM (Module.End 𝕜 (X →₀ 𝕜))) (ι : (E → F) →+ X)
    (hU : ∀ e, S.U e () () = raise (ι (Pi.single e u)))
    (hUrev : ∀ e, S.Urev e () () = lower (ι (Pi.single e u))) :
    ∀ {x y : V} (p : Λ.Path x y),
      S.wilsonLine p () () = raise (ι fun e ↦ p.flow e • u)
  | _, _, .nil x => Finsupp.lhom_ext fun l a ↦ by
    have h : (fun e ↦ (Lattice.Path.nil x : Λ.Path x x).flow e • u) = (0 : E → F) := by
      funext e
      simp [Lattice.Path.flow]
    rw [h, map_zero, GaugeSystem.wilsonLine_nil, Matrix.one_apply_eq, Module.End.one_apply,
      raise_single, add_zero]
  | _, _, .forward e p => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton]
    change S.U e () () * S.wilsonLine p () () = _
    rw [wilsonLine_eq_raise S ι hU hUrev p, hU, raise_mul_raise, ← map_add]
    congr 2
    funext e'
    by_cases h : e' = e
    · subst h
      simp [Lattice.Path.flow, add_smul, add_comm]
    · simp [Lattice.Path.flow, h]
  | _, _, .backward e p => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton]
    change S.Urev e () () * S.wilsonLine p () () = _
    rw [wilsonLine_eq_raise S ι hU hUrev p, hUrev, ← raise_neg, raise_mul_raise, ← map_neg,
      ← map_add]
    congr 2
    funext e'
    by_cases h : e' = e
    · subst h
      simp [Lattice.Path.flow, add_smul, add_comm]
    · simp [Lattice.Path.flow, h]

/-- **The Wilson line of a path shifts the fluxes by `u` times its flow.** -/
theorem wilsonLine_eq {x y : V} (p : Λ.Path x y) :
    (system χ u hc Λ).wilsonLine p () () = raise fun e ↦ p.flow e • u :=
  wilsonLine_eq_raise u Λ (system χ u hc Λ) (AddMonoidHom.id _) (linkEmb_raise χ u hc Λ)
    (linkEmb_lower χ u hc Λ) p

/-- **The Wilson loop of a closed path shifts the fluxes by `u` times its flow.** -/
theorem wilsonLoop_eq {x : V} (p : Λ.Path x x) :
    (system χ u hc Λ).wilsonLoop p = raise fun e ↦ p.flow e • u := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, wilsonLine_eq]

/-! ### The Hamiltonian -/

/-- The Kogut–Susskind couplings of the pure theory: the closed paths `plaq p` of the plaquette
terms with their couplings `β p`, and the electric energy `f e` of the flux on the link `e`. There
are no mass and no hopping terms. -/
def couplings {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) :
    (system χ u hc Λ).KogutSusskind P Empty where
  electric e := fluxOperator (f e)
  electric_mem e := fluxOperator_mem_invariants χ u hc (f e)
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Empty.elim
  hopCoupling := Empty.elim

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P]

/-- **The Kogut–Susskind Hamiltonian of the pure abelian theory in the flux basis**: the
Hamiltonian of the interaction `LGT.GaugeSystem.KogutSusskind.interaction` of the couplings. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) :
    Module.End 𝕜 ((E → F) →₀ 𝕜) :=
  (couplings χ u hc Λ plaq β f).interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant.** -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) (g : V → G) :
    Commute ((system χ u hc Λ).gauge g : Module.End 𝕜 ((E → F) →₀ 𝕜))
      (hamiltonian χ u hc Λ plaq β f) :=
  (couplings χ u hc Λ plaq β f).commute_gauge_hamiltonian g

/-- **The Hamiltonian in the flux basis**: the diagonal operator of the electric energy
`l ↦ Σ_e f_e(l_e)` plus, for every plaquette, its coupling times the shift of the fluxes by `u`
times the flow of its loop. -/
theorem hamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) :
    hamiltonian χ u hc Λ plaq β f =
      diagEnd (fun l ↦ ∑ e, f e (l e)) +
        ∑ p, β p • raise fun e ↦ (plaq p).2.flow e • u := by
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type,
    GaugeSystem.KogutSusskind.term, couplings, map_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Finset.sum_const_zero, zero_add, linkEmb_fluxOperator,
    wilsonLoop_eq]
  congr 1
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.sum_apply, diagEnd_single, ← Finsupp.single_finsetSum, Finset.sum_mul]

/-- **The closed paths of a family together with their reverses**: the plaquette terms of a
Hermitian Kogut–Susskind Hamiltonian, which lists both orientations of every loop. -/
def withReverse {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ P → Σ x : V, Λ.Path x x :=
  Sum.elim plaq fun p ↦ ⟨(plaq p).1, (plaq p).2.reverse⟩

/-- **The Hamiltonian with both orientations of every plaquette**: each plaquette contributes
its coupling times the shift by `u` times its flow plus the opposite shift. -/
theorem hamiltonian_withReverse (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) :
    hamiltonian χ u hc Λ (withReverse Λ plaq) (Sum.elim β β) f =
      diagEnd (fun l ↦ ∑ e, f e (l e)) +
        ∑ p, β p • (raise (fun e ↦ (plaq p).2.flow e • u) +
          lower fun e ↦ (plaq p).2.flow e • u) := by
  rw [hamiltonian_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [withReverse, Sum.elim_inl, Sum.elim_inr, Lattice.Path.flow_reverse, smul_add,
    ← raise_neg]
  congr 3
  funext e
  simp [neg_smul]

end PureFlux

end LGT

end
