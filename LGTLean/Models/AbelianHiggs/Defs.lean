/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaugeAction
import LGTLean.Models.PureFlux.Defs
import LGTLean.Realization.ScalarMatter
import Mathlib.Analysis.Complex.Circle

/-!
# The abelian Higgs model on a lattice

On an arbitrary finite lattice every vertex carries a charge and every link a flux, both in an
additive group `F`: `ℤ` for `U(1)`, the integers modulo `N` for `ℤ_N`. The matter is a scalar
field of frozen radius (`LGT.AbelianFlux.scalarMatter`), whose charge is unbounded. The gauge
system is the tensor-product system `LGT.GaugeSystem.tensor`, transported to the finitely
supported functions of the configurations `(Q, l)`, as for the pure theory in
`LGTLean/Models/PureFlux/Defs.lean`.

On these wave functions the Wilson loop of a closed path shifts the fluxes by `u` times its flow,
the hopping term `φ†(x) U(p) φ(y)` of a path from `x` to `y` moves one unit of charge from `y` to
`x` and shifts the fluxes by `u` times the flow of `p`, and the electric and charge energies are
diagonal (`LGT.AbelianHiggs.hamiltonian_eq`). A gauge transformation `k` multiplies `|Q, l⟩` by
`Π_v χ_{Q_v - (div l)_v}(k_v)`, so `div l - Q` is the static charge of the configuration
(`LGT.AbelianHiggs.gauge_single`).

Source: González-Cuadra, Zohar and Cirac, arXiv:1702.05492v3: the Hamiltonian
`eq:my_Hamiltonian`, the Gauss law `eq:gauss_law` and the static charges `eq:eigen_G`. The link
variable `U†` of the source raises the electric field and is the link variable `U` of the library.

## Main definitions

* `LGT.AbelianHiggs.system` — the gauge system.
* `LGT.AbelianHiggs.couplings`, `LGT.AbelianHiggs.hamiltonian` — the Kogut–Susskind couplings and
  the Hamiltonian.
* `LGT.AbelianHiggs.staticCharge` — `div l - Q`.
* `LGT.AbelianHiggs.hamiltonianU1` — the Hamiltonian of the source.

## Main results

* `LGT.AbelianHiggs.hopping_eq`, `LGT.AbelianHiggs.wilsonLoop_eq` — the terms as shifts.
* `LGT.AbelianHiggs.hamiltonian_eq`, `LGT.AbelianHiggs.hamiltonianU1_eq` — the Hamiltonian as a
  diagonal operator plus shifts.
* `LGT.AbelianHiggs.gauge_single` — the gauge transformations.
* `LGT.AbelianHiggs.commute_gauge_hamiltonian` — gauge invariance.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace AbelianHiggs

open AbelianFlux

variable (𝕜 : Type*) [CommRing 𝕜] (F V E : Type*) [Finite V] [Finite E]

/-- **The state space as functions of the configurations**: the product basis state of the charges
`Q` and the fluxes `l` goes to `|Q, l⟩`. -/
def configEquiv :
    ((⨂[𝕜] _ : V, (F →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (F →₀ 𝕜))) ≃ₗ[𝕜] (((V → F) × (E → F)) →₀ 𝕜) :=
  (tensorBasisBasis 𝕜 (fun _ : V ↦ F) (fun _ : E ↦ F)).repr

variable {𝕜 F V E}

@[simp]
theorem configEquiv_tensorBasis (Q : V → F) (l : E → F) :
    configEquiv 𝕜 F V E (tensorBasis 𝕜 Q l) = Finsupp.single (Q, l) 1 := by
  rw [configEquiv, ← tensorBasisBasis_apply (Q, l), Module.Basis.repr_self]

theorem configEquiv_symm_single (p : (V → F) × (E → F)) :
    (configEquiv 𝕜 F V E).symm (Finsupp.single p 1) = tensorBasis 𝕜 p.1 p.2 := by
  rw [LinearEquiv.symm_apply_eq, configEquiv_tensorBasis]

variable {G : Type*} [Group G] [AddCommGroup F] (χ : Multiplicative F →* G →* 𝕜ˣ)
  (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E)

/-- **The gauge system of the abelian Higgs model**: the links `LGT.AbelianFlux.gaugeLink` in the
flux basis and the scalar matter `LGT.AbelianFlux.scalarMatter` in the charge basis, on the finitely
supported functions of the configurations. -/
def system : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (F →₀ 𝕜)) (Module.End 𝕜 (((V → F) × (E → F)) →₀ 𝕜)) :=
  (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ F →₀ 𝕜) Λ
    (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ scalarMatter χ u hc)).map
      ((configEquiv 𝕜 F V E).conjAlgEquiv 𝕜).toAlgHom

/-! ### Operators of one link and of one vertex -/

theorem linkEmb_single (e : E) (K : Module.End 𝕜 (F →₀ 𝕜)) (Q : V → F) (l : E → F) (y : F)
    (a : 𝕜) (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (system χ u hc Λ).linkEmb e K (Finsupp.single (Q, l) 1) =
      Finsupp.single (Q, Function.update l e y) a := by
  change configEquiv 𝕜 F V E (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ F →₀ 𝕜)
    Λ (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ scalarMatter χ u hc) |>.linkEmb e K
      ((configEquiv 𝕜 F V E).symm (Finsupp.single (Q, l) 1))) = _
  rw [configEquiv_symm_single, GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F)
    (XM := fun _ ↦ F) _ _ _ e K _ l y a hK, map_smul, configEquiv_tensorBasis,
    Finsupp.smul_single_one]

theorem matterEmb_single (v : V) (K : Module.End 𝕜 (F →₀ 𝕜)) (Q : V → F) (l : E → F) (y : F)
    (a : 𝕜) (hK : K (Finsupp.single (Q v) 1) = Finsupp.single y a) :
    (system χ u hc Λ).matterEmb v K (Finsupp.single (Q, l) 1) =
      Finsupp.single (Function.update Q v y, l) a := by
  change configEquiv 𝕜 F V E (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ F →₀ 𝕜)
    Λ (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ scalarMatter χ u hc) |>.matterEmb v K
      ((configEquiv 𝕜 F V E).symm (Finsupp.single (Q, l) 1))) = _
  rw [configEquiv_symm_single, GaugeSystem.tensor_matterEmb_tensorBasis (XL := fun _ ↦ F)
    (XM := fun _ ↦ F) _ _ _ v K Q _ y a hK, map_smul, configEquiv_tensorBasis,
    Finsupp.smul_single_one]

omit [Finite V] [Finite E] [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
/-- Operators on the wave functions agree when they agree on the basis states. -/
theorem ext_config {S T : Module.End 𝕜 (((V → F) × (E → F)) →₀ 𝕜)}
    (h : ∀ Q l, S (Finsupp.single (Q, l) 1) = T (Finsupp.single (Q, l) 1)) : S = T :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (h p.1 p.2)

/-- **An electric term is diagonal**: the function `f` of the flux of `e`. -/
theorem linkEmb_fluxOperator (e : E) (f : F → 𝕜) :
    (system χ u hc Λ).linkEmb e (fluxOperator f) = diagEnd fun p ↦ f (p.2 e) :=
  ext_config fun Q l ↦ by
    rw [linkEmb_single χ u hc Λ e _ Q l (l e) (f (l e))
      (by simp only [fluxOperator, diagEnd_single, mul_one]), Function.update_eq_self,
      diagEnd_single, mul_one]

/-- **A charge term is diagonal**: the function `f` of the charge of `v`. -/
theorem matterEmb_fluxOperator (v : V) (f : F → 𝕜) :
    (system χ u hc Λ).matterEmb v (fluxOperator f) = diagEnd fun p ↦ f (p.1 v) :=
  ext_config fun Q l ↦ by
    rw [matterEmb_single χ u hc Λ v _ Q l (Q v) (f (Q v))
      (by simp only [fluxOperator, diagEnd_single, mul_one]), Function.update_eq_self,
      diagEnd_single, mul_one]

theorem update_eq_add_single {ι : Type*} [DecidableEq ι] (a : ι → F) (i : ι) (w : F) :
    Function.update a i (a i + w) = a + Pi.single i w := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem linkEmb_raise (e : E) (w : F) :
    (system χ u hc Λ).linkEmb e (raise w) = raise (0, Pi.single e w) :=
  ext_config fun Q l ↦ by
    rw [linkEmb_single χ u hc Λ e _ Q l (l e + w) 1 (raise_single _ _ _), update_eq_add_single,
      raise_single, Prod.mk_add_mk, add_zero]

theorem matterEmb_raise (v : V) (w : F) :
    (system χ u hc Λ).matterEmb v (raise w) = raise (Pi.single v w, 0) :=
  ext_config fun Q l ↦ by
    rw [matterEmb_single χ u hc Λ v _ Q l (Q v + w) 1 (raise_single _ _ _), update_eq_add_single,
      raise_single, Prod.mk_add_mk, add_zero]

theorem linkEmb_lower (e : E) (w : F) :
    (system χ u hc Λ).linkEmb e (lower w) = lower (0, Pi.single e w) := by
  rw [← AbelianFlux.raise_neg, linkEmb_raise, ← AbelianFlux.raise_neg, Prod.neg_mk, neg_zero,
    Pi.single_neg]

theorem matterEmb_lower (v : V) (w : F) :
    (system χ u hc Λ).matterEmb v (lower w) = lower (Pi.single v w, 0) := by
  rw [← AbelianFlux.raise_neg, matterEmb_raise, ← AbelianFlux.raise_neg, Prod.neg_mk, neg_zero,
    Pi.single_neg]

/-! ### Wilson lines and hopping terms -/

/-- **The Wilson line of a path shifts the fluxes by `u` times its flow.** -/
theorem wilsonLine_eq {x y : V} (p : Λ.Path x y) :
    (system χ u hc Λ).wilsonLine p () () = raise (0, fun e ↦ p.flow e • u) :=
  PureFlux.wilsonLine_eq_raise u Λ (system χ u hc Λ) (AddMonoidHom.inr (V → F) (E → F))
    (fun e ↦ linkEmb_raise χ u hc Λ e u) (fun e ↦ linkEmb_lower χ u hc Λ e u) p

/-- **The Wilson loop of a closed path shifts the fluxes by `u` times its flow.** -/
theorem wilsonLoop_eq {x : V} (p : Λ.Path x x) :
    (system χ u hc Λ).wilsonLoop p = raise (0, fun e ↦ p.flow e • u) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, wilsonLine_eq]

/-- **The hopping term `φ†(x) U(p) φ(y)`** moves the charge `u` from `y` to `x` and shifts the
fluxes by `u` times the flow of `p`. Source: arXiv:1702.05492v3, `eq:my_Hamiltonian`. -/
theorem hopping_eq {x y : V} (p : Λ.Path x y) :
    (system χ u hc Λ).hopping p =
      raise (Pi.single x u - Pi.single y u, fun e ↦ p.flow e • u) := by
  have h : (system χ u hc Λ).hopping p = (system χ u hc Λ).matterEmb x (raise u) *
      ((system χ u hc Λ).wilsonLine p () () * (system χ u hc Λ).matterEmb y (lower u)) := by
    simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Finset.sum_singleton]
    rfl
  rw [h, wilsonLine_eq, matterEmb_raise, matterEmb_lower, ← AbelianFlux.raise_neg,
    PureFlux.raise_mul_raise, PureFlux.raise_mul_raise]
  congr 1
  ext v
  · simp [sub_eq_add_neg, add_comm]
  · simp

/-! ### Static charges and gauge transformations -/

section Gauge

variable [Fintype E]

omit [Finite V] [DecidableEq E] in
/-- **The static charges** `div l - Q` of a configuration: the eigenvalues of the generators of the
gauge transformations. Source: arXiv:1702.05492v3, `eq:gauss_law` and `eq:eigen_G`. -/
def staticCharge (p : (V → F) × (E → F)) : V → F :=
  Λ.divergence p.2 - p.1

variable [Fintype V]

/-- **A gauge transformation multiplies `|Q, l⟩` by the phases of minus its static charges.** -/
theorem gauge_single (k : V → G) (p : (V → F) × (E → F)) :
    ((system χ u hc Λ).gauge k : Module.End 𝕜 (((V → F) × (E → F)) →₀ 𝕜)) (Finsupp.single p 1) =
      Finsupp.single p
        ((∏ v, χ (Multiplicative.ofAdd (-staticCharge Λ p v)) (k v) : 𝕜ˣ) : 𝕜) := by
  obtain ⟨Q, l⟩ := p
  have hT : (GaugeSystem.tensor (ML := fun _ : E ↦ F →₀ 𝕜) (MM := fun _ : V ↦ F →₀ 𝕜) Λ
      (fun _ ↦ gaugeLink χ u hc) (fun _ ↦ scalarMatter χ u hc) |>.gauge k : Module.End 𝕜 _)
        (tensorBasis 𝕜 Q l) =
      ((∏ v, χ (Multiplicative.ofAdd (-staticCharge Λ (Q, l) v)) (k v) : 𝕜ˣ) : 𝕜) •
        tensorBasis 𝕜 Q l := by
    unfold tensorBasis basisVec
    erw [GaugeSystem.tensor_gauge_tprod]
    have hm : ∀ v, ((scalarMatter χ u hc).charge (k v) : Module.End 𝕜 (F →₀ 𝕜))
        (Finsupp.single (Q v) 1) =
        ((χ (Multiplicative.ofAdd (Q v)) (k v) : 𝕜ˣ) : 𝕜) • Finsupp.single (Q v) 1 := by
      intro v
      simp [scalarMatter, diagEnd_single, fluxChar, Finsupp.smul_single]
    have hl : ∀ e, ((gaugeLink χ u hc).leftRight (k (Λ.src e), k (Λ.dst e)) :
          Module.End 𝕜 (F →₀ 𝕜)) (Finsupp.single (l e) 1) =
        (((χ (Multiplicative.ofAdd (l e)) (k (Λ.src e)))⁻¹ *
            χ (Multiplicative.ofAdd (l e)) (k (Λ.dst e)) : 𝕜ˣ) : 𝕜) •
          Finsupp.single (l e) 1 := by
      intro e
      rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
      change diagEnd (fluxChar χ (k (Λ.src e))⁻¹)
        (diagEnd (fluxChar χ (k (Λ.dst e))) (Finsupp.single (l e) 1)) = _
      simp [diagEnd_single, fluxChar, Finsupp.smul_single, mul_comm]
    have hprod : ∏ v, χ (Multiplicative.ofAdd (-staticCharge Λ (Q, l) v)) (k v) =
        (∏ v, χ (Multiplicative.ofAdd (Q v)) (k v)) *
          ∏ e, ((χ (Multiplicative.ofAdd (l e)) (k (Λ.src e)))⁻¹ *
            χ (Multiplicative.ofAdd (l e)) (k (Λ.dst e))) := by
      rw [← FluxMatter.prod_pairing_neg_divergence, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← FluxMatter.pairing_add, staticCharge, Pi.sub_apply, neg_sub, sub_eq_add_neg]
    simp only [hm, hl, MultilinearMap.map_smul_univ, RingHom.id_apply, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    rw [hprod, Units.val_mul, Units.coe_prod, Units.coe_prod, mul_comm]
  rw [system, GaugeSystem.coe_map_gauge]
  change configEquiv 𝕜 F V E ((GaugeSystem.tensor (ML := fun _ : E ↦ F →₀ 𝕜)
    (MM := fun _ : V ↦ F →₀ 𝕜) Λ (fun _ ↦ gaugeLink χ u hc)
      (fun _ ↦ scalarMatter χ u hc) |>.gauge k : Module.End 𝕜 _)
        ((configEquiv 𝕜 F V E).symm (Finsupp.single (Q, l) 1))) = _
  rw [configEquiv_symm_single, hT, map_smul, configEquiv_tensorBasis, Finsupp.smul_single_one]

end Gauge

/-! ### The Hamiltonian -/

/-- The Kogut–Susskind couplings: the closed paths `plaq p` with their couplings `β p`, the electric
energy `f e` of the flux on the link `e`, the energy `m v` of the charge at the vertex `v`, and the
hopping amplitudes `t e` along the link `e` and `t' e` against it. -/
def couplings {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → F → 𝕜) (t t' : E → 𝕜) :
    (system χ u hc Λ).KogutSusskind P (E ⊕ E) where
  electric e := fluxOperator (f e)
  electric_mem e := fluxOperator_mem_invariants χ u hc (f e)
  mass v := fluxOperator (m v)
  mass_mem v := fluxOperator_mem_invariants_scalarMatter χ u hc (m v)
  plaquette := plaq
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t t'

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P]

/-- The Hamiltonian of the model. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) (m : V → F → 𝕜)
    (t t' : E → 𝕜) : Module.End 𝕜 (((V → F) × (E → F)) →₀ 𝕜) :=
  (couplings χ u hc Λ plaq β f m t t').interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant.** Source: arXiv:1702.05492v3, `eq:commutator_H_G`. -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) (m : V → F → 𝕜) (t t' : E → 𝕜) (g : V → G) :
    Commute ((system χ u hc Λ).gauge g : Module.End 𝕜 (((V → F) × (E → F)) →₀ 𝕜))
      (hamiltonian χ u hc Λ plaq β f m t t') :=
  (couplings χ u hc Λ plaq β f m t t').commute_gauge_hamiltonian g

omit [Finite V] [Finite E] [Fintype V] [Fintype E] in
/-- **The change of the configuration by the hopping term of the link `e`**: the charge `u` moves
from the target of `e` to its source and the flux on `e` rises by `u`. -/
def hopShift (e : E) : (V → F) × (E → F) :=
  (Pi.single (Λ.src e) u - Pi.single (Λ.dst e) u, Pi.single e u)

/-- **The Hamiltonian on the configurations**: the diagonal operator of the charge and electric
energies, the shifts of the plaquettes and the shifts of the hopping terms. -/
theorem hamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → F → 𝕜) (t t' : E → 𝕜) :
    hamiltonian χ u hc Λ plaq β f m t t' =
      diagEnd (fun p ↦ ∑ v, m v (p.1 v) + ∑ e, f e (p.2 e)) +
        (∑ p, β p • raise (0, fun e ↦ (plaq p).2.flow e • u) +
          ∑ e, (t e • raise (hopShift u Λ e) + t' e • lower (hopShift u Λ e))) := by
  have h1 : ∀ e, (system χ u hc Λ).hopping
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) = raise (hopShift u Λ e) := by
    intro e
    rw [hopping_eq]
    congr 2
    funext e'
    by_cases h : e' = e
    · subst h
      simp [Lattice.Path.flow]
    · simp [Lattice.Path.flow, h]
  have h2 : ∀ e, (system χ u hc Λ).hopping
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) = lower (hopShift u Λ e) := by
    intro e
    rw [hopping_eq, ← AbelianFlux.raise_neg, hopShift, Prod.neg_mk, neg_sub]
    congr 2
    funext e'
    by_cases h : e' = e
    · subst h
      simp [Lattice.Path.flow]
    · simp [Lattice.Path.flow, h]
  have h3 : diagEnd (𝕜 := 𝕜) (fun p : (V → F) × (E → F) ↦ ∑ v, m v (p.1 v) + ∑ e, f e (p.2 e)) =
      ∑ e, diagEnd (fun p ↦ f e (p.2 e)) + ∑ v, diagEnd fun p ↦ m v (p.1 v) :=
    ext_config fun Q l ↦ by
      simp only [LinearMap.add_apply, LinearMap.sum_apply, diagEnd_single, mul_one,
        ← Finsupp.single_finsetSum, ← Finsupp.single_add, add_comm]
  rw [h3]
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term,
    couplings, Sum.elim_inl, Sum.elim_inr, linkEmb_fluxOperator, matterEmb_fluxOperator,
    wilsonLoop_eq, h1, h2, Finset.sum_add_distrib, add_assoc]

/-! ### The Hamiltonian of the source -/

/-- **The abelian Higgs Hamiltonian** of arXiv:1702.05492v3, `eq:my_Hamiltonian`: for integer
charges and fluxes,
`H = (1/2R²) Σ_v Q_v² - (R²/2) Σ_e (φ†(src e) U_e φ(dst e) + h.c.) + (g²/2) Σ_e E_e²
  - (1/2g²) Σ_p (U_p + h.c.)`, with the link variable `U` of the library, which raises the flux, in
place of `U†` of the source. -/
abbrev hamiltonianU1 (plaq : P → Σ x : V, Λ.Path x x) (R g : ℝ) :
    Module.End ℂ (((V → ℤ) × (E → ℤ)) →₀ ℂ) :=
  hamiltonian (integerPairing Circle.toUnits) 1 (integerPairing_one Circle.toUnits) Λ
    (PureFlux.withReverse Λ plaq)
    (Sum.elim (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
    (fun _ a ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (a : ℂ) ^ 2)
    (fun _ a ↦ (((R ^ 2)⁻¹ / 2 : ℝ) : ℂ) * (a : ℂ) ^ 2)
    (fun _ ↦ ((-(R ^ 2 / 2) : ℝ) : ℂ)) (fun _ ↦ ((-(R ^ 2 / 2) : ℝ) : ℂ))

/-- **The abelian Higgs Hamiltonian on the configurations.** -/
theorem hamiltonianU1_eq (plaq : P → Σ x : V, Λ.Path x x) (R g : ℝ) :
    hamiltonianU1 Λ plaq R g =
      diagEnd (fun p ↦ (((R ^ 2)⁻¹ / 2 * ∑ v, (p.1 v : ℝ) ^ 2 +
          g ^ 2 / 2 * ∑ e, (p.2 e : ℝ) ^ 2 : ℝ) : ℂ)) +
        (∑ p, ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) •
            (raise (0, (plaq p).2.flow) + lower (0, (plaq p).2.flow)) +
          ∑ e, ((-(R ^ 2 / 2) : ℝ) : ℂ) • (raise (hopShift 1 Λ e) + lower (hopShift 1 Λ e))) := by
  rw [hamiltonianU1, hamiltonian_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    funext p
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
  · simp only [Sum.elim_inl, Sum.elim_inr, PureFlux.withReverse, Lattice.Path.flow_reverse,
      smul_eq_mul, mul_one, smul_add, ← AbelianFlux.raise_neg, Prod.neg_mk, neg_zero]

end AbelianHiggs

end LGT

end
