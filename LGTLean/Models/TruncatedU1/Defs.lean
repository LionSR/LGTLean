/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Models.FluxMatter.GaussCharge
import LGTLean.Net.CommutingCharges
import LGTLean.Realization.ConfigurationMatrix
import LGTLean.Realization.FluxLink
import LGTLean.Realization.GroupElementMatrixAdjoint
import LGTLean.Realization.HardCoreFermion
import LGTLean.Reduction.OneComponentNorms
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Truncated `U(1)` and quantum link models with one fermionic mode at every vertex

The gauge system of a finite lattice with, on every link, a finite-dimensional state space with an
integer flux and a link variable that raises it (`LGT.FluxLink`), and one mode of matter with a
static background charge `s_v` at every vertex, written on the matrices of the configurations. It
contains the lattice theory of `U(1)` truncated to finitely many fluxes and the quantum link
models. The generator of the gauge transformations at the vertex `v` is
```
Q_v = n_v - s_v - (Σ_{e out of v} E_e - Σ_{e into v} E_e) ,
```
that is, `n_v` minus the Gauss charge `LGT.FluxMatter.gaussCharge`: it is the diagonal matrix of
an integer function of the configuration, and the gauge transformation by `g` at `v` multiplies a
configuration by `c(g)^{Q_v}`, for `c : U(1) → ℂˣ` the inclusion. The group enters only through
the character `c`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573 (truncation); Zohar and Cirac,
arXiv:1905.00652v2, `Gdef`, `GaussG`, lines 119–148 and 299–326 (Gauss law); arXiv:2007.00668,
lines 155–165 (the quantum link model with spin `1/2` and its generators `G_j`).

## Main definitions

* `LGT.TruncatedU1.system` — the gauge system.
* `LGT.TruncatedU1.gaussValue` — the integer `Q_v` of a configuration.
* `LGT.TruncatedU1.gaussOp` — the generator `Q_v`.

## Main results

* `LGT.TruncatedU1.gaussOp_eq_diagonal`, `LGT.TruncatedU1.isGaussLaw_gaussOp`.
* `LGT.TruncatedU1.coe_gauge_eq_diagonal` — `Θ_g = Π_v c(g_v)^{Q_v}`.
* `LGT.TruncatedU1.abs_gaussValue_sub_le` — the values of `Q_v` differ by at most `2 g f + 1` if
  `g` links end at `v` and the fluxes are bounded by `f`; `LGT.TruncatedU1.norm_gaussOp_le`.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace TruncatedU1

open GaugeSystem HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  (F : ∀ e, FluxLink ℂ (X e)) (s : V → ℤ)

/-- **The gauge system** of links with integer flux and one mode of matter with static background
charge `s_v` at every vertex, on the matrices of the configurations. -/
abbrev system :
    GaugeSystem Λ (AbelianFlux.charRep c) (fun e ↦ Module.End ℂ (X e →₀ ℂ))
      (fun _ ↦ Module.End ℂ (Bool →₀ ℂ))
      (Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) :=
  configurationSystem (XM := fun _ : V ↦ Bool) Λ (fun e ↦ (F e).gaugeLink c)
    fun v ↦ HardCoreBoson.matter c (s v)

/-- **The value of the generator of the gauge transformations at `v`** on a configuration, the
charge of the matter minus the divergence of the flux. -/
def gaussValue (v : V) (q : (∀ e, X e) × (V → Bool)) : ℤ :=
  chargeOf (s v) (q.2 v) - Λ.divergence (fun e ↦ (F e).flux (q.1 e)) v

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The value of the generator is the occupation minus the Gauss charge, so that the Gauss law
`Q_v = 0` says that the Gauss charge is the occupation. Source: arXiv:1905.00652v2, `GaussG`. -/
theorem gaussValue_eq (v : V) (q : (∀ e, X e) × (V → Bool)) :
    gaussValue Λ F s v q =
      (if q.2 v then 1 else 0) - FluxMatter.gaussCharge Λ s (fun e ↦ (F e).flux (q.1 e)) v := by
  rw [gaussValue, chargeOf, FluxMatter.gaussCharge]
  ring

/-- **The generator of the gauge transformations at `v`**,
`Q_v = n_v - s_v - Σ_{e out} E_e + Σ_{e in} E_e`. -/
def gaussOp : V → Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ :=
  (system c Λ F s).vertexCharge (fun v ↦ diagEnd fun o ↦ (chargeOf (s v) o : ℂ))
    (fun e ↦ diagEnd fun x ↦ (-(F e).flux x : ℂ)) fun e ↦ diagEnd fun x ↦ ((F e).flux x : ℂ)

/-- The generator is the diagonal matrix of an integer function of the configuration. -/
theorem gaussOp_eq_diagonal (v : V) :
    gaussOp c Λ F s v = diagonal fun q ↦ (gaussValue Λ F s v q : ℂ) := by
  rw [gaussOp, vertexCharge, configurationSystem_matterEmb_diagEnd]
  simp only [configurationSystem_linkEmb_diagEnd]
  ext q q'
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  by_cases h : q = q'
  · subst h
    simp only [diagonal_apply_eq, gaussValue, Lattice.divergence, sum_filter]
    push_cast
    simp only [sum_ite, sum_const_zero, add_zero, sum_neg_distrib]
    ring
  · simp [diagonal_apply_ne _ h]

/-- **The generators are Gauss laws localized at the vertices**, for the fermionic parity as string
element. -/
theorem isGaussLaw_gaussOp : (system c Λ F s).IsGaussLaw (fun _ ↦ parity ℂ) (gaussOp c Λ F s) :=
  isGaussLaw_vertexCharge
    (fun e ↦ by
      change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
      rw [diagEnd_mul, diagEnd_mul, mul_comm])
    fun v ↦ by
      change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
      rw [diagEnd_mul, diagEnd_mul, mul_comm]

theorem isSelfAdjoint_gaussOp (v : V) : IsSelfAdjoint (gaussOp c Λ F s v) := by
  rw [gaussOp_eq_diagonal, IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext q
  simp

/-- The spectrum of the generator consists of its values on the configurations. -/
theorem exists_gaussValue_of_mem_spectrum {v : V} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (gaussOp c Λ F s v)) : ∃ q, (gaussValue Λ F s v q : ℝ) = μ := by
  rw [← spectrum.algebraMap_mem_iff ℂ, gaussOp_eq_diagonal, spectrum_diagonal] at hμ
  obtain ⟨q, hq⟩ := hμ
  exact ⟨q, Complex.ofReal_injective (by simpa using hq)⟩

theorem hasIntegerSpectrum_gaussOp (v : V) : HasIntegerSpectrum (gaussOp c Λ F s v) := fun _ hμ ↦
  let ⟨_, hq⟩ := exists_gaussValue_of_mem_spectrum c Λ F s hμ
  ⟨_, hq⟩

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The divergence at a vertex is at most `g f` if at most `g` links end there and the fluxes are
bounded by `f`. -/
theorem abs_divergence_flux_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ}
    (hf : ∀ e x, |(F e).flux x| ≤ f) {g : ℕ} {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g)
    (q : ∀ e, X e) : |Λ.divergence (fun e ↦ (F e).flux (q e)) v| ≤ g * f := by
  have h1 : Λ.divergence (fun e ↦ (F e).flux (q e)) v = ∑ e with v ∈ Λ.linkEnds e,
      ((if Λ.src e = v then (F e).flux (q e) else 0) -
        if Λ.dst e = v then (F e).flux (q e) else 0) := by
    rw [Lattice.divergence, ← sum_sub_distrib]
    refine (sum_filter_of_ne fun e _ h ↦ ?_).symm
    rw [Λ.mem_linkEnds]
    by_contra hne
    push Not at hne
    exact h (by rw [ite_eq_right hne.1.symm, ite_eq_right hne.2.symm, sub_self])
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (f : ℤ) fun e _ ↦ ?_).trans ?_)
  · have h2 := hf e (q e)
    have h3 := abs_nonneg ((F e).flux (q e))
    by_cases hs : Λ.src e = v
    · rw [ite_eq_left hs, ite_eq_right fun hd ↦ hloop e (hs.trans hd.symm), sub_zero]
      exact h2
    · rw [ite_eq_right hs, zero_sub, abs_neg]
      split_ifs
      · exact h2
      · rw [abs_zero]
        exact h3.trans h2
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (Nat.cast_nonneg f)

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- **The values of the generator at a vertex differ by at most `2 g f + 1`** if at most `g` links
end there and the fluxes are bounded by `f`. -/
theorem abs_gaussValue_sub_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ}
    (hf : ∀ e x, |(F e).flux x| ≤ f) {g : ℕ} {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g)
    (q q' : (∀ e, X e) × (V → Bool)) :
    |gaussValue Λ F s v q - gaussValue Λ F s v q'| ≤ 2 * g * f + 1 := by
  have h1 := abs_le.mp (abs_divergence_flux_le Λ F hloop hf hg q.1)
  have h2 := abs_le.mp (abs_divergence_flux_le Λ F hloop hf hg q'.1)
  have h3 : |chargeOf (s v) (q.2 v) - chargeOf (s v) (q'.2 v)| ≤ 1 := by
    have h : chargeOf (s v) (q.2 v) - chargeOf (s v) (q'.2 v) =
        (if q.2 v then 1 else 0) - if q'.2 v then 1 else 0 := by
      rw [chargeOf, chargeOf]
      ring
    rw [h]
    split_ifs <;> simp
  have h4 := abs_le.mp h3
  rw [gaussValue, gaussValue, abs_le]
  constructor <;> linarith

/-- **The norm of the generator** is at most `g f + |s_v| + 1` if at most `g` links end at `v` and
the fluxes are bounded by `f`. -/
theorem norm_gaussOp_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ}
    (hf : ∀ e x, |(F e).flux x| ≤ f) {g : ℕ} {v : V} (hg : #{e | v ∈ Λ.linkEnds e} ≤ g) :
    ‖gaussOp c Λ F s v‖ ≤ g * f + |(s v : ℝ)| + 1 := by
  rw [gaussOp_eq_diagonal, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
  have h1 := abs_le.mp (abs_divergence_flux_le Λ F hloop hf hg q.1)
  have h2 := abs_le.mp (le_refl |s v|)
  have h3 : |gaussValue Λ F s v q| ≤ g * f + |s v| + 1 := by
    rw [gaussValue, chargeOf, abs_le]
    constructor <;> split_ifs <;> linarith
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast h3

omit [DecidableEq E] in
private theorem prod_zpow_divergence {H : Type*} [CommGroup H] (a : V → H) (l : E → ℤ) :
    ∏ v, a v ^ Λ.divergence l v = ∏ e, a (Λ.src e) ^ l e * (a (Λ.dst e) ^ l e)⁻¹ := by
  have h : ∀ f : E → V, ∏ v, a v ^ (∑ e, if f e = v then l e else 0) = ∏ e, a (f e) ^ l e :=
    fun f ↦ by
      have h1 : ∀ (b : H) (r : E → ℤ), b ^ (∑ e, r e) = ∏ e, b ^ r e := fun b r ↦
        map_prod (zpowersHom H b) (fun e ↦ Multiplicative.ofAdd (r e)) univ
      simp only [h1]
      rw [prod_comm]
      exact prod_congr rfl fun e _ ↦ by
        rw [prod_eq_single (f e) (fun v _ hv ↦ by rw [ite_eq_right hv.symm, zpow_zero])
          (fun h ↦ absurd (mem_univ _) h), ite_eq_left rfl]
  simp only [Lattice.divergence, _root_.zpow_sub, prod_mul_distrib, prod_inv_distrib, h]

private theorem noncommProd_eq_diagonal {ι C : Type*} [Fintype C] [DecidableEq C]
    (φ : ι → C → ℂ) (t : Finset ι) {a : ι → Matrix C C ℂ} (ha : ∀ i, a i = diagonal (φ i))
    (comm : (t : Set ι).Pairwise fun i j ↦ Commute (a i) (a j)) :
    t.noncommProd a comm = diagonal fun q ↦ ∏ i ∈ t, φ i q := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, ih, ha, diagonal_mul_diagonal]
    congr 1
    funext q
    rw [prod_insert hi]

/-- **A gauge transformation multiplies a configuration by the phases of its charges**,
`Θ_g = Π_v c(g_v)^{Q_v}`: `Q_v` generates the gauge transformations at `v`. Source:
arXiv:1409.3085v2, `gaugetr`, lines 356–358. -/
theorem coe_gauge_eq_diagonal (k : V → G) :
    ((system c Λ F s).gauge k : Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ) =
      diagonal fun q ↦ ∏ v, ((c (k v) ^ gaussValue Λ F s v q : ℂˣ) : ℂ) := by
  have hl : (system c Λ F s).gaugeLinks k = diagonal fun q ↦
      ((∏ e, (c (k (Λ.src e)) ^ (-(F e).flux (q.1 e)) *
        c (k (Λ.dst e)) ^ (F e).flux (q.1 e)) : ℂˣ) : ℂ) := by
    refine (noncommProd_eq_diagonal (a := fun e ↦ (system c Λ F s).linkEmb e
      (FluxLink.phase c (fun x ↦ -(F e).flux x) (k (Λ.src e)) *
        FluxLink.phase c (F e).flux (k (Λ.dst e))))
      (fun e q ↦ ((c (k (Λ.src e)) ^ (-(F e).flux (q.1 e)) *
        c (k (Λ.dst e)) ^ (F e).flux (q.1 e) : ℂˣ) : ℂ)) univ (fun e ↦ ?_)
      fun _ _ _ _ h ↦ (system c Λ F s).link_commute h _ _).trans ?_
    · rw [FluxLink.coe_phase, FluxLink.coe_phase, diagEnd_mul,
        configurationSystem_linkEmb_diagEnd]
      simp only [Pi.mul_apply, Units.val_mul]
    · simp only [Units.coe_prod]
  have hm : (system c Λ F s).gaugeMatter k = diagonal fun q ↦
      ((∏ v, c (k v) ^ chargeOf (s v) (q.2 v) : ℂˣ) : ℂ) := by
    refine (noncommProd_eq_diagonal (a := fun v ↦ (system c Λ F s).matterEmb v
      (diagEnd (chargeChar c (s v) (k v))))
      (fun v q ↦ ((c (k v) ^ chargeOf (s v) (q.2 v) : ℂˣ) : ℂ)) univ (fun v ↦ ?_)
      fun _ _ _ _ h ↦ (system c Λ F s).matter_commute h _ _).trans ?_
    · rw [configurationSystem_matterEmb_diagEnd]
      rfl
    · simp only [Units.coe_prod]
  rw [coe_gauge, hl, hm, diagonal_mul_diagonal]
  congr 1
  funext q
  rw [← Units.coe_prod, ← Units.val_mul]
  congr 1
  simp only [gaussValue, _root_.zpow_sub, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [prod_inv_distrib, prod_zpow_divergence, ← prod_mul_distrib, ← prod_inv_distrib]
  exact prod_congr rfl fun e _ ↦ by rw [mul_inv, inv_inv, _root_.zpow_neg]

end TruncatedU1

end LGT
