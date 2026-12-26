/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDouble
import LGTLean.Net.NearlyOrthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The gauge theory of a finite group with projections as energies

Let `G` be a finite group with `q` elements, on a graph with plaquettes `p`, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`,

with `P_e = q⁻¹ Σ_g Θ_g` the projection of the link `e` on zero flux, and `Q_p` the projection on
trivial holonomy (`LGT.GroupElement.flatProjector`).

* `LGT.GroupElement.projectionCouplings`, `LGT.GroupElement.projectionHamiltonian` — up to the
  constant `b |P|` this is the Kogut–Susskind Hamiltonian with the regular representation in the
  magnetic term.
* `LGT.GroupElement.linkAverage`, `LGT.GroupElement.flatPart` — `P_e` and `Q_p` on the wave
  functions `f : (E → G) → ℂ`, with `LGT.GroupElement.waveEquiv_projectionHamiltonian`.
* `LGT.GroupElement.norm_sq_linkAverage_flatPart_le` — **`‖P_e Q_p f‖² ≤ ‖f‖²/q`**, if at most one
  value of the link `e` makes the holonomy of `p` trivial: for a group of large order the two
  projections are nearly orthogonal.
* `LGT.GroupElement.inner_waveHamiltonian` — the energy as `a` times the number of excited links and
  `b` times that of excited plaquettes.
-/

open scoped TensorProduct InnerProductSpace
open ManyBody Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x)

/-! ### The Hamiltonian -/

variable (G) in
/-- The projection of a link on zero flux, the mean over the translations. -/
abbrev zeroFlux : Module.End ℂ (G →₀ ℂ) := electric ℂ fun _ ↦ (Fintype.card G : ℂ)⁻¹

theorem one_sub_zeroFlux_mem :
    (1 - zeroFlux G : Module.End ℂ (G →₀ ℂ)) ∈ (gaugeLink (regularRep ℂ G)).invariants :=
  sub_mem (one_mem _) (electric_mem_invariants _ _ fun _ _ ↦ rfl)

variable (G) in
/-- **The couplings**: `a (1 - P)` on every link, and `-(b/q)` times the Wilson loop in the regular
representation, that is `-b Q_p`, for every plaquette. -/
def projectionCouplings (a b : ℂ) :
    (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).KogutSusskind P Empty where
  electric _ := a • ((1 : Module.End ℂ (G →₀ ℂ)) - zeroFlux G)
  electric_mem _ := Subalgebra.smul_mem _ one_sub_zeroFlux_mem _
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := plaq
  plaquetteCoupling _ := -(b * (Fintype.card G : ℂ)⁻¹)
  hop h := h.elim
  hopCoupling h := h.elim

variable (G) in
/-- **The Hamiltonian** `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`. -/
def projectionHamiltonian (a b : ℂ) : Module.End ℂ (PureState ℂ G V E) :=
  (projectionCouplings G Λ plaq a b).interaction.hamiltonian + (b * Fintype.card P) • 1

variable (G) in
/-- The projection of the link `e` on zero flux, on all states. -/
def zeroFluxAt (e : E) : Module.End ℂ (PureState ℂ G V E) :=
  (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).linkEmb e (zeroFlux G)

theorem projectionHamiltonian_eq (a b : ℂ) : projectionHamiltonian G Λ plaq a b =
    a • ∑ e, (1 - zeroFluxAt G Λ e) + b • ∑ p, (1 - flatProjector (plaq p).2) := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ p, (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).wilsonLoop (plaq p).2 =
      (Fintype.card G : ℂ) • flatProjector (𝕜 := ℂ) (G := G) (plaq p).2 := fun p ↦
    (card_smul_flatProjector _).symm
  have hE : ∑ e, (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).linkEmb e
      (a • ((1 : Module.End ℂ (G →₀ ℂ)) - zeroFlux G)) = a • ∑ e, (1 - zeroFluxAt G Λ e) := by
    rw [smul_sum]
    exact sum_congr rfl fun e _ ↦ by rw [map_smul, map_sub, map_one, zeroFluxAt]
  have hP : ∑ p, -(b * (Fintype.card G : ℂ)⁻¹) •
      (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).wilsonLoop (plaq p).2 =
        -b • ∑ p, flatProjector (𝕜 := ℂ) (G := G) (plaq p).2 := by
    rw [smul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [h1, smul_smul, neg_mul, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have hsum : ∑ p, (1 - flatProjector (𝕜 := ℂ) (G := G) (plaq p).2 : Module.End ℂ
      (PureState ℂ G V E)) = (Fintype.card P : ℂ) • 1 - ∑ p, flatProjector (plaq p).2 := by
    rw [sum_sub_distrib, sum_const, card_univ, Nat.cast_smul_eq_nsmul ℂ]
  have h2 : (projectionCouplings G Λ plaq a b).interaction.hamiltonian =
      a • ∑ e, (1 - zeroFluxAt G Λ e) + -b • ∑ p, flatProjector (𝕜 := ℂ) (G := G) (plaq p).2 := by
    rw [← hE, ← hP]
    simp only [LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
      Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, projectionCouplings, map_zero,
      sum_const_zero, univ_eq_empty, sum_empty, add_zero, zero_add]
  rw [projectionHamiltonian, h2, hsum]
  module

/-! ### The wave functions -/

variable (G V E) in
/-- The states as functions of the configurations of the links. -/
def groupFun : PureState ℂ G V E ≃ₗ[ℂ] ((E → G) → ℂ) :=
  (pureBasis ℂ G V E).equivFun.trans
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.uniqueProd (E → G) (V → Unit)).symm)

theorem groupFun_apply (ψ : PureState ℂ G V E) (g : E → G) :
    groupFun G V E ψ g = (pureBasis ℂ G V E).repr ψ (fun _ ↦ (), g) := rfl

/-- The mean over the values of one link. -/
def linkAverage (e : E) : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) where
  toFun f := WithLp.toLp 2 fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ h, f (Function.update g e h)
  map_add' f f' := by
    ext g
    simp [sum_add_distrib, mul_add]
  map_smul' z f := by
    ext g
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

/-- The part of a wave function on the configurations with trivial holonomy of a plaquette. -/
def flatPart {x : V} (ℓ : Λ.Path x x) :
    EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) where
  toFun f := WithLp.toLp 2 fun g ↦ if ℓ.holonomy g = 1 then f g else 0
  map_add' f f' := by
    ext g
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' z f := by
    ext g
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem linkAverage_apply (e : E) (f : EuclideanSpace ℂ (E → G)) (g : E → G) :
    linkAverage e f g = (Fintype.card G : ℂ)⁻¹ * ∑ h, f (Function.update g e h) := rfl

theorem flatPart_apply {x : V} (ℓ : Λ.Path x x) (f : EuclideanSpace ℂ (E → G)) (g : E → G) :
    flatPart Λ ℓ f g = if ℓ.holonomy g = 1 then f g else 0 := rfl

theorem groupFun_zeroFluxAt (e : E) (ψ : PureState ℂ G V E) (g : E → G) :
    groupFun G V E (zeroFluxAt G Λ e ψ) g =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, groupFun G V E ψ (Function.update g e h) := by
  have h1 : ∀ k : G, groupFun G V E
      ((pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).linkEmb e (leftHom ℂ G k) ψ) g =
        groupFun G V E ψ (Function.update g e (k⁻¹ * g e)) := fun k ↦ by
    let σ : (V → Unit) × (E → G) ≃ (V → Unit) × (E → G) :=
      { toFun q := (q.1, Function.update q.2 e (k * q.2 e))
        invFun q := (q.1, Function.update q.2 e (k⁻¹ * q.2 e))
        left_inv q := by simp
        right_inv q := by simp }
    have h2 := (pureBasis ℂ G V E).repr_apply_eq_of_apply_eq_basis
      ((pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).linkEmb e (leftHom ℂ G k)) σ (fun q ↦ by
        rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
        exact (GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : E ↦ G) Λ _ _ e _ q.1 q.2
          (k * q.2 e) 1 (leftHom_single _ _ _)).trans (one_smul _ _)) ψ
          (fun _ ↦ (), Function.update g e (k⁻¹ * g e))
    have h3 : σ (fun _ ↦ (), Function.update g e (k⁻¹ * g e)) = (fun _ ↦ (), g) := by
      simp [σ]
    rw [h3] at h2
    exact h2
  have h2 : zeroFluxAt G Λ e ψ = (Fintype.card G : ℂ)⁻¹ • ∑ k,
      (pureSystem (𝕜 := ℂ) (regularRep ℂ G) Λ).linkEmb e (leftHom ℂ G k) ψ := by
    simp only [zeroFluxAt, zeroFlux, electric, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_sum]
  rw [h2, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  simp only [h1]
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight (g e))) _ _ fun k ↦ rfl

theorem groupFun_flatProjector {x : V} (ℓ : Λ.Path x x) (ψ : PureState ℂ G V E) (g : E → G) :
    groupFun G V E (flatProjector ℓ ψ) g =
      if ℓ.holonomy g = 1 then groupFun G V E ψ g else 0 := by
  rw [groupFun_apply, flatProjector, repr_holonomyOp]
  split_ifs
  · rw [one_mul, groupFun_apply]
  · rw [zero_mul]

variable (G V E) in
/-- The states as vectors of the Hilbert space of the wave functions. -/
def waveEquiv : PureState ℂ G V E ≃ₗ[ℂ] EuclideanSpace ℂ (E → G) :=
  (groupFun G V E).trans (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ)).symm

theorem waveEquiv_apply (ψ : PureState ℂ G V E) (g : E → G) :
    waveEquiv G V E ψ g = groupFun G V E ψ g := rfl

/-- The Hamiltonian on the wave functions. -/
def waveHamiltonian (a b : ℝ) : EuclideanSpace ℂ (E → G) →ₗ[ℂ] EuclideanSpace ℂ (E → G) :=
  (a : ℂ) • ∑ e, (LinearMap.id - linkAverage e) +
    (b : ℂ) • ∑ p, (LinearMap.id - flatPart Λ (plaq p).2)

theorem waveEquiv_projectionHamiltonian (a b : ℝ) (ψ : PureState ℂ G V E) :
    waveEquiv G V E (projectionHamiltonian G Λ plaq a b ψ) =
      waveHamiltonian Λ plaq a b (waveEquiv G V E ψ) := by
  have h1 : ∀ e, waveEquiv G V E (zeroFluxAt G Λ e ψ) = linkAverage e (waveEquiv G V E ψ) :=
    fun e ↦ by
      ext g
      exact groupFun_zeroFluxAt Λ e ψ g
  have h2 : ∀ p, waveEquiv G V E (flatProjector (plaq p).2 ψ) =
      flatPart Λ (plaq p).2 (waveEquiv G V E ψ) := fun p ↦ by
    ext g
    exact groupFun_flatProjector Λ _ ψ g
  rw [projectionHamiltonian_eq]
  simp only [waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, map_add, map_smul, map_sum, map_sub, h1, h2, one_apply_eq_self,
    LinearMap.id_apply]

/-! ### The two families of projections -/

/-- The exchange of the value of a link with a new one. -/
def swapLink (e : E) : (E → G) × G ≃ (E → G) × G where
  toFun q := (Function.update q.1 e q.2, q.1 e)
  invFun q := (Function.update q.1 e q.2, q.1 e)
  left_inv q := by simp
  right_inv q := by simp

theorem sum_update {M : Type*} [AddCommMonoid M] (e : E) (F : (E → G) → (E → G) → M) :
    ∑ g, ∑ h : G, F g (Function.update g e h) = ∑ g, ∑ h : G, F (Function.update g e h) g := by
  rw [← Fintype.sum_prod_type' (f := fun g h ↦ F g (Function.update g e h)),
    ← Fintype.sum_prod_type' (f := fun g h ↦ F (Function.update g e h) g)]
  refine Fintype.sum_equiv (swapLink e) _ _ fun q ↦ ?_
  simp [swapLink]

theorem isSymmetric_linkAverage (e : E) : (linkAverage (G := G) e).IsSymmetric := fun f f' ↦ by
  simp only [PiLp.inner_apply, linkAverage_apply, RCLike.inner_apply, map_mul, map_inv₀,
    map_natCast, map_sum, mul_sum, sum_mul]
  rw [sum_update e fun g g' ↦ f' g * ((Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ) (f g'))]
  refine sum_congr rfl fun g _ ↦ sum_congr rfl fun h _ ↦ ?_
  ring

theorem linkAverage_linkAverage (e : E) (f : EuclideanSpace ℂ (E → G)) :
    linkAverage e (linkAverage e f) = linkAverage e f := by
  have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext g
  simp only [linkAverage_apply, Function.update_idem, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ hq]

theorem isSymmetric_flatPart {x : V} (ℓ : Λ.Path x x) :
    (flatPart (G := G) Λ ℓ).IsSymmetric := fun f f' ↦ by
  simp only [PiLp.inner_apply, flatPart_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  split_ifs <;> simp

theorem flatPart_flatPart {x : V} (ℓ : Λ.Path x x) (f : EuclideanSpace ℂ (E → G)) :
    flatPart Λ ℓ (flatPart Λ ℓ f) = flatPart Λ ℓ f := by
  ext g
  simp only [flatPart_apply]
  split_ifs <;> rfl

/-- **The two projections are nearly orthogonal** for a group of large order. -/
theorem norm_sq_linkAverage_flatPart_le {x : V} (ℓ : Λ.Path x x) (e : E)
    (huniq : ∀ (g : E → G) h h', ℓ.holonomy (Function.update g e h) = 1 →
      ℓ.holonomy (Function.update g e h') = 1 → h = h') (f : EuclideanSpace ℂ (E → G)) :
    ‖linkAverage e (flatPart Λ ℓ f)‖ ^ 2 ≤ ‖f‖ ^ 2 / Fintype.card G := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  -- one configuration
  have h1 : ∀ g : E → G, ‖linkAverage e (flatPart Λ ℓ f) g‖ ^ 2 ≤
      (q⁻¹) ^ 2 * ∑ h, ‖f (Function.update g e h)‖ ^ 2 := fun g ↦ by
    have hq' : ‖(Fintype.card G : ℂ)⁻¹‖ = q⁻¹ := by
      rw [norm_inv, Complex.norm_natCast]
    rw [linkAverage_apply, norm_mul, mul_pow, hq']
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [flatPart_apply]
    by_cases h2 : ∃ h, ℓ.holonomy (Function.update g e h) = 1
    · obtain ⟨h, hh⟩ := h2
      rw [sum_eq_single h (fun h' _ hne ↦ ite_eq_right fun h3 ↦ hne (huniq g _ _ h3 hh))
        fun h3 ↦ absurd (mem_univ _) h3, ite_eq_left hh]
      exact single_le_sum (f := fun h ↦ ‖f (Function.update g e h)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ h)
    · push Not at h2
      rw [sum_eq_zero fun h _ ↦ ite_eq_right (h2 h), norm_zero]
      simpa using sum_nonneg fun (h : G) _ ↦ sq_nonneg ‖f (Function.update g e h)‖
  rw [EuclideanSpace.norm_sq_eq (𝕜 := ℂ), EuclideanSpace.norm_sq_eq (𝕜 := ℂ)]
  refine (sum_le_sum fun g _ ↦ h1 g).trans (le_of_eq ?_)
  rw [← mul_sum, sum_update e fun _ g' ↦ ‖f g'‖ ^ 2]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp
  rfl

/-- The number of the excited links, `Σ_e (1 - P_e)`, as a quadratic form. -/
def fluxForm (f : EuclideanSpace ℂ (E → G)) : ℝ := ∑ e, (‖f‖ ^ 2 - ‖linkAverage e f‖ ^ 2)

/-- The number of the excited plaquettes, `Σ_p (1 - Q_p)`, as a quadratic form. -/
def vortexForm (f : EuclideanSpace ℂ (E → G)) : ℝ :=
  ∑ p, (‖f‖ ^ 2 - ‖flatPart Λ (plaq p).2 f‖ ^ 2)

/-- A symmetric projection does not increase the norm. -/
theorem norm_sq_projection_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (hT2 : ∀ x, T (T x) = T x) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x (T x)
  rw [inner_projection_self hT hT2, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  nlinarith [norm_nonneg x, norm_nonneg (T x), sq_nonneg (‖x‖ - ‖T x‖)]

theorem fluxForm_mem (f : EuclideanSpace ℂ (E → G)) :
    0 ≤ fluxForm f ∧ fluxForm f ≤ Fintype.card E * ‖f‖ ^ 2 := by
  refine ⟨sum_nonneg fun e _ ↦ sub_nonneg.2 (norm_sq_projection_le (isSymmetric_linkAverage e)
    (linkAverage_linkAverage e) f), (sum_le_sum fun e _ ↦ sub_le_self _ (sq_nonneg _)).trans ?_⟩
  simp

theorem vortexForm_mem (f : EuclideanSpace ℂ (E → G)) :
    0 ≤ vortexForm Λ plaq f ∧ vortexForm Λ plaq f ≤ Fintype.card P * ‖f‖ ^ 2 := by
  refine ⟨sum_nonneg fun _ _ ↦ sub_nonneg.2 (norm_sq_projection_le (isSymmetric_flatPart Λ _)
    (flatPart_flatPart Λ _) f), (sum_le_sum fun e _ ↦ sub_le_self _ (sq_nonneg _)).trans ?_⟩
  simp

theorem isSymmetric_waveHamiltonian (a b : ℝ) : (waveHamiltonian (G := G) Λ plaq a b).IsSymmetric :=
  ((LinearMap.isSymmetric_sum _ fun e _ ↦ LinearMap.IsSymmetric.id.sub
    (isSymmetric_linkAverage e)).smul (Complex.conj_ofReal a)).add
      ((LinearMap.isSymmetric_sum _ fun _ _ ↦ LinearMap.IsSymmetric.id.sub
        (isSymmetric_flatPart Λ _)).smul (Complex.conj_ofReal b))

/-- **The energy** is `a` times the number of excited links and `b` times that of excited
plaquettes. -/
theorem inner_waveHamiltonian (a b : ℝ) (f : EuclideanSpace ℂ (E → G)) :
    ⟪f, waveHamiltonian Λ plaq a b f⟫_ℂ =
      ((a * fluxForm f + b * vortexForm Λ plaq f : ℝ) : ℂ) := by
  have h0 : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : ∀ e, ⟪f, linkAverage e f⟫_ℂ = ((‖linkAverage e f‖ ^ 2 : ℝ) : ℂ) := fun e ↦
    inner_projection_self (isSymmetric_linkAverage e) (linkAverage_linkAverage e) f
  have h2 : ∀ p, ⟪f, flatPart Λ (plaq p).2 f⟫_ℂ = ((‖flatPart Λ (plaq p).2 f‖ ^ 2 : ℝ) : ℂ) :=
    fun p ↦ inner_projection_self (isSymmetric_flatPart Λ _) (flatPart_flatPart Λ _) f
  simp only [waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.id_apply, inner_add_right, inner_smul_right, inner_sum,
    inner_sub_right, h0, h1, h2, fluxForm, vortexForm]
  push_cast
  rfl

end LGT.GroupElement

end
