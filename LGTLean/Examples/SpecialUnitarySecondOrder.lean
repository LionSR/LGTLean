/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.SpecialUnitaryHaar
import LGTLean.Models.QubitEmbedding.MinorAction
import LGTLean.Reduction.HoppingGenerator

/-!
# The second order of the hopping term for `SU(N)`, `N ≥ 3`

The orthogonal projection of the untruncated link space of `SU(N)` onto the constant functions is
`f ↦ ∫ f` (`LGT.RepFunctions.constProj`). For `N ≥ 3` it has the properties
`LGT.GaugeLink.IsFluxFree` (`LGT.isFluxFree_constProj`):

* `∫ U_{ab} = 0` and `∫ U_{ab} U_{cd} = 0`, since the centre of `SU(N)` multiplies the integrands by
  powers `ω`, `ω²` of a primitive `N`-th root of unity, and `ω² ≠ 1` for `N ≥ 3`;
* `∫ U_{ab} conj(U_{cd}) = δ_{ac} δ_{bd} / N`, `LGT.DualWeights.integral_entry_mul_conj`.

The states `U_{ab} |0⟩` have the electric energy of one link in the fundamental representation
(`LGT.RepFunctions.casimir_mul_linkU_mul_constProj`), and the conditions
`LGT.GaugeLink.IsFluxEnergy` on the first generator hold
(`LGT.RepFunctions.isFluxEnergy_constProj`). Hence the formula
`P T_e² P = (|t_e|² / N) (n_x (N - n_y) + n_y (N - n_x)) P` of
`LGTLean/Reduction/SecondOrderHopping.lean` holds for fermions in the fundamental representation of
`SU(N)`, `N ≥ 3`, on the untruncated link space. For `N = 2` the integral `∫ U_{ab} U_{cd}` does not
vanish, and `P T_e² P` has further terms that create or annihilate pairs of fermions.
-/

open Finset Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

namespace RepFunctions

/-! ### The projection onto the constant functions -/

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)

/-- **The projection onto the constant functions in `L²(G)`**, `f ↦ (∫ f) 1`: the projection onto
the state of a link without flux. -/
def constProj : Module.End ℂ (Space D) :=
  (Algebra.linearMap ℂ (Space D)).comp (integral μ hD)

theorem constProj_apply (f : Space D) :
    constProj μ hD f = algebraMap ℂ (Space D) (integral μ hD f) :=
  rfl

theorem integral_algebraMap [IsProbabilityMeasure μ] (r : ℂ) :
    integral μ hD (algebraMap ℂ (Space D) r) = r := by
  rw [integral_apply]
  exact (integral_const r).trans (by simp)

theorem constProj_mul_self [IsProbabilityMeasure μ] :
    constProj μ hD * constProj μ hD = constProj μ hD :=
  LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, constProj_apply, constProj_apply, integral_algebraMap]

/-- A multiplication operator between two projections onto the constants. -/
theorem constProj_mul_lmul_mul_constProj (w : Space D) :
    constProj μ hD * Algebra.lmul ℂ (Space D) w * constProj μ hD =
      integral μ hD w • constProj μ hD :=
  LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, constProj_apply, constProj_apply,
      LinearMap.smul_apply, constProj_apply]
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one, mul_comm, mul_smul]

/-- **The projection is symmetric.** -/
theorem haarInner_constProj (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (f f' : Space D) :
    haarInner μ hD hU (constProj μ hD f) f' = haarInner μ hD hU f (constProj μ hD f') := by
  have h1 : ∀ (r : ℂ) (f : Space D), haarInner μ hD hU f (algebraMap ℂ (Space D) r) =
      star (integral μ hD f) * r := fun r f ↦ by
    rw [haarInner_eq, integral_apply]
    change ∫ g, star (f.val g) * r ∂μ = _
    rw [integral_mul_const]
    exact congrArg (· * r) integral_conj
  rw [← star_haarInner, constProj_apply, constProj_apply, h1, h1, star_mul', star_star, mul_comm]

variable {ι : Type*} [Fintype ι]

/-- **The electric energy of the states `U_{ab} |0⟩`** is the value of the quadratic Casimir
operator in the representation `D`. -/
theorem casimir_mul_linkU_mul_constProj {T : ι → lieAlgebra D} {C : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = C • 1) (a b : n) :
    casimir T * linkU D a b * constProj μ hD = C • (linkU D a b * constProj μ hD) := by
  have h : constProj μ hD = vacuumProj D * constProj μ hD :=
    LinearMap.ext fun f ↦ by simp [constProj_apply]
  rw [h, ← mul_assoc, casimir_mul_linkU_mul_vacuumProj hC, smul_mul_assoc, mul_assoc]

/-- The electric energy of the states `(U†)_{ab} |0⟩`. -/
theorem casimir_mul_linkUrev_mul_constProj {T : ι → lieAlgebra D} {C : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = C • 1) (a b : n) :
    casimir T * linkUrev D a b * constProj μ hD = C • (linkUrev D a b * constProj μ hD) := by
  have h : constProj μ hD = vacuumProj D * constProj μ hD :=
    LinearMap.ext fun f ↦ by simp [constProj_apply]
  rw [h, ← mul_assoc, casimir_mul_linkUrev_mul_vacuumProj hC, smul_mul_assoc, mul_assoc]

/-- **Integration by parts for the electric energy**, `∫ u E² f = ∫ (E² u) f`. -/
theorem integral_mul_casimir [μ.IsMulLeftInvariant] (T : ι → lieAlgebra D) (u f : Space D) :
    integral μ hD (u * casimir T f) = integral μ hD (casimir T u * f) := by
  have h1 : ∀ (X : lieAlgebra D) (u f : Space D),
      integral μ hD (u * leftGen D X f) = -integral μ hD (leftGen D X u * f) := fun X u f ↦ by
    have h2 := integral_leftGen μ hD X (u * f)
    rw [leftGen_mul, map_add, mul_comm f] at h2
    linear_combination h2
  rw [casimir_apply, casimir_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [h1, h1, neg_neg]

/-- **The electric energy of one link in the representation `D`**: for `K = r E²` and
`Σ_a T_a T_a = C` the energy of one flux quantum is `r C`. -/
theorem isFluxEnergy_constProj [μ.IsMulLeftInvariant] {T : ι → lieAlgebra D} {C : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = C • 1) (r : ℂ) :
    (gaugeLink D).IsFluxEnergy (constProj μ hD) (r • casimir T) (r * C) := by
  have h1 : ∀ w : Space D, casimir T w = C • w →
      constProj μ hD * Algebra.lmul ℂ (Space D) w * (r • casimir T) =
        (r * C) • (constProj μ hD * Algebra.lmul ℂ (Space D) w) := fun w hw ↦
    LinearMap.ext fun f ↦ by
      change constProj μ hD (w * (r • casimir T f)) = (r * C) • constProj μ hD (w * f)
      rw [mul_smul_comm, map_smul, constProj_apply, integral_mul_casimir, hw, smul_mul_assoc,
        map_smul, constProj_apply, smul_eq_mul, map_mul, ← Algebra.smul_def, smul_smul]
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_,
    fun a b ↦ h1 _ (casimir_coeff_of_eq_smul hC a b),
    fun a b ↦ h1 _ (casimir_coeffInv_of_eq_smul hC a b)⟩
  · change r • casimir T (algebraMap ℂ (Space D) _) = 0
    rw [casimir_algebraMap, smul_zero]
  · change constProj μ hD (r • casimir T f) = 0
    have h2 := integral_mul_casimir μ hD T 1 f
    rw [one_mul, show casimir T (1 : Space D) = 0 by simpa using casimir_algebraMap T 1, zero_mul,
      map_zero] at h2
    rw [map_smul, constProj_apply, h2, map_zero, smul_zero]
  · rw [gaugeLink_U, smul_mul_assoc, ← mul_assoc, casimir_mul_linkU_mul_constProj μ hD hC,
      smul_smul]
  · rw [gaugeLink_Urev, smul_mul_assoc, ← mul_assoc, casimir_mul_linkUrev_mul_constProj μ hD hC,
      smul_smul]

end General

end RepFunctions

open RepFunctions QubitEmbedding

/-! ### The moments of the link variable of `SU(N)` -/

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

local notation "𝐃" => specialUnitaryHom (Fin N)

local notation "𝐄" => RepFunctions.integral μ (continuous_specialUnitaryHom (n := Fin N))

/-- `∫ U_{ab} conj(U_{dc}) = δ_{ad} δ_{bc} / N`. -/
theorem integral_coeff_mul_coeffInv (hN : 2 ≤ N) (a b c d : Fin N) :
    𝐄 (coeff 𝐃 a b * coeffInv 𝐃 c d) = if a = d ∧ b = c then (N : ℂ)⁻¹ else 0 := by
  obtain rfl : ‹MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)› = borel _ :=
    ‹BorelSpace (specialUnitaryGroup (Fin N) ℂ)›.measurable_eq
  obtain rfl : μ = DualWeights.haar N := by
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ (DualWeights.haar N)
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h, _root_.smul_apply, measure_univ] at h1
    rw [h, show Measure.haarScalarFactor μ (DualWeights.haar N) = 1 by simpa using h1, one_smul]
  have h := DualWeights.integral_entry_mul_conj hN a b d c
  rw [← h, integral_apply]
  refine integral_congr_ae (.of_forall fun g ↦ congrArg (g.val a b * ·) ?_)
  exact congrFun (congrArg Subtype.val
    (conj_coeff specialUnitaryHom_mem_unitaryGroup (D := 𝐃) d c).symm) g

omit [μ.IsMulLeftInvariant] in
theorem integral_star (f : Space 𝐃) :
    𝐄 (conj specialUnitaryHom_mem_unitaryGroup f) = star (𝐄 f) :=
  integral_conj

/-- **The projection onto the state without flux for `SU(N)`, `N ≥ 3`.** -/
theorem isFluxFree_constProj (hN : 3 ≤ N) :
    (gaugeLink 𝐃).IsFluxFree (constProj μ (continuous_specialUnitaryHom (n := Fin N))) := by
  have hU : ∀ a b, linkU 𝐃 a b = Algebra.lmul ℂ (Space 𝐃) (coeff 𝐃 a b) := fun _ _ ↦ rfl
  have hV : ∀ a b, linkUrev 𝐃 a b = Algebra.lmul ℂ (Space 𝐃) (coeffInv 𝐃 a b) := fun _ _ ↦ rfl
  have hc : ∀ a b, coeffInv 𝐃 a b = conj specialUnitaryHom_mem_unitaryGroup (coeff 𝐃 b a) :=
    fun a b ↦ (conj_coeff specialUnitaryHom_mem_unitaryGroup b a).symm
  have h1 : ∀ a b, 𝐄 (coeff 𝐃 a b) = 0 := fun a b ↦
    (hasLevel_coeff a b).integral_eq_zero μ one_pos (by omega)
  have h2 : ∀ a b c d, 𝐄 (coeff 𝐃 a b * coeff 𝐃 c d) = 0 := fun a b c d ↦
    ((hasLevel_coeff a b).mul (hasLevel_coeff c d)).integral_eq_zero μ two_pos (by omega)
  refine ⟨constProj_mul_self μ _, fun a b ↦ ?_, fun a b ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_,
    fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩ <;>
    simp only [gaugeLink_U, gaugeLink_Urev, hU, hV, ← map_mul, Fintype.card_fin] <;>
    rw [constProj_mul_lmul_mul_constProj]
  · rw [h1, zero_smul]
  · rw [hc, integral_star, h1, star_zero, zero_smul]
  · rw [h2, zero_smul]
  · rw [hc, hc, ← RepFunctions.conj_mul, integral_star, h2, star_zero, zero_smul]
  · rw [integral_coeff_mul_coeffInv μ (by omega), ite_smul, zero_smul]
  · rw [mul_comm, integral_coeff_mul_coeffInv μ (by omega), ite_smul, zero_smul]
    simp only [and_comm, eq_comm]

end LGT

end
