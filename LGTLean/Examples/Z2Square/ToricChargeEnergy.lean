/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupChargeEnergy
import LGTLean.Examples.Z2Square.TwoFieldComparison

/-!
# The energy of charges in the toric code in a field

Consider the toric code in a field on the states of the links of the `L × L` torus,

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v`,

where `W_p` is the product of the signs around the plaquette `p`, and `A_v` is the product of the
`X_e` at the vertex `v`. A state is *physical*, or gauge invariant, if `A_v = 1` for all `v`. Let
`E₀` be the lowest physical energy for `J = 0`, in the notation of §1 of
`docs/conjectures/toric_code_critical_point.md`. We prove that for `L ≥ 2`, `κ > 0`, `b ≥ 0` and
`J ≥ -J_*` every eigenvector with `A_v = -1` at the vertices of a set of `k` elements has an
energy of at least

$$ E_0-J L^2+2k(J+J_*),\qquad J_*=\frac{\kappa}{8}\left(\frac{\kappa}{\kappa+4b}\right)^3 . $$

Since the number of vertices with `A_v = -1` is even, every eigenvector with energy below
`E_0 - J L^2 + 4 (J + J_*)` is physical. In particular a pair of charges has a positive cost also
for `J = 0`. The estimate is sufficient only: it is not claimed that `-J_*` is the first value of
`J` at which charges occur in the ground state.

*Proof.* The signs `±1` are replaced by projections, which changes `H` by the constant
`(b + J) L²` and doubles the couplings. For the Hamiltonian with projections the energy of charges
is bounded from below in the theory of a general finite group.

## Main definitions

* `LGT.Z2.starThreshold`: the number `J_*`.

## Main results

* `LGT.Z2.toricCode_energy_of_stars`: the lower bound for the energy of charges.
* `LGT.Z2.physical_of_lt_starThreshold`: the eigenvectors of low energy are physical.
-/

open Finset

noncomputable section

namespace LGT.Z2

open GroupElement AbelianFields

/-- The number `J_* = (κ / 8) (κ / (κ + 4 b))³` (`LGT.Z2.starThreshold_eq`). For `J > -J_*` every
vertex with `A_v = -1` costs at least the energy `2 (J + J_*) > 0`. -/
def starThreshold (κ b : ℝ) : ℝ := chargeRate 2 (2 * κ) (2 * b) / 2

/-- The formula for the number `J_*`. -/
theorem starThreshold_eq (κ b : ℝ) :
    starThreshold κ b = κ / 8 * (κ / (κ + 4 * b)) ^ 3 := by
  unfold starThreshold chargeRate LinkPotential.linkRatio
  norm_num
  rw [show 2 * (2 * b) = 4 * b by ring]
  ring

theorem starThreshold_pos {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    0 < starThreshold κ b := by
  rw [starThreshold_eq]
  positivity

variable {L : ℕ} [NeZero L]

local notation "V" => ZMod L × ZMod L
local notation "Link" => V × Bool
local notation "𝓗" => StateSpace V Link
local notation "U" => waveEquiv ℤˣ V Link
local notation "𝕋" => squareTorus L
local notation "P" => squareTorusPlaquettes L

/-- The change from signs to projections, including the additive constant. -/
theorem waveEquiv_toricCodeFieldHamiltonian (κ b J : ℝ) (φ : 𝓗) :
    U (toricCodeFieldHamiltonian L κ b J φ) =
      GroupElement.twoFieldHamiltonian 𝕋 P (2 * κ) (2 * b) (2 * J) 0 (U φ) -
        (((b + J) * L ^ 2 : ℝ) : ℂ) • U φ := by
  have hh := linkFun_twoField_eq κ b J 0 φ
  rw [Z2.twoFieldHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, Complex.ofReal_zero,
    zero_smul, _root_.sub_zero, mul_zero, add_zero] at hh
  ext g
  change linkFun (toricCodeFieldHamiltonian L κ b J φ) g = _
  rw [hh]
  simp only [twoFieldOperator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero,
    zero_mul, add_zero, GroupElement.twoFieldHamiltonian, waveHamiltonian,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, linkAverage_apply, vertexAverage_apply, flatPart_apply, zero_smul,
    waveEquiv_apply, groupFun_eq_linkFun]
  rfl

/-- Equality of the physical Hamiltonians, up to the plaquette constant. -/
theorem torusProjectionHamiltonian_signs (κ b : ℝ) (φ : 𝓗) :
    torusProjectionHamiltonian ℤˣ L (2 * κ) (2 * b) φ =
      (couplings (L := L) κ b).interaction.hamiltonian φ + ((b * L ^ 2 : ℝ) : ℂ) • φ := by
  have h := waveEquiv_toricCodeFieldHamiltonian κ b 0 φ
  simp only [toricCodeFieldHamiltonian, GroupElement.twoFieldHamiltonian,
    Complex.ofReal_zero, zero_smul, sub_zero,
    mul_zero, add_zero] at h
  apply (U).injective
  rw [map_add, map_smul, waveEquiv_projectionHamiltonian]
  exact (sub_eq_iff_eq_add.mp h.symm)

/-- The vertex average in the wave function representation is `(1+A_v)/2`. -/
theorem vertexAverage_waveEquiv (v : V) (φ : 𝓗) :
    vertexAverage 𝕋 v (U φ) = (2 : ℂ)⁻¹ • (U φ + U (starOperator L v φ)) := by
  ext g
  have hc : (Fintype.card ℤˣ : ℂ) = 2 := by norm_num [show Fintype.card ℤˣ = 2 from rfl]
  rw [vertexAverage_apply, hc, show (univ : Finset ℤˣ) = {1, -1} by decide,
    sum_pair (by decide), Pi.mulSingle_one, gaugeAct_one, PiLp.smul_apply, PiLp.add_apply]
  simp only [waveEquiv_apply, groupFun_eq_linkFun, linkFun_starOperator, smul_eq_mul]

/-- A state is gauge invariant if and only if `A_v φ = φ` for all vertices `v`. -/
theorem physical_iff_stars (φ : 𝓗) :
    φ ∈ (system (L := L)).physical ↔ ∀ v, starOperator L v φ = φ := by
  refine ⟨fun h v ↦ (GaugeSystem.mem_physical_iff _ _).mp h _, fun h ↦ ?_⟩
  apply (physical_iff φ).mpr
  change φ ∈ torusPhysical ℤˣ L
  rw [mem_torusPhysical_iff]
  intro k g
  refine QuantumDouble.gauge_fixed (D := univ) (Λ := 𝕋) (z := U φ) ?_ k (by simp) g
  intro v _
  rw [vertexAverage_waveEquiv, h, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

/-- On the physical space the star term is a multiple of the identity. -/
theorem toricCodeFieldHamiltonian_physical (κ b J : ℝ) {φ : 𝓗}
    (hφ : φ ∈ (system (L := L)).physical) :
    toricCodeFieldHamiltonian L κ b J φ =
      (couplings (L := L) κ b).interaction.hamiltonian φ - ((J * L ^ 2 : ℝ) : ℂ) • φ := by
  have hs := (physical_iff_stars φ).mp hφ
  rw [toricCodeFieldHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [hs, sum_const, card_univ, Fintype.card_prod, ZMod.card]
  push_cast
  module

/-- The eigenvalue shift from the projection Hamiltonian on the full
Hilbert space. -/
theorem waveEigen_toricCodeFieldHamiltonian {κ b J : ℝ} {μ : ℂ} {φ : 𝓗}
    (h : toricCodeFieldHamiltonian L κ b J φ = μ • φ) :
    GroupElement.twoFieldHamiltonian 𝕋 P (2 * κ) (2 * b) (2 * J) 0 (U φ) =
      (μ + (((b + J) * L ^ 2 : ℝ) : ℂ)) • U φ := by
  have he := waveEquiv_toricCodeFieldHamiltonian κ b J φ
  rw [h, map_smul] at he
  rw [add_smul]
  exact sub_eq_iff_eq_add.mp he.symm

/-- The eigenvalues of the toric code in a field are real. -/
theorem toricCode_eigenvalue_real {κ b J : ℝ} {μ : ℂ} {φ : 𝓗}
    (hf : φ ≠ 0) (h : toricCodeFieldHamiltonian L κ b J φ = μ • φ) :
    ∃ E : ℝ, μ = E := by
  have ht := waveEigen_toricCodeFieldHamiltonian h
  have hn := (U).map_ne_zero_iff.mpr hf
  let c := (b + J) * L ^ 2
  have he : Module.End.HasEigenvalue (GroupElement.twoFieldHamiltonian (G := ℤˣ) 𝕋 P (2 * κ) (2 * b)
      (2 * J) 0) (μ + c) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ht, hn⟩
  have hr := Complex.conj_eq_iff_re.mp
    ((isSymmetric_twoFieldHamiltonian (G := ℤˣ) 𝕋 P
      (2 * κ) (2 * b) (2 * J) 0).conj_eigenvalue_eq_self he)
  exact ⟨(μ + c).re - c, by rw [Complex.ofReal_sub, hr, add_sub_cancel_right]⟩

/-- A physical ground state in the convention of `HasTopologicalOrder`
is a ground state in the projection convention, with the shifted energy. -/
theorem isGroundState_signs {κ b E₀ : ℝ} {ψ : 𝓗}
    (hψ : ψ ∈ (system (L := L)).physical) (hn : ψ ≠ 0)
    (he : (couplings (L := L) κ b).interaction.hamiltonian ψ = (E₀ : ℂ) • ψ)
    (hlo : ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
      (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ →
        ∃ E : ℝ, μ = E ∧ E₀ ≤ E) :
    IsGroundState (2 * κ) (2 * b) (E₀ + b * L ^ 2) ψ := by
  refine ⟨(physical_iff ψ).mp hψ, hn, ?_, ?_⟩
  · rw [torusProjectionHamiltonian_signs, he, Complex.ofReal_add, add_smul]
  · intro φ hp hφ μ hμ
    rw [torusProjectionHamiltonian_signs] at hμ
    have hh := hlo φ ((physical_iff φ).mpr hp) hφ (μ - ((b * L ^ 2 : ℝ) : ℂ)) (by
      rw [sub_smul, eq_sub_iff_add_eq]
      exact hμ)
    obtain ⟨E, hE, hle⟩ := hh
    exact ⟨E + b * L ^ 2, by rw [Complex.ofReal_add, ← hE, sub_add_cancel], by linarith⟩

private theorem rate_signs (κ b J : ℝ) :
    chargeRate (Fintype.card ℤˣ) (2 * κ) (2 * b) + 2 * J = 2 * (J + starThreshold κ b) := by
  rw [show Fintype.card ℤˣ = 2 from rfl, starThreshold]
  ring

/-- Let `ψ` be a physical ground state for `J = 0` with energy `E₀`, and `φ` an eigenvector of the
toric code in a field with energy `E`. If `A_v φ = -φ` for the vertices `v` of a set `s`, then
`E ≥ E₀ - J L² + 2 (J + J_*) |s|`. -/
theorem toricCode_energy_of_stars {κ b J E₀ E : ℝ} {ψ φ : 𝓗}
    (hL : 2 ≤ L) (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : -starThreshold κ b ≤ J)
    (h₀ : IsGroundState (2 * κ) (2 * b) (E₀ + b * L ^ 2) ψ)
    (hf : φ ≠ 0) (he : toricCodeFieldHamiltonian L κ b J φ = (E : ℂ) • φ)
    (s : Finset V) (hs : ∀ v ∈ s, starOperator L v φ = -φ) :
    E₀ - J * L ^ 2 + 2 * (J + starThreshold κ b) * #s ≤ E := by
  have ht := waveEigen_toricCodeFieldHamiltonian he
  rw [← Complex.ofReal_add] at ht
  have hw (v) (hv : v ∈ s) : vertexAverage 𝕋 v (U φ) = 0 := by
    rw [vertexAverage_waveEquiv, hs v hv, map_neg, add_neg_cancel, smul_zero]
  have h := h₀.charged_vertices_le hL (by positivity) (by positivity)
    (by rw [rate_signs]; linarith) ((U).map_ne_zero_iff.mpr hf) ht s hw
  rw [rate_signs] at h
  linarith

/-- **Eigenvectors of low energy are gauge invariant.** Every eigenvector of the toric code in a
field on the whole Hilbert space with energy below `E₀ - J L² + 4 (J + J_*)` satisfies `A_v φ = φ`
for all `v`. -/
theorem physical_of_lt_starThreshold {κ b J E₀ E : ℝ} {ψ φ : 𝓗}
    (hL : 2 ≤ L) (hκ : 0 < κ) (hb : 0 ≤ b) (hJ : -starThreshold κ b ≤ J)
    (h₀ : IsGroundState (2 * κ) (2 * b) (E₀ + b * L ^ 2) ψ)
    (he : toricCodeFieldHamiltonian L κ b J φ = (E : ℂ) • φ)
    (hlt : E < E₀ - J * L ^ 2 + 4 * (J + starThreshold κ b)) :
    φ ∈ (system (L := L)).physical := by
  have ht := waveEigen_toricCodeFieldHamiltonian he
  rw [← Complex.ofReal_add] at ht
  apply (physical_iff φ).mpr
  change φ ∈ torusPhysical ℤˣ L
  rw [mem_torusPhysical_iff]
  intro k x
  exact h₀.center_fixed_of_lt_two_chargeRate hL (by positivity) (by positivity)
    (by rw [rate_signs]; linarith) ht (by rw [rate_signs]; linarith)
    k (fun _ _ ↦ mul_comm _ _) x

end LGT.Z2

end
