/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ParityGap
import LGTLean.Examples.Z2Square.ChargeSectors
import LGTLean.Examples.Z2Square.PhaseDiagram
import LGTLean.Net.FirstGap

/-!
# Transport of a gap from the dual Ising model to the gauge theory

The ℤ₂ lattice gauge theory on the `L × L` torus has the Hamiltonian `a ∑_ℓ (1 − X_ℓ) − b ∑_p W_p`,
the sums being over links and plaquettes (`(couplings a b).interaction.hamiltonian`). The space
`chargeClass L 1 1` consists of the states without static charges on which the 't Hooft loops along
both noncontractible cycles act as `1`; it is called the untwisted sector. `HasUntwistedGap L H d`
says that `H` has in this space an eigenvector `ψ` with a real eigenvalue `E`, and that every
eigenvector there is a multiple of `ψ` or has a real eigenvalue at least `E + d`. For `d > 0` this
means that `E` is the lowest energy of the sector and simple, with a gap at least `d` above it.

States of the gauge theory in this sector correspond, under the duality map `torusDualityMap 1` and
after the transform `dualFourier`, to functions of dual spins `U : (ℤ/L)² → ℤ₂` that are even under
the flip of all spins. Let `M = periodicMatrix L a b` be minus the Hamiltonian of the
transverse-field Ising model of the dual spins. The theorem of this file assumes that `H`
corresponds to `−M − b L²` after multiplication of the functions by a fixed function `η` with
`η² = 1` and parity `ε = ±1` under the flip of all spins. It then transfers a gap of the matrix on
functions of parity `ε` to `HasUntwistedGap`. The case `η = 1` is that of the gauge Hamiltonian.
With `η` a single dual spin one obtains the Hamiltonian with the sign of one plaquette term
reversed.

## Main definitions

* `LGT.Z2.HasUntwistedGap`: for `d > 0`, a simple lowest energy with a gap in the untwisted sector.

## Main results

* `LGT.Z2.hasUntwistedGap_of_parity`: the transfer of a gap.
* `LGT.Z2.HasUntwistedGap.le_firstGap`: comparison with the distance of the two lowest levels.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary FieldResponse

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝓓" => DualSpace (ZMod L × ZMod L)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

variable (L) in
/-- The operator `H` has an eigenvector in the sector without static charges and with trivial 't
Hooft loops, with a real eigenvalue `E`, such that every eigenvalue at a nonzero state of this
sector is real and is either `E`, with the state a multiple of this eigenvector, or at least
`E + d`. -/
def HasUntwistedGap (H : Module.End ℂ 𝓗) (d : ℝ) : Prop :=
  ∃ (E : ℝ) (ψ : 𝓗), ψ ∈ chargeClass L 1 1 ∧ ψ ≠ 0 ∧ H ψ = (E : ℂ) • ψ ∧
    ∀ φ ∈ chargeClass L 1 1, φ ≠ 0 → ∀ μ : ℂ, H φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (x = E ∧ φ ∈ Submodule.span ℂ {ψ} ∨ E + d ≤ x)

variable {a b d s ε : ℝ}

/-- If `H` has a gap `d > 0` above a simple lowest energy of the untwisted sector, and `δ` is the
distance of its two lowest levels there, counted with multiplicity, then `d ≤ δ`. -/
theorem HasUntwistedGap.le_firstGap {H : Module.End ℂ 𝓗}
    (h : HasUntwistedGap L H d) (hd : 0 < d)
    {δ : ℝ} (hδ : HasFirstGap (chargeClass L 1 1) H δ) : d ≤ δ := by
  obtain ⟨E, ψ, hψ, hψ₀, he, hg⟩ := h
  refine hδ.ge_of_unique hd hψ hψ₀ he fun φ hφ hφ₀ μ hμ ↦ ?_
  obtain ⟨x, hx, hx'⟩ := hg φ hφ hφ₀ μ hμ
  exact ⟨x, hx, hx'.imp_left And.right⟩

private theorem eq_of_dualImage {x y : 𝓓} (hx : x ∈ dualConstraint L)
    (hy : y ∈ dualConstraint L) (h : torusDualityMap 1 x = torusDualityMap 1 y) : x = y := by
  apply sub_eq_zero.mp
  exact torusDualityMap_injective 1 (Submodule.sub_mem _ hx hy) (by rw [map_sub, h, sub_self])

local notation "𝕄" => Matrix.map (periodicMatrix L a b) ((↑) : ℝ → ℂ)

/-- Let `q ≠ 0` be a function of parity `ε = ±1` under the flip of all spins with `M q = s q`, and
let `⟨f, M f⟩ ≤ (s − d) ‖f‖²` for the real functions `f` of parity `ε` orthogonal to `q`, where
`M = periodicMatrix L a b`. Suppose that under the duality map and the multiplication by a function
`η` with `η² = 1` and parity `ε`, the operator `H` on the untwisted sector corresponds to
`−M − b L²`. Then `HasUntwistedGap L H d` holds. -/
theorem hasUntwistedGap_of_parity {H : Module.End ℂ 𝓗} {q : 𝕌 → ℝ} (hq : q ≠ 0)
    (hp : ∀ x, q (flipAll x) = ε * q x) (hs : periodicMatrix L a b *ᵥ q = s • q)
    (hg : ∀ f : 𝕌 → ℝ, (∀ x, f (flipAll x) = ε * f x) → q ⬝ᵥ f = 0 →
      form (periodicMatrix L a b) f ≤ (s - d) * ∑ x, f x ^ 2)
    (η : 𝕌 → ℂ) (hη : ∀ U, η U * η U = 1) (hπ : ∀ U, η (flipAll U) = ε * η U)
    (hε : ε * ε = 1)
    (hD : ∀ x ∈ dualConstraint L, ∃ y ∈ dualConstraint L,
      H (torusDualityMap 1 x) = torusDualityMap 1 y ∧
        ∀ U, η U * dualFourier y U = -((𝕄) *ᵥ (fun V ↦ η V * dualFourier x V)) U -
          ((b * L ^ 2 : ℝ) : ℂ) * (η U * dualFourier x U)) :
    HasUntwistedGap L H d := by
  let F (x : 𝓓) (U) := η U * dualFourier x U
  have hF : Function.Injective F := by
    intro x y he
    apply dualFourier_injective
    funext U
    have hu := congrArg (η U * ·) (congrFun he U)
    simpa only [F, ← mul_assoc, hη, one_mul] using hu
  have hF₀ : F 0 = 0 := by ext U; simp [F]
  have hFc (c : ℂ) (x : 𝓓) : F (c • x) = c • F x := by
    funext U
    simp only [F, map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  let q' : 𝕌 → ℂ := fun U ↦ (q U : ℂ)
  let x₀ := dualFourierEquiv.symm (fun U ↦ η U * q' U)
  have h₀ : dualFourier x₀ = fun U ↦ η U * q' U := dualFourierEquiv.apply_symm_apply _
  have hx : x₀ ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    rw [h₀]
    simp only [q', hπ, hp, Complex.ofReal_mul]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hε, Complex.ofReal_one, one_mul]
  have h₁ : F x₀ = q' := by
    funext U
    simp only [F, h₀, ← mul_assoc, hη, one_mul]
  have hx₀ : x₀ ≠ 0 := by
    intro h
    rw [h, hF₀] at h₁
    exact hq (funext fun U ↦ Complex.ofReal_eq_zero.mp (congrFun h₁.symm U))
  let E := -s - b * L ^ 2
  refine ⟨E, torusDualityMap 1 x₀, torusDualityMap_one_mem _,
    fun h ↦ hx₀ (torusDualityMap_injective 1 hx h), ?_, ?_⟩
  · obtain ⟨y, _, hy, he⟩ := hD x₀ hx
    have hu : (𝕄) *ᵥ q' = (s : ℂ) • q' := by
      funext U
      have hw := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hs U)
      simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, q',
        Complex.ofReal_sum, Complex.ofReal_mul] using hw
    rw [hy, ← map_smul]
    apply congrArg (torusDualityMap 1)
    apply hF
    rw [hFc, h₁]
    funext U
    have hh : F y U = -((𝕄) *ᵥ F x₀) U - ((b * L ^ 2 : ℝ) : ℂ) * F x₀ U := he U
    rw [hh, h₁, hu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold E
    push_cast
    ring
  intro φ hφ hφ₀ μ hμ
  obtain ⟨x, hx', rfl⟩ := exists_dual_of_mem_chargeClass_one hφ
  obtain ⟨y, hy, hy', he⟩ := hD x hx'
  have hyx : y = μ • x := eq_of_dualImage hy (Submodule.smul_mem _ μ hx')
    (by rw [← hy', hμ, map_smul])
  have hne : F x ≠ 0 := fun h ↦ hφ₀ (by rw [hF (h.trans hF₀.symm), map_zero])
  have hf (U) : F x (flipAll U) = ε * F x U := by
    unfold F
    rw [dualFourier_even hx', hπ, mul_assoc]
  have hv : (𝕄) *ᵥ F x = (-μ - ((b * L ^ 2 : ℝ) : ℂ)) • F x := by
    funext U
    have hh : F y U = -((𝕄) *ᵥ F x) U - ((b * L ^ 2 : ℝ) : ℂ) * F x U := he U
    rw [hyx, hFc, Pi.smul_apply, smul_eq_mul] at hh
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination hh
  obtain ⟨t, ht, hu⟩ := parity_separation (isHermitian_twistedMatrix _ _ _) hq hp hs hg hne hf hv
  refine ⟨-t - b * L ^ 2, ?_, ?_⟩
  · push_cast at ht ⊢
    linear_combination -ht
  rcases hu with ⟨rfl, c, hc⟩ | hu
  · refine Or.inl ⟨rfl, Submodule.mem_span_singleton.mpr ⟨c, ?_⟩⟩
    rw [← map_smul]
    exact congrArg (torusDualityMap 1) (hF (by rw [hFc, h₁]; exact hc.symm))
  exact Or.inr (by unfold E; linarith)

end LGT.Z2
