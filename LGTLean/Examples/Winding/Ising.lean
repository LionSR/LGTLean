/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.FlipForm
import LGTLean.Net.Winding.Spectrum
import LGTLean.Examples.ClusteringGap
import LGTLean.Examples.IsingOddLevel

/-!
# The transverse-field Ising model with signs on the bonds

On the torus `(ℤ/L)²` with signs `J_e = ±1` on the nearest-neighbour bonds consider the
Hamiltonian on the functions of the spin configurations `x`, with spins `σ_p = ±1`,

`H = a ∑_e (1 - J_e σ_p σ_q) + b ∑_p (1 - X_p)`, `e = {p, q}`,

where `X_p` flips the spin at `p`, `a ≥ 0` and `b > 0`. Spins take values in the multiplicative
group of order two and `sgn` maps it to `±1`. The real matrix of `-H` is `twistedMatrix J a b`,
and `isingPotential J a = -a ∑_e (1 - J_e σ_p σ_q)` is the potential in it. Let `ψ` be a
normalized eigenvector for the largest eigenvalue of `-H`, the ground state.

We verify that `H` has the properties required in the general estimates for low energy states of
spin systems (`LGT.Winding.IsFlipHamiltonian`): it is symmetric and commutes with the global flip,
the ground state is simple and invariant under it, and the energy of `f ψ` above the ground state
is at most `(b/2) ∑_{p,x} |ψ(x)| |ψ(x^p)| |f(x^p) - f(x)|²`, with `x^p` the configuration flipped
at `p`. We also prove

`|ψ(x^p)| ≤ (1 + 8a/b) |ψ(x)|`.

One flip changes the four bonds at `p`, hence the potential by at most `8a`, and the bound follows
from `LGT.Winding.amplitude_ratio_le`. The signs `J` are arbitrary and no constant depends on `L`.

## Main definitions

* `LGT.Ising.twistedEigenstate`: an eigenvector of `-H` as a complex vector.

## Main results

* `LGT.Ising.twistedEigenstate_ratio_le`: the bound for neighbouring amplitudes.
* `LGT.Ising.isFlipHamiltonian_twistedMatrix`: the general properties.
-/

open LGT.GroupElement (sgn)
open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- The `i`-th normalized real eigenvector of `twistedMatrix J a b`, as a vector in the complex
space `ℓ²` of the spin configurations. -/
def twistedEigenstate (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (a b : ℝ)
    (i : 𝒮) : EuclideanSpace ℂ 𝒮 :=
  WithLp.toLp 2 fun x ↦ ((isHermitian_twistedMatrix J a b).eigenfunction i x : ℂ)

theorem norm_twistedEigenstate (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (a b : ℝ)
    (i : 𝒮) : ‖twistedEigenstate J a b i‖ = 1 := by
  have h := (isHermitian_twistedMatrix J a b).sum_eigenfunction_mul i i
  rw [ite_eq_left rfl] at h
  have h' : ‖twistedEigenstate J a b i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [twistedEigenstate, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [sq] using h
  nlinarith [norm_nonneg (twistedEigenstate J a b i)]

omit [NeZero L] in
private theorem spin_comm (p q : 𝕍) (x : 𝒮) :
    flipSpin p (flipSpin q x) = flipSpin q (flipSpin p x) := by
  by_cases h : p = q
  · rw [h]
  simp only [flipSpin, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  exact Function.update_comm (Ne.symm h) _ _ _

/-- Flipping one spin increases the diagonal part `-a ∑_e (1 - J_e σ_p σ_q)` of the matrix by at
most `8a`, for `a ≥ 0`. -/
theorem potential_flip_le (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) {a : ℝ} (ha : 0 ≤ a)
    (p : 𝕍) (x : 𝒮) : isingPotential J a (flipSpin p x) - isingPotential J a x ≤ 8 * a := by
  let G (x : 𝒮) (e : (𝕍) × Fin 2) :=
    sgnR (J e) * (sgn (x e.1) * sgn (x (e.1 + Pi.single e.2 1)))
  have hb (x : 𝒮) (e) : |G x e| = 1 := by
    unfold G
    rw [abs_mul, abs_mul]
    have hs (g : ℤ₂) : |sgn g| = 1 := by rcases GroupElement.sgn_eq g with h | h <;> simp [h]
    rcases sgnR_eq (J e) with h | h <;> simp [h, hs]
  let g (x : 𝕍) : ℝ := if x = p then 2 else 0
  have hr (e : (𝕍) × Fin 2) : G (flipSpin p x) e - G x e ≤ g e.1 + g (e.1 + Pi.single e.2 1) := by
    have h := (abs_le.mp (hb (flipSpin p x) e).le).2
    have h' := (abs_le.mp (hb x e).le).1
    unfold g
    split_ifs with h₁ h₂ h₂
    · linarith
    · linarith
    · linarith
    simp [G, flipSpin, h₁, h₂]
  have hc : ∑ e : (𝕍) × Fin 2, (g e.1 + g (e.1 + Pi.single e.2 1)) = 8 := by
    rw [Fintype.sum_prod_type, sum_comm]
    have h (μ : Fin 2) : ∑ y : 𝕍, (g y + g (y + Pi.single μ 1)) = 4 := by
      rw [sum_add_distrib, show ∑ y : 𝕍, g (y + Pi.single μ 1) = ∑ y, g y from
        Equiv.sum_comp (Equiv.addRight _) g]
      simp [g]
      norm_num
    simp [h]
    norm_num
  have hs : ∑ e, (G (flipSpin p x) e - G x e) ≤ 8 :=
    (sum_le_sum (s := univ) (fun e _ ↦ hr e)).trans_eq hc
  change -(a * ∑ e, (1 - G (flipSpin p x) e)) - -(a * ∑ e, (1 - G x e)) ≤ _
  rw [sum_sub_distrib] at hs
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left hs ha]

variable {J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ} {a b : ℝ}
  {i : (Fin 2 → ZMod L) → ℤ₂}

/-- For `a ≥ 0` and `b > 0`, the values of the ground state at two configurations which differ by
one flip have quotient at most `1 + 8a/b` in absolute value, for all signs on the bonds and all
`L`. -/
theorem twistedEigenstate_ratio_le (ha : 0 ≤ a) (hb : 0 < b)
    (hi : ∀ j, (isHermitian_twistedMatrix J a b).eigenvalues j ≤
      (isHermitian_twistedMatrix J a b).eigenvalues i)
    (p : 𝕍) (x : 𝒮) :
    ‖twistedEigenstate J a b i (flipSpin p x)‖ ≤
      (1 + 8 * a / b) * ‖twistedEigenstate J a b i x‖ := by
  let hM := isHermitian_twistedMatrix J a b
  let w (x) := |hM.eigenfunction i x|
  have hpos := twistedMatrix_nonneg J a hb.le
  have hw (x) : 0 < w x := abs_pos.mpr
    (eigenfunction_ne_zero_of_connected hM hpos (twistedMatrix_connected J a hb) hi x)
  have he : twistedMatrix J a b *ᵥ w = hM.eigenvalues i • w := by
    refine hM.mulVec_eq_of_le_energy hi ?_
    refine (le_of_eq ?_).trans (IsHermitian.energy_le_abs hpos (hM.eigenfunction i))
    rw [hM.energy_eigenfunction]
    simp only [w, sq_abs]
  have hg (x) : b * ∑ p, (w x - w (flipSpin p x)) +
      (-isingPotential J a x) * w x = (-hM.eigenvalues i) * w x := by
    have := congrFun he x
    rw [twistedMatrix_mulVec_real, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hV (q) (y) : -isingPotential J a y - -isingPotential J a (flipSpin q y) ≤ 8 * a := by
    linarith only [potential_flip_le J ha q y]
  simp only [twistedEigenstate, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs]
  exact amplitude_ratio_le flipSpin_flipSpin spin_comm hb (by positivity)
    (V := fun x ↦ -isingPotential J a x) hV hw hg p x


/-- For `b > 0` the Hamiltonian `-(twistedMatrix J a b)` with the ground state
`twistedEigenstate J a b i` has the properties `LGT.Winding.IsFlipHamiltonian` for the global flip
and the single spin flips, with the coefficient `b/2` of the quadratic form. -/
theorem isFlipHamiltonian_twistedMatrix (hb : 0 < b)
    (hi : ∀ j, (isHermitian_twistedMatrix J a b).eigenvalues j ≤
      (isHermitian_twistedMatrix J a b).eigenvalues i) :
    IsFlipHamiltonian (toEuclideanLin (-((twistedMatrix J a b).map ((↑) : ℝ → ℂ))))
      (twistedEigenstate J a b i) flipAll flipSpin (b / 2)
      (-(isHermitian_twistedMatrix J a b).eigenvalues i) := by
  let M := twistedMatrix J a b
  let hM := isHermitian_twistedMatrix J a b
  let H := toEuclideanLin (-(M.map ((↑) : ℝ → ℂ)))
  let v := twistedEigenstate J a b i
  obtain ⟨hs, he⟩ := twistedMatrix_top J a hb hi
  have heig (y : EuclideanSpace ℂ 𝒮) (e : ℝ) (hy : H y = (e : ℂ) • y) :
      M.map ((↑) : ℝ → ℂ) *ᵥ y.ofLp = ((-e : ℝ) : ℂ) • y.ofLp := by
    replace hy := congrArg (WithLp.ofLp) hy
    change -(M.map ((↑) : ℝ → ℂ)) *ᵥ y.ofLp = (e : ℂ) • y.ofLp at hy
    rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hy
    rw [hy, Complex.ofReal_neg, neg_smul]
  have hg : H v = ((-hM.eigenvalues i : ℝ) : ℂ) • v := by
    apply WithLp.ofLp_injective 2
    change -(M.map ((↑) : ℝ → ℂ)) *ᵥ v.ofLp = ((-hM.eigenvalues i : ℝ) : ℂ) • v.ofLp
    rw [Matrix.neg_mulVec, Complex.ofReal_neg, neg_smul]
    congr 1
    have := hM.mulVec_eigenfunction i
    funext x
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun this x)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  have hact (y : EuclideanSpace ℂ 𝒮) (x) : H y x =
      b * (∑ p, (y x - y (flipSpin p x))) + ((-isingPotential J a x : ℝ) : ℂ) * y x := by
    change (-((twistedMatrix J a b).map ((↑) : ℝ → ℂ)) *ᵥ y.ofLp) x = _
    rw [Matrix.neg_mulVec, Pi.neg_apply, twistedMatrix_mulVec, Complex.ofReal_neg]
    ring
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr (IsHermitian.neg ?_), ?_,
    fun x ↦ congrArg ((↑) : ℝ → ℂ) (he x), hg, ?_, ?_,
    form_le_of_flips flipSpin_flipSpin hb.le (fun x ↦ -isingPotential J a x) hact hg
      (hM.eigenfunction i) (fun _ ↦ rfl)⟩
  · apply IsHermitian.ext
    intro x y
    have h := hM.apply x y
    rw [star_trivial] at h
    simp [h]
  · intro y hy x
    change (-(M.map ((↑) : ℝ → ℂ)) *ᵥ y.ofLp) (flipAll x) =
      (-(M.map ((↑) : ℝ → ℂ)) *ᵥ y.ofLp) x
    simp only [Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.map_apply]
    exact (Fintype.sum_equiv flipAll _ _ fun z ↦ by
      simp only [M, twistedMatrix_flipAll, hy]).symm
  · intro y e hy hy'
    have hne : y.ofLp ≠ 0 := fun h ↦ hy (WithLp.ofLp_injective 2 h)
    obtain ⟨j, hj, _⟩ := hM.eq_eigenvalue_of_complex hne (heig y e hy')
    have : -e = hM.eigenvalues j := Complex.ofReal_injective hj
    change -hM.eigenvalues i ≤ e
    linarith only [this, show hM.eigenvalues j ≤ hM.eigenvalues i from hi j]
  · intro y hy
    by_cases h : y = 0
    · exact ⟨0, by simp [h]⟩
    have hne : y.ofLp ≠ 0 := fun h' ↦ h (WithLp.ofLp_injective 2 h')
    obtain ⟨_, _, hc⟩ := hM.eq_eigenvalue_of_complex hne (heig y (-hM.eigenvalues i) hy)
    have h' := (hc i (by rw [neg_neg, Complex.ofReal_re]; exact hs)).2
    exact ⟨hM.coefficient y.ofLp i, WithLp.ofLp_injective 2 h'⟩

end LGT.Ising
