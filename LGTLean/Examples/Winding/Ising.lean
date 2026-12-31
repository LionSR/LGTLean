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
# The signed transverse-field Ising model

The matrix in LGTLean is minus the Hamiltonian, with the conventional
additive constant. In this file the operator used to measure energy is
its negative. We verify the ground state, simplicity, the flip form and
the volume-independent comparison of neighbouring ground state amplitudes
for arbitrary bond signs. The last estimate uses the four bonds incident
on one vertex, counted with their multiplicities.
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

/-- The real eigenfunction, regarded as a vector in the complex spin basis. -/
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

/-- Changing one spin changes the diagonal energy by at most 8a. -/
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

/-- A volume-independent bound on the ratio, uniform in all bond signs. -/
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


/-- The signed transverse-field Ising model meets all spectral and form
requirements of the winding estimate. In particular these facts do not
depend on an order or finite-size hypothesis. -/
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
