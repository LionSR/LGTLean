/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.RegisterBox

/-!
# The partial isometry from the register to the truncated theory

The states of a truncated theory and those of a register of variables are related by the map
`LGT.FluxTail.IsLocalShiftSystem.fromRegister` (`LGTLean/Reduction/RegisterBox.lean`): the amplitude
of a configuration `y` is that of its variables `j(y)` times the phase `conj(θ(y))`. For operators,
such as thermal states, one needs its matrix `W`
(`LGT.FluxTail.IsLocalShiftSystem.fromRegisterMatrix`). It is a partial isometry: `W† W` is the
projection to the configurations of the register that satisfy the condition on the variables, `W W†`
that to the configurations of the truncated theory in the sector, and `W` intertwines the truncated
Hamiltonian and the Hamiltonian on the register, up to the constant energy `c₀`
(`LGT.FluxTail.IsLocalShiftSystem.boxMatrix_mul_fromRegisterMatrix`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator lp

noncomputable section

namespace LGT

namespace FluxTail

namespace IsLocalShiftSystem

open ClusterAlgebra

variable {X Y K I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype K] [Fintype Y] [DecidableEq Y] {𝓗 : HopData X K} {S : Set X} {j : X → I → G}
  {θ : X → ℂ} {φ : I → G → ℝ} {c₀ : ℝ} {Q : (I → G) → Prop} {a : K → (I → G) → ℂ} {w : K → I → G}
  {p : K → Finset I} {v : ℝ} {R : Finset G} [Fact ((0 : G) ∈ R)]

open Classical in
/-- **The matrix of the map from the states of the register to those of the truncated theory.** -/
def fromRegisterMatrix (R : Finset G) [Fact ((0 : G) ∈ R)] (S : Set X) (j : X → I → G) (θ : X → ℂ)
    (e : Y ↪ X) : Matrix Y (I → R) ℂ :=
  Matrix.of fun y l ↦ if e y ∈ S ∧ toRegister j (e y) = l then conj (θ (e y)) else 0

variable {e : Y ↪ X}

omit [DecidableEq I] [Fintype Y] [DecidableEq Y] in
theorem fromRegisterMatrix_apply_of_mem {y : Y} (hy : e y ∈ S) (l : I → R) :
    fromRegisterMatrix R S j θ e y l =
      if toRegister j (e y) = l then conj (θ (e y)) else 0 := by
  simp [fromRegisterMatrix, hy]

omit [DecidableEq I] [Fintype Y] [DecidableEq Y] in
theorem fromRegisterMatrix_apply_of_notMem {y : Y} (hy : e y ∉ S) (l : I → R) :
    fromRegisterMatrix R S j θ e y l = 0 := by
  simp [fromRegisterMatrix, hy]

omit [Fintype Y] [DecidableEq Y] in
theorem toLp_fromRegisterMatrix_mulVec (ψ : EuclideanSpace ℂ (I → R)) :
    WithLp.toLp 2 (fromRegisterMatrix R S j θ e *ᵥ WithLp.ofLp ψ) = fromRegister S j θ e ψ := by
  ext y
  change (fromRegisterMatrix R S j θ e *ᵥ WithLp.ofLp ψ) y = _
  by_cases hy : e y ∈ S
  · rw [fromRegister_of_mem hy, mulVec, dotProduct]
    simp [fromRegisterMatrix_apply_of_mem hy]
  · rw [fromRegister_of_notMem hy, mulVec, dotProduct]
    simp [fromRegisterMatrix_apply_of_notMem hy]

omit [Fintype K] [Fintype Y] [DecidableEq Y] in
/-- The matrix sees only the configurations of the register that satisfy the condition. -/
theorem fromRegisterMatrix_mul_diagonal [DecidablePred fun l : I → R ↦ Q (lift l)]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R) :
    fromRegisterMatrix R S j θ e * diagonal (fun l ↦ if Q (lift l) then (1 : ℂ) else 0) =
      fromRegisterMatrix R S j θ e := by
  ext y l
  rw [mul_diagonal]
  by_cases hy : e y ∈ S
  · rw [fromRegisterMatrix_apply_of_mem hy]
    by_cases hl : toRegister j (e y) = l
    · rw [ite_eq_left (c := Q (lift l)), mul_one]
      rw [← hl, lift_toRegister ⟨hy, he' y hy⟩]
      exact (h.mem_iff _).2 ⟨_, hy, rfl⟩
    · rw [ite_eq_right hl, zero_mul]
  · rw [fromRegisterMatrix_apply_of_notMem hy, zero_mul]

omit [Fintype K] [DecidableEq I] [DecidableEq Y] in
/-- **The initial projection**: the configurations of the register that satisfy the condition. -/
theorem conjTranspose_fromRegisterMatrix_mul_self [DecidablePred fun l : I → R ↦ Q (lift l)]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e)
    (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R) :
    (fromRegisterMatrix R S j θ e)ᴴ * fromRegisterMatrix R S j θ e =
      diagonal fun l ↦ if Q (lift l) then (1 : ℂ) else 0 := by
  have hθ (x) : θ x * conj (θ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one]
  have hinj {y y'} (hy : e y ∈ S) (hy' : e y' ∈ S)
      (hyy : toRegister (R := R) j (e y) = toRegister j (e y')) : y = y' :=
    e.injective (h.injOn hy hy' (by
      rw [← lift_toRegister (R := R) ⟨hy, he' y hy⟩, hyy, lift_toRegister ⟨hy', he' y' hy'⟩]))
  ext l l'
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply]
  by_cases hl : Q (lift l)
  · obtain ⟨x, hx, h1⟩ := (h.mem_iff _).1 hl
    have hx' : x ∈ sectorIn S j R := ⟨hx, fun i ↦ by rw [h1]; exact (l i).property⟩
    obtain ⟨y, rfl⟩ := he x hx'
    have h2 : toRegister (R := R) j (e y) = l := lift_injective ((lift_toRegister hx').trans h1)
    rw [sum_eq_single y (fun y' _ hy' ↦ ?_) fun h3 ↦ absurd (mem_univ y) h3,
      fromRegisterMatrix_apply_of_mem hx, fromRegisterMatrix_apply_of_mem hx, h2]
    · by_cases h3 : l = l'
      · simp [h3, h3 ▸ hl, hθ]
      · simp [h3]
    · by_cases h3 : e y' ∈ S
      · rw [fromRegisterMatrix_apply_of_mem h3, ite_eq_right fun h4 ↦ hy' (hinj h3 hx
          (h4.trans h2.symm)), star_zero, zero_mul]
      · rw [fromRegisterMatrix_apply_of_notMem h3, star_zero, zero_mul]
  · refine (sum_eq_zero fun y _ ↦ ?_).trans (by simp [hl])
    by_cases h3 : e y ∈ S
    · rw [fromRegisterMatrix_apply_of_mem h3, ite_eq_right fun h4 ↦ hl ?_, star_zero, zero_mul]
      rw [← h4, lift_toRegister ⟨h3, he' y h3⟩]
      exact (h.mem_iff _).2 ⟨_, h3, rfl⟩
    · rw [fromRegisterMatrix_apply_of_notMem h3, star_zero, zero_mul]

omit [Fintype K] [Fintype Y] in
/-- **The final projection**: the configurations of the truncated theory in the sector. -/
theorem fromRegisterMatrix_mul_conjTranspose_self [DecidablePred fun y ↦ e y ∈ S]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R) :
    fromRegisterMatrix R S j θ e * (fromRegisterMatrix R S j θ e)ᴴ =
      diagonal fun y ↦ if e y ∈ S then (1 : ℂ) else 0 := by
  have hθ (x) : conj (θ x) * θ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow,
      Complex.ofReal_one]
  ext y y'
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply]
  by_cases hy : e y ∈ S
  · by_cases hy' : e y' ∈ S
    · simp only [fromRegisterMatrix_apply_of_mem hy, fromRegisterMatrix_apply_of_mem hy']
      rw [sum_eq_single (toRegister j (e y)) (fun l _ hl ↦ by rw [ite_eq_right hl.symm, zero_mul])
        fun h1 ↦ absurd (mem_univ _) h1]
      by_cases h1 : y = y'
      · subst h1
        simp [hy, hθ]
      · rw [ite_eq_right (c := toRegister j (e y') = toRegister j (e y)) fun h2 ↦ h1
          (e.injective (h.injOn hy hy' (by
            rw [← lift_toRegister (R := R) ⟨hy, he' y hy⟩, ← h2,
              lift_toRegister ⟨hy', he' y' hy'⟩]))), star_zero, mul_zero, ite_eq_right h1]
    · have h1 : y ≠ y' := fun h2 ↦ hy' (h2 ▸ hy)
      simp [fromRegisterMatrix_apply_of_notMem hy', h1]
  · simp [fromRegisterMatrix_apply_of_notMem hy, hy]

/-- **The truncated Hamiltonian in the variables of the register**, as an identity of matrices on
the configurations that satisfy the condition: `W` intertwines it and the Hamiltonian on the
register plus the constant `c₀`. -/
theorem boxMatrix_mul_fromRegisterMatrix [DecidablePred fun l : I → R ↦ Q (lift l)]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e)
    (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R)
    (hQ : Commute (diagonal fun l : I → R ↦ if Q (lift l) then (1 : ℂ) else 0)
      (shiftInteraction R φ h.isLocal h.support).hamiltonian) :
    boxMatrix e 𝓗.diag (hoppingPart 𝓗) * fromRegisterMatrix R S j θ e =
      fromRegisterMatrix R S j θ e *
        ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
          (c₀ : ℂ) • (1 : Matrix (I → R) (I → R) ℂ)) := by
  set W := fromRegisterMatrix R S j θ e with hW
  set P : Matrix (I → R) (I → R) ℂ := diagonal fun l ↦ if Q (lift l) then (1 : ℂ) else 0 with hP
  set H := (shiftInteraction R φ h.isLocal h.support).hamiltonian
  have hWP : W * P = W := h.fromRegisterMatrix_mul_diagonal he'
  have h1 : W * (H + (c₀ : ℂ) • (1 : Matrix (I → R) (I → R) ℂ)) =
      W * (H + (c₀ : ℂ) • (1 : Matrix (I → R) (I → R) ℂ)) * P := by
    have h2 : (H + (c₀ : ℂ) • (1 : Matrix (I → R) (I → R) ℂ)) * P =
        P * (H + (c₀ : ℂ) • (1 : Matrix (I → R) (I → R) ℂ)) := by
      rw [Matrix.add_mul, Matrix.mul_add, hQ.eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hWP]
  rw [h1]
  nth_rw 1 [← hWP]
  rw [← Matrix.mul_assoc]
  refine Matrix.ext_of_mulVec_single fun l ↦ ?_
  -- a state that satisfies the condition
  set ψ : EuclideanSpace ℂ (I → R) := WithLp.toLp 2 (P *ᵥ Pi.single l 1) with hψ
  have h2 (l' : I → R) (hl' : ψ l' ≠ 0) : Q (lift l') := by
    by_contra h3
    refine hl' ?_
    change (P *ᵥ Pi.single l 1) l' = 0
    rw [hP, mulVec_diagonal, ite_eq_right h3, zero_mul]
  have h3 := h.toEuclideanLin_boxMatrix_fromRegister he he' h2
  rw [← toLp_fromRegisterMatrix_mulVec, ← toLp_fromRegisterMatrix_mulVec] at h3
  have h4 := congrArg WithLp.ofLp h3
  simp only [toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul] at h4
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec,
    one_mulVec, mulVec_add, mulVec_smul]
  exact h4

end IsLocalShiftSystem

end FluxTail

end LGT
