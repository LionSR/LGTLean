/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ConstrainedGap
import LGTLean.Reduction.SectorPenalty

/-!
# The truncated Hamiltonian and the Hamiltonian on a register

Let a Hamiltonian on configurations `x ∈ X` be given in the variables `j(x)` by a local shift system
(`LGT.FluxTail.IsLocalShiftSystem`), with a phase `θ(x)` that removes the signs of the fermions.
Truncate the theory to a finite set of configurations, given by an embedding `e : Y ↪ X`, and let
the variables of these configurations be those with values in a finite register `R`.

* `LGT.IsSectorGroundState`: a unique ground state in a sector, with a gap.
* `LGT.FluxTail.IsLocalShiftSystem.fromRegister`: the state of the truncated theory with the
  amplitudes `conj(θ(y)) ψ(j(y))`, for a state `ψ` of the variables. It preserves scalar products of
  states that satisfy the condition on the variables, and intertwines the Hamiltonians
  (`LGT.FluxTail.IsLocalShiftSystem.toEuclideanLin_boxMatrix_fromRegister`).
* `LGT.FluxTail.IsLocalShiftSystem.isSectorGroundState_fromRegister`: a unique gapped ground state
  on the register that satisfies the condition gives the unique gapped ground state of the truncated
  theory in the sector.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator lp

noncomputable section

namespace LGT

/-- **The unique gapped ground state in a sector**: `Ω` is a unit vector supported in `S`, an
eigenvector of `H` with the eigenvalue `E`, and every vector supported in `S` that is orthogonal to
`Ω` has an energy of at least `E + Δ`. -/
structure IsSectorGroundState {X : Type*} [Fintype X] [DecidableEq X] (H : Matrix X X ℂ)
    (S : Set X) (Ω : EuclideanSpace ℂ X) (E Δ : ℝ) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  mem_of_ne_zero : ∀ x, Ω x ≠ 0 → x ∈ S
  eigen : toEuclideanLin H Ω = ((E : ℝ) : ℂ) • Ω
  gap : ∀ u : EuclideanSpace ℂ X, (∀ x, u x ≠ 0 → x ∈ S) → ⟪Ω, u⟫_ℂ = 0 →
    (E + Δ) * ‖u‖ ^ 2 ≤ (⟪u, toEuclideanLin H u⟫_ℂ).re

namespace FluxTail

namespace IsLocalShiftSystem

open ClusterAlgebra

variable {X Y K I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [DecidableEq G]
  [Fintype K] [Fintype Y] {𝓗 : HopData X K} {S : Set X} {j : X → I → G}
  {θ : X → ℂ} {φ : I → G → ℝ} {c₀ : ℝ} {Q : (I → G) → Prop} {a : K → (I → G) → ℂ} {w : K → I → G}
  {p : K → Finset I} {v m : ℝ} {R : Finset G} [Fact ((0 : G) ∈ R)]

open Classical in
/-- **The state on a box of configurations from a state of the register**: the amplitude of a
configuration `x ∈ S` is that of its variables times `θ(x)^*`, and zero off `S`. -/
def fromRegister (S : Set X) (j : X → I → G) (θ : X → ℂ) (e : Y ↪ X)
    (ψ : EuclideanSpace ℂ (I → R)) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 fun y ↦ if e y ∈ S then conj (θ (e y)) * ψ (toRegister j (e y)) else 0

variable {e : Y ↪ X}

omit [Fintype I] [DecidableEq I] [Fintype Y] in
theorem fromRegister_of_mem {y : Y} (hy : e y ∈ S) (ψ : EuclideanSpace ℂ (I → R)) :
    fromRegister S j θ e ψ y = conj (θ (e y)) * ψ (toRegister j (e y)) := ite_eq_left hy

omit [Fintype I] [DecidableEq I] [Fintype Y] in
theorem fromRegister_of_notMem {y : Y} (hy : e y ∉ S) (ψ : EuclideanSpace ℂ (I → R)) :
    fromRegister S j θ e ψ y = 0 := ite_eq_right hy

omit [Fintype I] [DecidableEq I] [Fintype Y] in
theorem fromRegister_sub (ψ χ : EuclideanSpace ℂ (I → R)) :
    fromRegister S j θ e (ψ - χ) = fromRegister S j θ e ψ - fromRegister S j θ e χ := by
  ext y
  change _ = fromRegister S j θ e ψ y - fromRegister S j θ e χ y
  by_cases hy : e y ∈ S
  · rw [fromRegister_of_mem hy, fromRegister_of_mem hy, fromRegister_of_mem hy, ← mul_sub]
    rfl
  · rw [fromRegister_of_notMem hy, fromRegister_of_notMem hy, fromRegister_of_notMem hy, sub_zero]

omit [Fintype I] [DecidableEq I] [Fintype Y] in
theorem fromRegister_smul (c : ℂ) (ψ : EuclideanSpace ℂ (I → R)) :
    fromRegister S j θ e (c • ψ) = c • fromRegister S j θ e ψ := by
  ext y
  change _ = c * fromRegister S j θ e ψ y
  by_cases hy : e y ∈ S
  · rw [fromRegister_of_mem hy, fromRegister_of_mem hy, mul_left_comm]
    rfl
  · rw [fromRegister_of_notMem hy, fromRegister_of_notMem hy, mul_zero]

omit [Fintype K] [Fintype Y] [DecidableEq I] in
/-- The phase times the amplitude is the amplitude of the variables. -/
theorem mul_fromRegister (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) {y : Y} (hy : e y ∈ S)
    (ψ : EuclideanSpace ℂ (I → R)) :
    θ (e y) * fromRegister S j θ e ψ y = ψ (toRegister j (e y)) := by
  rw [fromRegister_of_mem hy, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    h.norm_phase, one_pow, Complex.ofReal_one, one_mul]

omit [Fintype K] in
/-- The scalar product is preserved. -/
theorem inner_fromRegister (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e) (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R)
    (ψ : EuclideanSpace ℂ (I → R)) {χ : EuclideanSpace ℂ (I → R)}
    (hχ : ∀ l, χ l ≠ 0 → Q (lift l)) :
    ⟪fromRegister S j θ e ψ, fromRegister S j θ e χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  classical
  have h0 (y : Y) (hy : e y ∈ S) : e y ∈ sectorIn S j R := ⟨hy, he' y hy⟩
  rw [PiLp.inner_apply, PiLp.inner_apply, ← sum_filter_add_sum_filter_not univ fun y ↦ e y ∈ S,
    sum_eq_zero (s := univ.filter fun y ↦ ¬e y ∈ S) fun y hy ↦ by
      rw [fromRegister_of_notMem (mem_filter.1 hy).2, inner_zero_left], add_zero]
  refine sum_of_injOn (fun y ↦ toRegister j (e y)) (fun y hy y' hy' hyy ↦ ?_)
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun l _ hl ↦ ?_) fun y hy ↦ ?_
  · have h1 := (mem_filter.1 hy).2
    have h2 := (mem_filter.1 hy').2
    refine e.injective (h.injOn h1 h2 ?_)
    rw [← lift_toRegister (h0 y h1), ← lift_toRegister (h0 y' h2)]
    exact congrArg lift hyy
  · have h1 : χ l = 0 := by
      by_contra h2
      obtain ⟨x, hx, h3⟩ := (h.mem_iff _).1 (hχ l h2)
      have hx' : x ∈ sectorIn S j R := ⟨hx, fun i ↦ by rw [h3]; exact (l i).2⟩
      obtain ⟨y, rfl⟩ := he x hx'
      exact hl ⟨y, mem_coe.2 (mem_filter.2 ⟨mem_univ y, hx⟩),
        lift_injective ((lift_toRegister hx').trans h3)⟩
    rw [h1, inner_zero_right]
  · have h1 := (mem_filter.1 hy).2
    rw [fromRegister_of_mem h1, fromRegister_of_mem h1, ← smul_eq_mul, ← smul_eq_mul,
      inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one, one_mul]

omit [Fintype K] in
theorem norm_fromRegister (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e) (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R)
    {ψ : EuclideanSpace ℂ (I → R)} (hψ : ∀ l, ψ l ≠ 0 → Q (lift l)) :
    ‖fromRegister S j θ e ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    h.inner_fromRegister he he' ψ hψ]

omit [Fintype K] [DecidableEq I] in
/-- Every state on the box that is supported in `S` is that of a state of the register. -/
theorem exists_fromRegister_eq (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R) {u : EuclideanSpace ℂ Y}
    (hu : ∀ y, u y ≠ 0 → e y ∈ S) :
    ∃ ψ : EuclideanSpace ℂ (I → R), (∀ l, ψ l ≠ 0 → Q (lift l)) ∧ fromRegister S j θ e ψ = u := by
  classical
  let ψ : EuclideanSpace ℂ (I → R) := WithLp.toLp 2 fun l ↦
    ∑ y, if e y ∈ S ∧ toRegister j (e y) = l then θ (e y) * u y else 0
  have hψ (l) : ψ l = ∑ y, if e y ∈ S ∧ toRegister j (e y) = l then θ (e y) * u y else 0 := rfl
  refine ⟨ψ, fun l hl ↦ ?_, ?_⟩
  · rw [hψ] at hl
    obtain ⟨y, _, h1⟩ := exists_ne_zero_of_sum_ne_zero hl
    split_ifs at h1 with h2
    · rw [← h2.2, lift_toRegister ⟨h2.1, he' y h2.1⟩]
      exact (h.mem_iff _).2 ⟨_, h2.1, rfl⟩
    · exact absurd rfl h1
  · ext y
    by_cases hy : e y ∈ S
    · rw [fromRegister_of_mem hy, hψ, sum_eq_single y (fun y' _ hy' ↦ ite_eq_right fun h2 ↦ hy'
        (e.injective (h.injOn h2.1 hy ?_))) fun h1 ↦ absurd (mem_univ y) h1,
        ite_eq_left ⟨hy, rfl⟩, ← mul_assoc, mul_comm (conj _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, h.norm_phase, one_pow, Complex.ofReal_one, one_mul]
      rw [← lift_toRegister (R := R) ⟨h2.1, he' y' h2.1⟩, h2.2, lift_toRegister ⟨hy, he' y hy⟩]
    · rw [fromRegister_of_notMem hy]
      exact (by_contra fun h1 ↦ hy (hu y (Ne.symm h1)))

/-- **The truncated Hamiltonian in the variables of the register.** -/
theorem toEuclideanLin_boxMatrix_fromRegister [DecidableEq Y]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v)
    (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e) (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R)
    {ψ : EuclideanSpace ℂ (I → R)} (hψ : ∀ l, ψ l ≠ 0 → Q (lift l)) :
    toEuclideanLin (boxMatrix e 𝓗.diag (hoppingPart 𝓗)) (fromRegister S j θ e ψ) =
      fromRegister S j θ e (toEuclideanLin (shiftInteraction R φ h.isLocal h.support).hamiltonian ψ)
        + (c₀ : ℂ) • fromRegister S j θ e ψ := by
  obtain ⟨f, hf⟩ : ∃ f : ClusterAlgebra I R, f = WithLp.ofLp ψ := ⟨_, rfl⟩
  have hfψ (l) : f l = ψ l := congrFun hf l
  have h1 (l : I → R) : toEuclideanLin (shiftInteraction R φ h.isLocal h.support).hamiltonian ψ l =
      ((∑ i, φ i (l i) : ℝ) : ℂ) * f l + (∑ k, hopTerm (R := R) (a k) (w k) f) l := by
    refine Eq.trans ?_ (congrFun (hamiltonian_shiftInteraction_mulVec h.isLocal h.support f) l)
    rw [hf]
    rfl
  set y₀ := boxIncl e (fromRegister S j θ e ψ) with hy₀
  have h2 (x : X) (hx : x ∉ S) : y₀ x = 0 := by
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hxe
      rw [hy₀, boxIncl_apply_self, fromRegister_of_notMem hx]
    · exact boxIncl_apply_of_notMem e _ hxe
  have h3 (x : X) (hx : x ∉ sectorIn S j R) : y₀ x = 0 := by
    by_cases hxe : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hxe
      exact h2 _ fun h4 ↦ hx ⟨h4, he' y h4⟩
    · exact boxIncl_apply_of_notMem e _ hxe
  ext y
  change _ = fromRegister S j θ e _ y + c₀ * fromRegister S j θ e ψ y
  rw [toEuclideanLin_boxMatrix, ← hy₀]
  by_cases hy : e y ∈ S
  · have hy' : e y ∈ sectorIn S j R := ⟨hy, he' y hy⟩
    have h4 := h.sum_hopTerm_apply (y := y₀) (f := f) h3 (fun x hx ↦ by
      obtain ⟨y', rfl⟩ := he x hx
      rw [hy₀, boxIncl_apply_self, h.mul_fromRegister hx.1, hfψ]) (fun l hl ↦ by
        rw [hfψ]
        exact by_contra fun h5 ↦ hl (hψ l h5)) hy'
    have h5 : conj (θ (e y)) * θ (e y) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_phase, one_pow,
        Complex.ofReal_one]
    have h6 : 𝓗.diag (e y) = c₀ + ∑ i, φ i (toRegister (R := R) j (e y) i) := by
      rw [h.diag _ hy]
      refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
      rw [← lift_apply, lift_toRegister hy']
    rw [fromRegister_of_mem hy, fromRegister_of_mem hy, h1, h4, h6, hfψ]
    push_cast
    linear_combination -(hoppingPart 𝓗 y₀ (e y)) * h5
  · rw [fromRegister_of_notMem hy, fromRegister_of_notMem hy, mul_zero, mul_zero, zero_add,
      add_zero, hoppingPart_apply]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [h2 _ fun h4 ↦ hy ((h.perm_mem k _).1 h4), h2 _ fun h4 ↦ hy ?_, mul_zero, mul_zero, add_zero]
    rw [← h.perm_mem k, Equiv.apply_symm_apply] at h4
    exact h4

/-- **The ground state of the truncated Hamiltonian from that of the register.** Let `Ω` be the
unique ground state of the Hamiltonian of the register with energies `W` that vanish on the
configurations that occur, with a gap of at least `m`, and let it be supported on these
configurations. Then the corresponding state of the box is the unique ground state of the truncated
Hamiltonian among the states supported in `S`, with the same gap. -/
theorem isSectorGroundState_fromRegister [DecidableEq Y]
    (h : IsLocalShiftSystem 𝓗 S j θ φ c₀ Q a w p v) (he : ∀ x ∈ sectorIn S j R, x ∈ Set.range e)
    (he' : ∀ y, e y ∈ S → ∀ i, j (e y) i ∈ R) {W : (I → R) → ℝ} (hW : ∀ l, Q (lift l) → W l = 0)
    (hm : 0 < m) {E₀ : ℝ} {Ω : EuclideanSpace ℂ (I → R)} (hΩ : ‖Ω‖ = 1)
    (hs : ∀ l, Ω l ≠ 0 → Q (lift l))
    (hgap : IsGapped ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
      diagonal fun l ↦ (W l : ℂ)) E₀ m)
    (hspan : groundSpace ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
      diagonal fun l ↦ (W l : ℂ)) E₀ = Submodule.span ℂ {Ω}) :
    IsSectorGroundState (boxMatrix e 𝓗.diag (hoppingPart 𝓗)) {y | e y ∈ S}
      (fromRegister S j θ e Ω) (E₀ + c₀) m := by
  have hH : ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
      diagonal fun l ↦ (W l : ℂ)).IsHermitian :=
    (isSelfAdjoint_sum _ fun i _ ↦ isHermitian_shiftInteraction _ _ i).add
      (isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _)
  -- the additional energies vanish
  have h1 {ψ : EuclideanSpace ℂ (I → R)} (hψ : ∀ l, ψ l ≠ 0 → Q (lift l)) :
      toEuclideanLin ((shiftInteraction R φ h.isLocal h.support).hamiltonian +
        diagonal fun l ↦ (W l : ℂ)) ψ =
          toEuclideanLin (shiftInteraction R φ h.isLocal h.support).hamiltonian ψ := by
    ext l
    simp only [toLpLin_apply, add_mulVec, WithLp.ofLp_toLp, Pi.add_apply, mulVec_diagonal]
    by_cases hl : ψ l = 0
    · rw [hl, mul_zero, add_zero]
    · rw [hW l (hψ l hl), Complex.ofReal_zero, zero_mul, add_zero]
  refine ⟨(h.norm_fromRegister he he' hs).trans hΩ, fun y hy ↦ by_contra fun h2 ↦ hy
    (fromRegister_of_notMem h2 Ω), ?_, fun u hu horth ↦ ?_⟩
  · have h2 := mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Ω)
    rw [h1 hs] at h2
    rw [h.toEuclideanLin_boxMatrix_fromRegister he he' hs, h2, fromRegister_smul, ← add_smul,
      Complex.ofReal_add]
  · obtain ⟨ψ, hψ, rfl⟩ := h.exists_fromRegister_eq (R := R) he' hu
    rw [h.inner_fromRegister he he' _ hψ] at horth
    have h2 := FluxPotential.le_form_of_isGapped hH hm hΩ hgap hspan ψ
    rw [horth, norm_zero, ← FluxPotential.re_inner_toEuclideanLin, h1 hψ] at h2
    rw [h.toEuclideanLin_boxMatrix_fromRegister he he' hψ, inner_add_right, inner_smul_right,
      ← inner_conj_symm, h.inner_fromRegister he he' _ hψ, inner_conj_symm,
      inner_self_eq_norm_sq_to_K, h.norm_fromRegister he he' hψ, Complex.add_re]
    have h3 : ((c₀ : ℂ) * ((‖ψ‖ : ℝ) : ℂ) ^ 2).re = c₀ * ‖ψ‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine le_trans (le_of_eq ?_) (add_le_add h2 h3.ge)
    ring

end IsLocalShiftSystem

end FluxTail

end LGT
