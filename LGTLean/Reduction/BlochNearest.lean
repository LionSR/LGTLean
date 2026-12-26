/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrix

/-!
# Hopping between nearest neighbours, and the energies of plane waves

* `LGT.blochMatrix_nearest`: if the hopping matrix `t` has the value `m` on the diagonal, `h`
  between nearest neighbours of the torus and zero otherwise, then its matrix at the momentum `k` is
  `m + 2 h ∑_μ cos k_μ`.
* `LGT.norm_blochMatrix_sub_nearest_le`: the same with an error, if `t` is such a matrix up to an
  error that decays exponentially.
* `LGT.exists_eq_of_mem_span`: an eigenvector in the span of finitely many eigenvectors has one of
  their eigenvalues.
* `LGT.exists_addChar_sum`: a character of the torus with the same momentum in all directions.
-/

open Finset ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {L D : ℕ} {Q : Type*}

theorem momentumPairing_single [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    momentumPairing k (Pi.single μ 1 : Fin D → ZMod L) = k μ := by
  have h1 : (1 : ZMod L).valMinAbs = 1 := by
    have h := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    simpa using h
  rw [momentumPairing, Finset.sum_eq_single μ]
  · rw [Pi.single_eq_same, h1, Int.cast_one, mul_one]
  · intro ν _ hν
    rw [Pi.single_eq_of_ne hν, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero]
  · simp

theorem momentumPairing_neg_single [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    momentumPairing k (-Pi.single μ 1 : Fin D → ZMod L) = -k μ := by
  have h1 : (1 : ZMod L).valMinAbs = 1 := by
    have h := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    simpa using h
  have h0 : 2 * (1 : ZMod L).val ≠ L := by
    have : Fact (1 < L) := ⟨by omega⟩
    rw [ZMod.val_one]
    omega
  have h2 : (-1 : ZMod L).valMinAbs = -1 := by
    rw [ZMod.valMinAbs_neg_of_ne_half h0, h1]
  rw [momentumPairing, Finset.sum_eq_single μ]
  · rw [Pi.neg_apply, Pi.single_eq_same, h2]
    push_cast
    ring
  · intro ν _ hν
    rw [Pi.neg_apply, Pi.single_eq_of_ne hν, neg_zero, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero]
  · simp

/-- The two phases of the neighbours in one direction add up to `2 cos k_μ`. -/
theorem blochPhase_single_add [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    blochPhase k (Pi.single μ 1 : Fin D → ZMod L) +
      blochPhase k (-Pi.single μ 1 : Fin D → ZMod L) =
      2 * Complex.cos (k μ) := by
  rw [blochPhase, blochPhase, neg_neg, momentumPairing_single hL, momentumPairing_neg_single hL,
    Complex.cos, mul_neg, neg_neg, mul_comm Complex.I, neg_mul]
  ring

/-- The displacements of the nearest neighbours are different. -/
private theorem neighbours_ne [NeZero L] (hL : 3 ≤ L) (μ ν : Fin D) :
    (Pi.single μ 1 : Fin D → ZMod L) ≠ -Pi.single ν 1 ∧
      ((Pi.single μ 1 : Fin D → ZMod L) = Pi.single ν 1 → μ = ν) ∧
      (Pi.single μ 1 : Fin D → ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
    have h1 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    have h3 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h1)
    omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.neg_apply] at h1
    by_cases hμ : μ = ν
    · rw [hμ, Pi.single_eq_same] at h1
      exact h2 (by nth_rewrite 1 [h1]; exact neg_add_cancel _)
    · rw [Pi.single_eq_of_ne hμ, neg_zero] at h1
      exact one_ne_zero h1
  · by_contra hμ
    have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hμ] at h1
    exact one_ne_zero h1
  · have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1

open Classical in
/-- **Hopping between nearest neighbours**: `m + 2 h ∑_μ cos k_μ`. -/
theorem blochMatrix_nearest [NeZero L] (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {m h : ℂ} {q : Q}
    (ht : ∀ z, t (z, q) (0, q) = if z = 0 then m else
      if ∃ μ : Fin D, z = Pi.single μ 1 ∨ z = -Pi.single μ 1 then h else 0) (k : Fin D → ℂ) :
    blochMatrix t k q q = m + 2 * h * ∑ μ, Complex.cos (k μ) := by
  have h1 : ∀ z, t (z, q) (0, q) = (if z = 0 then m else 0) +
      ∑ μ : Fin D, ((if z = Pi.single μ 1 then h else 0) +
        if z = -Pi.single μ 1 then h else 0) := fun z ↦ by
    rw [ht]
    by_cases h0 : z = 0
    · rw [ite_eq_left h0, ite_eq_left h0, Finset.sum_eq_zero, add_zero]
      intro μ _
      have h2 := (neighbours_ne hL μ μ).2.2
      rw [ite_eq_right fun h ↦ h2 (h.symm.trans h0), ite_eq_right fun h ↦ h2 (by
        rw [h0] at h; exact neg_eq_zero.1 h.symm), add_zero]
    rw [ite_eq_right h0, ite_eq_right h0, zero_add]
    split_ifs with h2
    · obtain ⟨μ, rfl | rfl⟩ := h2
      · rw [Finset.sum_eq_single μ, ite_eq_left rfl, ite_eq_right (neighbours_ne hL μ μ).1,
          add_zero]
        · intro ν _ hν
          rw [ite_eq_right fun h ↦ hν ((neighbours_ne hL μ ν).2.1 h).symm,
            ite_eq_right (neighbours_ne hL μ ν).1, add_zero]
        · simp
      · rw [Finset.sum_eq_single μ, ite_eq_left rfl,
          ite_eq_right (neighbours_ne hL μ μ).1.symm, zero_add]
        · intro ν _ hν
          rw [ite_eq_right fun h ↦ hν ((neighbours_ne hL μ ν).2.1 (neg_injective h)).symm,
            ite_eq_right (neighbours_ne hL ν μ).1.symm, add_zero]
        · simp
    · refine (Finset.sum_eq_zero fun μ _ ↦ ?_).symm
      rw [ite_eq_right fun h ↦ h2 ⟨μ, .inl h⟩, ite_eq_right fun h ↦ h2 ⟨μ, .inr h⟩, add_zero]
  have h3 : blochMatrix t k q q = ∑ z, blochPhase k z * t (z, q) (0, q) := rfl
  have h4 : blochPhase k (0 : Fin D → ZMod L) = 1 := by simp [blochPhase, momentumPairing]
  have h5 : ∀ (y : Fin D → ZMod L) (w : ℂ), ∑ z, blochPhase k z * (if z = y then w else 0) =
      blochPhase k y * w := fun y w ↦ by
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h6 : ∀ z, blochPhase k z * t (z, q) (0, q) = blochPhase k z * (if z = 0 then m else 0) +
      ∑ μ : Fin D, (blochPhase k z * (if z = Pi.single μ 1 then h else 0) +
        blochPhase k z * if z = -Pi.single μ 1 then h else 0) := fun z ↦ by
    rw [h1, mul_add, Finset.mul_sum]
    simp_rw [mul_add]
  rw [h3, Finset.sum_congr rfl fun z _ ↦ h6 z, Finset.sum_add_distrib, h5, h4, one_mul,
    Finset.sum_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_add_distrib, h5, h5, ← add_mul, blochPhase_single_add hL]
  ring

open Classical in
/-- **Hopping between nearest neighbours up to an error**, on a strip of complex momenta. -/
theorem norm_blochMatrix_sub_nearest_le [NeZero L] (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {m h : ℂ} {M c : ℝ} (hc : 0 < c)
    (ht : ∀ i j, ‖t i j - (if i = j then m else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then h else 0)‖ ≤
      M * Real.exp (-(c * (hypercubicNeighbours L D).dist i.1 j.1)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ c / 2) (q : Q) :
    ‖blochMatrix t k q q - (m + 2 * h * ∑ μ, Complex.cos (k μ))‖ ≤ M * distanceSum D (c / 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  set t₀ : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ := .of fun i j ↦
    if i = j then m else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then h else 0 with ht₀
  have h1 : blochMatrix t₀ k q q = m + 2 * h * ∑ μ, Complex.cos (k μ) := by
    refine blochMatrix_nearest hL (fun z ↦ ?_) k
    have h2 : (((z, q) : (Fin D → ZMod L) × Q) = (0, q)) ↔ z = 0 := by
      rw [Prod.mk.injEq]
      exact and_iff_left rfl
    have h3 : (True ∧ ∃ μ : Fin D, z = 0 + Pi.single μ 1 ∨ 0 = z + Pi.single μ 1) ↔
        ∃ μ : Fin D, z = Pi.single μ 1 ∨ z = -Pi.single μ 1 := by
      rw [true_and]
      refine exists_congr fun μ ↦ or_congr (by rw [zero_add]) ?_
      rw [eq_comm, add_eq_zero_iff_eq_neg]
    rw [ht₀, Matrix.of_apply]
    simp only [h2, h3]
  have h4 : blochMatrix t k q q - blochMatrix t₀ k q q =
      blochMatrix (t - t₀) k q q - if q = q then 0 else 0 := by
    have h5 : ∀ s : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
        blochMatrix s k q q = ∑ z, blochPhase k z * s (z, q) (0, q) := fun s ↦ rfl
    rw [ite_self, sub_zero, h5, h5, h5, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.sub_apply, mul_sub]
  rw [← h1, h4]
  refine norm_blochMatrix_sub_le hc (fun i j ↦ ?_) hk q q
  rw [ite_self, sub_zero]
  exact ht i j

/-- **An eigenvector in the span of finitely many eigenvectors** has one of their eigenvalues. The
operator is `d + T` with an unbounded diagonal part `d`. -/
theorem exists_eq_of_mem_span {X I : Type*} [Finite I] {d : X → ℂ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : I → ℓ²(X, ℂ)} {E : I → ℂ} (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ i x, d x * Ψ i x + T (Ψ i) x = E i * Ψ i x) {w : ℓ²(X, ℂ)} {ε : ℂ}
    (hw : w ∈ Submodule.span ℂ (Set.range Ψ)) (h0 : w ≠ 0)
    (hε : ∀ x, d x * w x + T w x = ε * w x) : ∃ i, ε = E i := by
  cases nonempty_fintype I
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h1 : ∑ i, (c i * (E i - ε)) • Ψ i = 0 := by
    refine lp.ext (funext fun x ↦ ?_)
    have h2 := hε x
    have h3 : ∀ (e : I → ℂ), (∑ i, e i • Ψ i : ℓ²(X, ℂ)) x = ∑ i, e i * Ψ i x := fun e ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h4 : T (∑ i, c i • Ψ i) x = ∑ i, c i * T (Ψ i) x := by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    rw [h3, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h2
    rw [h3]
    change _ = (0 : ℂ)
    rw [← sub_eq_zero.2 h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination -(c i) * hE i x
  have h5 := Fintype.linearIndependent_iff.1 hΨ.linearIndependent _ h1
  by_contra! h6
  refine h0 (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [(mul_eq_zero.1 (h5 i)).resolve_right fun h ↦ h6 i (sub_eq_zero.1 h).symm, zero_smul]

/-- A character of the torus with the momentum `2 π n / L` in every direction. -/
theorem exists_addChar_sum [NeZero L] (n : ℤ) : ∃ χ : AddChar (Fin D → ZMod L) ℂ,
    ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * ((2 * Real.pi * n / L : ℝ) : ℂ)) := by
  classical
  let φ : (Fin D → ZMod L) →+ ZMod L :=
    { toFun := fun z ↦ n * ∑ μ, z μ
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, mul_add] }
  refine ⟨(ZMod.stdAddChar (N := L)).compAddMonoidHom φ, fun μ ↦ ?_⟩
  have h1 : φ (Pi.single μ 1) = ((n : ℤ) : ZMod L) := by
    change (n : ZMod L) * ∑ ν, (Pi.single μ 1 : Fin D → ZMod L) ν = _
    rw [Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _), mul_one]
  rw [AddChar.compAddMonoidHom_apply, h1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

end LGT

end
