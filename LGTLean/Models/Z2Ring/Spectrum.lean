/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionChiralCurrent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The hopping matrix of a ring at half filling

On a ring of `N` sites, `N` even, let `h` have the entry `1` between neighbours, except for the bond
between the last site and the first, where it is `(-1)^{N/2-1}`. This is the hopping matrix of the
fermions that describe `N/2` hard-core particles on the ring.

The eigenvalues of `h` are `2 cos k` with `k = π r / N`, where `r` runs over the integers of the
parity opposite to that of `N/2`. So `cos k` does not vanish, and `h²` has the distinct
eigenvalues `4 cos² (π (2 j + δ) / N)` for `0 ≤ j < ⌈N/4⌉`, where `δ = 0` for `N/2` odd and `δ =
1` for `N/2` even (`LGT.Z2Ring.data`). Every one occurs on the odd sites
(`LGT.Z2Ring.proj_mul_half_ne_zero`).

This is used for the `ℤ₂` gauge theory on a ring, arXiv:2606.05719v1; the source does not
contain this computation.
-/

open Matrix ManyBody ManyBody.ChiralCurrent Polynomial

noncomputable section

namespace LGT.Z2Ring

variable (N : ℕ) [NeZero N]

/-- The boundary sign: `-1` on the bond between the last site and the first if `N/2` is even. -/
def bondSign (a : Fin N) : ℂ :=
  if a.val + 1 = N then (-1) ^ (N / 2 + 1) else 1

/-- The hopping matrix of the ring with the boundary sign. -/
def hopMatrix : Matrix (Fin N) (Fin N) ℂ := fun a b ↦
  (if b = a + 1 then bondSign N a else 0) + if a = b + 1 then bondSign N b else 0

/-- The odd sites. -/
def oddSites : Finset (Fin N) :=
  Finset.univ.filter fun a ↦ Odd a.val

/-- The even sites. -/
def evenSites : Finset (Fin N) :=
  Finset.univ.filter fun a ↦ ¬Odd a.val

/-- The parity of the integers `r` in the momenta `π r / N`. -/
def shift : ℕ := if Odd (N / 2) then 0 else 1

variable {N}

theorem val_add_one (a : Fin N) : (a + 1).val = if a.val + 1 = N then 0 else a.val + 1 := by
  have ha := a.isLt
  have h1 : (a + 1).val = (a.val + 1) % N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by lia)

theorem val_ne_add_one (h2 : 2 ≤ N) (n : Fin N) : n ≠ n + 1 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [val_add_one] at h1
  split_ifs at h1 <;> lia

theorem odd_add_one (hN : Even N) (a : Fin N) : Odd (a + 1).val ↔ ¬Odd a.val := by
  rw [val_add_one]
  split_ifs with h
  · have : Odd a.val := by
      rw [← Nat.not_even_iff_odd]
      intro h2
      have h3 : Odd N := h ▸ h2.add_one
      exact (Nat.not_even_iff_odd.2 h3) hN
    simp [this]
  · rw [Nat.odd_add_one]

/-- The hopping matrix is odd for the staggering sign. -/
theorem staggering_mul_hopMatrix (hN : Even N) :
    FermionFock.staggering (oddSites N) * hopMatrix N =
      -(hopMatrix N * FermionFock.staggering (oddSites N)) := by
  ext a b
  rw [FermionFock.staggering, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
  have key : hopMatrix N a b ≠ 0 → (Odd a.val ↔ ¬Odd b.val) := by
    intro h
    by_cases h1 : b = a + 1
    · rw [h1, odd_add_one hN, not_not]
    · by_cases h2 : a = b + 1
      · rw [h2, odd_add_one hN]
      · simp [hopMatrix, h1, h2] at h
  by_cases h : hopMatrix N a b = 0
  · simp [h]
  · have h1 := key h
    by_cases hb : Odd b.val <;> simp [oddSites, h1, hb]

/-! ### Eigenvectors -/

/-- The plane wave `n ↦ z^n`. -/
def wave (z : ℂ) : Fin N → ℂ := fun a ↦ z ^ a.val

/-- The plane wave with `z^N` equal to the boundary sign is an eigenvector. -/
theorem hopMatrix_mulVec_wave {z : ℂ} (hz : z ^ N = (-1) ^ (N / 2 + 1)) :
    hopMatrix N *ᵥ wave z = (z + z⁻¹) • wave z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hz
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) hz.symm
  have hsq : ((-1 : ℂ) ^ (N / 2 + 1)) * (-1) ^ (N / 2 + 1) = 1 := by
    rw [← mul_pow]; simp
  -- the bond to the right
  have hr : ∀ a : Fin N, bondSign N a * wave z (a + 1) = z * wave z a := by
    intro a
    rw [wave, wave, val_add_one, bondSign, ← pow_succ']
    split_ifs with h
    · rw [h, hz, pow_zero, mul_one]
    · rw [one_mul]
  have hs : ∀ a : Fin N, bondSign N a * bondSign N a = 1 := by
    intro a
    rw [bondSign]
    split_ifs
    · exact hsq
    · exact one_mul 1
  funext a
  have h1 : (hopMatrix N *ᵥ wave z) a =
      bondSign N a * wave z (a + 1) + bondSign N (a - 1) * wave z (a - 1) := by
    simp only [Matrix.mulVec, dotProduct, hopMatrix, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    rw [Finset.sum_eq_single (a - 1) (fun b _ hb ↦ ?_) (by simp)]
    · simp
    · exact ite_eq_right fun h ↦ hb (by rw [h, add_sub_cancel_right])
  have h2 := hr (a - 1)
  rw [sub_add_cancel] at h2
  have h3 : bondSign N (a - 1) * wave z (a - 1) = z⁻¹ * wave z a := by
    calc _ = z⁻¹ * (bondSign N (a - 1) * (z * wave z (a - 1))) := by field_simp
      _ = z⁻¹ * (bondSign N (a - 1) * bondSign N (a - 1) * wave z a) := by rw [← h2]; ring
      _ = _ := by rw [hs, one_mul]
  rw [h1, hr, h3, Pi.smul_apply, smul_eq_mul, add_mul]

/-- The momentum factor `e^{iπ r / N}`. -/
def phase (N : ℕ) (r : ℕ) : ℂ := Complex.exp ((Real.pi * r / N : ℝ) * Complex.I)

theorem phase_pow (r : ℕ) : phase N r ^ N = (-1) ^ r := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [phase, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp

omit [NeZero N] in
theorem phase_add_inv (r : ℕ) :
    phase N r + (phase N r)⁻¹ = ((2 * Real.cos (Real.pi * r / N) : ℝ) : ℂ) := by
  rw [phase, ← Complex.exp_neg, ← neg_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

theorem phase_injOn {r s : ℕ} (hr : r < 2 * N) (hs : s < 2 * N) (h : phase N r = phase N s) :
    r = s := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [phase, phase, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have h1 := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_im, sub_zero, zero_mul, sub_self] at h1
  have h2 : (r : ℝ) = s + m * (2 * N) := by
    have hpi := Real.pi_pos.ne'
    field_simp at h1
    linarith
  have h3 : (r : ℤ) = s + m * (2 * N) := by exact_mod_cast h2
  have h4 : m = 0 := by
    have hr' : (r : ℤ) < 2 * N := by exact_mod_cast hr
    have hs' : (s : ℤ) < 2 * N := by exact_mod_cast hs
    have hN' : (0 : ℤ) < 2 * N := by exact_mod_cast (by have := NeZero.pos N; lia : 0 < 2 * N)
    have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
    have h5 : m < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have h6 : -1 < m := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    lia
  rw [h4] at h3
  lia

omit [NeZero N] in
/-- The integers `2 m + δ` have the parity of the boundary sign. -/
theorem neg_one_pow_shift (m : ℕ) : (-1 : ℂ) ^ (2 * m + shift N) = (-1) ^ (N / 2 + 1) := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, shift]
  split_ifs with h
  · rw [pow_zero, h.add_one.neg_one_pow]
  · rw [pow_one, (Nat.not_odd_iff_even.1 h).add_one.neg_one_pow]

/-- A matrix that annihilates the `N` plane waves is zero. -/
theorem eq_zero_of_mulVec_wave {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ m < N, A *ᵥ wave (phase N (2 * m + shift N)) = 0) : A = 0 := by
  -- the plane waves are the rows of a Vandermonde matrix
  let v : Fin N → ℂ := fun m ↦ phase N (2 * m.val + shift N)
  have hv : Function.Injective v := by
    intro m m' h
    have h1 : shift N ≤ 1 := by rw [shift]; split_ifs <;> lia
    have h2 := phase_injOn (by have := m.isLt; lia) (by have := m'.isLt; lia) h
    exact Fin.ext (by lia)
  have hdet : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hv)
  have h1 : Matrix.vandermonde v * Aᵀ = 0 := by
    ext m a
    have h2 := congrFun (hA m.val m.isLt) a
    simp only [Matrix.mulVec, dotProduct, wave] at h2
    simpa [Matrix.mul_apply, Matrix.vandermonde_apply, v, mul_comm] using h2
  have h2 : Aᵀ = 0 := (hdet.mul_right_eq_zero).1 h1
  exact Matrix.transpose_eq_zero.1 h2

/-! ### The nodes -/

variable (N) in
/-- The numbers `2 cos (π (2 j + δ) / N)`, `0 ≤ j < ⌈N/4⌉`. -/
def node (j : Fin ((N + 3) / 4)) : ℝ :=
  2 * Real.cos (Real.pi * ((2 * j.val + shift N : ℕ) : ℝ) / N)

theorem angle_lt (hN : Even N) (j : Fin ((N + 3) / 4)) : 2 * j.val + shift N < N / 2 := by
  have hj := j.isLt
  obtain ⟨M, rfl⟩ := hN
  rw [shift]
  split_ifs with h
  · obtain ⟨t, ht⟩ := h
    lia
  · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 h
    lia

theorem angle_mem (hN : Even N) (j : Fin ((N + 3) / 4)) :
    0 ≤ Real.pi * ((2 * j.val + shift N : ℕ) : ℝ) / N ∧
      Real.pi * ((2 * j.val + shift N : ℕ) : ℝ) / N < Real.pi / 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : 2 * (2 * j.val + shift N) < N := by have := angle_lt hN j; lia
  have h2 : 2 * ((2 * j.val + shift N : ℕ) : ℝ) < N := by exact_mod_cast h1
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hN0 two_pos]
  nlinarith [Real.pi_pos]

theorem node_pos (hN : Even N) (j : Fin ((N + 3) / 4)) : 0 < node N j := by
  have h := angle_mem hN j
  exact mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h.2⟩)

theorem node_injective (hN : Even N) : Function.Injective (node N) := by
  intro i j hij
  have hi := angle_mem hN i
  have hj := angle_mem hN j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 := Real.injOn_cos ⟨hi.1, by linarith [Real.pi_pos]⟩ ⟨hj.1, by linarith [Real.pi_pos]⟩
    (mul_left_cancel₀ two_ne_zero hij)
  have hpi := Real.pi_pos.ne'
  field_simp at h1
  have h2 : 2 * i.val + shift N = 2 * j.val + shift N := by exact_mod_cast h1
  exact Fin.ext (by lia)

/-- The square of `cos` at `π r / N` is that at one of the nodes. -/
theorem exists_node (hN : Even N) {m : ℕ} (hm : m < N) : ∃ j : Fin ((N + 3) / 4),
    (2 * Real.cos (Real.pi * ((2 * m + shift N : ℕ) : ℝ) / N)) ^ 2 = node N j ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  -- reduce the integer `r = 2 m + δ` to `s < N / 2` with `r ± s ∈ {0, N, 2 N}`
  obtain ⟨j, hj⟩ : ∃ j : Fin ((N + 3) / 4), 2 * m + shift N = 2 * j.val + shift N ∨
      2 * m + shift N + (2 * j.val + shift N) = N ∨ 2 * m + shift N = N + (2 * j.val + shift N) ∨
      2 * m + shift N + (2 * j.val + shift N) = 2 * N := by
    obtain ⟨M, rfl⟩ := hN
    have hd : (M + M) / 2 = M := by lia
    rw [shift, hd]
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      rcases lt_or_ge m (t + 1) with h1 | h1
      · exact ⟨⟨m, by lia⟩, by simp⟩
      · rcases lt_or_ge m (2 * t + 1) with h2 | h2
        · exact ⟨⟨2 * t + 1 - m, by lia⟩, by simp; lia⟩
        · rcases lt_or_ge m (3 * t + 2) with h3 | h3
          · exact ⟨⟨m - (2 * t + 1), by lia⟩, by simp; lia⟩
          · exact ⟨⟨2 * (2 * t + 1) - m, by lia⟩, by simp; lia⟩
    · obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.1 h
      rcases lt_or_ge m t with h1 | h1
      · exact ⟨⟨m, by lia⟩, by simp⟩
      · rcases lt_or_ge m (2 * t) with h2 | h2
        · exact ⟨⟨2 * t - 1 - m, by lia⟩, by simp; lia⟩
        · rcases lt_or_ge m (3 * t) with h3 | h3
          · exact ⟨⟨m - 2 * t, by lia⟩, by simp; lia⟩
          · exact ⟨⟨4 * t - 1 - m, by lia⟩, by simp; lia⟩
  refine ⟨j, ?_⟩
  rw [node]
  generalize 2 * m + shift N = r at hj ⊢
  generalize 2 * j.val + shift N = s at hj ⊢
  rcases hj with h | h | h | h
  · rw [h]
  · have h1 : (r : ℝ) = N - s := by rw [eq_sub_iff_add_eq]; exact_mod_cast h
    rw [h1, show Real.pi * ((N : ℝ) - s) / N = Real.pi - Real.pi * s / N by field_simp,
      Real.cos_pi_sub]
    ring
  · rw [h, Nat.cast_add, show Real.pi * ((N : ℝ) + s) / N = Real.pi * s / N + Real.pi by
      field_simp; ring, Real.cos_add_pi]
    ring
  · have h1 : (r : ℝ) = 2 * N - s := by rw [eq_sub_iff_add_eq]; exact_mod_cast h
    rw [h1, show Real.pi * (2 * (N : ℝ) - s) / N = 2 * Real.pi - Real.pi * s / N by field_simp,
      Real.cos_two_pi_sub]

/-! ### The data of the chiral current algebra -/

omit [NeZero N] in
theorem aeval_mulVec {A : Matrix (Fin N) (Fin N) ℂ} {u : Fin N → ℂ} {μ : ℂ}
    (h : A *ᵥ u = μ • u) (p : ℂ[X]) : (aeval A p) *ᵥ u = p.eval μ • u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, ← Matrix.mulVec_mulVec, Matrix.algebraMap_eq_diagonal]
    have h1 : ∀ k : ℕ, (A ^ k) *ᵥ u = μ ^ k • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
          pow_succ']
    rw [h1, mul_smul]
    funext x
    simp [Matrix.mulVec_diagonal]

theorem sq_mulVec_wave (m : ℕ) :
    (hopMatrix N * hopMatrix N) *ᵥ wave (phase N (2 * m + shift N)) =
      (((2 * Real.cos (Real.pi * ((2 * m + shift N : ℕ) : ℝ) / N)) ^ 2 : ℝ) : ℂ) •
        wave (phase N (2 * m + shift N)) := by
  have h := hopMatrix_mulVec_wave (z := phase N (2 * m + shift N))
    (by rw [phase_pow, neg_one_pow_shift])
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, phase_add_inv, sq,
    ← Complex.ofReal_mul]

/-- **The staggering sign and the hopping matrix of the ring** satisfy the hypotheses of
`ManyBody.ChiralCurrent.Data` with `⌈N/4⌉` nodes. -/
theorem data (hN : Even N) :
    Data (FermionFock.staggering (oddSites N)) (hopMatrix N) (node N) where
  mul_self := by
    rw [FermionFock.staggering, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    split_ifs <;> simp
  anticomm := staggering_mul_hopMatrix hN
  injective := node_injective hN
  pos := node_pos hN
  annihilate := by
    refine eq_zero_of_mulVec_wave fun m hm ↦ ?_
    obtain ⟨j, hj⟩ := exists_node hN hm
    rw [aeval_mulVec (sq_mulVec_wave m), hj, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j),
      zero_smul]
    simp

/-- No projection `e_j` vanishes on the odd sites. -/
theorem proj_mul_half_ne_zero (hN : Even N) (h2 : 1 < N) (j : Fin ((N + 3) / 4)) :
    proj (hopMatrix N) (node N) j * half (FermionFock.staggering (oddSites N)) 1 ≠ 0 := by
  intro h0
  set u := wave (N := N) (phase N (2 * j.val + shift N)) with hu
  have h1 : proj (hopMatrix N) (node N) j *ᵥ u = u := by
    rw [proj, aeval_mulVec (sq_mulVec_wave j.val)]
    change (Lagrange.basis _ _ _).eval ((node N j ^ 2 : ℝ) : ℂ) • u = u
    rw [(data hN).eval_basis, ite_eq_left rfl, one_smul]
  rw [← ((data hN).commute_half_proj 1 j).eq] at h0
  have h3 := congrArg (· *ᵥ u) h0
  simp only [← Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec] at h3
  have h4 := congrFun h3 ⟨1, h2⟩
  rw [FermionFock.half_staggering, Matrix.mulVec_diagonal] at h4
  simp [oddSites, hu, wave, phase] at h4

end LGT.Z2Ring
