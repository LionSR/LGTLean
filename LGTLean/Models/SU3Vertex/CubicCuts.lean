/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicBands
import LGTLean.Net.CommutingPencil.InvariantSets

/-!
# The companion of the cubic matrix mixes all eigenvectors

For real numbers `a, b, c, d ≥ 0` (a term `s : Excess`) put `A(x) = x (x + a) (x + b)` and
`B(x) = (n - x) (n - x + c) (n - x + d)`. Let `C = s.cubic n ζ ρ` be the tridiagonal matrix of order
`n + 1` with the entries `C_{jj} = ζ (B(j) - A(j)) - ρ j`, `C_{j+1,j} = ζ B(j)` and
`C_{j-1,j} = -ζ A(j)`. For `ζ = 1` and `ρ = s.rho n t = (t + 1) (w + t + 2)`,
`w = 3 n + a + b + c + d`, the matrix `4 C` plus a constant is that of the cubic operator
(`cubicOperator`) in the `n + 1` naive kets of a sector of a trivalent `SU(3)` vertex with `t`
unpaired determinants.

Let `y_j = p + j`, `p = (a + b - 3 n - c - d) / 6`, be the centred coordinates of the sites,
`K = s.K n` the diagonal matrix of the `y_j`, and `H(t) = s.H n t` the matrix `C` for these `ζ, ρ`
minus the constant term `s.scalar n t` of its diagonal as a polynomial in `y_j`. With
`u = w + 2 t + 3` (`s.ratioGap n t`) and `β = s.bias n` let
`J(t) = (1 + u)/2 • K H + (1 - u)/2 • H K + (u² - 1)/2 • K² + β • K` (`s.J n t`), called the
companion of `H`.

Let `V = V_n(t) = s.basis n 1 (s.rho n t)` be the matrix of the eigenvectors of `C`, in decreasing
order of the eigenvalue and normalised by `∑ i, (-1)^i V_{ij} = (-1)^j`, and let
`Y(t) = V⁻¹ J(t) V` be the matrix of the companion in this basis (`s.partner n t`).

Main result: for `t ≥ 0` and every nonempty proper set `S` of indices there are `j ∈ S` and
`i ∉ S` with `Y_{ij} ≠ 0` (`ManyBody.CommutingPencil.Crosses`). So no such set of eigenvectors of
`H` spans a subspace invariant under `J`. As a consequence, if all off-diagonal entries of `Y` are
nonnegative, they are positive: by the double commutator `[H, [H, J]] = 6 J² + …`, a zero entry
`Y_{ij}` forces `Y_{ik} Y_{kj} = 0` for all other `k`, which gives an invariant set.

Idea of the proof. The matrix `M = s.bands n t` of `CubicBands.lean` has the same off-diagonal
entries as `J` in the eigenbasis, up to a positive factor. In the naive basis, after conjugation
with alternating signs, it has vanishing column sums, nonpositive off-diagonal entries, and no
zeros at distance one from the diagonal. For such a matrix a null vector with a positive entry is
positive everywhere. Since the entry `(i, j)` of `V⁻¹` has the strict sign `(-1)^(i+j)`, the
property passes to the eigenbasis.

Motivation: the stronger question in `docs/conjectures/seventh_casimir.md`.

## Main results

* `LGT.SU3Vertex.Excess.bands_null` — the alternating row annihilates `M`.
* `LGT.SU3Vertex.Excess.partner_crosses` — no proper nonempty set of eigenvectors is invariant.
* `LGT.SU3Vertex.Excess.partner_pos_of_nonneg` — nonnegative off-diagonal entries of `Y` are
  positive.
-/

open Matrix ManyBody.ThreeTerm ManyBody.CommutingPencil

noncomputable section

namespace LGT.SU3Vertex.Excess

variable (s : Excess) (n : ℕ) (t : ℝ)

/-- The row with entries `(-1)^i` annihilates the five-diagonal matrix `M = s.bands n t` from the
left. -/
theorem bands_null :
    (fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val) ᵥ* s.bands n t = 0 := by
  let z : Test := fun x ↦ (-1 : ℝ) ^ ⌊x - s.origin n⌋
  have zs (x : ℝ) : z (x + 1) = -z x := by
    simp [z, show x + 1 - s.origin n = x - s.origin n + 1 by ring,
      Int.floor_add_one, zpow_add₀]
  have zp (x : ℝ) : z (x - 1) = -z x := by
    rw [← neg_neg (z (x - 1)), ← zs (x - 1), sub_add_cancel]
  have ze (i : Fin (n + 1)) : z (grid n (s.origin n) i) = (-1 : ℝ) ^ i.val := by
    simp [z, grid]
  funext j
  have h := s.bands_acts n t z j
  have zs' (x : ℝ) : z (x + 2) = z x := by rw [show x + 2 = x + 1 + 1 by ring, zs, zs, neg_neg]
  have zp' (x : ℝ) : z (x - 2) = z x := by rw [show x - 2 = x - 1 - 1 by ring, zp, zp, neg_neg]
  simp only [zs, zp, zs', zp', ze, neg_add_cancel, sub_self, mul_zero, add_zero] at h
  simpa only [vecMul, dotProduct, mul_comm, Pi.zero_apply] using h

private theorem bands_entry (i j : Fin (n + 1)) (hij : i ≠ j) :
    s.bands n t i j =
      (if i.val + 1 = j.val then
        s.A j.val * s.backwardWeight n t (s.origin n + j.val) else 0) +
      (if j.val + 1 = i.val then
        s.B n j.val * s.forwardWeight n t (s.origin n + j.val) else 0) -
      (if i.val + 2 = j.val then s.A j.val * s.A (j.val - (1 : ℝ)) else 0) -
      (if j.val + 2 = i.val then s.B n j.val * s.B n (j.val + (1 : ℝ)) else 0) := by
  let z : Test := fun x ↦ if x = grid n (s.origin n) i then 1 else 0
  have he (k : Fin (n + 1)) : z (grid n (s.origin n) k) = if k = i then 1 else 0 := by
    simp [z, (grid_injective _ _).eq_iff]
  have hn : z (grid n (s.origin n) j) = 0 := by simp [he, Ne.symm hij]
  have hu (k : ℕ) : z (grid n (s.origin n) j + k) =
      if j.val + k = i.val then 1 else 0 := by
    simp [z, grid, add_assoc, ← Nat.cast_add]
  have hd (k : ℕ) : z (grid n (s.origin n) j - k) =
      if i.val + k = j.val then 1 else 0 := by
    simp only [z, grid, sub_eq_iff_eq_add, add_assoc, add_right_inj, ← Nat.cast_add,
      Nat.cast_inj, eq_comm (a := j.val)]
  have h := s.bands_acts n t z j
  have h₁ := hu 1
  have h₂ := hu 2
  have h₃ := hd 1
  have h₄ := hd 2
  push_cast at h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, hn] at h
  simp only [he] at h
  simpa [grid, show ∀ y : ℝ, s.origin n + y - 1 - s.origin n = y - 1 by intro y; ring,
    show ∀ y : ℝ, s.origin n + y + 1 - s.origin n = y + 1 by intro y; ring] using h

private theorem parity (i : ℕ) :
    (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; simp

/-- For `t ≥ 0` and `i ≠ j` the entry `(-1)^(i+j) M_{ij}` of the five-diagonal matrix is
nonpositive, and `M_{ij} ≠ 0` if `|i - j| ≤ 2`. -/
theorem bands_sign (ht : 0 ≤ t) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val * s.bands n t i j ≤ 0 ∧
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i.val + 2 = j.val ∨ j.val + 2 = i.val →
      s.bands n t i j ≠ 0) := by
  have hw := s.weights_pos n t ht (Nat.cast_nonneg (α := ℝ) j.val)
    (by exact_mod_cast (show j.val ≤ n by omega))
  rw [s.bands_entry n t i j hij]
  by_cases e₁ : i.val + 1 = j.val
  · have h := mul_pos (s.A_pos (x := j.val) (by exact_mod_cast (show 0 < j.val by omega))) hw.2
    have e : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = -1 := by
      rw [← e₁, pow_succ, ← mul_assoc, parity, one_mul]
    simp [e, e₁, show j.val + 1 ≠ i.val by omega, show i.val + 2 ≠ j.val by omega,
      show j.val + 2 ≠ i.val by omega, h.le, h.ne']
  by_cases e₂ : j.val + 1 = i.val
  · have h := mul_pos (s.B_pos n (x := j.val) (by exact_mod_cast (show j.val < n by omega))) hw.1
    have e : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = -1 := by
      rw [mul_comm, ← e₂, pow_succ, ← mul_assoc, parity, one_mul]
    simp [e, e₁, e₂, show i.val + 2 ≠ j.val by omega, show j.val + 2 ≠ i.val by omega,
      h.le, h.ne']
  by_cases e₃ : i.val + 2 = j.val
  · have hj : (1 : ℝ) < j.val := by exact_mod_cast (show 1 < j.val by omega)
    have h := mul_pos (s.A_pos (x := j.val) (by linarith)) (s.A_pos (sub_pos.mpr hj))
    have e : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [← e₃, pow_add, ← mul_assoc, parity]
      norm_num
    simp [e, e₁, e₂, e₃, show j.val + 2 ≠ i.val by omega, h.le, h.ne']
  by_cases e₄ : j.val + 2 = i.val
  · have hj : (j.val : ℝ) + 1 < n := by exact_mod_cast (show j.val + 1 < n by omega)
    have h := mul_pos (s.B_pos n (x := j.val) (by linarith)) (s.B_pos n hj)
    have e : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [mul_comm, ← e₄, pow_add, ← mul_assoc, parity]
      norm_num
    simp [e, e₁, e₂, e₃, e₄, h.le, h.ne']
  simp [e₁, e₂, e₃, e₄]

variable {t}

/-- For `t ≥ 0` every nonempty proper set `S` of indices has `j ∈ S` and `i ∉ S` with
`Y_{ij} ≠ 0`, where `Y = s.partner n t` is the companion in the ordered eigenbasis of the cubic
matrix. -/
theorem partner_crosses (ht : 0 ≤ t) : Crosses (s.partner n t) := by
  let V := s.basis n 1 (s.rho n t)
  have hv : IsUnit V := s.basis_isUnit n zero_le_one (s.rho_pos n ht)
  have hc : Crosses (s.bands n t) := by
    apply crosses_of_adjacent
    · intro j
      exact (s.bands_sign n t ht j.succ j.castSucc j.castSucc_lt_succ.ne').2 (Or.inr (Or.inl rfl))
    · intro j
      exact (s.bands_sign n t ht j.castSucc j.succ j.castSucc_lt_succ.ne).2 (Or.inl rfl)
  have he : (fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val) ᵥ* V =
      fun i : Fin (n + 1) ↦ (-1 : ℝ) ^ i.val :=
    funext (s.alternating_sum n 1 (s.rho n t))
  have hm := hc.coordinates (s.bands_null n t) (fun i ↦ parity i.val)
    (fun i j h ↦ (s.bands_sign n t ht i j h).1) hv he
    (fun i j ↦ by
      rw [← pow_add]
      exact s.inverse_pos n one_pos (s.rho_pos n ht) i j)
  apply hm.of_imp
  intro i j hij
  apply mt
  intro h
  have hh := coordinates_eigen hv (s.H_basis n ht)
  change coordinates V V (s.J n t) i j = 0 at h
  simp only [bands, map_add, map_sub, map_smul, coordinates_mul V hv V, coordinates_one hv,
    hh, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul,
    diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, h, mul_zero, add_zero, sub_zero]

/-- If `t ≥ 0` and all off-diagonal entries of `Y = s.partner n t` are nonnegative, then they are
positive. -/
theorem partner_pos_of_nonneg (ht : 0 ≤ t)
    (ha : ∀ i j, i ≠ j → 0 ≤ s.partner n t i j) :
    ∀ i j, i ≠ j → 0 < s.partner n t i j :=
  (s.diagonal_pair n ht).positive (s.partner_crosses n ht) ha

end LGT.SU3Vertex.Excess
