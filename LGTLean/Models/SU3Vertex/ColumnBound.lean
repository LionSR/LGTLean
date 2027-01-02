/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderCounts
import LGTLean.Models.SU3Vertex.LegBounds

/-!
# Bounds on the absolute column sums of the two matrices

## Setting

Let `T_s` be the determinant of the annihilators of the species `s` of bosons on the three legs of
a trivalent `SU(3)` vertex (`false` is the species `A` and `true` is `B`). On a chain of naive
kets, taken with alternating signs, let `M_s` be the matrix of `T_s T_s†` with denominators
cleared. The chain has triples `X, Y` of link quanta for the two orientations of a closed circuit,
and the determinant creator of `A` occurs `t` times.

Let `m_s(X, Y, t)` be the sum of the absolute values of a column of `M_s` (`colMass`),
`H = ∏_i (t + 3 + Σ_{k ≠ i} (X_k + Y_k))` (`unitScale`), `Z = 3 + Σ_i (X_i + Y_i)`, and
`α_A = Z + t`, `α_B = Z + 4t` (`tilt`).

## Main result

`LGT.SU3Vertex.LoopChart.colMass_bound`: for all real `X, Y ≥ 0` and `t ≥ 0`,

    m_A ≤ (H/2)² (Z + 4t)/(Z + t),   m_B ≤ (H/2)² (Z + t)/(Z + 4t).

The two quotients cancel in the product of the matrices, and `H`, `Z` are the same for all columns
of a chain. So every real eigenvalue of `M_A M_B` has absolute value at most `(H/2)⁴`
(`product_bound`).

The proof sorts the two triples (`order_counts`). The sums `m_s` and the numbers `α_s` are
symmetric in the entries of each triple, and sorting does not increase `H`. For sorted triples the
estimate is `colSlack_stages`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

variable (s b : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

/-- The numbers `α_A = Z + t` and `α_B = Z + 4t` are positive for `x, y, t ≥ 0`. -/
theorem tilt_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < tilt s x y t := by
  have hp : 0 ≤ x 0 + x 1 + x 2 + y 0 + y 1 + y 2 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1))
      (hx 2)) (hy 0)) (hy 1)) (hy 2)
  unfold tilt
  split <;> positivity

/-- The product `H` is positive for `x, y, t ≥ 0`. -/
theorem unitScale_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < unitScale x y t := by
  have hp := (controls_factors hx hy (by positivity : 0 ≤ t + 2)).pos hx hy
  exact mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)

/-- The difference `H² α_{s'} - 4 α_s m_s` does not change if the same two entries are interchanged
in `x` and in `y`. -/
theorem colSlack_joint (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colSlack s (interchange b x) (interchange b y) t = colSlack s x y t := by
  have hc : colMass s (interchange b x) (interchange b y) t = colMass s x y t := by
    rw [colMass_interchange s b hx (interchange_nonneg b hy) ht,
      colMass_symm s hx (interchange_nonneg b hy) ht, colMass_interchange s b hy hx ht,
      colMass_symm s hy hx ht]
  have hd (u : Bool) : tilt u (interchange b x) (interchange b y) t = tilt u x y t := by
    cases b <;> simp [tilt, interchange] <;> ring
  rw [colSlack, colSlack, unitScale_joint, hd, hd, hc]

/-- If `x` is nondecreasing, then `4 α_s m_s ≤ H² α_{s'}` for every `y ≥ 0`. -/
theorem colSlack_ordered (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (ho : InOrder x) :
    0 ≤ colSlack s x y t := by
  refine order_counts (P := fun v ↦ 0 ≤ colSlack s x v t) ?_ ?_ hy
  · intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := ho.exists_stages hx
    obtain ⟨w, hw, rfl⟩ := hv'.exists_stages hv
    exact colSlack_stages s hu hw ht
  · intro v hv c hc hs
    have hm : colMass s x (interchange c v) t = colMass s x v t := by
      rw [colMass_symm s hx (interchange_nonneg c hv) ht, colMass_interchange s c hv hx ht,
        colMass_symm s hv hx ht]
    have hd (u : Bool) : tilt u x (interchange c v) t = tilt u x v t := by
      cases c <;> simp [tilt, interchange] <;> ring
    have hle := unitScale_swap hx hv ht ho hc
    apply hs.trans
    rw [colSlack, colSlack, hd, hd, hm]
    exact sub_le_sub (mul_le_mul_of_nonneg_right
      (mul_self_le_mul_self (unitScale_pos hx (interchange_nonneg c hv) ht).le hle)
      (tilt_pos _ hx hv ht).le) le_rfl

/-- **Column estimate.** `4 α_s m_s ≤ H² α_{s'}` for all real `x, y, t ≥ 0`, where `s'` is the
species other than `s`. -/
theorem colMass_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    4 * tilt s x y t * colMass s x y t ≤ (unitScale x y t) ^ 2 * tilt (!s) x y t := by
  suffices h : 0 ≤ colSlack s x y t by
    simpa only [sq, show (2 + 2 : ℝ) = 4 by norm_num] using sub_nonneg.mp h
  suffices h : ∀ v : Fin 3 → ℝ, 0 ≤ v → 0 ≤ colSlack s x v t from h y hy
  refine order_counts (P := fun u ↦ ∀ v : Fin 3 → ℝ, 0 ≤ v → 0 ≤ colSlack s u v t) ?_ ?_ hx
  · exact fun _ hu ho _ hv ↦ colSlack_ordered s hu hv ht ho
  · intro u hu c _ hs v hv
    rw [← colSlack_joint s c hu hv ht]
    exact hs _ (interchange_nonneg c hv)

end LGT.SU3Vertex.LoopChart

end
