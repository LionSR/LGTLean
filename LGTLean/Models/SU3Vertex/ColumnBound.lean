/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.OrderCounts
import LGTLean.Models.SU3Vertex.LegBounds

/-!
# Complementary bounds on the two absolute column sums

The interchanged factors will cancel in the product. The denominators
and both tilts are constant across the chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

variable (s b : Bool) {x y : Fin 3 → ℝ} {t : ℝ}

theorem tilt_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < tilt s x y t := by
  have hp : 0 ≤ x 0 + x 1 + x 2 + y 0 + y 1 + y 2 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1))
      (hx 2)) (hy 0)) (hy 1)) (hy 2)
  unfold tilt
  split <;> positivity

theorem unitScale_pos (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < unitScale x y t := by
  have hp := (controls_factors hx hy (by positivity : 0 ≤ t + 2)).pos hx hy
  exact mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)

theorem colSlack_joint (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    colSlack s (interchange b x) (interchange b y) t = colSlack s x y t := by
  have hc : colMass s (interchange b x) (interchange b y) t = colMass s x y t := by
    rw [colMass_interchange s b hx (interchange_nonneg b hy) ht,
      colMass_symm s hx (interchange_nonneg b hy) ht, colMass_interchange s b hy hx ht,
      colMass_symm s hy hx ht]
  have hd (u : Bool) : tilt u (interchange b x) (interchange b y) t = tilt u x y t := by
    cases b <;> simp [tilt, interchange] <;> ring
  rw [colSlack, colSlack, unitScale_joint, hd, hd, hc]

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
