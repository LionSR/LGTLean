/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.HalfIntegralFlux
import LGTLean.Gauge.Lattices.RectangularTorusSeams
import LGTLean.Gauge.Lattices.SquareTorusWindings

/-!
# Static charges modulo integer Laplacians

Take the classes of integral charges modulo the integer Laplacian.
A class killed by two has the form `Δφ/2` with `φ` integral. Reduce
`φ - φ(0)` modulo two. The result is a binary harmonic function vanishing
at the origin and determines the class uniquely. The converse map uses
the representative with values zero and one.

This identifies the two-torsion of the graph Jacobian, with the
constant removed from the harmonic functions of arXiv:2210.03727v2,
Appendix A. The result here keeps the actual integral charges. In
particular, adding an integer Laplacian leaves the winding obstruction
unchanged.
-/

namespace LGT.RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N]
  {q φ : ZMod M × ZMod N → ℤ}

/-- The representative obtained by taking the half-Laplacian of a
binary lift with value zero at the origin. -/
def charge (f : Based M N) (v : ZMod M × ZMod N) : ℤ :=
  (rectangularTorus M N).divergence
    ((rectangularTorus M N).intGradient (lift f.val.val)) v / 2

theorem twice_charge (f : Based M N) (v : ZMod M × ZMod N) :
    (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient (lift f.val.val)) v = 2 * charge f v := by
  obtain ⟨k, hk⟩ := even_lift f.val v
  unfold charge
  omega

/-- On a square lattice of arbitrary aspect ratio the canonical
representative has at most two units of charge on each site. -/
theorem abs_charge_le (f : Based M N) (v) : |charge f v| ≤ 2 := by
  obtain ⟨x, y⟩ := v
  have he := twice_charge f (x, y)
  rw [divergence_apply] at he
  simp only [Lattice.intGradient, sub_add_cancel] at he
  have hh (v) : 0 ≤ lift f.val.val v ∧ lift f.val.val v ≤ 1 := by
    rcases lift_binary f.val.val v with h | h <;> omega
  have := hh (x, y)
  have := hh (x + 1, y)
  have := hh (x - 1, y)
  have := hh (x, y + 1)
  have := hh (x, y - 1)
  rw [abs_le]
  omega

private theorem eq_const_of_gradient_eq {ψ : ZMod M × ZMod N → ℤ}
    (h : (rectangularTorus M N).intGradient φ = (rectangularTorus M N).intGradient ψ)
    (v : ZMod M × ZMod N) : φ v - ψ v = φ 0 - ψ 0 := by
  let f := φ - ψ
  have hc (e) : f ((rectangularTorus M N).dst e) = f ((rectangularTorus M N).src e) := by
    have hh := congrFun h e
    simp only [f, Pi.sub_apply, Lattice.intGradient] at hh ⊢
    omega
  obtain ⟨x, y⟩ := v
  exact (Z2.apply_eq_apply_zero_of_add_one (fun i ↦ f (i, y))
    (fun i ↦ hc ((i, y), false)) x).trans
      (Z2.apply_eq_apply_zero_of_add_one (fun j ↦ f (0, j)) (fun j ↦ hc ((0, j), true)) y)

/-- Every potential for twice the charge reduces to the same based
binary potential. -/
theorem charge_reduction
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v = 2 * q v)
    {f : Based M N} {p : ZMod M × ZMod N → ℤ}
    (hp : q = charge f + (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient p)) (v) :
    f.val.val v = (φ v : ZMod 2) - (φ 0 : ZMod 2) := by
  let T := rectangularTorus M N
  let ψ := fun v ↦ lift f.val.val v + 2 * p v
  have he : T.intGradient ψ = T.intGradient (lift f.val.val) +
      (T.intGradient p + T.intGradient p) := by
    ext e
    simp only [ψ, Lattice.intGradient, Pi.add_apply]
    ring
  have hg : T.divergence (T.intGradient φ) = T.divergence (T.intGradient ψ) := by
    ext x
    rw [hd, hp, he, Lattice.divergence_add, Lattice.divergence_add, twice_charge, Pi.add_apply]
    ring
  have hh := eq_const_of_gradient_eq (T.intGradient_eq_of_divergence hg) v
  have h0 : f.val.val 0 = 0 := f.property
  have hl := congrArg (Int.cast (R := ZMod 2)) hh
  simp only [ψ, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, lift_cast, h0,
    show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero, sub_zero] at hl
  exact eq_sub_iff_add_eq.mpr (by rw [sub_eq_iff_eq_add.mp hl, add_comm])

/-- Each charge killed by two modulo integer Laplacians has one and
only one representative indexed by a based binary harmonic potential. -/
theorem existsUnique_charge
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v = 2 * q v) :
    ∃! f : Based M N, ∃ p, q = charge f + (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient p) := by
  obtain ⟨f, _, hf⟩ := exists_based ⟨_, (mem_harmonic_iff φ).mpr
    (fun v ↦ ⟨q v, by rw [hd, two_mul]⟩)⟩
  let p := fun v ↦ (φ v - φ 0 - lift f.val.val v) / 2
  have hh (v) : φ v = φ 0 + lift f.val.val v + 2 * p v := by
    have he : ((φ v - φ 0 - lift f.val.val v : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, lift_cast, hf]
      exact sub_self _
    obtain ⟨k, hk⟩ := ZMod.intCast_eq_zero_iff_even.mp he
    unfold p
    omega
  refine ⟨f, ⟨p, ?_⟩, ?_⟩
  · let T := rectangularTorus M N
    have he : T.intGradient φ =
        T.intGradient (lift f.val.val) + (T.intGradient p + T.intGradient p) := by
      ext e
      simp only [Lattice.intGradient, Pi.add_apply]
      rw [hh (T.src e), hh (T.dst e)]
      ring
    funext v
    have ha := hd v
    rw [he, Lattice.divergence_add, Lattice.divergence_add, twice_charge] at ha
    simp only [T, Pi.add_apply] at ha ⊢
    omega
  · rintro g ⟨r, hr⟩
    exact Subtype.ext (Subtype.ext (funext fun v ↦ (charge_reduction hd hr v).trans (hf v).symm))

/-- The two winding parities depend only on the class of the charge. -/
theorem seam_of_charge
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient φ) v = 2 * q v)
    {f : Based M N} {p : ZMod M × ZMod N → ℤ}
    (hp : q = charge f + (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient p)) :
    seam M N f.val.val = seam M N (fun v ↦ (φ v : ZMod 2)) := by
  simp only [seam, AddMonoidHom.coe_mk, ZeroHom.coe_mk, charge_reduction hd hp,
    sub_sub_sub_cancel_right]

end LGT.RectangularTorus
