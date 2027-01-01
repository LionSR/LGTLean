/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Lattices.RectangularTorusHarmonic

/-!
# The winding map on binary harmonic potentials

Write `d = gcd M N`. On harmonic potentials over the field of two
elements the two seam fluxes satisfy `(M/d) H = (N/d) V`. The image
is therefore at most one-dimensional. If a period is even the image
is the full line, by the explicit patterns of
`RectangularTorusOddWinding`. Exactly half the harmonic potentials
then have nonzero winding. This remains true after fixing the value
of the potential at the origin.

The total count before fixing the value is the binary harmonic
count of arXiv:2210.03727v2, Appendix A and (B.8), (B.12), (B.16).
The subdivision by winding concerns ordinary electric flux on the
two-dimensional torus.
-/

open Finset

namespace LGT.RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- Evaluation of a binary harmonic function at the origin. -/
def origin (M N : ℕ) : harmonic M N →+ ZMod 2 where
  toFun f := f.val 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Binary harmonic functions with additive constant fixed. -/
abbrev Based (M N : ℕ) := (origin M N).ker

/-- The representative with values zero and one. -/
def lift (f : ZMod M × ZMod N → ZMod 2) (v : ZMod M × ZMod N) : ℤ := (f v).val

omit [NeZero M] [NeZero N] in
theorem lift_binary (f : ZMod M × ZMod N → ZMod 2) (v) :
    lift f v = 0 ∨ lift f v = 1 := by
  have := (f v).val_lt
  unfold lift
  omega

omit [NeZero M] [NeZero N] in
theorem lift_cast (f : ZMod M × ZMod N → ZMod 2) (v) : (lift f v : ZMod 2) = f v := by
  simp [lift]

theorem even_lift (f : harmonic M N) :
    ∀ v, Even ((rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient (lift f.val)) v) := by
  rw [← mem_harmonic_iff]
  simp only [lift_cast]
  exact f.property

private def constHarmonic (M N : ℕ) (c : ZMod 2) : harmonic M N :=
  ⟨fun _ ↦ c, by
    change ManyBody.CyclicDifference.diff (1, -1) (fun _ ↦ c) ∈
      (ManyBody.CyclicDifference.diff ((1, 1) : ZMod M × ZMod N)).ker
    exact ManyBody.CyclicDifference.mem_ker.mpr fun _ ↦ rfl⟩

/-- Fixing the value at the origin halves the count. -/
theorem card_based (M N : ℕ) [NeZero M] [NeZero N] :
    Nat.card (Based M N) * 2 = Nat.card (harmonic M N) := by
  have h : Function.Surjective (origin M N) := fun c ↦ ⟨constHarmonic M N c, rfl⟩
  simpa only [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] using
    AddSubgroup.card_ker_mul_card_of_surjective h

/-- Flux of the binary gradient across the reference seams. -/
def seam (M N : ℕ) [NeZero M] [NeZero N] :
    (ZMod M × ZMod N → ZMod 2) →+ ZMod 2 × ZMod 2 where
  toFun f := windings (fun e ↦ f ((rectangularTorus M N).src e) -
    f ((rectangularTorus M N).dst e))
  map_zero' := by simp [windings]
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext e
    simp only [Pi.add_apply]
    abel

/-- The two residues agree with those of any integer lift. -/
theorem seam_cast (φ : ZMod M × ZMod N → ℤ) :
    seam M N (fun v ↦ (φ v : ZMod 2)) =
      let w := windings ((rectangularTorus M N).intGradient φ)
      ((w.1 : ZMod 2), (w.2 : ZMod 2)) := by
  simp only [seam, windings, Lattice.intGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Int.cast_sum, Int.cast_sub]

theorem seam_ne_zero_iff (φ : ZMod M × ZMod N → ℤ) :
    seam M N (fun v ↦ (φ v : ZMod 2)) ≠ 0 ↔
      ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient φ) ≠ a + a := by
  rw [seam_cast]
  generalize windings ((rectangularTorus M N).intGradient φ) = w
  simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    ZMod.intCast_eq_zero_iff_even, Prod.fst_add, Prod.snd_add]
  constructor
  · exact fun h a ha ↦ h ⟨⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩⟩
  · rintro h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact h (i, j) ⟨hi, hj⟩

omit [NeZero M] in
private theorem sum_blocks (f : ZMod M → ZMod 2) (k : ℕ) {c : ZMod 2}
    (h : ∀ x, ∑ i ∈ range k, f (x + i) = c) (a : ℕ) :
    ∑ i ∈ range (a * k), f i = (a : ZMod 2) * c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [Nat.cast_add, h]

/-- Read the same row of corner differences in blocks of lengths
`M` and `N`. The result is a linear relation on the two windings. -/
theorem seam_relation (f : harmonic M N) :
    ((M / M.gcd N : ℕ) : ZMod 2) * (seam M N f.val).1 =
      ((N / M.gcd N : ℕ) : ZMod 2) * (seam M N f.val).2 := by
  let φ := lift f.val
  have he : seam M N f.val =
      let w := windings ((rectangularTorus M N).intGradient φ)
      ((w.1 : ZMod 2), (w.2 : ZMod 2)) := by
    simpa only [φ, lift_cast] using seam_cast φ
  have hh := sum_blocks (fun x ↦ corner φ x 0) N
    (fun x ↦ sum_corner_horizontal φ (even_lift f) x 0) (M / M.gcd N)
  have hv := sum_blocks (fun x ↦ corner φ x 0) M
    (fun x ↦ sum_corner_vertical φ (even_lift f) x 0) (N / M.gcd N)
  have hx : M / M.gcd N * N = N / M.gcd N * M := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left N (NeZero.pos M))
    rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left M N),
      mul_right_comm (N / M.gcd N) M, Nat.div_mul_cancel (Nat.gcd_dvd_right M N), mul_comm]
  rw [hx] at hh
  rw [he]
  exact hh.symm.trans hv

/-- There is just one possible nonzero pair of seam parities. -/
theorem seam_eq_of_ne_zero (f : harmonic M N) (hf : seam M N f.val ≠ 0) :
    seam M N f.val = ((↑(N / M.gcd N) : ZMod 2), (↑(M / M.gcd N) : ZMod 2)) := by
  have he : ¬(((N / M.gcd N : ℕ) : ZMod 2) = 0 ∧ ((M / M.gcd N : ℕ) : ZMod 2) = 0) := by
    rw [ZMod.natCast_eq_zero_iff_even, ZMod.natCast_eq_zero_iff_even]
    exact reduced_parity M N
  exact (show ∀ m n : ZMod 2, ∀ v : ZMod 2 × ZMod 2, ¬(n = 0 ∧ m = 0) →
    m * v.1 = n * v.2 → v ≠ 0 → v = (n, m) by decide) _ _ _ he (seam_relation f) hf

/-- Subtracting the value at the origin leaves the seam flux unchanged. -/
theorem exists_based (f : harmonic M N) : ∃ g : Based M N,
    seam M N g.val.val = seam M N f.val ∧ ∀ v, g.val.val v = f.val v - f.val 0 := by
  let c := constHarmonic M N (f.val 0)
  have hc : seam M N c.val = 0 := by simp [seam, c, constHarmonic, windings]
  refine ⟨⟨f - c, show f.val 0 - f.val 0 = 0 from sub_self _⟩, ?_, fun _ ↦ rfl⟩
  change seam M N (f.val - c.val) = _
  rw [map_sub, hc, sub_zero]

/-- A nonzero winding occurs for based functions precisely when at
least one period is even. -/
theorem exists_seam_ne_zero_iff (M N : ℕ) [NeZero M] [NeZero N] :
    (∃ f : Based M N, seam M N f.val.val ≠ 0) ↔ Even M ∨ Even N := by
  constructor
  · rintro ⟨f, hf⟩
    refine even_of_odd_winding (even_lift f.val) ?_
    rw [← seam_ne_zero_iff]
    simpa only [lift_cast] using hf
  · intro h
    obtain ⟨φ, _, hd, ho⟩ := (exists_odd_winding_iff M N).mpr h
    obtain ⟨g, hg, _⟩ := exists_based ⟨_, (mem_harmonic_iff φ).mpr hd⟩
    exact ⟨g, hg.symm ▸ (seam_ne_zero_iff φ).mpr ho⟩

/-- Exactly half the based harmonic functions have an odd winding,
as soon as this is possible. They number `2^(2*gcd M N - 2)`. -/
theorem card_seam_ne_zero (h : Even M ∨ Even N) :
    Nat.card {f : Based M N // seam M N f.val.val ≠ 0} =
      2 ^ (2 * M.gcd N - 2) := by
  let ρ := fun f : Based M N ↦ seam M N f.val.val
  obtain ⟨u, hu⟩ := (exists_seam_ne_zero_iff M N).mpr h
  have ha (v : Based M N) (hv : ρ v ≠ 0) : ρ v = ρ u :=
    (seam_eq_of_ne_zero v.val hv).trans (seam_eq_of_ne_zero u.val hu).symm
  let e : {f : Based M N // ρ f = 0} ≃ {f : Based M N // ρ f ≠ 0} :=
    { toFun := fun f ↦ ⟨f.val + u, by
        change seam M N (f.val.val.val + u.val.val) ≠ 0
        rw [map_add, show seam M N f.val.val.val = 0 from f.property, zero_add]
        exact hu⟩
      invFun := fun f ↦ ⟨f.val - u, by
        change seam M N (f.val.val.val - u.val.val) = 0
        rw [map_sub, sub_eq_zero]
        exact ha _ f.property⟩
      left_inv := fun f ↦ Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun f ↦ Subtype.ext (sub_add_cancel _ _) }
  have hn := Nat.card_congr (Equiv.sumCompl (fun f : Based M N ↦ ρ f = 0))
  rw [Nat.card_sum, Nat.card_congr e] at hn
  have hh := card_based M N
  rw [← hn, card_harmonic_even h] at hh
  have hd := Nat.gcd_pos_of_pos_left N (NeZero.pos M)
  have he : 2 ^ (2 * M.gcd N) = (2 : ℕ) ^ (2 * M.gcd N - 2) * 2 ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [he] at hh
  change (Nat.card {f : Based M N // ρ f ≠ 0} + Nat.card {f : Based M N // ρ f ≠ 0}) *
    2 = 2 ^ (2 * M.gcd N - 2) * 2 ^ 2 at hh
  change Nat.card {f : Based M N // ρ f ≠ 0} = _
  omega

end LGT.RectangularTorus
