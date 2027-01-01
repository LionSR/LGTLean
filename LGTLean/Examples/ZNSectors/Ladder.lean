/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The ground states of the sectors of a `ℤ_N` gauge theory on a ladder at strong coupling

arXiv:2208.04182, `main.tex`, considers the pure `ℤ_N` gauge theory on a ladder of `L` plaquettes,
periodic along the legs, with the electric term `-λ ∑_i (V↑_i + V↓_i + V⁰_i + h.c.)`. The sector
`n` has `V↑_i V↓_i = ω^n`. By the duality with a clock chain in a field proportional to
`cos (πn/N)` the source concludes, lines 376–380: "For `n` even, this is just a permutation of the
eigenvalues […] for `n` odd we obtain that the lowest energy state is no longer unique. In fact it
is doubly degenerate. This means that for `λ → ∞` […] we expect an ordered phase with a doubly
degenerate ground state." It then treats `N = 2, 3, 4`.

This file counts the configurations of least electric energy in every sector. For `n ≠ N/2` the
number is `1` or `2` according to the parity of the representative of `n` in `(-N/2, N/2]`
(`ncard_minimizers`). For even `N` this is the parity of `n`, as in the source. For odd `N` it is
not: for `N = 5` there is one state in the sector `n = 3` and there are two in the sector `n = 4`
(`ncard_minimizers_five_three`, `ncard_minimizers_five_four`).
-/

open Finset

noncomputable section

namespace LGT.ZNSectors

variable {N L : ℕ}

/-- A configuration of electric fluxes on the ladder: the exponents of `V↑_i`, `V↓_i` and `V⁰_i`. -/
structure LadderFlux (N L : ℕ) where
  /-- The upper leg, right of the rung `i`. -/
  up : ZMod L → ZMod N
  /-- The lower leg, right of the rung `i`. -/
  down : ZMod L → ZMod N
  /-- The rung `i`. -/
  rung : ZMod L → ZMod N

/-- The Gauss law at the two ends of every rung, eq. (gauss_operators) of the source, in the
sector `n`. -/
def LadderFlux.InSector (c : LadderFlux N L) (n : ZMod N) : Prop :=
  (∀ i, c.up i - c.up (i - 1) - c.rung i = 0) ∧ (∀ i, c.down i + c.rung i - c.down (i - 1) = 0) ∧
    ∀ i, c.up i + c.down i = n

/-- `cos (2πa/N)`, half of `V + V†`. -/
def cosine (a : ZMod N) : ℝ := Real.cos (2 * Real.pi * a.valMinAbs / N)

/-- The electric energy in units of `λ`. -/
def LadderFlux.energy [NeZero L] (c : LadderFlux N L) : ℝ :=
  -∑ i, 2 * (cosine (c.up i) + cosine (c.down i) + cosine (c.rung i))

/-- The configurations of least electric energy in the sector `n`. -/
def minimizers (N L : ℕ) [NeZero L] (n : ZMod N) : Set (LadderFlux N L) :=
  {c | c.InSector n ∧ ∀ c' : LadderFlux N L, c'.InSector n → c.energy ≤ c'.energy}

variable [NeZero N]

lemma cosine_intCast (j : ℤ) : cosine (j : ZMod N) = Real.cos (2 * Real.pi * j / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ j - (j : ZMod N).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.coe_valMinAbs, sub_self]
  have h : (j : ℝ) = ((j : ZMod N).valMinAbs : ℝ) + N * k := by
    have : j = (j : ZMod N).valMinAbs + N * k := by linear_combination hk
    exact_mod_cast this
  rw [cosine, h, show 2 * Real.pi * (((j : ZMod N).valMinAbs : ℝ) + N * k) / N =
    2 * Real.pi * ((j : ZMod N).valMinAbs : ℝ) / N + k * (2 * Real.pi) by field_simp,
    Real.cos_add_int_mul_two_pi]

lemma cosine_zero : cosine (0 : ZMod N) = 1 := by simp [cosine]

lemma cosine_le_one (a : ZMod N) : cosine a ≤ 1 := Real.cos_le_one _

/-- `cos (2πa/N) = 1` only for `a = 0`. -/
lemma eq_zero_of_cosine_eq_one {a : ZMod N} (h : cosine a = 1) : a = 0 := by
  sorry

/-- The two legs of a plaquette in the sector `k`. -/
lemma legs (j k : ℤ) : cosine (j : ZMod N) + cosine ((k : ZMod N) - (j : ZMod N)) =
    2 * Real.cos (Real.pi * k / N) * Real.cos (Real.pi * |2 * j - k| / N) := by
  have e : cosine ((k : ZMod N) - (j : ZMod N)) = Real.cos (2 * Real.pi * (k - j : ℤ) / N) := by
    rw [← cosine_intCast]; push_cast; rfl
  rw [cosine_intCast, e, Real.cos_add_cos]
  have h : Real.cos (Real.pi * |2 * (j : ℝ) - k| / N) =
      Real.cos (Real.pi * (2 * j - k) / N) := by
    rcases abs_choice (2 * (j : ℝ) - k) with h | h <;> rw [h]
    rw [← Real.cos_neg]; congr 1; ring
  rw [show ((|2 * j - k| : ℤ) : ℝ) = |2 * (j : ℝ) - k| by push_cast; rfl, h]
  congr 2
  · congr 1; push_cast; ring
  · push_cast; ring

/-- Every residue has a representative `j` with `|2j - k| ≤ N`. -/
lemma exists_rep (m : ZMod N) (k : ℤ) : ∃ j : ℤ, (j : ZMod N) = m ∧ |2 * j - k| ≤ N := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective m
  -- shift by a multiple of `N`
  refine ⟨j - N * ((2 * j - k + N) / (2 * N)), by push_cast; simp [hj], ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * j - k + N) (2 * N)
  have h2 := Int.emod_nonneg (2 * j - k + N) (by omega : (2 * (N : ℤ)) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * j - k + N) (by omega : 0 < 2 * (N : ℤ))
  rw [abs_le]
  constructor <;> linarith

/-- The parity of the sector as a number. -/
def parityOf (k : ℤ) : ℤ := if Even k then 0 else 1

lemma parityOf_le (j k : ℤ) : parityOf k ≤ |2 * j - k| := by
  rw [parityOf]
  split_ifs with h
  · exact abs_nonneg _
  · refine Int.one_le_abs fun h' ↦ h ⟨j, by omega⟩

/-- The least energy of the legs is attained at the residues with the least `|2j - k|`. -/
lemma legs_le {k : ℤ} (hk : 2 * |k| < N) (m : ZMod N) :
    cosine m + cosine ((k : ZMod N) - m) ≤
      2 * Real.cos (Real.pi * k / N) * Real.cos (Real.pi * parityOf k / N) ∧
    (cosine m + cosine ((k : ZMod N) - m) =
      2 * Real.cos (Real.pi * k / N) * Real.cos (Real.pi * parityOf k / N) ↔
        ∃ j : ℤ, (j : ZMod N) = m ∧ |2 * j - k| = parityOf k) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi * k / N) := by
    have h1 : 2 * |(k : ℝ)| < N := by exact_mod_cast hk
    have h2 : |Real.pi * k / N| < Real.pi / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hN, div_lt_iff₀ hN]
      nlinarith
    exact Real.cos_pos_of_mem_Ioo (abs_lt.1 h2)
  have hp0 : 0 ≤ parityOf k := by rw [parityOf]; split_ifs <;> norm_num
  -- the cosine is strictly decreasing in `|2j - k|`
  have hle {j : ℤ} (h : |2 * j - k| ≤ N) :
      Real.cos (Real.pi * |2 * j - k| / N) ≤ Real.cos (Real.pi * parityOf k / N) ∧
        (Real.cos (Real.pi * |2 * j - k| / N) = Real.cos (Real.pi * parityOf k / N) →
          |2 * j - k| = parityOf k) := by
    have h1 := parityOf_le j k
    have hmem (a : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ N) : Real.pi * a / N ∈ Set.Icc 0 Real.pi := by
      have h0' : (0 : ℝ) ≤ a := by exact_mod_cast h0
      have h1' : (a : ℝ) ≤ N := by exact_mod_cast h1
      exact ⟨by positivity, by rw [div_le_iff₀ hN]; nlinarith⟩
    have ha := hmem _ (abs_nonneg (2 * j - k)) h
    have hb := hmem _ hp0 (h1.trans h)
    refine ⟨Real.strictAntiOn_cos.antitoneOn hb ha ?_, fun h2 ↦ ?_⟩
    · have : (parityOf k : ℝ) ≤ ((|2 * j - k| : ℤ) : ℝ) := by exact_mod_cast h1
      gcongr
    · have h3 := Real.injOn_cos ha hb h2
      rw [div_left_inj' hN.ne'] at h3
      exact_mod_cast mul_left_cancel₀ hpi.ne' h3
  obtain ⟨j, rfl, hj⟩ := exists_rep m k
  rw [legs]
  refine ⟨mul_le_mul_of_nonneg_left (hle hj).1 (by positivity), fun h ↦ ?_, ?_⟩
  · exact ⟨j, rfl, (hle hj).2 (mul_left_cancel₀ (by positivity) h)⟩
  · rintro ⟨i, hi, h⟩
    rw [← legs, ← hi, legs, h]

/-- The flux with constant legs and empty rungs. -/
def constantFlux (L : ℕ) (n m : ZMod N) : LadderFlux N L := ⟨fun _ ↦ m, fun _ ↦ n - m, fun _ ↦ 0⟩

omit [NeZero N] in
lemma constantFlux_inSector (n m : ZMod N) : (constantFlux L n m).InSector n :=
  ⟨fun _ ↦ by simp [constantFlux], fun _ ↦ by simp [constantFlux],
    fun _ ↦ by simp [constantFlux]⟩

/-- The configurations of least energy have constant legs. -/
lemma minimizers_eq [NeZero L] {k : ℤ} (hk : 2 * |k| < N) : minimizers N L (k : ZMod N) =
    constantFlux L (k : ZMod N) '' {m | ∃ j : ℤ, (j : ZMod N) = m ∧ |2 * j - k| = parityOf k} := by
  set M := 2 * Real.cos (Real.pi * k / N) * Real.cos (Real.pi * parityOf k / N) with hM
  -- a residue with the least energy
  obtain ⟨m₀, hm₀⟩ : ∃ m : ZMod N, ∃ j : ℤ, (j : ZMod N) = m ∧ |2 * j - k| = parityOf k := by
    rcases Int.even_or_odd' k with ⟨j, h | h⟩
    · exact ⟨_, j, rfl, by rw [parityOf, ite_eq_left ⟨j, by omega⟩]; simp [h]⟩
    · refine ⟨_, j, rfl, ?_⟩
      rw [parityOf, ite_eq_right (Int.not_even_iff_odd.2 ⟨j, h⟩), h]; norm_num
  have hterm (c : LadderFlux N L) (hc : c.InSector k) (i : ZMod L) :
      cosine (c.up i) + cosine (c.down i) + cosine (c.rung i) ≤ M + 1 := by
    have : c.down i = k - c.up i := by rw [← hc.2.2 i]; ring
    rw [this]
    exact add_le_add (legs_le hk _).1 (cosine_le_one _)
  have hconst {m : ZMod N} (hm : ∃ j : ℤ, (j : ZMod N) = m ∧ |2 * j - k| = parityOf k) :
      (constantFlux L (k : ZMod N) m).energy = -∑ _i : ZMod L, 2 * (M + 1) := by
    simp only [LadderFlux.energy, constantFlux, cosine_zero, (legs_le hk m).2.2 hm, hM]
  have hge (c : LadderFlux N L) (hc : c.InSector k) : -∑ _i : ZMod L, 2 * (M + 1) ≤ c.energy :=
    neg_le_neg (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm c hc i) zero_le_two)
  ext c
  constructor
  · rintro ⟨hc, hmin⟩
    have h1 := (hmin _ (constantFlux_inSector _ m₀)).antisymm ((hconst hm₀).le.trans (hge c hc))
    rw [hconst hm₀, LadderFlux.energy, neg_inj, sum_eq_sum_iff_of_le fun i _ ↦
      mul_le_mul_of_nonneg_left (hterm c hc i) zero_le_two] at h1
    have h2 (i : ZMod L) : cosine (c.up i) + cosine (k - c.up i) = M ∧ c.rung i = 0 := by
      have h3 := mul_left_cancel₀ two_ne_zero (h1 i (mem_univ i))
      have h4 : c.down i = k - c.up i := by rw [← hc.2.2 i]; ring
      rw [h4] at h3
      have h5 := (legs_le hk (c.up i)).1
      have h6 := cosine_le_one (c.rung i)
      exact ⟨by linarith, eq_zero_of_cosine_eq_one (by linarith)⟩
    have h3 (i : ZMod L) : c.up (i + 1) = c.up i := by
      have := hc.1 (i + 1)
      rwa [(h2 _).2, sub_zero, add_sub_cancel_right, sub_eq_zero] at this
    have h4 (i : ZMod L) : c.up i = c.up 0 := by
      have key (n : ℕ) : c.up n = c.up 0 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, h3, ih]
      rw [← ZMod.natCast_zmod_val i]; exact key _
    refine ⟨c.up 0, (legs_le hk _).2.1 (h2 0).1, ?_⟩
    obtain ⟨up, down, rung⟩ := c
    simp only [constantFlux, LadderFlux.mk.injEq]
    refine ⟨funext fun i ↦ (h4 i).symm, funext fun i ↦ ?_, funext fun i ↦ ((h2 i).2).symm⟩
    have h5 : up i = up 0 := h4 i
    have h6 : up i + down i = k := hc.2.2 i
    rw [← h6, h5]; ring
  · rintro ⟨m, hm, rfl⟩
    exact ⟨constantFlux_inSector _ _, fun c hc ↦ (hconst hm).le.trans (hge c hc)⟩

/-- **The number of ground states of a sector at strong coupling**, for every `N`, `L` and every
`n ≠ N/2`: one if the representative of `n` in `(-N/2, N/2]` is even, two if it is odd. -/
theorem ncard_minimizers [NeZero L] (n : ZMod N) (hn : 2 * n.valMinAbs ≠ N) :
    (minimizers N L n).ncard = if Even n.valMinAbs then 1 else 2 := by
  set k := n.valMinAbs with hkdef
  have hk : 2 * |k| < N := by
    have h1 := (ZMod.valMinAbs_mem_Ioc n)
    rw [← hkdef, Set.mem_Ioc] at h1
    rcases abs_cases k with h | h <;> omega
  have hnk : n = (k : ZMod N) := (ZMod.coe_valMinAbs n).symm
  rw [hnk, minimizers_eq hk, Set.ncard_image_of_injective _ fun a b h ↦
    congrFun (congrArg LadderFlux.up h) 0]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    refine Set.ncard_eq_one.2 ⟨(j : ZMod N), Set.ext fun m ↦ ?_⟩
    simp only [parityOf, ite_eq_left (show Even k from ⟨j, hj⟩), abs_eq_zero, Set.mem_setOf_eq,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl, hi⟩; congr 1; omega
    · rintro rfl; exact ⟨j, rfl, by omega⟩
  · obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 h
    refine Set.ncard_eq_two.2 ⟨(j : ZMod N), ((j + 1 : ℤ) : ZMod N), fun h' ↦ ?_,
      Set.ext fun m ↦ ?_⟩
    · -- the two residues are different, as `N ≥ 3`
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, add_sub_cancel_left] at h'
      have := Int.le_of_dvd one_pos h'
      rcases abs_cases k with h2 | h2 <;> omega
    · simp only [parityOf, ite_eq_right h, Set.mem_setOf_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl, hi⟩
        rcases (abs_eq zero_le_one).1 hi with h1 | h1
        · right; congr 1; omega
        · left; congr 1; omega
      · rintro (rfl | rfl)
        · exact ⟨j, rfl, by rw [hj]; norm_num⟩
        · exact ⟨j + 1, rfl, by rw [hj, show 2 * (j + 1) - (2 * j + 1) = 1 by ring]; norm_num⟩

/-- **The rule of the source fails for `N = 5`**: the sector `n = 3` is odd, with one ground
state. -/
theorem ncard_minimizers_five_three [NeZero L] : (minimizers 5 L 3).ncard = 1 := by
  have h : (3 : ZMod 5).valMinAbs = -2 := by decide
  rw [ncard_minimizers 3 (by rw [h]; norm_num), h]; decide

/-- The sector `n = 4` of `N = 5` is even, with two ground states. -/
theorem ncard_minimizers_five_four [NeZero L] : (minimizers 5 L 4).ncard = 2 := by
  have h : (4 : ZMod 5).valMinAbs = -1 := by decide
  rw [ncard_minimizers 4 (by rw [h]; norm_num), h]; decide

end LGT.ZNSectors
