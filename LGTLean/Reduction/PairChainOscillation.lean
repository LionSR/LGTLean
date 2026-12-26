/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ArcWeight
import LGTLean.Reduction.MatchingSum
import LGTLean.Reduction.PairChain
import LGTLean.Reduction.StringOscillation
import LGTLean.Reduction.TwoLevelSupersolution

/-!
# The frequency of the oscillation of a string of quarks with one colour

On the chain of `LGTLean/Reduction/PairChain.lean`, with `k = 2 m + 1 ≥ 3` links, the string breaks
and forms again at the resonance `2 M ≈ k a`, with a frequency `Ω` that satisfies

`θ₀ (θ₀ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ M (7 θ / M)^k`

(`LGT.PairChain.exists_oscillation`). Both bounds have the mass `M` in the denominator for each hop,
so the frequency is known up to a factor `C^k`, also in its dependence on the length.

**The upper bound.** The amplitude of a configuration is bounded by the sum over all perfect
matchings of its quarks at even sites with those at odd sites of the product of the weights
`LGT.ArcWeight.weight` of the pairs (`LGT.PairChain.amplitude`), a permanent. The separate pairs in
an intermediate state are independent: the energy of a configuration is at least the sum of the
energies of the pairs of any matching (`LGT.PairChain.energy_ge_matching`). A hop that creates two
quarks either adds a pair of neighbours or replaces one pair by two, by the expansion of the
permanent. So the inequality `(H - E) f ≥ 0` (`LGT.PairChain.amplitude_super`) reduces to one for a
single pair, `LGT.ArcWeight.IsNear.sum_shift_le`. No order of perturbation theory is singled out.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

namespace LGT

namespace PairChain

open ArcWeight TwoLevel

noncomputable section

variable {k m : ℕ}

/-! ### The quarks at even and at odd sites -/

/-- Whether there is a quark at the site `v`. -/
def Occ (d : Fin (k + 1) → Bool) (v : ℕ) : Prop := ∃ h : v < k + 1, d ⟨v, h⟩ = true

instance (d : Fin (k + 1) → Bool) (v : ℕ) : Decidable (Occ d v) := by unfold Occ; infer_instance

theorem occ_iff (d : Fin (k + 1) → Bool) (v : Fin (k + 1)) : Occ d v ↔ d v = true :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.is_lt, h⟩⟩

/-- The quarks at the sites `2 i`. -/
def evens (m : ℕ) (d : Fin (k + 1) → Bool) : Finset ℕ := {i ∈ range (m + 1) | Occ d (2 * i)}

/-- The quarks at the sites `2 j + 1`. -/
def odds (m : ℕ) (d : Fin (k + 1) → Bool) : Finset ℕ := {j ∈ range (m + 1) | Occ d (2 * j + 1)}

theorem occ_flip (e : Fin k) (d : Fin (k + 1) → Bool) (v : ℕ) (hv : v < k + 1) :
    Occ (flip e d) v ↔ if v = e ∨ v = e + 1 then ¬Occ d v else Occ d v := by
  have h1 := occ_iff (flip e d) ⟨v, hv⟩
  have h2 := occ_iff d ⟨v, hv⟩
  simp only at h1 h2
  rw [h1, h2, flip]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

variable {d : Fin (2 * m + 1 + 1) → Bool}

theorem mem_evens {i : ℕ} : i ∈ evens m d ↔ Occ d (2 * i) := by
  rw [evens, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, -⟩
  omega

theorem mem_odds {j : ℕ} : j ∈ odds m d ↔ Occ d (2 * j + 1) := by
  rw [odds, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨h, -⟩
  omega

theorem occ_lt {v : ℕ} (h : Occ d v) : v < 2 * m + 2 := h.1

/-- A sum over the sites is one over the even and the odd sites. -/
theorem sum_occ {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ v : Fin (2 * m + 1 + 1), (if d v = true then g v else 0) =
      ∑ i ∈ evens m d, g (2 * i) + ∑ j ∈ odds m d, g (2 * j + 1) := by
  have h1 : ∑ v : Fin (2 * m + 1 + 1), (if d v = true then g v else 0) =
      ∑ v ∈ range (2 * m + 1 + 1), if Occ d v then g v else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun v ↦ if Occ d v then g v else 0)]
    exact sum_congr rfl fun v _ ↦ by simp only [occ_iff]
  have h2 : ∀ n : ℕ, ∀ G : ℕ → M, ∑ v ∈ range (2 * n), G v =
      ∑ i ∈ range n, G (2 * i) + ∑ i ∈ range n, G (2 * i + 1) := fun n G ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, sum_range_succ]
      abel
  rw [h1, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, h2, evens, odds, sum_filter, sum_filter]

theorem number_eq : number d = #(evens m d) + #(odds m d) := by
  have h1 := sum_occ (d := d) fun _ ↦ 1
  simp only [sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id] at h1
  exact h1

theorem charge_eq (e : ℕ) : charge d e = ∑ i ∈ evens m d, (if 2 * i ≤ e then 1 else 0) -
    ∑ j ∈ odds m d, (if 2 * j + 1 ≤ e then 1 else 0) := by
  have h1 := sum_occ (d := d) fun v ↦ if v ≤ e then (-1 : ℤ) ^ v else 0
  have h2 : charge d e = ∑ v : Fin (2 * m + 1 + 1), if d v = true then
      (if (v : ℕ) ≤ e then (-1 : ℤ) ^ (v : ℕ) else 0) else 0 :=
    sum_congr rfl fun v _ ↦ by split_ifs <;> tauto
  rw [h2, h1, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [pow_mul]
    simp
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, pow_mul]
    split_ifs <;> simp

/-- The links between two sites. -/
theorem sum_between {p q n : ℕ} (hp : p ≤ n) (hq : q ≤ n) :
    ∑ e ∈ range n, |(if p ≤ e then (1 : ℤ) else 0) - if q ≤ e then 1 else 0| = len p q := by
  have h1 : ∀ e ∈ range n, |(if p ≤ e then (1 : ℤ) else 0) - if q ≤ e then 1 else 0| =
      if e ∈ Ico (min p q) (max p q) then 1 else 0 := fun e _ ↦ by
    simp only [mem_Ico]
    split_ifs <;> first | omega | simp
  rw [sum_congr rfl h1, sum_ite_mem, inter_eq_right.2 fun e he ↦ ?_, sum_const, Nat.card_Ico,
    len]
  · simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
    omega
  · have := mem_Ico.1 he
    exact mem_range.2 (by omega)

/-- **The links with a charge** are covered by the pairs of any matching. -/
theorem card_charge_le {π : Finset (ℕ × ℕ)} (hπ : IsMatching (evens m d) (odds m d) π) :
    ((#{e : Fin (2 * m + 1) | charge d e ≠ 0} : ℕ) : ℤ) ≤
      ∑ p ∈ π, (len (2 * p.1) (2 * p.2 + 1) : ℤ) := by
  have h1 : ∀ p ∈ π, 2 * p.1 ≤ 2 * m + 1 ∧ 2 * p.2 + 1 ≤ 2 * m + 1 := fun p hp ↦ by
    obtain ⟨g1, g2⟩ := hπ.mem p hp
    have g1 := occ_lt (mem_evens.1 g1)
    have g2 := occ_lt (mem_odds.1 g2)
    omega
  rw [← sum_congr rfl fun p hp ↦ sum_between (h1 p hp).1 (h1 p hp).2, sum_comm, card_eq_sum_ones,
    sum_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun e ↦ ∑ p ∈ π,
      |(if 2 * p.1 ≤ e then (1 : ℤ) else 0) - if 2 * p.2 + 1 ≤ e then 1 else 0|)]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · have h2 : charge d e = ∑ p ∈ π, ((if 2 * p.1 ≤ (e : ℕ) then (1 : ℤ) else 0) -
        if 2 * p.2 + 1 ≤ (e : ℕ) then 1 else 0) := by
      rw [charge_eq, hπ.sum_row fun i ↦ if 2 * i ≤ (e : ℕ) then (1 : ℤ) else 0,
        hπ.sum_column fun j ↦ if 2 * j + 1 ≤ (e : ℕ) then (1 : ℤ) else 0, sum_sub_distrib]
    have h3 := abs_sum_le_sum_abs (fun p : ℕ × ℕ ↦ (if 2 * p.1 ≤ (e : ℕ) then (1 : ℤ) else 0) -
      if 2 * p.2 + 1 ≤ (e : ℕ) then 1 else 0) π
    rw [← h2] at h3
    have h4 := Int.one_le_abs h
    push_cast
    linarith
  · exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **The energy of a configuration** is at least that of the pairs of any matching. -/
theorem energy_ge_matching {ε : ℤ → ℝ} {a M : ℝ} (hε : IsFluxEnergy ε a) (ha : 0 ≤ a)
    {π : Finset (ℕ × ℕ)} (hπ : IsMatching (evens m d) (odds m d) π) :
    2 * M * #π ≤ energy ε M d ∧ 2 * M * #π + (2 * m + 1 : ℕ) * a -
      a * ∑ p ∈ π, (len (2 * p.1) (2 * p.2 + 1) : ℝ) ≤ energy ε M d := by
  have h1 : (number d : ℝ) = 2 * #π := by
    have h2 : #(odds m d) = #π := by
      have := hπ.sum_column fun _ ↦ 1
      simpa using this
    rw [number_eq, h2, hπ.card_eq]
    push_cast
    ring
  have h3 : (2 * m + 1 : ℕ) * a - a * ∑ p ∈ π, (len (2 * p.1) (2 * p.2 + 1) : ℝ) ≤
      ∑ e : Fin (2 * m + 1), ε (charge d e) := by
    have h4 : (#{e : Fin (2 * m + 1) | charge d e ≠ 0} : ℝ) ≤
        ∑ p ∈ π, (len (2 * p.1) (2 * p.2 + 1) : ℝ) := by exact_mod_cast card_charge_le hπ
    have h5 : (2 * m + 1 : ℕ) * a - a * #{e : Fin (2 * m + 1) | charge d e ≠ 0} =
        ∑ e : Fin (2 * m + 1), (a - if charge d e ≠ 0 then a else 0) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter,
        sum_const, nsmul_eq_mul]
      ring
    refine le_trans ?_ (h5.trans_le (sum_le_sum fun e _ ↦ ?_))
    · have := mul_le_mul_of_nonneg_left h4 ha
      linarith
    · split_ifs with h
      · rw [sub_self]
        exact hε.nonneg _
      · rw [sub_zero, not_not.1 h, hε.zero]
  have h6 : 0 ≤ ∑ e : Fin (2 * m + 1), ε (charge d e) := sum_nonneg fun e _ ↦ hε.nonneg _
  rw [energy, h1]
  constructor <;> linarith

/-! ### The bound of the amplitudes -/

/-- The weight of the pair of the quarks at `2 i` and `2 j + 1`. -/
def pairWeight (m : ℕ) (L a θ : ℝ) (i j : ℕ) : ℝ := arc m L a θ (len (2 * i) (2 * j + 1))

/-- **The bound of the amplitude of a configuration** in the string: the sum over the matchings of
its quarks. -/
def amplitude (m : ℕ) (L a θ : ℝ) (d : Fin (k + 1) → Bool) : ℝ :=
  matchingSum (pairWeight m L a θ) (evens m d) (odds m d)

/-- The part of the energy of a matching that the hops need. -/
def demand (m : ℕ) (L a : ℝ) (π : Finset (ℕ × ℕ)) : ℝ :=
  a / 40 + ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1) (2 * p.2 + 1) / 2) + a / 40)

variable {L a θ : ℝ}

theorem pairWeight_pos (h : IsNear m L a θ) (i j : ℕ) : 0 < pairWeight m L a θ i j := h.arc_pos _

/-- The configuration after a hop. -/
theorem amplitude_flip (e : Fin (2 * m + 1)) (hd : d e.castSucc = d e.succ) :
    amplitude m L a θ (flip e d) =
      if (e + 1 : ℕ) / 2 ∈ evens m d ∧ (e : ℕ) / 2 ∈ odds m d then
        matchingSum (pairWeight m L a θ) ((evens m d).erase ((e + 1) / 2))
          ((odds m d).erase (e / 2))
      else if (e + 1 : ℕ) / 2 ∉ evens m d ∧ (e : ℕ) / 2 ∉ odds m d then
        weight m L a θ 0 * amplitude m L a θ d + ∑ x ∈ evens m d, ∑ y ∈ odds m d,
          matchingSum (pairWeight m L a θ) ((evens m d).erase x) ((odds m d).erase y) *
            shift m L a θ (min (2 * x) (2 * y + 1)) (max (2 * x) (2 * y + 1)) e
      else 0 := by
  have he := e.is_lt
  have h1 : Occ d e ↔ Occ d (e + 1) := by
    have g1 := occ_iff d e.castSucc
    have g2 := occ_iff d e.succ
    rw [Fin.val_castSucc] at g1
    rw [Fin.val_succ] at g2
    rw [g1, g2, hd]
  have hE : (e + 1 : ℕ) / 2 ∈ evens m d ↔ Occ d e := by
    rw [mem_evens]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [show 2 * ((e + 1 : ℕ) / 2) = e by omega]
    · rw [show 2 * ((e + 1 : ℕ) / 2) = e + 1 by omega, h1]
  have hO : (e : ℕ) / 2 ∈ odds m d ↔ Occ d e := by
    rw [mem_odds]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [show 2 * ((e : ℕ) / 2) + 1 = e + 1 by omega, h1]
    · rw [show 2 * ((e : ℕ) / 2) + 1 = e by omega]
  have hE' : ∀ i, i ∈ evens m (flip e d) ↔
      if i = (e + 1) / 2 then ¬Occ d e else i ∈ evens m d := fun i ↦ by
    rw [mem_evens, mem_evens]
    by_cases hi : 2 * i < 2 * m + 1 + 1
    · rw [occ_flip e d _ hi]
      by_cases h : i = (e + 1) / 2
      · rw [ite_eq_left h, ite_eq_left (by omega), ← hE, mem_evens, h]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
      exact iff_of_false (fun h ↦ hi (occ_lt h)) fun h ↦ hi (occ_lt h)
  have hO' : ∀ j, j ∈ odds m (flip e d) ↔ if j = e / 2 then ¬Occ d e else j ∈ odds m d := fun j ↦ by
    rw [mem_odds, mem_odds]
    by_cases hj : 2 * j + 1 < 2 * m + 1 + 1
    · rw [occ_flip e d _ hj]
      by_cases h : j = e / 2
      · rw [ite_eq_left h, ite_eq_left (by omega), ← hO, mem_odds, h]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
      exact iff_of_false (fun h ↦ hj (occ_lt h)) fun h ↦ hj (occ_lt h)
  rw [amplitude]
  by_cases hocc : Occ d e
  · rw [ite_eq_left ⟨hE.2 hocc, hO.2 hocc⟩]
    congr 1
    · ext i
      rw [hE', mem_erase]
      split_ifs with h <;> simp [h, hocc]
    · ext j
      rw [hO', mem_erase]
      split_ifs with h <;> simp [h, hocc]
  · have h2 : (e + 1 : ℕ) / 2 ∉ evens m d := fun h ↦ hocc (hE.1 h)
    have h3 : (e : ℕ) / 2 ∉ odds m d := fun h ↦ hocc (hO.1 h)
    rw [ite_eq_right fun h ↦ h2 h.1, ite_eq_left ⟨h2, h3⟩]
    have h4 : evens m (flip e d) = insert (((e : ℕ) + 1) / 2) (evens m d) := by
      ext i
      rw [hE', mem_insert]
      split_ifs with h <;> simp [h, hocc]
    have h5 : odds m (flip e d) = insert ((e : ℕ) / 2) (odds m d) := by
      ext j
      rw [hO', mem_insert]
      split_ifs with h <;> simp [h, hocc]
    rw [h4, h5, matchingSum_insert h2 h3]
    congr 1
    · congr 1
      rw [pairWeight, arc, len]
      congr 1
      omega
    · refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      congr 1
      rw [shift, pairWeight, pairWeight]
      rcases Nat.mod_two_eq_zero_or_one e with h | h <;>
        rcases Nat.lt_or_ge (2 * x) (2 * y + 1) with h6 | h6
      · rw [min_eq_left h6.le, max_eq_right h6.le, ite_eq_left (by omega)]
        congr 2 <;> simp only [len] <;> omega
      · rw [min_eq_right h6, max_eq_left h6, ite_eq_right (by omega)]
        congr 2 <;> simp only [len] <;> omega
      · rw [min_eq_left h6.le, max_eq_right h6.le, ite_eq_right (by omega), mul_comm]
        congr 2 <;> simp only [len] <;> omega
      · rw [min_eq_right h6, max_eq_left h6, ite_eq_left (by omega), mul_comm]
        congr 2 <;> simp only [len] <;> omega

/-- **The hops need a part of the energy of the pairs.** -/
theorem sum_flip_le (h : IsNear m L a θ) :
    θ * ∑ e : Fin (2 * m + 1), (if d e.castSucc = d e.succ then amplitude m L a θ (flip e d)
      else 0) ≤ ∑ π ∈ matchings (evens m d) (odds m d),
        (∏ p ∈ π, pairWeight m L a θ p.1 p.2) * demand m L a π := by
  set E := evens m d
  set O := odds m d
  set P : ℕ → ℕ → ℝ := fun x y ↦ matchingSum (pairWeight m L a θ) (E.erase x) (O.erase y) with hP
  have hP0 : ∀ x y, 0 ≤ P x y := fun x y ↦ matchingSum_nonneg fun i j ↦ (pairWeight_pos h i j).le
  have hf0 : 0 ≤ amplitude m L a θ d := matchingSum_nonneg fun i j ↦ (pairWeight_pos h i j).le
  let lo : ℕ → ℕ → ℕ := fun x y ↦ min (2 * x) (2 * y + 1)
  let hi : ℕ → ℕ → ℕ := fun x y ↦ max (2 * x) (2 * y + 1)
  -- one hop
  have h1 : ∀ e : Fin (2 * m + 1), (if d e.castSucc = d e.succ then amplitude m L a θ (flip e d)
      else 0) ≤ weight m L a θ 0 * amplitude m L a θ d + ∑ x ∈ E, ∑ y ∈ O, P x y *
        ((if hi x y = lo x y + 1 ∧ (e : ℕ) = lo x y then 1 else 0) +
          if (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧ (e : ℕ) + 1 ≠ hi x y then
            shift m L a θ (lo x y) (hi x y) e else 0) := fun e ↦ by
    have hw := h.weight_pos 0
    have hterm : ∀ x y, 0 ≤ P x y * ((if hi x y = lo x y + 1 ∧ (e : ℕ) = lo x y then 1 else 0) +
          if (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧ (e : ℕ) + 1 ≠ hi x y then
            shift m L a θ (lo x y) (hi x y) e else 0) := fun x y ↦ by
      refine mul_nonneg (hP0 x y) (add_nonneg ?_ ?_)
      · split_ifs <;> norm_num
      · split_ifs
        · exact h.shift_nonneg _ _ _
        · rfl
    have hsum := sum_nonneg fun x (_ : x ∈ E) ↦ sum_nonneg fun y (_ : y ∈ O) ↦ hterm x y
    split_ifs with hd
    · rw [amplitude_flip e hd]
      split_ifs with h2 h3
      · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hw.le hf0))
        refine le_trans ?_ (single_le_sum (f := fun x ↦ ∑ y ∈ O, P x y * _)
          (fun x _ ↦ sum_nonneg fun y _ ↦ hterm x y) h2.1)
        refine le_trans ?_ (single_le_sum (fun y _ ↦ hterm _ y) h2.2)
        have h4 : hi ((e + 1 : ℕ) / 2) ((e : ℕ) / 2) = lo ((e + 1 : ℕ) / 2) ((e : ℕ) / 2) + 1 ∧
            (e : ℕ) = lo ((e + 1 : ℕ) / 2) ((e : ℕ) / 2) := by
          simp only [hi, lo]
          omega
        rw [ite_eq_left h4]
        refine le_mul_of_one_le_right (hP0 _ _) (le_add_of_nonneg_right ?_)
        split_ifs
        · exact h.shift_nonneg _ _ _
        · rfl
      · refine add_le_add le_rfl (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ ?_)
        have h4 : (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧
            (e : ℕ) + 1 ≠ hi x y := by
          have g1 : x ≠ (e + 1 : ℕ) / 2 := fun g ↦ h3.1 (g ▸ hx)
          have g2 : y ≠ (e : ℕ) / 2 := fun g ↦ h3.2 (g ▸ hy)
          simp only [hi, lo]
          omega
        rw [ite_eq_left h4]
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (hP0 x y)
        split_ifs <;> norm_num
      · exact add_nonneg (mul_nonneg hw.le hf0) hsum
    · exact add_nonneg (mul_nonneg hw.le hf0) hsum
  -- the sum over the hops for one pair
  have h2 : ∀ x ∈ E, ∀ y ∈ O, θ * ∑ e : Fin (2 * m + 1),
      ((if hi x y = lo x y + 1 ∧ (e : ℕ) = lo x y then (1 : ℝ) else 0) +
        if (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧ (e : ℕ) + 1 ≠ hi x y then
          shift m L a θ (lo x y) (hi x y) e else 0) ≤
            pairWeight m L a θ x y *
              (2 / 5 * cost m L a (len (2 * x) (2 * y + 1) / 2) + a / 40) := fun x hx y hy ↦ by
    have g1 := occ_lt (mem_evens.1 hx)
    have g2 := occ_lt (mem_odds.1 hy)
    have h3 := h.sum_shift_le (p := lo x y) (q := hi x y) (by simp only [hi, lo]; omega)
      (by simp only [hi, lo]; omega) (by simp only [hi]; omega)
    rw [Fin.sum_univ_eq_sum_range (fun e ↦
      (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) +
      if e ≠ lo x y ∧ e + 1 ≠ lo x y ∧ e ≠ hi x y ∧ e + 1 ≠ hi x y then
        shift m L a θ (lo x y) (hi x y) e else 0), sum_add_distrib, ← sum_filter (s := range _)
          (p := fun e ↦ e ≠ lo x y ∧ e + 1 ≠ lo x y ∧ e ≠ hi x y ∧ e + 1 ≠ hi x y), mul_add]
    have h4 : ∑ e ∈ range (2 * m + 1), (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) ≤
        if hi x y = lo x y + 1 then 1 else 0 := by
      by_cases g3 : hi x y = lo x y + 1
      · rw [ite_eq_left g3, sum_congr rfl fun e _ ↦ (by simp only [g3, true_and] :
          (if hi x y = lo x y + 1 ∧ e = lo x y then (1 : ℝ) else 0) =
            if e = lo x y then 1 else 0), sum_ite_eq']
        split_ifs <;> norm_num
      · rw [ite_eq_right g3, sum_eq_zero fun e _ ↦ ite_eq_right fun g ↦ g3 g.1]
    have h5 : hi x y - lo x y = len (2 * x) (2 * y + 1) := by
      simp only [hi, lo, len]
      omega
    rw [h5] at h3
    have h6 := mul_le_mul_of_nonneg_left h4 h.hop_pos.le
    rw [pairWeight, mul_comm (arc m L a θ _)]
    linarith
  have h3 := h.create_le
  calc _ ≤ θ * ∑ e : Fin (2 * m + 1), (weight m L a θ 0 * amplitude m L a θ d +
        ∑ x ∈ E, ∑ y ∈ O, P x y *
        ((if hi x y = lo x y + 1 ∧ (e : ℕ) = lo x y then 1 else 0) +
          if (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧ (e : ℕ) + 1 ≠ hi x y then
            shift m L a θ (lo x y) (hi x y) e else 0)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ h1 e) h.hop_pos.le
    _ = (2 * m + 1 : ℕ) * (θ * weight m L a θ 0) * amplitude m L a θ d +
        ∑ x ∈ E, ∑ y ∈ O, P x y * (θ * ∑ e : Fin (2 * m + 1),
          ((if hi x y = lo x y + 1 ∧ (e : ℕ) = lo x y then 1 else 0) +
          if (e : ℕ) ≠ lo x y ∧ (e : ℕ) + 1 ≠ lo x y ∧ (e : ℕ) ≠ hi x y ∧ (e : ℕ) + 1 ≠ hi x y then
            shift m L a θ (lo x y) (hi x y) e else 0)) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        congr 1
        · ring
        · rw [sum_comm, mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [← mul_sum]
          ring
    _ ≤ a / 40 * amplitude m L a θ d + ∑ x ∈ E, ∑ y ∈ O, P x y * (pairWeight m L a θ x y *
          (2 / 5 * cost m L a (len (2 * x) (2 * y + 1) / 2) + a / 40)) :=
        add_le_add (mul_le_mul_of_nonneg_right h3 hf0) (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦
          mul_le_mul_of_nonneg_left (h2 x hx y hy) (hP0 x y))
    _ = _ := by
        have h4 := sum_matchings_mul (U := pairWeight m L a θ) (E := E) (O := O)
          fun x y ↦ 2 / 5 * cost m L a (len (2 * x) (2 * y + 1) / 2) + a / 40
        simp only [demand, mul_add (∏ p ∈ _, _), sum_add_distrib (s := matchings E O)]
        rw [h4, amplitude, matchingSum, mul_comm, sum_mul]
        congr 1
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp only [hP]; ring

/-- **The energy suffices** for all configurations but the string and the broken string. -/
theorem demand_le (h : IsNear m L a θ) {ε : ℤ → ℝ} {M E₀ : ℝ} (hM : L = 2 * M)
    (hε : IsFluxEnergy ε a) {π : Finset (ℕ × ℕ)} (hπ : IsMatching (evens m d) (odds m d) π)
    (hE : E₀ ≤ (2 * m + 1 : ℕ) * a) (h0 : π ≠ ∅) (h1 : π ≠ {(0, m)}) :
    demand m L a π ≤ energy ε M d - E₀ := by
  obtain ⟨e1, e2⟩ := energy_ge_matching (M := M) hε h.pos.le hπ
  rw [← hM] at e1 e2
  have ha := h.pos
  have hL := h.mass_ge
  have hr : (1 : ℝ) ≤ #π := by exact_mod_cast card_pos.2 (nonempty_iff_ne_empty.2 h0)
  have hpar : ∀ p ∈ π, len (2 * p.1) (2 * p.2 + 1) ≤ 2 * m + 1 ∧
      (len (2 * p.1) (2 * p.2 + 1) = 2 * m + 1 → p = (0, m)) := fun p hp ↦ by
    obtain ⟨g1, g2⟩ := hπ.mem p hp
    have g1 := occ_lt (mem_evens.1 g1)
    have g2 := occ_lt (mem_odds.1 g2)
    simp only [len]
    exact ⟨by omega, fun g ↦ Prod.ext (by simp only; omega) (by simp only; omega)⟩
  rw [demand]
  by_cases hk : ∃ p ∈ π, len (2 * p.1) (2 * p.2 + 1) = 2 * m + 1
  · -- a pair at the two ends, and at least one more
    obtain ⟨p, hp, hp'⟩ := hk
    have hp := (hpar p hp).2 hp' ▸ hp
    have h2 : (2 : ℝ) ≤ #π := by
      have : 1 < #π := by
        by_contra g
        have g1 := card_le_one.1 (not_lt.1 g)
        exact h1 (eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq ↦ g1 q hq _ hp⟩)
      exact_mod_cast this
    have h3 : ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1) (2 * p.2 + 1) / 2) + a / 40) ≤
        #π * (2 / 5 * L + a / 40) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ ↦ by
        linarith [h.cost_le (len (2 * p.1) (2 * p.2 + 1) / 2)]
    have h4 := h.le
    push_cast at hE
    nlinarith
  · push Not at hk
    have h3 : ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1) (2 * p.2 + 1) / 2) + a / 40 + a / 40) ≤
        ∑ p ∈ π, (L - a * len (2 * p.1) (2 * p.2 + 1)) := sum_le_sum fun p hp ↦ by
      have g1 := (hpar p hp).1
      have g2 := hk p hp
      have g3 : 2 * (len (2 * p.1) (2 * p.2 + 1) / 2) + 1 = len (2 * p.1) (2 * p.2 + 1) := by
        simp only [len]
        omega
      have g4 := h.cost_ge (len (2 * p.1) (2 * p.2 + 1) / 2)
      have g5 : cost m L a (len (2 * p.1) (2 * p.2 + 1) / 2) =
          L - a * len (2 * p.1) (2 * p.2 + 1) := by
        rw [cost, ite_eq_left (by omega)]
        congr 2
        exact_mod_cast g3
      rw [← g5]
      linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum] at h3
    nlinarith

theorem evens_odds_empty (h1 : evens m d = ∅) (h2 : odds m d = ∅) : d = path (2 * m + 1) 0 := by
  rw [path_zero]
  refine eq_of_number_eq_zero ?_
  rw [number_eq, h1, h2, card_empty]

theorem evens_odds_ends (h1 : evens m d = {0}) (h2 : odds m d = {m}) :
    d = path (2 * m + 1) (2 * m + 1) := by
  funext v
  have h3 : d v = true ↔ (v : ℕ) = 0 ∨ (v : ℕ) = 2 * m + 1 := by
    rw [← occ_iff]
    have hv := v.is_lt
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have h4 := mem_evens (m := m) (d := d) (i := (v : ℕ) / 2)
      rw [h1, mem_singleton, show 2 * ((v : ℕ) / 2) = v by omega] at h4
      rw [← h4]
      omega
    · have h4 := mem_odds (m := m) (d := d) (j := (v : ℕ) / 2)
      rw [h2, mem_singleton, show 2 * ((v : ℕ) / 2) + 1 = v by omega] at h4
      rw [← h4]
      omega
  rw [path, ite_eq_left (by omega), Bool.eq_iff_iff, h3, decide_eq_true_iff]

theorem evens_path : evens m (path (2 * m + 1) (2 * m + 1)) = {0} := by
  ext i
  rw [mem_evens, mem_singleton]
  constructor
  · rintro ⟨h, h1⟩
    rw [path, ite_eq_left (by omega), decide_eq_true_iff] at h1
    simp only at h1
    omega
  · rintro rfl
    exact ⟨by omega, by rw [path, ite_eq_left (by omega), decide_eq_true_iff]; exact .inl rfl⟩

theorem odds_path : odds m (path (2 * m + 1) (2 * m + 1)) = {m} := by
  ext j
  rw [mem_odds, mem_singleton]
  constructor
  · rintro ⟨h, h1⟩
    rw [path, ite_eq_left (by omega), decide_eq_true_iff] at h1
    simp only at h1
    omega
  · rintro rfl
    exact ⟨by omega, by rw [path, ite_eq_left (by omega), decide_eq_true_iff]; exact .inr rfl⟩

theorem amplitude_string : amplitude m L a θ (path (2 * m + 1) 0) = 1 := by
  have h1 : evens m (path (2 * m + 1) 0) = ∅ :=
    eq_empty_of_forall_notMem fun i hi ↦ by
      obtain ⟨h', h⟩ := mem_evens.1 hi
      simp [path] at h
  have h2 : odds m (path (2 * m + 1) 0) = ∅ :=
    eq_empty_of_forall_notMem fun i hi ↦ by
      obtain ⟨h', h⟩ := mem_odds.1 hi
      simp [path] at h
  rw [amplitude, h1, h2, matchingSum_empty]

theorem amplitude_broken :
    amplitude m L a θ (path (2 * m + 1) (2 * m + 1)) = weight m L a θ m := by
  rw [amplitude, evens_path, odds_path, matchingSum_singleton, pairWeight, arc, len]
  congr 1
  omega

/-- The hops into a configuration. -/
theorem sum_hopMatrix_mul_le (h : IsNear m L a θ) {w : Fin (2 * m + 1) → ℝ} (hw : ∀ e, w e ≤ θ)
    (x : Conf (2 * m + 1)) : ∑ z, hopMatrix w x z * amplitude m L a θ z.val ≤
      ∑ π ∈ matchings (evens m x.val) (odds m x.val),
        (∏ p ∈ π, pairWeight m L a θ p.1 p.2) * demand m L a π := by
  refine le_trans ?_ (sum_flip_le h)
  have h0 : ∀ d : Fin (2 * m + 1 + 1) → Bool, 0 ≤ amplitude m L a θ d := fun d ↦
    matchingSum_nonneg fun i j ↦ (pairWeight_pos h i j).le
  simp only [hopMatrix, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases hx : x.val e.castSucc = x.val e.succ
  · rw [ite_eq_left hx, sum_eq_single ⟨flip e x.val, .step e hx x.property⟩ (fun z _ hz ↦ ?_)
      fun g ↦ absurd (mem_univ _) g, ite_eq_left ⟨hx, rfl⟩]
    · exact mul_le_mul_of_nonneg_right (hw e) (h0 _)
    · rw [ite_eq_right fun g ↦ hz (Subtype.ext g.2), zero_mul]
  · rw [ite_eq_right hx, mul_zero, sum_eq_zero fun z _ ↦ by
      rw [ite_eq_right fun g ↦ hx g.1, zero_mul]]

/-- **The bound of the amplitudes is a supersolution** outside the string and the broken string. -/
theorem amplitude_super (h : IsNear m L a θ) {ε : ℤ → ℝ} {M E₀ : ℝ} (hM : L = 2 * M)
    (hε : IsFluxEnergy ε a) {w : Fin (2 * m + 1) → ℝ} (hw : ∀ e, w e ≤ θ)
    (hE : E₀ ≤ (2 * m + 1 : ℕ) * a) {x : Conf (2 * m + 1)} (h0 : x.val ≠ path (2 * m + 1) 0)
    (h1 : x.val ≠ path (2 * m + 1) (2 * m + 1)) :
    E₀ * amplitude m L a θ x.val ≤ (ham ε w M *ᵥ fun z ↦ amplitude m L a θ z.val) x := by
  have h2 := sum_hopMatrix_mul_le h hw x
  have h3 : ∑ π ∈ matchings (evens m x.val) (odds m x.val),
      (∏ p ∈ π, pairWeight m L a θ p.1 p.2) * demand m L a π ≤
        amplitude m L a θ x.val * (energy ε M x.val - E₀) := by
    rw [amplitude, matchingSum, sum_mul]
    refine sum_le_sum fun π hπ ↦ mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun p _ ↦ (pairWeight_pos h _ _).le)
    have hπ := mem_matchings.1 hπ
    refine demand_le h hM hε hπ hE (fun g ↦ h0 ?_) fun g ↦ h1 ?_
    · refine evens_odds_empty (eq_empty_of_forall_notMem fun i hi ↦ ?_)
        (eq_empty_of_forall_notMem fun j hj ↦ ?_)
      · obtain ⟨j, hj⟩ := hπ.row i hi
        rw [g] at hj
        exact notMem_empty _ hj
      · obtain ⟨i, hi⟩ := hπ.column j hj
        rw [g] at hi
        exact notMem_empty _ hi
    · refine evens_odds_ends (eq_singleton_iff_unique_mem.2 ⟨?_, fun i hi ↦ ?_⟩)
        (eq_singleton_iff_unique_mem.2 ⟨?_, fun j hj ↦ ?_⟩)
      · exact (hπ.mem (0, m) (by rw [g]; exact mem_singleton_self _)).1
      · obtain ⟨j, hj⟩ := hπ.row i hi
        rw [g, mem_singleton, Prod.mk.injEq] at hj
        exact hj.1
      · exact (hπ.mem (0, m) (by rw [g]; exact mem_singleton_self _)).2
      · obtain ⟨i, hi⟩ := hπ.column j hj
        rw [g, mem_singleton, Prod.mk.injEq] at hi
        exact hi.2
  have h4 : (ham ε w M *ᵥ fun z ↦ amplitude m L a θ z.val) x =
      energy ε M x.val * amplitude m L a θ x.val -
        ∑ z, hopMatrix w x z * amplitude m L a θ z.val := by
    simp only [mulVec, dotProduct, ham, of_apply, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
  rw [h4]
  linarith

/-- The flow into the broken string. -/
theorem flow_broken_le (h : IsNear m L a θ) {w : Fin (2 * m + 1) → ℝ} (hw : ∀ e, w e ≤ θ)
    {x : Conf (2 * m + 1)} (hx : x.val = path (2 * m + 1) (2 * m + 1)) :
    ∑ z, hopMatrix w x z * amplitude m L a θ z.val ≤ L / 2 * weight m L a θ m := by
  refine (sum_hopMatrix_mul_le h hw x).trans ?_
  have h1 : ∀ π ∈ matchings (evens m x.val) (odds m x.val), demand m L a π ≤ L / 2 := fun π hπ ↦ by
    have hπ := mem_matchings.1 hπ
    have h2 : #π = 1 := by rw [hπ.card_eq, hx, evens_path, card_singleton]
    have h3 : ∑ p ∈ π, (2 / 5 * cost m L a (len (2 * p.1) (2 * p.2 + 1) / 2) + a / 40) ≤
        #π * (2 / 5 * L + a / 40) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ ↦ by
        linarith [h.cost_le (len (2 * p.1) (2 * p.2 + 1) / 2)]
    rw [h2, Nat.cast_one, one_mul] at h3
    rw [demand]
    linarith [h.mass_ge, h.pos]
  rw [← amplitude_broken, ← hx, amplitude, matchingSum, mul_sum]
  exact sum_le_sum fun π hπ ↦ by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h1 π hπ) (prod_nonneg fun p _ ↦ (pairWeight_pos h _ _).le)

/-! ### The oscillation -/

/-- **At the resonance the string breaks and forms again.** On a chain with an odd number `k ≥ 3` of
links with the electric energy `a`, let the hopping amplitudes satisfy
`0 < θ₀ ≤ w_e ≤ θ ≤ a / 20`. There are a mass `M` with `|2 M - k a| ≤ 40 θ² / a` and a frequency `Ω`
with

`θ₀ (θ₀ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ M (7 θ / M)^k`

such that at every time `t` the probability of the state with a quark at each end and no flux is
`sin² (Ω t)` up to `288 θ² / a²`, and that of the state without quarks is `cos² (Ω t)` up to
`576 θ² / a²`. -/
theorem exists_oscillation (hk : k % 2 = 1) (hk3 : 3 ≤ k) {ε : ℤ → ℝ} {a : ℝ}
    (hε : IsFluxEnergy ε a) (ha : 0 < a) {w : Fin k → ℝ} {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hw₀ : ∀ e, θ₀ ≤ w e) (hw : ∀ e, w e ≤ θ) (hθ : θ ≤ a / 20) :
    ∃ M Ω : ℝ, |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧
      θ₀ * (θ₀ / (5 * M)) ^ (k - 1) / (2 * k) ≤ Ω ∧ Ω ≤ M * (7 * θ / M) ^ k ∧ ∀ t : ℝ,
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham ε w M).map Complex.ofReal))
          (pathConf hk k) (pathConf hk 0)‖ ^ 2 - Real.sin (Ω * t) ^ 2| ≤ 288 * (θ / a) ^ 2 ∧
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham ε w M).map Complex.ofReal))
          (pathConf hk 0) (pathConf hk 0)‖ ^ 2 - Real.cos (Ω * t) ^ 2| ≤ 576 * (θ / a) ^ 2 := by
  have hwpos : ∀ e, 0 < w e := fun e ↦ hθ₀.trans_le (hw₀ e)
  have hθpos : 0 < θ := (hwpos ⟨0, by omega⟩).trans_le (hw _)
  obtain ⟨M, E, E', φ, φ', h1, h2, h3, h0, heq, h4, h5⟩ :=
    (isModel hε hk hk3 ha (fun e ↦ (hwpos e).le) hw).exists_resonance hk3 ha hθpos hθ hθ₀
    (p := pathConf hk)
    (fun i hi j hj h ↦ path_injOn hk hi hj (by
      rw [← pathConf_val hk hi, ← pathConf_val hk hj, h])) rfl rfl
    (fun i hi ↦ by
      have h3 := path_succ hk hi
      have h4 := pathConf_val hk hi.le
      have h5 := pathConf_val hk (Nat.succ_le_of_lt hi)
      exact (hw₀ _).trans (le_hopMatrix (fun e ↦ (hwpos e).le)
        (by rw [h4]; exact h3.1) (by rw [h4]; exact h5.trans h3.2)))
    (fun {M} hM i hi ↦ by
      rw [pathConf_val hk hi]
      exact energy_path_le hε hM i) fun hφ h0 ↦ groundState_pos hwpos hφ h0
  refine ⟨M, (E' - E) / 2, h1, h4, ?_, h5⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  obtain ⟨g1, g2⟩ := abs_le.1 h2
  push_cast at g1 g2
  have hnear : IsNear m (2 * M) a θ :=
    ⟨by omega, ha, hθpos, hθ, by linarith, by linarith⟩
  have hM0 : 0 < M := by linarith [hnear.mass_pos]
  have hSval := pathConf_val hk (Nat.zero_le (2 * m + 1))
  have hBval := pathConf_val hk (le_refl (2 * m + 1))
  set S := pathConf hk 0 with hS
  set B := pathConf hk (2 * m + 1) with hB
  have hself : ham ε w M S S = (2 * m + 1 : ℕ) * a := by
    rw [ham_self, hSval, path_zero, energy_string hε]
  have hE0 : E ≤ (2 * m + 1 : ℕ) * a := by
    have g3 := h3.ground.le (Pi.single S 1)
    rw [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
      single_dotProduct, one_mul] at g3
    rw [← hself]
    exact g3
  have hlast := hnear.weight_last_le rfl
  have hsmall : (7 * θ / M) ^ (2 * m + 1) ≤ 1 := by
    refine pow_le_one₀ (by positivity) ((div_le_one hM0).2 ?_)
    linarith [hnear.mass_ge]
  have hsplit := splitting_le_of_supersolution (isSymm_ham w)
    (fun x y hxy ↦ by
      rw [ham_ne w hxy]
      exact neg_nonpos.2 (hopMatrix_nonneg (fun e ↦ (hwpos e).le) x y)) h3.ground h0 h3.next h3.le
    h3.ne heq (f := fun x ↦ amplitude m (2 * M) a θ x.val)
    (fun x ↦ matchingSum_nonneg fun i j ↦ (pairWeight_pos hnear i j).le)
    (by rw [hSval, amplitude_string])
    (by rw [hBval, amplitude_broken]; linarith)
    (fun x hx hx' ↦ amplitude_super hnear rfl hε hw hE0
      (fun g ↦ hx (Subtype.ext (g.trans hSval.symm)))
      fun g ↦ hx' (Subtype.ext (g.trans hBval.symm)))
  have hflow : ∑ z ∈ univ.erase B, -ham ε w M B z * amplitude m (2 * M) a θ z.val ≤
      2 * M / 2 * weight m (2 * M) a θ m := by
    refine le_trans ?_ (flow_broken_le hnear hw hBval)
    rw [← add_sum_erase _ (fun z ↦ hopMatrix w B z * amplitude m (2 * M) a θ z.val) (mem_univ B),
      hopMatrix_self, zero_mul, zero_add]
    exact sum_le_sum fun z hz ↦ by rw [ham_ne w (ne_of_mem_erase hz).symm, neg_neg]
  have hBamp : amplitude m (2 * M) a θ B.val = weight m (2 * M) a θ m := by
    rw [hBval, amplitude_broken]
  rw [hBamp] at hsplit
  have hG := sub_nonneg.2 h3.le
  have hwm := hnear.weight_pos m
  have g4 : (E' - E) * (1 / 2) ≤ (E' - E) * (1 - weight m (2 * M) a θ m) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have g5 := mul_le_mul_of_nonneg_left hlast hM0.le
  have g6 : 0 ≤ M * (7 * θ / M) ^ (2 * m + 1) := by positivity
  linarith

end

end PairChain

end LGT
