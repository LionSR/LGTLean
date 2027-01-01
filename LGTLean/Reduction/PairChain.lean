/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StringBreaking

/-!
# A chain on which pairs are created: the resonance of the full and the broken string

The configurations of an open chain with the vertices `0, …, k` are the sets of the vertices with a
quark. A hop along a link creates a pair of quarks at its ends, or annihilates one. The *charge* to
the left of a link is `Σ_{v ≤ e} (-1)^v` over the vertices with a quark. A link has the energy
`ε(q)` that depends on this charge, with `ε(0) = a`, `ε(1) = 0` and `0 ≤ ε ≤ a`, and each quark has
the mass `M`. This is the chain with one colour of staggered fermions, in which the Gauss law fixes
the flux on the links: without quarks all links carry the flux of the string, and with a quark at
each end none does.

* `LGT.PairChain.energy_ge`: near `2 M = k a` **all other configurations have a higher energy**, by
  `a / 2`.
* `LGT.PairChain.isModel`: the chain is an instance of `LGT.StringBreaking.IsModel`.
* `LGT.PairChain.exists_breaking`: **at resonance the string breaks**, for `θ ≤ a / 20` and every
  odd `k ≥ 3`, at a time of at most `π k / (θ₀ (θ₀ / (5 M))^{k - 1})`.
* `LGT.PairChain.survival_ge`: **away from the resonance the string without quarks stays for all
  times** if `2 M` differs from its energy `k a` at least by `Δ ≫ θ² / a`, for `2 M ≥ (k - 1/4) a`.
  The bounds do not depend on the length `k`.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace PairChain

open TwoLevel

variable {k : ℕ}

/-! ### Configurations -/

/-- The change of a configuration of quarks by the hop along the link `e`. -/
def flip (e : Fin k) (d : Fin (k + 1) → Bool) : Fin (k + 1) → Bool :=
  fun v ↦ if v = e.castSucc ∨ v = e.succ then !d v else d v

theorem flip_flip (e : Fin k) (d : Fin (k + 1) → Bool) : flip e (flip e d) = d := by
  funext v
  by_cases h : v = e.castSucc ∨ v = e.succ <;> simp [flip, h]

theorem flip_castSucc (e : Fin k) (d : Fin (k + 1) → Bool) :
    flip e d e.castSucc = !d e.castSucc := by simp [flip]

theorem flip_succ (e : Fin k) (d : Fin (k + 1) → Bool) : flip e d e.succ = !d e.succ := by
  simp [flip]

theorem flip_ne (e : Fin k) (d : Fin (k + 1) → Bool) : flip e d ≠ d := fun h ↦ by
  have := congrFun h e.castSucc
  rw [flip_castSucc] at this
  cases h' : d e.castSucc <;> simp [h'] at this

theorem flip_injective {e e' : Fin k} {d : Fin (k + 1) → Bool} (h : flip e d = flip e' d) :
    e = e' := by
  have h1 : ∀ v, (v = e.castSucc ∨ v = e.succ) ↔ (v = e'.castSucc ∨ v = e'.succ) := fun v ↦ by
    have h2 := congrFun h v
    simp only [flip] at h2
    split_ifs at h2 with h3 h4 h4 <;> simp_all
  have h2 := (h1 e.castSucc).1 (Or.inl rfl)
  have h3 := (h1 e.succ).1 (Or.inr rfl)
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h2 h3 ⊢
  omega

/-- The configurations that are reached from the one without quarks by the creation and the
annihilation of pairs of neighbours. -/
inductive Reach : (Fin (k + 1) → Bool) → Prop
  | refl : Reach fun _ ↦ false
  | step {d} (e : Fin k) (h : d e.castSucc = d e.succ) : Reach d → Reach (flip e d)

variable (k) in
/-- The configurations of the chain. -/
abbrev Conf := {d : Fin (k + 1) → Bool // Reach d}

instance : Fintype (Conf k) := Fintype.ofFinite _

instance : Nonempty (Conf k) := ⟨⟨_, .refl⟩⟩

/-- The number of quarks. -/
def number (d : Fin (k + 1) → Bool) : ℕ := #{v | d v = true}

/-- The charge of the vertices up to the link `e`, with alternating signs. -/
def charge (d : Fin (k + 1) → Bool) (e : ℕ) : ℤ :=
  ∑ v : Fin (k + 1), if v.1 ≤ e ∧ d v = true then (-1) ^ v.1 else 0

/-- The number of the links with quarks at both ends. -/
def pairs (d : Fin (k + 1) → Bool) : ℕ := #{e : Fin k | d e.castSucc = true ∧ d e.succ = true}

/-- A hop changes the charge to the left of its link only. -/
theorem charge_flip {e : Fin k} {d : Fin (k + 1) → Bool} (h : d e.castSucc = d e.succ) (j : ℕ) :
    charge (flip e d) j = charge d j +
      if j = e then (if d e.castSucc = true then -(-1) ^ e.1 else (-1) ^ e.1) else 0 := by
  have hne : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
  have hm : e.succ ∈ univ.erase e.castSucc := mem_erase.2 ⟨hne.symm, mem_univ _⟩
  rw [charge, charge, ← add_sum_erase _ _ (mem_univ e.castSucc), ← add_sum_erase _ _ hm]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ e.castSucc), ← add_sum_erase _ _ hm]
  have h1 : ∑ v ∈ (univ.erase e.castSucc).erase e.succ,
      (if v.1 ≤ j ∧ flip e d v = true then ((-1) ^ v.1 : ℤ) else 0) =
        ∑ v ∈ (univ.erase e.castSucc).erase e.succ,
          if v.1 ≤ j ∧ d v = true then (-1) ^ v.1 else 0 := by
    refine sum_congr rfl fun v hv ↦ ?_
    have h2 : flip e d v = d v := by
      have h3 := ne_of_mem_erase hv
      have h4 := ne_of_mem_erase (mem_of_mem_erase hv)
      simp [flip, h3, h4]
    rw [h2]
  rw [h1, flip_castSucc, flip_succ, ← h]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  rcases lt_trichotomy j e.1 with hj | hj | hj
  · have h2 : ¬ e.1 ≤ j := by omega
    have h3 : ¬ e.1 + 1 ≤ j := by omega
    simp [h2, h3, hj.ne]
  · have h3 : ¬ e.1 + 1 ≤ j := by omega
    cases d e.castSucc <;> simp [hj]
    ring
  · have h2 : e.1 ≤ j := by omega
    have h3 : e.1 + 1 ≤ j := by omega
    cases d e.castSucc <;> simp [h2, h3, hj.ne']

/-- The total charge vanishes. -/
theorem Reach.charge_eq_zero {d : Fin (k + 1) → Bool} (h : Reach d) : charge d k = 0 := by
  induction h with
  | refl => simp [charge]
  | step e h _ ih => rw [charge_flip h, ih, ite_eq_right (by have := e.2; omega), add_zero]

theorem pairs_le_number (d : Fin (k + 1) → Bool) : pairs d ≤ number d := by
  refine card_le_card_of_injOn Fin.castSucc (fun e he ↦ ?_) (Fin.castSucc_injective _).injOn
  have := (mem_filter.1 (mem_coe.1 he)).2.1
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)

/-- Without quarks. -/
theorem eq_of_number_eq_zero {d : Fin (k + 1) → Bool} (h : number d = 0) : d = fun _ ↦ false := by
  funext v
  have := filter_eq_empty_iff.1 (card_eq_zero.1 h) (mem_univ v)
  simpa using this

/-- One quark alone is excluded by the total charge. -/
theorem Reach.number_ne_one {d : Fin (k + 1) → Bool} (h : Reach d) : number d ≠ 1 := fun h1 ↦ by
  obtain ⟨v, hv⟩ := card_eq_one.1 h1
  have h2 := h.charge_eq_zero
  have h3 : ∀ w, d w = true ↔ w = v := fun w ↦ by
    have := congrArg (w ∈ ·) hv
    simpa using this
  rw [charge, sum_eq_single v (fun w _ hw ↦ by simp [h3, hw]) (by simp)] at h2
  have h4 : v.1 ≤ k := Nat.lt_succ_iff.1 v.2
  simp [h3, h4] at h2

/-- **Two quarks** at `i < j`: the charge to the left of a link is `(-1)^i` between them and zero
elsewhere. -/
theorem Reach.number_eq_two {d : Fin (k + 1) → Bool} (h : Reach d) (h2 : number d = 2) :
    ∃ i j : Fin (k + 1), i < j ∧ (∀ v, d v = true ↔ v = i ∨ v = j) ∧
      ∀ e : ℕ, charge d e = if i.1 ≤ e ∧ e < j.1 then (-1) ^ i.1 else 0 := by
  obtain ⟨v, w, hvw, hv⟩ := card_eq_two.1 h2
  have key : ∀ i j : Fin (k + 1), i < j → ({v | d v = true} : Finset (Fin (k + 1))) = {i, j} →
      ∃ i j : Fin (k + 1), i < j ∧ (∀ v, d v = true ↔ v = i ∨ v = j) ∧
        ∀ e : ℕ, charge d e = if i.1 ≤ e ∧ e < j.1 then (-1) ^ i.1 else 0 := by
    intro i j hij hs
    have h3 : ∀ w, d w = true ↔ w = i ∨ w = j := fun w ↦ by
      have := congrArg (w ∈ ·) hs
      simpa using this
    have h4 : ∀ e : ℕ, charge d e =
        (if i.1 ≤ e then (-1) ^ i.1 else 0) + if j.1 ≤ e then (-1) ^ j.1 else 0 := fun e ↦ by
      have h5 : ∀ w : Fin (k + 1), (if w.1 ≤ e ∧ d w = true then ((-1) ^ w.1 : ℤ) else 0) =
          (if w = i then (if i.1 ≤ e then (-1) ^ i.1 else 0) else 0) +
            if w = j then (if j.1 ≤ e then (-1) ^ j.1 else 0) else 0 := fun w ↦ by
        simp only [h3 w]
        by_cases hwi : w = i
        · subst hwi
          simp [hij.ne]
        · by_cases hwj : w = j
          · subst hwj
            simp [hwi]
          · simp [hwi, hwj]
      rw [charge, sum_congr rfl fun w _ ↦ h5 w, sum_add_distrib]
      simp
    refine ⟨i, j, hij, h3, fun e ↦ ?_⟩
    have h6 := h.charge_eq_zero
    have hi : i.1 ≤ k := Nat.lt_succ_iff.1 i.2
    have hj : j.1 ≤ k := Nat.lt_succ_iff.1 j.2
    rw [h4, ite_eq_left hi, ite_eq_left hj] at h6
    have hij' : i.1 < j.1 := hij
    rw [h4]
    by_cases h7 : j.1 ≤ e
    · rw [ite_eq_left (by omega), ite_eq_left h7, h6, ite_eq_right (by omega)]
    · rw [ite_eq_right h7, add_zero]
      by_cases h8 : i.1 ≤ e
      · rw [ite_eq_left h8, ite_eq_left ⟨h8, by omega⟩]
      · rw [ite_eq_right h8, ite_eq_right (by omega)]
  rcases lt_or_gt_of_ne hvw with h3 | h3
  · exact key v w h3 hv
  · exact key w v h3 (hv.trans (pair_comm _ _))

/-! ### The path from the string to the broken string -/

/-- **The configurations on a path** from the state without quarks to the state with quarks at the
two ends, for an odd number of links: a pair is created next to the last quark, and one of the two
is annihilated with it. -/
def path (k i : ℕ) : Fin (k + 1) → Bool := fun v ↦
  if i % 2 = 1 then decide (v.1 = 0 ∨ v.1 = i)
  else decide (0 < i ∧ (v.1 = 0 ∨ v.1 + 1 = i ∨ v.1 = i ∨ v.1 = i + 1))

theorem path_zero : path k 0 = fun _ ↦ false := by funext v; simp [path]

/-- The link of a step. -/
def pathLink (i : ℕ) : ℕ := if i % 2 = 1 then i + 1 else i - 1

theorem pathLink_lt (hk : k % 2 = 1) {i : ℕ} (hi : i < k) : pathLink i < k := by
  rw [pathLink]
  split_ifs <;> omega

theorem path_succ (hk : k % 2 = 1) {i : ℕ} (hi : i < k) :
    path k i (Fin.castSucc ⟨pathLink i, pathLink_lt hk hi⟩) =
        path k i (Fin.succ ⟨pathLink i, pathLink_lt hk hi⟩) ∧
      path k (i + 1) = flip ⟨pathLink i, pathLink_lt hk hi⟩ (path k i) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    have h2 : ¬ i % 2 = 1 := by omega
    constructor
    · simp only [path, pathLink, h2, ite_false, Fin.val_castSucc, Fin.val_succ, decide_eq_decide]
      omega
    · funext v
      simp only [path, flip, pathLink, h1, h2, ite_true, ite_false, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs with h3
      · rw [← decide_not, decide_eq_decide]
        omega
      · rw [decide_eq_decide]
        omega
  · have h1 : ¬ (i + 1) % 2 = 1 := by omega
    constructor
    · simp only [path, pathLink, h, ite_true, Fin.val_castSucc, Fin.val_succ, decide_eq_decide]
      omega
    · funext v
      simp only [path, flip, pathLink, h, h1, ite_true, ite_false, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs with h3
      · rw [← decide_not, decide_eq_decide]
        omega
      · rw [decide_eq_decide]
        omega

theorem reach_path (hk : k % 2 = 1) : ∀ {i : ℕ}, i ≤ k → Reach (path k i)
  | 0, _ => by rw [path_zero]; exact .refl
  | i + 1, hi => by
    rw [(path_succ hk (Nat.lt_of_succ_le hi)).2]
    exact .step _ (path_succ hk (Nat.lt_of_succ_le hi)).1 (reach_path hk (by omega))

theorem path_injOn (hk : k % 2 = 1) : Set.InjOn (path k) (Set.Iic k) := by
  have key : ∀ {i j : ℕ}, i ≤ k → j ≤ k → i < j → path k i ≠ path k j := fun {i j} hi hj hij h ↦ by
    have h5 : ∀ v : ℕ, v ≤ k → ((i % 2 = 1 ∧ (v = 0 ∨ v = i) ∨ i % 2 = 0 ∧ 0 < i ∧
        (v = 0 ∨ v + 1 = i ∨ v = i ∨ v = i + 1)) ↔ (j % 2 = 1 ∧ (v = 0 ∨ v = j) ∨
          j % 2 = 0 ∧ 0 < j ∧ (v = 0 ∨ v + 1 = j ∨ v = j ∨ v = j + 1))) := fun v hv ↦ by
      have h3 := congrFun h ⟨v, by omega⟩
      simp only [path] at h3
      split_ifs at h3 with h1 h2 h2 <;> rw [decide_eq_decide] at h3 <;> omega
    have h6 := h5 i hi
    have h7 := h5 j hj
    by_cases h8 : j % 2 = 1
    · omega
    · have h9 := h5 (j + 1) (by omega)
      omega
  intro i hi j hj h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key hi hj h1)
  · exact h1
  · exact absurd h.symm (key hj hi h1)

theorem number_path_le (i : ℕ) : number (path k i) ≤ 4 := by
  have h1 : (univ.filter fun v : Fin (k + 1) ↦ path k i v = true).image Fin.val ⊆
      {0, i - 1, i, i + 1} := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    have h2 := (mem_filter.1 hv).2
    simp only [path] at h2
    simp only [mem_insert, mem_singleton]
    split_ifs at h2 <;> simp only [decide_eq_true_eq] at h2 <;> omega
  rw [number, ← card_image_of_injective _ Fin.val_injective]
  exact (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two)))))

/-! ### The energies -/

/-- **The energy of a configuration**: `ε(c_e)` for a link with the charge `c_e` to its left, and
the mass `M` for each quark. -/
def energy (ε : ℤ → ℝ) (M : ℝ) (d : Fin (k + 1) → Bool) : ℝ :=
  ∑ e : Fin k, ε (charge d e) + M * number d

/-- The energies of the links: `a` for the charge zero, zero for the charge one, and between zero
and `a` otherwise. -/
structure IsFluxEnergy (ε : ℤ → ℝ) (a : ℝ) : Prop where
  zero : ε 0 = a
  one : ε 1 = 0
  nonneg : ∀ c, 0 ≤ ε c
  le : ∀ c, ε c ≤ a

variable {ε : ℤ → ℝ} {a M : ℝ} (hε : IsFluxEnergy ε a)
include hε

theorem energy_string : energy ε M (fun _ : Fin (k + 1) ↦ false) = k * a := by
  have h1 : ∀ e : ℕ, charge (fun _ : Fin (k + 1) ↦ false) e = 0 := fun e ↦ by simp [charge]
  simp [energy, h1, number, hε.zero]

theorem energy_path_le (hM : 0 ≤ M) (i : ℕ) : energy ε M (path k i) ≤ k * a + 4 * M := by
  have h1 : (number (path k i) : ℝ) ≤ 4 := by exact_mod_cast number_path_le i
  have h2 : ∑ e : Fin k, ε (charge (path k i) e) ≤ k * a := by
    refine (sum_le_card_nsmul _ _ a fun e _ ↦ hε.le _).trans_eq ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [energy]
  nlinarith

omit hε in
theorem number_path_last (hk : k % 2 = 1) : number (path k k) = 2 := by
  have h1 : (univ.filter fun v : Fin (k + 1) ↦ path k k v = true) = {0, Fin.last k} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, path, hk, ite_true,
      decide_eq_true_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  rw [number, h1, card_pair (Fin.ext_iff.not.2 (by simp; omega))]

/-- **The broken string** has only the energy of the two quarks. -/
theorem energy_broken (hk : k % 2 = 1) : energy ε M (path k k) = 2 * M := by
  obtain ⟨i, j, hij, h1, h2⟩ := (reach_path hk le_rfl).number_eq_two (number_path_last hk)
  have h3 : ∀ v : Fin (k + 1), (v.1 = 0 ∨ v.1 = k) ↔ v = i ∨ v = j := fun v ↦ by
    rw [← h1 v]
    simp [path, hk]
  have h4 := (h3 i).2 (Or.inl rfl)
  have h5 := (h3 j).2 (Or.inr rfl)
  have h6 : i.1 < j.1 := hij
  have hi : i.1 = 0 := by omega
  have hj : j.1 = k := by omega
  have h7 : ∀ e : Fin k, ε (charge (path k k) e) = 0 := fun e ↦ by
    rw [h2, hi, hj, ite_eq_left ⟨Nat.zero_le _, e.2⟩, pow_zero, hε.one]
  rw [energy, sum_eq_zero fun e _ ↦ h7 e, number_path_last hk]
  push_cast
  ring

/-- **All other configurations have a higher energy**, near the resonance `k a = 2 M` and with a
part `M / 8` of the mass for each pair of neighbours to spare. -/
theorem energy_ge (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) (hres : |k * a - 2 * M| ≤ a / 4)
    {d : Fin (k + 1) → Bool} (hd : Reach d) (h0 : d ≠ path k 0) (h1 : d ≠ path k k) :
    max (k * a) (2 * M) + a / 2 ≤ energy ε M d - M / 8 * pairs d := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨hr1, hr2⟩ := abs_le.1 hres
  have hka : 3 * a ≤ k * a := by gcongr
  have hM : 0 < M := by linarith
  have hsum : 0 ≤ ∑ e : Fin k, ε (charge d e) := sum_nonneg fun e _ ↦ hε.nonneg _
  have hpn : (pairs d : ℝ) ≤ number d := by exact_mod_cast pairs_le_number d
  have hn0 : number d ≠ 0 := fun h ↦ h0 (by rw [path_zero]; exact eq_of_number_eq_zero h)
  have hn1 := hd.number_ne_one
  rw [energy]
  suffices h : k * a + a / 2 ≤ ∑ e : Fin k, ε (charge d e) + M * number d - M / 8 * pairs d ∧
      2 * M + a / 2 ≤ ∑ e : Fin k, ε (charge d e) + M * number d - M / 8 * pairs d by
    rcases max_choice (k * a) (2 * M) with h2 | h2 <;> rw [h2]
    exacts [h.1, h.2]
  rcases Nat.lt_or_ge 2 (number d) with hn | hn
  · -- at least three quarks
    have hn' : (3 : ℝ) ≤ number d := by exact_mod_cast hn
    have h2 : M / 8 * pairs d ≤ M / 8 * number d := by gcongr
    have h3 : M * 3 ≤ M * number d := by gcongr
    constructor <;> linarith
  · have hn2 : number d = 2 := by omega
    obtain ⟨i, j, hij, h2, h3⟩ := hd.number_eq_two hn2
    have hij' : i.1 < j.1 := hij
    have hj : j.1 ≤ k := Nat.lt_succ_iff.1 j.2
    have hzero : ∀ e : Fin k, ¬(i.1 ≤ e.1 ∧ e.1 < j.1) → ε (charge d e) = a := fun e he ↦ by
      rw [h3, ite_eq_right he, hε.zero]
    rw [hn2] at hpn ⊢
    push_cast at hpn ⊢
    by_cases hadj : j.1 = i.1 + 1
    · -- two neighbours
      have h4 : (k - 1) * a ≤ ∑ e : Fin k, ε (charge d e) := by
        rw [← add_sum_erase _ _ (mem_univ (⟨i.1, by omega⟩ : Fin k))]
        have h5 : ∑ e ∈ univ.erase (⟨i.1, by omega⟩ : Fin k), ε (charge d e) = (k - 1) * a := by
          rw [sum_congr rfl fun e he ↦ hzero e fun h ↦ ne_of_mem_erase he (Fin.ext (by
            change e.1 = i.1
            omega)), sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        rw [h5]
        linarith [hε.nonneg (charge d i.1)]
      have h5 : M / 8 * pairs d ≤ M / 8 * 2 := by gcongr
      constructor <;> linarith
    · -- no neighbours, and some link with the full flux
      have h4 : pairs d = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he ↦ by
        have h5 := (h2 _).1 he.1
        have h6 := (h2 _).1 he.2
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h5 h6
        omega)
      have h5 : ∃ e : Fin k, ¬(i.1 ≤ e.1 ∧ e.1 < j.1) := by
        by_contra! h5
        have h6 := h5 ⟨0, by omega⟩
        have h7 := h5 ⟨k - 1, by omega⟩
        simp only at h6 h7
        refine h1 (funext fun v ↦ Bool.eq_iff_iff.2 ?_)
        rw [h2]
        simp only [path, hk, ite_true, decide_eq_true_eq, Fin.ext_iff]
        omega
      obtain ⟨e, he⟩ := h5
      have h6 : a ≤ ∑ e : Fin k, ε (charge d e) := (hzero e he).symm.trans_le
        (single_le_sum (f := fun e : Fin k ↦ ε (charge d e)) (fun e _ ↦ hε.nonneg _) (mem_univ e))
      rw [h4, Nat.cast_zero, mul_zero, sub_zero]
      constructor <;> linarith

/-! ### The Hamiltonian -/

omit hε in
/-- The amplitudes of the creation and the annihilation of a pair, by the hops along the links. -/
def hopMatrix (w : Fin k → ℝ) (x y : Conf k) : ℝ :=
  ∑ e, if x.1 e.castSucc = x.1 e.succ ∧ y.1 = flip e x.1 then w e else 0

omit hε in
/-- **The Hamiltonian of the chain** on the configurations of the quarks: the energy, and the hops
with the amplitudes `-w_e`. -/
def ham (ε : ℤ → ℝ) (w : Fin k → ℝ) (M : ℝ) : Matrix (Conf k) (Conf k) ℝ :=
  Matrix.of fun x y ↦ (if x = y then energy ε M x.1 else 0) - hopMatrix w x y

omit hε in
theorem flip_symm {e : Fin k} {x y : Fin (k + 1) → Bool}
    (h : x e.castSucc = x e.succ ∧ y = flip e x) : y e.castSucc = y e.succ ∧ x = flip e y := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨by rw [flip_castSucc, flip_succ, h1], (flip_flip e x).symm⟩

omit hε in
theorem hopMatrix_symm (w : Fin k → ℝ) (x y : Conf k) : hopMatrix w x y = hopMatrix w y x :=
  sum_congr rfl fun _ _ ↦ if_congr ⟨flip_symm, flip_symm⟩ rfl rfl

omit hε in
theorem isSymm_ham (w : Fin k → ℝ) : (ham ε w M).IsSymm := IsSymm.ext fun x y ↦ by
  simp only [ham, of_apply]
  rw [hopMatrix_symm w x y]
  by_cases h : x = y
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

omit hε in
theorem hopMatrix_self (w : Fin k → ℝ) (x : Conf k) : hopMatrix w x x = 0 :=
  sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ flip_ne e x.1 h.2.symm

omit hε in
theorem ham_self (w : Fin k → ℝ) (x : Conf k) : ham ε w M x x = energy ε M x.1 := by
  rw [ham, of_apply, ite_eq_left rfl, hopMatrix_self, sub_zero]

omit hε in
theorem ham_ne (w : Fin k → ℝ) {x y : Conf k} (h : x ≠ y) :
    ham ε w M x y = -hopMatrix w x y := by
  rw [ham, of_apply, ite_eq_right h, zero_sub]

omit hε in
theorem hopMatrix_nonneg {w : Fin k → ℝ} (hw : ∀ e, 0 ≤ w e) (x y : Conf k) :
    0 ≤ hopMatrix w x y := sum_nonneg fun e _ ↦ by split_ifs; exacts [hw e, le_rfl]

omit hε in
theorem le_hopMatrix {w : Fin k → ℝ} (hw : ∀ e, 0 ≤ w e) {x y : Conf k} {e : Fin k}
    (h : x.1 e.castSucc = x.1 e.succ) (hy : y.1 = flip e x.1) : w e ≤ hopMatrix w x y := by
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun e ↦
    if x.1 e.castSucc = x.1 e.succ ∧ y.1 = flip e x.1 then w e else 0)
      (fun e _ ↦ by split_ifs; exacts [hw e, le_rfl]) (mem_univ e))
  exact (ite_eq_left ⟨h, hy⟩).symm

omit hε in
/-- **The hops as a form**: they are bounded by the energy of the neighbouring pairs and a
constant. -/
theorem sum_hopMatrix_le {w : Fin k → ℝ} {θ η : ℝ} (hη : 0 < η) (hw : ∀ e, 0 ≤ w e)
    (hw' : ∀ e, w e ≤ θ) (y : Conf k → ℝ) :
    ∑ x, ∑ z, hopMatrix w x z * (y x * y z) ≤
      ∑ x, (θ / η * pairs x.1 + θ * η * k) * y x ^ 2 := by
  -- the weight of a hop
  let l : Fin k → Conf k → ℝ := fun e x ↦ if x.1 e.castSucc = true then 1 / η else η
  have hl : ∀ e x, 0 < l e x := fun e x ↦ by
    simp only [l]; split_ifs <;> positivity
  let f : Fin k → Conf k → Conf k → ℝ := fun e x z ↦
    if x.1 e.castSucc = x.1 e.succ ∧ z.1 = flip e x.1 then w e else 0
  have hf : ∀ e x z, f e x z = f e z x := fun e x z ↦ if_congr ⟨flip_symm, flip_symm⟩ rfl rfl
  have h1 : ∀ e x z, f e x z * (y x * y z) ≤
      f e x z * (l e x * y x ^ 2) / 2 + f e z x * (l e z * y z ^ 2) / 2 := fun e x z ↦ by
    rw [hf e z x]
    by_cases h : x.1 e.castSucc = x.1 e.succ ∧ z.1 = flip e x.1
    · have h2 : l e z = 1 / l e x := by
        simp only [l, h.2, flip_castSucc]
        cases x.1 e.castSucc <;> simp
      have h3 : y x * y z ≤ (l e x * y x ^ 2 + 1 / l e x * y z ^ 2) / 2 := by
        have h4 := hl e x
        have h5 : (l e x * y x ^ 2 + 1 / l e x * y z ^ 2) / 2 - y x * y z =
            (l e x * y x - y z) ^ 2 / (2 * l e x) := by
          field_simp
          ring
        have h6 : 0 ≤ (l e x * y x - y z) ^ 2 / (2 * l e x) := by positivity
        linarith
      have h4 : 0 ≤ f e x z := by simp only [f]; split_ifs; exact hw e
      rw [h2]
      calc _ ≤ f e x z * ((l e x * y x ^ 2 + 1 / l e x * y z ^ 2) / 2) := by gcongr
        _ = _ := by ring
    · have h2 : f e x z = 0 := ite_eq_right h
      rw [h2]
      simp
  have h2 : ∀ e x, ∑ z, f e x z ≤ if x.1 e.castSucc = x.1 e.succ then θ else 0 := fun e x ↦ by
    have hθ0 : 0 ≤ θ := (hw e).trans (hw' e)
    by_cases h : x.1 e.castSucc = x.1 e.succ
    · rw [ite_eq_left h, sum_eq_single (⟨flip e x.1, .step e h x.2⟩ : Conf k)
        (fun z _ hz ↦ ite_eq_right fun h' ↦ hz (Subtype.ext h'.2)) (by simp)]
      simp only [f]
      split_ifs
      exacts [hw' e, hθ0]
    · rw [ite_eq_right h]
      exact (sum_eq_zero fun z _ ↦ ite_eq_right fun h' ↦ h h'.1).le
  calc _ = ∑ e, ∑ x, ∑ z, f e x z * (y x * y z) := by
        simp only [hopMatrix, sum_mul]
        rw [sum_comm (s := (univ : Finset (Fin k)))]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm]
    _ ≤ ∑ e, ∑ x, ∑ z, (f e x z * (l e x * y x ^ 2) / 2 + f e z x * (l e z * y z ^ 2) / 2) :=
        sum_le_sum fun e _ ↦ sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ h1 e x z
    _ = ∑ e, ∑ x, (∑ z, f e x z) * (l e x * y x ^ 2) := by
        refine sum_congr rfl fun e _ ↦ ?_
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun x z ↦ f e z x * (l e z * y z ^ 2) / 2), ← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_add_distrib, sum_mul]
        exact sum_congr rfl fun z _ ↦ by ring
    _ ≤ ∑ e : Fin k, ∑ x, (θ / η * (if x.1 e.castSucc = true ∧ x.1 e.succ = true then 1 else 0) +
          θ * η) * y x ^ 2 := by
        refine sum_le_sum fun e _ ↦ sum_le_sum fun x _ ↦ ?_
        have hθ0 : 0 ≤ θ := (hw e).trans (hw' e)
        have h3 := mul_nonneg (hl e x).le (sq_nonneg (y x))
        refine (mul_le_mul_of_nonneg_right (h2 e x) h3).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h4 : 0 ≤ θ * η := by positivity
        simp only [l]
        cases x.1 e.castSucc <;> cases x.1 e.succ <;> simp <;> first | positivity | skip
        rw [div_eq_mul_inv]
        linarith
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, pairs]
        ring

omit hε in
/-- **The ground state is positive on every configuration.** -/
theorem groundState_pos {w : Fin k → ℝ} (hw : ∀ e, 0 < w e) {E : ℝ} {φ : Conf k → ℝ}
    (hφ : IsGroundState (ham ε w M) E φ) (h0 : ∀ x, 0 ≤ φ x) (x : Conf k) : 0 < φ x := by
  have hneg : ∀ x y : Conf k, x ≠ y → ham ε w M x y ≤ 0 := fun x y h ↦ by
    rw [ham_ne w h]
    exact neg_nonpos.2 (hopMatrix_nonneg (fun e ↦ (hw e).le) x y)
  have h1 : ∀ {x y : Conf k} {e : Fin k}, x.1 e.castSucc = x.1 e.succ → y.1 = flip e x.1 →
      φ x = 0 → φ y = 0 := fun {x y e} h hy hx ↦ by
    have hxy : x ≠ y := fun h' ↦ flip_ne e x.1 (by rw [← hy, h'])
    have h2 := mul_le_of_step hφ h0 hneg hxy (θ := w e) (R := ham ε w M x x - E)
      (by rw [ham_ne w hxy]; exact neg_le_neg (le_hopMatrix (fun e ↦ (hw e).le) h hy)) le_rfl
    rw [hx, mul_zero] at h2
    exact le_antisymm (nonpos_of_mul_nonpos_right h2 (hw e)) (h0 y)
  have h2 : ∀ {d} (h : Reach d), φ ⟨d, h⟩ = 0 ↔ φ ⟨_, .refl⟩ = 0 := fun {d} h ↦ by
    induction h with
    | refl => rfl
    | @step d e h hd ih =>
      rw [← ih]
      have h3 := flip_symm (e := e) (x := d) (y := flip e d) ⟨h, rfl⟩
      exact ⟨h1 (x := ⟨_, .step e h hd⟩) (y := ⟨d, hd⟩) h3.1 h3.2,
        h1 (x := ⟨d, hd⟩) (y := ⟨_, .step e h hd⟩) h rfl⟩
  refine lt_of_le_of_ne (h0 x) fun h ↦ ?_
  have h3 : φ = 0 := funext fun y ↦ (h2 y.2).2 ((h2 x.2).1 h.symm)
  have h4 := hφ.normalized
  rw [h3, zero_dotProduct] at h4
  exact zero_ne_one h4

/-- The configurations of the path. -/
def pathConf (hk : k % 2 = 1) (i : ℕ) : Conf k :=
  if h : i ≤ k then ⟨path k i, reach_path hk h⟩ else ⟨_, .refl⟩

omit hε in
theorem pathConf_val (hk : k % 2 = 1) {i : ℕ} (hi : i ≤ k) : (pathConf hk i).1 = path k i := by
  rw [pathConf, dite_eq_left hi]

/-- Above the resonance the string without quarks has the lowest energy. -/
theorem energy_ge_of_le (hk : 2 ≤ k) (ha : 0 < a) {Δ : ℝ} (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M) {d : Fin (k + 1) → Bool} (hd : Reach d) (h0 : d ≠ path k 0) :
    k * a + Δ ≤ energy ε M d - M / 8 * pairs d := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hka : 2 * a ≤ k * a := by gcongr
  have hM0 : 0 < M := by linarith
  have hsum : 0 ≤ ∑ e : Fin k, ε (charge d e) := sum_nonneg fun e _ ↦ hε.nonneg _
  have hpn : (pairs d : ℝ) ≤ number d := by exact_mod_cast pairs_le_number d
  have hn0 : number d ≠ 0 := fun h ↦ h0 (by rw [path_zero]; exact eq_of_number_eq_zero h)
  have hn1 := hd.number_ne_one
  rw [energy]
  rcases Nat.lt_or_ge 2 (number d) with hn | hn
  · have hn' : (3 : ℝ) ≤ number d := by exact_mod_cast hn
    have h2 : M / 8 * pairs d ≤ M / 8 * number d := by gcongr
    have h3 : M * 3 ≤ M * number d := by gcongr
    linarith
  · have hn2 : number d = 2 := by omega
    obtain ⟨i, j, hij, h2, h3⟩ := hd.number_eq_two hn2
    have hij' : i.1 < j.1 := hij
    have hj : j.1 ≤ k := Nat.lt_succ_iff.1 j.2
    have hzero : ∀ e : Fin k, ¬(i.1 ≤ e.1 ∧ e.1 < j.1) → ε (charge d e) = a := fun e he ↦ by
      rw [h3, ite_eq_right he, hε.zero]
    rw [hn2] at hpn ⊢
    push_cast at hpn ⊢
    by_cases hadj : j.1 = i.1 + 1
    · have h4 : (k - 1) * a ≤ ∑ e : Fin k, ε (charge d e) := by
        rw [← add_sum_erase _ _ (mem_univ (⟨i.1, by omega⟩ : Fin k))]
        have h5 : ∑ e ∈ univ.erase (⟨i.1, by omega⟩ : Fin k), ε (charge d e) = (k - 1) * a := by
          rw [sum_congr rfl fun e he ↦ hzero e fun h ↦ ne_of_mem_erase he (Fin.ext (by
              change e.1 = i.1
              omega)), sum_const, card_erase_of_mem (mem_univ _), card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        rw [h5]
        linarith [hε.nonneg (charge d i.1)]
      have h5 : M / 8 * pairs d ≤ M / 8 * 2 := by gcongr
      linarith
    · have h4 : pairs d = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he ↦ by
        have h5 := (h2 _).1 he.1
        have h6 := (h2 _).1 he.2
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h5 h6
        omega)
      rw [h4, Nat.cast_zero, mul_zero, sub_zero]
      linarith

/-- **The chain of pairs is a model of a string that breaks.** -/
theorem isModel (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) {w : Fin k → ℝ} {θ : ℝ}
    (hw₀ : ∀ e, 0 ≤ w e) (hw : ∀ e, w e ≤ θ) :
    StringBreaking.IsModel (fun x : Conf k ↦ ∑ e : Fin k, ε (charge x.1 e))
      (fun x : Conf k ↦ (number x.1 : ℝ)) (fun x : Conf k ↦ (pairs x.1 : ℝ))
      (Matrix.of (hopMatrix w)) (pathConf hk 0) (pathConf hk k) k a θ := by
  have hS : (pathConf hk 0).1 = path k 0 := pathConf_val hk (by omega)
  have hB : (pathConf hk k).1 = path k k := pathConf_val hk le_rfl
  have hSB : pathConf hk 0 ≠ pathConf hk k := fun h ↦ by
    have h1 := path_injOn hk (show 0 ≤ k by omega) (show k ≤ k from le_rfl)
      (by rw [← hS, ← hB, h])
    omega
  have hnS : number (path k 0) = 0 := by rw [path_zero]; simp [number]
  refine ⟨fun x y ↦ hopMatrix_symm w x y, fun x y ↦ hopMatrix_nonneg hw₀ x y,
    fun x ↦ hopMatrix_self w x, hSB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun {η} hη y ↦
      ?_, fun {M} hM {x} hx hx' ↦ ?_, fun {M Δ} hΔ hΔa hM {x} hx ↦ ?_⟩
  · change hopMatrix w _ _ = 0
    refine sum_eq_zero fun e _ ↦ ite_eq_right fun h ↦ ?_
    have h3 := h.2
    rw [hS, hB, path_zero] at h3
    have h4 : ∀ v : Fin (k + 1), v.1 = 0 ∨ v.1 = k → v.1 = e.1 ∨ v.1 = e.1 + 1 := fun v hv ↦ by
      by_contra hc
      have h5 := congrFun h3 v
      have h6 : ¬(v = e.castSucc ∨ v = e.succ) := by
        simpa only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] using hc
      rw [flip, ite_eq_right h6, path, ite_eq_left hk, decide_eq_false_iff_not] at h5
      exact h5 hv
    have h5 := h4 0 (Or.inl rfl)
    have h6 := h4 (Fin.last k) (Or.inr rfl)
    rw [Fin.val_zero] at h5
    rw [Fin.val_last] at h6
    omega
  · have h1 := energy_string (k := k) (M := 0) hε
    rw [energy, zero_mul, add_zero] at h1
    rw [hS, path_zero]
    exact h1
  · rw [hS, hnS, Nat.cast_zero]
  · rw [hS, path_zero]
    simp [pairs]
  · have h1 := energy_broken (M := 0) hε hk
    rw [energy, zero_mul, add_zero, mul_zero] at h1
    rw [hB]
    exact h1
  · rw [hB, number_path_last hk, Nat.cast_ofNat]
  · rw [hB, Nat.cast_eq_zero]
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ he ↦ ?_)
    have h1 := he.1
    have h2 := he.2
    simp only [path, hk, ite_true, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · exact sum_hopMatrix_le hη hw₀ hw y
  · exact energy_ge hε hk hk3 ha hM x.2 (fun h ↦ hx (Subtype.ext (h.trans hS.symm)))
      fun h ↦ hx' (Subtype.ext (h.trans hB.symm))
  · exact energy_ge_of_le hε (by omega) ha hΔ hΔa hM x.2 fun h ↦
      hx (Subtype.ext (h.trans hS.symm))

/-- **At resonance the string breaks.** On a chain with an odd number `k ≥ 3` of links with the
electric energy `a`, let the hopping amplitudes satisfy `0 < θ₀ ≤ w_e ≤ θ ≤ a / 20`. There are a
mass
`M` with `|2 M - k a| ≤ 40 θ² / a` and a time

`0 < t ≤ π k / (θ₀ (θ₀ / (5 M))^{k - 1})`

such that the amplitude of the transition from the state without quarks, with flux on all links, to
the state with a quark at each end and no flux is at least `1 - 228 θ² / a²`. -/
theorem exists_breaking (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) {w : Fin k → ℝ} {θ₀ θ : ℝ}
    (hθ₀ : 0 < θ₀) (hw₀ : ∀ e, θ₀ ≤ w e) (hw : ∀ e, w e ≤ θ) (hθ : θ ≤ a / 20) :
    ∃ M t : ℝ, |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧ 0 < t ∧
      t ≤ Real.pi * k / (θ₀ * (θ₀ / (5 * M)) ^ (k - 1)) ∧
      1 - 228 * (θ / a) ^ 2 ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (ham ε w M).map Complex.ofReal)) (pathConf hk k) (pathConf hk 0)‖ := by
  have hwpos : ∀ e, 0 < w e := fun e ↦ hθ₀.trans_le (hw₀ e)
  exact (isModel hε hk hk3 ha (fun e ↦ (hwpos e).le) hw).exists_breaking hk3 ha
    ((hwpos ⟨0, by omega⟩).trans_le (hw _)) hθ hθ₀ (p := pathConf hk)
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

/-- **Away from the resonance the string stays for all times.** Let the hopping amplitudes satisfy
`0 ≤ w_e ≤ θ`, `k ≥ 3` odd, `0 < Δ ≤ a / 4`, and `2 M ≥ k a + Δ` or `k a - a / 4 ≤ 2 M ≤ k a - Δ`.
Then the amplitude to find the string without quarks unchanged is at least `1 - 72 θ² / (a Δ)` at
every time. -/
theorem survival_ge (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) {w : Fin k → ℝ} {θ Δ : ℝ}
    (hθ : 0 < θ) (hw₀ : ∀ e, 0 ≤ w e) (hw : ∀ e, w e ≤ θ) (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M ∨ k * a - a / 4 ≤ 2 * M ∧ 2 * M ≤ k * a - Δ) (T : ℝ) :
    1 - 72 * (θ ^ 2 / (a * Δ)) ≤ ‖NormedSpace.exp ((T : ℂ) • (-Complex.I •
      (ham ε w M).map Complex.ofReal)) (pathConf hk 0) (pathConf hk 0)‖ :=
  (isModel hε hk hk3 ha hw₀ hw).survival_ge hk3 ha hθ hΔ hΔa hM T

end PairChain

end LGT
