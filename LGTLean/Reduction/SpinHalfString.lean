/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PairChain
import LGTLean.Reduction.SpinHalfChainGroundState

/-!
# The string and the broken string as paths of spins

A chain with a static charge of spin one half at each end, and `k + 1` vertices between them on
which the filling is staggered: without quarks every second vertex is full and the others are empty.
A path of spins of the sector `LGT.SpinHalfString.sector` has at each vertex a number of quarks, the
difference to this filling (`LGT.SpinHalfString.quarks`). A link with twice the spin `d` has the
energy `a d (d + 2) / 3`, which is `a` for the spin one half, and a quark the mass `M`.

* `LGT.SpinHalfString.gap`, `LGT.SpinHalfString.above`: near `2 M = k a` **all paths other than the
  string and the broken string have a higher energy**.
* `LGT.SpinHalfString.breakingPath`: a path of `k` hops from the string to the broken string.

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace SpinHalfString

open SpinHalfChain

noncomputable section

/-- The number of fermions of a vertex without quarks; `p` is the parity of the full ones. -/
def filling (p v : ℕ) : ℕ := if (v + p) % 2 = 0 then 2 else 0

/-- The number of quarks of a vertex. -/
def quarks (p v : ℕ) (x : Site) : ℕ := if (v + p) % 2 = 0 then 2 - x.number else x.number

/-- The sector: one fermion at each of the two ends, and half filling. -/
def sector (k : ℕ) : Set (ℕ → Site) := sectorPaths (k + 3) 1 (k + 1) (k + 3) 1

/-- The energy of a link with twice the spin `d`. -/
def linkEnergy (a : ℝ) (d : ℤ) : ℝ := a * (d * (d + 2) / 3)

/-- The electric energy of the `k` links between the vertices. -/
def electricEnergy (k : ℕ) (a : ℝ) (s : ℕ → Site) : ℝ :=
  ∑ v ∈ Finset.Ico 2 (k + 2), linkEnergy a (spin s v)

/-- The number of quarks to the left of a vertex. -/
def quarksBelow (p : ℕ) (s : ℕ → Site) (v : ℕ) : ℕ := ∑ u ∈ Finset.Ico 1 v, quarks p u (s u)

/-- The number of the links with quarks at both ends. -/
def pairs (k p : ℕ) (s : ℕ → Site) : ℕ :=
  ((Finset.Ico 1 (k + 1)).filter fun v ↦
    quarks p v (s v) ≠ 0 ∧ quarks p (v + 1) (s (v + 1)) ≠ 0).card

variable {k p : ℕ} {s : ℕ → Site} {a M : ℝ}

theorem linkEnergy_ge (ha : 0 ≤ a) {d : ℤ} (hd : 1 ≤ d) : a ≤ linkEnergy a d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [linkEnergy]
  exact le_mul_of_one_le_right ha (by nlinarith)

theorem linkEnergy_nonneg (ha : 0 ≤ a) {d : ℤ} (hd : 0 ≤ d) : 0 ≤ linkEnergy a d := by
  have h1 : (0 : ℝ) ≤ d := by exact_mod_cast hd
  rw [linkEnergy]
  positivity

theorem left_eq (hs : s ∈ sector k) : s 0 = .up := by
  have h1 := hs.2.2 0 (by omega) (.inl (by omega))
  have h2 := hs.1.nonneg 1 (by omega)
  rw [spin_succ] at h2
  cases h3 : s 0 <;> simp [h3, spin, Site.step, Site.number] at h1 h2 ⊢

theorem right_eq (hs : s ∈ sector k) : s (k + 2) = .down := by
  have h1 := hs.2.2 (k + 2) (by omega) (.inr (by omega))
  have h2 := hs.1.nonneg (k + 2) (by omega)
  have h3 := hs.1.last
  rw [spin_succ] at h3
  cases h4 : s (k + 2) <;> simp only [h4, Site.step, Site.number, Pi.one_apply] at h1 h3 ⊢ <;> omega

theorem spin_one (hs : s ∈ sector k) : spin s 1 = 1 := by
  rw [spin_succ, left_eq hs]
  rfl

theorem spin_end (hs : s ∈ sector k) : spin s (k + 2) = 1 := by
  have h3 := hs.1.last
  rw [spin_succ, right_eq hs] at h3
  simp only [Site.step] at h3
  omega

theorem sum_filling (p m : ℕ) : ∑ v ∈ Finset.Ico 1 (1 + 2 * m), filling p v = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + 2 * (m + 1) = 1 + 2 * m + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, filling, filling]
    split_ifs <;> omega

/-- The numbers of fermions add up to the filling. -/
theorem sum_number (hk : k % 2 = 1) (hs : s ∈ sector k) :
    ∑ v ∈ Finset.Ico 1 (k + 2), ((s v).number : ℤ) =
      ∑ v ∈ Finset.Ico 1 (k + 2), (filling p v : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have h1 := hs.2.1
  rw [total, Finset.sum_range_succ, right_eq hs, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), left_eq hs] at h1
  have h2 := sum_filling p (m + 1)
  rw [show 1 + 2 * (m + 1) = 2 * m + 1 + 2 by ring] at h2
  have h1 : 1 + ∑ v ∈ Finset.Ico 1 (2 * m + 1 + 2), (s v).number + 1 = 2 * m + 1 + 3 := h1
  have h3 : ∑ v ∈ Finset.Ico 1 (2 * m + 1 + 2), (s v).number =
      ∑ v ∈ Finset.Ico 1 (2 * m + 1 + 2), filling p v := by
    rw [h2]
    omega
  exact_mod_cast h3

/-- The number of quarks is even. -/
theorem even_quarks (hk : k % 2 = 1) (hs : s ∈ sector k) : Even (quarksBelow p s (k + 2)) := by
  have h1 := sum_number (p := p) hk hs
  have h2 : ∀ v, ∃ j : ℤ, (quarks p v (s v) : ℤ) = (s v).number - filling p v + 2 * j := fun v ↦ by
    rw [quarks, filling]
    split_ifs
    · refine ⟨2 - (s v).number, ?_⟩
      cases s v <;> simp [Site.number]
    · exact ⟨0, by simp⟩
  choose j hj using h2
  have h3 : (quarksBelow p s (k + 2) : ℤ) = 2 * ∑ v ∈ Finset.Ico 1 (k + 2), j v := by
    rw [quarksBelow, Nat.cast_sum, Finset.sum_congr rfl fun v _ ↦ hj v, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, h1, sub_self, zero_add, Finset.mul_sum]
  rw [← Int.even_natCast, h3]
  exact even_two_mul _

/-- The spin of a link is a half-integer exactly if the number of quarks to its left is even. -/
theorem spin_emod (hs : s ∈ sector k) {v : ℕ} (hv : 1 ≤ v) :
    spin s v % 2 = (1 + quarksBelow p s v : ℤ) % 2 := by
  induction v, hv using Nat.le_induction with
  | base => rw [spin_one hs, quarksBelow]; simp
  | succ v hv ih =>
    have h1 : quarksBelow p s (v + 1) = quarksBelow p s v + quarks p v (s v) :=
      Finset.sum_Ico_succ_top hv _
    have h2 : (s v).step % 2 = (quarks p v (s v) : ℤ) % 2 := by
      rw [quarks]
      split_ifs <;> cases s v <;> simp [Site.step, Site.number]
    rw [spin_succ, h1]
    push_cast
    omega

theorem quarksBelow_mono : Monotone (quarksBelow p s) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

/-- A letter without quarks. -/
theorem eq_of_quarks_eq_zero {v : ℕ} {x : Site} (h : quarks p v x = 0) :
    x = if (v + p) % 2 = 0 then .full else .empty := by
  rw [quarks] at h
  split_ifs at h ⊢ <;> cases x <;> simp_all [Site.number]

/-- **The string**: no quarks. -/
def string (k p v : ℕ) : Site :=
  if v = 0 then .up else if v = k + 2 then .down else if k + 2 < v then .empty else
    if (v + p) % 2 = 0 then .full else .empty

/-- **The broken string**: one quark next to each of the two static charges. -/
def broken (k p v : ℕ) : Site :=
  if v = 1 then .down else if v = k + 1 then .up else string k p v

/-- A path without quarks is the string. -/
theorem eq_string (hs : s ∈ sector k) (h : quarksBelow p s (k + 2) = 0) : s = string k p := by
  have h1 := Finset.sum_eq_zero_iff.1 h
  funext v
  rw [string]
  split_ifs with h2 h3 h4 h5
  · rw [h2, left_eq hs]
  · rw [h3, right_eq hs]
  · exact hs.1.empty v (by omega)
  · have h6 := eq_of_quarks_eq_zero (h1 v (Finset.mem_Ico.2 (by omega)))
    rwa [ite_eq_left h5] at h6
  · have h6 := eq_of_quarks_eq_zero (h1 v (Finset.mem_Ico.2 (by omega)))
    rwa [ite_eq_right h5] at h6

/-- A path with two quarks and no flux between the vertices is the broken string. -/
theorem eq_broken (hk : 1 ≤ k) (hs : s ∈ sector k) (h : quarksBelow p s (k + 2) = 2)
    (h0 : ∀ v ∈ Finset.Ico 2 (k + 2), spin s v = 0) : s = broken k p := by
  have h1 : s 1 = .down := by
    have h2 := h0 2 (Finset.mem_Ico.2 (by omega))
    rw [spin_succ, spin_one hs] at h2
    cases h3 : s 1 <;> simp [h3, Site.step] at h2 ⊢
  have h2 : s (k + 1) = .up := by
    have h2 := spin_end hs
    rw [spin_succ, h0 (k + 1) (Finset.mem_Ico.2 (by omega))] at h2
    cases h3 : s (k + 1) <;> simp [h3, Site.step] at h2 ⊢
  have hq : ∀ v, ∀ x : Site, x.number = 1 → quarks p v x = 1 := fun v x hx ↦ by
    rw [quarks, hx]
    split_ifs <;> rfl
  have h3 : ∑ v ∈ Finset.Ico 2 (k + 1), quarks p v (s v) = 0 := by
    rw [quarksBelow, Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
      h1, h2, hq _ _ rfl, hq _ _ rfl, one_add_one_eq_two] at h
    omega
  have h4 := Finset.sum_eq_zero_iff.1 h3
  funext v
  rw [broken, string]
  split_ifs with g1 g2 g3 g4 g5 g6
  · rw [g1, h1]
  · rw [g2, h2]
  · rw [g3, left_eq hs]
  · rw [g4, right_eq hs]
  · exact hs.1.empty v (by omega)
  · have h6 := eq_of_quarks_eq_zero (h4 v (Finset.mem_Ico.2 (by omega)))
    rwa [ite_eq_left g6] at h6
  · have h6 := eq_of_quarks_eq_zero (h4 v (Finset.mem_Ico.2 (by omega)))
    rwa [ite_eq_right g6] at h6

theorem electricEnergy_nonneg (ha : 0 ≤ a) (hs : s ∈ sector k) : 0 ≤ electricEnergy k a s :=
  Finset.sum_nonneg fun v hv ↦ linkEnergy_nonneg ha (hs.1.nonneg v (by
    have := Finset.mem_Ico.1 hv
    omega))

/-- Some flux costs at least the energy of one link. -/
theorem electricEnergy_ge (ha : 0 ≤ a) (hs : s ∈ sector k) {v : ℕ} (hv : v ∈ Finset.Ico 2 (k + 2))
    (h : spin s v ≠ 0) : a ≤ electricEnergy k a s := by
  have hn : ∀ u ∈ Finset.Ico 2 (k + 2), 0 ≤ spin s u := fun u hu ↦ hs.1.nonneg u (by
    have := Finset.mem_Ico.1 hu
    omega)
  exact (linkEnergy_ge ha (by have := hn v hv; omega)).trans
    (Finset.single_le_sum (f := fun v ↦ linkEnergy a (spin s v))
      (fun u hu ↦ linkEnergy_nonneg ha (hn u hu)) hv)

theorem pairs_le : pairs k p s ≤ quarksBelow p s (k + 2) := by
  rw [pairs, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun v ↦ quarks p v (s v)) fun v _ ↦ ?_).trans
    (quarksBelow_mono (p := p) (s := s) (by omega : k + 1 ≤ k + 2))
  split_ifs with h
  · exact Nat.one_le_iff_ne_zero.2 h.1
  · exact Nat.zero_le _

/-- Two neighbouring quarks leave the flux on all other links. -/
theorem electricEnergy_ge_of_pair (ha : 0 ≤ a) (hk : 1 ≤ k) (hs : s ∈ sector k)
    (h : quarksBelow p s (k + 2) = 2) (hp : pairs k p s ≠ 0) :
    (k - 1) * a ≤ electricEnergy k a s := by
  obtain ⟨v, hv⟩ := Finset.card_ne_zero.1 hp
  obtain ⟨hv, hv1, hv2⟩ := Finset.mem_filter.1 hv
  have hv := Finset.mem_Ico.1 hv
  have e1 : quarksBelow p s (v + 1) = quarksBelow p s v + quarks p v (s v) :=
    Finset.sum_Ico_succ_top hv.1 _
  have e2 : quarksBelow p s (v + 1 + 1) = quarksBelow p s (v + 1) + quarks p (v + 1) (s (v + 1)) :=
    Finset.sum_Ico_succ_top (by omega) _
  have e3 := quarksBelow_mono (p := p) (s := s) (by omega : v + 1 + 1 ≤ k + 2)
  have h1 : ∀ u ∈ (Finset.Ico 2 (k + 2)).erase (v + 1), a ≤ linkEnergy a (spin s u) := fun u hu ↦ by
    obtain ⟨hu1, hu2⟩ := Finset.mem_erase.1 hu
    have hu2 := Finset.mem_Ico.1 hu2
    have h2 := spin_emod (p := p) hs (by omega : 1 ≤ u)
    have h3 := hs.1.nonneg u (by omega)
    refine linkEnergy_ge ha ?_
    rcases Nat.lt_or_ge u (v + 1) with h4 | h4
    · have h5 := quarksBelow_mono (p := p) (s := s) (by omega : u ≤ v)
      omega
    · have h5 := quarksBelow_mono (p := p) (s := s) (by omega : v + 1 + 1 ≤ u)
      have h6 := quarksBelow_mono (p := p) (s := s) (by omega : u ≤ k + 2)
      omega
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  have h3 : v + 1 ∈ Finset.Ico 2 (k + 2) := Finset.mem_Ico.2 (by omega)
  rw [Finset.card_erase_of_mem h3, Nat.card_Ico, nsmul_eq_mul,
    show k + 2 - 2 - 1 = k - 1 by omega, Nat.cast_sub hk, Nat.cast_one] at h2
  refine h2.trans ?_
  rw [electricEnergy, ← Finset.add_sum_erase _ _ h3]
  have h4 := linkEnergy_nonneg ha (hs.1.nonneg (v + 1) (by omega))
  linarith

/-- **All paths other than the string and the broken string have a higher energy** near the
resonance `2 M = k a`, with a part of the energy of the neighbouring quarks to spare. -/
theorem gap (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) (hres : |k * a - 2 * M| ≤ a / 4)
    (hs : s ∈ sector k) (h0 : s ≠ string k p) (h1 : s ≠ broken k p) :
    max (k * a) (2 * M) + a / 2 ≤
      electricEnergy k a s + M * quarksBelow p s (k + 2) - M / 8 * pairs k p s := by
  obtain ⟨r1, r2⟩ := abs_le.1 hres
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  have hM : 0 < M := by linarith
  have hE := electricEnergy_nonneg ha.le hs
  have hP : (pairs k p s : ℝ) ≤ quarksBelow p s (k + 2) := by exact_mod_cast pairs_le
  have hP' : M / 8 * pairs k p s ≤ M / 8 * quarksBelow p s (k + 2) := by gcongr
  have hmax : max (k * a) (2 * M) ≤ 2 * M + a / 4 := max_le (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := even_quarks (p := p) hk hs
  have hj0 : j ≠ 0 := fun h ↦ h0 (eq_string hs (by omega))
  rcases Nat.lt_or_ge 1 j with h2 | h2
  · have h3 : (4 : ℝ) ≤ quarksBelow p s (k + 2) := by exact_mod_cast (by omega)
    nlinarith
  · have h3 : quarksBelow p s (k + 2) = 2 := by omega
    rw [h3] at hP' ⊢
    push_cast at hP' ⊢
    by_cases hp : pairs k p s = 0
    · have h4 : ∃ v ∈ Finset.Ico 2 (k + 2), spin s v ≠ 0 := by
        by_contra h5
        push Not at h5
        exact h1 (eq_broken (by omega) hs h3 h5)
      obtain ⟨v, hv, hv'⟩ := h4
      have h5 := electricEnergy_ge ha.le hs hv hv'
      rw [hp, Nat.cast_zero, mul_zero, sub_zero]
      linarith
    · have h5 := electricEnergy_ge_of_pair ha.le (by omega) hs h3 hp
      linarith

/-- Above the resonance the string has the lowest energy. -/
theorem above (hk : k % 2 = 1) (hk3 : 3 ≤ k) (ha : 0 < a) {Δ : ℝ} (hΔ : 0 < Δ) (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M) (hs : s ∈ sector k) (h0 : s ≠ string k p) :
    k * a + Δ ≤ electricEnergy k a s + M * quarksBelow p s (k + 2) - M / 8 * pairs k p s := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  have hM0 : 0 < M := by linarith
  have hE := electricEnergy_nonneg ha.le hs
  have hP : (pairs k p s : ℝ) ≤ quarksBelow p s (k + 2) := by exact_mod_cast pairs_le
  have hP' : M / 8 * pairs k p s ≤ M / 8 * quarksBelow p s (k + 2) := by gcongr
  obtain ⟨j, hj⟩ := even_quarks (p := p) hk hs
  have hj0 : j ≠ 0 := fun h ↦ h0 (eq_string hs (by omega))
  rcases Nat.lt_or_ge 1 j with h2 | h2
  · have h3 : (4 : ℝ) ≤ quarksBelow p s (k + 2) := by exact_mod_cast (by omega)
    nlinarith
  · have h3 : quarksBelow p s (k + 2) = 2 := by omega
    rw [h3] at hP' ⊢
    push_cast at hP' ⊢
    by_cases hp : pairs k p s = 0
    · rw [hp, Nat.cast_zero, mul_zero, sub_zero]
      linarith
    · have h5 := electricEnergy_ge_of_pair ha.le (by omega) hs h3 hp
      linarith

/-! ### The path from the string to the broken string -/

/-- The letter of a vertex without quarks. -/
def fill (p v : ℕ) : Site := if (v + p) % 2 = 0 then .full else .empty

theorem string_eq_fill {v : ℕ} (h : 1 ≤ v) (h' : v ≤ k + 1) : string k p v = fill p v := by
  rw [string, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), fill]

theorem step_up : Site.up.step = 1 := rfl

theorem step_down : Site.down.step = -1 := rfl

theorem fill_step (p v : ℕ) : (fill p v).step = 0 := by
  rw [fill]
  split_ifs <;> rfl

theorem quarks_fill (p v : ℕ) : quarks p v (fill p v) = 0 := by
  rw [quarks, fill]
  split_ifs <;> rfl

/-- **The paths between the string and the broken string**: a pair of quarks is created next to the
last quark, and one of the two annihilates with it. -/
def breakingPath (k p i v : ℕ) : Site :=
  if i = 0 then string k p v else
    if i % 2 = 1 then (if v = 1 then .down else if v = i + 1 then .up else string k p v) else
      if v = 1 ∨ v = i + 1 then .down else if v = i ∨ v = i + 2 then .up else string k p v

theorem breakingPath_zero : breakingPath k p 0 = string k p := rfl

theorem breakingPath_last (hk : k % 2 = 1) : breakingPath k p k = broken k p := by
  funext v
  rw [breakingPath, ite_eq_right (by omega), ite_eq_left hk, broken]

theorem spin_breakingPath {i v : ℕ} (hi : i ≤ k) (hk : k % 2 = 1) (hv : 1 ≤ v) (hv' : v ≤ k + 2) :
    spin (breakingPath k p i) v = if i = 0 ∨ v = 1 ∨ (i % 2 = 0 ∧ v = i + 1) ∨
      i + 1 + (i + 1) % 2 < v then 1 else 0 := by
  induction v, hv using Nat.le_induction with
  | base =>
    have h0 : breakingPath k p i 0 = .up := by
      simp only [breakingPath, string, ite_true, zero_ne_one, false_or, ite_false,
        (Nat.succ_ne_zero _).symm, Nat.succ_eq_add_one]
      split_ifs <;> first | rfl | omega
    rw [spin_succ, ite_eq_left (by omega), h0]
    rfl
  | succ v hv ih =>
    rw [spin_succ, ih (by omega)]
    have h1 : v ≤ k + 1 := by omega
    simp only [breakingPath, string_eq_fill hv h1]
    split_ifs <;> simp only [step_up, step_down, fill_step] <;> omega

theorem electricEnergy_breakingPath_le (ha : 0 ≤ a) {i : ℕ} (hi : i ≤ k) (hk : k % 2 = 1) :
    electricEnergy k a (breakingPath k p i) ≤ k * a := by
  have h1 : ∀ v ∈ Finset.Ico 2 (k + 2), linkEnergy a (spin (breakingPath k p i) v) ≤ a :=
    fun v hv ↦ by
      have := Finset.mem_Ico.1 hv
      rw [spin_breakingPath hi hk (by omega) (by omega), linkEnergy]
      split_ifs
      · norm_num
      · simpa using ha
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rwa [Nat.card_Ico, nsmul_eq_mul, show k + 2 - 2 = k by omega] at h2

theorem electricEnergy_string (hk : k % 2 = 1) : electricEnergy k a (string k p) = k * a := by
  rw [electricEnergy, Finset.sum_congr rfl fun v hv ↦ by
    have := Finset.mem_Ico.1 hv
    rw [← breakingPath_zero, spin_breakingPath (Nat.zero_le k) hk (by omega) (by omega),
      ite_eq_left (.inl rfl), linkEnergy]]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show k + 2 - 2 = k by omega]
  norm_num

theorem electricEnergy_broken (hk : k % 2 = 1) : electricEnergy k a (broken k p) = 0 := by
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have := Finset.mem_Ico.1 hv
  rw [← breakingPath_last hk, spin_breakingPath le_rfl hk (by omega) (by omega),
    ite_eq_right (by omega), linkEnergy]
  simp

theorem quarksBelow_string : quarksBelow p (string k p) (k + 2) = 0 :=
  Finset.sum_eq_zero fun v hv ↦ by
    have := Finset.mem_Ico.1 hv
    rw [string_eq_fill (by omega) (by omega), quarks_fill]

theorem quarksBelow_breakingPath_le (i : ℕ) :
    quarksBelow p (breakingPath k p i) (k + 2) ≤ 4 := by
  have h1 : ∀ v ∈ Finset.Ico 1 (k + 2), quarks p v (breakingPath k p i v) ≤
      (if v = 1 then 1 else 0) + (if v = i then 1 else 0) + (if v = i + 1 then 1 else 0) +
        if v = i + 2 then 1 else 0 := fun v hv ↦ by
    have := Finset.mem_Ico.1 hv
    have hq : ∀ x : Site, x.number = 1 → quarks p v x = 1 := fun x hx ↦ by
      rw [quarks, hx]
      split_ifs <;> rfl
    simp only [breakingPath, string_eq_fill (k := k) (p := p) this.1 (by omega)]
    split_ifs <;> simp only [quarks_fill, hq .up rfl, hq .down rfl] <;> omega
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  split_ifs <;> omega

theorem quarksBelow_broken (hk : 1 ≤ k) : quarksBelow p (broken k p) (k + 2) = 2 := by
  have hq : ∀ v, ∀ x : Site, x.number = 1 → quarks p v x = 1 := fun v x hx ↦ by
    rw [quarks, hx]
    split_ifs <;> rfl
  have h1 : ∀ v ∈ Finset.Ico 1 (k + 2), quarks p v (broken k p v) =
      (if v = 1 then 1 else 0) + if v = k + 1 then 1 else 0 := fun v hv ↦ by
    have := Finset.mem_Ico.1 hv
    simp only [broken, string_eq_fill (k := k) (p := p) this.1 (by omega)]
    split_ifs <;> simp only [quarks_fill, hq _ .up rfl, hq _ .down rfl] <;> omega
  rw [quarksBelow, Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_Ico.2 (by omega)), ite_eq_left (Finset.mem_Ico.2 (by omega))]

theorem pairs_string : pairs k p (string k p) = 0 :=
  Nat.le_zero.1 (pairs_le.trans_eq quarksBelow_string)

theorem pairs_broken (hk : 2 ≤ k) : pairs k p (broken k p) = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv h ↦ ?_)
  have := Finset.mem_Ico.1 hv
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ u, 2 ≤ u → u ≤ k → quarks p u (broken k p u) = 0 := fun u hu hu' ↦ by
    rw [broken, ite_eq_right (by omega), ite_eq_right (by omega),
      string_eq_fill (by omega) (by omega), quarks_fill]
  by_cases h4 : v = 1
  · exact h2 (h3 _ (by omega) (by omega))
  · exact h1 (h3 _ (by omega) (by omega))

/-- **A step of the path** creates a pair on a link with the letters of the filling: the quarks are
in the state that removes the flux of the link, or they annihilate such a pair. -/
theorem breakingPath_step (hk : k % 2 = 1) {i : ℕ} (hi : i < k) :
    ∃ v, 1 ≤ v ∧ v ≤ k ∧
      ((breakingPath k p i v = fill p v ∧ breakingPath k p i (v + 1) = fill p (v + 1) ∧
        spin (breakingPath k p i) v = 1 ∧
          breakingPath k p (i + 1) = replace (breakingPath k p i) v .down .up) ∨
      (breakingPath k p (i + 1) v = fill p v ∧ breakingPath k p (i + 1) (v + 1) = fill p (v + 1) ∧
        spin (breakingPath k p (i + 1)) v = 0 ∧
          breakingPath k p i = replace (breakingPath k p (i + 1)) v .up .down)) := by
  by_cases h0 : i = 0
  · subst h0
    have hk1 : 1 + 1 ≤ k + 1 := by omega
    refine ⟨1, le_rfl, by omega, .inl ⟨string_eq_fill (k := k) le_rfl (by omega),
      string_eq_fill (k := k) (by omega) hk1, ?_, funext fun v ↦ ?_⟩⟩
    · rw [spin_breakingPath (Nat.zero_le k) hk le_rfl (by omega), ite_eq_left (.inl rfl)]
    · simp only [breakingPath, replace, zero_add, Nat.one_mod, one_ne_zero, ite_true, ite_false]
  by_cases h1 : i % 2 = 1
  · refine ⟨i + 2, by omega, by omega, .inl ⟨?_, ?_, ?_, funext fun v ↦ ?_⟩⟩
    · rw [breakingPath, ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
        ite_eq_right (by omega), string_eq_fill (by omega) (by omega)]
    · rw [breakingPath, ite_eq_right h0, ite_eq_left h1, ite_eq_right (by omega),
        ite_eq_right (by omega), string_eq_fill (by omega) (by omega)]
    · rw [spin_breakingPath hi.le hk (by omega) (by omega), ite_eq_left (by omega)]
    · simp only [breakingPath, replace, h0, h1, ite_true, ite_false, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, show ¬(i + 1) % 2 = 1 by omega]
      split_ifs <;> first | rfl | omega
  · refine ⟨i, by omega, by omega, .inr ⟨?_, ?_, ?_, funext fun v ↦ ?_⟩⟩
    · rw [breakingPath, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), string_eq_fill (by omega) (by omega)]
    · rw [breakingPath, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), string_eq_fill (by omega) (by omega)]
    · rw [spin_breakingPath hi hk (by omega) (by omega), ite_eq_right (by omega)]
    · simp only [breakingPath, replace, h0, h1, ite_true, ite_false, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, show (i + 1) % 2 = 1 by omega]
      split_ifs <;> first | rfl | omega

theorem breakingPath_mem (hk : k % 2 = 1) {i : ℕ} (hi : i ≤ k) :
    breakingPath k p i ∈ sector k := by
  have hend : breakingPath k p i (k + 2) = .down := by
    simp only [breakingPath, string]
    split_ifs <;> first | rfl | omega
  have hlast : spin (breakingPath k p i) (k + 3) = 0 := by
    rw [spin_succ, spin_breakingPath hi hk (by omega) le_rfl, ite_eq_left (by omega), hend]
    rfl
  refine ⟨⟨fun v hv ↦ ?_, fun v hv ↦ ?_, hlast⟩, ?_, fun v hv hv' ↦ ?_⟩
  · simp only [breakingPath, string]
    split_ifs <;> first | rfl | omega
  · rcases Nat.lt_or_ge v 1 with h1 | h1
    · obtain rfl : v = 0 := by omega
      simp [spin]
    rcases Nat.lt_or_ge (k + 2) v with h2 | h2
    · obtain rfl : v = k + 3 := by omega
      exact hlast.ge
    · rw [spin_breakingPath hi hk h1 h2]
      split_ifs <;> norm_num
  · have hfill : ∀ v, (fill p v).number + (fill p (v + 1)).number = 2 := fun v ↦ by
      rw [fill, fill]
      split_ifs <;> first | rfl | omega
    clear hend hlast
    induction i with
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have h1 : ∑ v ∈ Finset.Ico 1 (2 * m + 1 + 2), (string (2 * m + 1) p v).number =
          2 * (m + 1) := by
        rw [← sum_filling p (m + 1), show 1 + 2 * (m + 1) = 2 * m + 1 + 2 by ring]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have := Finset.mem_Ico.1 hv
        rw [string_eq_fill (by omega) (by omega), fill, filling]
        split_ifs <;> rfl
      have h2 : (string (2 * m + 1) p (2 * m + 3)).number = 1 := by
        rw [string, ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      have h3 : (string (2 * m + 1) p 0).number = 1 := rfl
      rw [breakingPath_zero, total, Finset.sum_range_succ, h2, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
      have h4 : ∑ v ∈ Finset.Ico (0 + 1) (2 * m + 3), (string (2 * m + 1) p v).number =
          2 * (m + 1) := h1
      omega
    | succ i ih =>
      have h1 := ih (by omega)
      obtain ⟨v, hv, hv', ⟨g1, g2, -, g3⟩ | ⟨g1, g2, -, g3⟩⟩ :=
        breakingPath_step (p := p) hk (by omega : i < k)
      · have h2 := sum_replace (N := k + 3) (s := breakingPath k p i) (n := v) (by omega) .down .up
          fun _ a ↦ a.number
        have h3 := hfill v
        have h4 : Site.down.number + Site.up.number = 2 := rfl
        rw [g1, g2, ← g3] at h2
        simp only [total] at h1 ⊢
        omega
      · have h2 := sum_replace (N := k + 3) (s := breakingPath k p (i + 1)) (n := v) (by omega)
          .up .down fun _ a ↦ a.number
        have h3 := hfill v
        have h4 : Site.up.number + Site.down.number = 2 := rfl
        rw [g1, g2, ← g3] at h2
        simp only [total] at h1 ⊢
        omega
  · simp only [breakingPath, string]
    split_ifs <;> first | rfl | omega

/-- The configurations of the path are different. -/
theorem breakingPath_injOn (hk : k % 2 = 1) : Set.InjOn (breakingPath k p) (Set.Iic k) := by
  have key : ∀ i j, i < j → j ≤ k → breakingPath k p i ≠ breakingPath k p j := fun i j hij hj h ↦ by
    have h1 : ∀ v, 1 ≤ v → v ≤ k + 2 → spin (breakingPath k p i) v =
        spin (breakingPath k p j) v := fun v _ _ ↦ by rw [h]
    have h2 := fun v hv hv' ↦ (spin_breakingPath (p := p) (hij.le.trans hj) hk hv hv').symm.trans
      ((h1 v hv hv').trans (spin_breakingPath hj hk hv hv'))
    by_cases h3 : i = 0
    · have h4 := h2 2 (by omega) (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at h4
      exact one_ne_zero h4
    by_cases h5 : i % 2 = 0
    · have h4 := h2 (i + 1) (by omega) (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at h4
      exact one_ne_zero h4
    by_cases h6 : j = i + 1
    · have h4 := h2 (i + 3) (by omega) (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at h4
      exact one_ne_zero h4
    · have h4 := h2 (i + 2) (by omega) (by omega)
      rw [ite_eq_left (by omega), ite_eq_right (by omega)] at h4
      exact one_ne_zero h4
  intro i hi j hj h
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1 hj)
  · exact h1
  · exact absurd h.symm (key j i h1 hi)

end

end SpinHalfString

end LGT
