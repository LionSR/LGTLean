/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.ChargeSectors
import LGTLean.Models.Schwinger.HeightOrdering

/-!
# The ordering of the charge sectors of the lattice Schwinger model

arXiv:2409.13510, `main.tex`, lines 375–379, conjectures for the lattice Schwinger model on an
open chain of `N` sites, at `μ = θ = 0`, that the lowest energies `E^{(q)}` of the sectors of
charge `q` satisfy `E^{(q)} < E^{(q+1)}` for `q ≥ 0` and `E^{(q)} < E^{(q-1)}` for `q ≤ 0`.

This file proves the first half for every even `N` and every real mass, and reduces the second
half to one inequality:

* `LGT.Schwinger.chargeEnergy_lt_succ` — `E^{(q)} < E^{(q+1)}` for `0 ≤ q < N / 2`, if `J > 0`
  and `w ≥ 0`;
* `LGT.Schwinger.chargeEnergy_neg_ordering_iff` — the second half holds if and only if
  `E^{(0)} < E^{(-1)}`.

The inequality `E^{(0)} < E^{(-1)}` fails for some negative masses
(`LGT.Schwinger.chargeEnergy_neg_one_lt_zero_ten_sites`). For a range of positive
masses it is proved in `LGTLean/Models/Schwinger/ChargeSectorsPositiveMass.lean`.

The configurations of the spins are written as height configurations, the partial sums of the
charges, and the results of `LGTLean/Models/Schwinger/HeightOrdering.lean` are applied.
-/

open Finset

noncomputable section

namespace LGT

namespace Schwinger

open HardCoreBoson HeightSystem WalkEnergy

variable {k : ℕ}

/-- The charge of the site `v`. -/
abbrev siteCharge (s : Fin (2 * k + 1 + 1) → Bool) (v : Fin (2 * k + 1 + 1)) : ℤ :=
  charge (bccjBackground 0) s v

theorem siteCharge_eq (s : Fin (2 * k + 1 + 1) → Bool) (v : Fin (2 * k + 1 + 1)) :
    siteCharge s v = (if s v then 1 else 0) - (((v : ℕ) % 2 : ℕ) : ℤ) := by
  simp [siteCharge, charge, chargeOf, bccjBackground]

/-- The heights: the partial sums of the charges. -/
def heights (s : Fin (2 * k + 1 + 1) → Bool) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  ∑ v : Fin (2 * k + 1 + 1), if (v : ℕ) < j then siteCharge s v else 0

theorem heights_step (s : Fin (2 * k + 1 + 1) → Bool) (v : Fin (2 * k + 1 + 1))
    {i j : Fin (2 * k + 3 + 1)} (hi : (i : ℕ) = v) (hj : (j : ℕ) = v + 1) :
    heights s j - heights s i = siteCharge s v := by
  rw [heights, heights, ← sum_sub_distrib, sum_eq_single v]
  · simp [hi, hj]
  · intro b _ hb
    have : (b : ℕ) ≠ v := fun h ↦ hb (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | simp
  · simp

theorem heights_last (s : Fin (2 * k + 1 + 1) → Bool) {j : Fin (2 * k + 3 + 1)}
    (hj : 2 * k + 2 ≤ (j : ℕ)) : heights s j = totalCharge s := by
  refine sum_congr rfl fun v _ ↦ ?_
  rw [ite_eq_left (by omega)]

theorem heights_zero (s : Fin (2 * k + 1 + 1) → Bool) {j : Fin (2 * k + 3 + 1)}
    (hj : (j : ℕ) = 0) : heights s j = 0 :=
  sum_eq_zero fun v _ ↦ by rw [ite_eq_right (by omega)]

theorem heights_mem (s : Fin (2 * k + 1 + 1) → Bool) :
    Steps (heights s) ∧ ∀ j, ends k j → heights s j = endValue k 0 (totalCharge s) j := by
  constructor
  · intro i j hij
    by_cases h : (i : ℕ) < 2 * k + 2
    · rw [heights_step s ⟨i, h⟩ rfl hij.symm, siteCharge_eq]
      simp only [lower]
      split_ifs <;> omega
    · rw [heights_last s (j := j) (by omega), heights_last s (j := i) (by omega), sub_self]
      simp only [lower]
      split_ifs <;> omega
  · intro j hj
    simp only [endValue]
    split_ifs with h
    · exact heights_zero s h
    · exact heights_last s (by simp only [ends, window] at hj; omega)

/-- The spins of a height configuration. -/
def spins (L : Fin (2 * k + 3 + 1) → ℤ) (v : Fin (2 * k + 1 + 1)) : Bool :=
  decide (L ⟨v + 1, by omega⟩ - L ⟨v, by omega⟩ + (((v : ℕ) % 2 : ℕ) : ℤ) = 1)

theorem spins_heights (s : Fin (2 * k + 1 + 1) → Bool) : spins (heights s) = s := by
  funext v
  rw [spins, heights_step s v rfl rfl, siteCharge_eq]
  cases s v <;> simp

theorem siteCharge_spins {L : Fin (2 * k + 3 + 1) → ℤ} (h : Steps L)
    (v : Fin (2 * k + 1 + 1)) :
    siteCharge (spins L) v = L ⟨v + 1, by omega⟩ - L ⟨v, by omega⟩ := by
  have h1 := h ⟨v, by omega⟩ ⟨v + 1, by omega⟩ rfl
  rw [siteCharge_eq, spins]
  simp only [lower] at h1
  by_cases h2 : L ⟨v + 1, by omega⟩ - L ⟨v, by omega⟩ + (((v : ℕ) % 2 : ℕ) : ℤ) = 1
  · simp only [h2, decide_true, ite_true]
    omega
  · simp only [h2, decide_false, Bool.false_eq_true, ite_false]
    split_ifs at h1 <;> omega

theorem heights_spins {q : ℤ} (L : Chain k 0 q) : heights (spins L.1) = L.1 := by
  funext ⟨j, hj⟩
  induction j with
  | zero => rw [heights_zero _ rfl, L.2.2 _ (.inl rfl)]; rfl
  | succ j ih =>
    have h1 := ih (by omega)
    by_cases h : j < 2 * k + 2
    · have h2 := heights_step (spins L.1) ⟨j, h⟩ (i := ⟨j, by omega⟩) (j := ⟨j + 1, hj⟩) rfl rfl
      rw [siteCharge_spins L.2.1, h1] at h2
      exact sub_left_injective h2
    · rw [heights_last _ (by simp only; omega), ← heights_last _ (j := ⟨j, by omega⟩)
        (by simp only; omega), h1]
      exact L.fixed (.inr (by simp only; omega)) (.inr (by simp only; omega)) (by
        have hj' : j ≠ 0 := by omega
        simp [endValue, hj'])

/-- The spin configurations of charge `q` as height configurations from `0` to `q`. -/
def heightEquiv (k : ℕ) (q : ℤ) :
    {s : Fin (2 * k + 1 + 1) → Bool // totalCharge s = q} ≃ Chain k 0 q where
  toFun s := ⟨heights s.1, by
    have h := heights_mem s.1
    rw [s.2] at h
    exact h⟩
  invFun L := ⟨spins L.1, by
    rw [← heights_last _ (j := Fin.last _) (by simp), heights_spins,
      L.2.2 _ (.inr (by simp))]
    simp [endValue]⟩
  left_inv s := Subtype.ext (spins_heights s.1)
  right_inv L := Subtype.ext (heights_spins L)

/-- The potential of the heights is the diagonal energy up to a constant. -/
theorem potential_heights (J m : ℝ) (s : Fin (2 * k + 1 + 1) → Bool) :
    potential J m (weight k) (heights s) = diagEnergy J m s + m * (k + 1) := by
  have h1 : ∑ j, weight k j * heights s j ^ 2 = ∑ e, flux (bccjBackground 0) s e ^ 2 := by
    rw [Fin.sum_univ_succ (n := 2 * k + 3), Fin.sum_univ_castSucc (n := 2 * k + 2),
      Fin.sum_univ_castSucc (n := 2 * k + 1)]
    have e1 : weight k 0 = 0 := by simp [weight, windowWeight]
    have e2 : weight k (Fin.last (2 * k + 2)).succ = 0 := by simp [weight, windowWeight]
    have e3 : weight k (Fin.last (2 * k + 1)).castSucc.succ = 0 := by simp [weight, windowWeight]
    rw [e1, e2, e3, zero_mul, zero_mul, zero_mul, add_zero, add_zero, zero_add]
    refine sum_congr rfl fun e _ ↦ ?_
    have e4 : weight k e.castSucc.castSucc.succ = 1 := by
      simp only [weight, windowWeight, Fin.val_succ, Fin.val_castSucc]
      rw [ite_eq_left (by omega)]
    have e5 : heights s e.castSucc.castSucc.succ = flux (bccjBackground 0) s e := by
      rw [heights, flux, ← sum_filter]
      refine sum_congr (ext fun v ↦ ?_) fun _ _ ↦ rfl
      simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Fin.val_succ,
        Fin.val_castSucc]
      omega
    rw [e4, e5, one_mul]
  have h2 : particles (heights s) = ∑ v, |siteCharge s v| := by
    rw [particles, Fin.sum_univ_castSucc (n := 2 * k + 2),
      heights_last s (j := (Fin.last (2 * k + 2)).succ) (by simp),
      heights_last s (j := (Fin.last (2 * k + 2)).castSucc) (by simp), sub_self, abs_zero,
      add_zero]
    exact sum_congr rfl fun v _ ↦ by rw [heights_step s v rfl rfl]
  rw [potential, h1, h2, diagEnergy, sum_bccjMass, ← mul_sum]
  push_cast
  ring

/-! ### Hops -/

theorem siteCharge_exchange (e : Fin (2 * k + 1)) (s : Fin (2 * k + 1 + 1) → Bool)
    (v : Fin (2 * k + 1 + 1)) (h1 : v ≠ e.castSucc) (h2 : v ≠ e.succ) :
    siteCharge (exchange e s) v = siteCharge s v := by
  simp only [siteCharge_eq, exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The exchange at the link `e` changes only the height of the column `e + 1`. -/
theorem heights_exchange (e : Fin (2 * k + 1)) (s : Fin (2 * k + 1 + 1) → Bool)
    (j : Fin (2 * k + 3 + 1)) :
    heights (exchange e s) j - heights s j = if (j : ℕ) = e + 1 then
      (if s e.succ then 1 else 0) - (if s e.castSucc then 1 else 0) else 0 := by
  have hne : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
  rw [heights, heights, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ e.castSucc),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ e.succ⟩), sum_eq_zero, add_zero]
  · simp only [siteCharge_eq, exchange_castSucc, exchange_succ, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · intro v hv
    simp only [mem_erase, mem_univ, and_true] at hv
    rw [siteCharge_exchange e s v hv.2 hv.1, sub_self]

/-- A hop of the heights is an exchange of two different neighbouring spins. -/
theorem hop_heights_iff (s t : Fin (2 * k + 1 + 1) → Bool) (h : totalCharge s = totalCharge t) :
    Hop (heights s) (heights t) ↔
      ∃ e : Fin (2 * k + 1), s e.castSucc ≠ s e.succ ∧ t = exchange e s := by
  constructor
  · rintro ⟨j, h1, h2⟩
    have hj0 : (j : ℕ) ≠ 0 := by
      intro h0
      rw [heights_zero _ h0, heights_zero _ h0] at h2
      simp at h2
    have hjN : (j : ℕ) < 2 * k + 2 := by
      by_contra h0
      rw [heights_last _ (by omega), heights_last _ (by omega), h] at h2
      simp at h2
    have e1 : ∀ v : Fin (2 * k + 1 + 1), (v : ℕ) ≠ j → (v : ℕ) + 1 ≠ j → t v = s v := by
      intro v h3 h4
      have h5 := heights_step t v (i := ⟨v, by omega⟩) (j := ⟨v + 1, by omega⟩) rfl rfl
      rw [h1 ⟨v, by omega⟩ (fun h ↦ h3 (congrArg Fin.val h)),
        h1 ⟨v + 1, by omega⟩ (fun h ↦ h4 (congrArg Fin.val h)),
        heights_step s v rfl rfl, siteCharge_eq, siteCharge_eq] at h5
      cases hs : s v <;> cases ht : t v <;>
        simp only [hs, ht, Bool.false_eq_true, ite_true, ite_false] at h5 ⊢ <;> omega
    -- the two steps next to the column `j`
    obtain ⟨e, he⟩ : ∃ e : Fin (2 * k + 1), (e : ℕ) + 1 = j := ⟨⟨(j : ℕ) - 1, by omega⟩, by
      simp only; omega⟩
    obtain ⟨p, hp⟩ : ∃ p : ℤ, p = (((e.castSucc : ℕ) % 2 : ℕ) : ℤ) := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (((e.succ : ℕ) % 2 : ℕ) : ℤ) := ⟨_, rfl⟩
    let i₁ : Fin (2 * k + 3 + 1) := ⟨e, by omega⟩
    let i₂ : Fin (2 * k + 3 + 1) := ⟨j + 1, by omega⟩
    have step : ∀ u : Fin (2 * k + 1 + 1) → Bool,
        heights u j - heights u i₁ = (if u e.castSucc then 1 else 0) - p ∧
          heights u i₂ - heights u j = (if u e.succ then 1 else 0) - r := by
      intro u
      rw [hp, hr, ← siteCharge_eq, ← siteCharge_eq]
      exact ⟨heights_step u e.castSucc rfl he.symm,
        heights_step u e.succ he.symm (by simp only [i₂, Fin.val_succ]; omega)⟩
    obtain ⟨s1, s2⟩ := step s
    obtain ⟨t1, t2⟩ := step t
    rw [h1 i₁ fun h ↦ by have := congrArg Fin.val h; simp only [i₁] at this; omega] at t1
    rw [h1 i₂ fun h ↦ by have := congrArg Fin.val h; simp only [i₂] at this; omega] at t2
    have h2' := (abs_eq zero_le_one).mp h2
    have key : s e.castSucc ≠ s e.succ ∧ t e.castSucc = s e.succ ∧ t e.succ = s e.castSucc := by
      cases a1 : s e.castSucc <;> cases a2 : s e.succ <;> cases a3 : t e.castSucc <;>
        cases a4 : t e.succ <;>
        simp only [a1, a2, a3, a4, Bool.false_eq_true, ite_true, ite_false] at s1 s2 t1 t2 <;>
        first | (exfalso; omega) | simp
    refine ⟨e, key.1, funext fun v ↦ ?_⟩
    by_cases h3 : v = e.castSucc
    · rw [h3, exchange_castSucc, key.2.1]
    · by_cases h4 : v = e.succ
      · rw [h4, exchange_succ, key.2.2]
      · rw [exchange, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h3 h4]
        refine e1 v (fun h ↦ h4 (Fin.ext ?_)) fun h ↦ h3 (Fin.ext ?_)
        · rw [Fin.val_succ]; omega
        · rw [Fin.val_castSucc]; omega
  · rintro ⟨e, h1, rfl⟩
    refine ⟨⟨e + 1, by omega⟩, fun i hi ↦ ?_, ?_⟩
    · have h2 := heights_exchange e s i
      rw [ite_eq_right fun h ↦ hi (Fin.ext h)] at h2
      omega
    · rw [heights_exchange, ite_eq_left rfl]
      cases h2 : s e.castSucc <;> cases h3 : s e.succ <;> simp [h2, h3] at h1 ⊢

open Classical in
/-- The sum over the hops of a configuration as a sum over configurations. -/
theorem hopSum_eq_sum (φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ) (s : Fin (2 * k + 1 + 1) → Bool) :
    hopSum φ s = ∑ t, if totalCharge t = totalCharge s ∧ Hop (heights s) (heights t) then φ t
      else 0 := by
  have h1 : ∀ e : Fin (2 * k + 1),
      (if s e.castSucc ≠ s e.succ then φ (exchange e s) else 0) =
        ∑ t, if s e.castSucc ≠ s e.succ ∧ t = exchange e s then φ t else 0 := by
    intro e
    by_cases h : s e.castSucc ≠ s e.succ <;> simp [h]
  rw [hopSum, sum_congr rfl fun e _ ↦ h1 e, sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : totalCharge t = totalCharge s ∧ Hop (heights s) (heights t)
  · obtain ⟨e, h2, h3⟩ := (hop_heights_iff s t ht.1.symm).mp ht.2
    rw [ite_eq_left ht, sum_eq_single e, ite_eq_left ⟨h2, h3⟩]
    · intro e' _ he
      refine ite_eq_right ?_
      rintro ⟨h4, h5⟩
      have h6 := heights_exchange e s ⟨e + 1, by omega⟩
      have h7 := heights_exchange e' s ⟨e + 1, by omega⟩
      rw [← h3, ite_eq_left rfl] at h6
      rw [← h5, ite_eq_right fun h ↦ he (Fin.ext (by simp only at h; omega))] at h7
      rw [h7] at h6
      cases h8 : s e.castSucc <;> cases h9 : s e.succ <;> simp [h8, h9] at h2 h6
    · simp
  · rw [ite_eq_right ht]
    refine sum_eq_zero fun e _ ↦ ite_eq_right ?_
    rintro ⟨h2, rfl⟩
    exact ht ⟨totalCharge_exchange e s,
      (hop_heights_iff s _ (totalCharge_exchange e s).symm).mpr ⟨e, h2, rfl⟩⟩

/-! ### The energies -/

theorem sum_sector (q : ℤ) (f : (Fin (2 * k + 1 + 1) → Bool) → ℝ)
    (h : ∀ s, totalCharge s ≠ q → f s = 0) :
    ∑ s, f s = ∑ L : Chain k 0 q, f ((heightEquiv k q).symm L).1 := by
  classical
  rw [(heightEquiv k q).symm.sum_comp fun s ↦ f s.1,
    ← sum_subtype (univ.filter fun s ↦ totalCharge s = q) (by simp) f]
  exact (sum_filter_of_ne fun s _ hs ↦ by
    by_contra hc
    exact hs (h s hc)).symm

/-- The energy of a state of charge `q`, with the signs `hopSign` removed. -/
theorem form_eq (J w m : ℝ) (q : ℤ) (φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ)
    (hφ : ∀ s, totalCharge s ≠ q → φ s = 0) :
    ∑ s, (diagEnergy J m s * φ s ^ 2 - w * (φ s * hopSum φ s)) =
      (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).form w
        (fun L ↦ φ ((heightEquiv k q).symm L).1) - m * (k + 1) * ∑ s, φ s ^ 2 := by
  classical
  have hH : ∀ L : Chain k 0 q, heights ((heightEquiv k q).symm L).1 = L.1 :=
    fun L ↦ congrArg Subtype.val ((heightEquiv k q).right_inv L)
  have hT : ∀ L : Chain k 0 q, totalCharge ((heightEquiv k q).symm L).1 = q :=
    fun L ↦ ((heightEquiv k q).symm L).2
  rw [sum_sector q _ fun s hs ↦ by simp [hφ s hs], sum_sector q _ fun s hs ↦ by simp [hφ s hs],
    System.form, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun L _ ↦ ?_
  have h1 : (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).V L =
      diagEnergy J m ((heightEquiv k q).symm L).1 + m * (k + 1) := by
    rw [← potential_heights, hH]
    rfl
  have h2 : hopSum φ ((heightEquiv k q).symm L).1 = ∑ L' : Chain k 0 q,
      if (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).hop L L' then
        φ ((heightEquiv k q).symm L').1 else 0 := by
    rw [hopSum_eq_sum, sum_sector q _ fun s hs ↦ by simp [hφ s hs]]
    refine sum_congr rfl fun L' _ ↦ ?_
    simp only [hT, hH, true_and]
    rfl
  rw [h1, h2]
  have h3 : φ ((heightEquiv k q).symm L).1 * ∑ L' : Chain k 0 q,
      (if (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).hop L L' then
        φ ((heightEquiv k q).symm L').1 else 0) = ∑ L' : Chain k 0 q,
      if (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).hop L L' then
        φ ((heightEquiv k q).symm L).1 * φ ((heightEquiv k q).symm L').1 else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun L' _ ↦ by split_ifs <;> simp
  rw [h3]
  ring

theorem hopSum_hopSign (φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ) (s : Fin (2 * k + 1 + 1) → Bool) :
    hopSum (fun t ↦ hopSign t * φ t) s = -(hopSign s * hopSum φ s) := by
  rw [hopSum, hopSum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  split_ifs with hs
  · rw [hopSign_exchange e s hs]
    ring
  · simp

/-- **The lowest energy of a charge sector is that of the height configurations**, up to the
constant `m N / 2`. -/
theorem chargeEnergy_eq (J w m : ℝ) (q : ℤ) (hq : |q| ≤ k + 1) :
    chargeEnergy (2 * k + 1) J w m q = chainEnergy k J w m 0 q - m * (k + 1) := by
  classical
  have key : ∀ φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ, (∀ s, totalCharge s ≠ q → φ s = 0) →
      ∑ s, φ s ^ 2 = 1 → ∀ ψ : (Fin (2 * k + 1 + 1) → Bool) →₀ ℝ,
      (∀ s, ψ s = hopSign s * φ s) →
      ∑ s, ψ s * staggeredHamiltonian (2 * k + 1) J w m ψ s =
        (HeightSystem.system J m (ends k) (endValue k 0 q) (weight k)).form w
          (fun L ↦ φ ((heightEquiv k q).symm L).1) - m * (k + 1) := by
    intro φ hφ hn ψ hψ
    have h1 := form_eq J w m q φ hφ
    rw [hn, mul_one] at h1
    rw [← h1]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [staggeredHamiltonian_apply, show (ψ : _ → ℝ) = fun t ↦ hopSign t * φ t from funext hψ,
      hopSum_hopSign]
    linear_combination (diagEnergy J m s * φ s ^ 2 - w * (φ s * hopSum φ s)) * hopSign_sq s
  have hsum : ∀ φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ, (∀ s, totalCharge s ≠ q → φ s = 0) →
      ∑ s, φ s ^ 2 = ∑ L : Chain k 0 q, φ ((heightEquiv k q).symm L).1 ^ 2 :=
    fun φ hφ ↦ sum_sector q _ fun s hs ↦ by simp [hφ s hs]
  have hne : Nonempty (Chain k 0 q) := nonempty_chain (by simpa using hq)
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_csInf (System.energies_nonempty _ w) ?_
    rintro _ ⟨χ, hχ, rfl⟩
    let φ : (Fin (2 * k + 1 + 1) → Bool) → ℝ := fun s ↦
      if h : totalCharge s = q then χ (heightEquiv k q ⟨s, h⟩) else 0
    have hφ : ∀ s, totalCharge s ≠ q → φ s = 0 := fun s hs ↦ dite_eq_right hs
    have hφ' : (fun L : Chain k 0 q ↦ φ ((heightEquiv k q).symm L).1) = χ := by
      funext L
      have h1 : totalCharge ((heightEquiv k q).symm L).1 = q := ((heightEquiv k q).symm L).2
      simp only [φ, h1, dite_true]
      exact congrArg χ ((heightEquiv k q).apply_symm_apply L)
    have hn : ∑ s, φ s ^ 2 = 1 := by
      rw [hsum φ hφ, ← hχ]
      exact sum_congr rfl fun L _ ↦ by rw [← hφ']
    have h2 := key φ hφ hn (Finsupp.equivFunOnFinite.symm fun s ↦ hopSign s * φ s) fun s ↦ rfl
    rw [hφ'] at h2
    rw [← le_sub_iff_add_le, ← h2]
    refine csInf_le (bddBelow_energies _ J w m q) ⟨_, fun s hs ↦ ?_, ?_, rfl⟩
    · change hopSign s * φ s = 0
      rw [hφ s hs, mul_zero]
    · rw [← hn]
      refine sum_congr rfl fun s _ ↦ ?_
      change (hopSign s * φ s) ^ 2 = _
      rw [mul_pow, hopSign_sq, one_mul]
  · have hne' : ∃ s : Fin (2 * k + 1 + 1) → Bool, totalCharge s = q :=
      ⟨_, ((heightEquiv k q).symm (Classical.arbitrary _)).2⟩
    obtain ⟨s₀, hs₀⟩ := hne'
    refine le_csInf ⟨_, Finsupp.single s₀ 1, ?_, ?_, rfl⟩ ?_
    · intro s hs
      rw [Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact hs hs₀
    · simp [Finsupp.single_apply]
    rintro _ ⟨ψ, hψ, hn, rfl⟩
    have h1 : ∀ s, ψ s = hopSign s * (hopSign s * ψ s) := fun s ↦ by
      rw [← mul_assoc, ← sq, hopSign_sq, one_mul]
    have h2 : ∀ s, totalCharge s ≠ q → hopSign s * ψ s = 0 := fun s hs ↦ by
      rw [hψ s hs, mul_zero]
    have h3 : ∑ s, (hopSign s * ψ s) ^ 2 = 1 := by
      simp only [mul_pow, hopSign_sq, one_mul, hn]
    rw [key _ h2 h3 ψ h1]
    refine sub_le_sub_right (csInf_le (System.bddBelow _ w) ⟨_, ?_, rfl⟩) _
    rw [← hsum _ h2, h3]

variable {J w : ℝ}

/-- **The energies of the charge sectors increase by at least `J / 2`** from `q` to `q + 1` for
`0 ≤ q < N / 2`, `N = 2 k + 2`, for every mass. -/
theorem chargeEnergy_add_half_le (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) {q : ℕ} (hq : q ≤ k) :
    chargeEnergy (2 * k + 1) J w m q + J / 2 ≤ chargeEnergy (2 * k + 1) J w m (q + 1) := by
  rw [chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega),
    chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega)]
  linarith [chainEnergy_add_half_le hJ hw m q hq]

/-- **The first half of the conjecture of arXiv:2409.13510, lines 375–379, holds for every even
number of sites and every mass**: `E^{(q)} < E^{(q+1)}` for `0 ≤ q < N / 2`. -/
theorem chargeEnergy_lt_succ (hJ : 0 < J) (hw : 0 ≤ w) (m : ℝ) {q : ℕ} (hq : q ≤ k) :
    chargeEnergy (2 * k + 1) J w m q < chargeEnergy (2 * k + 1) J w m (q + 1) := by
  linarith [chargeEnergy_add_half_le hJ.le hw m hq]

/-- **The energies of the charge sectors are convex in the charge**, for every mass. -/
theorem two_mul_chargeEnergy_le (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) {q : ℤ} (h1 : -(k : ℤ) ≤ q)
    (h2 : q ≤ k) : 2 * chargeEnergy (2 * k + 1) J w m q ≤
      chargeEnergy (2 * k + 1) J w m (q + 1) + chargeEnergy (2 * k + 1) J w m (q - 1) := by
  rw [chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega),
    chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega),
    chargeEnergy_eq _ _ _ _ (by rw [abs_le]; omega)]
  linarith [two_mul_chainEnergy_le hJ hw m h1 h2]

/-- **The second half of the conjecture is equivalent to `E^{(0)} < E^{(-1)}`**, for every even
number of sites and every mass. -/
theorem chargeEnergy_neg_ordering_iff (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) :
    (∀ q : ℕ, q ≤ k →
      chargeEnergy (2 * k + 1) J w m (-q) < chargeEnergy (2 * k + 1) J w m (-q - 1)) ↔
      chargeEnergy (2 * k + 1) J w m 0 < chargeEnergy (2 * k + 1) J w m (-1) := by
  constructor
  · intro h
    simpa using h 0 (Nat.zero_le _)
  · intro h q
    induction q with
    | zero => intro _; simpa using h
    | succ q ih =>
      intro hq
      have h1 := ih (by omega)
      have h2 := two_mul_chargeEnergy_le hJ hw m (k := k) (q := -((q : ℤ) + 1)) (by omega)
        (by omega)
      have e1 : -((q : ℤ) + 1) + 1 = -q := by ring
      have e2 : -(q : ℤ) - 1 = -((q : ℤ) + 1) := by ring
      rw [e1] at h2
      rw [e2] at h1
      push_cast
      linarith

end Schwinger

end LGT

end
