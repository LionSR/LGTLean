/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GroundState
import LGTLean.Models.Schwinger.Fermions
import LGTLean.Reduction.PositiveGroundState

/-!
# The ground state of the Schwinger model with given static charges

On the open chain with `L + 1` sites and `L` links, Gauss' law with static charges `s` reads
`n_v = x_v - x_{v-1} + s_v`, where the flux of a missing link is zero. The occupations determine the
fluxes, `x_l = Σ_{v ≤ l} (n_v - s_v)`, so that finitely many configurations of the untruncated
lattice Schwinger model have given static charges (`LGT.Schwinger.finite_gaussSector`), and at least
one if and only if `0 ≤ Σ_v s_v ≤ L + 1` (`LGT.Schwinger.gaussSector_nonempty_iff`).

If all hopping amplitudes `t_l` are nonzero, the Hamiltonian has among the states with given static
charges a unique ground state, with a gap `Δ > 0`
(`LGT.Schwinger.exists_isGappedGroundStateOn_gaussSector`). The proof is Perron and Frobenius': the
phases `∏_l (-t_l^* / |t_l|)^{x_l}` of the configurations make all hopping amplitudes negative,
since a hop to the right lowers the flux of its link by one, and hops connect all configurations
with the same static charges (`LGT.Schwinger.mem_iff_mem_of_hops`): on some link where the
difference of the fluxes of two configurations is greatest a particle can hop, and lowers the
difference. The gap depends on the length; no bound is asserted.

The statements are the library's own. For the model on the open chain, and the elimination of the
fluxes by Gauss' law, see Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765.

## Main definitions

* `LGT.Schwinger.gaussSector` — the configurations that satisfy Gauss' law.

## Main results

* `LGT.Schwinger.divergence_chain` — the divergence on the open chain.
* `LGT.Schwinger.hopData_perm_mem_gaussSector` — hops preserve Gauss' law.
* `LGT.Schwinger.finite_gaussSector`, `LGT.Schwinger.gaussSector_nonempty_iff` — the configurations
  with given static charges.
* `LGT.Schwinger.exists_isGappedGroundStateOn_gaussSector` — **existence and gap of the ground state
  with given static charges**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace Schwinger

open FluxMatter FluxTail

variable {L : ℕ}

/-! ### Gauss' law on the open chain -/

/-- Gauss' law with static charges `s`: the configurations with `n_v = div_v x + s_v` at every site.
On the open chain `div_v x = x_v - x_{v-1}`, where the flux of a missing link is zero
(`LGT.Schwinger.divergence_chain`). -/
def gaussSector (s : Fin (L + 1) → ℤ) : Set ((Fin (L + 1) → Bool) × (Fin L → ℤ)) :=
  {c | ∀ v, occNum c.1 v = gaussCharge (chain L) s c.2 v}

instance (s : Fin (L + 1) → ℤ) : DecidablePred (· ∈ gaussSector s) := fun c ↦
  inferInstanceAs (Decidable (∀ v, occNum c.1 v = gaussCharge (chain L) s c.2 v))

/-- The divergence on the open chain: the flux on the right minus the flux on the left. -/
theorem divergence_chain (x : Fin L → ℤ) (v : Fin (L + 1)) :
    (chain L).divergence x v = (if h : v.val < L then x ⟨v.val, h⟩ else 0) -
      if h : 0 < v.val then x ⟨v.val - 1, by omega⟩ else 0 := by
  rw [Lattice.divergence]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨v.val, h⟩ (fun l _ hl ↦ ite_eq_right fun hl' ↦ hl ?_) (by simp)]
      · exact ite_eq_left (Fin.ext rfl)
      · exact Fin.ext (show l.val = v.val from congrArg Fin.val hl')
    · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun hl ↦ h (by rw [← hl]; exact l.isLt)
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨v.val - 1, by omega⟩ (fun l _ hl ↦ ite_eq_right fun hl' ↦ hl ?_)
        (by simp)]
      · exact ite_eq_left (Fin.ext (by simp only [Fin.val_succ]; omega))
      · refine Fin.ext ?_
        have := congrArg Fin.val hl'
        simp only [Fin.val_succ] at this
        simp only
        omega
    · refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right fun hl ↦ h ?_
      rw [← hl, Fin.val_succ]
      omega

/-- The flux through the cut to the right of the site `i`, zero for `i ≥ L`. -/
private def flux (x : Fin L → ℤ) (i : ℕ) : ℤ :=
  if h : i < L then x ⟨i, h⟩ else 0

/-- The occupation of the site `i`, zero for `i > L`. -/
private def occ (n : Fin (L + 1) → Bool) (i : ℕ) : ℤ :=
  if h : i < L + 1 then occNum n ⟨i, h⟩ else 0

/-- The static charge of the site `i`, zero for `i > L`. -/
private def charge (s : Fin (L + 1) → ℤ) (i : ℕ) : ℤ :=
  if h : i < L + 1 then s ⟨i, h⟩ else 0

private theorem flux_of_lt (x : Fin L → ℤ) {i : ℕ} (h : i < L) : flux x i = x ⟨i, h⟩ :=
  dite_eq_left h

private theorem flux_of_le (x : Fin L → ℤ) {i : ℕ} (h : L ≤ i) : flux x i = 0 :=
  dite_eq_right (not_lt.2 h)

private theorem occ_val (n : Fin (L + 1) → Bool) (v : Fin (L + 1)) : occ n v = occNum n v :=
  dite_eq_left v.isLt

private theorem charge_val (s : Fin (L + 1) → ℤ) (v : Fin (L + 1)) : charge s v = s v :=
  dite_eq_left v.isLt

private theorem mem_iff {s : Fin (L + 1) → ℤ} {c : (Fin (L + 1) → Bool) × (Fin L → ℤ)} :
    c ∈ gaussSector s ↔ occ c.1 0 = flux c.2 0 + charge s 0 ∧
      ∀ i < L, occ c.1 (i + 1) = flux c.2 (i + 1) - flux c.2 i + charge s (i + 1) := by
  have key (v : Fin (L + 1)) : occNum c.1 v = gaussCharge (chain L) s c.2 v ↔
      occ c.1 v = flux c.2 v - (if 0 < v.val then flux c.2 (v.val - 1) else 0) + charge s v := by
    rw [gaussCharge, divergence_chain, occ_val, charge_val, flux]
    have h1 : (if 0 < v.val then flux c.2 (v.val - 1) else 0) =
        if h : 0 < v.val then c.2 ⟨v.val - 1, by omega⟩ else 0 := by
      by_cases h : 0 < v.val
      · rw [ite_eq_left h, dite_eq_left h, flux_of_lt]
      · rw [ite_eq_right h, dite_eq_right h]
    rw [h1]
  refine (forall_congr' key).trans ⟨fun h ↦ ⟨?_, fun i hi ↦ ?_⟩, fun h v ↦ ?_⟩
  · simpa using h 0
  · simpa using h ⟨i + 1, by omega⟩
  · by_cases hv : 0 < v.val
    · have := h.2 (v.val - 1) (by omega)
      rw [show v.val - 1 + 1 = v.val by omega] at this
      rw [ite_eq_left hv]
      exact this
    · have hv0 : v.val = 0 := by omega
      rw [ite_eq_right hv, hv0, sub_zero]
      exact h.1

variable {g : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ} {s : Fin (L + 1) → ℤ}

/-- Every hop preserves Gauss' law. -/
theorem hopData_perm_mem_gaussSector (k : Empty ⊕ Fin L)
    (c : (Fin (L + 1) → Bool) × (Fin L → ℤ)) :
    (hopData g m t).perm k c ∈ gaussSector s ↔ c ∈ gaussSector s := by
  have h (c) : c ∈ gaussSector s ↔ staticCharge (chain L) c = s := staticCharge_eq_iff.symm
  rw [h, h, staticCharge_perm]

/-- The fluxes determine the occupations. -/
private theorem fst_eq_of_snd_eq {c c' : (Fin (L + 1) → Bool) × (Fin L → ℤ)}
    (hc : c ∈ gaussSector s) (hc' : c' ∈ gaussSector s) (h : c.2 = c'.2) : c = c' := by
  refine Prod.ext (funext fun v ↦ ?_) h
  have h1 := hc v
  rw [h, ← hc' v, occNum, occNum] at h1
  revert h1
  cases c.1 v <;> cases c'.1 v <;> simp

/-- **The occupations determine the fluxes**: the flux of a link is the charge to its left. -/
theorem snd_eq_of_fst_eq {c c' : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s)
    (hc' : c' ∈ gaussSector s) (h : c.1 = c'.1) : c.2 = c'.2 := by
  have h1 := mem_iff.1 hc
  have h2 := mem_iff.1 hc'
  rw [h] at h1
  have key (i : ℕ) (hi : i ≤ L) : flux c.2 i = flux c'.2 i := by
    induction i with
    | zero => linarith [h1.1, h2.1]
    | succ i ih => linarith [h1.2 i hi, h2.2 i hi, ih (by omega)]
  funext l
  have := key l l.isLt.le
  rwa [flux_of_lt _ l.isLt, flux_of_lt _ l.isLt] at this

/-- **Finitely many configurations have given static charges** on the open chain. -/
theorem finite_gaussSector (s : Fin (L + 1) → ℤ) : (gaussSector s).Finite :=
  Set.Finite.of_injOn (f := Prod.fst) (t := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    (fun _ hc _ hc' h ↦ Prod.ext h (snd_eq_of_fst_eq hc hc' h)) Set.finite_univ

/-- The charge to the left of a cut: `n_0 + … + n_i = x_i + s_0 + … + s_i`. -/
private theorem sum_occ {c : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s) {i : ℕ}
    (hi : i ≤ L) : ∑ j ∈ Finset.range (i + 1), occ c.1 j =
      flux c.2 i + ∑ j ∈ Finset.range (i + 1), charge s j := by
  have h1 := mem_iff.1 hc
  induction i with
  | zero => simpa using h1.1
  | succ i ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (i + 1), ih (by omega), h1.2 i hi]
    ring

/-- **The static charges that occur**: some configuration of the open chain satisfies Gauss' law
with static charges `s` if and only if `0 ≤ Σ_v s_v ≤ L + 1`; this sum is the number of
particles. -/
theorem gaussSector_nonempty_iff :
    (gaussSector s).Nonempty ↔ 0 ≤ ∑ v, s v ∧ ∑ v, s v ≤ L + 1 := by
  have hocc (n : Fin (L + 1) → Bool) :
      ∑ j ∈ Finset.range (L + 1), occ n j = ((Finset.univ.filter fun v ↦ n v = true).card : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [occ_val, occNum]
    simp
  have hcharge : ∑ j ∈ Finset.range (L + 1), charge s j = ∑ v, s v := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [charge_val]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := sum_occ hc le_rfl
    rw [hocc, hcharge, flux_of_le _ le_rfl, zero_add] at h1
    have h2 := (Finset.univ.filter fun v ↦ c.1 v = true).card_le_univ
    rw [Fintype.card_fin] at h2
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (L + 1)))) (n := (∑ v, s v).toNat) (by simp; omega)
    set n : Fin (L + 1) → Bool := fun v ↦ decide (v ∈ S) with hn
    have h3 : ∑ j ∈ Finset.range (L + 1), (occ n j - charge s j) = 0 := by
      rw [Finset.sum_sub_distrib, hocc, hcharge]
      have : (Finset.univ.filter fun v ↦ n v = true) = S := by ext v; simp [hn]
      rw [this, hS]
      omega
    set x : Fin L → ℤ := fun l ↦ ∑ j ∈ Finset.range (l.val + 1), (occ n j - charge s j) with hx
    have h4 (i : ℕ) (hi : i ≤ L) : flux x i = ∑ j ∈ Finset.range (i + 1),
        (occ n j - charge s j) := by
      rcases hi.lt_or_eq with h | rfl
      · rw [flux_of_lt _ h]
      · rw [flux_of_le _ le_rfl, h3]
    refine ⟨(n, x), mem_iff.2 ⟨?_, fun i hi ↦ ?_⟩⟩
    · rw [h4 0 (Nat.zero_le _)]
      simp
    · rw [h4 i hi.le, h4 (i + 1) hi, Finset.sum_range_succ _ (i + 1)]
      ring

/-! ### Hops connect the configurations -/

/-- **A hop that brings two configurations closer.** Let two configurations have the same static
charges, and let some flux of the first exceed that of the second. Then there is a link where the
flux of the first exceeds that of the second, with a particle at the left end and none at the right
end. -/
private theorem exists_hop {c c' : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s)
    (hc' : c' ∈ gaussSector s) {l : Fin L} (hl : c'.2 l < c.2 l) :
    ∃ l, c'.2 l < c.2 l ∧ c.1 l.castSucc = true ∧ c.1 l.succ = false := by
  have h1 := mem_iff.1 hc
  have h2 := mem_iff.1 hc'
  have hocc (n : Fin (L + 1) → Bool) (i : ℕ) : 0 ≤ occ n i ∧ occ n i ≤ 1 := by
    rw [occ]
    split_ifs
    · rw [occNum]
      split_ifs <;> simp
    · simp
  have : Nonempty (Fin L) := ⟨l⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun l ↦ c.2 l - c'.2 l
  set D := c.2 k - c'.2 k with hD
  have hD0 : 0 < D := by have := hk l; omega
  have hle (i : ℕ) : flux c.2 i - flux c'.2 i ≤ D := by
    rw [flux, flux]
    split_ifs with h
    · exact hk ⟨i, h⟩
    · omega
  have hex : ∃ i, flux c.2 i - flux c'.2 i = D := ⟨k, by
    rw [flux_of_lt _ k.isLt, flux_of_lt _ k.isLt]⟩
  classical
  set i₀ := Nat.find hex with hi₀
  have hi₀D : flux c.2 i₀ - flux c'.2 i₀ = D := Nat.find_spec hex
  have hi₀L : i₀ < L := by
    by_contra h
    rw [flux_of_le _ (not_lt.1 h), flux_of_le _ (not_lt.1 h)] at hi₀D
    omega
  -- the first site of the plateau is occupied
  have hbase : occ c.1 i₀ = 1 := by
    have h3 := hocc c.1 i₀
    have h4 := hocc c'.1 i₀
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · rw [h] at h3 h4 hi₀D ⊢
      linarith [h1.1, h2.1]
    · have h5 : flux c.2 (i₀ - 1) - flux c'.2 (i₀ - 1) ≠ D := Nat.find_min hex (by omega)
      have h6 := lt_of_le_of_ne (hle _) h5
      have h7 := h1.2 (i₀ - 1) (by omega)
      have h8 := h2.2 (i₀ - 1) (by omega)
      rw [show i₀ - 1 + 1 = i₀ by omega] at h7 h8
      linarith
  by_contra hno
  push Not at hno
  have key (i : ℕ) (hi : i₀ ≤ i) (hiL : i ≤ L) :
      flux c.2 i - flux c'.2 i = D ∧ occ c.1 i = 1 := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨hi₀D, hbase⟩
    | succ i hi ih =>
      obtain ⟨h3, h4⟩ := ih (by omega)
      have h5 : occ c.1 (i + 1) = 1 := by
        have h6 := hno ⟨i, hiL⟩ (by
          rw [flux_of_lt _ hiL, flux_of_lt _ hiL] at h3
          omega) (by
          have h7 : occ c.1 (⟨i, hiL⟩ : Fin L).castSucc = 1 := h4
          rw [occ_val, occNum] at h7
          by_contra h
          rw [ite_eq_right h] at h7
          exact absurd h7 (by norm_num))
        have h7 : occ c.1 (⟨i, hiL⟩ : Fin L).succ = 1 := by
          rw [occ_val, occNum]
          exact ite_eq_left (by simpa using h6)
        exact h7
      have h7 := h1.2 i hiL
      have h8 := h2.2 i hiL
      have h9 := hocc c'.1 (i + 1)
      exact ⟨le_antisymm (hle _) (by linarith), h5⟩
  have h3 := (key L hi₀L.le le_rfl).1
  rw [flux_of_le _ le_rfl, flux_of_le _ le_rfl] at h3
  omega

/-- A hop from the left end of a link to its right end lowers the flux of the link by one. -/
private theorem perm_snd {c : (Fin (L + 1) → Bool) × (Fin L → ℤ)} {k : Fin L}
    (h1 : c.1 k.castSucc = true) (h2 : c.1 k.succ = false) (l : Fin L) :
    ((hopData g m t).perm (.inr k) c).2 l = c.2 l - if l = k then 1 else 0 := by
  have h3 : ((hopData g m t).perm (.inr k) c).2 =
      c.2 + Pi.single k (occNum c.1 k.succ - occNum c.1 k.castSucc) := rfl
  have h4 : occNum c.1 k.succ - occNum c.1 k.castSucc = -1 := by simp [occNum, h1, h2]
  rw [h3, h4, Pi.add_apply, Pi.single_apply]
  split_ifs <;> ring

/-- **Hops connect all configurations with the same static charges**: a set of such configurations
that contains with one end of a hop also the other contains all of them or none. -/
theorem mem_iff_mem_of_hops (ht : ∀ l, t l ≠ 0) {Z : Set ((Fin (L + 1) → Bool) × (Fin L → ℤ))}
    (hZ : ∀ k, ∀ c ∈ gaussSector s, (hopData g m t).coeff k c ≠ 0 →
      (c ∈ Z ↔ (hopData g m t).perm k c ∈ Z))
    {c c' : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s)
    (hc' : c' ∈ gaussSector s) : c ∈ Z ↔ c' ∈ Z := by
  induction hn : ∑ l, (c.2 l - c'.2 l).natAbs using Nat.strong_induction_on generalizing c c' with
  | _ n ih =>
    -- one hop of the configuration with the larger flux
    have key {c c' : (Fin (L + 1) → Bool) × (Fin L → ℤ)} (hc : c ∈ gaussSector s)
        (hc' : c' ∈ gaussSector s) (hl : ∃ l, c'.2 l < c.2 l) :
        ∃ d ∈ gaussSector s, (c ∈ Z ↔ d ∈ Z) ∧
          ∑ l, (d.2 l - c'.2 l).natAbs < ∑ l, (c.2 l - c'.2 l).natAbs := by
      obtain ⟨l, hl⟩ := hl
      obtain ⟨k, hk, h1, h2⟩ := exists_hop hc hc' hl
      refine ⟨(hopData g m t).perm (.inr k) c, (hopData_perm_mem_gaussSector _ c).2 hc,
        hZ _ c hc ?_, ?_⟩
      · rw [hopData_coeff, ite_eq_left ⟨h1, by simp [h2]⟩]
        exact ht k
      · have h3 := perm_snd (g := g) (m := m) (t := t) h1 h2
        refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
        · rw [h3]
          split_ifs with h
          · rw [h]
            omega
          · simp
        · rw [h3, ite_eq_left rfl]
          omega
    by_cases h1 : ∃ l, c'.2 l < c.2 l
    · obtain ⟨d, hd, hcd, hlt⟩ := key hc hc' h1
      exact hcd.trans (ih _ (hn ▸ hlt) hd hc' rfl)
    · by_cases h2 : ∃ l, c.2 l < c'.2 l
      · obtain ⟨d, hd, hcd, hlt⟩ := key hc' hc h2
        have hsymm (a b : Fin L → ℤ) : ∑ l, (a l - b l).natAbs = ∑ l, (b l - a l).natAbs :=
          Finset.sum_congr rfl fun l _ ↦ by omega
        rw [hsymm, hsymm c'.2] at hlt
        exact (ih _ (hn ▸ hlt) hc hd rfl).trans hcd.symm
      · push Not at h1 h2
        rw [fst_eq_of_snd_eq hc hc' (funext fun l ↦ le_antisymm (h1 l) (h2 l))]

/-! ### The ground state -/

/-- **The ground state with given static charges exists, is unique, and has a gap.** On the open
chain with hopping amplitudes `t_l ≠ 0`, let some configuration satisfy Gauss' law with static
charges `s`. Then the untruncated Hamiltonian has, among the functions that satisfy Gauss' law with
static charges `s`, a normalized ground state `Ω` with a gap `Δ > 0`, and `Ω` vanishes on no
configuration that satisfies Gauss' law. No bound of the gap is asserted. The library's own
statement. -/
theorem exists_isGappedGroundStateOn_gaussSector (g : ℝ) (m : Fin (L + 1) → ℝ) (ht : ∀ l, t l ≠ 0)
    (hs : (gaussSector s).Nonempty) :
    ∃ (Ω : ℓ²((Fin (L + 1) → Bool) × (Fin L → ℤ), ℂ)) (E₀ Δ : ℝ), 0 < Δ ∧
      (hopData g m t).IsGappedGroundStateOn (gaussSector s) Ω E₀ Δ ∧
        ∀ c ∈ gaussSector s, Ω c ≠ 0 := by
  set u : Fin L → ℂ := fun l ↦ -(conj (t l) / ‖t l‖) with hu
  have hun (l) : ‖u l‖ = 1 := by
    rw [hu]
    simp only
    rw [norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (ht l))]
  have hu0 (l) : u l ≠ 0 := norm_ne_zero_iff.1 (by rw [hun]; exact one_ne_zero)
  refine (hopData g m t).exists_isGappedGroundStateOn (finite_gaussSector s) hs
    hopData_perm_mem_gaussSector (φ := fun c ↦ ∏ l, u l ^ c.2 l) (fun c ↦ ?_) (fun k c _ ↦ ?_)
    fun Z hZ ⟨c, hc⟩ hZm ↦ ?_
  · rw [norm_prod]
    exact Finset.prod_eq_one fun l _ ↦ by rw [norm_zpow, hun, one_zpow]
  · obtain k | k := k
    · exact k.elim
    · rw [hopData_coeff]
      split_ifs with h
      · have h2 : c.1 k.succ = false := by simpa using h.2
        have h3 : ∏ l, u l ^ ((hopData g m t).perm (.inr k) c).2 l =
            (∏ l, u l ^ c.2 l) * (u k)⁻¹ := by
          rw [← Finset.mul_prod_erase Finset.univ
              (fun l ↦ u l ^ ((hopData g m t).perm (.inr k) c).2 l) (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ (fun l ↦ u l ^ c.2 l) (Finset.mem_univ k),
            perm_snd h.1 h2, ite_eq_left rfl, zpow_sub_one₀ (hu0 k), mul_right_comm]
          congr 2
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          rw [perm_snd h.1 h2, ite_eq_right (Finset.ne_of_mem_erase hl), sub_zero]
        have h4 : ‖∏ l, u l ^ c.2 l‖ = 1 := by
          rw [norm_prod]
          exact Finset.prod_eq_one fun l _ ↦ by rw [norm_zpow, hun, one_zpow]
        have hconj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
        have h5 : conj (u k)⁻¹ = u k := by
          rw [map_inv₀]
          exact inv_eq_of_mul_eq_one_left (hconj (hun k))
        rw [h3, map_mul, h5]
        calc _ = (∏ l, u l ^ c.2 l) * conj (∏ l, u l ^ c.2 l) * (u k * t k) := by ring
          _ = -(‖t k‖ : ℂ) := by
            have h6 : (‖t k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ht k))
            rw [hconj h4, one_mul, hu]
            simp only
            rw [neg_mul, div_mul_eq_mul_div, mul_comm (conj _), Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ h6]
      · simp
  · exact hZ.antisymm fun c' hc' ↦ (mem_iff_mem_of_hops ht hZm (hZ hc) hc').1 hc

end Schwinger

end LGT
