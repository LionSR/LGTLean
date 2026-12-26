/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.EastModel.Records

/-!
# The frozen sites of the particle-conserving East model

A frozen site `j` of the open chain with `L` sites is one of the sites determined by the records,
with two exceptions at the right end of the chain (`Frozen.isHoleSite_or`, `Frozen.isFirstSite_or`):
an empty site may be one of the last `r` sites, and for an occupied site all sites from `j` to `L`
may be occupied.

For the proof consider, in the Krylov sector, the configuration where the particles to the left of
`j` are as far to the right as possible. If `j` never changes, each of these particles has at least
`r` holes before it. So the walk is at a minimum before each of them, and the holes in front of `j`,
or behind it, contain a record. -/

open Finset Relation

namespace LGT.EastModel

variable {r L : ℕ} {S T : Finset ℕ}

theorem Hop.subset_iff {S S' : Finset ℕ} (h : Hop r L S S') :
    S ⊆ Icc 1 L ↔ S' ⊆ Icc 1 L := by
  obtain ⟨l, hl, hlL, hS, hS', -, rfl⟩ := h
  constructor <;> intro h j hj
  · rcases mem_hop.1 hj with rfl | hj
    · exact mem_Icc.2 (by omega)
    · exact h hj.2
  · by_cases hjl : j = l
    · subst hjl; exact mem_Icc.2 (by omega)
    · exact h (mem_hop.2 (.inr ⟨hjl, hj⟩))

theorem Connected.subset_iff {S S' : Finset ℕ} (h : Connected r L S S') :
    S ⊆ Icc 1 L ↔ S' ⊆ Icc 1 L := by
  induction h with
  | rel _ _ h => exact h.subset_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A hop to the right as a connection. -/
theorem connected_right {l p : ℕ} (hlL : l < L) (hS : l ∈ T) (hS' : l + 1 ∉ T) (hp : p ∈ T)
    (hp0 : 1 ≤ p) (hpl : p < l) (hlp : l ≤ p + r) :
    Connected r L T (insert (l + 1) (T.erase l)) :=
  .rel _ _ ⟨l, by omega, hlL, hS, hS', ⟨p, hp, hp0, hpl, hlp⟩, rfl⟩

/-- A hop to the left as a connection. -/
theorem connected_left {l p : ℕ} (hlL : l < L) (hS : l ∉ T) (hS' : l + 1 ∈ T) (hp : p ∈ T)
    (hp0 : 1 ≤ p) (hpl : p < l) (hlp : l ≤ p + r) :
    Connected r L T (insert l (T.erase (l + 1))) := by
  refine .symm _ _
    (.rel _ _ ⟨l, by omega, hlL, mem_insert_self _ _, ?_, ⟨p, ?_, hp0, hpl, hlp⟩, ?_⟩)
  · simp
  · rw [mem_insert, mem_erase]
    exact .inr ⟨by omega, hp⟩
  · ext j
    simp only [mem_insert, mem_erase]
    by_cases h1 : j = l
    · subst h1; simp [hS]
    · by_cases h2 : j = l + 1
      · subst h2; simp [hS']
      · simp [h1, h2]

/-- The configuration of a sector with the particles to the left of `j` as far to the right as
possible. -/
theorem exists_maximal (hS : S ⊆ Icc 1 L) (j : ℕ) : ∃ T, Connected r L S T ∧ T ⊆ Icc 1 L ∧
    ∀ l p, 1 ≤ p → p < l → l ≤ p + r → p ∈ T → l ∈ T → l + 1 ∉ T → l + 1 < j → l < L → False := by
  classical
  let w : Finset ℕ → ℕ := fun T ↦ ∑ p ∈ T with p < j, p
  obtain ⟨T, hT, hmax⟩ := exists_max_image {T ∈ (Icc 1 L).powerset | Connected r L S T} w
    ⟨S, mem_filter.2 ⟨mem_powerset.2 hS, .refl _⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  refine ⟨T, h2, mem_powerset.1 h1, fun l p hp0 hpl hlp hp hl hl' hlj hlL ↦ ?_⟩
  have h3 := connected_right hlL hl hl' hp hp0 hpl hlp
  have h4 := hmax _ (mem_filter.2 ⟨mem_powerset.2 (h3.subset_iff.1 (mem_powerset.1 h1)),
    h2.trans _ _ _ h3⟩)
  have h5 : w (insert (l + 1) (T.erase l)) = w T + 1 := by
    simp only [w]
    rw [filter_insert, ite_eq_left hlj, filter_erase, sum_insert (by simp [hl']),
      ← add_sum_erase ({p ∈ T | p < j}) (fun p ↦ p) (mem_filter.2 ⟨hl, by omega⟩)]
    ring
  omega

/-- If no particle to the left of a hole can hop to the right, every one of them has `r` holes
before it. -/
theorem isolated {h : ℕ} (hr : 1 ≤ r) (hh : h ∉ T)
    (hno : ∀ l p, 1 ≤ p → p < l → l ≤ p + r → p ∈ T → l ∈ T → l + 1 ∉ T → l < h → False)
    {l p : ℕ} (hl : l ∈ T) (hlh : l < h) (hp : p ∈ T) (hp0 : 1 ≤ p) (hpl : p < l) : p + r < l := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlh
  induction d using Nat.strong_induction_on generalizing l p with
  | _ d ih =>
    by_contra hlt
    by_cases hl' : l + 1 ∈ T
    · have hne : l + 1 ≠ h := fun e ↦ hh (e ▸ hl')
      have := ih (d - 1) (by omega) hl' (by omega) hl (by omega) (by omega) (by omega)
      omega
    · exact hno l p hp0 hpl (by omega) hp hl hl' hlh

/-- The walk is at a minimum before each isolated particle. -/
theorem walk_le_of_isolated {h : ℕ}
    (hiso : ∀ l ∈ T, l < h → ∀ p ∈ T, 1 ≤ p → p < l → p + r < l) {q : ℕ} (hq : q + 1 ∈ T)
    (hqh : q + 1 < h) : ∀ k ≤ q, walk r T q ≤ walk r T k := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k hk
    by_cases hP : ∃ p, p + 1 ∈ T ∧ p < q ∧ ∀ j, p + 1 < j → j ≤ q → j ∉ T
    · obtain ⟨p, hp, hpq, hholes⟩ := hP
      have h1 := hiso _ hq hqh _ hp (by omega) (by omega)
      have h2 := walk_of_notMem (r := r) (show p + 1 ≤ q by omega) hholes
      have h3 := walk_succ (r := r) (S := T) p
      rw [ite_eq_left hp] at h3
      push_cast at h2
      rcases le_or_gt k p with hkp | hkp
      · have h4 := ih p hpq hp (by omega) k hkp
        omega
      · have h4 := walk_of_notMem (r := r) hk fun j h5 h6 ↦ hholes j (by omega) h6
        omega
    · -- there is no particle up to `q`
      have hholes : ∀ j, 1 ≤ j → j ≤ q → j ∉ T := by
        intro j hj hjq hjT
        obtain ⟨p, hp, hpmax⟩ := exists_max_image {j ∈ T | 1 ≤ j ∧ j ≤ q} id
          ⟨j, mem_filter.2 ⟨hjT, hj, hjq⟩⟩
        obtain ⟨hp1, hp2, hp3⟩ := mem_filter.1 hp
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp2
        refine hP ⟨p, hp1, by omega, fun i hi hiq hiT ↦ ?_⟩
        have := hpmax i (mem_filter.2 ⟨hiT, by omega, hiq⟩)
        simp only [id] at this
        omega
      have h4 := walk_of_notMem (r := r) hk fun j h5 h6 ↦ hholes j (by omega) h6
      omega

/-- A hole with at least `r` further holes before it, or with no particle before it, is a record, if
the particles before it are isolated. -/
theorem isRecord_of_isolated {i : ℕ} (hi : 1 ≤ i) (hiT : i ∉ T)
    (hiso : ∀ l ∈ T, l < i → ∀ p ∈ T, 1 ≤ p → p < l → p + r < l)
    (hlast : ∀ p ∈ T, 1 ≤ p → p < i → p + r < i) : IsRecord r T i := by
  refine ⟨hi, fun k hk ↦ ?_⟩
  by_cases hP : ∃ p ∈ T, 1 ≤ p ∧ p < i
  · obtain ⟨p, hp, hpi⟩ := hP
    obtain ⟨q, hq, hqmax⟩ := exists_max_image {j ∈ T | 1 ≤ j ∧ j < i} id
      ⟨p, mem_filter.2 ⟨hp, hpi⟩⟩
    obtain ⟨hq1, hq2, hq3⟩ := mem_filter.1 hq
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq2
    have hholes : ∀ j, q + 1 < j → j ≤ i → j ∉ T := by
      intro j hj hji hjT
      have hne : j ≠ i := fun e ↦ hiT (e ▸ hjT)
      have := hqmax j (mem_filter.2 ⟨hjT, by omega, by omega⟩)
      simp only [id] at this
      omega
    have h1 := hlast _ hq1 hq2 hq3
    have h2 := walk_of_notMem (r := r) (show q + 1 ≤ i by omega) hholes
    have h3 := walk_succ (r := r) (S := T) q
    rw [ite_eq_left hq1] at h3
    push_cast at h2
    rcases le_or_gt k q with hkq | hkq
    · have h4 := walk_le_of_isolated hiso hq1 hq3 k hkq
      omega
    · have h4 := walk_of_notMem (r := r) hk.le fun j h5 h6 ↦ hholes j (by omega) h6
      omega
  · have h4 := walk_of_notMem (r := r) hk.le fun j h5 h6 hjT ↦ by
      have hne : j ≠ i := fun e ↦ hiT (e ▸ hjT)
      exact hP ⟨j, hjT, by omega, by omega⟩
    omega

/-- A particle to the right of `j` is moved to `j` with the help of one to the left. -/
theorem exists_connected_mem {q j p : ℕ} (hq : q ∈ T) (hq0 : 1 ≤ q) (hqj : q < j) (hjp : j < p)
    (hpL : p ≤ L) (hpq : p ≤ q + r + 1) (hp : p ∈ T) (hholes : ∀ x, j ≤ x → x < p → x ∉ T) :
    ∃ T', Connected r L T T' ∧ j ∈ T' := by
  induction p, (show j + 1 ≤ p from hjp) using Nat.le_induction generalizing T with
  | base =>
    exact ⟨_, connected_left (by omega) (hholes j le_rfl (by omega)) hp hq hq0 hqj (by omega),
      mem_insert_self _ _⟩
  | succ p hjp' ih =>
    have h1 := connected_left (r := r) (L := L) (by omega) (hholes p (by omega) (by omega)) hp hq
      hq0 (by omega) (by omega)
    obtain ⟨T', h2, h3⟩ := ih (T := insert p (T.erase (p + 1)))
      (by rw [mem_insert, mem_erase]; exact .inr ⟨by omega, hq⟩) (by omega) (by omega) (by omega)
      (mem_insert_self _ _) (fun x hx hxp ↦ by
        rw [mem_insert, mem_erase]
        have := hholes x hx (by omega)
        rintro (h | h)
        · omega
        · exact this h.2)
    exact ⟨T', h1.trans _ _ _ h2, h3⟩

/-- **The frozen empty sites** are the ones near a record, or among the last `r` sites. -/
theorem Frozen.isHoleSite_or (hr : 1 ≤ r) (hS : S ⊆ Icc 1 L) {j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L)
    (hf : Frozen r L S j) (hjS : j ∉ S) : IsHoleSite r S j ∨ L < j + r := by
  obtain ⟨T, hST, hT, hmax⟩ := exists_maximal (r := r) hS j
  have hnever : ∀ T', Connected r L T T' → j ∉ T' := fun T' h h' ↦
    hjS ((hf T' (hST.trans _ _ _ h)).1 h')
  have hjT := hnever T (.refl _)
  have hno : ∀ l p, 1 ≤ p → p < l → l ≤ p + r → p ∈ T → l ∈ T → l + 1 ∉ T → l < j → False := by
    intro l p hp0 hpl hlp hp hl hl' hlj
    by_cases h : l + 1 = j
    · refine hnever _ (connected_right (by omega) hl hl' hp hp0 hpl hlp) ?_
      rw [h]
      exact mem_insert_self _ _
    · exact hmax l p hp0 hpl hlp hp hl hl' (by omega) (by omega)
  have hiso : ∀ l ∈ T, l < j → ∀ p ∈ T, 1 ≤ p → p < l → p + r < l :=
    fun l hl hlj p hp hp0 hpl ↦ isolated hr hjT hno hl hlj hp hp0 hpl
  by_cases hlast : ∀ p ∈ T, 1 ≤ p → p < j → p + r < j
  · left
    exact ⟨hj, j, (hST.isRecord_iff j).2 (isRecord_of_isolated hj hjT hiso hlast), le_rfl,
      by omega⟩
  push Not at hlast
  obtain ⟨q, hq, hq0, hqj, hqr⟩ := hlast
  by_cases hL : L < j + r
  · exact .inr hL
  left
  -- no particle can be close to the right of `j`
  have hright : ∀ p ∈ T, j < p → q + r + 1 < p := by
    intro p hp hjp
    by_contra hle
    obtain ⟨p', hp', hmin⟩ := exists_min_image {x ∈ T | j < x} id ⟨p, mem_filter.2 ⟨hp, hjp⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hp'
    have h3 := hmin p (mem_filter.2 ⟨hp, hjp⟩)
    simp only [id] at h3 hmin
    obtain ⟨T', h4, h5⟩ := exists_connected_mem (r := r) (L := L) hq hq0 hqj h2
      (mem_Icc.1 (hT h1)).2 (by omega) h1 fun x hx hxp hxT ↦ by
        rcases hx.eq_or_lt with rfl | hx
        · exact hjT hxT
        · have := hmin x (mem_filter.2 ⟨hxT, hx⟩)
          omega
    exact hnever T' h4 h5
  have hqT : ∀ p ∈ T, q < p → p < j → False := by
    intro p hp hqp hpj
    have := hiso p hp hpj q hq hq0 hqp
    omega
  refine ⟨hj, q + r + 1, (hST.isRecord_iff _).2 (isRecord_of_isolated (by omega) ?_ ?_ ?_),
    by omega, by omega⟩
  · intro h
    by_cases h' : q + r + 1 = j
    · exact hjT (h' ▸ h)
    · have := hright _ h (by omega)
      omega
  · intro l hl hlq p hp hp0 hpl
    have hlj : l < j := by
      by_contra h
      have hne : l ≠ j := fun e ↦ hjT (e ▸ hl)
      have := hright l hl (by omega)
      omega
    exact hiso l hl hlj p hp hp0 hpl
  · intro p hp hp0 hpq
    have hpj : p < j := by
      by_contra h
      have hne : p ≠ j := fun e ↦ hjT (e ▸ hp)
      have := hright p hp (by omega)
      omega
    have : p ≤ q := by
      by_contra h
      exact hqT p hp (by omega) hpj
    omega

/-- A hole to the right of a full block is moved into the block. -/
theorem exists_connected_notMem_right {j h : ℕ} (hr : 1 ≤ r) (hj : 2 ≤ j) (hjh : j < h)
    (hhL : h ≤ L) (hh : h ∉ T) (hfull : ∀ x, j - 1 ≤ x → x < h → x ∈ T) :
    ∃ T', Connected r L T T' ∧ j ∉ T' := by
  induction h, (show j + 1 ≤ h from hjh) using Nat.le_induction generalizing T with
  | base =>
    refine ⟨_, connected_right (p := j - 1) (by omega) (hfull j (by omega) (by omega)) hh
      (hfull _ le_rfl (by omega)) (by omega) (by omega) (by omega), ?_⟩
    rw [mem_hop]
    omega
  | succ h hjh' ih =>
    have h1 := connected_right (r := r) (L := L) (p := h - 1) (by omega)
      (hfull h (by omega) (by omega)) hh (hfull _ (by omega) (by omega)) (by omega) (by omega)
      (by omega)
    obtain ⟨T', h2, h3⟩ := ih (T := insert (h + 1) (T.erase h)) (by omega) (by omega)
      (by rw [mem_hop]; omega)
      (fun x hx hxh ↦ mem_hop.2 (.inr ⟨by omega, hfull x hx (by omega)⟩))
    exact ⟨T', h1.trans _ _ _ h2, h3⟩

/-- A hole after a particle and before a full block is moved into the block. -/
theorem exists_connected_notMem_left {j h : ℕ} (hr : 1 ≤ r) (hjL : j ≤ L) (hh2 : 2 ≤ h)
    (hhj : h < j) (hh : h ∉ T) (hp : h - 1 ∈ T) (hfull : ∀ x, h < x → x ≤ j → x ∈ T) :
    ∃ T', Connected r L T T' ∧ j ∉ T' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hhj
  induction d generalizing h T with
  | zero =>
    refine ⟨_, connected_left (p := h - 1) (by omega) hh (hfull _ (by omega) (by omega)) hp
      (by omega) (by omega) (by omega), ?_⟩
    rw [mem_insert, mem_erase]
    omega
  | succ d ih =>
    have h1 := connected_left (r := r) (L := L) (p := h - 1) (by omega) hh
      (hfull (h + 1) (by omega) (by omega)) hp (by omega) (by omega) (by omega)
    obtain ⟨T', h2, h3⟩ := ih (h := h + 1) (T := insert h (T.erase (h + 1))) (by omega) (by omega)
      (by simp) (by simp)
      (fun x hx hxj ↦ by
        rw [mem_insert, mem_erase]
        exact .inr ⟨by omega, hfull x (by omega) hxj⟩) (by omega)
    exact ⟨T', h1.trans _ _ _ h2, h3⟩

theorem walk_of_mem {k i : ℕ} (h : k ≤ i) (hS : ∀ j, k < j → j ≤ i → j ∈ S) :
    walk r S i = walk r S k + r * (i - k : ℤ) := by
  induction i, h using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [walk_succ, ite_eq_left (hS _ (by omega) le_rfl), ih fun j h1 h2 ↦ hS j h1 (by omega)]
    push_cast
    ring

/-- **The frozen occupied sites** are the ones after a record, or belong to a full block at the
right end of the chain. -/
theorem Frozen.isFirstSite_or (hr : 1 ≤ r) (hS : S ⊆ Icc 1 L) {j : ℕ} (hj : 1 ≤ j) (hjL : j ≤ L)
    (hf : Frozen r L S j) (hjS : j ∈ S) :
    IsFirstSite r S j ∨ ∀ k, j ≤ k → k ≤ L → k ∈ S := by
  have hnrec : ¬IsRecord r S j := fun h ↦ h.notMem hjS
  rcases hj.eq_or_lt with rfl | hj2
  · exact .inl ⟨le_rfl, .inl rfl, hnrec⟩
  obtain ⟨T, hST, hT, hmax⟩ := exists_maximal (r := r) hS j
  have halways : ∀ T', Connected r L T T' → j ∈ T' := fun T' h ↦
    (hf T' (hST.trans _ _ _ h)).2 hjS
  have hjT := halways T (.refl _)
  have hno : ∀ l p, 1 ≤ p → p < l → l ≤ p + r → p ∈ T → l ∈ T → l + 1 ∉ T → l < j → False := by
    intro l p hp0 hpl hlp hp hl hl' hlj
    have hne : l + 1 ≠ j := fun e ↦ hl' (e ▸ hjT)
    exact hmax l p hp0 hpl hlp hp hl hl' (by omega) (by omega)
  -- a hole `g < j` from which no particle of the block can be moved to the left is a record
  have hrec (g : ℕ) (hg0 : 1 ≤ g) (hgj : g < j) (hg : g ∉ T)
      (hlast : ∀ p ∈ T, 1 ≤ p → p < g → p + r < g) : IsRecord r T g :=
    isRecord_of_isolated hg0 hg (fun l hl hlg p hp hp0 hpl ↦
      isolated hr hg (fun l p h1 h2 h3 h4 h5 h6 h7 ↦ hno l p h1 h2 h3 h4 h5 h6 (by omega))
        hl hlg hp hp0 hpl) hlast
  by_cases hj1 : j - 1 ∈ T
  · right
    -- all sites to the right of `j` are occupied
    have hfull : ∀ k, j ≤ k → k ≤ L → k ∈ T := by
      by_contra! hex
      obtain ⟨k, hk1, hk2, hk3⟩ := hex
      obtain ⟨h, hh, hmin⟩ := exists_min_image {x ∈ Icc j L | x ∉ T} id
        ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk1, hk2⟩, hk3⟩⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hh
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      have hne : h ≠ j := fun e ↦ h2 (e ▸ hjT)
      obtain ⟨T', h5, h6⟩ := exists_connected_notMem_right (r := r) (L := L) hr hj2
        (show j < h by omega) h4 h2 fun x hx hxh ↦ by
          by_cases hxj : x = j - 1
          · rw [hxj]; exact hj1
          · by_contra hxT
            have := hmin x (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hxT⟩)
            simp only [id] at this
            omega
      exact h6 (halways T' h5)
    by_cases hg : ∃ g, 1 ≤ g ∧ g < j ∧ g ∉ T
    · obtain ⟨g₀, hg₀⟩ := hg
      obtain ⟨g, hg, hgmax⟩ := exists_max_image {x ∈ Icc 1 (j - 1) | x ∉ T} id
        ⟨g₀, mem_filter.2 ⟨mem_Icc.2 ⟨hg₀.1, by omega⟩, hg₀.2.2⟩⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hg
      obtain ⟨h3, h4⟩ := mem_Icc.1 h1
      have hblock : ∀ x, g < x → x ≤ L → x ∈ T := by
        intro x hx hxL
        by_cases hxj : j ≤ x
        · exact hfull x hxj hxL
        · by_contra hxT
          have := hgmax x (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hxT⟩)
          simp only [id] at this
          omega
      have hne : g ≠ j - 1 := fun e ↦ h2 (e ▸ hj1)
      have hg : IsRecord r T g := by
        refine hrec g h3 (by omega) h2 fun p hp hp0 hpg ↦ ?_
        by_contra hle
        have h5 := connected_left (r := r) (L := L) (by omega) h2 (hblock (g + 1) (by omega)
          (by omega)) hp hp0 hpg (by omega)
        obtain ⟨T', h6, h7⟩ := exists_connected_notMem_left (r := r) (L := L) (j := j) (h := g + 1)
          (T := insert g (T.erase (g + 1))) hr hjL (by omega) (by omega) (by simp) (by simp)
          fun x hx hxj ↦ by
            rw [mem_insert, mem_erase]
            exact .inr ⟨by omega, hblock x (by omega) (by omega)⟩
        exact h7 (halways T' (h5.trans _ _ _ h6))
      have h5 := (hST.isRecord_iff g).2 hg
      have h6 := hST.walk_eq h5
      have h7 := hST.walk_eq_end
      have h8 := walk_of_mem (r := r) (show g ≤ L by omega) hblock
      intro k hk hkL
      exact mem_of_walk_eq (r := r) (S := S) (k := g) (i := L) (by rw [← h7, h8, h6]) (by omega) hkL
    · push Not at hg
      have hblock : ∀ x, 0 < x → x ≤ L → x ∈ T := by
        intro x hx hxL
        by_cases hxj : j ≤ x
        · exact hfull x hxj hxL
        · exact hg x hx (by omega)
      have h7 := hST.walk_eq_end
      have h8 := walk_of_mem (r := r) (Nat.zero_le L) hblock
      intro k hk hkL
      exact mem_of_walk_eq (r := r) (S := S) (k := 0) (i := L)
        (by rw [← h7, h8, walk_zero, walk_zero]) (by omega) hkL
  · left
    refine ⟨hj, .inr ((hST.isRecord_iff _).2 (hrec (j - 1) (by omega) (by omega) hj1 ?_)), hnrec⟩
    intro p hp hp0 hpj
    by_contra hle
    have h5 := connected_left (r := r) (L := L) (l := j - 1) (by omega) hj1
      (by rwa [Nat.sub_add_cancel hj]) hp hp0 hpj (by omega)
    have h6 := halways _ h5
    rw [mem_insert, mem_erase] at h6
    omega

end LGT.EastModel
