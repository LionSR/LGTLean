/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

/-!
# Strong fragmentation of the confined PXP chain

The source is arXiv:2103.09773v1, `main.tex`: a chain of Rydberg atoms that describes a `U(1)`
lattice gauge theory in one dimension, in the limit of strict confinement. In the fourth order the
effective Hamiltonian (`Heff4`) moves an excitation by two sites, `010001 ↔ 000101`; its other
terms are diagonal. The chain is a ring, here of `L = 2 m` sites, and no two neighbouring atoms are
excited. The staggered magnetization `Z_π` is conserved; for even `L` it is twice the `imbalance`,
the number of excitations on the even sites minus that on the odd sites.

By definition (`Strong HSF`, lines 388-392) the chain is strongly fragmented if the largest
fragment is an exponentially small part of the largest symmetry sector. The source reads this from
numerical values, which "[suggest] that both [Hamiltonians] exhibit strong HSF" (line 416). Here it
is proved for the fourth-order Hamiltonian and `L ≥ 4` even, with the golden ratio `φ`:

* `ncard_fragment_le`: a fragment has at most `(m + 1) 2 ^ m` configurations.
* `ncard_fragment_le_sector`: **every fragment has at most the part
  `14 m (m + 1) (2 / φ²) ^ m` of the sector `Z_π = 0`**, the sector of the plot in the source.
* `ncard_fragment_le_maxSector`: the same relative to the largest sector.
* `two_div_lt_one`: `2 / φ² < 1`, that is `0.874` for each site.

The bounds are not sharp, and the exact rate is not determined. The second Hamiltonian of the
source, with a further conserved quantity, is not treated.

**Proof.** A hop keeps the sublattice of the excitation and does not pass another excitation. So the
sequence of the sublattices around the ring is conserved up to a rotation (`Hop.isRotated`). Each
pair of sites `2 y, 2 y + 1` has at most one excitation, and the occupied pairs together with the
sequence determine the configuration. For the sector, take two sets of excitations with the same
imbalance on two halves of the ring, one of them shifted by an odd number of sites, and use the
Cauchy-Schwarz inequality.
-/

open Finset Relation
open scoped goldenRatio

namespace LGT.ConfinedPXP

/-! ### The model -/

/-- A set of excited atoms on the ring of `2 m` sites without neighbouring excited atoms. -/
def Blockaded (m : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ range (2 * m) ∧ ∀ p ∈ s, (p + 1) % (2 * m) ∉ s

instance (m : ℕ) (s : Finset ℕ) : Decidable (Blockaded m s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One excitation moves by two sites. The sites next to the old and the new place are empty, since
both configurations are blockaded. -/
def Hop (m : ℕ) (s t : Finset ℕ) : Prop :=
  Blockaded m s ∧ Blockaded m t ∧
    ∃ p ∈ s, (p + 2) % (2 * m) ∉ s ∧ t = insert ((p + 2) % (2 * m)) (s.erase p)

/-- The configurations connected to `s` by hops in both directions. -/
def fragment (m : ℕ) (s : Finset ℕ) : Set (Finset ℕ) :=
  {t | ReflTransGen (fun s t ↦ Hop m s t ∨ Hop m t s) s t}

/-- The number of excitations on the even sites minus that on the odd sites. -/
def imbalance (s : Finset ℕ) : ℤ := ∑ p ∈ s, (-1) ^ p

/-- The symmetry sector with the imbalance `z`. -/
def sector (m : ℕ) (z : ℤ) : Finset (Finset ℕ) :=
  (range (2 * m)).powerset.filter fun s ↦ Blockaded m s ∧ imbalance s = z

theorem mem_sector {m : ℕ} {z : ℤ} {s : Finset ℕ} :
    s ∈ sector m z ↔ Blockaded m s ∧ imbalance s = z := by
  simp only [sector, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.1.1

theorem Hop.imbalance_eq {m : ℕ} {s t : Finset ℕ} (h : Hop m s t) :
    imbalance t = imbalance s := by
  obtain ⟨-, -, p, hp, hq, rfl⟩ := h
  have hpar : ((-1 : ℤ)) ^ ((p + 2) % (2 * m)) = (-1) ^ p := by
    rw [neg_one_pow_eq_pow_mod_two, Nat.mod_mul_right_mod, Nat.add_mod_right,
      ← neg_one_pow_eq_pow_mod_two]
  rw [imbalance, sum_insert fun h ↦ hq (mem_of_mem_erase h), hpar, add_comm]
  exact sum_erase_add _ _ hp

/-- Every fragment lies in one symmetry sector. -/
theorem fragment_subset_sector {m : ℕ} {z : ℤ} {s : Finset ℕ} (hs : s ∈ sector m z) :
    fragment m s ⊆ sector m z := by
  intro t ht
  induction (show ReflTransGen _ s t from ht) with
  | refl => exact hs
  | tail h1 h2 ih =>
    have h3 := mem_sector.1 (ih h1)
    refine mem_sector.2 ?_
    rcases h2 with h2 | h2
    · exact ⟨h2.2.1, h2.imbalance_eq.trans h3.2⟩
    · exact ⟨h2.1, h2.imbalance_eq.symm.trans h3.2⟩

/-! ### The word of the sublattices -/

/-- The content of the pair of sites `2 y`, `2 y + 1`: empty, or the sublattice of the
excitation. -/
def content (s : Finset ℕ) (y : ℕ) : Option Bool :=
  if 2 * y ∈ s then some false else if 2 * y + 1 ∈ s then some true else none

/-- The sublattices of the excitations in their order. -/
def word (m : ℕ) (s : Finset ℕ) : List Bool := (List.range m).filterMap (content s)

/-- The pairs of sites with an excitation. -/
def places (m : ℕ) (s : Finset ℕ) : Finset ℕ := (range m).filter fun y ↦ (content s y).isSome

theorem filterMap_congr_mem {α β : Type*} {f g : α → Option β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (by simp),
      ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

theorem list_eq_of_filterMap {α β : Type*} (f g : α → Option β) : ∀ l : List α,
    (∀ a ∈ l, (f a).isSome = (g a).isSome) → l.filterMap f = l.filterMap g → ∀ a ∈ l, f a = g a
  | [], _, _ => by simp
  | a :: l, h, h1 => by
    have h2 := h a (by simp)
    have h3 := fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    rcases hf : f a with _ | b <;> rcases hg : g a with _ | c <;> simp only [hf, hg] at h2
    · rw [List.filterMap_cons_none hf, List.filterMap_cons_none hg] at h1
      exact List.forall_mem_cons.2 ⟨hf.trans hg.symm, list_eq_of_filterMap f g l h3 h1⟩
    · simp at h2
    · simp at h2
    · rw [List.filterMap_cons_some hf, List.filterMap_cons_some hg] at h1
      obtain ⟨rfl, h4⟩ := List.cons.inj h1
      exact List.forall_mem_cons.2 ⟨hf.trans hg.symm, list_eq_of_filterMap f g l h3 h4⟩

/-- A configuration is determined by the occupied pairs and the word. -/
theorem eq_of_places_word {m : ℕ} {s t : Finset ℕ} (hs : Blockaded m s) (ht : Blockaded m t)
    (h1 : places m s = places m t) (h2 : word m s = word m t) : s = t := by
  have h3 : ∀ y < m, content s y = content t y := fun y hy ↦
    list_eq_of_filterMap _ _ _ (fun a ha ↦ by
      have h4 := Finset.ext_iff.1 h1 a
      simpa [places, List.mem_range.1 ha, ← Bool.eq_iff_iff] using h4) h2 y (List.mem_range.2 hy)
  have key (u : Finset ℕ) (hu : Blockaded m u) (y : ℕ) (hy : y < m) :
      (2 * y ∈ u ↔ content u y = some false) ∧ (2 * y + 1 ∈ u ↔ content u y = some true) := by
    have h5 := hu.2 (2 * y)
    rw [Nat.mod_eq_of_lt (by omega)] at h5
    unfold content
    by_cases h6 : 2 * y ∈ u
    · simp [h6, h5 h6]
    · simp [h6]
  ext p
  by_cases hp : p < 2 * m
  · have hy : p / 2 < m := by omega
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [show p = 2 * (p / 2) by omega, (key s hs _ hy).1, (key t ht _ hy).1, h3 _ hy]
    · rw [show p = 2 * (p / 2) + 1 by omega, (key s hs _ hy).2, (key t ht _ hy).2, h3 _ hy]
  · exact iff_of_false (fun h ↦ hp (mem_range.1 (hs.1 h))) fun h ↦ hp (mem_range.1 (ht.1 h))

/-- **A hop changes the word at most by a rotation.** -/
theorem Hop.isRotated {m : ℕ} {s t : Finset ℕ} (h : Hop m s t) : word m t ~r word m s := by
  obtain ⟨hs, ht, p, hp, hq, rfl⟩ := h
  have hpm := mem_range.1 (hs.1 hp)
  set q := (p + 2) % (2 * m) with hqdef
  set t := insert q (s.erase p) with htdef
  have hqt : q ∈ t := mem_insert_self _ _
  have hmod (x : ℕ) (hx : x < 4 * m) : (x < 2 * m ∧ x % (2 * m) = x) ∨
      (2 * m ≤ x ∧ x % (2 * m) = x - 2 * m) := by
    rcases Nat.lt_or_ge x (2 * m) with h | h
    · exact .inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact .inr ⟨h, by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]⟩
  have hm : m ≠ 1 := by
    rintro rfl
    have : q = p := by omega
    exact hq (this ▸ hp)
  have f1 := hmod (p + 1) (by omega)
  have f2 := hmod (p + 2) (by omega)
  have f3 := hmod (q + 1) (by omega)
  have hmem (r : ℕ) (h1 : r ≠ p) (h2 : r ≠ q) : r ∈ t ↔ r ∈ s := by
    simp [htdef, h1, h2]
  have hpt : p ∉ t := by
    have : p ≠ q := fun h ↦ hq (h ▸ hp)
    simp [htdef, this]
  have hother (y : ℕ) (h1 : y ≠ p / 2) (h2 : y ≠ q / 2) : content t y = content s y := by
    simp only [content, hmem (2 * y) (by omega) (by omega),
      hmem (2 * y + 1) (by omega) (by omega)]
  -- the neighbours of the two places are empty
  have e1 := hs.2 p hp
  have e2 : (p + 1) % (2 * m) ∉ t := by
    rw [hmem _ (by omega) (by omega)]; exact e1
  have e3 := ht.2 q hqt
  have e4 : (q + 1) % (2 * m) ∉ s := by
    rw [← hmem _ (by omega) (by omega)]; exact e3
  have e5 : p % 2 = 1 → p - 1 ∉ s := fun h h' ↦ by
    have := hs.2 _ h'
    rw [show p - 1 + 1 = p by omega, Nat.mod_eq_of_lt hpm] at this
    exact this hp
  have hc1 : content s (p / 2) = some (decide (p % 2 = 1)) := by
    unfold content
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [show 2 * (p / 2) = p by omega]; simp [hp, h]
    · rw [show 2 * (p / 2) = p - 1 by omega, show p - 1 + 1 = p by omega]; simp [hp, h, e5 h]
  have hpar : q % 2 = p % 2 := by omega
  have hc2 : content t (q / 2) = some (decide (p % 2 = 1)) := by
    unfold content
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [show 2 * (q / 2) = q by omega]; simp [hqt, h]
    · have h6 : q - 1 ∉ t := by
        rw [show q - 1 = (p + 1) % (2 * m) by omega]; exact e2
      rw [show 2 * (q / 2) = q - 1 by omega, show q - 1 + 1 = q by omega]; simp [hqt, h, h6]
  have hc3 : content t (p / 2) = none := by
    unfold content
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [show 2 * (p / 2) = p by omega]
      rw [Nat.mod_eq_of_lt (show p + 1 < 2 * m by omega)] at e2
      simp [hpt, e2]
    · have h6 : p - 1 ∉ t := by rw [hmem _ (by omega) (by omega)]; exact e5 h
      rw [show 2 * (p / 2) = p - 1 by omega, show p - 1 + 1 = p by omega]; simp [hpt, h6]
  have hc4 : content s (q / 2) = none := by
    unfold content
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [show 2 * (q / 2) = q by omega]
      rw [Nat.mod_eq_of_lt (show q + 1 < 2 * m by omega)] at e4
      simp [hq, e4]
    · have h6 : q - 1 ∉ s := by
        rw [show q - 1 = (p + 1) % (2 * m) by omega]; exact e1
      rw [show 2 * (q / 2) = q - 1 by omega, show q - 1 + 1 = q by omega]; simp [hq, h6]
  rcases Nat.lt_or_ge (p + 2) (2 * m) with hlt | hge
  · -- no rotation
    obtain ⟨y, hy⟩ : ∃ y, y = p / 2 := ⟨_, rfl⟩
    have hy' : q / 2 = y + 1 := by omega
    have hr : List.range m = List.range y ++ ([y, y + 1] ++ List.range' (y + 2) (m - (y + 2))) := by
      have h3 := List.range'_append_1 (s := y) (m := 2) (n := m - (y + 2))
      have h4 := List.range'_append_1 (s := 0) (m := y) (n := 2 + (m - (y + 2)))
      rw [zero_add] at h4
      rw [show [y, y + 1] = List.range' y 2 from rfl, h3, List.range_eq_range',
        List.range_eq_range', h4]
      congr 1
      omega
    rw [hy'] at hc2 hc4
    rw [← hy] at hc1 hc3
    suffices h : word m t = word m s by rw [h]
    rw [word, word, hr]
    simp only [List.filterMap_append]
    congr 1
    · exact filterMap_congr_mem fun a ha ↦ by
        have := List.mem_range.1 ha
        exact hother a (by omega) (by omega)
    congr 1
    · simp [hc1, hc2, hc3, hc4]
    · exact filterMap_congr_mem fun a ha ↦ by
        have := List.mem_range'_1.1 ha
        exact hother a (by omega) (by omega)
  · -- the last pair becomes the first
    have hq0 : q / 2 = 0 := by omega
    have hp0 : p / 2 = m - 1 := by omega
    have hr : List.range m = [0] ++ (List.range' 1 (m - 2) ++ [m - 1]) := by
      have h3 := List.range'_append_1 (s := 1) (m := m - 2) (n := 1)
      have h4 := List.range'_append_1 (s := 0) (m := 1) (n := m - 2 + 1)
      rw [show [m - 1] = List.range' (1 + (m - 2)) 1 by simp; omega, h3, List.range_eq_range',
        show [0] = List.range' 0 1 from rfl, h4]
      congr 1
      omega
    rw [hq0] at hc2 hc4
    rw [hp0] at hc1 hc3
    have hmid : (List.range' 1 (m - 2)).filterMap (content t) =
        (List.range' 1 (m - 2)).filterMap (content s) :=
      filterMap_congr_mem fun a ha ↦ by
        have := List.mem_range'_1.1 ha
        exact hother a (by omega) (by omega)
    rw [word, word, hr]
    simp only [List.filterMap_append, hmid]
    simp only [List.filterMap_cons, hc1, hc2, hc3, hc4, List.filterMap_nil, List.append_nil,
      List.nil_append]
    exact List.isRotated_append

/-- **A fragment has at most `(m + 1) 2 ^ m` configurations.** -/
theorem ncard_fragment_le {m : ℕ} {s : Finset ℕ} (hs : Blockaded m s) :
    (fragment m s).ncard ≤ (m + 1) * 2 ^ m := by
  have hinv : ∀ t ∈ fragment m s, Blockaded m t ∧ word m s ~r word m t := by
    intro t ht
    induction (show ReflTransGen _ s t from ht) with
    | refl => exact ⟨hs, List.IsRotated.refl _⟩
    | tail h1 h2 ih =>
      have h3 := ih h1
      rcases h2 with h2 | h2
      · exact ⟨h2.2.1, h3.2.trans h2.isRotated.symm⟩
      · exact ⟨h2.1, h3.2.trans h2.isRotated⟩
  have hlen : (word m s).length ≤ m :=
    (List.length_filterMap_le _ _).trans (List.length_range).le
  let T := (range m).powerset ×ˢ (range (m + 1)).image fun k ↦ (word m s).rotate k
  calc (fragment m s).ncard ≤ (T : Set (Finset ℕ × List Bool)).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun t ↦ (places m t, word m t)) (fun t ht ↦ ?_)
          (fun t ht u hu h ↦ ?_) (finite_toSet _)
        · obtain ⟨k, hk, hk'⟩ := List.isRotated_iff_mod.1 (hinv t ht).2
          exact mem_coe.2 (mem_product.2 ⟨mem_powerset.2 (filter_subset _ _),
            mem_image.2 ⟨k, mem_range.2 (by omega), hk'⟩⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact eq_of_places_word (hinv t ht).1 (hinv u hu).1 h1 h2
    _ = 2 ^ m * #((range (m + 1)).image fun k ↦ (word m s).rotate k) := by
        rw [Set.ncard_coe_finset, card_product, card_powerset, card_range]
    _ ≤ 2 ^ m * (m + 1) := Nat.mul_le_mul_left _ (card_image_le.trans (card_range _).le)
    _ = _ := mul_comm _ _

/-! ### The size of the sector -/

/-- The sets in `{0, …, n - 1}` without neighbours. -/
def pathSets (n : ℕ) : Finset (Finset ℕ) := (range n).powerset.filter fun s ↦ ∀ p ∈ s, p + 1 ∉ s

theorem mem_pathSets {n : ℕ} {s : Finset ℕ} :
    s ∈ pathSets n ↔ s ⊆ range n ∧ ∀ p ∈ s, p + 1 ∉ s := by simp [pathSets]

theorem goldenRatio_pow_le_card (n : ℕ) : φ ^ n ≤ #(pathSets n) ∧
    φ ^ (n + 1) ≤ #(pathSets (n + 1)) := by
  induction n with
  | zero =>
    have h0 : #(pathSets 0) = 1 := by decide
    have h1 : #(pathSets 1) = 2 := by decide
    rw [h0, h1]
    exact ⟨by simp, by simpa using Real.goldenRatio_lt_two.le⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hsub : pathSets (n + 1) ∪ (pathSets n).image (insert (n + 1)) ⊆ pathSets (n + 2) := by
      refine union_subset (fun s hs ↦ ?_) (image_subset_iff.2 fun s hs ↦ ?_)
      · obtain ⟨h1, h2⟩ := mem_pathSets.1 hs
        exact mem_pathSets.2 ⟨h1.trans (range_mono (by omega)), h2⟩
      · obtain ⟨h1, h2⟩ := mem_pathSets.1 hs
        have h3 : ∀ p ∈ s, p < n := fun p hp ↦ mem_range.1 (h1 hp)
        refine mem_pathSets.2 ⟨insert_subset (by simp) (h1.trans (range_mono (by omega))), ?_⟩
        intro p hp hp'
        rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hp' with h | h
        · omega
        · have := h3 _ h; omega
        · have := h3 _ hp; omega
        · exact h2 p hp h
    have hdis : Disjoint (pathSets (n + 1)) ((pathSets n).image (insert (n + 1))) := by
      rw [disjoint_left]
      intro s hs hs'
      obtain ⟨u, -, rfl⟩ := mem_image.1 hs'
      have := (mem_pathSets.1 hs).1 (mem_insert_self _ _)
      simp at this
    have hinj : Set.InjOn (insert (n + 1)) (pathSets n : Set (Finset ℕ)) := by
      have h (u : Finset ℕ) (hu : u ∈ pathSets n) : n + 1 ∉ u := fun h ↦ by
        have := mem_range.1 ((mem_pathSets.1 hu).1 h); omega
      intro u hu v hv huv
      rw [← erase_insert (h u hu), ← erase_insert (h v hv), huv]
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at hc
    have hc' : (#(pathSets (n + 1)) : ℝ) + #(pathSets n) ≤ #(pathSets (n + 2)) := by
      exact_mod_cast hc
    calc φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
          rw [pow_add, Real.goldenRatio_sq]; ring
      _ ≤ _ := by linarith [ih.1, ih.2]

theorem imbalance_mem {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) :
    imbalance s ∈ Icc (-(n : ℤ)) n := by
  have h : |imbalance s| ≤ n := by
    calc |imbalance s| ≤ ∑ p ∈ s, |(-1 : ℤ) ^ p| := abs_sum_le_sum_abs _ _
      _ = #s := by simp
      _ ≤ n := by exact_mod_cast (card_le_card hs).trans (card_range n).le
  exact mem_Icc.2 (abs_le.1 h)

/-- Two sets with the same imbalance, the second one shifted by an odd number, give a
configuration with the imbalance zero. -/
theorem sq_card_pathSets_le {m n o : ℕ} (ho : Odd o) (h1 : n + 1 ≤ o) (h2 : o + n + 1 ≤ 2 * m) :
    #(pathSets n) ^ 2 ≤ (2 * n + 1) * #(sector m 0) := by
  let c (z : ℤ) := #((pathSets n).filter fun s ↦ imbalance s = z)
  have hmaps : ∀ s ∈ pathSets n, imbalance s ∈ Icc (-(n : ℤ)) n := fun s hs ↦
    imbalance_mem (mem_pathSets.1 hs).1
  have hsum : #(pathSets n) = ∑ z ∈ Icc (-(n : ℤ)) n, c z := card_eq_sum_card_fiberwise hmaps
  have hpairs : ∑ z ∈ Icc (-(n : ℤ)) n, c z ^ 2 =
      #((pathSets n ×ˢ pathSets n).filter fun u ↦ imbalance u.1 = imbalance u.2) := by
    rw [card_eq_sum_card_fiberwise (f := fun u ↦ imbalance u.1) (t := Icc (-(n : ℤ)) n)
      fun u hu ↦ hmaps _ (mem_product.1 (mem_filter.1 hu).1).1]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨u, v⟩
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨hu, rfl⟩, hv, h⟩
      exact ⟨⟨⟨hu, hv⟩, h.symm⟩, rfl⟩
    · rintro ⟨⟨⟨hu, hv⟩, h⟩, rfl⟩
      exact ⟨⟨hu, rfl⟩, hv, h.symm⟩
  have hinj : #((pathSets n ×ˢ pathSets n).filter fun u ↦ imbalance u.1 = imbalance u.2) ≤
      #(sector m 0) := by
    have hlt (u : Finset ℕ) (hu : u ∈ pathSets n) : ∀ p ∈ u, p < n := fun p hp ↦
      mem_range.1 ((mem_pathSets.1 hu).1 hp)
    have hsh (v : Finset ℕ) (p : ℕ) : p ∈ v.image (· + o) ↔ o ≤ p ∧ p - o ∈ v := by
      rw [mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · rintro ⟨h, h'⟩; exact ⟨_, h', by omega⟩
    refine card_le_card_of_injOn (fun u ↦ u.1 ∪ u.2.image (· + o)) (fun u hu ↦ ?_) ?_
    · obtain ⟨hu, he⟩ := mem_filter.1 hu
      obtain ⟨hu1, hu2⟩ := mem_product.1 hu
      refine mem_sector.2 ⟨⟨fun p hp ↦ ?_, fun p hp hp' ↦ ?_⟩, ?_⟩
      · rcases mem_union.1 hp with hp | hp
        · have := hlt _ hu1 p hp; exact mem_range.2 (by omega)
        · have := hlt _ hu2 _ ((hsh _ _).1 hp).2; exact mem_range.2 (by omega)
      · have hp1 : p + 1 < 2 * m := by
          rcases mem_union.1 hp with hp | hp
          · have := hlt _ hu1 p hp; omega
          · have := hlt _ hu2 _ ((hsh _ _).1 hp).2; omega
        rw [Nat.mod_eq_of_lt hp1] at hp'
        rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hp' with hp' | hp'
        · exact (mem_pathSets.1 hu1).2 p hp hp'
        · have := hlt _ hu1 p hp; have := ((hsh _ _).1 hp').1; omega
        · have := hlt _ hu1 _ hp'; have := ((hsh _ _).1 hp).1; omega
        · obtain ⟨h3, h4⟩ := (hsh _ _).1 hp
          have h5 := ((hsh _ _).1 hp').2
          rw [show p + 1 - o = p - o + 1 by omega] at h5
          exact (mem_pathSets.1 hu2).2 _ h4 h5
      · have hdis : Disjoint u.1 (u.2.image (· + o)) := disjoint_left.2 fun p hp hp' ↦ by
          have := hlt _ hu1 p hp; have := ((hsh _ _).1 hp').1; omega
        have h6 : ∑ p ∈ u.2.image (· + o), (-1 : ℤ) ^ p = -imbalance u.2 := by
          rw [sum_image fun a _ b _ h ↦ by simpa using h, imbalance, ← sum_neg_distrib]
          exact sum_congr rfl fun p _ ↦ by rw [pow_add, ho.neg_one_pow]; ring
        rw [imbalance, sum_union hdis, h6, ← he, imbalance, add_neg_cancel]
    · intro u hu v hv h
      obtain ⟨hu1, hu2⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hu)).1
      obtain ⟨hv1, hv2⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hv)).1
      have h7 (p : ℕ) := Finset.ext_iff.1 h p
      simp only [mem_union, hsh] at h7
      refine Prod.ext (Finset.ext fun p ↦ ?_) (Finset.ext fun p ↦ ?_)
      · by_cases hp : p < n
        · simpa [show ¬o ≤ p by omega] using h7 p
        · exact iff_of_false (fun h ↦ hp (hlt _ hu1 p h)) fun h ↦ hp (hlt _ hv1 p h)
      · have h8 : o + p ∉ u.1 := fun h ↦ by have := hlt _ hu1 _ h; omega
        have h9 : o + p ∉ v.1 := fun h ↦ by have := hlt _ hv1 _ h; omega
        simpa [h8, h9] using h7 (o + p)
  calc #(pathSets n) ^ 2 = (∑ z ∈ Icc (-(n : ℤ)) n, c z) ^ 2 := by rw [hsum]
    _ ≤ #(Icc (-(n : ℤ)) n) * ∑ z ∈ Icc (-(n : ℤ)) n, c z ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2 * n + 1) * #(sector m 0) := by
        rw [hpairs]
        refine Nat.mul_le_mul (le_of_eq ?_) hinj
        rw [Int.card_Icc]; omega

/-- The sector with the imbalance zero has at least `φ ^ (2 m) / (14 m)` configurations. -/
theorem goldenRatio_pow_le_sector {m : ℕ} (hm : 2 ≤ m) :
    φ ^ (2 * m) ≤ 14 * m * #(sector m 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨o, ho, h1, h2⟩ : ∃ o, Odd o ∧ n + 1 ≤ o ∧ o + n + 1 ≤ 2 * (n + 2) := by
    rcases Nat.even_or_odd n with h | h
    · exact ⟨n + 1, h.add_one, le_rfl, by omega⟩
    · exact ⟨n + 2, by simpa [parity_simps] using h, by omega, by omega⟩
  have h3 : (#(pathSets n) : ℝ) ^ 2 ≤ (2 * n + 1) * #(sector (n + 2) 0) := by
    exact_mod_cast sq_card_pathSets_le ho h1 h2
  have h4 : φ ^ 4 ≤ 7 := by
    have h := Real.goldenRatio_sq
    have h5 : φ ^ 4 = 3 * φ + 2 := by linear_combination (φ ^ 2 + φ + 2) * h
    have h6 := Real.one_lt_goldenRatio
    nlinarith
  have h5 : (0 : ℝ) ≤ #(sector (n + 2) 0) := Nat.cast_nonneg _
  calc φ ^ (2 * (n + 2)) = φ ^ 4 * (φ ^ n) ^ 2 := by ring
    _ ≤ 7 * #(pathSets n) ^ 2 := by
        gcongr
        exact (goldenRatio_pow_le_card n).1
    _ ≤ 7 * ((2 * n + 1) * #(sector (n + 2) 0)) := by gcongr
    _ ≤ _ := by push_cast; nlinarith

/-! ### Strong fragmentation -/

theorem two_div_lt_one : 2 / φ ^ 2 < 1 := by
  rw [div_lt_one (by positivity), Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

/-- **Strong fragmentation**: on the ring of `L = 2 m` sites every fragment has at most the part
`14 m (m + 1) (2 / φ²) ^ m` of the sector with the imbalance zero. -/
theorem ncard_fragment_le_sector {m : ℕ} (hm : 2 ≤ m) {s : Finset ℕ} (hs : Blockaded m s) :
    ((fragment m s).ncard : ℝ) ≤ 14 * m * (m + 1) * (2 / φ ^ 2) ^ m * #(sector m 0) := by
  have h1 : ((fragment m s).ncard : ℝ) ≤ (m + 1) * 2 ^ m := by exact_mod_cast ncard_fragment_le hs
  have h2 := goldenRatio_pow_le_sector hm
  refine h1.trans ?_
  have h3 : (0 : ℝ) < φ ^ (2 * m) := by positivity
  calc ((m : ℝ) + 1) * 2 ^ m = (m + 1) * (2 / φ ^ 2) ^ m * φ ^ (2 * m) := by
        rw [div_pow, ← pow_mul]; field_simp
    _ ≤ (m + 1) * (2 / φ ^ 2) ^ m * (14 * m * #(sector m 0)) := by gcongr
    _ = _ := by ring

/-- The size of the largest symmetry sector. -/
def maxSector (m : ℕ) : ℕ := (Icc (-(2 * m : ℕ) : ℤ) (2 * m : ℕ)).sup fun z ↦ #(sector m z)

/-- Every symmetry sector has at most `maxSector m` configurations. -/
theorem card_sector_le_maxSector (m : ℕ) (z : ℤ) : #(sector m z) ≤ maxSector m := by
  by_cases hz : z ∈ Icc (-(2 * m : ℕ) : ℤ) (2 * m : ℕ)
  · exact le_sup (f := fun z ↦ #(sector m z)) hz
  · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun s hs ↦ hz ?_)]
    · exact Nat.zero_le _
    · obtain ⟨h1, rfl⟩ := mem_sector.1 hs
      exact imbalance_mem h1.1

/-- **Strong fragmentation in the sense of the source**: the same bound relative to the largest
symmetry sector. -/
theorem ncard_fragment_le_maxSector {m : ℕ} (hm : 2 ≤ m) {s : Finset ℕ} (hs : Blockaded m s) :
    ((fragment m s).ncard : ℝ) ≤ 14 * m * (m + 1) * (2 / φ ^ 2) ^ m * maxSector m := by
  refine (ncard_fragment_le_sector hm hs).trans ?_
  have : 0 < φ := Real.goldenRatio_pos
  gcongr
  exact card_sector_le_maxSector m 0

end LGT.ConfinedPXP
