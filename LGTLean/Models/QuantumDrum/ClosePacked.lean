/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The close packed quantum drum is larger than the printed upper bound

The model of arXiv:2208.13800v3: hard-core particles on an open `L × L` square lattice, no two on
neighbouring sites, with ring exchange on the elementary plaquettes. The **close packed drum** is
the set of configurations connected to the reference configuration with particles at
`x - y ≡ 0 (mod 3)`. With the golden ratio `φ` the source states for its size `N`, "when `L ≫ 1`",

  `(φ^{1/6})^{L²} < N < 4 [(φ^{1/6})^{L²} + (2^{1/9})^{L²}]`

(`2dmodel_v4.tex`, `boundcp`, lines 2403-2410) and concludes `N ∼ (φ^{1/6})^{L²}`
(`closepackedHSD`, line 2415). Here:

* `le_ncard_drum`: `24 ^ ⌊L / 6⌋² ≤ N` for every `L`.
* `printed_bound_lt_ncard_drum`: **the printed upper bound fails for every `L ≥ 126`**.
* `printed_bound_lt_ncard_drum_six_mul`: it fails for `L = 6 n` with `n ≥ 3`.
* `log_goldenRatio_div_lt`, `le_log_ncard_drum`: along `L = 6 n` the growth rate is at least
  `log 24 / 36`, and this is larger than the printed `log φ / 6`.

The source obtains the bound by counting wires which fluctuate along one of the two diagonal
directions, and separate plaquettes; it says that "all the Fock states can be generated (in fact,
overcounted)" in this way (lines 2397-2401). Configurations with different patterns in different
parts of the lattice are not counted. The conclusion of the source that the model is strongly
fragmented is not affected. The lower bound of the source is not treated, and neither are the two
other positions `x - y ≡ 1, 2 (mod 3)` of the reference configuration relative to the corner.

**Proof.** Divide the lattice into blocks of `6 × 6` sites and keep the last row and the last column
of every block in the reference configuration. Then the moves of different blocks do not influence
each other, and each block has `24` configurations.
-/

open Finset Relation
open scoped goldenRatio

namespace LGT.QuantumDrum

/-! ### The model -/

/-- The sites of the open `L × L` lattice. -/
def box (L : ℕ) : Finset (ℕ × ℕ) := range L ×ˢ range L

/-- No two particles are on neighbouring sites. -/
def Exclusion (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ s, (p.1 + 1, p.2) ∉ s ∧ (p.1, p.2 + 1) ∉ s

/-- The two sites on one diagonal of the plaquette with the lower corner `(x, y)`. -/
def diagonal (x y : ℕ) : Finset (ℕ × ℕ) := {(x, y), (x + 1, y + 1)}

/-- The two sites on the other diagonal of the plaquette. -/
def antidiagonal (x y : ℕ) : Finset (ℕ × ℕ) := {(x + 1, y), (x, y + 1)}

/-- Two particles on the sites `a` move to the empty sites `b`. -/
def Exchange (a b s t : Finset (ℕ × ℕ)) : Prop := a ⊆ s ∧ Disjoint b s ∧ t = s \ a ∪ b

instance (a b s t : Finset (ℕ × ℕ)) : Decidable (Exchange a b s t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- One ring exchange on an elementary plaquette of the open `L × L` lattice, between two
configurations without neighbouring particles. -/
def Flip (L : ℕ) (s t : Finset (ℕ × ℕ)) : Prop :=
  Exclusion s ∧ Exclusion t ∧ ∃ x y, x + 1 < L ∧ y + 1 < L ∧
    (Exchange (diagonal x y) (antidiagonal x y) s t ∨
      Exchange (antidiagonal x y) (diagonal x y) s t)

/-- The reference configuration of the close packed drum: particles at `x ≡ y (mod 3)`. -/
def reference (L : ℕ) : Finset (ℕ × ℕ) := (box L).filter fun p ↦ p.1 % 3 = p.2 % 3

/-- The configurations connected to `s` by ring exchanges. -/
def fragment (L : ℕ) (s : Finset (ℕ × ℕ)) : Set (Finset (ℕ × ℕ)) := {t | ReflTransGen (Flip L) s t}

/-- **The close packed drum**: the configurations connected to the reference configuration by ring
exchanges. -/
def drum (L : ℕ) : Set (Finset (ℕ × ℕ)) := fragment L (reference L)

theorem Flip.subset_box {L : ℕ} {s t : Finset (ℕ × ℕ)} (h : Flip L s t) (hs : s ⊆ box L) :
    t ⊆ box L := by
  obtain ⟨-, -, x, y, hx, hy, h | h⟩ := h <;>
  · obtain ⟨-, -, rfl⟩ := h
    refine union_subset (sdiff_subset.trans hs) fun p hp ↦ ?_
    simp only [diagonal, antidiagonal, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp only [box, mem_product, mem_range] <;> omega

theorem finite_fragment {L : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ box L) : (fragment L s).Finite := by
  refine (box L).powerset.finite_toSet.subset fun t ht ↦ ?_
  rw [mem_coe, mem_powerset]
  induction (show ReflTransGen (Flip L) s t from ht) with
  | refl => exact hs
  | tail _ h ih => exact h.subset_box (ih ‹_›)

theorem finite_drum (L : ℕ) : (drum L).Finite := finite_fragment (filter_subset _ _)

/-! ### The configurations of one block -/

/-- The `24` configurations of a block, as binary numbers with the digit `6 x + y` for `(x, y)`. -/
def mask : Fin 24 → ℕ :=
  ![38959203465, 38959203402, 38959202961, 38959195401, 38958171273, 38942688393,
    38827082889, 38959202898, 38958171210, 38942688330, 38827082826, 38942687889,
    38827082385, 38827074825, 38810567817, 38942687826, 38827082322, 38810567754,
    38810567313, 38810567250, 38827098450, 38811083850, 38810583378, 38811083346]

/-- The sites with a particle in the configuration `k` of a block. -/
def block (k : Fin 24) : Finset (ℕ × ℕ) := (box 6).filter fun p ↦ (mask k).testBit (6 * p.1 + p.2)

/-- A configuration one ring exchange closer to the reference configuration. -/
def previous : Fin 24 → Fin 24 :=
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 5, 7, 7, 9, 11, 15, 16, 17, 19, 19]

/-- The lower corner of the plaquette of this exchange. -/
def corner : Fin 24 → ℕ × ℕ :=
  ![(0, 0), (0, 0), (0, 3), (1, 1), (2, 2), (3, 0), (3, 3), (0, 3),
    (2, 2), (3, 0), (3, 3), (3, 0), (3, 3), (3, 3), (3, 3), (3, 0),
    (3, 3), (3, 3), (3, 3), (3, 3), (1, 2), (2, 1), (1, 2), (2, 1)]

theorem mem_block_zero : ∀ x < 6, ∀ y < 6, ((x, y) ∈ block 0 ↔ x % 3 = y % 3) := by decide +kernel

/-- The last row and the last column are as in the reference configuration. -/
theorem mem_block_last : ∀ k, ∀ z < 6, ((5, z) ∈ block k ↔ (5, z) ∈ block 0) ∧
    ((z, 5) ∈ block k ↔ (z, 5) ∈ block 0) := by decide +kernel

theorem block_exclusion : ∀ k, ∀ p ∈ block k,
    ((p.1 + 1) % 6, p.2) ∉ block k ∧ (p.1, (p.2 + 1) % 6) ∉ block k := by decide +kernel

theorem block_exchange : ∀ k, k ≠ 0 → previous k < k ∧ (corner k).1 < 5 ∧ (corner k).2 < 5 ∧
    (Exchange (diagonal (corner k).1 (corner k).2) (antidiagonal (corner k).1 (corner k).2)
        (block (previous k)) (block k) ∨
      Exchange (antidiagonal (corner k).1 (corner k).2) (diagonal (corner k).1 (corner k).2)
        (block (previous k)) (block k)) := by decide +kernel

theorem block_injective : Function.Injective block := by
  have h : ∀ k l, block k = block l → k = l := by decide +kernel
  exact fun k l ↦ h k l

/-! ### Independent blocks -/

/-- The configuration of the lattice with the configuration `f (i, j)` in the block `(i, j)`. -/
def glue (L : ℕ) (f : ℕ × ℕ → Fin 24) : Finset (ℕ × ℕ) :=
  (box L).filter fun p ↦ (p.1 % 6, p.2 % 6) ∈ block (f (p.1 / 6, p.2 / 6))

theorem mem_glue {L : ℕ} {f : ℕ × ℕ → Fin 24} {x y : ℕ} :
    (x, y) ∈ glue L f ↔ (x < L ∧ y < L) ∧ (x % 6, y % 6) ∈ block (f (x / 6, y / 6)) := by
  simp [glue, box]

theorem glue_zero (L : ℕ) : glue L (fun _ ↦ 0) = reference L := by
  ext ⟨x, y⟩
  rw [mem_glue, mem_block_zero _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))]
  simp only [reference, box, mem_filter, mem_product, mem_range]
  omega

/-- **No two particles of different blocks are on neighbouring sites.** -/
theorem exclusion_glue (L : ℕ) (f : ℕ × ℕ → Fin 24) : Exclusion (glue L f) := by
  rintro ⟨x, y⟩ hp
  have h := (mem_glue.1 hp).2
  have hx := Nat.mod_lt x (show 6 > 0 by norm_num)
  have hy := Nat.mod_lt y (show 6 > 0 by norm_num)
  constructor <;> intro hq <;> have h' := (mem_glue.1 hq).2
  · rcases Nat.lt_or_ge (x % 6) 5 with h5 | h5
    · rw [show (x + 1) % 6 = (x % 6 + 1) % 6 by omega, show (x + 1) / 6 = x / 6 by omega] at h'
      exact (block_exclusion _ _ h).1 h'
    · have h5 : x % 6 = 5 := by omega
      rw [h5, (mem_block_last _ _ hy).1, ← (mem_block_last (f ((x + 1) / 6, y / 6)) _ hy).1] at h
      rw [show (x + 1) % 6 = (5 + 1) % 6 by omega] at h'
      exact (block_exclusion _ _ h).1 h'
  · rcases Nat.lt_or_ge (y % 6) 5 with h5 | h5
    · rw [show (y + 1) % 6 = (y % 6 + 1) % 6 by omega, show (y + 1) / 6 = y / 6 by omega] at h'
      exact (block_exclusion _ _ h).2 h'
    · have h5 : y % 6 = 5 := by omega
      rw [h5, (mem_block_last _ _ hx).2, ← (mem_block_last (f (x / 6, (y + 1) / 6)) _ hx).2] at h
      rw [show (y + 1) % 6 = (5 + 1) % 6 by omega] at h'
      exact (block_exclusion _ _ h).2 h'

/-- An exchange in one block is an exchange in the lattice. -/
theorem Exchange.glue {L : ℕ} {f : ℕ × ℕ → Fin 24} {i j : ℕ} {k : Fin 24}
    (hi : 6 * i + 6 ≤ L) (hj : 6 * j + 6 ≤ L) {a b a' b' : Finset (ℕ × ℕ)}
    (ha : ∀ x y, (x, y) ∈ a' ↔ x / 6 = i ∧ y / 6 = j ∧ (x % 6, y % 6) ∈ a)
    (hb : ∀ x y, (x, y) ∈ b' ↔ x / 6 = i ∧ y / 6 = j ∧ (x % 6, y % 6) ∈ b)
    (h : Exchange a b (block (f (i, j))) (block k)) :
    Exchange a' b' (glue L f) (glue L (Function.update f (i, j) k)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨rfl, rfl, h⟩ := (ha x y).1 hp
    exact mem_glue.2 ⟨by omega, h1 h⟩
  · rw [disjoint_left]
    rintro ⟨x, y⟩ hp hq
    obtain ⟨rfl, rfl, h⟩ := (hb x y).1 hp
    exact disjoint_left.1 h2 h (mem_glue.1 hq).2
  · ext ⟨x, y⟩
    rw [mem_union, mem_sdiff, mem_glue, mem_glue, ha, hb]
    by_cases hp : x / 6 = i ∧ y / 6 = j
    · obtain ⟨rfl, rfl⟩ := hp
      have hL : x < L ∧ y < L := by omega
      simp [h3, hL]
    · rw [Function.update_of_ne (by simpa using hp)]
      tauto

theorem mem_diagonal_block {i j u v : ℕ} (hu : u < 5) (hv : v < 5) (x y : ℕ) :
    (x, y) ∈ diagonal (6 * i + u) (6 * j + v) ↔
      x / 6 = i ∧ y / 6 = j ∧ (x % 6, y % 6) ∈ diagonal u v := by
  simp only [diagonal, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

theorem mem_antidiagonal_block {i j u v : ℕ} (hu : u < 5) (hv : v < 5) (x y : ℕ) :
    (x, y) ∈ antidiagonal (6 * i + u) (6 * j + v) ↔
      x / 6 = i ∧ y / 6 = j ∧ (x % 6, y % 6) ∈ antidiagonal u v := by
  simp only [antidiagonal, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

/-- The step from the previous configuration of one block is a ring exchange of the lattice. -/
theorem flip_glue {L : ℕ} (f : ℕ × ℕ → Fin 24) {i j : ℕ} (hi : 6 * i + 6 ≤ L)
    (hj : 6 * j + 6 ≤ L) (h0 : f (i, j) ≠ 0) :
    Flip L (glue L (Function.update f (i, j) (previous (f (i, j))))) (glue L f) := by
  obtain ⟨-, hu, hv, h⟩ := block_exchange _ h0
  refine ⟨exclusion_glue _ _, exclusion_glue _ _, 6 * i + (corner (f (i, j))).1,
    6 * j + (corner (f (i, j))).2, by omega, by omega, ?_⟩
  have h2 : f = Function.update (Function.update f (i, j) (previous (f (i, j)))) (i, j)
      (f (i, j)) := by simp
  have h3 : previous (f (i, j)) = Function.update f (i, j) (previous (f (i, j))) (i, j) := by simp
  rw [h3] at h
  refine h.imp (fun h ↦ ?_) fun h ↦ ?_
  · have := h.glue hi hj (mem_diagonal_block hu hv) (mem_antidiagonal_block hu hv)
    rwa [← h2] at this
  · have := h.glue hi hj (mem_antidiagonal_block hu hv) (mem_diagonal_block hu hv)
    rwa [← h2] at this

/-- **All combinations of block configurations belong to the drum.** -/
theorem glue_mem_drum {L q : ℕ} (hq : 6 * q ≤ L) (f : ℕ × ℕ → Fin 24)
    (hf : ∀ p ∉ box q, f p = 0) : glue L f ∈ drum L := by
  induction h : ∑ p ∈ box q, (f p : ℕ) using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h0 : ∃ p ∈ box q, f p ≠ 0
    · obtain ⟨⟨i, j⟩, hp, h0⟩ := h0
      have hij : i < q ∧ j < q := by simpa [box] using hp
      refine ReflTransGen.tail (ih _ ?_ (Function.update f (i, j) (previous (f (i, j))))
        (fun p hp' ↦ ?_) rfl) (flip_glue f (by omega) (by omega) h0)
      · rw [← h]
        refine sum_lt_sum (fun p _ ↦ ?_) ⟨(i, j), hp, ?_⟩
        · by_cases hpe : p = (i, j)
          · subst hpe
            simpa using (block_exchange _ h0).1.le
          · rw [Function.update_of_ne hpe]
        · simpa using (block_exchange _ h0).1
      · rw [Function.update_of_ne (by rintro rfl; exact hp' hp), hf p hp']
    · push Not at h0
      have : f = fun _ ↦ 0 := funext fun p ↦ by
        by_cases hp : p ∈ box q
        · exact h0 p hp
        · exact hf p hp
      rw [this, glue_zero]
      exact ReflTransGen.refl

/-- **The close packed drum has at least `24 ^ ⌊L / 6⌋²` configurations.** -/
theorem le_ncard_drum (L : ℕ) : 24 ^ (L / 6) ^ 2 ≤ (drum L).ncard := by
  set q := L / 6 with hq
  let e (g : box q → Fin 24) (p : ℕ × ℕ) : Fin 24 := if h : p ∈ box q then g ⟨p, h⟩ else 0
  have hinj : Function.Injective fun g ↦ glue L (e g) := by
    intro g g' h
    funext ⟨⟨i, j⟩, hp⟩
    have hij : i < q ∧ j < q := by simpa [box] using hp
    have he (g : box q → Fin 24) : e g (i, j) = g ⟨(i, j), hp⟩ := dite_eq_left hp
    rw [← he g, ← he g']
    refine block_injective (Finset.ext fun ⟨x, y⟩ ↦ ?_)
    by_cases hxy : x < 6 ∧ y < 6
    · have h1 := Finset.ext_iff.1 h (6 * i + x, 6 * j + y)
      rw [mem_glue, mem_glue] at h1
      have hL : 6 * i + x < L ∧ 6 * j + y < L := by omega
      rwa [show (6 * i + x) % 6 = x by omega, show (6 * j + y) % 6 = y by omega,
        show (6 * i + x) / 6 = i by omega, show (6 * j + y) / 6 = j by omega,
        and_iff_right hL, and_iff_right hL] at h1
    · have hn (k : Fin 24) : (x, y) ∉ block k := fun hk ↦ hxy (by
        simpa [box] using (mem_filter.1 hk).1)
      exact iff_of_false (hn _) (hn _)
  calc 24 ^ q ^ 2 = Nat.card (box q → Fin 24) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
        simp [box, sq]
    _ = (Set.range fun g ↦ glue L (e g)).ncard := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]
    _ ≤ _ := Set.ncard_le_ncard (by
        rintro _ ⟨g, rfl⟩
        exact glue_mem_drum (by omega) _ fun p hp ↦ dite_eq_right hp) (finite_drum L)

/-! ### Comparison with the printed bound -/

/-- The upper bound printed in the source, `boundcp`. -/
noncomputable def printedBound (L : ℕ) : ℝ :=
  4 * ((φ ^ (1 / 6 : ℝ)) ^ L ^ 2 + (2 ^ (1 / 9 : ℝ)) ^ L ^ 2)

theorem goldenRatio_pow_six_lt : φ ^ 6 < 18 := by
  have h := Real.goldenRatio_sq
  have h5 : φ < 1.625 := by
    have h1 := Real.one_lt_goldenRatio
    nlinarith
  calc φ ^ 6 = 8 * φ + 5 := by linear_combination (φ ^ 4 + φ ^ 3 + 2 * φ ^ 2 + 3 * φ + 5) * h
    _ < 18 := by linarith

theorem rpow_sixth_pow_six : (φ ^ (1 / 6 : ℝ)) ^ 6 = φ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le]; norm_num

theorem rpow_ninth_pow_nine : ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ 9 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **The printed upper bound fails for `L = 6 n`, `n ≥ 3`.** -/
theorem printed_bound_lt_ncard_drum_six_mul {n : ℕ} (hn : 3 ≤ n) :
    printedBound (6 * n) < (drum (6 * n)).ncard := by
  have h1 : (24 : ℝ) ^ n ^ 2 ≤ (drum (6 * n)).ncard := by
    have := le_ncard_drum (6 * n)
    rw [Nat.mul_div_cancel_left _ (by norm_num)] at this
    exact_mod_cast this
  refine lt_of_lt_of_le ?_ h1
  have h2 : (φ ^ (1 / 6 : ℝ)) ^ (6 * n) ^ 2 ≤ 18 ^ n ^ 2 := by
    rw [show (6 * n) ^ 2 = 6 * (6 * n ^ 2) by ring, pow_mul, rpow_sixth_pow_six, pow_mul]
    exact pow_le_pow_left₀ (by positivity) goldenRatio_pow_six_lt.le _
  have h3 : ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ (6 * n) ^ 2 = 16 ^ n ^ 2 := by
    rw [show (6 * n) ^ 2 = 9 * (4 * n ^ 2) by ring, pow_mul, rpow_ninth_pow_nine, pow_mul]
    norm_num
  have h4 : ∀ m : ℕ, 9 ≤ m → 4 * ((18 : ℝ) ^ m + 16 ^ m) < 24 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m _ ih =>
      have : (0 : ℝ) < 18 ^ m := by positivity
      have : (0 : ℝ) < 16 ^ m := by positivity
      rw [pow_succ, pow_succ, pow_succ]
      linarith
  rw [printedBound, h3]
  linarith [h4 (n ^ 2) (by nlinarith)]

/-- **The printed upper bound fails for every `L ≥ 126`.** -/
theorem printed_bound_lt_ncard_drum {L : ℕ} (hL : 126 ≤ L) :
    printedBound L < (drum L).ncard := by
  have h1 : (24 : ℝ) ^ (L / 6) ^ 2 ≤ (drum L).ncard := by exact_mod_cast le_ncard_drum L
  refine lt_of_lt_of_le ?_ h1
  obtain ⟨q, hq⟩ : ∃ q, q = L / 6 := ⟨_, rfl⟩
  have hq21 : 21 ≤ q := by omega
  rw [← hq]
  set a : ℝ := φ ^ (1 / 6 : ℝ) with ha
  have ha6 : a ^ 6 = φ := rpow_sixth_pow_six
  have ha0 : 0 < a := Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have ha1 : 1 ≤ a := Real.one_le_rpow Real.one_lt_goldenRatio.le (by norm_num)
  have h2 : (2 : ℝ) ^ (1 / 9 : ℝ) ≤ a := by
    refine le_of_pow_le_pow_left₀ (n := 18) (by norm_num) ha0.le ?_
    rw [show 18 = 9 * 2 by norm_num, pow_mul, rpow_ninth_pow_nine, show 9 * 2 = 6 * 3 by norm_num,
      pow_mul, ha6]
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have h3 : a ^ L ^ 2 ≤ 18 ^ q ^ 2 * 324 ^ q := by
    calc a ^ L ^ 2 ≤ a ^ (6 * (6 * (q ^ 2 + 2 * q))) := by
          refine pow_le_pow_right₀ ha1 ?_
          have : L ≤ 6 * q + 5 := by omega
          nlinarith
      _ = (φ ^ 6) ^ (q ^ 2 + 2 * q) := by rw [pow_mul, ha6, pow_mul]
      _ ≤ 18 ^ (q ^ 2 + 2 * q) := pow_le_pow_left₀ (by positivity) goldenRatio_pow_six_lt.le _
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  have h4 : (2 ^ (1 / 9 : ℝ) : ℝ) ^ L ^ 2 ≤ a ^ L ^ 2 := pow_le_pow_left₀ (by positivity) h2 _
  have h5 : 8 * (324 : ℝ) ^ q < (4 / 3) ^ q ^ 2 := by
    calc 8 * (324 : ℝ) ^ q < (100 / 81) ^ q * 324 ^ q := by
          gcongr
          exact lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hq21)
      _ = 400 ^ q := by rw [← mul_pow]; norm_num
      _ ≤ ((4 / 3) ^ q) ^ q := by
          gcongr
          exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hq21)
      _ = _ := by rw [← pow_mul, sq]
  calc printedBound L ≤ 18 ^ q ^ 2 * (8 * 324 ^ q) := by rw [printedBound]; linarith
    _ < 18 ^ q ^ 2 * (4 / 3) ^ q ^ 2 := by gcongr
    _ = 24 ^ q ^ 2 := by rw [← mul_pow]; norm_num

/-- The lower bound for the growth rate along `L = 6 n`. -/
theorem le_log_ncard_drum (n : ℕ) :
    Real.log 24 / 36 * (6 * n : ℕ) ^ 2 ≤ Real.log (drum (6 * n)).ncard := by
  have h1 : (24 : ℝ) ^ n ^ 2 ≤ (drum (6 * n)).ncard := by
    have := le_ncard_drum (6 * n)
    rw [Nat.mul_div_cancel_left _ (by norm_num)] at this
    exact_mod_cast this
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  refine le_trans (le_of_eq ?_) h2
  push_cast
  ring

/-- The printed growth rate `log φ / 6` is too small. -/
theorem log_goldenRatio_div_lt : Real.log φ / 6 < Real.log 24 / 36 := by
  have h := Real.log_lt_log (by positivity)
    (goldenRatio_pow_six_lt.trans (by norm_num : (18 : ℝ) < 24))
  rw [Real.log_pow] at h
  push_cast at h
  linarith

end LGT.QuantumDrum
