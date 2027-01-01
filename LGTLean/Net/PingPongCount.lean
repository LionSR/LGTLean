/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Products of random elements of a group that play ping-pong

Let `e i`, `i ∈ ι`, be elements of a group with sets `A i` and `B i`, both families pairwise
disjoint, such that `e i` maps the complement of `B i` into `A i` (`PingPong`). Then the sum of the
left translations by the `e i` has a norm of at most `2 √n` on `ℓ²`, where `n` is the number of
elements (`PingPong.energy_le`). So of the `n ^ k` products `u₀ e₁ u₁ e₂ u₂ ⋯` with fixed `u` and
all choices of the `e`, at most `(2 √n) ^ k` have a given value (`productCount_sq_le`). For `n > 4`
this is an exponentially small part.

The elements may be different ones in every factor, as long as each family plays ping-pong. This is
the difference to a bound for a random walk.

An example are the eight words `x^{±1} y^{±1} x^{±1} y^{±1} x^{±1} y^{±1}` in a free group in which
the first three and the last three exponents are the same (`pingPong_eightWord`), or the eight words
`w w`, where `w` has three letters `x` or `y` (`pingPong_positiveWord`).

These statements mention no gauge theory. They belong in QICLean and are here until the interface is
settled by their use for the bilayer dimer model.
-/

open Finset
open scoped ENNReal NNReal

namespace LGT

variable {Γ : Type*} [Group Γ] {ι : Type*}

/-- The elements `e i` map the complements of the pairwise disjoint sets `B i` into pairwise
disjoint sets `A i`. -/
def PingPong (e : ι → Γ) : Prop :=
  ∃ A B : ι → Set Γ, (∀ i j g, g ∈ A i → g ∈ A j → i = j) ∧ (∀ i j g, g ∈ B i → g ∈ B j → i = j) ∧
    ∀ i g, g ∉ B i → e i * g ∈ A i

/-- The property can be checked after a homomorphism. -/
theorem PingPong.of_map {Γ' : Type*} [Group Γ'] (π : Γ →* Γ') {e : ι → Γ}
    (h : PingPong fun i ↦ π (e i)) : PingPong e := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  refine ⟨fun i ↦ π ⁻¹' A i, fun i ↦ π ⁻¹' B i, fun i j g ↦ hA i j _, fun i j g ↦ hB i j _,
    fun i g hg ↦ ?_⟩
  rw [Set.mem_preimage, map_mul]
  exact h i _ hg

/-- The sum of the squares of a function. -/
noncomputable def energy (f : Γ → ℝ≥0) : ℝ≥0∞ := ∑' w, ((f w ^ 2 : ℝ≥0) : ℝ≥0∞)

theorem energy_translate (u : Γ) (f : Γ → ℝ≥0) : energy (fun w ↦ f (u⁻¹ * w)) = energy f :=
  (Equiv.mulLeft u⁻¹).tsum_eq fun w ↦ ((f w ^ 2 : ℝ≥0) : ℝ≥0∞)

/-- **The sum of `n` translations that play ping-pong** has a norm of at most `2 √n`. -/
theorem PingPong.energy_le [Fintype ι] {e : ι → Γ} (h : PingPong e) (f : Γ → ℝ≥0) :
    energy (fun w ↦ ∑ i, f ((e i)⁻¹ * w)) ≤ 4 * Fintype.card ι * energy f := by
  classical
  obtain ⟨A, B, hA, hB, h⟩ := h
  set n := Fintype.card ι with hn
  -- the parts of `f` outside and inside `B i`
  let c (i : ι) (g : Γ) : ℝ≥0 := if g ∈ B i then 0 else f g
  let d (i : ι) (g : Γ) : ℝ≥0 := if g ∈ B i then f g else 0
  have hcd (i : ι) (g : Γ) : f g = c i g + d i g := by
    by_cases hg : g ∈ B i <;> simp [c, d, hg]
  have h1 (w : Γ) : (∑ i, c i ((e i)⁻¹ * w)) ^ 2 = ∑ i, c i ((e i)⁻¹ * w) ^ 2 := by
    by_cases h0 : ∃ i, c i ((e i)⁻¹ * w) ≠ 0
    · obtain ⟨i, hi⟩ := h0
      have mem (j : ι) (hj : c j ((e j)⁻¹ * w) ≠ 0) : w ∈ A j := by
        have : (e j)⁻¹ * w ∉ B j := fun hB ↦ hj (by simp [c, hB])
        simpa using h j _ this
      have hz (j : ι) (hj : j ≠ i) : c j ((e j)⁻¹ * w) = 0 := by
        by_contra h'
        exact hj (hA j i w (mem j h') (mem i hi))
      rw [sum_eq_single i (fun j _ hj ↦ hz j hj) (by simp),
        sum_eq_single i (fun j _ hj ↦ by simp [hz j hj]) (by simp)]
    · push Not at h0
      simp [h0]
  have h2 (w : Γ) : (∑ i, f ((e i)⁻¹ * w)) ^ 2 ≤
      2 * ∑ i, c i ((e i)⁻¹ * w) ^ 2 + 2 * n * ∑ i, d i ((e i)⁻¹ * w) ^ 2 := by
    rw [← h1]
    have h3 : (∑ i, d i ((e i)⁻¹ * w)) ^ 2 ≤ n * ∑ i, d i ((e i)⁻¹ * w) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ d i ((e i)⁻¹ * w))
    rw [sum_congr rfl fun i _ ↦ hcd i _, sum_add_distrib]
    calc _ ≤ 2 * ((∑ i, c i ((e i)⁻¹ * w)) ^ 2 + (∑ i, d i ((e i)⁻¹ * w)) ^ 2) := add_sq_le
      _ ≤ _ := by
        rw [mul_add, mul_assoc 2 (n : ℝ≥0)]
        gcongr
  have hc : ∑ i, energy (c i) ≤ n * energy f := by
    calc _ ≤ ∑ _i : ι, energy f := by
          refine sum_le_sum fun i _ ↦ tsum_le_tsum fun g ↦ ?_
          have : c i g ≤ f g := by by_cases hg : g ∈ B i <;> simp [c, hg]
          gcongr
      _ = _ := by simp [hn]
  have hd : ∑ i, energy (d i) ≤ energy f := by
    simp only [energy]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine tsum_le_tsum fun g ↦ ?_
    by_cases h0 : ∃ i, g ∈ B i
    · obtain ⟨i, hi⟩ := h0
      rw [sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
      · simp [d, hi]
      · have : g ∉ B j := fun hj' ↦ hj (hB j i g hj' hi)
        simp [d, this]
    · push Not at h0
      simp [d, h0]
  calc energy (fun w ↦ ∑ i, f ((e i)⁻¹ * w))
      ≤ ∑' w, (2 * ∑ i, ((c i ((e i)⁻¹ * w) ^ 2 : ℝ≥0) : ℝ≥0∞) +
          2 * n * ∑ i, ((d i ((e i)⁻¹ * w) ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
        refine tsum_le_tsum fun w ↦ ?_
        have := ENNReal.coe_le_coe.2 (h2 w)
        push_cast at this ⊢
        exact this
    _ = 2 * ∑ i, energy (c i) + 2 * n * ∑ i, energy (d i) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
          Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        congr 2
        · exact sum_congr rfl fun i _ ↦ energy_translate (e i) (c i)
        · exact sum_congr rfl fun i _ ↦ energy_translate (e i) (d i)
    _ ≤ 2 * (n * energy f) + 2 * n * energy f := by gcongr
    _ = _ := by ring

/-! ### Bounds for the norm -/

/-- The norm of `f` in `ℓ²` is at most `c`. -/
def NormLE (f : Γ → ℝ≥0) (c : ℝ≥0) : Prop := energy f ≤ ((c ^ 2 : ℝ≥0) : ℝ≥0∞)

omit [Group Γ] in
theorem NormLE.apply_le {f : Γ → ℝ≥0} {c : ℝ≥0} (h : NormLE f c) (g : Γ) : f g ≤ c := by
  have h1 := (le_tsum (fun w ↦ ((f w ^ 2 : ℝ≥0) : ℝ≥0∞)) g).trans h
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (ENNReal.coe_le_coe.1 h1)

omit [Group Γ] in
theorem NormLE.mono {f : Γ → ℝ≥0} {c d : ℝ≥0} (h : NormLE f c) (hcd : c ≤ d) : NormLE f d :=
  h.trans (ENNReal.coe_le_coe.2 (pow_le_pow_left₀ zero_le hcd 2))

theorem NormLE.translate {f : Γ → ℝ≥0} {c : ℝ≥0} (h : NormLE f c) (u : Γ) :
    NormLE (fun w ↦ f (u⁻¹ * w)) c := by
  rwa [NormLE, energy_translate]

omit [Group Γ] in
theorem NormLE.const_mul {f : Γ → ℝ≥0} {c : ℝ≥0} (h : NormLE f c) (b : ℝ≥0) :
    NormLE (fun w ↦ b * f w) (b * c) := by
  have e : energy (fun w ↦ b * f w) = ((b ^ 2 : ℝ≥0) : ℝ≥0∞) * energy f := by
    simp only [energy, mul_pow, ENNReal.coe_mul]
    exact ENNReal.tsum_mul_left
  rw [NormLE, e, mul_pow, ENNReal.coe_mul]
  gcongr
  exact h

omit [Group Γ] in
theorem normLE_zero (c : ℝ≥0) : NormLE (fun _ : Γ ↦ 0) c := by simp [NormLE, energy]

omit [Group Γ] in
/-- A function with the value 1 at one element and 0 otherwise. -/
theorem normLE_single [DecidableEq Γ] (u : Γ) : NormLE (fun w ↦ if w = u then 1 else 0) 1 := by
  rw [NormLE, energy, tsum_eq_single u fun w hw ↦ by simp [hw]]
  simp

omit [Group Γ] in
theorem NormLE.add {f g : Γ → ℝ≥0} {c d : ℝ≥0} (hf : NormLE f c) (hg : NormLE g d) :
    NormLE (fun w ↦ f w + g w) (c + d) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : ∀ w, f w = 0 := fun w ↦ le_antisymm (hf.apply_le w) zero_le
    simpa [this] using hg
  rcases eq_or_ne d 0 with rfl | hd
  · have : ∀ w, g w = 0 := fun w ↦ le_antisymm (hg.apply_le w) zero_le
    simpa [this] using hf
  -- `(a + b)² ≤ (c + d) (a² / c + b² / d)`
  have key (a b : ℝ≥0) : (a + b) ^ 2 ≤ (c + d) * c⁻¹ * a ^ 2 + (c + d) * d⁻¹ * b ^ 2 := by
    have hc' : (0 : ℝ) < c := by positivity
    have hd' : (0 : ℝ) < d := by positivity
    rw [← NNReal.coe_le_coe]
    push_cast
    have e : ((c : ℝ) + d) * (c : ℝ)⁻¹ * a ^ 2 + (c + d) * (d : ℝ)⁻¹ * b ^ 2 - (a + b) ^ 2 =
        (d * a - c * b) ^ 2 / (c * d) := by
      field_simp
      ring
    have : (0 : ℝ) ≤ (d * a - c * b) ^ 2 / (c * d) := by positivity
    linarith
  calc energy (fun w ↦ f w + g w)
      ≤ ∑' w, ((((c + d) * c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((f w ^ 2 : ℝ≥0) : ℝ≥0∞) +
          (((c + d) * d⁻¹ : ℝ≥0) : ℝ≥0∞) * ((g w ^ 2 : ℝ≥0) : ℝ≥0∞)) := by
        refine tsum_le_tsum fun w ↦ ?_
        have := ENNReal.coe_le_coe.2 (key (f w) (g w))
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
        exact this
    _ = (((c + d) * c⁻¹ : ℝ≥0) : ℝ≥0∞) * energy f + (((c + d) * d⁻¹ : ℝ≥0) : ℝ≥0∞) * energy g := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        rfl
    _ ≤ (((c + d) * c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((c ^ 2 : ℝ≥0) : ℝ≥0∞) +
          (((c + d) * d⁻¹ : ℝ≥0) : ℝ≥0∞) * ((d ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        gcongr
        · exact hf
        · exact hg
    _ = _ := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add]
        congr 1
        field_simp

omit [Group Γ] in
theorem NormLE.sum {κ : Type*} (s : Finset κ) {f : κ → Γ → ℝ≥0} {c : κ → ℝ≥0}
    (h : ∀ i ∈ s, NormLE (f i) (c i)) : NormLE (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normLE_zero (Γ := Γ) 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- The norm of the sum of `n` translates by elements that play ping-pong. -/
theorem PingPong.normLE [Fintype ι] {e : ι → Γ} (h : PingPong e) {f : Γ → ℝ≥0} {c d : ℝ≥0}
    (hf : NormLE f c) (hd : 4 * (Fintype.card ι : ℝ≥0) ≤ d ^ 2) :
    NormLE (fun w ↦ ∑ i, f ((e i)⁻¹ * w)) (d * c) := by
  refine (h.energy_le f).trans ?_
  calc _ ≤ ((4 * (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ≥0∞) * ((c ^ 2 : ℝ≥0) : ℝ≥0∞) := by
        push_cast
        gcongr
        exact_mod_cast hf
    _ ≤ _ := by
        rw [← ENNReal.coe_mul, mul_pow]
        exact ENNReal.coe_le_coe.2 (by gcongr)

/-! ### Counting products -/

/-- The product `u 0 * e 0 (b 0) * u 1 * e 1 (b 1) * ⋯ * v`. -/
def threaded {k : ℕ} (u : Fin k → Γ) (e : Fin k → ι → Γ) (v : Γ) (b : Fin k → ι) : Γ :=
  (List.ofFn fun i ↦ u i * e i (b i)).prod * v

theorem threaded_cons {k : ℕ} (u : Fin (k + 1) → Γ) (e : Fin (k + 1) → ι → Γ) (v : Γ) (i : ι)
    (b : Fin k → ι) : threaded u e v (Fin.cons i b) =
      u 0 * (e 0 i * threaded (Fin.tail u) (Fin.tail e) v b) := by
  simp [threaded, List.ofFn_succ, Fin.tail, mul_assoc]

variable [Fintype ι]

/-- The number of choices with a given product. -/
noncomputable def productCount {k : ℕ} (u : Fin k → Γ) (e : Fin k → ι → Γ) (v g : Γ) : ℕ := by
  classical exact #{b | threaded u e v b = g}

theorem productCount_succ {k : ℕ} (u : Fin (k + 1) → Γ) (e : Fin (k + 1) → ι → Γ) (v g : Γ) :
    productCount u e v g =
      ∑ i, productCount (Fin.tail u) (Fin.tail e) v ((e 0 i)⁻¹ * ((u 0)⁻¹ * g)) := by
  classical
  simp only [productCount, card_filter]
  rw [← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun b _ ↦ ?_
  have : (Fin.consEquiv fun _ ↦ ι) (i, b) = Fin.cons i b := rfl
  rw [this, threaded_cons]
  congr 1
  rw [eq_inv_mul_iff_mul_eq, eq_inv_mul_iff_mul_eq]

theorem energy_productCount_le {k : ℕ} (u : Fin k → Γ) (e : Fin k → ι → Γ) (v : Γ)
    (h : ∀ i, PingPong (e i)) :
    energy (fun g ↦ (productCount u e v g : ℝ≥0)) ≤ (4 * Fintype.card ι) ^ k := by
  classical
  induction k with
  | zero =>
    rw [energy, tsum_eq_single v]
    · simp [productCount, threaded]
    · intro g hg
      simp [productCount, threaded, hg.symm]
  | succ k ih =>
    have h1 := ih (Fin.tail u) (Fin.tail e) fun i ↦ h i.succ
    have h2 := (h 0).energy_le fun g ↦ (productCount (Fin.tail u) (Fin.tail e) v g : ℝ≥0)
    rw [← energy_translate (u 0)] at h2
    simp only [productCount_succ, Nat.cast_sum]
    refine h2.trans ?_
    rw [pow_succ']
    gcongr

/-- **Few products have a given value.** Of the `n ^ k` products `u₀ e₀ u₁ e₁ ⋯` with one of `n`
elements that play ping-pong in every factor, at most `(4 n) ^ (k / 2)` have a given value. -/
theorem productCount_sq_le {k : ℕ} (u : Fin k → Γ) (e : Fin k → ι → Γ) (v g : Γ)
    (h : ∀ i, PingPong (e i)) : productCount u e v g ^ 2 ≤ (4 * Fintype.card ι) ^ k := by
  have h1 : ((productCount u e v g ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ (4 * Fintype.card ι) ^ k :=
    (le_tsum (fun w ↦ (((productCount u e v w : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞)) g).trans
      (energy_productCount_le u e v h)
  exact_mod_cast h1

/-! ### Eight words in a free group -/

section FreeGroup

open FreeGroup

/-- A letter is added to the word or cancels its first letter. -/
theorem toWord_letter_mul (l : Bool × Bool) (g : FreeGroup Bool) :
    (mk [l] * g).toWord = l :: g.toWord ∨ g.toWord = (l.1, !l.2) :: (mk [l] * g).toWord := by
  rw [toWord_mk_mul_eq l.1 l.2 g]
  split_ifs with h
  · exact .inr (List.cons_head?_tail h).symm
  · exact .inl rfl

theorem toWord_letter_mul_of_ne {l m : Bool × Bool} {L : List (Bool × Bool)} {g : FreeGroup Bool}
    (hg : g.toWord = m :: L) (h : l.1 ≠ m.1) : (mk [l] * g).toWord = l :: m :: L := by
  rcases toWord_letter_mul l g with h' | h'
  · rw [h', hg]
  · rw [hg] at h'
    simp only [List.cons.injEq] at h'
    exact absurd (by rw [h'.1]) h

/-- The word `x^{b₁} y^{b₂} x^{b₃} y^{b₁} x^{b₂} y^{b₃}`, with `x = of false`, `y = of true` and the
exponent `1` for `true`. -/
def eightWord (b : Bool × Bool × Bool) : FreeGroup Bool :=
  mk [(false, b.1)] * (mk [(true, b.2.1)] * (mk [(false, b.2.2)] *
    (mk [(true, b.1)] * (mk [(false, b.2.1)] * mk [(true, b.2.2)]))))

/-- **The eight words play ping-pong**: unless the three last letters all cancel, the three first
ones stay. -/
theorem pingPong_eightWord : PingPong eightWord := by
  refine ⟨fun b ↦ {g | ∃ L, g.toWord = (false, b.1) :: (true, b.2.1) :: (false, b.2.2) :: L},
    fun b ↦ {g | ∃ L, g.toWord = (true, !b.2.2) :: (false, !b.2.1) :: (true, !b.1) :: L},
    ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ g ⟨L, h⟩ ⟨L', h'⟩
    rw [h] at h'
    simp_all
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ g ⟨L, h⟩ ⟨L', h'⟩
    rw [h] at h'
    simp_all
  · rintro ⟨a, b, c⟩ g hg
    simp only [eightWord, mul_assoc]
    -- it is enough that the fourth letter stays
    suffices H : ∃ L, (mk [(true, a)] * (mk [(false, b)] * (mk [(true, c)] * g))).toWord =
        (true, a) :: L by
      obtain ⟨L, hL⟩ := H
      have h1 := toWord_letter_mul_of_ne (l := (false, c)) hL (by simp)
      have h2 := toWord_letter_mul_of_ne (l := (true, b)) h1 (by simp)
      have h3 := toWord_letter_mul_of_ne (l := (false, a)) h2 (by simp)
      exact ⟨_, h3⟩
    rcases toWord_letter_mul (true, c) g with h1 | h1
    · have h2 := toWord_letter_mul_of_ne (l := (false, b)) h1 (by simp)
      exact ⟨_, toWord_letter_mul_of_ne (l := (true, a)) h2 (by simp)⟩
    rcases toWord_letter_mul (false, b) (mk [(true, c)] * g) with h2 | h2
    · exact ⟨_, toWord_letter_mul_of_ne (l := (true, a)) h2 (by simp)⟩
    rcases toWord_letter_mul (true, a) (mk [(false, b)] * (mk [(true, c)] * g)) with h3 | h3
    · exact ⟨_, h3⟩
    · rw [h2, h3] at h1
      exact absurd ⟨_, h1⟩ hg

theorem toWord_letter_mul_of_not_inv {l m : Bool × Bool} {L : List (Bool × Bool)}
    {g : FreeGroup Bool} (hg : g.toWord = m :: L) (h : m ≠ (l.1, !l.2)) :
    (mk [l] * g).toWord = l :: m :: L := by
  rcases toWord_letter_mul l g with h' | h'
  · rw [h', hg]
  · rw [hg] at h'
    exact absurd (List.head_eq_of_cons_eq h') h

/-- The word `w w` for a word `w` of three letters, without inverses. -/
def positiveWord (b : Bool × Bool × Bool) : FreeGroup Bool :=
  of b.1 * (of b.2.1 * (of b.2.2 * (of b.1 * (of b.2.1 * of b.2.2))))

theorem positiveWord_injective : Function.Injective positiveWord := by
  have h : ∀ b b' : Bool × Bool × Bool,
      (positiveWord b).toWord = (positiveWord b').toWord → b = b' := by decide
  exact fun b b' e ↦ h b b' (congrArg toWord e)

/-- **The eight words without inverses play ping-pong**, for the same reason as the words with
signs. -/
theorem pingPong_positiveWord : PingPong positiveWord := by
  refine ⟨fun b ↦ {g | ∃ L, g.toWord = (b.1, true) :: (b.2.1, true) :: (b.2.2, true) :: L},
    fun b ↦ {g | ∃ L, g.toWord = (b.2.2, false) :: (b.2.1, false) :: (b.1, false) :: L},
    ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ g ⟨L, h⟩ ⟨L', h'⟩
    rw [h] at h'
    simp_all
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ g ⟨L, h⟩ ⟨L', h'⟩
    rw [h] at h'
    simp_all
  · rintro ⟨a, b, c⟩ g hg
    have ho (x : Bool) : of x = mk [(x, true)] := rfl
    simp only [positiveWord, mul_assoc, ho]
    suffices H : ∃ L, (mk [(a, true)] * (mk [(b, true)] * (mk [(c, true)] * g))).toWord =
        (a, true) :: L by
      obtain ⟨L, hL⟩ := H
      have h1 := toWord_letter_mul_of_not_inv (l := (c, true)) hL (by simp)
      have h2 := toWord_letter_mul_of_not_inv (l := (b, true)) h1 (by simp)
      have h3 := toWord_letter_mul_of_not_inv (l := (a, true)) h2 (by simp)
      exact ⟨_, h3⟩
    rcases toWord_letter_mul (c, true) g with h1 | h1
    · have h2 := toWord_letter_mul_of_not_inv (l := (b, true)) h1 (by simp)
      exact ⟨_, toWord_letter_mul_of_not_inv (l := (a, true)) h2 (by simp)⟩
    rcases toWord_letter_mul (b, true) (mk [(c, true)] * g) with h2 | h2
    · exact ⟨_, toWord_letter_mul_of_not_inv (l := (a, true)) h2 (by simp)⟩
    rcases toWord_letter_mul (a, true) (mk [(b, true)] * (mk [(c, true)] * g)) with h3 | h3
    · exact ⟨_, h3⟩
    · rw [h2, h3] at h1
      exact absurd ⟨_, h1⟩ hg

end FreeGroup

end LGT
