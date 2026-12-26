/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightWindows

/-!
# The energy of the sector of charge `-1` of the staggered chain

With `F_b(x, y)` the lowest energy of the height configurations on `b` sites from `x` to `y`,
`N = 2 k + 2` and `ε = √((J/2 + m)² + w²) - (J/2 + m)`:

* `windowEnergy_add_pairGain_le` — `F_N(0, 0) + ε ≤ F_{N-2}(0, 0)`, by a trial state with a pair of
  particles on the last two sites;
* `windowEnergy_lt` — `F_N(0, 0) < F_N(0, -1)` if `m + ε/2 > 0` and
  `w² < (m + ε/2) (3J/2 + ε/2)`, by separating the last site.

Both rest on a general bound for a system that contains two others:
`LGT.WalkEnergy.System.energy_le_of_two_copies` and `LGT.WalkEnergy.System.lt_energy_of_blocks`.
The paper version is `docs/conjectures/charge_sector_ordering.md`, section 5.
-/

open Finset

noncomputable section

namespace LGT

namespace WalkEnergy

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The energy gained by a pair: `√((h/2)² + w²) - h/2`, where `h` is the cost of the pair. -/
def pairGain (h w : ℝ) : ℝ := √((h / 2) ^ 2 + w ^ 2) - h / 2

theorem pairGain_eq (h w : ℝ) : pairGain h w ^ 2 + h * pairGain h w = w ^ 2 := by
  have h1 : √((h / 2) ^ 2 + w ^ 2) ^ 2 = (h / 2) ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  rw [pairGain]
  linear_combination h1

theorem pairGain_pos (h : ℝ) {w : ℝ} (hw : 0 < w) : 0 < pairGain h w := by
  have h1 : |h / 2| < √((h / 2) ^ 2 + w ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  rw [pairGain]
  linarith [le_abs_self (h / 2)]

/-- **Upper bound by two copies.** Suppose `Z` contains two disjoint copies of `X`, the second one
with potential raised by `h`, and the hops between them join the two copies of each
configuration. Then the lowest energy of `Z` is lower than that of `X` by at least
`pairGain h w`. -/
theorem System.energy_le_of_two_copies [Nonempty α] (X : System α) (Z : System γ) {w h : ℝ}
    (hw : 0 < w) (i₀ i₁ : α → γ) (hi : Function.Injective (Sum.elim i₀ i₁))
    (h₀ : ∀ a a', Z.hop (i₀ a) (i₀ a') ↔ X.hop a a')
    (h₁ : ∀ a a', Z.hop (i₁ a) (i₁ a') ↔ X.hop a a')
    (h₀₁ : ∀ a a', Z.hop (i₀ a) (i₁ a') ↔ a = a') (hV₀ : ∀ a, Z.V (i₀ a) = X.V a)
    (hV₁ : ∀ a, Z.V (i₁ a) = X.V a + h) : Z.energy w + pairGain h w ≤ X.energy w := by
  classical
  refine le_csInf (X.energies_nonempty w) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  set r := pairGain h w with hr
  have hr2 : r ^ 2 + h * r = w ^ 2 := pairGain_eq h w
  let φ : γ → ℝ := Function.extend (Sum.elim i₀ i₁)
    (Sum.elim (fun a ↦ w * ψ a) fun a ↦ r * ψ a) 0
  have φ₀ : ∀ a, φ (i₀ a) = w * ψ a := fun a ↦ hi.extend_apply _ _ (Sum.inl a)
  have φ₁ : ∀ a, φ (i₁ a) = r * ψ a := fun a ↦ hi.extend_apply _ _ (Sum.inr a)
  have φn : ∀ c, c ∉ Set.range (Sum.elim i₀ i₁) → φ c = 0 := by
    intro c hc
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨p, hp⟩
    exact hc ⟨p, hp⟩
  have hsum : ∀ G : γ → ℝ, (∀ c, φ c = 0 → G c = 0) →
      ∑ c, G c = ∑ a, G (i₀ a) + ∑ a, G (i₁ a) := by
    intro G hG
    rw [← Fintype.sum_of_injective (Sum.elim i₀ i₁) hi (fun p ↦ G (Sum.elim i₀ i₁ p)) G
      (fun c hc ↦ hG c (φn c hc)) fun _ ↦ rfl, Fintype.sum_sum_type]
    rfl
  have hnorm : ∑ c, φ c ^ 2 = w ^ 2 + r ^ 2 := by
    rw [hsum _ fun c hc ↦ by rw [hc]; ring]
    simp only [φ₀, φ₁, mul_pow, ← mul_sum, hψ, mul_one]
  have hinner : ∀ c, ∑ c', (if Z.hop c c' then φ c * φ c' else 0) =
      ∑ a, (if Z.hop c (i₀ a) then φ c * (w * ψ a) else 0) +
        ∑ a, if Z.hop c (i₁ a) then φ c * (r * ψ a) else 0 := by
    intro c
    rw [hsum _ fun c' hc' ↦ by simp [hc']]
    simp only [φ₀, φ₁]
  have h₁₀ : ∀ a a', Z.hop (i₁ a) (i₀ a') ↔ a = a' := fun a a' ↦
    ⟨fun h ↦ ((h₀₁ _ _).mp (Z.symm _ _ h)).symm, fun h ↦ Z.symm _ _ ((h₀₁ _ _).mpr h.symm)⟩
  have hhop : ∑ c, ∑ c', (if Z.hop c c' then φ c * φ c' else 0) =
      (w ^ 2 + r ^ 2) * (∑ a, ∑ a', if X.hop a a' then ψ a * ψ a' else 0) + 2 * w * r := by
    rw [hsum _ fun c hc ↦ by simp [hc]]
    rw [sum_congr rfl fun a _ ↦ hinner (i₀ a), sum_congr rfl fun a _ ↦ hinner (i₁ a)]
    simp only [h₀, h₁, h₀₁, h₁₀, φ₀, φ₁, sum_ite_eq, mem_univ, ite_true, sum_add_distrib]
    have e1 : ∀ s : ℝ, ∑ a, ∑ a', (if X.hop a a' then s * ψ a * (s * ψ a') else 0) =
        s ^ 2 * ∑ a, ∑ a', if X.hop a a' then ψ a * ψ a' else 0 := by
      intro s
      simp only [mul_sum]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
      split_ifs <;> ring
    have e2 : ∀ s t : ℝ, ∑ a, s * ψ a * (t * ψ a) = s * t := by
      intro s t
      rw [← mul_one (s * t), ← hψ, mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [e1, e1, e2, e2]
    ring
  have hpot : ∑ c, Z.V c * φ c ^ 2 = (w ^ 2 + r ^ 2) * ∑ a, X.V a * ψ a ^ 2 + h * r ^ 2 := by
    rw [hsum _ fun c hc ↦ by rw [hc]; ring]
    have e1 : ∑ a, (X.V a + h) * (r * ψ a) ^ 2 =
        r ^ 2 * ∑ a, X.V a * ψ a ^ 2 + h * r ^ 2 * ∑ a, ψ a ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    have e2 : ∑ a, X.V a * (w * ψ a) ^ 2 = w ^ 2 * ∑ a, X.V a * ψ a ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    simp only [hV₀, hV₁, φ₀, φ₁]
    rw [e1, e2, hψ]
    ring
  have hform : Z.form w φ = (w ^ 2 + r ^ 2) * (X.form w ψ - r) := by
    rw [System.form, System.form, hhop, hpot]
    linear_combination r * hr2
  have hle := Z.energy_mul_le w φ
  rw [hnorm, hform, mul_comm] at hle
  have := le_of_mul_le_mul_left hle (by positivity)
  linarith

theorem sum_ite_le_of_unique {ι : Type*} [Fintype ι] (R : ι → Prop) [DecidablePred R]
    (h : ∀ i j, R i → R j → i = j) {c : ℝ} (hc : 0 ≤ c) : ∑ i, (if R i then c else 0) ≤ c := by
  classical
  by_cases hR : ∃ i, R i
  · obtain ⟨i, hi⟩ := hR
    rw [sum_eq_single i (fun j _ hj ↦ ite_eq_right fun h' ↦ hj (h _ _ h' hi)) (by simp),
      ite_eq_left hi]
  · push Not at hR
    simp [hR, hc]

/-- **Lower bound by blocks.** Suppose the configurations of `Z` are those of `X`, with potential
raised by `c`, and those of `Y`, with potential raised by `d`, and that a configuration of one
of them is joined by a hop to at most one of the other. If the energies of the two blocks are at
least `F + p` and `F + q` with `w² < p q`, then the lowest energy of `Z` is larger than `F`. -/
theorem System.lt_energy_of_blocks [Nonempty γ] (X : System α) (Y : System β) (Z : System γ)
    {w c d F p q : ℝ} (e : α ⊕ β ≃ γ)
    (h₀ : ∀ a a', Z.hop (e (.inl a)) (e (.inl a')) ↔ X.hop a a')
    (h₁ : ∀ b b', Z.hop (e (.inr b)) (e (.inr b')) ↔ Y.hop b b')
    (hu : ∀ a b b', Z.hop (e (.inl a)) (e (.inr b)) → Z.hop (e (.inl a)) (e (.inr b')) → b = b')
    (hu' : ∀ b a a', Z.hop (e (.inl a)) (e (.inr b)) → Z.hop (e (.inl a')) (e (.inr b)) → a = a')
    (hV₀ : ∀ a, Z.V (e (.inl a)) = X.V a + c) (hV₁ : ∀ b, Z.V (e (.inr b)) = Y.V b + d)
    (hp : F + p ≤ X.energy w + c) (hq : F + q ≤ Y.energy w + d) (hp0 : 0 < p) (hq0 : 0 < q)
    (hpq : w ^ 2 < p * q) : F < Z.energy w := by
  classical
  -- the weight in the inequality between the arithmetic and geometric means
  obtain ⟨t, ht0, htp, htq⟩ : ∃ t, 0 < t ∧ t < p ∧ w ^ 2 / t < q := by
    refine ⟨(p + w ^ 2 / q) / 2, by positivity, ?_, ?_⟩
    · have : w ^ 2 / q < p := (div_lt_iff₀ hq0).mpr hpq
      linarith
    · have h1 : w ^ 2 / q < p := (div_lt_iff₀ hq0).mpr hpq
      rw [div_lt_iff₀ (by positivity)]
      have h2 : w ^ 2 / q * q = w ^ 2 := div_mul_cancel₀ _ hq0.ne'
      nlinarith
  have hδ : 0 < min (p - t) (q - w ^ 2 / t) := lt_min (by linarith) (by linarith)
  refine lt_of_lt_of_le (lt_add_of_pos_right F hδ) (le_csInf (Z.energies_nonempty w) ?_)
  rintro _ ⟨ψ, hψ, rfl⟩
  set u : α → ℝ := fun a ↦ ψ (e (.inl a)) with hu0
  set v : β → ℝ := fun b ↦ ψ (e (.inr b)) with hv0
  have hsum : ∀ G : γ → ℝ, ∑ z, G z = ∑ a, G (e (.inl a)) + ∑ b, G (e (.inr b)) := by
    intro G
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hn : ∑ a, u a ^ 2 + ∑ b, v b ^ 2 = 1 := by rw [← hψ, hsum fun z ↦ ψ z ^ 2]
  set S := ∑ a, ∑ b, if Z.hop (e (.inl a)) (e (.inr b)) then u a * v b else 0 with hS
  have hform : Z.form w ψ = X.form w u + c * ∑ a, u a ^ 2 + (Y.form w v + d * ∑ b, v b ^ 2) -
      2 * w * S := by
    have e1 : ∑ z, Z.V z * ψ z ^ 2 = ∑ a, X.V a * u a ^ 2 + c * ∑ a, u a ^ 2 +
        (∑ b, Y.V b * v b ^ 2 + d * ∑ b, v b ^ 2) := by
      rw [hsum fun z ↦ Z.V z * ψ z ^ 2]
      simp only [hV₀, hV₁, add_mul, sum_add_distrib, mul_sum]
      rfl
    have e2 : ∑ z, ∑ z', (if Z.hop z z' then ψ z * ψ z' else 0) =
        ∑ a, ∑ a', (if X.hop a a' then u a * u a' else 0) + S +
          (S + ∑ b, ∑ b', if Y.hop b b' then v b * v b' else 0) := by
      have e3 : ∑ b, ∑ a, (if Z.hop (e (.inr b)) (e (.inl a)) then v b * u a else 0) = S := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        have h3 : Z.hop (e (.inr b)) (e (.inl a)) ↔ Z.hop (e (.inl a)) (e (.inr b)) :=
          ⟨Z.symm _ _, Z.symm _ _⟩
        by_cases h4 : Z.hop (e (.inl a)) (e (.inr b))
        · rw [ite_eq_left h4, ite_eq_left (h3.mpr h4), mul_comm]
        · rw [ite_eq_right h4, ite_eq_right (mt h3.mp h4)]
      rw [hsum fun z ↦ ∑ z', if Z.hop z z' then ψ z * ψ z' else 0]
      simp only [hsum fun z' ↦ (if Z.hop _ z' then ψ _ * ψ z' else 0), h₀, h₁, sum_add_distrib]
      rw [e3]
    rw [System.form, System.form, System.form, e1, e2]
    ring
  have hcross : 2 * w * S ≤ t * ∑ a, u a ^ 2 + w ^ 2 / t * ∑ b, v b ^ 2 := by
    have h1 : 2 * w * S ≤ ∑ a, ∑ b, ((if Z.hop (e (.inl a)) (e (.inr b)) then t * u a ^ 2 else 0) +
        if Z.hop (e (.inl a)) (e (.inr b)) then w ^ 2 / t * v b ^ 2 else 0) := by
      rw [hS, mul_sum]
      refine sum_le_sum fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_le_sum fun b _ ↦ ?_
      split_ifs
      · have h2 : t * u a ^ 2 + w ^ 2 / t * v b ^ 2 - 2 * w * (u a * v b) =
            (t * u a - w * v b) ^ 2 / t := by
          field_simp
          ring
        have h3 : 0 ≤ (t * u a - w * v b) ^ 2 / t := by positivity
        linarith
      · simp
    refine h1.trans ?_
    simp only [sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [mul_sum]
      exact sum_le_sum fun a _ ↦ sum_ite_le_of_unique _ (hu a) (by positivity)
    · rw [sum_comm, mul_sum]
      exact sum_le_sum fun b _ ↦ sum_ite_le_of_unique _ (hu' b) (by positivity)
  have hX := X.energy_mul_le w u
  have hY := Y.energy_mul_le w v
  have hA : 0 ≤ ∑ a, u a ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ ∑ b, v b ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have k1 := mul_le_mul_of_nonneg_right hp hA
  have k2 := mul_le_mul_of_nonneg_right hq hB
  have k3 := mul_le_mul_of_nonneg_right (min_le_left (p - t) (q - w ^ 2 / t)) hA
  have k4 := mul_le_mul_of_nonneg_right (min_le_right (p - t) (q - w ^ 2 / t)) hB
  rw [hform]
  have k5 : F + min (p - t) (q - w ^ 2 / t) =
      (F + min (p - t) (q - w ^ 2 / t)) * (∑ a, u a ^ 2 + ∑ b, v b ^ 2) := by rw [hn, mul_one]
  rw [k5]
  linarith

end WalkEnergy

namespace HeightSystem

open WalkEnergy

variable {k : ℕ} {J w m : ℝ}

/-- The configurations of the chain on `b` sites from `x` to `y`. -/
abbrev Win (k b : ℕ) (x y : ℤ) : Type := Conf (window k b) (endValue k x y)

theorem potential_eq_add (J m : ℝ) {b b' : ℕ} {L L' : Fin (2 * k + 3 + 1) → ℤ} (c d : ℤ)
    (i₀ : Fin (2 * k + 3)) (j₀ : Fin (2 * k + 3 + 1))
    (h : ∀ j, windowWeight k b' j * L' j ^ 2 =
      windowWeight k b j * L j ^ 2 + if j = j₀ then c else 0)
    (h' : ∑ i : Fin (2 * k + 3), |L' i.succ - L' i.castSucc| =
      ∑ i : Fin (2 * k + 3), (|L i.succ - L i.castSucc| + if i = i₀ then d else 0)) :
    potential J m (windowWeight k b') L' =
      potential J m (windowWeight k b) L + (J * c + m * d) := by
  rw [potential, potential, particles, particles, sum_congr rfl fun j _ ↦ h j, h', sum_add_distrib,
    sum_add_distrib, sum_ite_eq' univ j₀, sum_ite_eq' univ i₀]
  simp only [mem_univ, ite_true]
  push_cast
  ring

theorem Conf.eq_zero {b : ℕ} (L : Win k b 0 0) {j : Fin (2 * k + 3 + 1)} (hj : window k b j) :
    L.1 j = 0 := by
  rw [L.2.2 j hj]
  simp [endValue]

/-! ### A pair on the last two sites -/

/-- The configuration with a pair of particles on the last two sites. -/
def addPair (L : Fin (2 * k + 3 + 1) → ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  if (j : ℕ) = 2 * k + 1 then 1 else L j

/-- **(d)** `F_N(0, 0) + ε ≤ F_{N-2}(0, 0)`, where `ε = √((J/2 + m)² + w²) - (J/2 + m)`. -/
theorem windowEnergy_add_pairGain_le (hw : 0 < w) (J m : ℝ) :
    windowEnergy k (2 * k + 2) J w m 0 0 + pairGain (J + 2 * m) w ≤
      windowEnergy k (2 * k) J w m 0 0 := by
  have hz : ∀ L : Win k (2 * k) 0 0, ∀ j : Fin (2 * k + 3 + 1), 2 * k ≤ (j : ℕ) → L.1 j = 0 :=
    fun L j hj ↦ L.eq_zero (.inr hj)
  let i₀ : Win k (2 * k) 0 0 → Win k (2 * k + 2) 0 0 := fun L ↦ ⟨L.1, L.2.1, fun j hj ↦ by
    rw [L.eq_zero (hj.imp_right fun h ↦ by omega)]
    simp [endValue]⟩
  let i₁ : Win k (2 * k) 0 0 → Win k (2 * k + 2) 0 0 := fun L ↦ ⟨addPair L.1, by
    constructor
    · intro i j hij
      have h1 := L.2.1 i j hij
      simp only [addPair, lower] at h1 ⊢
      by_cases h2 : (j : ℕ) = 2 * k + 1
      · rw [ite_eq_left h2, ite_eq_right (by omega), hz L i (by omega), ite_eq_left (by omega)]
        simp
      · by_cases h3 : (i : ℕ) = 2 * k + 1
        · rw [ite_eq_right h2, ite_eq_left h3, hz L j (by omega), ite_eq_right (by omega)]
          simp
        · rw [ite_eq_right h2, ite_eq_right h3]
          exact h1
    · intro j hj
      have h1 : (j : ℕ) ≠ 2 * k + 1 := by simp only [window] at hj; omega
      rw [addPair, ite_eq_right h1, L.eq_zero (hj.imp_right fun h ↦ by omega)]
      simp [endValue]⟩
  have e₁ : ∀ L j, (i₁ L).1 j = if (j : ℕ) = 2 * k + 1 then 1 else L.1 j := fun L j ↦ rfl
  let n : Fin (2 * k + 3 + 1) := ⟨2 * k + 1, by omega⟩
  have hn : ∀ L : Win k (2 * k) 0 0, L.1 n = 0 := fun L ↦ hz L n (by simp only [n]; omega)
  have hn₁ : ∀ L, (i₁ L).1 n = 1 := fun L ↦ ite_eq_left rfl
  refine System.energy_le_of_two_copies (system J m (window k (2 * k)) (endValue k 0 0)
    (windowWeight k (2 * k))) (system J m (window k (2 * k + 2)) (endValue k 0 0)
      (windowWeight k (2 * k + 2))) hw i₀ i₁ ?_ (fun L L' ↦ Iff.rfl) ?_ ?_ ?_ ?_
  · -- injectivity
    have hinj₁ : ∀ L L', i₁ L = i₁ L' → L = L' := by
      intro L L' h
      refine Subtype.ext (funext fun j ↦ ?_)
      by_cases hj : (j : ℕ) = 2 * k + 1
      · rw [hz L j (by omega), hz L' j (by omega)]
      · have h1 := congrFun (congrArg Subtype.val h) j
        rw [e₁, e₁, ite_eq_right hj, ite_eq_right hj] at h1
        exact h1
    have hne : ∀ L L', i₀ L ≠ i₁ L' := by
      intro L L' h
      have h1 := congrFun (congrArg Subtype.val h) n
      rw [hn₁] at h1
      exact zero_ne_one ((hn L).symm.trans h1)
    rintro (L | L) (L' | L') h
    · have h1 : (i₀ L).1 = (i₀ L').1 := congrArg Subtype.val h
      exact congrArg _ (Subtype.ext h1)
    · exact absurd h (hne L L')
    · exact absurd h.symm (hne L' L)
    · exact congrArg _ (hinj₁ L L' h)
  · -- hops in the second copy
    intro L L'
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj : (j : ℕ) ≠ 2 * k + 1 := by
        intro hj
        rw [e₁, e₁, ite_eq_left hj, ite_eq_left hj] at h2
        simp at h2
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · by_cases hi' : (i : ℕ) = 2 * k + 1
        · rw [hz L i (by omega), hz L' i (by omega)]
        · have h3 := h1 i hi
          rwa [e₁, e₁, ite_eq_right hi', ite_eq_right hi'] at h3
      · rwa [e₁, e₁, ite_eq_right hj, ite_eq_right hj] at h2
    · rintro ⟨j, h1, h2⟩
      have hj : (j : ℕ) ≠ 2 * k + 1 := by
        intro hj
        rw [hz L j (by omega), hz L' j (by omega)] at h2
        simp at h2
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · rw [e₁, e₁, h1 i hi]
      · rwa [e₁, e₁, ite_eq_right hj, ite_eq_right hj]
  · -- hops between the copies
    intro L L'
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj : j = n := by
        by_contra hj
        have h3 : (i₁ L').1 n = L.1 n := h1 n fun h ↦ hj h.symm
        rw [hn₁, hn] at h3
        exact one_ne_zero h3
      refine Subtype.ext (funext fun i ↦ ?_)
      by_cases hi : i = n
      · rw [hi, hn, hn]
      · have h3 : (i₁ L').1 i = L.1 i := h1 i (hj ▸ hi)
        rw [e₁, ite_eq_right fun h ↦ hi (Fin.ext h)] at h3
        exact h3.symm
    · rintro rfl
      refine ⟨n, fun i hi ↦ ?_, ?_⟩
      · change (i₁ L).1 i = L.1 i
        rw [e₁, ite_eq_right fun h ↦ hi (Fin.ext h)]
      · change |(i₁ L).1 n - L.1 n| = 1
        rw [hn₁, hn]
        simp
  · -- the potential of the first copy
    intro L
    have h1 := potential_eq_add J m (b := 2 * k) (b' := 2 * k + 2) (L := L.1) (L' := L.1) 0 0
      0 n (fun j ↦ ?_) (by simp)
    · simp only [Int.cast_zero, mul_zero, add_zero] at h1
      exact h1
    · simp only [ite_self, add_zero, windowWeight]
      by_cases hj : 2 * k ≤ (j : ℕ)
      · rw [hz L j hj]
        simp
      · split_ifs <;> first | rfl | omega
  · -- the potential of the second copy
    intro L
    have h1 := potential_eq_add J m (b := 2 * k) (b' := 2 * k + 2) (L := L.1) (L' := (i₁ L).1) 1 2
      ⟨2 * k, by omega⟩ n (fun j ↦ ?_) ?_
    · have h2 : potential J m (windowWeight k (2 * k + 2)) (i₁ L).1 =
          potential J m (windowWeight k (2 * k)) L.1 + (J + 2 * m) := by
        rw [h1]
        push_cast
        ring
      exact h2
    · simp only [windowWeight]
      by_cases hj : j = n
      · rw [hj, hn₁, hn]
        simp only [n, ite_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · have hj' : (j : ℕ) ≠ 2 * k + 1 := fun h ↦ hj (Fin.ext h)
        rw [e₁, ite_eq_right hj', ite_eq_right hj]
        by_cases hj2 : 2 * k ≤ (j : ℕ)
        · rw [hz L j hj2]
          simp
        · split_ifs <;> first | (exfalso; omega) | simp
    · -- the two new particles are on the last two sites
      rw [Fin.sum_univ_castSucc (n := 2 * k + 2), Fin.sum_univ_castSucc (n := 2 * k + 1),
        Fin.sum_univ_castSucc (n := 2 * k + 2), Fin.sum_univ_castSucc (n := 2 * k + 1),
        Fin.sum_univ_castSucc (n := 2 * k), Fin.sum_univ_castSucc (n := 2 * k)]
      have a0 : ∀ i : Fin (2 * k), |(i₁ L).1 i.castSucc.castSucc.castSucc.succ -
          (i₁ L).1 i.castSucc.castSucc.castSucc.castSucc| =
          |L.1 i.castSucc.castSucc.castSucc.succ - L.1 i.castSucc.castSucc.castSucc.castSucc| +
            if i.castSucc.castSucc.castSucc = (⟨2 * k, by omega⟩ : Fin (2 * k + 3)) then 2
              else 0 := by
        intro i
        have hi := i.isLt
        rw [e₁, e₁, ite_eq_right (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
          ite_eq_right (by simp only [Fin.val_castSucc]; omega),
          ite_eq_right fun h ↦ by have := congrArg Fin.val h; simp at this; omega, add_zero]
      rw [sum_congr rfl fun i _ ↦ a0 i]
      have c1 : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) = 2 * k + 1 → (i₁ L).1 j = 1 := fun j hj ↦
        ite_eq_left hj
      have c2 : ∀ j : Fin (2 * k + 3 + 1), 2 * k ≤ (j : ℕ) → (j : ℕ) ≠ 2 * k + 1 →
          (i₁ L).1 j = 0 := fun j hj hj' ↦ (ite_eq_right hj').trans (hz L j hj)
      rw [c1 (Fin.last (2 * k)).castSucc.castSucc.succ (by simp),
        c2 (Fin.last (2 * k)).castSucc.castSucc.castSucc (by simp) (by simp),
        c2 (Fin.last (2 * k + 1)).castSucc.succ (by simp; omega) (by simp),
        c1 (Fin.last (2 * k + 1)).castSucc.castSucc (by simp),
        c2 (Fin.last (2 * k + 2)).succ (by simp; omega) (by simp),
        c2 (Fin.last (2 * k + 2)).castSucc (by simp) (by simp),
        hz L (Fin.last (2 * k)).castSucc.castSucc.succ (by simp),
        hz L (Fin.last (2 * k)).castSucc.castSucc.castSucc (by simp),
        hz L (Fin.last (2 * k + 1)).castSucc.succ (by simp; omega),
        hz L (Fin.last (2 * k + 1)).castSucc.castSucc (by simp),
        hz L (Fin.last (2 * k + 2)).succ (by simp; omega),
        hz L (Fin.last (2 * k + 2)).castSucc (by simp)]
      have b1 : (Fin.last (2 * k)).castSucc.castSucc = (⟨2 * k, by omega⟩ : Fin (2 * k + 3)) := rfl
      have b2 : (Fin.last (2 * k + 1)).castSucc ≠ (⟨2 * k, by omega⟩ : Fin (2 * k + 3)) :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      have b3 : Fin.last (2 * k + 2) ≠ (⟨2 * k, by omega⟩ : Fin (2 * k + 3)) :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [ite_eq_left b1, ite_eq_right b2, ite_eq_right b3]
      norm_num
      ring

/-! ### Separation of the last site -/

/-- A configuration on `N - 1` sites that ends at `0`, continued to `-1` by a particle on the last
site. -/
def addLast (L : Fin (2 * k + 3 + 1) → ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  if 2 * k + 2 ≤ (j : ℕ) then -1 else L j

theorem Conf.eq_neg_one {b : ℕ} (L : Win k b 0 (-1)) {j : Fin (2 * k + 3 + 1)} (hb : 1 ≤ b)
    (hj : b ≤ (j : ℕ)) : L.1 j = -1 := by
  rw [L.2.2 j (.inr hj)]
  exact ite_eq_right (by omega)

/-- **`F_N(0, 0) < F_N(0, -1)`** for `N ≥ 4`, if `m + ε/2 > 0` and
`w² < (m + ε/2) (3J/2 + ε/2)`, where `ε = √((J/2 + m)² + w²) - (J/2 + m)`. -/
theorem windowEnergy_lt (hk : 1 ≤ k) (hJ : 0 ≤ J) (hw : 0 < w)
    (hm : 0 < m + pairGain (J + 2 * m) w / 2)
    (h : w ^ 2 < (m + pairGain (J + 2 * m) w / 2) * (3 * J / 2 + pairGain (J + 2 * m) w / 2)) :
    windowEnergy k (2 * k + 2) J w m 0 0 < windowEnergy k (2 * k + 2) J w m 0 (-1) := by
  have hε := pairGain_pos (J + 2 * m) hw
  have hd := windowEnergy_add_pairGain_le (k := k) hw J m
  have he := windowEnergy_add_le (k := k) hJ hw.le m
  have hf := windowEnergy_add_add_le hk hJ hw.le m
  have hne : Nonempty (Win k (2 * k + 2) 0 (-1)) := nonempty_window (by omega)
  have x0 : ∀ L : Win k (2 * k + 1) 0 0, ∀ j : Fin (2 * k + 3 + 1), 2 * k + 1 ≤ (j : ℕ) →
      L.1 j = 0 := fun L j hj ↦ L.eq_zero (.inr hj)
  have y0 : ∀ L : Win k (2 * k + 1) 0 (-1), ∀ j : Fin (2 * k + 3 + 1), 2 * k + 1 ≤ (j : ℕ) →
      L.1 j = -1 := fun L j hj ↦ L.eq_neg_one (by omega) hj
  let f : Win k (2 * k + 1) 0 0 → Win k (2 * k + 2) 0 (-1) := fun L ↦ ⟨addLast L.1, by
    constructor
    · intro i j hij
      have h1 := L.2.1 i j hij
      simp only [addLast, lower] at h1 ⊢
      by_cases h2 : 2 * k + 2 ≤ (i : ℕ)
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        split_ifs <;> simp
      · by_cases h3 : 2 * k + 2 ≤ (j : ℕ)
        · rw [ite_eq_right h2, ite_eq_left h3, x0 L i (by omega), ite_eq_right (by omega)]
          simp
        · rw [ite_eq_right h2, ite_eq_right h3]
          exact h1
    · intro j hj
      simp only [addLast, endValue]
      rcases hj with hj | hj
      · rw [ite_eq_right (by omega), ite_eq_left hj, L.eq_zero (.inl hj)]
      · rw [ite_eq_left hj, ite_eq_right (by omega)]⟩
  let g : Win k (2 * k + 1) 0 (-1) → Win k (2 * k + 2) 0 (-1) := fun L ↦ ⟨L.1, L.2.1, fun j hj ↦
    L.2.2 j (hj.imp_right fun h ↦ by omega)⟩
  have ef : ∀ L j, (f L).1 j = if 2 * k + 2 ≤ (j : ℕ) then -1 else L.1 j := fun L j ↦ rfl
  let n : Fin (2 * k + 3 + 1) := ⟨2 * k + 1, by omega⟩
  have fn : ∀ L, (f L).1 n = 0 := fun L ↦ by
    rw [ef, ite_eq_right (by simp only [n]; omega), x0 L n le_rfl]
  have gn : ∀ L, (g L).1 n = -1 := fun L ↦ y0 L n le_rfl
  have hfinj : ∀ L L', f L = f L' → L = L' := by
    intro L L' h
    refine Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : 2 * k + 2 ≤ (j : ℕ)
    · rw [x0 L j (by omega), x0 L' j (by omega)]
    · have h1 := congrFun (congrArg Subtype.val h) j
      rwa [ef, ef, ite_eq_right hj, ite_eq_right hj] at h1
  have hbij : Function.Bijective (Sum.elim f g) := by
    constructor
    · rintro (L | L) (L' | L') h
      · exact congrArg _ (hfinj L L' h)
      · have h1 : (f L).1 n = (g L').1 n := congrFun (congrArg Subtype.val h) n
        rw [fn, gn] at h1
        exact absurd h1 (by norm_num)
      · have h1 : (g L).1 n = (f L').1 n := congrFun (congrArg Subtype.val h) n
        rw [fn, gn] at h1
        exact absurd h1 (by norm_num)
      · have h1 : (g L).1 = (g L').1 := congrArg Subtype.val h
        exact congrArg _ (Subtype.ext h1)
    · intro L
      have hend : ∀ j : Fin (2 * k + 3 + 1), 2 * k + 2 ≤ (j : ℕ) → L.1 j = -1 := fun j hj ↦
        L.eq_neg_one (by omega) hj
      have hstep := L.2.1 n ⟨2 * k + 2, by omega⟩ rfl
      have hodd : ¬ (2 * k + 2) % 2 = 1 := by omega
      rw [hend ⟨2 * k + 2, by omega⟩ le_rfl] at hstep
      simp only [lower, hodd, ite_false] at hstep
      have hL0 : L.1 0 = 0 := L.2.2 0 (.inl rfl)
      by_cases h0 : L.1 n = 0
      · refine ⟨.inl ⟨fun j ↦ if 2 * k + 2 ≤ (j : ℕ) then 0 else L.1 j, fun i j hij ↦ ?_,
          fun j hj ↦ ?_⟩, Subtype.ext (funext fun j ↦ ?_)⟩
        · have h1 := L.2.1 i j hij
          simp only [lower] at h1 ⊢
          by_cases h2 : 2 * k + 2 ≤ (i : ℕ)
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
            split_ifs <;> simp
          · by_cases h3 : 2 * k + 2 ≤ (j : ℕ)
            · rw [ite_eq_right h2, ite_eq_left h3,
                show i = n from Fin.ext (by simp only [n]; omega), h0, ite_eq_right (by omega)]
              simp
            · rw [ite_eq_right h2, ite_eq_right h3]
              exact h1
        · simp only [endValue, ite_self]
          by_cases h2 : 2 * k + 2 ≤ (j : ℕ)
          · rw [ite_eq_left h2]
          · rw [ite_eq_right h2]
            rcases hj with hj | hj
            · rw [show j = 0 from Fin.ext hj, hL0]
            · rw [show j = n from Fin.ext (by simp only [n]; omega), h0]
        · change (if 2 * k + 2 ≤ (j : ℕ) then -1 else
            if 2 * k + 2 ≤ (j : ℕ) then 0 else L.1 j) = L.1 j
          by_cases h2 : 2 * k + 2 ≤ (j : ℕ)
          · rw [ite_eq_left h2, hend j h2]
          · rw [ite_eq_right h2, ite_eq_right h2]
      · have h1 : L.1 n = -1 := by omega
        refine ⟨.inr ⟨L.1, L.2.1, fun j hj ↦ ?_⟩, rfl⟩
        rcases hj with hj | hj
        · exact L.2.2 j (.inl hj)
        · rw [show endValue k 0 (-1) j = -1 from ite_eq_right (by omega)]
          by_cases h2 : 2 * k + 2 ≤ (j : ℕ)
          · exact hend j h2
          · rw [show j = n from Fin.ext (by simp only [n]; omega), h1]
  -- a hop between the two blocks changes the height of the column `N - 1`
  have hcross : ∀ L L', Hop (f L).1 (g L').1 → ∀ i, i ≠ n → L'.1 i = (f L).1 i := by
    rintro L L' ⟨j, h1, -⟩ i hi
    have hj : j = n := by
      by_contra hj
      have h3 := h1 n fun h ↦ hj h.symm
      rw [fn, gn] at h3
      exact absurd h3 (by norm_num)
    exact h1 i (hj ▸ hi)
  refine System.lt_energy_of_blocks (c := m) (d := J)
    (p := m + pairGain (J + 2 * m) w / 2) (q := 3 * J / 2 + pairGain (J + 2 * m) w / 2)
    (system J m (window k (2 * k + 1)) (endValue k 0 0) (windowWeight k (2 * k + 1)))
    (system J m (window k (2 * k + 1)) (endValue k 0 (-1)) (windowWeight k (2 * k + 1)))
    (system J m (window k (2 * k + 2)) (endValue k 0 (-1)) (windowWeight k (2 * k + 2)))
    (Equiv.ofBijective _ hbij) ?_ (fun L L' ↦ Iff.rfl) ?_ ?_ ?_ ?_ ?_ ?_ hm (by positivity) h
  · -- hops in the first block
    intro L L'
    change Hop (f L).1 (f L').1 ↔ Hop L.1 L'.1
    constructor
    · rintro ⟨j, h1, h2⟩
      have hj : ¬ 2 * k + 2 ≤ (j : ℕ) := by
        intro hj
        rw [ef, ef, ite_eq_left hj, ite_eq_left hj] at h2
        simp at h2
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · by_cases hi' : 2 * k + 2 ≤ (i : ℕ)
        · rw [x0 L i (by omega), x0 L' i (by omega)]
        · have h3 := h1 i hi
          rwa [ef, ef, ite_eq_right hi', ite_eq_right hi'] at h3
      · rwa [ef, ef, ite_eq_right hj, ite_eq_right hj] at h2
    · rintro ⟨j, h1, h2⟩
      have hj : ¬ 2 * k + 2 ≤ (j : ℕ) := by
        intro hj
        rw [x0 L j (by omega), x0 L' j (by omega)] at h2
        simp at h2
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · rw [ef, ef, h1 i hi]
      · rwa [ef, ef, ite_eq_right hj, ite_eq_right hj]
  · intro L L₁ L₂ h1 h2
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i = n
    · rw [hi]
      exact (gn L₁).trans (gn L₂).symm
    · rw [hcross L L₁ h1 i hi, hcross L L₂ h2 i hi]
  · intro L L₁ L₂ h1 h2
    refine hfinj _ _ (Subtype.ext (funext fun i ↦ ?_))
    by_cases hi : i = n
    · rw [hi, fn, fn]
    · rw [← hcross L₁ L h1 i hi, ← hcross L₂ L h2 i hi]
  · -- the potential of the first block
    intro L
    have h1 := potential_eq_add J m (b := 2 * k + 1) (b' := 2 * k + 2) (L := L.1) (L' := (f L).1)
      0 1 ⟨2 * k + 1, by omega⟩ n (fun j ↦ ?_) (sum_congr rfl fun i _ ↦ ?_)
    · simp only [Int.cast_zero, mul_zero, zero_add, Int.cast_one, mul_one] at h1
      exact h1
    · simp only [ite_self, add_zero, windowWeight]
      by_cases hj : 2 * k + 1 ≤ (j : ℕ)
      · by_cases hj' : 2 * k + 2 ≤ (j : ℕ)
        · split_ifs <;> first | (exfalso; omega) | simp
        · rw [ef, ite_eq_right hj', x0 L j hj]
          simp
      · rw [ef, ite_eq_right (show ¬ 2 * k + 2 ≤ (j : ℕ) by omega)]
        split_ifs <;> first | rfl | omega
    · rw [ef, ef]
      by_cases hi : (i : ℕ) = 2 * k + 1
      · rw [ite_eq_left (by simp only [Fin.val_succ]; omega),
          ite_eq_right (by simp only [Fin.val_castSucc]; omega), ite_eq_left (Fin.ext hi),
          x0 L i.succ (by simp only [Fin.val_succ]; omega),
          x0 L i.castSucc (by simp only [Fin.val_castSucc]; omega)]
        norm_num
      · rw [ite_eq_right fun h ↦ hi (congrArg Fin.val h), add_zero]
        by_cases hi' : 2 * k + 2 ≤ (i : ℕ)
        · rw [ite_eq_left (by simp only [Fin.val_succ]; omega),
            ite_eq_left (by simp only [Fin.val_castSucc]; omega),
            x0 L i.succ (by simp only [Fin.val_succ]; omega),
            x0 L i.castSucc (by simp only [Fin.val_castSucc]; omega)]
          norm_num
        · rw [ite_eq_right (by simp only [Fin.val_succ]; omega),
            ite_eq_right (by simp only [Fin.val_castSucc]; omega)]
  · -- the potential of the second block
    intro L
    have h1 := potential_eq_add J m (b := 2 * k + 1) (b' := 2 * k + 2) (L := L.1) (L' := L.1)
      1 0 0 n (fun j ↦ ?_) (by simp)
    · simp only [Int.cast_zero, mul_zero, add_zero, Int.cast_one, mul_one] at h1
      exact h1
    · simp only [windowWeight]
      by_cases hj : j = n
      · rw [hj, y0 L n le_rfl]
        simp only [n, ite_true]
        split_ifs <;> first | (exfalso; omega) | norm_num
      · have hj' : (j : ℕ) ≠ 2 * k + 1 := fun h ↦ hj (Fin.ext h)
        rw [ite_eq_right hj, add_zero]
        split_ifs <;> first | rfl | omega
  · change windowEnergy k (2 * k + 2) J w m 0 0 + _ ≤ windowEnergy k (2 * k + 1) J w m 0 0 + m
    linarith
  · change windowEnergy k (2 * k + 2) J w m 0 0 + _ ≤ windowEnergy k (2 * k + 1) J w m 0 (-1) + J
    linarith

end HeightSystem

end LGT

end
