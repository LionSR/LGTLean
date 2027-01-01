/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringFlux

/-!
# The energies above a string of flux between two static charges

The energy of a configuration of an open chain with static charges at `x < y` is
`a Σ_e C(λ_e) + M Σ_v δ_v`, with the electric energy `a C(λ)` of the representation `λ` on a link
and the number `δ_v` of the quarks at a vertex, and an energy `J` for every idle factor that is not
in its idle state. In the reference the links between `x` and `y` carry the representation `A`.

The electric energy of a link between `x` and `y` is split into the part of `A` and that of the
other representations (`LGT.YangMills.MatterSites.stringEnergy`). So the energies tell `A` from a
representation with the same Casimir value, such as the complex conjugate of `A` for `A = N` and
`SU(N)`. The energies `C(λ)` of the other representations are written as `ℓ(λ) + (C(λ) - ℓ(λ))` with
a label `ℓ`, which can separate all representations. The first part is divided by a number `W`,
which is its weight (`LGT.YangMills.MatterSites.stringWeight`); so the energy of the reference in a
small set is small.

`LGT.YangMills.MatterSites.excess_stringEnergy_le`: **the energy above the reference is at least
half of the sum of all changes of the energies**, if a string that has lost flux comes with two
quarks and the set has at most `2 M / (3 a C(A))` links.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {ι : Type*} {d : ι → Type*} {m : Type*} {L : ℕ}

/-- The parts of the energy: three for a link, the quarks at a vertex, and the idle factors. -/
abbrev StringPart (L : ℕ) : Type := (Fin L × Option Bool) ⊕ (Fin (L + 1) ⊕ (Fin L ⊕ Fin (L + 1)))

open Classical in
/-- **The energies**: the electric energy of the representation `A` on a link of the string, divided
by `W`; the other electric energies; the masses; and the energies of the idle factors. -/
def stringEnergy (C ℓ : ι → ℝ) (δ : Fin (L + 1) → m → ℝ) (o : Σ J, d J × d J) (μ₀ : m) (A : ι)
    (x y : ℕ) (a M J W : ℝ) :
    StringPart L → (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m) → ℝ
  | .inl (e, some false), z =>
    if (x ≤ e ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A then a * C A / W else 0
  | .inl (e, some true), z => if (x ≤ e ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A then 0
      else a * (C (z (.inl e)).1.1 - ℓ (z (.inl e)).1.1)
  | .inl (e, none), z => if (x ≤ e ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A then 0
      else a * ℓ (z (.inl e)).1.1
  | .inr (.inl v), z => M * δ v (z (.inr v)).2
  | .inr (.inr (.inl e)), z => if (z (.inl e)).2 = μ₀ then 0 else J
  | .inr (.inr (.inr v)), z => if (z (.inr v)).1 = o then 0 else J

/-- The sites of the energies. -/
def stringSupport : StringPart L → Finset (Fin L ⊕ Fin (L + 1))
  | .inl (e, _) => {.inl e}
  | .inr (.inl v) => {.inr v}
  | .inr (.inr s) => {s}

/-- The weights of the energies. -/
def stringWeight (W : ℝ) : StringPart L → ℝ
  | .inl (_, some false) => W
  | _ => 1

variable {C ℓ : ι → ℝ} {δ : Fin (L + 1) → m → ℝ} {o : Σ J, d J × d J} {μ₀ : m} {A : ι} {x y : ℕ}
  {a M J W : ℝ} {X : Finset (Fin L ⊕ Fin (L + 1))}
  {z q : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}

/-- **The reference**: the representation `A` between `x` and `y`, no flux elsewhere, no quarks. -/
structure IsStringReference (δ : Fin (L + 1) → m → ℝ) (o : Σ J, d J × d J) (μ₀ : m) (A : ι)
    (x y : ℕ) (q : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m) : Prop where
  link : ∀ e : Fin L, (q (.inl e)).1.1 = refLabel A o.1 x y e
  idle : ∀ e : Fin L, (q (.inl e)).2 = μ₀
  site : ∀ v, (q (.inr v)).1 = o
  matter : ∀ v, δ v (q (.inr v)).2 = 0

/-- The reference has no electric energy apart from that of `A` on the string. -/
theorem IsStringReference.stringEnergy_link_eq_zero (hq : IsStringReference δ o μ₀ A x y q)
    (hC0 : C o.1 = 0) (hℓ0 : ℓ o.1 = 0) (e : Fin L) {t : Option Bool} (ht : t ≠ some false) :
    stringEnergy C ℓ δ o μ₀ A x y a M J W (.inl (e, t)) q = 0 := by
  by_cases hS : x ≤ (e : ℕ) ∧ (e : ℕ) < y
  · have h1 := (hq.link e).trans (refLabel_of_mem hS)
    rcases t with _ | _ | _
    exacts [ite_eq_left ⟨hS, h1⟩, (ht rfl).elim, ite_eq_left ⟨hS, h1⟩]
  · have h1 := (hq.link e).trans (refLabel_of_notMem hS)
    rcases t with _ | _ | _
    · rw [stringEnergy, ite_eq_right fun h ↦ hS h.1, h1, hℓ0, mul_zero]
    · exact (ht rfl).elim
    · rw [stringEnergy, ite_eq_right fun h ↦ hS h.1, h1, hℓ0, hC0, sub_zero, mul_zero]

/-- The energies are not negative. -/
theorem stringEnergy_nonneg (hℓ : ∀ K, 0 ≤ ℓ K) (hℓC : ∀ K, ℓ K ≤ C K) (hδ : ∀ v ν, 0 ≤ δ v ν)
    (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hJ : 0 ≤ J) (hW : 0 ≤ W) (b : StringPart L) (z) :
    0 ≤ stringEnergy C ℓ δ o μ₀ A x y a M J W b z := by
  rcases b with ⟨e, _ | _ | _⟩ | v | e | v <;> simp only [stringEnergy]
  · split_ifs
    exacts [le_rfl, mul_nonneg ha (hℓ _)]
  · split_ifs
    exacts [div_nonneg (mul_nonneg ha ((hℓ A).trans (hℓC A))) hW, le_rfl]
  · split_ifs
    exacts [le_rfl, mul_nonneg ha (sub_nonneg.2 (hℓC _))]
  · exact mul_nonneg hM (hδ _ _)
  · split_ifs
    exacts [le_rfl, hJ]
  · split_ifs
    exacts [le_rfl, hJ]

/-- An energy depends only on the representation, the number of quarks and the idle factor of its
site. -/
theorem stringEnergy_congr (c : StringPart L) {z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
    (hlink : ∀ e t, c = .inl (e, t) → (z (.inl e)).1.1 = (w (.inl e)).1.1)
    (hmatter : ∀ v, c = .inr (.inl v) → δ v (z (.inr v)).2 = δ v (w (.inr v)).2)
    (hidle : ∀ e, c = .inr (.inr (.inl e)) → (z (.inl e)).2 = (w (.inl e)).2)
    (hsite : ∀ v, c = .inr (.inr (.inr v)) → (z (.inr v)).1 = (w (.inr v)).1) :
    stringEnergy C ℓ δ o μ₀ A x y a M J W c z = stringEnergy C ℓ δ o μ₀ A x y a M J W c w := by
  rcases c with ⟨e, _ | _ | _⟩ | v | e | v
  · rw [stringEnergy, stringEnergy, hlink e _ rfl]
  · rw [stringEnergy, stringEnergy, hlink e _ rfl]
  · rw [stringEnergy, stringEnergy, hlink e _ rfl]
  · rw [stringEnergy, stringEnergy, hmatter v rfl]
  · rw [stringEnergy, stringEnergy, hidle e rfl]
  · rw [stringEnergy, stringEnergy, hsite v rfl]

theorem one_le_stringWeight (hW : 1 ≤ W) (b : StringPart L) : 1 ≤ stringWeight W b := by
  rcases b with ⟨e, _ | _ | _⟩ | v | e | v
  exacts [le_rfl, hW, le_rfl, le_rfl, le_rfl, le_rfl]

open Classical in
/-- **The energy above the reference is at least half of the sum of the changes.** Let every link of
the string in `X` that does not carry `A` come with quarks at two different vertices of `X`, and let
`3 a C(A) |links of X| ≤ 2 M`. -/
theorem excess_stringEnergy_le (hℓ : ∀ K, 0 ≤ ℓ K) (hℓC : ∀ K, ℓ K ≤ C K) (hC0 : C o.1 = 0)
    (hδ : ∀ v ν, 0 ≤ δ v ν) (ha : 0 ≤ a) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hW : 1 ≤ W)
    (hq : IsStringReference δ o μ₀ A x y q)
    (hX : 3 * (a * C A) * (Finset.univ.filter fun e : Fin L ↦ .inl e ∈ X).card ≤ 2 * M)
    (hquark : ∀ e : Fin L, .inl e ∈ X → x ≤ e → (e : ℕ) < y → (z (.inl e)).1.1 ≠ A →
      ∃ v w : Fin (L + 1), v ≠ w ∧ .inr v ∈ X ∧ .inr w ∈ X ∧ 1 ≤ δ v (z (.inr v)).2 ∧
        1 ≤ δ w (z (.inr w)).2) :
    let h := stringEnergy C ℓ δ o μ₀ A x y a M J W
    excess (stringWeight W) h stringSupport q X (energyLabel h stringSupport X z) ≤
      2 * (weightedEnergy (stringWeight W) (energyLabel h stringSupport X z) -
        weightedEnergy (stringWeight W) (energyLabel h stringSupport X q)) := by
  intro h
  have hW0 : 0 < W := one_pos.trans_le hW
  have hh := stringEnergy_nonneg (o := o) (μ₀ := μ₀) (A := A) (x := x) (y := y) hℓ hℓC hδ ha
    hM hJ hW0.le
  have hC : ∀ K, 0 ≤ C K := fun K ↦ (hℓ K).trans (hℓC K)
  have hℓ0 : ℓ o.1 = 0 := le_antisymm ((hℓC _).trans hC0.le) (hℓ _)
  let l := energyLabel h stringSupport X
  have hl : ∀ z b, 0 ≤ l z b := fun z b ↦ by
    simp only [l, energyLabel]
    split_ifs
    exacts [hh b z, le_rfl]
  -- the change of one part
  let D : StringPart L → ℝ := fun b ↦ stringWeight W b * (l z b - l q b)
  have hω : ∀ b : StringPart L, 0 ≤ stringWeight W b := fun b ↦
    zero_le_one.trans (one_le_stringWeight hW b)
  have h1 : excess (stringWeight W) h stringSupport q X (l z) = ∑ b, |D b| :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [excessAt, abs_mul]
  have h2 : weightedEnergy (stringWeight W) (l z) - weightedEnergy (stringWeight W) (l q) =
      ∑ b, D b := by
    rw [weightedEnergy, weightedEnergy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [abs_of_nonneg (hω b), abs_of_nonneg (hl z b), abs_of_nonneg (hl q b)]
    exact (mul_sub _ _ _).symm
  change excess (stringWeight W) h stringSupport q X (l z) ≤ 2 * (_ - _)
  rw [h1, h2, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  set F : StringPart L → ℝ := fun b ↦ 2 * D b - |D b| with hF
  have hFpos : ∀ b, 0 ≤ D b → F b = D b := fun b hb ↦ by
    rw [hF]; simp only; rw [abs_of_nonneg hb]; ring
  -- the links of the string that have lost their flux
  let P : Fin L → Prop := fun e ↦ .inl e ∈ X ∧ (x ≤ e ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 ≠ A
  have hDf : ∀ e, D (.inl (e, some false)) = if P e then -(a * C A) else 0 := fun e ↦ by
    simp only [D, l, energyLabel, stringWeight, stringSupport, Finset.singleton_subset_iff, h,
      stringEnergy, hq.link, P]
    by_cases hX' : .inl e ∈ X
    swap
    · simp [hX']
    by_cases hS : x ≤ (e : ℕ) ∧ (e : ℕ) < y
    swap
    · simp [hX', hS]
    rw [refLabel_of_mem hS]
    by_cases hz : (z (.inl e)).1.1 = A
    · simp [hX', hS, hz]
    · simp [hX', hS, hz]
      field_simp
  have hDt : ∀ e t, t ≠ some false → 0 ≤ D (.inl (e, t)) := fun e t ht ↦ by
    refine mul_nonneg (hω _) (sub_nonneg.2 (le_trans (le_of_eq ?_) (hl z _)))
    simp only [l, energyLabel, h]
    rw [hq.stringEnergy_link_eq_zero hC0 hℓ0 e ht, ite_self]
  have hDv : ∀ v, D (.inr (.inl v)) = if .inr v ∈ X then M * δ v (z (.inr v)).2 else 0 := fun v ↦ by
    simp only [D, l, energyLabel, stringWeight, stringSupport, Finset.singleton_subset_iff, h,
      stringEnergy, hq.matter]
    split_ifs <;> simp
  have hDv0 : ∀ v, 0 ≤ D (.inr (.inl v)) := fun v ↦ by
    rw [hDv]
    split_ifs
    exacts [mul_nonneg hM (hδ _ _), le_rfl]
  have hDs : ∀ s, 0 ≤ D (.inr (.inr s)) := fun s ↦ by
    refine mul_nonneg (hω _) (sub_nonneg.2 (le_trans (le_of_eq ?_) (hl z _)))
    rcases s with e | v
    · simp [l, energyLabel, h, stringEnergy, hq.idle]
    · simp [l, energyLabel, h, stringEnergy, hq.site]
  have hE : 0 ≤ a * C A := mul_nonneg ha (hC A)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h3 : 0 ≤ ∑ s, F (.inr (.inr s)) := Finset.sum_nonneg fun s _ ↦ by
    rw [hFpos _ (hDs s)]; exact hDs s
  have h4 : -(3 * (a * C A) * (Finset.univ.filter P).card) ≤
      ∑ e, ∑ t, F (.inl (e, t)) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h7 := hDt e none (by simp)
    have h8 := hDt e (some true) (by simp)
    rw [Fintype.sum_option, Fintype.sum_bool, hFpos _ h7, hFpos _ h8]
    refine le_trans ?_ (le_add_of_nonneg_left h7)
    refine le_trans ?_ (le_add_of_nonneg_left h8)
    rw [hF]
    simp only [hDf]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hE]
      push_cast
      linarith
    · simp
  have h5 : ∑ v, F (.inr (.inl v)) = ∑ v, D (.inr (.inl v)) :=
    Finset.sum_congr rfl fun v _ ↦ hFpos _ (hDv0 v)
  by_cases hP : ∃ e, P e
  · obtain ⟨e, he⟩ := hP
    obtain ⟨v, w, hvw, hv, hw, hv1, hw1⟩ := hquark e he.1 he.2.1.1 he.2.1.2 he.2.2
    have h6 : 2 * M ≤ ∑ v, D (.inr (.inl v)) := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {v, w})
        fun v _ _ ↦ hDv0 v)
      rw [Finset.sum_pair hvw, hDv, hDv, ite_eq_left hv, ite_eq_left hw]
      have := mul_le_mul_of_nonneg_left hv1 hM
      have := mul_le_mul_of_nonneg_left hw1 hM
      linarith
    have h7 : ((Finset.univ.filter P).card : ℝ) ≤
        (Finset.univ.filter fun e : Fin L ↦ .inl e ∈ X).card := by
      exact_mod_cast Finset.card_le_card fun e he ↦ by
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, he.2.1⟩
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 3 * (a * C A))
    rw [h5]
    linarith
  · have h6 : (Finset.univ.filter P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e _ he ↦ hP ⟨e, he⟩
    rw [h6, Nat.cast_zero, mul_zero, neg_zero] at h4
    have h7 : 0 ≤ ∑ v, F (.inr (.inl v)) := h5 ▸ Finset.sum_nonneg fun v _ ↦ hDv0 v
    linarith

/-- **The energies in `X` fix the reference in `X`.** -/
theorem eq_reference_of_energyLabel (hℓo : ∀ K, ℓ K = 0 → K = o.1) (hCA : 0 < a * C A) (ha : 0 < a)
    (hM : 0 < M) (hJ : 0 < J) (hW : 0 < W) {μ : Fin (L + 1) → m} (hδμ : ∀ v ν, δ v ν = 0 → ν = μ v)
    (hℓ0 : ℓ o.1 = 0) (hq : IsStringReference δ o μ₀ A x y q)
    (hz : energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z =
      energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q) :
    (∀ e, .inl e ∈ X → (z (.inl e)).2 = μ₀ ∧ (z (.inl e)).1.1 = refLabel A o.1 x y e) ∧
      ∀ v, .inr v ∈ X → z (.inr v) = (o, μ v) := by
  have h1 : ∀ b, stringSupport b ⊆ X → stringEnergy C ℓ δ o μ₀ A x y a M J W b z =
      stringEnergy C ℓ δ o μ₀ A x y a M J W b q := fun b hb ↦ by
    have h2 := congrFun hz b
    simpa only [energyLabel, ite_eq_left hb] using h2
  refine ⟨fun e he ↦ ⟨?_, ?_⟩, fun v hv ↦ Prod.ext ?_ (hδμ v _ ?_)⟩
  · have h2 := h1 (.inr (.inr (.inl e))) (Finset.singleton_subset_iff.2 he)
    simp only [stringEnergy, hq.idle, if_true] at h2
    by_contra h3
    rw [ite_eq_right h3] at h2
    exact hJ.ne' h2
  · by_cases hS : x ≤ (e : ℕ) ∧ (e : ℕ) < y
    · have h2 := h1 (.inl (e, some false)) (Finset.singleton_subset_iff.2 he)
      rw [refLabel_of_mem hS]
      simp only [stringEnergy] at h2
      by_contra h3
      rw [ite_eq_right fun h ↦ h3 h.2,
        ite_eq_left ⟨hS, (hq.link e).trans (refLabel_of_mem hS)⟩] at h2
      exact (div_pos hCA hW).ne h2
    · have h2 := h1 (.inl (e, none)) (Finset.singleton_subset_iff.2 he)
      simp only [stringEnergy, hq.link, refLabel_of_notMem hS] at h2 ⊢
      rw [ite_eq_right fun h ↦ hS h.1, ite_eq_right fun h ↦ hS h.1, hℓ0, mul_zero] at h2
      exact hℓo _ ((mul_eq_zero.1 h2).resolve_left ha.ne')
  · have h2 := h1 (.inr (.inr (.inr v))) (Finset.singleton_subset_iff.2 hv)
    simp only [stringEnergy, hq.site, if_true] at h2
    by_contra h3
    rw [ite_eq_right h3] at h2
    exact hJ.ne' h2
  · have h2 := h1 (.inr (.inl v)) (Finset.singleton_subset_iff.2 hv)
    simp only [stringEnergy, hq.matter, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hM.ne'

/-- **The gap**: configurations with other energies in `X` have an excess of at least `J`. -/
theorem le_excess_stringEnergy (hℓJ : ∀ K ≠ o.1, J ≤ a * ℓ K) (hℓC : ∀ K, ℓ K ≤ C K)
    (hC0 : C o.1 = 0) (hℓ0 : ℓ o.1 = 0) (ha : 0 ≤ a) (hAO : A ≠ o.1)
    (hδ : ∀ v ν, δ v ν ≠ 0 → 1 ≤ δ v ν) (hJ : 0 ≤ J) (hJM : J ≤ M) (hW : 0 < W)
    (hq : IsStringReference δ o μ₀ A x y q)
    (hz : energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z ≠
      energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q) :
    J ≤ excess (stringWeight W) (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X
      (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z) := by
  set h := stringEnergy C ℓ δ o μ₀ A x y a M J W with hh
  obtain ⟨b, hb⟩ : ∃ b, energyLabel h stringSupport X z b ≠ energyLabel h stringSupport X q b := by
    by_contra! h1
    exact hz (funext h1)
  have hbX : stringSupport b ⊆ X := by
    by_contra h1
    exact hb (by rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1])
  rw [energyLabel, energyLabel, ite_eq_left hbX, ite_eq_left hbX] at hb
  -- one part of the excess is enough
  have hone : ∀ b, stringSupport b ⊆ X → J ≤ |stringWeight W b| * |h b z - h b q| →
      J ≤ excess (stringWeight W) h stringSupport q X (energyLabel h stringSupport X z) :=
    fun b hbX h1 ↦ by
      refine le_trans (h1.trans (le_of_eq ?_))
        (Finset.single_le_sum (fun b _ ↦ excessAt_nonneg _ b) (Finset.mem_univ b))
      rw [excessAt, energyLabel, energyLabel, ite_eq_left hbX, ite_eq_left hbX]
  -- a representation other than the reference
  have hrep : ∀ e : Fin L, .inl e ∈ X → ¬((x ≤ (e : ℕ) ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A) →
      (z (.inl e)).1.1 ≠ o.1 →
      J ≤ excess (stringWeight W) h stringSupport q X (energyLabel h stringSupport X z) :=
    fun e he h1 h2 ↦ by
      refine hone (.inl (e, none)) (Finset.singleton_subset_iff.2 he) ?_
      have h3 : h (.inl (e, none)) q = 0 :=
        hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp)
      have h4 : stringWeight W (.inl (e, none) : StringPart L) = 1 := rfl
      rw [h3, h4, abs_one, one_mul, sub_zero, hh, stringEnergy, ite_eq_right h1]
      exact (hℓJ _ h2).trans (le_abs_self _)
  rcases b with ⟨e, _ | _ | _⟩ | v | e | v
  · by_cases h1 : (x ≤ (e : ℕ) ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A
    · exact (hb ((ite_eq_left h1).trans
        (hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp)).symm)).elim
    · by_cases h2 : (z (.inl e)).1.1 = o.1
      · refine (hb (Eq.trans ?_ (hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp)).symm)).elim
        rw [hh, stringEnergy, ite_eq_right h1, h2]
        simp [hℓ0, hC0]
      · exact hrep e (Finset.singleton_subset_iff.1 hbX) h1 h2
  · refine hone _ hbX ?_
    simp only [hh, stringEnergy, stringWeight] at hb ⊢
    by_cases hS : x ≤ (e : ℕ) ∧ (e : ℕ) < y
    swap
    · simp [hS] at hb
    have hqe := (hq.link e).trans (refLabel_of_mem hS)
    by_cases h1 : (z (.inl e)).1.1 = A
    · simp [h1, hqe] at hb
    rw [ite_eq_right fun h ↦ h1 h.2, ite_eq_left ⟨hS, hqe⟩, zero_sub, abs_neg, ← abs_mul,
      mul_div_cancel₀ _ hW.ne']
    exact ((hℓJ A hAO).trans (mul_le_mul_of_nonneg_left (hℓC A) ha)).trans (le_abs_self _)
  · by_cases h1 : (x ≤ (e : ℕ) ∧ (e : ℕ) < y) ∧ (z (.inl e)).1.1 = A
    · exact (hb ((ite_eq_left h1).trans
        (hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp)).symm)).elim
    · by_cases h2 : (z (.inl e)).1.1 = o.1
      · refine (hb (Eq.trans ?_ (hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp)).symm)).elim
        rw [hh, stringEnergy, ite_eq_right h1, h2]
        simp [hℓ0, hC0]
      · exact hrep e (Finset.singleton_subset_iff.1 hbX) h1 h2
  · refine hone _ hbX ?_
    simp only [hh, stringEnergy, hq.matter, stringWeight, mul_zero, sub_zero, abs_one,
      one_mul] at hb ⊢
    have h1 := hδ v (z (.inr v)).2 fun h1 ↦ hb (by rw [h1, mul_zero])
    exact hJM.trans ((le_mul_of_one_le_right (hJ.trans hJM) h1).trans (le_abs_self _))
  · refine hone _ hbX ?_
    simp only [hh, stringEnergy, hq.idle, stringWeight, if_true, sub_zero, abs_one,
      one_mul] at hb ⊢
    split_ifs at hb ⊢
    · exact (hb rfl).elim
    · exact le_abs_self _
  · refine hone _ hbX ?_
    simp only [hh, stringEnergy, hq.site, stringWeight, if_true, sub_zero, abs_one,
      one_mul] at hb ⊢
    split_ifs at hb ⊢
    · exact (hb rfl).elim
    · exact le_abs_self _

open Classical in
/-- **The energy of the reference in a set** is at most `J'` if `a C(A) |links| ≤ J' W`. -/
theorem labelEnergy_reference_le (hC0 : C o.1 = 0) (hℓ0 : ℓ o.1 = 0) (hE : 0 ≤ a * C A) (hW : 0 < W)
    (hq : IsStringReference δ o μ₀ A x y q)
    {J' : ℝ} (hX : a * C A * (Finset.univ.filter fun e : Fin L ↦ .inl e ∈ X).card ≤ J' * W) :
    labelEnergy (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q) ≤ J' := by
  have h1 : ∀ b, |energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q b| ≤
      match b with
      | .inl (e, some false) => if .inl e ∈ X then a * C A / W else 0
      | _ => 0 := fun b ↦ by
    have h2 : 0 ≤ a * C A / W := div_nonneg hE hW.le
    rcases b with ⟨e, _ | _ | _⟩ | v | e | v
    · rw [energyLabel, hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp), ite_self, abs_zero]
    · simp only [energyLabel, stringSupport, Finset.singleton_subset_iff, stringEnergy]
      split_ifs
      exacts [(abs_of_nonneg h2).le, by rw [abs_zero]; exact h2, by rw [abs_zero]]
    · rw [energyLabel, hq.stringEnergy_link_eq_zero hC0 hℓ0 e (by simp), ite_self, abs_zero]
    · simp [energyLabel, stringEnergy, hq.matter]
    · simp [energyLabel, stringEnergy, hq.idle]
    · simp [energyLabel, stringEnergy, hq.site]
  refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, Fintype.sum_bool, Finset.sum_const_zero, add_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hW,
    mul_comm (Finset.card _ : ℝ)]
  exact hX

/-- **The sum of the energies** is the electric energy plus the mass, if the idle factors are in
their idle states. -/
theorem sum_stringEnergy (hW : W ≠ 0) (hl : ∀ e, (z (.inl e)).2 = μ₀)
    (hv : ∀ v, (z (.inr v)).1 = o) :
    ∑ c, stringWeight W c * stringEnergy C ℓ δ o μ₀ A x y a M J W c z =
      ∑ e, a * C (z (.inl e)).1.1 + ∑ v, M * δ v (z (.inr v)).2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ e : Fin L, ∑ t, stringWeight W (.inl (e, t) : StringPart L) *
      stringEnergy C ℓ δ o μ₀ A x y a M J W (.inl (e, t)) z = a * C (z (.inl e)).1.1 := fun e ↦ by
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [stringEnergy, stringWeight]
    split_ifs with h
    · rw [h.2]
      field_simp
      ring
    · ring
  have h2 : ∀ e : Fin L, stringEnergy C ℓ δ o μ₀ A x y a M J W (.inr (.inr (.inl e))) z = 0 :=
    fun e ↦ ite_eq_left (hl e)
  have h3 : ∀ v, stringEnergy C ℓ δ o μ₀ A x y a M J W (.inr (.inr (.inr v))) z = 0 :=
    fun v ↦ ite_eq_left (hv v)
  simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
  refine congrArg _ (Finset.sum_congr rfl fun v _ ↦ ?_)
  rw [stringWeight, one_mul]
  · rfl
  · simp

end MatterSites

end YangMills

end LGT

end
