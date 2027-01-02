/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LongChessboard
import LGTLean.Examples.MatterPhases

/-!
# Confinement or the Higgs regime: the other cells are improbable

The closed histories of the links and matter variables on the `L × L` torus, `L = 2 ℓ`, with any
even number `2 m` of slabs of `r` steps, for a finite group `G` with `q = t ^ 1024` elements. Let
`ok` be a set of regimes: confinement (`false`), the Higgs regime (`true`), or both. A cell is *off*
(`LGT.MatterCells.IsOff`) if it is in none of them. So the cells with topological order are always
off. For one slab let `α` and `γ` be the couplings of the links and vertices, `β` that of the flat
plaquettes and `η` that of the aligned links.

* `LGT.MatterCells.share_twoKind_le`, `LGT.MatterCells.share_higgs_le`,
  `LGT.MatterCells.share_confinement_le`: the energy inequality of one plaquette if both regimes are
  allowed, or only one of them. A plaquette that is off costs the factor `w`, if the weights of the
  other phases in one step are smaller by the factor `w` or `w⁴`.
* `LGT.MatterCells.isReflective_off`: reflection positivity.
* `LGT.MatterCells.sum_off_le`: **if the energy inequality holds, then the histories in which all
  cells of a set `A` are off have at most the part `(18/t) ^ #A` of the total weight**, with at
  least 3120 slabs. There is no condition on `L`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard

/-- **The kinds of cells for a set of regimes**, by the variables that do not change: none for
confinement (`false`), and all variables for the Higgs regime (`true`). `ok` are the regimes that
are allowed. -/
def RegimeKind (ok : Bool → Prop) {L : ℕ} (p : ZMod L × ZMod L) (O : Finset (Var L)) : Prop :=
  ∃ κ, ok κ ∧ O = bif κ then var p else ∅

variable {ok : Bool → Prop}

theorem RegimeKind.subset {L : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)}
    (h : RegimeKind ok p O) : O ⊆ var p := by
  obtain ⟨κ, -, rfl⟩ := h
  cases κ
  exacts [empty_subset _, subset_rfl]

/-- Both regimes are allowed. -/
theorem regimeKind_true {L : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)} :
    RegimeKind (fun _ ↦ True) p O ↔ O = ∅ ∨ O = var p :=
  ⟨fun ⟨κ, _, h⟩ ↦ by cases κ; exacts [.inl h, .inr h],
    fun h ↦ h.elim (fun h ↦ ⟨false, trivial, h⟩) fun h ↦ ⟨true, trivial, h⟩⟩

/-- One regime is allowed. -/
theorem regimeKind_eq {κ : Bool} {L : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)} :
    RegimeKind (fun κ' ↦ κ' = κ) p O ↔ O = bif κ then var p else ∅ :=
  ⟨fun ⟨_, h1, h⟩ ↦ h1 ▸ h, fun h ↦ ⟨κ, rfl, h⟩⟩

/-! ### The energy inequality -/

section Energy

variable {G : Type*} [Group G] {L : ℕ} [NeZero L] {β η A B Λ w : ℝ}

/-- **The energy inequality of one plaquette**, if both regimes are allowed. -/
theorem share_twoKind_le (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B) (h1 : β * B ≤ Λ)
    (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β) (hwB : w ^ 4 ≤ B)
    (h4 : β * w ≤ A ^ 2) {S : Finset (Var L)} {U : Var L → G} (hS : ∀ c, Sat c U → bd c ⊆ S)
    (p : ZMod L × ZMod L) : share (RegimeKind fun _ ↦ True) β η A B w S U p ≤ Λ ^ 4 := by
  classical
  have key := share_le hβ hη hA hB h1 h2 h3 hw hwβ hwB hS p
  by_cases hc : LinkHistory.IsCostly bd Sat var con Kind p S U
  · refine le_trans (le_of_eq ?_) key
    have h5 : LinkHistory.IsCostly bd Sat var con (RegimeKind fun _ ↦ True) p S U :=
      hc.imp_left fun h h' ↦ h ((regimeKind_true.1 h').imp id .inr)
    unfold share
    rw [ite_eq_left hc, ite_eq_left h5]
  by_cases h5 : LinkHistory.IsCostly bd Sat var con (RegimeKind fun _ ↦ True) p S U
  swap
  · refine le_trans (le_of_eq ?_) key
    unfold share
    rw [ite_eq_right hc, ite_eq_right h5]
  -- topological order
  unfold LinkHistory.IsCostly at hc h5
  push Not at hc
  obtain ⟨h6, h7⟩ := hc
  have h8 : var p ∩ S = links p := by
    rcases h5 with h5 | ⟨c, hc, h5, h5'⟩
    · rcases h6 with h6 | h6 | h6
      exacts [(h5 (regimeKind_true.2 (.inl h6))).elim, h6,
        (h5 (regimeKind_true.2 (.inr h6))).elim]
    · exact (h5' (h7 c hc h5)).elim
  have hl : ∀ e ∈ plaquetteLinks p, (.inl e : Var L) ∈ S := fun e he ↦
    (mem_inter.1 (h8.symm ▸ inl_mem_links.2 he)).2
  have hv : ∀ v ∈ corners p, (.inr v : Var L) ∉ S := fun v hv h ↦
    inr_notMem_links (h8 ▸ mem_inter.2 ⟨inr_mem_var.2 hv, h⟩)
  have ha : ∀ e ∈ plaquetteLinks p, ¬ Aligned e U := fun e he h ↦
    hv _ (ends_mem_corners he).1 (hS (.inr e) h (by simp [bd]))
  have e1 := hl (p, false) (by simp [plaquetteLinks])
  have e2 := hl ((p.1 + 1, p.2), true) (by simp [plaquetteLinks])
  have e3 := hl ((p.1, p.2 + 1), false) (by simp [plaquetteLinks])
  have e4 := hl (p, true) (by simp [plaquetteLinks])
  have v1 := hv p (by simp [corners])
  have v2 := hv (p.1 + 1, p.2) (by simp [corners])
  have v3 := hv (p.1 + 1, p.2 + 1) (by simp [corners])
  have v4 := hv (p.1, p.2 + 1) (by simp [corners])
  have a1 := ha (p, false) (by simp [plaquetteLinks])
  have a2 := ha ((p.1 + 1, p.2), true) (by simp [plaquetteLinks])
  have a3 := ha ((p.1, p.2 + 1), false) (by simp [plaquetteLinks])
  have a4 := ha (p, true) (by simp [plaquetteLinks])
  have hβ0 : 0 < β := by linarith
  have hw0 : 0 < w := by linarith
  have hB0 : 0 < B := by linarith
  have h9 : (if Flat p (fun e ↦ U (.inl e)) then β else 1) ≤ β := by split_ifs <;> linarith
  have h10 : 0 ≤ if Flat p (fun e ↦ U (.inl e)) then β else 1 := by split_ifs <;> positivity
  have h11 : (if LinkHistory.IsCostly bd Sat var con (RegimeKind fun _ ↦ True) p S U
      then w ^ 4 else 1) ≤ w ^ 4 := by
    have := one_le_pow₀ hw (n := 4)
    split_ifs <;> linarith
  have h12 : β * w * B ≤ Λ := (mul_le_mul_of_nonneg_right h4 hB0.le).trans h2
  unfold share
  simp only [e1, e2, e3, e4, v1, v2, v3, v4, a1, a2, a3, a4, ite_true, ite_false, mul_one]
  calc _ ≤ β ^ 4 * (B * B * B * B) * w ^ 4 := by gcongr
    _ = (β * w * B) ^ 4 := by ring
    _ ≤ Λ ^ 4 := pow_le_pow_left₀ (by positivity) h12 4

/-- The gain from four factors, if one of the conditions does not hold. -/
theorem le_prod_four (P₁ P₂ P₃ P₄ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    [Decidable P₄] {z : ℝ} (hz : 1 ≤ z) :
    (if P₁ ∧ P₂ ∧ P₃ ∧ P₄ then 1 else z) ≤ (if P₁ then 1 else z) * (if P₂ then 1 else z) *
      (if P₃ then 1 else z) * (if P₄ then 1 else z) := by
  have h2 : 1 ≤ z * z := one_le_mul_of_one_le_of_one_le hz hz
  have h3 : 1 ≤ z * z * z := one_le_mul_of_one_le_of_one_le h2 hz
  by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> by_cases h₃ : P₃ <;> by_cases h₄ : P₄ <;>
    simp only [h₁, h₂, h₃, h₄, and_true, and_false, ite_true, ite_false, one_mul, mul_one] <;>
    nlinarith

theorem mul_le_gain {X a₁ a₂ a₃ a₄ y₁ y₂ y₃ y₄ c c' : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a₁ * a₂ * a₃ * a₄)
    (h : c ≤ y₁ * y₂ * y₃ * y₄ * c') : X * (a₁ * a₂ * a₃ * a₄) * c ≤
      X * (a₁ * y₁ * (a₂ * y₂) * (a₃ * y₃) * (a₄ * y₄)) * c' :=
  (mul_le_mul_of_nonneg_left h (mul_nonneg hX ha)).trans_eq (by ring)

/-- **The energy inequality if only the Higgs regime is allowed.** -/
theorem share_higgs_le (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : β * (B * w ^ 4) ≤ Λ) (h2 : A ^ 2 * (B * w ^ 4) ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w)
    (hwβ : w ^ 4 ≤ β) {S : Finset (Var L)} {U : Var L → G} (hS : ∀ c, Sat c U → bd c ⊆ S)
    (p : ZMod L × ZMod L) : share (RegimeKind fun κ ↦ κ = true) β η A B w S U p ≤ Λ ^ 4 := by
  classical
  have hz : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hB0 : 0 < B := by linarith
  have hw0 : 0 < w := by linarith
  have key := share_le hβ hη hA (one_le_mul_of_one_le_of_one_le hB hz) h1 h2 h3 hw hwβ
    (le_mul_of_one_le_left (by positivity) hB) hS p
  refine le_trans ?_ key
  unfold share
  have e : ∀ (P : Prop) [Decidable P], (if P then 1 else B * w ^ 4) =
      (if P then 1 else B) * if P then 1 else w ^ 4 := fun P _ ↦ by split_ifs <;> simp
  have h5 := le_prod_four ((.inr p : Var L) ∈ S) ((.inr (p.1 + 1, p.2) : Var L) ∈ S)
    ((.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S) ((.inr (p.1, p.2 + 1) : Var L) ∈ S) hz
  have h6 : (if LinkHistory.IsCostly bd Sat var con (RegimeKind fun κ ↦ κ = true) p S U then
      w ^ 4 else 1) ≤ (if (.inr p : Var L) ∈ S ∧ (.inr (p.1 + 1, p.2) : Var L) ∈ S ∧
        (.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S ∧ (.inr (p.1, p.2 + 1) : Var L) ∈ S then 1
          else w ^ 4) * if LinkHistory.IsCostly bd Sat var con Kind p S U then w ^ 4 else 1 := by
    have h7 : 1 ≤ if LinkHistory.IsCostly bd Sat var con Kind p S U then w ^ 4 else 1 := by
      split_ifs <;> linarith
    by_cases hv : (.inr p : Var L) ∈ S ∧ (.inr (p.1 + 1, p.2) : Var L) ∈ S ∧
        (.inr (p.1 + 1, p.2 + 1) : Var L) ∈ S ∧ (.inr (p.1, p.2 + 1) : Var L) ∈ S
    · rw [ite_eq_left hv, one_mul]
      by_cases hc : LinkHistory.IsCostly bd Sat var con Kind p S U
      · rw [ite_eq_left hc]
        split_ifs <;> linarith
      · rw [ite_eq_right hc, ite_eq_right]
        unfold LinkHistory.IsCostly at hc ⊢
        push Not at hc ⊢
        refine ⟨regimeKind_eq.2 ?_, hc.2⟩
        have hp : (.inr p : Var L) ∈ var p ∩ S :=
          mem_inter.2 ⟨inr_mem_var.2 (by simp [corners]), hv.1⟩
        rcases hc.1 with h8 | h8 | h8
        · rw [h8] at hp
          exact (notMem_empty _ hp).elim
        · rw [h8] at hp
          exact (inr_notMem_links hp).elim
        · exact h8
    · rw [ite_eq_right hv]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h7)
      split_ifs <;> linarith
  simp only [e]
  have h0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then 1 else B := fun P _ ↦ by
    split_ifs <;> positivity
  have hz0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then w ^ 4 else 1 := fun P _ ↦ by
    split_ifs <;> positivity
  refine mul_le_gain ?_ (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _)) (h0 _))
    (h6.trans (mul_le_mul_of_nonneg_right h5 (hz0 _)))
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity

/-- **The energy inequality if only confinement is allowed.** -/
theorem share_confinement_le (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : β * w ^ 4 ≤ A ^ 2) (h2 : A ^ 2 * B ≤ Λ) (h3 : β * w ^ 4 * η ^ 2 ≤ Λ) (hw : 1 ≤ w)
    (hwB : w ^ 4 ≤ B) {S : Finset (Var L)} {U : Var L → G} (hS : ∀ c, Sat c U → bd c ⊆ S)
    (p : ZMod L × ZMod L) : share (RegimeKind fun κ ↦ κ = false) β η A B w S U p ≤ Λ ^ 4 := by
  classical
  have hz : 1 ≤ w ^ 4 := one_le_pow₀ hw
  have hB0 : 0 < B := by linarith
  have hβ0 : 0 < β := by linarith
  have key := share_le (one_le_mul_of_one_le_of_one_le hβ hz) hη hA hB
    ((mul_le_mul_of_nonneg_right h1 hB0.le).trans h2) h2 h3 hw
      (le_mul_of_one_le_left (by positivity) hβ) hwB hS p
  refine le_trans ?_ key
  have h4 : (if Flat p (fun e ↦ U (.inl e)) then β else 1) ^ 4 *
      (if LinkHistory.IsCostly bd Sat var con (RegimeKind fun κ ↦ κ = false) p S U then
        w ^ 4 else 1) ≤ (if Flat p (fun e ↦ U (.inl e)) then β * w ^ 4 else 1) ^ 4 *
          if LinkHistory.IsCostly bd Sat var con Kind p S U then w ^ 4 else 1 := by
    have h5 : 1 ≤ if LinkHistory.IsCostly bd Sat var con Kind p S U then w ^ 4 else 1 := by
      split_ifs <;> linarith
    by_cases hf : Flat p fun e ↦ U (.inl e)
    · rw [ite_eq_left hf, ite_eq_left hf, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h5)
      have h6 : w ^ 4 ≤ (w ^ 4) ^ 4 := le_self_pow₀ hz (by norm_num)
      split_ifs <;> linarith
    · rw [ite_eq_right hf, ite_eq_right hf]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      by_cases hc : LinkHistory.IsCostly bd Sat var con Kind p S U
      · rw [ite_eq_left hc]
        split_ifs <;> linarith
      · rw [ite_eq_right hc, ite_eq_right]
        unfold LinkHistory.IsCostly at hc ⊢
        push Not at hc ⊢
        refine ⟨regimeKind_eq.2 ?_, hc.2⟩
        -- a plaquette with fixed links is flat
        have h6 : links p ⊆ S → False := fun h7 ↦
          hf (hc.2 (.inl p) (mem_insert_self _ _) h7)
        rcases hc.1 with h8 | h8 | h8
        · exact h8
        · exact (h6 (inter_eq_left.1 (subset_antisymm inter_subset_left
            fun x hx ↦ mem_inter.2 ⟨hx, (mem_inter.1 (h8.symm ▸ hx : x ∈ var p ∩ S)).2⟩))).elim
        · exact (h6 (subset_union_left.trans (inter_eq_left.1 h8))).elim
  unfold share
  have hX : ∀ a b c d e : ℝ, a * b * c * d * e = a * e * (b * c * d) := fun a b c d e ↦ by ring
  refine (hX _ _ _ _ _).le.trans (le_trans (mul_le_mul_of_nonneg_right h4 ?_) (hX _ _ _ _ _).ge)
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity

end Energy

/-! ### Reflections -/

section Cells

variable {G : Type*} [Group G] {L : ℕ}

/-- **The cell is off**: it is in none of the allowed regimes. -/
def IsOff (ok : Bool → Prop) (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) : Prop :=
  ∀ O, RegimeKind ok p O → ¬ LinkHistory.IsGoodCell bd Sat var con s p O 0 r

theorem isOff_congr {r : ℕ} {p : ZMod L × ZMod L} {s s' : ℕ → Var L → G}
    (H : ∀ j ≤ r, ∀ x ∈ var p, s j x = s' j x) : IsOff ok r p s ↔ IsOff ok r p s' :=
  forall_congr' fun _ ↦ forall_congr' fun hO ↦ not_congr (isGoodCell_congr hO.subset H)

theorem isOff_reverse (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) :
    IsOff ok r p (fun j ↦ s (r - j)) ↔ IsOff ok r p s := by
  refine forall_congr' fun O ↦ forall_congr' fun hO ↦ not_congr ⟨fun h ↦ ?_, isGoodCell_reverse⟩
  refine (isGoodCell_congr hO.subset fun j hj x _ ↦ ?_).1 (isGoodCell_reverse h)
  rw [Nat.sub_sub_self hj]

open scoped Classical in
/-- **The factor of a cell.** For the symbol `true` the cell has to be off. -/
def offFactor [DecidableEq G] (ok : Bool → Prop) (r : ℕ) (x y b n : ℝ)
    (p : ZMod L × ZMod L) (v : Bool) (s : ℕ → Var L → G) : ℝ :=
  (if v = true → IsOff ok r p s then 1 else 0) * cellFactor r x y b n p false s

theorem isOff_refl_of [DecidableEq G] {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
    {κ ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}
    (H : IsLatticeReflection θ κ ρ τ) {r : ℕ} {p : ZMod L × ZMod L} {s : ℕ → Var L → G}
    (h : IsOff ok r (ρ p) fun j ↦ refl θ κ τ (s j)) : IsOff ok r p s := by
  rintro O ⟨κ', hκ, rfl⟩ hg
  cases κ' with
  | false => exact h ∅ ⟨false, hκ, rfl⟩ (isGoodCell_refl H (by simp) hg)
  | true =>
    refine h (var (ρ p)) ⟨true, hκ, rfl⟩
      (isGoodCell_refl H (fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩) hg)
    · have := varMap_mem_var H hx
      rwa [H.space.plaq] at this
    · have := varMap_mem_var H hx
      rwa [varMap_varMap H] at this

theorem isOff_refl [DecidableEq G] {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
    {κ ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}
    (H : IsLatticeReflection θ κ ρ τ) (hτ : ∀ e a, τ e (τ e a) = a) {r : ℕ}
    {p : ZMod L × ZMod L} {s : ℕ → Var L → G} :
    IsOff ok r (ρ p) (fun j ↦ refl θ κ τ (s j)) ↔ IsOff ok r p s := by
  refine ⟨isOff_refl_of H, fun h ↦ isOff_refl_of H ?_⟩
  have h1 : (fun j ↦ refl θ κ τ (refl θ κ τ (s j))) = s := by
    funext j x
    simp only [refl]
    rw [valMap_valMap H hτ, varMap_varMap H]
  rw [h1, H.space.plaq]
  exact h

end Cells

section Torus

variable {G : Type*} [Group G] [DecidableEq G] {ℓ m r : ℕ} [NeZero ℓ]

/-- **The factors are reflection positive.** -/
theorem isReflective_off (r : ℕ) (x y : ℝ) {b n : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n) :
    IsReflective (ℓ := ℓ) (X := G) r var (offFactor (G := G) ok r x y b n) := by
  classical
  have H := isReflective (G := G) (ℓ := ℓ) r x y hb hn
  refine isReflective_of (fun p v s ↦ mul_nonneg (by split_ifs <;> norm_num) (H.nonneg _ _ _))
    (fun p v s s' h ↦ ?_) (fun p v s ↦ ?_) fun H' hτ p v s ↦ ?_
  · unfold offFactor
    rw [H.congr p false s s' h]
    simp only [isOff_congr h]
  · unfold offFactor
    rw [H.reverse p false s]
    simp only [isOff_reverse r p s]
  · unfold offFactor
    rw [cellFactor_refl H' hτ]
    simp only [isOff_refl H' hτ]

variable [Fintype G] [NeZero m] [NeZero r]

open scoped Classical in
/-- **The sum over the closed histories with cells that are off.** -/
theorem longTotal_off {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b n : ℝ) (f : LongCell ℓ m → Bool) :
    longTotal r (offFactor (G := G) ok r x y b n) f = ∑ g : LongHist G ℓ m r,
      if ∀ c, f c = true → IsOff ok r c.1 (slab g c.2) then circleWeight x y b n g else 0 := by
  rw [longTotal_eq]
  refine sum_congr rfl fun g _ ↦ ?_
  have h1 : ∏ c : LongCell ℓ m, cellFactor r x y b n c.1 false (slab g c.2) =
      circleWeight x y b n g := by
    rw [← prod_stepFactor hx hy, ← prod_slab, Fintype.prod_prod_type, prod_comm]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [prod_comm]
    refine prod_congr rfl fun p _ ↦ ?_
    unfold cellFactor
    rw [ite_eq_left (by simp), one_mul]
    refine prod_congr rfl fun j _ ↦ ?_
    have h2 : slab g k (j + 1) = conf g (slabStart m r k + (j : ℕ) + 1) := funext fun e ↦ by
      simp only [slab, conf]
      push_cast
      rw [add_assoc]
    rw [h2]
    rfl
  unfold offFactor
  rw [prod_mul_distrib, h1, prod_boole]
  simp only [mem_univ, true_imp_iff]
  split_ifs <;> simp

open scoped Classical in
/-- **Cells that are off are improbable**, independently in different cells. -/
theorem sum_off_le {t α β γ η M : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hα : 8 * Real.log (Fintype.card G) ≤ α) (hαM : α ≤ M)
    (hγ : 8 * Real.log (Fintype.card G) ≤ γ) (hγM : γ ≤ M)
    (hβ : 4 * Real.log (Fintype.card G) ≤ β) (hη : 0 ≤ η) (hM : 51 * M ≤ t ^ 8)
    (hm : 3120 ≤ 2 * m) (hr : M ≤ r)
    (hE : HasEnergy G ℓ (RegimeKind ok) α β γ η r)
    (A : Finset (LongCell ℓ m)) :
    ∑ g : LongHist G ℓ m r, (if ∀ c ∈ A, IsOff ok r c.1 (slab g c.2) then
      circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g else 0) ≤
      (∑ g : LongHist G ℓ m r, circleWeight (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
        (Real.exp (β / (2 * r))) (Real.exp (η / (4 * r))) g) * (18 / t) ^ #A := by
  have hlq : 0 ≤ Real.log (Fintype.card G) := Real.log_natCast_nonneg _
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hx : 0 ≤ α / (r * Fintype.card G) := by positivity
  have hy : 0 ≤ γ / (r * Fintype.card G) := by positivity
  have h1 := sum_badEverywhere_le_pow (ℓ := ℓ) (m := m) (r := r) ht hq hα hαM hγ hγM hβ hη hM hm hr
    hE
  have h2 := longTotal_le_pow_mul (ℓ := ℓ) (m := m)
    (isReflective_off (G := G) (ok := ok) r (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
      (Real.exp_pos (β / (2 * r))).le (Real.exp_pos (η / (4 * r))).le) (v := 18 / t)
      (by positivity) (by
        rw [longTotal_off hx hy, longTotal_off hx hy]
        have h3 : Fintype.card (LongCell ℓ m) = (2 * ℓ) ^ 2 * (2 * m) := by
          simp only [Fintype.card_prod, ZMod.card, sq]
        rw [h3]
        simp only [Bool.false_eq_true, false_imp_iff, implies_true, ite_true, true_imp_iff]
        refine le_trans (sum_le_sum fun g _ ↦ ?_) h1
        split_ifs with h h'
        · exact le_rfl
        · exact (h' fun p n O hO _ ↦ h (p, n) O hO).elim
        · exact circleWeight_nonneg hx hy _ _ g
        · exact le_rfl) A
  rw [longTotal_off hx hy, longTotal_off hx hy] at h2
  simpa only [decide_eq_true_eq, Bool.false_eq_true, false_imp_iff, implies_true, ite_true] using h2

end Torus

end LGT.MatterCells

end
