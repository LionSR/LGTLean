/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LongChessboard
import LGTLean.Examples.MatterPhases

/-!
# Confinement or the Higgs regime: cells with topological order count as bad

The closed histories of the links and matter variables on the `L × L` torus, `L = 2 ℓ`, with any
even number `2 m` of slabs of `r` steps, for a finite group `G` with `q = t ^ 1024` elements. A cell
is *off* (`LGT.MatterCells.IsOff`) if it is neither in the confinement nor in the Higgs regime. So
the cells with topological order are off. For one slab let `α` and `γ` be the couplings of the links
and vertices, `β` that of the flat plaquettes and `η` that of the aligned links.

* `LGT.MatterCells.share_twoKind_le`: the energy inequality of one plaquette. Topological order
  costs the factor `w`, if `β w ≤ A²` for the weights of a step; this is where the energy `2 a` of
  confinement has to be larger than the energy `b` of a flux.
* `LGT.MatterCells.isReflective_off`: reflection positivity.
* `LGT.MatterCells.sum_off_le`: **the histories in which all cells of a set `A` are off have at most
  the part `(18/t) ^ #A` of the total weight.** The conditions are those of
  `LGT.MatterCells.total_true_le_pow`, with at least 3120 slabs, and
  `exp((β + log q)/r) ≤ (1 + α/r)²`. There is no condition on `L`, and none on `η ≥ 0`.
-/

open LGT.SquareTorus (plaquetteLinks)
open Finset Function

noncomputable section

namespace LGT.MatterCells

open GroupElement HistoryCells CellChessboard

/-- **The two kinds of cells**, by the variables that do not change: none for confinement, and all
variables for the Higgs regime. -/
def TwoKind {L : ℕ} (p : ZMod L × ZMod L) (O : Finset (Var L)) : Prop := O = ∅ ∨ O = var p

theorem TwoKind.subset {L : ℕ} {p : ZMod L × ZMod L} {O : Finset (Var L)} (h : TwoKind p O) :
    O ⊆ var p := by
  rcases h with rfl | rfl
  exacts [empty_subset _, subset_rfl]

/-! ### The energy inequality -/

section Energy

variable {G : Type*} [Group G] {L : ℕ} [NeZero L] {β η A B Λ w : ℝ}

/-- **The energy inequality of one plaquette.** -/
theorem share_twoKind_le (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B) (h1 : β * B ≤ Λ)
    (h2 : A ^ 2 * B ≤ Λ) (h3 : β * η ^ 2 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β) (hwB : w ^ 4 ≤ B)
    (h4 : β * w ≤ A ^ 2) {S : Finset (Var L)} {U : Var L → G} (hS : ∀ c, Sat c U → bd c ⊆ S)
    (p : ZMod L × ZMod L) : share TwoKind β η A B w S U p ≤ Λ ^ 4 := by
  classical
  have key := share_le hβ hη hA hB h1 h2 h3 hw hwβ hwB hS p
  by_cases hc : LinkHistory.IsCostly bd Sat var con Kind p S U
  · refine le_trans (le_of_eq ?_) key
    have h5 : LinkHistory.IsCostly bd Sat var con TwoKind p S U :=
      hc.imp_left fun h h' ↦ h (h'.imp id .inr)
    unfold share
    rw [ite_eq_left hc, ite_eq_left h5]
  by_cases h5 : LinkHistory.IsCostly bd Sat var con TwoKind p S U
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
      exacts [(h5 (.inl h6)).elim, h6, (h5 (.inr h6)).elim]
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
  have h11 : (if LinkHistory.IsCostly bd Sat var con TwoKind p S U then w ^ 4 else 1) ≤ w ^ 4 := by
    have := one_le_pow₀ hw (n := 4)
    split_ifs <;> linarith
  have h12 : β * w * B ≤ Λ := (mul_le_mul_of_nonneg_right h4 hB0.le).trans h2
  unfold share
  simp only [e1, e2, e3, e4, v1, v2, v3, v4, a1, a2, a3, a4, ite_true, ite_false, mul_one]
  calc _ ≤ β ^ 4 * (B * B * B * B) * w ^ 4 := by gcongr
    _ = (β * w * B) ^ 4 := by ring
    _ ≤ Λ ^ 4 := pow_le_pow_left₀ (by positivity) h12 4

end Energy

/-! ### Reflections -/

section Cells

variable {G : Type*} [Group G] {L : ℕ}

/-- **The cell is off**: it is neither in the confinement nor in the Higgs regime. -/
def IsOff (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) : Prop :=
  ∀ O, TwoKind p O → ¬ LinkHistory.IsGoodCell bd Sat var con s p O 0 r

theorem isOff_congr {r : ℕ} {p : ZMod L × ZMod L} {s s' : ℕ → Var L → G}
    (H : ∀ j ≤ r, ∀ x ∈ var p, s j x = s' j x) : IsOff r p s ↔ IsOff r p s' :=
  forall_congr' fun _ ↦ forall_congr' fun hO ↦ not_congr (isGoodCell_congr hO.subset H)

theorem isOff_reverse (r : ℕ) (p : ZMod L × ZMod L) (s : ℕ → Var L → G) :
    IsOff r p (fun j ↦ s (r - j)) ↔ IsOff r p s := by
  refine forall_congr' fun O ↦ forall_congr' fun hO ↦ not_congr ⟨fun h ↦ ?_, isGoodCell_reverse⟩
  refine (isGoodCell_congr hO.subset fun j hj x _ ↦ ?_).1 (isGoodCell_reverse h)
  rw [Nat.sub_sub_self hj]

open scoped Classical in
/-- **The factor of a cell.** For the symbol `true` the cell has to be off. -/
def offFactor [DecidableEq G] (r : ℕ) (x y b n : ℝ) (p : ZMod L × ZMod L) (v : Bool)
    (s : ℕ → Var L → G) : ℝ :=
  (if v = true → IsOff r p s then 1 else 0) * cellFactor r x y b n p false s

theorem isOff_refl_of [DecidableEq G] {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
    {κ ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}
    (H : IsLatticeReflection θ κ ρ τ) {r : ℕ} {p : ZMod L × ZMod L} {s : ℕ → Var L → G}
    (h : IsOff r (ρ p) fun j ↦ refl θ κ τ (s j)) : IsOff r p s := by
  rintro O (rfl | rfl) hg
  · exact h ∅ (.inl rfl) (isGoodCell_refl H (by simp) hg)
  · refine h (var (ρ p)) (.inr rfl) (isGoodCell_refl H (fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩) hg)
    · have := varMap_mem_var H hx
      rwa [H.space.plaq] at this
    · have := varMap_mem_var H hx
      rwa [varMap_varMap H] at this

theorem isOff_refl [DecidableEq G] {θ : (ZMod L × ZMod L) × Bool → (ZMod L × ZMod L) × Bool}
    {κ ρ : ZMod L × ZMod L → ZMod L × ZMod L} {τ : (ZMod L × ZMod L) × Bool → G → G}
    (H : IsLatticeReflection θ κ ρ τ) (hτ : ∀ e a, τ e (τ e a) = a) {r : ℕ}
    {p : ZMod L × ZMod L} {s : ℕ → Var L → G} :
    IsOff r (ρ p) (fun j ↦ refl θ κ τ (s j)) ↔ IsOff r p s := by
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
    IsReflective (ℓ := ℓ) (X := G) r var (offFactor (G := G) r x y b n) := by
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
    longTotal r (offFactor (G := G) r x y b n) f = ∑ g : LongHist G ℓ m r,
      if ∀ c, f c = true → IsOff r c.1 (slab g c.2) then circleWeight x y b n g else 0 := by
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
    (horder : Real.exp ((β + Real.log (Fintype.card G)) / r) ≤ (1 + α / r) ^ 2)
    (A : Finset (LongCell ℓ m)) :
    ∑ g : LongHist G ℓ m r, (if ∀ c ∈ A, IsOff r c.1 (slab g c.2) then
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
  have h1 := sum_badEverywhere_le_pow (ℓ := ℓ) (m := m) (r := r) (K := TwoKind) ht hq hα hαM hγ hγM
    hβ hη hM hm hr fun A B Λ w hA hB f1 f2 f3 hw hwb hwB S U hS ↦ by
      have h3 : 0 ≤ α / r := by positivity
      have hA1 : 1 ≤ A := by linarith
      have hβ1 : 1 ≤ Real.exp (β / (2 * r)) ^ 2 := one_le_pow₀ (Real.one_le_exp (by positivity))
      have hη1 : 1 ≤ Real.exp (η / (4 * r)) ^ 4 := one_le_pow₀ (Real.one_le_exp (by positivity))
      have hw1 : 1 ≤ w := by rw [hw]; exact Real.one_le_exp (by positivity)
      refine weight_mul_le_of_share (by linarith) (by linarith) (by linarith) (by linarith)
        (le_trans (by positivity) f3) (by linarith) S U
          fun p ↦ share_twoKind_le hβ1 hη1 hA1 hB f1 f2 f3 hw1 hwb hwB ?_ hS p
      refine le_trans (le_of_eq ?_) (horder.trans (pow_le_pow_left₀ (by positivity) hA 2))
      rw [hw, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      push_cast
      field_simp
  have h2 := longTotal_le_pow_mul (ℓ := ℓ) (m := m)
    (isReflective_off (G := G) r (α / (r * Fintype.card G)) (γ / (r * Fintype.card G))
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
