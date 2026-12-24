/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratedNet
import LGTLean.Net.LightConeHamiltonian

/-!
# The Hamiltonian of a ball for terms of unbounded range, in steps of time

`ManyBody.norm_flow_sub_flow_ball_le` compares the evolution of a local observable under
`H = ∑_v K_v + ∑_a T_a` with the evolution under the terms in a ball `{ρ ≤ L}`, for terms on which
`ρ` varies by at most `ϱ`. This file removes the bound on the range. Let `N` bound the number of
sites in a shell `{s < ρ ≤ s + ℓ}` and `C` the sum of `‖T_a‖` over the terms that reach across such
a shell. Then the evolutions under `H` and under the terms in the ball of radius `L = x₀ + r Γ ℓ` of
an observable localized in `{ρ ≤ x₀}` differ by at most

`‖O‖ |t| (8 Γ C + 4 J N (2 e m J |t| / (r Γ))^p)`,  `p ≤ Γ`

(`ManyBody.norm_flow_sub_flow_ball_le_of_steps`).

The proof has the structure of the one before `prop:pf-local-obs` in arXiv:1912.08854, `app.tex`,
with the bound for terms of finite range in place of the product formula. The time is divided into
`r` steps. In a step that starts from an observable in the ball of radius `y` the terms that reach
across one of the `Γ` shells of width `ℓ` around this ball are removed; the others change the number
of the shell by at most one, and the evolution is that of the Hamiltonian of the ball of radius
`y + Γ ℓ` (`ManyBody.norm_flow_sub_flow_shells_le`). This Hamiltonian is the same for `H` and for
the terms in the ball of radius `L`.

These statements mention no gauge theory and belong in QICLean.
-/

open Finset
open LGT.PeriodicAverage (flow flow_mem)

noncomputable section

namespace ManyBody

/-! ### Evolutions in steps -/

section Flow

variable {A : Type*} [CStarAlgebra A]

/-- Two evolutions whose generators differ by at most `c` in norm. -/
theorem norm_flow_sub_flow_le_of_norm_le {G G' : A} (hG : IsSelfAdjoint G)
    (hG' : IsSelfAdjoint G') {c : ℝ} (hc : ‖G - G'‖ ≤ c) (t : ℝ) (O : A) :
    ‖flow G t O - flow G' t O‖ ≤ 2 * c * ‖O‖ * |t| := by
  refine (norm_flow_sub_flow_le hG hG' O (C := 2 * c * ‖O‖) fun s _ ↦ ?_).trans_eq (mul_comm _ _)
  have h := norm_flow_eq hG' s O
  calc ‖⁅G - G', flow G' s O⁆‖ ≤ ‖G - G'‖ * ‖O‖ + ‖O‖ * ‖G - G'‖ := by
        rw [Ring.lie_def, ← h]
        exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖G - G'‖ * ‖O‖ := by ring
    _ ≤ _ := by gcongr

theorem flow_add_time (N : A) (s t : ℝ) (X : A) : flow N (s + t) X = flow N s (flow N t X) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : ∀ a b : ℝ, NormedSpace.exp ((a + b) • (Complex.I • N)) =
      NormedSpace.exp (a • (Complex.I • N)) * NormedSpace.exp (b • (Complex.I • N)) := fun a b ↦ by
    rw [add_smul, NormedSpace.exp_add_of_commute]
    exact ((Commute.refl _).smul_left _).smul_right _
  simp only [flow]
  rw [h s t, neg_add_rev, h (-t) (-s)]
  simp only [mul_assoc]

/-- **Two evolutions that agree with a third one in every step.** Let `S j` be sets of observables
and `N j` generators such that the evolution of the step `j` under `N j` maps `S j` into `S (j + 1)`
and differs on `S j` from the evolutions under `G` and `G'` by at most `ε ‖O‖`. Then the evolutions
of `r` steps under `G` and `G'` differ by at most `2 r ε ‖O‖`. -/
theorem norm_flow_sub_flow_le_of_steps {G G' : A} (hG : IsSelfAdjoint G) (hG' : IsSelfAdjoint G')
    {N : ℕ → A} (hN : ∀ j, IsSelfAdjoint (N j)) {S : ℕ → Set A} {τ ε : ℝ} (r : ℕ)
    (hS : ∀ j < r, ∀ O ∈ S j, flow (N j) τ O ∈ S (j + 1))
    (h : ∀ j < r, ∀ O ∈ S j, ‖flow G τ O - flow (N j) τ O‖ ≤ ε * ‖O‖)
    (h' : ∀ j < r, ∀ O ∈ S j, ‖flow G' τ O - flow (N j) τ O‖ ≤ ε * ‖O‖) {O : A} (hO : O ∈ S 0) :
    ‖flow G (r * τ) O - flow G' (r * τ) O‖ ≤ 2 * r * ε * ‖O‖ := by
  induction r generalizing N S O with
  | zero => simp
  | succ r ih =>
    have h0 := ih (N := fun j ↦ N (j + 1)) (S := fun j ↦ S (j + 1)) (fun j ↦ hN _)
      (fun j hj ↦ hS _ (by lia)) (fun j hj ↦ h _ (by lia)) (fun j hj ↦ h' _ (by lia))
      (hS 0 (by lia) O hO)
    have h1 := h 0 (by lia) O hO
    have h2 := h' 0 (by lia) O hO
    rw [← norm_flow_eq hG (r * τ), flow_sub] at h1
    rw [← norm_flow_eq hG' (r * τ), flow_sub, norm_sub_rev] at h2
    rw [norm_flow_eq (hN 0)] at h0
    rw [Nat.cast_succ, add_one_mul, flow_add_time, flow_add_time]
    refine ((norm_sub_le_norm_sub_add_norm_sub _ (flow G (r * τ) (flow (N 0) τ O)) _).trans
      (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
        (flow G' (r * τ) (flow (N 0) τ O)) _).trans (add_le_add h0 h2)))).trans_eq ?_
    ring

end Flow

/-! ### Removal of terms -/

section Cut

variable {V A τ : Type*} [CStarAlgebra A] [Fintype τ] {𝔄 : LocalNet ℂ V A} {X : τ → Finset V}
  {T : τ → A} {K : V → A} {Λ : Finset V} {ρ : V → ℝ}

open scoped Classical in
/-- The terms with the property `P`; the others are replaced by zero. -/
private def cutTerm (P : τ → Prop) (T : τ → A) (a : τ) : A := if P a then T a else 0

open scoped Classical in
/-- The supports of the terms with the property `P`. -/
private def cutSupport (P : τ → Prop) (X : τ → Finset V) (a : τ) : Finset V :=
  if P a then X a else ∅

omit [Fintype τ] in
private theorem cutTerm_mem (hTX : ∀ a, T a ∈ 𝔄.region (X a)) (P : τ → Prop) (a : τ) :
    cutTerm P T a ∈ 𝔄.region (cutSupport P X a) := by
  unfold cutTerm cutSupport
  split_ifs
  exacts [hTX a, zero_mem _]

omit [Fintype τ] in
private theorem isSelfAdjoint_cutTerm (hT : ∀ a, IsSelfAdjoint (T a)) (P : τ → Prop) (a : τ) :
    IsSelfAdjoint (cutTerm P T a) := by
  unfold cutTerm
  split_ifs
  exacts [hT a, .zero _]

omit [Fintype τ] in
private theorem mem_cutSupport {P : τ → Prop} {a : τ} {v : V} :
    v ∈ cutSupport P X a ↔ P a ∧ v ∈ X a := by
  unfold cutSupport
  split_ifs with h <;> simp [h]

omit [Fintype τ] in
private theorem card_cutSupport_le {m : ℕ} (hm : ∀ a, #(X a) ≤ m) (P : τ → Prop) (a : τ) :
    #(cutSupport P X a) ≤ m :=
  (card_le_card fun _ hv ↦ (mem_cutSupport.1 hv).2).trans (hm a)

private theorem sum_cutTerm_le (P : τ → Prop) {Q Q' : τ → Prop} [DecidablePred Q]
    [DecidablePred Q'] (h : ∀ a, P a → Q' a → Q a) :
    ∑ a with Q' a, ‖cutTerm P T a‖ ≤ ∑ a with Q a, ‖T a‖ := by
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun a _ ↦ ?_
  unfold cutTerm
  by_cases hP : P a
  · by_cases hQ' : Q' a
    · simp [hP, hQ', h a hP hQ']
    · simp only [hQ', ite_false]
      split_ifs <;> simp
  · simp only [hP, ite_false, norm_zero, ite_self]
    split_ifs <;> simp

theorem isSelfAdjoint_ballHamiltonian (hK : ∀ v, IsSelfAdjoint (K v))
    (hT : ∀ a, IsSelfAdjoint (T a)) (L : ℝ) : IsSelfAdjoint (ballHamiltonian K T X Λ ρ L) :=
  (isSelfAdjoint_sum _ fun v _ ↦ hK v).add (isSelfAdjoint_sum _ fun a _ ↦ hT a)

/-- The removal of terms changes the Hamiltonian of a ball by at most the sum of their norms. -/
private theorem norm_ballHamiltonian_sub_cut_le (P : τ → Prop) (L : ℝ) :
    ‖ballHamiltonian K T X Λ ρ L -
      ballHamiltonian K (cutTerm P T) (cutSupport P X) Λ ρ L‖ ≤
      open scoped Classical in ∑ a with ¬P a, ‖T a‖ := by
  classical
  unfold ballHamiltonian
  rw [add_sub_add_left_eq_sub, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun a _ ↦ ?_
  by_cases hP : P a
  · simp [cutTerm, cutSupport, hP]
  · simp only [cutTerm, hP, ite_false, ite_self, sub_zero, not_false_eq_true, ite_true]
    split_ifs <;> simp

/-- The Hamiltonian of a ball depends on the terms in a larger ball only. -/
private theorem ballHamiltonian_cut {L L' : ℝ} (h : L' ≤ L) :
    ballHamiltonian K (cutTerm (fun a ↦ ∀ v ∈ X a, ρ v ≤ L) T)
      (cutSupport (fun a ↦ ∀ v ∈ X a, ρ v ≤ L) X) {v ∈ Λ | ρ v ≤ L} ρ L' =
      ballHamiltonian K T X Λ ρ L' := by
  classical
  unfold ballHamiltonian
  congr 1
  · rw [filter_filter]
    exact sum_congr (filter_congr fun v _ ↦ ⟨fun hv ↦ hv.2, fun hv ↦ ⟨hv.trans h, hv⟩⟩)
      fun _ _ ↦ rfl
  · rw [sum_filter, sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases hP : ∀ v ∈ X a, ρ v ≤ L
    · have h1 : cutTerm (fun a ↦ ∀ v ∈ X a, ρ v ≤ L) T a = T a := ite_eq_left hP
      have h2 : cutSupport (fun a ↦ ∀ v ∈ X a, ρ v ≤ L) X a = X a := ite_eq_left hP
      rw [h1, h2]
    · have h1 : ¬∀ v ∈ X a, ρ v ≤ L' := fun h1 ↦ hP fun v hv ↦ (h1 v hv).trans h
      simp [cutTerm, hP, h1]

/-! ### One step -/

/-- **One step.** Let `H = ∑_{v ∈ Λ} K_v + ∑_a T_a` be as in `ManyBody.norm_flow_sub_flow_ball_le`,
without a bound on the variation of `ρ` on the supports, let `O` be localized in `{ρ ≤ y}`, and let
`C` bound the sum of `‖T_a‖` over the terms that act both on a site with `ρ ≤ y + γ ℓ` and on a site
with `ρ > y + γ ℓ + ℓ`, for each `γ < Γ`. If `H'` is the Hamiltonian of the ball `{ρ ≤ y + Γ ℓ}`,
then for every `t` and every `p ≤ Γ`, with `n` the number of sites in the last shell,

`‖τ_t^H(O) - τ_t^{H'}(O)‖ ≤ (4 Γ C + 2 J n (2 e m J |t| / Γ)^p) ‖O‖ |t|`. -/
theorem norm_flow_sub_flow_shells_le (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m) {J : ℝ}
    (hJ : ∀ v ∈ Λ, open scoped Classical in ∑ a with v ∈ X a, ‖T a‖ ≤ J) {Γ : ℕ} (hΓ : 0 < Γ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {y C : ℝ}
    (hC : ∀ γ < Γ, open scoped Classical in ∑ a with (∃ u ∈ X a, ρ u ≤ y + γ * ℓ) ∧
      ∃ v ∈ X a, y + γ * ℓ + ℓ < ρ v, ‖T a‖ ≤ C)
    {O : A} {D₀ : Finset V} (hO : O ∈ 𝔄.region D₀) (hD₀ : ∀ v ∈ D₀, ρ v ≤ y) {p : ℕ} (hp : p ≤ Γ)
    (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ ρ (y + Γ * ℓ)) t O‖ ≤
      (4 * Γ * C + 2 * J * #{v ∈ Λ | y + (Γ - 1 : ℕ) * ℓ < ρ v ∧ ρ v ≤ y + Γ * ℓ} *
        (2 * Real.exp 1 * m * J * |t| / Γ) ^ p) * ‖O‖ * |t| := by
  classical
  -- the terms that do not reach across a shell
  let P : τ → Prop := fun a ↦ ∀ γ < Γ, ¬((∃ u ∈ X a, ρ u ≤ y + γ * ℓ) ∧
    ∃ v ∈ X a, y + γ * ℓ + ℓ < ρ v)
  -- the number of the shell
  let σ : V → ℕ := fun v ↦ min ⌈(ρ v - y) / ℓ⌉₊ (Γ + 1)
  have hσ : ∀ v, ∀ γ ≤ Γ, σ v ≤ γ ↔ ρ v ≤ y + γ * ℓ := fun v γ hγ ↦ by
    rw [min_le_iff, or_iff_left (by lia), Nat.ceil_le, div_le_iff₀ hℓ, sub_le_iff_le_add']
  have hremoved : ∑ a with ¬P a, ‖T a‖ ≤ Γ * C := by
    calc _ ≤ ∑ a, ∑ γ ∈ range Γ, if (∃ u ∈ X a, ρ u ≤ y + γ * ℓ) ∧
            ∃ v ∈ X a, y + γ * ℓ + ℓ < ρ v then ‖T a‖ else 0 := by
          rw [sum_filter]
          refine sum_le_sum fun a _ ↦ ?_
          have h0 : ∀ γ ∈ range Γ, 0 ≤ if (∃ u ∈ X a, ρ u ≤ y + γ * ℓ) ∧
              ∃ v ∈ X a, y + γ * ℓ + ℓ < ρ v then ‖T a‖ else 0 := fun γ _ ↦ by
            split_ifs
            exacts [norm_nonneg _, le_rfl]
          by_cases h : P a
          · rw [ite_eq_right (not_not_intro h)]
            exact sum_nonneg h0
          · rw [ite_eq_left h]
            simp only [P, not_forall, not_not] at h
            obtain ⟨γ, hγ, h⟩ := h
            exact le_trans (by rw [ite_eq_left h]) (single_le_sum h0 (mem_range.2 hγ))
      _ = ∑ γ ∈ range Γ, ∑ a with (∃ u ∈ X a, ρ u ≤ y + γ * ℓ) ∧
            ∃ v ∈ X a, y + γ * ℓ + ℓ < ρ v, ‖T a‖ := by
          rw [sum_comm]
          simp only [sum_filter]
      _ ≤ ∑ γ ∈ range Γ, C := sum_le_sum fun γ hγ ↦ hC γ (mem_range.1 hγ)
      _ = Γ * C := by rw [sum_const, card_range, nsmul_eq_mul]
  have hP' : ∀ a, IsSelfAdjoint (cutTerm P T a) := isSelfAdjoint_cutTerm hT P
  -- the three comparisons
  have h1 := norm_flow_sub_flow_le_of_norm_le (G := ∑ v ∈ Λ, K v + ∑ a, T a)
    (G' := ∑ v ∈ Λ, K v + ∑ a, cutTerm P T a) (c := Γ * C)
    ((isSelfAdjoint_sum _ fun v _ ↦ hKs v).add (isSelfAdjoint_sum _ fun v _ ↦ hT v))
    ((isSelfAdjoint_sum _ fun v _ ↦ hKs v).add (isSelfAdjoint_sum _ fun v _ ↦ hP' v)) (by
      refine le_trans ?_ hremoved
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_filter]
      refine norm_sum_le_of_le _ fun a _ ↦ ?_
      by_cases h : P a <;> simp [cutTerm, h]) t O
  have h2 := norm_flow_sub_flow_le_of_norm_le (isSelfAdjoint_ballHamiltonian (X := X) (Λ := Λ)
    (ρ := ρ) hKs hT (y + Γ * ℓ)) (isSelfAdjoint_ballHamiltonian hKs hP' _)
    ((norm_ballHamiltonian_sub_cut_le P _).trans (by convert hremoved)) t O
  have h3 := norm_flow_sub_flow_ball_le (T := cutTerm P T) (X := cutSupport P X) (Λ := Λ)
    (ρ := fun v ↦ (σ v : ℝ)) (J := J) (ϱ := 1) (x₀ := 0) (L := Γ) (k := Γ) (p := p) hK hKs
    (cutTerm_mem hTX P) hP' (fun a v hv ↦ hX a (mem_cutSupport.1 hv).2) (card_cutSupport_le hm P)
    (fun v hv ↦ (sum_cutTerm_le P fun a _ h ↦ (mem_cutSupport.1 h).2).trans (hJ v hv)) one_pos
    (fun a u hu v hv ↦ by
      by_contra! h
      have h' : σ v + 1 < σ u := by exact_mod_cast h
      have hu1 : σ u ≤ Γ + 1 := min_le_right _ _
      refine (mem_cutSupport.1 hu).1 (σ v) (by lia) ⟨⟨v, (mem_cutSupport.1 hv).2,
        (hσ v _ (by lia)).1 le_rfl⟩, u, (mem_cutSupport.1 hu).2, ?_⟩
      have h4 := mt (hσ u (σ v + 1) (by lia)).2 (by lia)
      push_cast at h4
      linarith) hO (fun v hv ↦ by
        have := (hσ v 0 (Nat.zero_le _)).2 (by simpa using hD₀ v hv)
        exact_mod_cast this) (by simp) hp t
  have hball : ballHamiltonian K (cutTerm P T) (cutSupport P X) Λ (fun v ↦ (σ v : ℝ)) Γ =
      ballHamiltonian K (cutTerm P T) (cutSupport P X) Λ ρ (y + Γ * ℓ) := by
    simp only [ballHamiltonian, Nat.cast_le, hσ _ Γ le_rfl]
  have hshell : #{v ∈ Λ | (Γ : ℝ) - 1 < σ v ∧ (σ v : ℝ) ≤ Γ} =
      #{v ∈ Λ | y + (Γ - 1 : ℕ) * ℓ < ρ v ∧ ρ v ≤ y + Γ * ℓ} := by
    congr 1
    refine filter_congr fun v _ ↦ and_congr ?_ (by rw [Nat.cast_le, hσ v Γ le_rfl])
    rw [← not_le (a := ρ v), ← hσ v (Γ - 1) (by lia), not_le, ← Nat.cast_one,
      ← Nat.cast_sub hΓ, Nat.cast_lt]
  rw [hball, hshell] at h3
  rw [norm_sub_rev] at h2
  calc _ ≤ _ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1
        ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h3 h2)))
    _ = _ := by ring

/-! ### Many steps -/

/-- **The evolution of a local observable is that of the Hamiltonian of a ball, for terms of
unbounded range.** Let `H = ∑_{v ∈ Λ} K_v + ∑_a T_a` with on-site terms `K_v` of any size and terms
`T_a` that act on the sites `X_a ⊆ Λ`, at most `m` for each term, with
`∑_{a : v ∈ X_a} ‖T_a‖ ≤ J` for every site. Let `ρ` be a function on the sites, such as the distance
from a point, let `O` be localized in `{ρ ≤ x₀}`, and let `H'` be the Hamiltonian of the ball
`{ρ ≤ L}` with `L = x₀ + r Γ ℓ`, `r, Γ ≥ 1`. Suppose that for `x₀ ≤ s ≤ L - ℓ` there are at most `n`
sites with `s < ρ ≤ s + ℓ`, and that the norms of the terms that act both on a site with `ρ ≤ s` and
on a site with `ρ > s + ℓ` have sum at most `C`. Then, for every `t` and every `p ≤ Γ`,

`‖τ_t^H(O) - τ_t^{H'}(O)‖ ≤ (8 Γ C + 4 J n (2 e m J |t| / (r Γ))^p) ‖O‖ |t|`. -/
theorem norm_flow_sub_flow_ball_le_of_steps (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ v ∈ Λ, open scoped Classical in ∑ a with v ∈ X a, ‖T a‖ ≤ J)
    {Γ r : ℕ} (hΓ : 0 < Γ) (hr : 0 < r) {ℓ x₀ L : ℝ} (hℓ : 0 < ℓ) (hL : L = x₀ + r * Γ * ℓ)
    {C n : ℝ} (hC : ∀ s, x₀ ≤ s → s + ℓ ≤ L → open scoped Classical in
      ∑ a with (∃ u ∈ X a, ρ u ≤ s) ∧ ∃ v ∈ X a, s + ℓ < ρ v, ‖T a‖ ≤ C)
    (hn : ∀ s, x₀ ≤ s → s + ℓ ≤ L → (#{v ∈ Λ | s < ρ v ∧ ρ v ≤ s + ℓ} : ℝ) ≤ n)
    {O : A} {D₀ : Finset V} (hO : O ∈ 𝔄.region D₀) (hD₀ : ∀ v ∈ D₀, ρ v ≤ x₀) {p : ℕ} (hp : p ≤ Γ)
    (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ ρ L) t O‖ ≤
      (8 * Γ * C + 4 * J * n * (2 * Real.exp 1 * m * J * |t| / (r * Γ)) ^ p) * ‖O‖ * |t| := by
  classical
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hle : ∀ v, 𝔄.region v ≤ 𝔄.closure.region v := 𝔄.region_le_closure
  let y : ℕ → ℝ := fun j ↦ x₀ + j * (Γ * ℓ)
  have hy : ∀ j < r, y j + Γ * ℓ ≤ L := fun j hj ↦ by
    have : ((j + 1 : ℕ) : ℝ) ≤ r := Nat.cast_le.2 hj
    push_cast at this
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Γ * ℓ)
    simp only [y, hL]
    linarith
  have hs : ∀ j < r, ∀ γ < Γ, x₀ ≤ y j + γ * ℓ ∧ y j + γ * ℓ + ℓ ≤ L := fun j hj γ hγ ↦ by
    refine ⟨?_, le_trans ?_ (hy j hj)⟩
    · simp only [y, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    · have : ((γ + 1 : ℕ) : ℝ) ≤ Γ := Nat.cast_le.2 hγ
      push_cast at this
      have h2 := mul_le_mul_of_nonneg_right this hℓ.le
      linarith
  have hlast : ∀ j, y j + ((Γ - 1 : ℕ) : ℝ) * ℓ + ℓ = y j + Γ * ℓ := fun j ↦ by
    rw [Nat.cast_sub hΓ]
    push_cast
    ring
  set ε := (4 * Γ * C + 2 * J * n * (2 * Real.exp 1 * m * J * |t / r| / Γ) ^ p) * |t / r| with hε
  -- the terms in the ball
  let P : τ → Prop := fun a ↦ ∀ v ∈ X a, ρ v ≤ L
  have hlc : ballHamiltonian K T X Λ ρ L =
      ∑ v ∈ Λ with ρ v ≤ L, K v + ∑ a, cutTerm P T a := by
    unfold ballHamiltonian
    congr 1
    rw [sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : ∀ v ∈ X a, ρ v ≤ L
    · rw [ite_eq_left h, cutTerm, ite_eq_left h]
    · rw [ite_eq_right h, cutTerm, ite_eq_right h]
  have key := norm_flow_sub_flow_le_of_steps (G := ∑ v ∈ Λ, K v + ∑ a, T a)
    (G' := ballHamiltonian K T X Λ ρ L) (N := fun j ↦ ballHamiltonian K T X Λ ρ (y j + Γ * ℓ))
    (S := fun j ↦ (𝔄.closure.region (D₀ ∪ {v ∈ Λ | ρ v ≤ y j}) : Set A)) (τ := t / r) (ε := ε)
    ((isSelfAdjoint_sum _ fun v _ ↦ hKs v).add (isSelfAdjoint_sum _ fun v _ ↦ hT v))
    (isSelfAdjoint_ballHamiltonian hKs hT _) (fun j ↦ isSelfAdjoint_ballHamiltonian hKs hT _) r
    (fun j hj Q hQ ↦ ?_) (fun j hj Q hQ ↦ ?_) (fun j hj Q hQ ↦ ?_)
    (hle _ (𝔄.mono subset_union_left hO))
  · rw [mul_div_cancel₀ t hr0.ne'] at key
    refine key.trans_eq ?_
    rw [hε, abs_div, Nat.abs_cast]
    field_simp
    ring
  · have hyj : y j + Γ * ℓ = y (j + 1) := by
      simp only [y]
      push_cast
      ring
    refine flow_mem _ (𝔄.isClosed_closure _) ?_ ?_
    · rw [hyj]
      exact 𝔄.closure.mono subset_union_right (hle _ (ballHamiltonian_mem hK hTX hX _))
    · refine 𝔄.closure.mono (union_subset_union_right fun v hv ↦ ?_) hQ
      rw [mem_filter] at hv ⊢
      refine ⟨hv.1, hv.2.trans ?_⟩
      rw [← hyj]
      exact le_add_of_nonneg_right (by positivity)
  · refine (norm_flow_sub_flow_shells_le (𝔄 := 𝔄.closure) (ρ := ρ) (C := C) (y := y j)
      (fun v ↦ hle _ (hK v)) hKs (fun a ↦ hle _ (hTX a)) hT hX hm hJ hΓ hℓ
      (fun γ hγ ↦ hC _ (hs j hj γ hγ).1 (hs j hj γ hγ).2) hQ (fun v hv ↦ ?_) hp _).trans ?_
    · rcases mem_union.1 hv with hv | hv
      · exact (hD₀ v hv).trans (le_add_of_nonneg_right (by positivity))
      · exact (mem_filter.1 hv).2
    · have h1 := hn _ (hs j hj (Γ - 1) (by lia)).1 (hs j hj (Γ - 1) (by lia)).2
      rw [hlast] at h1
      rw [hε, mul_right_comm]
      gcongr
  · have h0 := norm_flow_sub_flow_shells_le (𝔄 := 𝔄.closure) (ρ := ρ) (C := C) (y := y j)
      (T := cutTerm P T) (X := cutSupport P X) (Λ := {v ∈ Λ | ρ v ≤ L}) (J := J)
      (fun v ↦ hle _ (hK v)) hKs (fun a ↦ hle _ (cutTerm_mem hTX P a)) (isSelfAdjoint_cutTerm hT P)
      (fun a v hv ↦ mem_filter.2 ⟨hX a (mem_cutSupport.1 hv).2,
        (mem_cutSupport.1 hv).1 v (mem_cutSupport.1 hv).2⟩) (card_cutSupport_le hm P)
      (fun v hv ↦ (sum_cutTerm_le P fun a _ h ↦ (mem_cutSupport.1 h).2).trans
        (hJ v (mem_filter.1 hv).1)) hΓ hℓ
      (fun γ hγ ↦ (sum_cutTerm_le P fun a _ h ↦ by
        obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
        exact ⟨⟨u, (mem_cutSupport.1 hu).2, hu'⟩, v, (mem_cutSupport.1 hv).2, hv'⟩).trans
          (hC _ (hs j hj γ hγ).1 (hs j hj γ hγ).2)) hQ (fun v hv ↦ ?_) hp (t / r)
    · rw [ballHamiltonian_cut (hy j hj), ← hlc] at h0
      refine h0.trans ?_
      have h1 := hn _ (hs j hj (Γ - 1) (by lia)).1 (hs j hj (Γ - 1) (by lia)).2
      rw [hlast] at h1
      have h2 := (Nat.cast_le (α := ℝ)).2 (card_le_card (filter_subset_filter
        (fun v ↦ y j + ((Γ - 1 : ℕ) : ℝ) * ℓ < ρ v ∧ ρ v ≤ y j + Γ * ℓ)
        (filter_subset (fun v ↦ ρ v ≤ L) Λ)))
      have h3 := h2.trans h1
      rw [hε, mul_right_comm]
      gcongr
    · rcases mem_union.1 hv with hv | hv
      · exact (hD₀ v hv).trans (le_add_of_nonneg_right (by positivity))
      · exact (mem_filter.1 hv).2

end Cut

end ManyBody
