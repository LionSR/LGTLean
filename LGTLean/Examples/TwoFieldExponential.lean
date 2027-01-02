/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwoFieldClosing

/-!
# The gap is exponentially small at a field near the transition

The theory in two fields of a finite group `G` with `q` elements, abelian or not, on the `L × L`
torus, `L = 2 ℓ`:

`H = a Σ_e (1 - P_e) + b Σ_p (1 - [g_p = 1]) + J Σ_v (1 - P_v) + h Σ_e (1 - [g_e = 1])`.

* `LGT.GroupElement.exists_crossing_field`: on one torus, if the density of the links with
  `g_e ≠ 1` is at least `3/4` at the field `h₁` and at most `1/4` at `h₂ > h₁`, and there is one
  ground state with a gap at both fields, then at some field between them a plane of states has
  energies exponentially near the lowest one.
* `LGT.GroupElement.exists_exponential_gap`: **for a group of large order there is one field `h_c`
  such that**
  - for every `h ≠ h_c` there is one ground state with the gap `s / (2 ^ 22 K)` on all tori of large
    even size;
  - for every `δ > 0` and every large even `L` there is a field `h` with `|h - h_c| < δ` at which
    two levels are at most `E₀ + 6 (2 a + b + J + 2 h) L⁴ e^{-L/16}`, and at most two levels are
    below `E₀ + s / (2 ^ 18 K)`.

The couplings satisfy `s ≤ a, b, J`, `a, J ≤ K s` and `s ≤ K (2 a - b)`, and the order of the group
is at least a number that depends on `K` only. For `b > 2 a` the regime at small `h` is another one.

Not proved: a lower bound for the distance of these two levels, and that `h = h_c` itself is such a
field.
-/

open Finset Filter Topology Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open MatterCells CutLevels

/-! ### One torus -/

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ : ℕ} [NeZero ℓ]

/-- The cost of the cut. -/
def cutCost (ℓ : ℕ) (a b J h : ℝ) : ℝ :=
  3 * (2 * a + b + J + 2 * h) * (2 * (ℓ : ℝ)) ^ 4 * Real.exp (-(ℓ / 8))

/-- **The two parts of the configurations at one field.** -/
theorem parts_cutTop [Nontrivial G] {t a b J h τ M : ℝ} (hℓ : 2 ≤ ℓ) (hτ : 0 < τ) (ha : 0 < a)
    (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h)
    (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (horder : τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2))
    (hsmall : 2 ^ 15 * (18 / t) ≤ 1) {l : ℝ} {Ω : LinkConf G (2 * ℓ) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : linkMatrix G (2 * ℓ) a b J h *ᵥ Ω = l • Ω) :
    (fieldDensity (realState Ω) ≤ 1 / 4 → l - cutCost ℓ a b J h ≤
      cutTop (linkMatrix G (2 * ℓ) a b J h) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2}) ∧
    (3 / 4 ≤ fieldDensity (realState Ω) → l - cutCost ℓ a b J h ≤
      cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2}) ∧
    (l - cutCost ℓ a b J h ≤ cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2} ∨
      l - cutCost ℓ a b J h ≤
        cutTop (linkMatrix G (2 * ℓ) a b J h) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2}) := by
  classical
  have h1 := window_le hτ ha hJ hh H (eventually_hasEnergy_two (by positivity) (by positivity)
    (by positivity) horder) hsmall hΩ hl
  have h2 := fun {A} ↦ le_cutTop_side (A := A) ha.le hb hJ.le hh (by omega : 4 ≤ 2 * ℓ) hΩ hl
    (ε := 3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / 8))) (by
      convert h1 <;> (unfold oneCard; congr))
  have h3 : linkConstant (2 * ℓ) a b J h * (3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / 8))) =
      cutCost ℓ a b J h := by
    rw [linkConstant_eq, cutCost]
    push_cast
    ring
  rw [h3] at h2
  obtain ⟨h4, h5⟩ := half_of_density hΩ
  refine ⟨fun h ↦ h2 (.inr rfl) (by convert h4 h), fun h ↦ h2 (.inl rfl) (by convert h5 h), ?_⟩
  exact (half_or_half Ω).imp (fun h ↦ h2 (.inl rfl) (by convert h))
    fun h ↦ h2 (.inr rfl) (by convert h)

/-- **The crossing on one torus.** -/
theorem exists_crossing_field [Nontrivial G] {t a b J τ M h₁ h₂ g : ℝ} (hℓ : 2 ≤ ℓ) (hτ : 0 < τ)
    (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h₁) (hhh : h₁ ≤ h₂)
    (H : IsLarge G t (τ * a / 2) (τ * b / 2) (τ * J / 2) M)
    (horder : τ * b / 2 + Real.log (Fintype.card G) < 2 * (τ * a / 2))
    (hsmall : 2 ^ 15 * (18 / t) ≤ 1)
    (hd₁ : ∀ E₀ (f : EuclideanSpace ℂ (LinkConf G (2 * ℓ))), IsLowest a b J h₁ E₀ f →
      3 / 4 ≤ fieldDensity f)
    (hd₂ : ∀ E₀ (f : EuclideanSpace ℂ (LinkConf G (2 * ℓ))), IsLowest a b J h₂ E₀ f →
      fieldDensity f ≤ 1 / 4)
    (hg₁ : HasGap G (2 * ℓ) a b J h₁ g) (hg₂ : HasGap G (2 * ℓ) a b J h₂ g)
    (hcost : 2 * cutCost ℓ a b J h₂ < g) :
    ∃ h ∈ Set.Icc h₁ h₂, cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2} =
        cutTop (linkMatrix G (2 * ℓ) a b J h) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2} ∧
      ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (LinkConf G (2 * ℓ))),
      IsLowest a b J h E₀ f ∧
      linkConstant (2 * ℓ) a b J h -
        cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2} ≤
          E₀ + cutCost ℓ a b J h ∧
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (LinkConf G (2 * ℓ))), Module.finrank ℂ W = 2 ∧
        ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ ≤
          (E₀ + 2 * cutCost ℓ a b J h) * ‖f‖ ^ 2 := by
  set A : Set (LinkConf G (2 * ℓ)) := {g | oneCard g ≤ (2 * ℓ) ^ 2} with hA
  set B : Set (LinkConf G (2 * ℓ)) := {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2} with hB
  have hA0 : A.Nonempty := nonempty_low
  have hB0 : B.Nonempty := nonempty_high
  have hAB : Disjoint A B := disjoint_parts
  have key : ∀ h, 0 ≤ h → ∃ (l : ℝ) (Ω : LinkConf G (2 * ℓ) → ℝ), (∀ g, 0 < Ω g) ∧
      linkMatrix G (2 * ℓ) a b J h *ᵥ Ω = l • Ω := fun h hh ↦
    exists_pos_eigenvector (Λ := squareTorus (2 * ℓ)) (plaq := squareTorusPlaquettes (2 * ℓ)) ha hb
      hJ.le hh
  have hh₂ : 0 ≤ h₂ := hh.trans hhh
  have hmono : ∀ h ≤ h₂, cutCost ℓ a b J h ≤ cutCost ℓ a b J h₂ := fun h h1 ↦ by
    unfold cutCost
    gcongr
  -- at `h₁` the first part has the lower energy
  have h1 : cutTop (linkMatrix G (2 * ℓ) a b J h₁) B ≤
      cutTop (linkMatrix G (2 * ℓ) a b J h₁) A := by
    obtain ⟨l, Ω, hΩ, hl⟩ := key h₁ hh
    have h2 := isLowest_realState ha.le hb hJ.le hh hΩ hl
    have h3 := (parts_cutTop hℓ hτ ha hb hJ hh H horder hsmall hΩ hl).2.1 (hd₁ _ _ h2)
    by_contra! h4
    obtain ⟨W, hW, h5⟩ := exists_plane ha hb hJ.le hh hΩ hl hA0 hB0 hAB h3 (h3.trans h4.le)
    have h6 := hasGap_contra hg₁ h2 hW h5
    linarith [hmono h₁ hhh]
  have h2 : cutTop (linkMatrix G (2 * ℓ) a b J h₂) A ≤
      cutTop (linkMatrix G (2 * ℓ) a b J h₂) B := by
    obtain ⟨l, Ω, hΩ, hl⟩ := key h₂ hh₂
    have h2 := isLowest_realState ha.le hb hJ.le hh₂ hΩ hl
    have h3 := (parts_cutTop hℓ hτ ha hb hJ hh₂ H horder hsmall hΩ hl).1 (hd₂ _ _ h2)
    by_contra! h4
    obtain ⟨W, hW, h5⟩ := exists_plane ha hb hJ.le hh₂ hΩ hl hA0 hB0 hAB (h3.trans h4.le) h3
    have h6 := hasGap_contra hg₂ h2 hW h5
    linarith
  -- the crossing
  obtain ⟨h, hmem, h3⟩ := exists_crossing (fun h ↦ linkMatrix G (2 * ℓ) a b J h)
    (d := fun g ↦ (oneCard g : ℝ)) (fun s t x y ↦ linkMatrix_field s t x y) hA0 hB0 hhh h1 h2
  have hh0 : 0 ≤ h := hh.trans hmem.1
  obtain ⟨l, Ω, hΩ, hl⟩ := key h hh0
  refine ⟨h, hmem, h3, _, _, isLowest_realState ha.le hb hJ.le hh0 hΩ hl, ?_⟩
  have h4 := (parts_cutTop hℓ hτ ha hb hJ hh0 H horder hsmall hΩ hl).2.2
  have h5 : l - cutCost ℓ a b J h ≤ cutTop (linkMatrix G (2 * ℓ) a b J h) A ∧
      l - cutCost ℓ a b J h ≤ cutTop (linkMatrix G (2 * ℓ) a b J h) B := by
    have h3' : cutTop (linkMatrix G (2 * ℓ) a b J h) A =
        cutTop (linkMatrix G (2 * ℓ) a b J h) B := h3
    rcases h4 with h4 | h4
    · exact ⟨h4, h4.trans_eq h3'⟩
    · exact ⟨h4.trans_eq h3'.symm, h4⟩
  exact ⟨by linarith [h5.1], exists_plane ha hb hJ.le hh0 hΩ hl hA0 hB0 hAB h5.1 h5.2⟩

end Torus

/-- The cost of the cut vanishes for a large torus. -/
theorem tendsto_cutCost (a b J h : ℝ) :
    Tendsto (fun ℓ : ℕ ↦ cutCost ℓ a b J h) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 8))
  have h2 := h1.const_mul (3 * (2 * a + b + J + 2 * h) * 65536)
  rw [mul_zero] at h2
  refine h2.congr fun ℓ ↦ ?_
  simp only [Function.comp_apply, cutCost]
  ring

/-- **The crossing of the two parts**, with the levels at the crossing. -/
theorem exists_crossing_levels {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - 1 / 128) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * (1 / 128) * (y - x)) ∧
      0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      (∀ h : ℝ, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        ∃ h : ℝ, 0 ≤ h ∧ |h - h_c| < δ ∧
        cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2} =
          cutTop (linkMatrix G (2 * ℓ) a b J h) {g | ¬ oneCard g ≤ (2 * ℓ) ^ 2} ∧
        ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
          IsLowest a b J h E₀ f ∧
          linkConstant (2 * ℓ) a b J h -
            cutTop (linkMatrix G (2 * ℓ) a b J h) {g | oneCard g ≤ (2 * ℓ) ^ 2} ≤
              E₀ + cutCost ℓ a b J h ∧
          (∃ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            Module.finrank ℂ W = 2 ∧
            ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ ≤
              (E₀ + 6 * (2 * a + b + J + 2 * h) * (2 * ℓ) ^ 4 * Real.exp (-(2 * ℓ / 16))) *
                ‖f‖ ^ 2) ∧
          ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ <
              (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2 := by
  obtain ⟨q₁, hq₁⟩ := exists_order_one_level hK
  obtain ⟨q₂, hq₂⟩ := exists_corner_field (ε := 1 / 128) (by norm_num) (by norm_num)
  obtain ⟨q₃, hq₃⟩ := exists_two_levels hK
  refine ⟨max q₁ (max q₂ q₃), fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq₁ _ ((le_max_left _ _).trans hG)
  have hK0 : 0 < K := by linarith
  have ha := hs.trans_le hsa
  have hb := hs.trans_le hsb
  have hJ := hs.trans_le hsJ
  have hba : b ≤ 2 * a := by
    have := (pos_iff_pos_of_mul_pos (hs.trans_le hab)).1 hK0
    linarith
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by exact_mod_cast h1)
  obtain ⟨e, h_c, he, -, hc1, hc0, hj1, hj2, hd⟩ := hq₂ G (((le_max_left _ _).trans
    (le_max_right _ _)).trans hG) a b J ha hb hJ ((max_le haK hJK).trans
      (mul_le_mul h3 (le_min (le_min hsa hsb) hsJ) hs.le (by positivity)))
  rw [min_eq_right hba] at hc1
  have hgap := fun {h} hh hne ↦ exists_gap_of_corner (h := h) hK h1 h2 h4 h5 h6 hs hsa hsb hsJ haK
    hJK hab he hc0 hj1 hj2 hh hne
  refine ⟨e, h_c, he, hj1, hj2, hc0, hc1, fun h hh hne ↦ hgap hh hne, fun δ hδ ↦ ?_⟩
  -- two fields near `h_c`
  set δ' := min δ h_c / 2 with hδ'
  have hδ0 : 0 < δ' := half_pos (lt_min hδ hc0)
  have hδ1 : δ' < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hc0)) (min_le_left _ _)
  have hδ2 : δ' ≤ h_c := (half_lt_self (lt_min hδ hc0)).le.trans (min_le_right _ _)
  have hh₁ : 0 ≤ h_c - δ' := by linarith
  have hh₂ : 0 ≤ h_c + δ' := by linarith
  obtain ⟨L₁, hL₁⟩ := hgap hh₁ (by linarith)
  obtain ⟨L₂, hL₂⟩ := hgap hh₂ (by linarith)
  obtain ⟨L₃, hL₃⟩ := eventually_atTop.1 ((hd (h_c - δ') (1 / 128) hh₁ (by norm_num)).and
    (hd (h_c + δ') (1 / 128) hh₂ (by norm_num)))
  set g := s / (2 ^ 22 * K) with hg
  have hg0 : 0 < g := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 ((tendsto_cutCost a b J (h_c + δ')).eventually
    (gt_mem_nhds (half_pos hg0)))
  refine ⟨max (max L₁ L₂) (max L₃ (max (2 * ℓ₀) 4)), fun ℓ _ hℓ ↦ ?_⟩
  simp only [max_le_iff] at hℓ
  obtain ⟨⟨hℓ1, hℓ2⟩, hℓ3, hℓ4, hℓ5⟩ := hℓ
  obtain ⟨d₁, d₂⟩ := hL₃ _ hℓ3
  have hτ : 0 < 16 * K * Real.log (Fintype.card G) / s := by
    have := Real.log_pos h1
    positivity
  obtain ⟨H, horder⟩ := isLarge_scale hK h1 h2 hs hsa hsb hsJ haK hJK hab rfl
  have hsmall : 2 ^ 15 * (18 / (Fintype.card G : ℝ) ^ (1 / 1024 : ℝ)) ≤ 1 := by
    have h7 := h6.trans (Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num))
    have h8 : 0 ≤ 18 / (Fintype.card G : ℝ) ^ (1 / 1024 : ℝ) := by positivity
    linarith
  obtain ⟨h, hmem, hcut, E₀, f, hf, hpart, W, hW, hlow⟩ := exists_crossing_field (by omega) hτ ha
    hb.le hJ hh₁ (by linarith) H horder hsmall
    (fun E₀ f hf ↦ by have := (d₁ E₀ f hf).1 (by linarith); linarith)
    (fun E₀ f hf ↦ by have := (d₂ E₀ f hf).2 (by linarith); linarith)
    (hL₁ ℓ hℓ1) (hL₂ ℓ hℓ2) (by have := hℓ₀ ℓ (by omega); linarith)
  have hh0 : 0 ≤ h := hh₁.trans hmem.1
  refine ⟨h, hh0, ?_, hcut, E₀, f, hf, hpart, ⟨W, hW, fun f hf ↦ (hlow f hf).trans_eq ?_⟩, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  · rw [cutCost, show -(2 * (ℓ : ℝ) / 16) = -(ℓ / 8) by ring]
    ring
  · exact hq₃ G (((le_max_right _ _).trans (le_max_right _ _)).trans hG) s a b J hs hsa hsb hsJ haK
      hJK hab h hh0 ℓ E₀ f hf

/-- **The gap is exponentially small at a field near `h_c`, and it is bounded below at all other
fields.** -/
theorem exists_exponential_gap {K : ℝ} (hK : 1 ≤ K) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ s a b J : ℝ, 0 < s → s ≤ a → s ≤ b → s ≤ J → a ≤ K * s → J ≤ K * s → s ≤ K * (2 * a - b) →
    ∃ h_c : ℝ, 0 < h_c ∧ |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧
      (∀ h : ℝ, 0 ≤ h → h ≠ h_c → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        HasGap G (2 * ℓ) a b J h (s / (2 ^ 22 * K))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (ℓ : ℕ) [NeZero ℓ], L₀ ≤ 2 * ℓ →
        ∃ h : ℝ, 0 ≤ h ∧ |h - h_c| < δ ∧
        ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
          IsLowest a b J h E₀ f ∧
          (∃ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            Module.finrank ℂ W = 2 ∧
            ∀ f ∈ W, RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ ≤
              (E₀ + 6 * (2 * a + b + J + 2 * h) * (2 * ℓ) ^ 4 * Real.exp (-(2 * ℓ / 16))) *
                ‖f‖ ^ 2) ∧
          ∀ W : Submodule ℂ (EuclideanSpace ℂ ((ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G)),
            (∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, torusTwoFieldHamiltonian G (2 * ℓ) a b J h f⟫_ℂ <
              (E₀ + s / (2 ^ 18 * K)) * ‖f‖ ^ 2) → Module.finrank ℂ W ≤ 2 := by
  obtain ⟨q₀, hq₀⟩ := exists_crossing_levels hK
  refine ⟨q₀, fun G _ _ _ hG s a b J hs hsa hsb hsJ haK hJK hab ↦ ?_⟩
  obtain ⟨-, h_c, -, -, -, h1, h2, h3, h4⟩ := hq₀ G hG s a b J hs hsa hsb hsJ haK hJK hab
  refine ⟨h_c, h1, h2, h3, fun δ hδ ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h4 δ hδ
  refine ⟨L₀, fun ℓ _ hℓ ↦ ?_⟩
  obtain ⟨h, h5, h6, -, E₀, f, h7, -, h8⟩ := hL₀ ℓ hℓ
  exact ⟨h, h5, h6, E₀, f, h7, h8⟩

end LGT.GroupElement

end
