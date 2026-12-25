/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarChart
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A gap at every coupling in two space-time dimensions

Let `G` be a finite gauge group, abelian or not, and `w` a positive class function on `G`, the
Boltzmann factor of a plaquette, for instance `w = exp(β Re χ)` with any `β`. This file proves that
the heat-bath operator
```
H = ∑ e, (1 - P_{e})
```
of the links inside a rectangle of the square lattice has a gap above its kernel which depends on
`w` only:

> there is `γ > 0` such that `γ (1 - P_R) ≤ ∑ e ∈ R, (1 - P_{e})` for the links `R` inside every
> rectangle, of any size and shape, in every system with a planar chart, whatever the
> configuration on the boundary of the rectangle and the rest of the system are
> (`exists_forall_hasHeatBathGap_region`).

There is no assumption on the coupling, and no unproved hypothesis.

The proof is a bisection. Suppose that rectangles with sides at most `L_k` have gap `γ_k`. A
rectangle with one side at most `L_{k+1} = 2 L_k - s_k ℓ_k` is the union of two such rectangles in
`s_k` ways, with disjoint overlaps of width `ℓ_k`; by the two-region estimate
(`LGT.exists_forall_norm_condProj_region_le`) its gap is at least `γ_k (1 - δ_k) s_k / (s_k + 1)`,
where `δ_k` is exponentially small in `ℓ_k`. With `s_k = 2 (k + 2)²` and `ℓ_k = k + a` for `a` large
the loss is at most the factor `1 - (k + 2)^{-2}`, and the product of these factors telescopes. The
sides grow like `2^k`, and rectangles with sides at most `L_0` have a gap by
`LGT.HeatBath.hasHeatBathGap_pow_card`.

The gap is that of a Markov generator of the two-dimensional Euclidean lattice theory; equivalently
of a frustration-free Hamiltonian in two space dimensions whose ground state is the square root of
the Wilson weight. It is not a statement on the Kogut–Susskind Hamiltonian, nor on the continuum
limit, nor on four space-time dimensions.

Source: the bisection is that of F. Martinelli, *Lectures on Glauber dynamics for discrete spin
models*, Lecture Notes in Math. 1717 (1999), section 3, in the form of L. Bertini, N. Cancrini and
F. Cesi, *The spectral gap for a Glauber-type dynamics in a continuous gas*, Ann. Inst. H. Poincaré
Probab. Statist. 38 (2002) 91.
-/

open Finset Matrix
open Filter (Tendsto atTop eventually_atTop)
open scoped Matrix.Norms.L2Operator Topology

namespace LGT

open ConditionalProjection HeatBath

namespace PlanarChart

variable {E G : Type*} [Group G] {W : (E → G) → ℝ} {w : G → ℝ} {M N : ℕ}
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] (C : PlanarChart W w M N)

/-! ### Small rectangles -/

/-- The plaquettes of the chart which contain the link `e`. -/
private def plaquettesAt (e : E) : Finset (ℕ × ℕ) :=
  (range M ×ˢ range N).filter fun p ↦ C.h p.1 p.2 = e ∨ C.v p.1 p.2 = e ∨
    C.h p.1 (p.2 + 1) = e ∨ C.v (p.1 + 1) p.2 = e

omit [Fintype E] [Fintype G] [DecidableEq G] in
/-- A link belongs to at most two plaquettes. -/
private theorem card_plaquettesAt_le {i₀ i₁ j₀ j₁ : ℕ} (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) {e : E}
    (he : e ∈ C.region i₀ i₁ j₀ j₁) : #(C.plaquettesAt e) ≤ 2 := by
  obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
  · refine (card_le_card (t := {(i, j), (i, j - 1)}) fun p hp ↦ ?_).trans card_le_two
    obtain ⟨p, q⟩ := p
    simp only [plaquettesAt, mem_filter, mem_product, mem_range] at hp
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    obtain ⟨⟨hp, hq⟩, h | h | h | h⟩ := hp
    · have := C.h_inj hp hq.le (by omega) (by omega) (by omega) h
      omega
    · exact absurd h (C.v_ne_h hp.le hq (by omega) (by omega) (by omega))
    · have := C.h_inj hp (by omega) (by omega) (by omega) (by omega) h
      omega
    · exact absurd h (C.v_ne_h (by omega) hq (by omega) (by omega) (by omega))
  · refine (card_le_card (t := {(i, j), (i - 1, j)}) fun p hp ↦ ?_).trans card_le_two
    obtain ⟨p, q⟩ := p
    simp only [plaquettesAt, mem_filter, mem_product, mem_range] at hp
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    obtain ⟨⟨hp, hq⟩, h | h | h | h⟩ := hp
    · exact absurd h (C.h_ne_v hp hq.le (by omega) (by omega) (by omega))
    · have := C.v_inj hp.le hq (by omega) (by omega) (by omega) h
      omega
    · exact absurd h (C.h_ne_v hp (by omega) (by omega) (by omega) (by omega))
    · have := C.v_inj (by omega) hq (by omega) (by omega) (by omega) h
      omega

omit [Fintype E] [Fintype G] [DecidableEq G] in
/-- Up to factors between `α²` and `β²` the weight is independent of the configuration at a link
inside the rectangle, if the Boltzmann factor is between `α ≤ 1` and `β ≥ 1`. -/
private theorem exists_independent_factor {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β)
    (hw : ∀ g, α ≤ w g ∧ w g ≤ β) {i₀ i₁ j₀ j₁ : ℕ} (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N) {e : E}
    (he : e ∈ C.region i₀ i₁ j₀ j₁) :
    ∃ V : (E → G) → ℝ, (∀ ω ω', (∀ e' ≠ e, ω e' = ω' e') → V ω = V ω') ∧ (∀ ω, 0 ≤ V ω) ∧
      ∀ ω, α ^ 2 * V ω ≤ W ω ∧ W ω ≤ β ^ 2 * V ω := by
  have hw0 : ∀ g, 0 < w g := fun g ↦ hα.trans_le (hw g).1
  have hV0 : ∀ ω, 0 ≤ C.rest ω *
      ∏ p ∈ (range M ×ˢ range N) \ C.plaquettesAt e, w (planarHolonomy C.h C.v ω p.1 p.2) :=
    fun ω ↦ mul_nonneg (C.rest_pos ω).le (prod_nonneg fun _ _ ↦ (hw0 _).le)
  refine ⟨fun ω ↦ C.rest ω *
    ∏ p ∈ (range M ×ˢ range N) \ C.plaquettesAt e, w (planarHolonomy C.h C.v ω p.1 p.2),
    fun ω ω' h ↦ ?_, hV0, fun ω ↦ ?_⟩
  · have hrest : C.rest ω = C.rest ω' := C.rest_congr_region hi₁ hj₁ fun e' he' ↦
      h e' fun h' ↦ he' (h' ▸ he)
    beta_reduce
    rw [hrest]
    refine congrArg _ (prod_congr rfl fun p hp ↦ congrArg w ?_)
    simp only [plaquettesAt, mem_sdiff, mem_filter, not_and, not_or] at hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp.2 hp.1
    rw [planarHolonomy, planarHolonomy, h _ h₁, h _ h₂, h _ h₃, h _ h₄]
  · have hsplit : W ω = (∏ p ∈ C.plaquettesAt e, w (planarHolonomy C.h C.v ω p.1 p.2)) *
        (C.rest ω * ∏ p ∈ (range M ×ˢ range N) \ C.plaquettesAt e,
          w (planarHolonomy C.h C.v ω p.1 p.2)) := by
      have hsub : C.plaquettesAt e ⊆ range M ×ˢ range N := filter_subset _ _
      rw [C.weight_eq, ← prod_sdiff hsub]
      ring
    have hcard := C.card_plaquettesAt_le hi₁ hj₁ he
    have hlow : α ^ 2 ≤ ∏ p ∈ C.plaquettesAt e, w (planarHolonomy C.h C.v ω p.1 p.2) :=
      (pow_le_pow_of_le_one hα.le hα1 hcard).trans ((prod_const α).symm.le.trans
        (prod_le_prod₀ (fun _ _ ↦ hα.le) fun _ _ ↦ (hw _).1))
    have hupp : ∏ p ∈ C.plaquettesAt e, w (planarHolonomy C.h C.v ω p.1 p.2) ≤ β ^ 2 :=
      ((prod_le_prod₀ (fun _ _ ↦ (hw0 _).le) fun _ _ ↦ (hw _).2).trans
        (prod_const β).le).trans (pow_le_pow_right₀ hβ1 hcard)
    rw [hsplit]
    exact ⟨mul_le_mul_of_nonneg_right hlow (hV0 ω), mul_le_mul_of_nonneg_right hupp (hV0 ω)⟩

omit [Fintype E] [Fintype G] [DecidableEq G] in
private theorem card_region_le {i₀ i₁ j₀ j₁ L : ℕ} (hi : i₁ ≤ i₀ + L) (hj : j₁ ≤ j₀ + L) :
    #(C.region i₀ i₁ j₀ j₁) ≤ 2 * L ^ 2 := by
  have h₁ : #((Ico i₀ i₁ ×ˢ Ioo j₀ j₁).image fun p ↦ C.h p.1 p.2) ≤ L * L :=
    card_image_le.trans (by
      rw [card_product, Nat.card_Ico, Nat.card_Ioo]
      exact Nat.mul_le_mul (by omega) (by omega))
  have h₂ : #((Ioo i₀ i₁ ×ˢ Ico j₀ j₁).image fun p ↦ C.v p.1 p.2) ≤ L * L :=
    card_image_le.trans (by
      rw [card_product, Nat.card_Ico, Nat.card_Ioo]
      exact Nat.mul_le_mul (by omega) (by omega))
  refine (card_union_le _ _).trans ?_
  nlinarith

/-- **Small rectangles have a gap**, uniformly in the rest of the system. -/
private theorem hasHeatBathGap_region_of_le {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β)
    (hw : ∀ g, α ≤ w g ∧ w g ≤ β) {i₀ i₁ j₀ j₁ L : ℕ} (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N)
    (hi : i₁ ≤ i₀ + L) (hj : j₁ ≤ j₀ + L) :
    HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) (((α ^ 2 / β ^ 2) ^ 2) ^ (2 * L ^ 2)) := by
  have hαβ : α ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hα.le (hα1.trans hβ1) 2
  have hβ : 0 < β := one_pos.trans_le hβ1
  refine (hasHeatBathGap_pow_card (C.weight_pos fun g ↦ hα.trans_le (hw g).1) (pow_pos hα 2) hαβ
    _ fun e he ↦ C.exists_independent_factor hα hα1 hβ1 hw hi₁ hj₁ he).mono ?_
  exact pow_le_pow_of_le_one (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hαβ)) (C.card_region_le hi hj)

/-! ### Bisection -/

omit [Fintype G] [DecidableEq G] [Fintype E] in
private theorem disjoint_region {i₀ i₁ i₀' i₁' j₀ j₁ : ℕ} (h : i₁ ≤ i₀') (hi : i₁' ≤ M)
    (hi' : i₁ ≤ M) (hj₁ : j₁ ≤ N) :
    Disjoint (C.region i₀ i₁ j₀ j₁) (C.region i₀' i₁' j₀ j₁) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ := C.exists_of_mem_region he
  · rw [C.h_mem_region hi hj₁ (by omega) (by omega)] at he'
    omega
  · rw [C.v_mem_region hi hj₁ (by omega) (by omega)] at he'
    omega

/-- **One bisection.** If the rectangles of width at most `L` and height at most `H` have gap `c`,
those of width at most `L'` and height at most `H` have gap `c (1 - δ) s / (s + 1)`, where
`L' + s ℓ ≤ 2 L` and `δ` bounds the error of the two-region estimate for overlaps of width `ℓ`. -/
private theorem hasHeatBathGap_region_step (hw : ∀ g, 0 < w g) {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hest : ∀ i₀ i₁ j₀ j₁ c c' : ℕ,
      i₀ ≤ c → c < c' → c' ≤ i₁ → i₁ ≤ M → j₀ < j₁ → j₁ ≤ N →
        ‖condProj W (keep (C.region c i₁ j₀ j₁)) * condProj W (keep (C.region i₀ c' j₀ j₁)) -
          condProj W (keep (C.region i₀ i₁ j₀ j₁))‖ ≤ K * ρ ^ ((c' - c) * (j₁ - j₀) - 1))
    {L L' H s ℓ : ℕ} (hℓ : 0 < ℓ) (hLL' : L ≤ L') (hL : L' + s * ℓ ≤ 2 * L)
    (hδ : K * ρ ^ (ℓ - 1) ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (hgap : ∀ i₀ i₁ j₀ j₁, i₁ ≤ M → j₁ ≤ N → i₁ ≤ i₀ + L → j₁ ≤ j₀ + H →
      HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) c) {i₀ i₁ j₀ j₁ : ℕ} (hi₁ : i₁ ≤ M) (hj₁ : j₁ ≤ N)
    (hi : i₁ ≤ i₀ + L') (hj : j₁ ≤ j₀ + H) :
    HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) (c * (1 - K * ρ ^ (ℓ - 1)) * (s / (s + 1))) := by
  have hW := C.weight_pos hw
  rcases Nat.lt_or_ge j₀ j₁ with hjj | hjj
  swap
  · -- the rectangle has no plaquettes
    have hempty : C.region i₀ i₁ j₀ j₁ = ∅ := by
      rw [region, Ioo_eq_empty (by omega), Ico_eq_empty (a := j₀) (by omega)]
      simp
    intro v
    rw [hempty, variance_empty hW, mul_zero, sum_empty]
  rcases Nat.lt_or_ge (i₀ + L) i₁ with hii | hii
  swap
  · refine (hgap i₀ i₁ j₀ j₁ hi₁ hj₁ hii hj).mono ?_
    have h₁ : (s : ℝ) / (s + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h₂ : 1 - K * ρ ^ (ℓ - 1) ≤ 1 := by
      have : 0 ≤ K * ρ ^ (ℓ - 1) := by positivity
      linarith
    exact (mul_le_of_le_one_right (mul_nonneg hc (sub_nonneg.mpr hδ)) h₁).trans
      (mul_le_of_le_one_right hc h₂)
  -- the overlaps are `[a t, a t + ℓ]`
  set a : ℕ → ℕ := fun t ↦ i₀ + (L' - L) + t * ℓ with ha
  have hat : ∀ t < s, a t + ℓ ≤ i₀ + L := fun t ht ↦ by
    have : (t + 1) * ℓ ≤ s * ℓ := Nat.mul_le_mul_right ℓ ht
    rw [Nat.succ_mul] at this
    simp only [ha]
    omega
  have hai : ∀ t, i₀ ≤ a t := fun t ↦ by simp only [ha]; omega
  have hai₁ : ∀ t, i₁ ≤ a t + L := fun t ↦ by simp only [ha]; omega
  refine HasHeatBathGap.of_bisections hW hc (fun t ↦ C.region i₀ (a t + ℓ) j₀ j₁)
    (fun t ↦ C.region (a t) i₁ j₀ j₁) (fun t ht ↦ ?_) (fun t ht t' ht' hne ↦ ?_) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have := hat t ht
    exact C.region_union (hai t) (by omega) (by omega) hi₁ hj₁
  · have h₁ := hat t ht
    have h₂ := hat t' ht'
    rw [C.region_inter (hai t) (by omega) hi₁ hj₁, C.region_inter (hai t') (by omega) hi₁ hj₁]
    have hmono : ∀ {t t' : ℕ}, t < t' → a t + ℓ ≤ a t' := fun {t t'} h ↦ by
      have : (t + 1) * ℓ ≤ t' * ℓ := Nat.mul_le_mul_right ℓ h
      rw [Nat.succ_mul] at this
      simp only [ha]
      omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact C.disjoint_region (hmono h) (by omega) (by omega) hj₁
    · exact (C.disjoint_region (hmono h) (by omega) (by omega) hj₁).symm
  · have h₁ := hat t ht
    refine (hest i₀ i₁ j₀ j₁ (a t) (a t + ℓ) (hai t) (by omega) (by omega) hi₁ hjj hj₁).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ hρ1.le ?_) hK
    have : ℓ * 1 ≤ ℓ * (j₁ - j₀) := Nat.mul_le_mul_left ℓ (by omega)
    rw [Nat.add_sub_cancel_left]
    omega
  · have h₁ := hat t ht
    exact hgap _ _ _ _ (by omega) hj₁ h₁ hj
  · exact hgap _ _ _ _ hi₁ hj₁ (hai₁ t) hj

end PlanarChart

/-! ### The scales -/

/-- An exponentially small quantity is less than `1 / (2 (k + 2)²)` after a shift. -/
private theorem exists_shift {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ n₀ : ℕ, ∀ a ≥ n₀, ∀ k : ℕ, K * ρ ^ (k + a - 1) * (2 * (k + 2) ^ 2) ≤ 1 := by
  have hlim : Tendsto (fun n : ℕ ↦ 18 * K * ((n : ℝ) ^ 2 * ρ ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (by rwa [abs_of_nonneg hρ] : |ρ| < 1)).const_mul (18 * K)
    rwa [mul_zero] at this
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlim.eventually_le_const one_pos)
  refine ⟨n₁ + 2, fun a ha k ↦ ?_⟩
  refine le_trans ?_ (hn₁ (k + a - 1) (by omega))
  have hle : ((k : ℝ) + 2) ≤ 3 * ((k + a - 1 : ℕ) : ℝ) := by
    have : k + 2 ≤ 3 * (k + a - 1) := by omega
    exact_mod_cast this
  have hsq : ((k : ℝ) + 2) ^ 2 ≤ 9 * ((k + a - 1 : ℕ) : ℝ) ^ 2 := by
    calc ((k : ℝ) + 2) ^ 2 ≤ (3 * ((k + a - 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = _ := by ring
  have h0 : 0 ≤ K * ρ ^ (k + a - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq h0]

/-- The sides `L_k` of the rectangles, with `L_{k+1} = 2 L_k - 2 (k + 2)² (k + a)`. -/
private def side (a k : ℕ) : ℕ :=
  2 ^ k + 2 * (k ^ 3 + (a + 7) * k ^ 2 + (6 * a + 21) * k + (11 * a + 29))

private theorem side_succ (a k : ℕ) :
    side a (k + 1) + 2 * (k + 2) ^ 2 * (k + a) = 2 * side a k := by
  simp only [side, pow_succ]
  ring

private theorem side_le_succ (a k : ℕ) : side a k ≤ side a (k + 1) := by
  have h := side_succ a k
  have h' : 2 * (k + 2) ^ 2 * (k + a) ≤ side a k := by
    simp only [side]
    nlinarith [Nat.zero_le (2 ^ k), Nat.zero_le (k ^ 2), Nat.zero_le (a * k), Nat.zero_le k]
  omega

private theorem le_side (a k : ℕ) : k ≤ side a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.le_add_right _ _)

/-- The factor lost in the first `k` steps, in one direction. -/
private noncomputable def loss (k : ℕ) : ℝ :=
  (k + 2) / (2 * (k + 1))

private theorem loss_pos (k : ℕ) : 0 < loss k := by
  rw [loss]
  positivity

private theorem half_le_loss (k : ℕ) : 1 / 2 ≤ loss k := by
  rw [loss, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

private theorem loss_succ_le {δ : ℝ} (k : ℕ) (hδ : δ * (2 * (k + 2) ^ 2) ≤ 1) :
    loss (k + 1) ≤ loss k * (1 - δ) * (((2 * (k + 2) ^ 2 : ℕ) : ℝ) /
      (((2 * (k + 2) ^ 2 : ℕ) : ℝ) + 1)) := by
  set x : ℝ := (k : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by rw [hx]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hcast : ((2 * (k + 2) ^ 2 : ℕ) : ℝ) = 2 * x ^ 2 := by push_cast; rw [hx]
  have hl : loss k = x / (2 * (x - 1)) := by rw [loss, hx]; congr 1; ring
  have hl' : loss (k + 1) = (x + 1) / (2 * x) := by
    rw [loss, hx]; push_cast; congr 1 <;> ring
  rw [hcast, hl, hl']
  have hδ' : 1 - 1 / (2 * x ^ 2) ≤ 1 - δ := by
    have : δ ≤ 1 / (2 * x ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact hδ
    linarith
  have hx1 : 0 < x - 1 := by linarith
  calc (x + 1) / (2 * x) ≤ x / (2 * (x - 1)) * (1 - 1 / (2 * x ^ 2)) *
        (2 * x ^ 2 / (2 * x ^ 2 + 1)) := by
        rw [show x / (2 * (x - 1)) * (1 - 1 / (2 * x ^ 2)) * (2 * x ^ 2 / (2 * x ^ 2 + 1)) =
          x * (2 * x ^ 2 - 1) / (2 * (x - 1) * (2 * x ^ 2 + 1)) by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    _ ≤ _ := by gcongr

/-! ### The gap -/

/-- **A gap at every coupling in two space-time dimensions.** Let `G` be a finite gauge group and
`w` a positive class function on `G`. There is `γ > 0`, depending on `w` only, such that for the
links inside every rectangle of plaquettes with the Boltzmann factor `w`, in every finite system,
the heat-bath operator has the gap `γ`,
```
γ (1 - P_R) ≤ ∑ e ∈ R, (1 - P_{e}),
```
uniformly in the size and the shape of the rectangle, the configuration on its boundary and the rest
of the system. A torus is `LGT.exists_forall_hasHeatBathGap_torus`. -/
theorem exists_forall_hasHeatBathGap_region.{u, v} {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {w : G → ℝ} (hw : ∀ g, 0 < w g) (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (E : Type v) [Fintype E] [DecidableEq E] (W : (E → G) → ℝ) (M N : ℕ)
      (C : PlanarChart W w M N) (i₀ i₁ j₀ j₁ : ℕ), i₁ ≤ M → j₁ ≤ N →
        HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) γ := by
  -- the two-region estimate for rectangles side by side and on top of each other
  have hclass' : ∀ g h, (fun g ↦ w g⁻¹) (h * g * h⁻¹) = (fun g ↦ w g⁻¹) g := fun g h ↦ by
    have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
    beta_reduce
    rw [this, hclass]
  obtain ⟨K₁, ρ₁, hK₁, hρ₁, hρ₁1, hest₁⟩ :=
    exists_forall_norm_condProj_region_le.{u, v} hw hclass
  obtain ⟨K₂, ρ₂, hK₂, hρ₂, hρ₂1, hest₂⟩ :=
    exists_forall_norm_condProj_region_le.{u, v} (w := fun g ↦ w g⁻¹) (fun g ↦ hw _) hclass'
  obtain ⟨n₁, hn₁⟩ := exists_shift hK₁ hρ₁ hρ₁1
  obtain ⟨n₂, hn₂⟩ := exists_shift hK₂ hρ₂ hρ₂1
  set a := max (max n₁ n₂) 1 with ha
  have hδ₁ := hn₁ a ((le_max_left _ _).trans (le_max_left _ _))
  have hδ₂ := hn₂ a ((le_max_right _ _).trans (le_max_left _ _))
  have ha1 : 1 ≤ a := le_max_right _ _
  have hδle : ∀ {δ : ℝ} (k : ℕ), 0 ≤ δ → δ * (2 * ((k : ℝ) + 2) ^ 2) ≤ 1 → δ ≤ 1 :=
    fun {δ} k h0 h ↦ by nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  -- bounds of the Boltzmann factor
  obtain ⟨g₀, hg₀⟩ := Finite.exists_min w
  obtain ⟨g₁, hg₁⟩ := Finite.exists_max w
  set α := min (w g₀) 1 with hα
  set β := max (w g₁) 1 with hβ
  have hα0 : 0 < α := lt_min (hw g₀) one_pos
  have hβ1 : 1 ≤ β := le_max_right _ _
  have hαβ : ∀ g, α ≤ w g ∧ w g ≤ β := fun g ↦
    ⟨(min_le_left _ _).trans (hg₀ g), (hg₁ g).trans (le_max_left _ _)⟩
  set γ₀ := ((α ^ 2 / β ^ 2) ^ 2) ^ (2 * side a 0 ^ 2) with hγ₀
  have hγ₀0 : 0 < γ₀ := by positivity
  refine ⟨γ₀ / 4, by positivity, fun E _ _ W M N C ↦ ?_⟩
  have hscale : ∀ k i₀ i₁ j₀ j₁, i₁ ≤ M → j₁ ≤ N → i₁ ≤ i₀ + side a k → j₁ ≤ j₀ + side a k →
      HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) (γ₀ * loss k * loss k) := by
    intro k
    induction k with
    | zero =>
      intro i₀ i₁ j₀ j₁ hi₁ hj₁ hi hj
      have hl : loss 0 = 1 := by norm_num [loss]
      rw [hl, mul_one, mul_one]
      exact C.hasHeatBathGap_region_of_le hα0 (min_le_right _ _) hβ1 hαβ hi₁ hj₁ hi hj
    | succ k ih =>
      have hL := (side_succ a k).le
      have hl := (loss_pos k).le
      have hl' := (loss_pos (k + 1)).le
      -- larger width
      have hwide : ∀ i₀ i₁ j₀ j₁, i₁ ≤ M → j₁ ≤ N → i₁ ≤ i₀ + side a (k + 1) →
          j₁ ≤ j₀ + side a k →
            HasHeatBathGap W (C.region i₀ i₁ j₀ j₁) (γ₀ * loss k * loss (k + 1)) := by
        intro i₀ i₁ j₀ j₁ hi₁ hj₁ hi hj
        refine (C.hasHeatBathGap_region_step hw hK₁ hρ₁ hρ₁1 (hest₁ E W M N C)
          (by omega : 0 < k + a) (side_le_succ a k) hL
          (hδle k (by positivity) (hδ₁ k)) (by positivity) ih hi₁ hj₁ hi hj).mono ?_
        have := mul_le_mul_of_nonneg_left (loss_succ_le k (hδ₁ k))
          (by positivity : 0 ≤ γ₀ * loss k)
        linarith
      -- larger height, by reflection in the diagonal
      intro i₀ i₁ j₀ j₁ hi₁ hj₁ hi hj
      rw [← C.region_transpose hclass]
      refine ((C.transpose hclass).hasHeatBathGap_region_step (fun g ↦ hw _) hK₂ hρ₂ hρ₂1
        (hest₂ E W N M (C.transpose hclass)) (by omega : 0 < k + a) (side_le_succ a k) hL
        (hδle k (by positivity) (hδ₂ k)) (by positivity) (fun j₀ j₁ i₀ i₁ hj₁ hi₁ hj hi ↦ ?_)
        hj₁ hi₁ hj hi).mono (c := γ₀ * loss k * loss (k + 1) * (1 - K₂ * ρ₂ ^ (k + a - 1)) *
          (((2 * (k + 2) ^ 2 : ℕ) : ℝ) / (((2 * (k + 2) ^ 2 : ℕ) : ℝ) + 1))) ?_
      · rw [C.region_transpose hclass]
        exact hwide i₀ i₁ j₀ j₁ hi₁ hj₁ hi hj
      · have := mul_le_mul_of_nonneg_left (loss_succ_le k (hδ₂ k))
          (by positivity : 0 ≤ γ₀ * loss (k + 1))
        linarith
  intro i₀ i₁ j₀ j₁ hi₁ hj₁
  have h₁ := le_side a (max i₁ j₁)
  have h₂ := le_max_left i₁ j₁
  have h₃ := le_max_right i₁ j₁
  refine (hscale (max i₁ j₁) i₀ i₁ j₀ j₁ hi₁ hj₁ (by omega) (by omega)).mono ?_
  have := half_le_loss (max i₁ j₁)
  nlinarith [mul_le_mul this this (by norm_num) (loss_pos _).le]

end LGT
