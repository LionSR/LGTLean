/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxEigenvalues

/-!
# The sector of the ground state under a perturbation that does not close the gap

Let `H_t = D + t A`, `0 ≤ t ≤ 1`, on a space with a basis `b`, `D ≥ 0`, `A` symmetric and bounded in
the inner product in which `b` is orthonormal, and let `P` be an orthogonal projection that commutes
with `D` and `A`. Assume that `D` has a vector of energy zero in the range of `P`, and that for
every `t` the second min–max value of `H_t` is above the first by at least `δ > 0`. Then the range
of `P` contains the ground state of `H_1`:

* the lowest min–max value of `H_1` on the range of `P` is the one on the whole space
  (`ManyBody.minMaxValueOn_range_eq`);
* on the kernel of `P` the energy is at least this value plus `δ`
  (`ManyBody.add_mul_le_re_basisInner_of_projection`).

*Proof.* Because of the gap, trial vectors of energy below `E₀(t) + δ` cannot exist both in the
range and in the kernel. The kernel has none at `t = 0`. The infimum `E₀(t)` and the energies are
Lipschitz in `t`, so the kernel cannot have one after a small step in `t` either.

The use is a ground state with a symmetry: `P` is the projection on the invariant vectors. No
estimate of the overlap with the ground state of `D` is needed.

This file mentions no gauge theory and belongs in QICLean.
-/

open scoped InnerProductSpace lp
open LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

theorem re_basisInner_self (x : M) : (basisInner b x x).re = ‖toL2 b x‖ ^ 2 := by
  rw [← inner_toL2]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem re_basisInner_self_nonneg (x : M) : 0 ≤ (basisInner b x x).re := by
  rw [re_basisInner_self]
  positivity

theorem re_basisInner_self_pos {x : M} (hx : x ≠ 0) : 0 < (basisInner b x x).re := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, b.repr x k ≠ 0 := by
    by_contra! h
    exact hx (b.repr.injective (Finsupp.ext fun k ↦ by simpa using h k))
  exact lt_of_lt_of_le (by positivity) (norm_repr_sq_le (b := b) x k)

/-- A bound depends on the inner product only and not on the orthonormal basis. -/
theorem IsL2Bounded.of_basisInner_eq {κ' : Type*} {b' : Module.Basis κ' ℂ M}
    (h : basisInner b' = basisInner b) {A : Module.End ℂ M} {K : ℝ} (hA : IsL2Bounded b A K) :
    IsL2Bounded b' A K := by
  have hn : ∀ x, ‖toL2 b' x‖ = ‖toL2 b x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← re_basisInner_self, ← re_basisInner_self, h]
  intro x
  rw [hn, hn]
  exact hA x

/-- The quadratic form of a bounded operator is bounded. -/
theorem IsL2Bounded.abs_re_basisInner_le {A : Module.End ℂ M} {K : ℝ} (hA : IsL2Bounded b A K)
    (x : M) : |(basisInner b x (A x)).re| ≤ K * (basisInner b x x).re := by
  rw [re_basisInner_self, ← inner_toL2]
  calc _ ≤ ‖⟪toL2 b x, toL2 b (A x)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖toL2 b x‖ * ‖toL2 b (A x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖toL2 b x‖ * (K * ‖toL2 b x‖) := by gcongr; exact hA x
    _ = _ := by ring

variable {H : Module.End ℂ M} {L : Submodule ℂ M}

/-- A trial vector gives a Rayleigh bound at level zero. -/
theorem mem_minMaxBoundsOn_zero_of_le {x : M} (hx : x ∈ L) (h0 : x ≠ 0) {e : ℝ}
    (h : (basisInner b x (H x)).re ≤ e * (basisInner b x x).re) : e ∈ minMaxBoundsOn b H L 0 := by
  refine ⟨Submodule.span ℂ {x}, (Submodule.span_singleton_le_iff_mem _ _).mpr hx,
    finrank_span_singleton h0, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have h1 : ∀ z, basisInner b (c • x) (c • z) = ((‖c‖ ^ 2 : ℝ) : ℂ) * basisInner b x z := fun z ↦ by
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj']
    push_cast
    rfl
  rw [H.map_smul, h1, h1, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  nlinarith [sq_nonneg ‖c‖]

/-- A lower bound on the quadratic form is a lower bound of the Rayleigh bounds. -/
theorem le_of_mem_minMaxBoundsOn {c : ℝ}
    (hc : ∀ x ∈ L, c * (basisInner b x x).re ≤ (basisInner b x (H x)).re) {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBoundsOn b H L k) : c ≤ e := by
  obtain ⟨W, hWL, hW, hWe⟩ := he
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : W)
  have h0 : x ≠ 0 := fun h ↦ hne (Subtype.ext h)
  exact le_of_mul_le_mul_right ((hc x (hWL hx)).trans (hWe x hx)) (re_basisInner_self_pos h0)

/-- **The variational principle**: the lowest min–max value bounds the quadratic form, if the form
is bounded below. -/
theorem minMaxValueOn_zero_mul_le {c : ℝ}
    (hc : ∀ x ∈ L, c * (basisInner b x x).re ≤ (basisInner b x (H x)).re) {x : M} (hx : x ∈ L) :
    minMaxValueOn b H L 0 * (basisInner b x x).re ≤ (basisInner b x (H x)).re := by
  by_cases h0 : x = 0
  · simp [h0]
  have hpos := re_basisInner_self_pos (b := b) h0
  rw [← le_div_iff₀ hpos]
  exact csInf_le ⟨c, fun e he ↦ le_of_mem_minMaxBoundsOn hc he⟩
    (mem_minMaxBoundsOn_zero_of_le hx h0 (div_mul_cancel₀ _ hpos.ne').ge)

/-- Every number above the lowest min–max value is above the energy of a trial vector. -/
theorem exists_re_basisInner_le_of_lt (hL : (minMaxBoundsOn b H L 0).Nonempty) {e : ℝ}
    (he : minMaxValueOn b H L 0 < e) :
    ∃ x ∈ L, x ≠ 0 ∧ (basisInner b x (H x)).re ≤ e * (basisInner b x x).re := by
  obtain ⟨e', ⟨W, hWL, hW, hWe⟩, hlt⟩ := exists_lt_of_csInf_lt hL he
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : W)
  refine ⟨x, hWL hx, fun h ↦ hne (Subtype.ext h), (hWe x hx).trans ?_⟩
  gcongr
  exact re_basisInner_self_nonneg x

/-- The Rayleigh bounds of an operator plus a real number. -/
theorem add_mem_minMaxBoundsOn_iff {c e : ℝ} {k : ℕ} :
    e + c ∈ minMaxBoundsOn b ((c : ℂ) • 1 + H) L k ↔ e ∈ minMaxBoundsOn b H L k := by
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul, add_mul, add_comm (c * _), add_le_add_iff_right]

/-- The min–max values of an operator plus a real number. -/
theorem minMaxValueOn_smul_one_add {c : ℝ} {k : ℕ} (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hbdd : BddBelow (minMaxBoundsOn b H L k)) :
    minMaxValueOn b ((c : ℂ) • 1 + H) L k = minMaxValueOn b H L k + c := by
  have h1 : minMaxBoundsOn b ((c : ℂ) • 1 + H) L k =
      OrderIso.addRight c '' minMaxBoundsOn b H L k := by
    ext e
    constructor
    · intro he
      refine ⟨e - c, add_mem_minMaxBoundsOn_iff.1 (by rwa [sub_add_cancel]), ?_⟩
      simp
    · rintro ⟨e', he', rfl⟩
      exact add_mem_minMaxBoundsOn_iff.2 he'
  rw [minMaxValueOn, h1, ← OrderIso.map_csInf' _ hne hbdd]
  rfl

section Projection

variable {P : Module.End ℂ M} (hP : IsAdjoint b P P) (hP2 : P * P = P)

include hP in
/-- The range and the kernel of the projection do not mix. -/
theorem basisInner_eq_zero_of_projection (hH : Commute P H) {x y : M} (hx : P x = x)
    (hy : P y = 0) : basisInner b x (H y) = 0 ∧ basisInner b y (H x) = 0 ∧
      basisInner b x y = 0 ∧ basisInner b y x = 0 := by
  have hc : ∀ z, P (H z) = H (P z) := fun z ↦ LinearMap.congr_fun hH.eq z
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hx, hP, hc, hy, map_zero, map_zero]
  · rw [← hx, ← hc, ← hP, hy, map_zero, LinearMap.zero_apply]
  · rw [← hx, hP, hy, map_zero]
  · rw [← hx, ← hP, hy, map_zero, LinearMap.zero_apply]

include hP in
/-- The energy of a sum of vectors of the range and of the kernel is the sum of the energies. -/
theorem re_basisInner_add_of_projection (hH : Commute P H) {x y : M} (hx : P x = x)
    (hy : P y = 0) : (basisInner b (x + y) (H (x + y))).re =
      (basisInner b x (H x)).re + (basisInner b y (H y)).re := by
  obtain ⟨h1, h2, -, -⟩ := basisInner_eq_zero_of_projection hP hH hx hy
  rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, add_zero,
    zero_add, Complex.add_re]

include hP in
/-- Two trial vectors, one in the range and one in the kernel, give a Rayleigh bound at level
one. -/
theorem mem_minMaxBoundsOn_one_of_projection (hH : Commute P H) {x y : M} (hx : P x = x)
    (hy : P y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) {e : ℝ}
    (hex : (basisInner b x (H x)).re ≤ e * (basisInner b x x).re)
    (hey : (basisInner b y (H y)).re ≤ e * (basisInner b y y).re) :
    e ∈ minMaxBoundsOn b H ⊤ 1 := by
  have hli : LinearIndependent ℂ ![x, y] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have h1 := congrArg P hst
    rw [map_add, map_smul, map_smul, hx, hy, smul_zero, add_zero, map_zero] at h1
    have h2 : s = 0 := (smul_eq_zero.1 h1).resolve_right hx0
    rw [h2, zero_smul, zero_add] at hst
    exact ⟨h2, (smul_eq_zero.1 hst).resolve_right hy0⟩
  refine ⟨Submodule.span ℂ (Set.range ![x, y]), le_top, ?_, fun z hz ↦ ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  · rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at hz
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hz
    have h1 : ∀ (c : ℂ) (u w : M),
        (basisInner b (c • u) (c • w)).re = ‖c‖ ^ 2 * (basisInner b u w).re := fun c u w ↦ by
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hs : P (s • x) = s • x := by rw [map_smul, hx]
    have ht : P (t • y) = 0 := by rw [map_smul, hy, smul_zero]
    have h2 := re_basisInner_add_of_projection hP hH hs ht
    have h3 := re_basisInner_add_of_projection (H := 1) hP (Commute.one_right P) hs ht
    simp only [one_apply_eq_self] at h3
    rw [h2, h3, H.map_smul, H.map_smul, h1, h1, h1, h1]
    nlinarith [sq_nonneg ‖s‖, sq_nonneg ‖t‖]

include hP hP2 in
/-- If the energies on the kernel and on the range are at least `e`, all are. -/
theorem mul_le_re_basisInner_of_projection (hH : Commute P H) {e : ℝ}
    (hx : ∀ x, P x = x → e * (basisInner b x x).re ≤ (basisInner b x (H x)).re)
    (hy : ∀ y, P y = 0 → e * (basisInner b y y).re ≤ (basisInner b y (H y)).re) (z : M) :
    e * (basisInner b z z).re ≤ (basisInner b z (H z)).re := by
  have h1 : P (P z) = P z := LinearMap.congr_fun hP2 z
  have h2 : P (z - P z) = 0 := by rw [map_sub, h1, sub_self]
  have h3 := re_basisInner_add_of_projection hP hH h1 h2
  have h4 := re_basisInner_add_of_projection (H := 1) hP (Commute.one_right P) h1 h2
  simp only [one_apply_eq_self, add_sub_cancel] at h3 h4
  rw [h3, h4, mul_add]
  exact add_le_add (hx _ h1) (hy _ h2)

variable {D A : Module.End ℂ M} {K δ : ℝ}

/-- **Energies on the kernel are above the gap.** Let `D ≥ 0` and the bounded symmetric `A` commute
with the orthogonal projection `P`, let `D` have a vector of energy zero in the range of `P`, and
let `D + t A` have a gap of at least `δ > 0` between the first two min–max values for all
`0 ≤ t ≤ 1`. Then on the kernel of `P` the energies of `D + A` are at least `E₀ + δ`. -/
theorem add_mul_le_re_basisInner_of_projection (hP : IsAdjoint b P P) (hP2 : P * P = P)
    (hPD : Commute P D) (hPA : Commute P A) (hD : ∀ x, 0 ≤ (basisInner b x (D x)).re)
    (hK : 0 ≤ K) (hA : IsL2Bounded b A K) {x₀ : M} (hx₀ : P x₀ = x₀) (hne : x₀ ≠ 0)
    (h0 : D x₀ = 0) (hδ : 0 < δ)
    (hgap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ e ∈ minMaxBoundsOn b (D + (t : ℂ) • A) ⊤ 1,
      minMaxValueOn b (D + (t : ℂ) • A) ⊤ 0 + δ ≤ e) {y : M} (hy : P y = 0) :
    (minMaxValueOn b (D + A) ⊤ 0 + δ) * (basisInner b y y).re ≤
      (basisInner b y ((D + A) y)).re := by
  set H : ℝ → Module.End ℂ M := fun t ↦ D + (t : ℂ) • A with hH
  set m : ℝ → ℝ := fun t ↦ minMaxValueOn b (H t) ⊤ 0 with hm
  have hPH : ∀ t, Commute P (H t) := fun t ↦ hPD.add_right (hPA.smul_right _)
  -- The energies are Lipschitz.
  have hlip : ∀ s t x, (basisInner b x (H s x)).re ≤
      (basisInner b x (H t x)).re + K * |s - t| * (basisInner b x x).re := fun s t x ↦ by
    have h1 := abs_le.1 (hA.abs_re_basisInner_le x)
    have h2 : (basisInner b x (H s x)).re =
        (basisInner b x (H t x)).re + (s - t) * (basisInner b x (A x)).re := by
      simp only [hH, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul]
      ring
    have h3 : (s - t) * (basisInner b x (A x)).re ≤
        |s - t| * |(basisInner b x (A x)).re| := by
      rw [← abs_mul]
      exact le_abs_self _
    rw [h2]
    have h4 := mul_le_mul_of_nonneg_left (hA.abs_re_basisInner_le x) (abs_nonneg (s - t))
    linarith
  have hlow : ∀ t x, x ∈ (⊤ : Submodule ℂ M) →
      -(K * |t|) * (basisInner b x x).re ≤ (basisInner b x (H t x)).re := fun t x _ ↦ by
    have h1 := hlip 0 t x
    have h2 := hD x
    have h3 : H 0 x = D x := by simp [hH]
    rw [h3, zero_sub, abs_neg] at h1
    linarith
  have hnon : ∀ t, (minMaxBoundsOn b (H t) ⊤ 0).Nonempty := fun t ↦
    minMaxBoundsOn_nonempty le_top (finrank_span_singleton (K := ℂ) hne)
  have hmle : ∀ t x, m t * (basisInner b x x).re ≤ (basisInner b x (H t x)).re := fun t x ↦
    minMaxValueOn_zero_mul_le (hlow t) Submodule.mem_top
  have hmlip : ∀ s t, m t - K * |s - t| ≤ m s := fun s t ↦ by
    refine le_csInf (hnon s) fun e he ↦ le_of_mem_minMaxBoundsOn (fun x _ ↦ ?_) he
    have h1 := hmle t x
    have h2 := hlip t s x
    rw [abs_sub_comm] at h2
    linarith
  -- One step in `t`.
  let far : ℝ → Prop := fun t ↦
    ∀ y, P y = 0 → (m t + δ) * (basisInner b y y).re ≤ (basisInner b y (H t y)).re
  have hstep : ∀ s t, 0 ≤ s → s ≤ 1 → 2 * K * |s - t| < δ → far t → far s := by
    intro s t hs0 hs1 hst ht
    by_contra hfar
    simp only [far, not_forall, not_le] at hfar
    obtain ⟨y, hy, hlt⟩ := hfar
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hlt
    -- Then the energies on the range are above the gap.
    have hrange : ∀ x, P x = x →
        (m s + δ) * (basisInner b x x).re ≤ (basisInner b x (H s x)).re := by
      intro x hx
      by_contra! hlt'
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hlt'
      have hpx := re_basisInner_self_pos (b := b) hx0
      have hpy := re_basisInner_self_pos (b := b) hy0
      set e := max ((basisInner b x (H s x)).re / (basisInner b x x).re)
        ((basisInner b y (H s y)).re / (basisInner b y y).re) with he
      have h1 := hgap s hs0 hs1 e (mem_minMaxBoundsOn_one_of_projection hP (hPH s) hx hy hx0 hy0
        ((div_le_iff₀ hpx).1 (le_max_left _ _)) ((div_le_iff₀ hpy).1 (le_max_right _ _)))
      have h2 : e < m s + δ := max_lt ((div_lt_iff₀ hpx).2 hlt') ((div_lt_iff₀ hpy).2 hlt)
      exact absurd h1 (not_le.2 h2)
    set δ' := δ - 2 * K * |s - t| with hδ'
    have hδ'0 : 0 < δ' := by linarith
    have hKs : 0 ≤ K * |s - t| := by positivity
    have hall := mul_le_re_basisInner_of_projection (e := m s + δ') hP hP2 (hPH s)
      (fun x hx ↦ le_trans (mul_le_mul_of_nonneg_right (by linarith)
        (re_basisInner_self_nonneg x)) (hrange x hx)) fun y hy ↦ by
          have h1 := ht y hy
          have h2 := hlip t s y
          rw [abs_sub_comm] at h2
          have h3 := hmlip t s
          rw [abs_sub_comm] at h3
          have h4 := mul_le_mul_of_nonneg_right h3 (re_basisInner_self_nonneg (b := b) y)
          rw [hδ']
          linarith
    have h5 : m s + δ' ≤ m s := le_csInf (hnon s) fun e he ↦
      le_of_mem_minMaxBoundsOn (fun x _ ↦ hall x) he
    linarith
  -- At `t = 0` the vector `x₀` has the lowest energy.
  have hm0 : m 0 ≤ 0 := csInf_le ⟨_, fun e he ↦ le_of_mem_minMaxBoundsOn (hlow 0) he⟩
    (mem_minMaxBoundsOn_zero_of_le (Submodule.mem_top (x := x₀)) hne (by simp [hH, h0]))
  have hfar0 : far 0 := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    have hpy := re_basisInner_self_pos (b := b) hy0
    rw [← le_div_iff₀ hpy]
    refine hgap 0 le_rfl zero_le_one _ (mem_minMaxBoundsOn_one_of_projection hP (hPH 0) hx₀ hy hne
      hy0 ?_ (div_mul_cancel₀ _ hpy.ne').ge)
    have h1 : H 0 x₀ = 0 := by simp [hH, h0]
    have h2 : H 0 y = D y := by simp [hH]
    change (basisInner b x₀ (H 0 x₀)).re ≤ _
    rw [h1, map_zero, Complex.zero_re]
    change 0 ≤ (basisInner b y (H 0 y)).re / _ * _
    rw [h2]
    exact mul_nonneg (div_nonneg (hD y) hpy.le) (re_basisInner_self_nonneg x₀)
  -- Finitely many steps.
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hind : ∀ j : ℕ, j ≤ N → far (j / N) := by
    intro j
    induction j with
    | zero =>
      intro _
      rwa [Nat.cast_zero, zero_div]
    | succ j ih =>
      intro hj
      refine hstep _ _ (by positivity) ((div_le_one hN0).2 (by exact_mod_cast hj)) ?_
        (ih (Nat.le_of_succ_le hj))
      have h1 : ((j + 1 : ℕ) : ℝ) / N - j / N = 1 / N := by
        push_cast
        ring
      rw [h1, abs_of_pos (by positivity), mul_one_div, div_lt_iff₀ hN0]
      rwa [div_lt_iff₀' hδ] at hN
  have h1 := hind N le_rfl
  rw [div_self hN0.ne'] at h1
  have h2 : H 1 = D + A := by simp [hH]
  have h3 := h1 y hy
  simp only [hm] at h3
  rwa [h2] at h3

/-- **The ground state is in the range of the projection**: under the same assumptions the lowest
min–max value of `D + A` on the range of `P` is the one on the whole space. -/
theorem minMaxValueOn_range_eq (hP : IsAdjoint b P P) (hP2 : P * P = P)
    (hPD : Commute P D) (hPA : Commute P A) (hD : ∀ x, 0 ≤ (basisInner b x (D x)).re)
    (hK : 0 ≤ K) (hA : IsL2Bounded b A K) {x₀ : M} (hx₀ : P x₀ = x₀) (hne : x₀ ≠ 0)
    (h0 : D x₀ = 0) (hδ : 0 < δ)
    (hgap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ e ∈ minMaxBoundsOn b (D + (t : ℂ) • A) ⊤ 1,
      minMaxValueOn b (D + (t : ℂ) • A) ⊤ 0 + δ ≤ e) :
    minMaxValueOn b (D + A) (LinearMap.range P) 0 = minMaxValueOn b (D + A) ⊤ 0 := by
  have hmem : ∀ x, x ∈ LinearMap.range P ↔ P x = x := fun x ↦
    ⟨by rintro ⟨z, rfl⟩; exact LinearMap.congr_fun hP2 z, fun h ↦ ⟨x, h⟩⟩
  have hlow : ∀ x ∈ (⊤ : Submodule ℂ M),
      -K * (basisInner b x x).re ≤ (basisInner b x ((D + A) x)).re := fun x _ ↦ by
    have h1 := (abs_le.1 (hA.abs_re_basisInner_le x)).1
    have h2 := hD x
    rw [LinearMap.add_apply, map_add, Complex.add_re]
    linarith
  have hnonT : (minMaxBoundsOn b (D + A) ⊤ 0).Nonempty :=
    minMaxBoundsOn_nonempty le_top (finrank_span_singleton (K := ℂ) hne)
  have hnonR : (minMaxBoundsOn b (D + A) (LinearMap.range P) 0).Nonempty :=
    minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 ((hmem x₀).2 hx₀))
      (finrank_span_singleton (K := ℂ) hne)
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_)
    (csInf_le_csInf ⟨_, fun e he ↦ le_of_mem_minMaxBoundsOn hlow he⟩ hnonR
      (minMaxBoundsOn_mono le_top))
  -- If the energies on the range were above `E₀ + min η δ`, all would be.
  by_contra! hlt
  set m := minMaxValueOn b (D + A) ⊤ 0 with hm
  have hall := mul_le_re_basisInner_of_projection (e := m + min η δ) hP hP2 (hPD.add_right hPA)
    (fun x hx ↦ le_trans (mul_le_mul_of_nonneg_right
        ((add_le_add_right (min_le_left _ _) _).trans hlt.le) (re_basisInner_self_nonneg x))
      (minMaxValueOn_zero_mul_le (fun x _ ↦ hlow x Submodule.mem_top) ((hmem x).2 hx)))
    fun y hy ↦ le_trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (min_le_right _ _) _) (re_basisInner_self_nonneg y))
      (add_mul_le_re_basisInner_of_projection hP hP2 hPD hPA hD hK hA hx₀ hne h0 hδ hgap hy)
  have h5 : m + min η δ ≤ m := le_csInf hnonT fun e he ↦
    le_of_mem_minMaxBoundsOn (fun x _ ↦ hall x) he
  have := lt_min hη hδ
  linarith

end Projection

/-- **A gap of the spectrum from the trial spaces of dimension two**: if every Rayleigh bound at
level one is at least the lowest min–max value plus `δ > 0`, the closure of the operator on `L` is
self-adjoint with a simple lowest eigenvalue and a gap `δ`. Unlike
`ManyBody.IsDiagonalAddTerms.isGappedOperator_minMaxValueOn` this allows `L` of dimension one. -/
theorem IsDiagonalAddTerms.isGappedOperator_of_forall_le {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c)
    (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
    (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) (hL : L ≠ ⊥) {δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ e ∈ minMaxBoundsOn b H L 1, minMaxValueOn b H L 0 + δ ≤ e) :
    IsGappedOperator (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      (minMaxValueOn b H L 0) δ := by
  obtain ⟨s, R, hR⟩ := h.exists_isCompactResolvent hfin hH hT
  have hritz := ritzBounds_restrict (inner_toL2Closure b L) hH
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  have hval : ritzValue (toL2Closure b L) (H.restrict hH) 0 = minMaxValueOn b H L 0 := by
    rw [ritzValue, hritz, minMaxValueOn]
  rw [← hval]
  refine hR.isGappedOperator (injective_of_inner_eq_basisInner (inner_toL2Closure b L)) ?_ hδ
    fun e he ↦ ?_
  · rw [hritz]
    exact minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      (finrank_span_singleton hx0)
  · rw [hval]
    rw [hritz] at he
    exact h1 e he

end ManyBody

end
