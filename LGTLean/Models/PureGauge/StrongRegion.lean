/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.StrongFieldLimit
import LGTLean.Models.PureGauge.TwoFieldCurvature
import Mathlib.Analysis.Convex.PathConnected

/-!
# The region of strong fields around the end of a line of transitions

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` for a finite group with
`q` elements, `b, J > 0`, `m = max(b, J)`, `δ(a, h) = √((a - h)² + 4 a h / q)`, and

`W = {(a, h) : a > 0, h > 0, C m < δ(a, h)}`

(`LGT.GroupElement.strongRegion`). It is everything outside a strip around the line `a = h` that
ends at a distance of the order `√q m`. The lattices are arbitrary, with plaquettes and stars of at
most `k` links and at most `D` terms at a link.

* `LGT.GroupElement.joinedIn_strongRegion`: **the points `(a, a/2)` and `(a, 2a)`, `a > 2 C m`, are
  joined by a path in `W`**, around the end of the strip.
* `LGT.GroupElement.hasGapTwoField_of_mem_strongRegion`: for `C = 2 e √2^k D (k + 1)` **every point
  of `W` has one ground state and a gap of at least `k C m / (k + 1)`**, whatever the size.
* `LGT.GroupElement.exists_limitMean_strongRegion`: **for lattices that exhaust an infinite one the
  expectations of all local operators converge at every point of `W`, and the limits are Lipschitz
  continuous in the fields**, with a constant of the order `1/m`.
* `LGT.GroupElement.abs_density_sub_le_of_mem_strongRegion`: the same for the densities of the
  plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1`, on every finite lattice.
-/

open Finset ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

open ProductVacuum StrongFields

/-- The couplings `(a, h)` at which the gap `√((a - h)² + 4 a h / q)` of one link is larger than
`M`. -/
def strongRegion (q M : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ M < linkGap q p.1 p.2}

theorem isOpen_strongRegion (q M : ℝ) : IsOpen (strongRegion q M) := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ linkGap q p.1 p.2 := by
    unfold linkGap
    fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_const h1))

theorem sqrt_le_linkGap (q a h : ℝ) : √(4 * (a * h) / q) ≤ linkGap q a h :=
  Real.sqrt_le_sqrt (by linarith [sq_nonneg (a - h)])

/-- **The path around the end**: along the ray `h = a/2` to large couplings, across to the ray
`h = 2a`, and back. -/
theorem joinedIn_strongRegion {q M a : ℝ} (hq : 0 < q) (hM : 0 ≤ M) (ha : 2 * M < a) :
    JoinedIn (strongRegion q M) (a, a / 2) (a, 2 * a) := by
  have ha0 : 0 < a := by linarith
  set R := a + √q * M with hR
  have hR0 : a ≤ R := le_add_of_nonneg_right (by positivity)
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  -- a segment in the region
  have seg : ∀ x y x' y' : ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1,
      (x + s * (x' - x), y + s * (y' - y)) ∈ strongRegion q M) →
        JoinedIn (strongRegion q M) (x, y) (x', y') := fun x y x' y' h ↦ by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have h1 : JoinedIn (strongRegion q M) (a, a / 2) (R, R / 2) := seg _ _ _ _ fun s hs ↦ by
    have h2 : a ≤ a + s * (R - a) := le_add_of_nonneg_right (mul_nonneg hs.1 (by linarith))
    refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
    refine lt_of_lt_of_le ?_ (abs_sub_le_linkGap hq.le (by simp only; linarith)
      (by simp only; linarith))
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    simp only
    linarith
  have h2 : JoinedIn (strongRegion q M) (R, 2 * R) (a, 2 * a) := seg _ _ _ _ fun s hs ↦ by
    have h2 : a ≤ R + s * (a - R) := by nlinarith [hs.2]
    refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
    refine lt_of_lt_of_le ?_ (abs_sub_le_linkGap hq.le (by simp only; linarith)
      (by simp only; linarith))
    refine lt_of_lt_of_le ?_ (neg_abs_le _ |> neg_le.1)
    simp only
    linarith
  have h3 : JoinedIn (strongRegion q M) (R, R / 2) (R, 2 * R) := seg _ _ _ _ fun s hs ↦ by
    have h2 : R / 2 ≤ R / 2 + s * (2 * R - R / 2) :=
      le_add_of_nonneg_right (mul_nonneg hs.1 (by linarith))
    refine ⟨by simp only; linarith, by simp only; linarith, ?_⟩
    refine lt_of_lt_of_le ?_ (sqrt_le_linkGap q _ _)
    simp only [sub_self, mul_zero, add_zero]
    rw [Real.lt_sqrt hM, lt_div_iff₀ hq]
    have h3 : √q * M < R := by linarith
    have h4 : (√q * M) ^ 2 < R ^ 2 := pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hq.le] at h4
    nlinarith
  exact (h1.trans h3).trans h2

section Region

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {b J : ℝ}

/-- A gap above one level as a bound for the quadratic form. -/
theorem _root_.LGT.HasOneLevelGap.hasGapTwoField {V E P : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
    {a b J h g : ℝ}
    (H : HasOneLevelGap (twoFieldHamiltonian (G := G) Λ plaq a b J h) g) (hg : 0 ≤ g) :
    HasGapTwoField G Λ plaq a b J h g := by
  obtain ⟨E₀, f, h1, h2, h3, h4⟩ :=
    H.exists_le_inner (isSymmetric_twoFieldHamiltonian Λ plaq a b J h) hg
  exact ⟨E₀, f, ⟨h1, h2, h3⟩, h4⟩

/-- **One ground state and a uniform gap in the region of strong fields.** -/
theorem hasGapTwoField_of_mem_strongRegion {V E P : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) {k D : ℕ}
    (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k) (hstar : ∀ v, (starLinks Λ v).card ≤ k)
    (hD : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card + 2 ≤ D) (hb : 0 < b) (hJ : 0 < J)
    {C : ℝ} (hC : expansionConstant k D ≤ C) {p : ℝ × ℝ}
    (hp : p ∈ strongRegion (Fintype.card G) (C * max b J)) :
    HasGapTwoField G Λ plaq p.1 b J p.2 (k / (k + 1) * (C * max b J)) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hm : 0 < max b J := hb.trans_le (le_max_left _ _)
  have h0 : 0 ≤ expansionConstant k D := by unfold expansionConstant; positivity
  have h4 : 0 ≤ C * max b J := mul_nonneg (h0.trans hC) hm.le
  have h5 : IsStrongFor G (expansionConstant k D) b J p := ⟨⟨h1.le, h2.le⟩, h4.trans_lt h3, by
    rw [abs_of_pos hb, abs_of_pos hJ]
    exact (mul_le_mul_of_nonneg_right hC hm.le).trans h3.le⟩
  exact ((h5.hasOneLevel Λ plaq hk hplaq hstar hD).mono
    (mul_le_mul_of_nonneg_left h3.le (by positivity))).hasGapTwoField (by positivity)

variable {𝕍 𝔼 ℙ : Type} [DecidableEq 𝕍] [DecidableEq 𝔼] {Λ₀ : Lattice 𝕍 𝔼}
  {sq : ℙ → List (𝔼 × Bool)} {k D : ℕ}

omit [Group G] [DecidableEq G] in
/-- The region consists of strong fields for all couplings up to `max(b, J)`. -/
theorem isStrongUpTo_of_mem_strongRegion (hk : 1 ≤ k) (hD : 1 ≤ D) (hb : 0 < b) (hJ : 0 < J)
    {p : ℝ × ℝ}
    (hp : p ∈ strongRegion (Fintype.card G) (2 * expansionConstant k D * max b J)) :
    IsStrongUpTo G (expansionConstant k D) b J (2 * max b J) p where
  fst_nonneg := hp.1.le
  snd_nonneg := hp.2.1.le
  const_pos := by
    have : (0 : ℝ) < D := Nat.cast_pos.2 hD
    unfold expansionConstant
    positivity
  pos := mul_pos two_pos (hb.trans_le (le_max_left _ _))
  abs_b_le := by
    rw [abs_of_pos hb, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_max_left _ _
  abs_J_le := by
    rw [abs_of_pos hJ, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_max_right _ _
  le_gap := by linarith [hp.2.2]

theorem eight_mul_div (x y m : ℝ) : 8 * x * (y / (2 * m)) = 4 * x * (y / m) := by
  rw [mul_comm 2 m, ← div_div]
  ring

/-- **No local observable jumps in the region of strong fields**: the expectations in the lowest
states of a family of lattices that exhausts an infinite one converge, and the limits are Lipschitz
continuous. -/
theorem exists_limitMean_strongRegion {Q : ∀ (L : ℕ) [NeZero L], FinitePatch Λ₀ sq}
    {rad : Finset 𝔼 → ℕ} (hQ : Exhausts Q rad k D) (hk : 1 ≤ k) (hD : 1 ≤ D) (hb : 0 < b)
    (hJ : 0 < J) :
    let W := strongRegion (Fintype.card G) (2 * expansionConstant k D * max b J)
    ∃ ω : ℝ × ℝ → ∀ B : Finset 𝔼, Matrix (↥B → G) (↥B → G) ℂ → ℂ,
      (∀ p ∈ W, IsLimitMean G Q rad k b J p (ω p)) ∧
      ∀ p ∈ W, ∀ p' ∈ W, ∀ (B : Finset 𝔼) (A : Matrix (↥B → G) (↥B → G) ℂ) (s : Finset ↥B),
        A ∈ supportedOperators (fun _ : ↥B ↦ G) s →
          ‖ω p' B A - ω p B A‖ ≤ 4 * localBound k s.card ‖A‖ * (dist p' p / max b J) := by
  classical
  intro W
  have h6 : ∀ p : ℝ × ℝ, ∃ ω, p ∈ W → IsLimitMean G Q rad k b J p ω := fun p ↦ by
    by_cases hp : p ∈ W
    · obtain ⟨ω, hω⟩ :=
        (isStrongUpTo_of_mem_strongRegion hk hD hb hJ hp).exists_isLimitMean hQ hk
      exact ⟨ω, fun _ ↦ hω⟩
    · exact ⟨fun _ _ ↦ 0, fun h ↦ absurd h hp⟩
  choose ω hω using h6
  refine ⟨ω, hω, fun p hp p' hp' B A s hA ↦ ?_⟩
  have h7 := (isStrongUpTo_of_mem_strongRegion hk hD hb hJ hp).norm_limitMean_sub_le hQ hk
    (isStrongUpTo_of_mem_strongRegion hk hD hb hJ hp') (hω p hp) (hω p' hp') hA
  rwa [eight_mul_div] at h7

omit [DecidableEq 𝕍] [DecidableEq 𝔼] in
/-- **The two densities are Lipschitz continuous in the region of strong fields**, uniformly in the
size of the lattice. -/
theorem abs_density_sub_le_of_mem_strongRegion (hk : 1 ≤ k) (hD : 1 ≤ D) (hb : 0 < b) (hJ : 0 < J)
    {Q : FinitePatch Λ₀ sq} (hQ : Q.IsBounded k D) {p p' : ℝ × ℝ}
    (hp : p ∈ strongRegion (Fintype.card G) (2 * expansionConstant k D * max b J)) {E₀ E₀' : ℝ}
    {f f' : EuclideanSpace ℂ (Q.E → G)} (hf : IsLowestTwoField Q.Λ Q.plaq p.1 b J p.2 E₀ f)
    (hf' : IsLowestTwoField Q.Λ Q.plaq p'.1 b J p'.2 E₀' f') :
    |vortexMean Q.Λ Q.plaq f' - vortexMean Q.Λ Q.plaq f| ≤
        4 * localBound k k 1 * (dist p' p / max b J) ∧
      |fieldMean f' - fieldMean f| ≤ 4 * localBound k 1 1 * (dist p' p / max b J) := by
  have h1 := (isStrongUpTo_of_mem_strongRegion hk hD hb hJ hp).abs_density_sub_le hk hQ hf hf'
  rwa [eight_mul_div, eight_mul_div] at h1

end Region

end LGT.GroupElement

end
