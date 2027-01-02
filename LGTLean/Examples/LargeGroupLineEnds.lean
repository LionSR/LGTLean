/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GapDifferentiable
import LGTLean.Examples.StrongFieldTorus

/-!
# The line of first-order transitions between confinement and the Higgs regime ends

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus, for a finite group with `q` elements. One link alone, with `b = J = 0`, has the
gap `δ(a, h) = √((a - h)² + 4 a h / q)` (`LGT.GroupElement.linkGap`). Let `C > 0`, and let

`W = {(a, h) : a > 0, h > 0, C max(b, J) < δ(a, h)}`

(`LGT.GroupElement.strongRegion`). It is everything outside a strip around the line `a = h` that
ends at a distance of the order `√q max(b, J)`.

* `LGT.GroupElement.joinedIn_strongRegion`: the points `(a, a/2)` and `(a, 2a)`, `a = K max(b, J)`,
  `K > 2C`, are joined by a path in `W`, around the end of the strip.
* `LGT.GroupElement.exists_line_ends_of_gap`: for a group of large order the straight segment
  between these two points crosses one point `h_c` at which the slope of the energy per vertex falls
  from at least `2 (1 - ε)` to at most `2 ε`, from confinement to the Higgs regime. If every point
  of `W` has one ground state and a gap of at least `g > 0`, uniformly in the size, then the same
  two points are joined by a path on which there is such a gap and the energy per vertex is
  differentiable in every direction.
* `LGT.GroupElement.hasGap_of_mem_strongRegion`: for `C = 160 e` every point of `W` has one ground
  state and a gap of at least `128 e max(b, J)` on every torus.
* `LGT.GroupElement.exists_line_ends`: **so the line of first-order transitions ends**: the theorem
  before without a hypothesis, for `C = 160 e` and `K > 320 e`.

**What is not proved.** Where the line ends, and what happens at its end, is not determined, and the
constants are far from optimal. Corners with a jump of the slope of at most `2 ε` are not excluded
outside of `W`. "Differentiable in every direction" is a statement for each direction, not the
existence of a total derivative. The order from which on the theorem holds is not given; the numbers
of the proof need more than `10^22000` elements.

**Earlier work.** The picture is not new: a line of first-order transitions between the two regimes
that does not end at `q = ∞` and ends for finite `q` in three dimensions was found by P. Ginsparg,
Y. Y. Goldschmidt and J.-B. Zuber, Nucl. Phys. B 170 [FS1], 409 (1980), for Euclidean Potts gauge
models with matter, by expansions for large `q`; they follow a class of models of J. B. Kogut, Phys.
Rev. D 21, 2316 (1980) (not read). Here the corner and the end are proved, in the Hamiltonian
formulation.
-/

open Finset Filter Topology Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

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

/-- The limits of the energies per vertex for all couplings `a > 0`, `h ≥ 0`. -/
theorem exists_energy_family (G : Type*) [Group G] [Fintype G] [DecidableEq G] {b J : ℝ}
    (hb : 0 ≤ b) (hJ : 0 < J) : ∃ e : ℝ → ℝ → ℝ, ∀ a h, 0 < a → 0 ≤ h → ∀ E₀ : ℕ → ℝ,
      (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e a h)) := by
  have h1 : ∀ a, ∃ e : ℝ → ℝ, 0 < a → ∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ,
      (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h)) := fun a ↦ by
    by_cases ha : 0 < a
    · obtain ⟨e, he, -⟩ := exists_energy (G := G) ha hJ
      exact ⟨e b, fun _ h hh ↦ he b h hb hh⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose e he using h1
  exact ⟨e, fun a h ha ↦ he a ha h⟩

/-- **The line of first-order transitions between confinement and the Higgs regime ends**, for
every finite group of large order, abelian or not, if the gap is uniform for strong fields. Without
this hypothesis it is `LGT.GroupElement.exists_line_ends`.

Let `C > 0`, `K ≥ 2`, `K > 2C` and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite group `G`
with `q ≥ q₀` elements and all `b, J > 0` with `max(b, J) ≤ K min(b, J)` the following holds with
`m = max(b, J)` and `a = K m`. Suppose that at all couplings `(a', h')` of the region
`W = {a', h' > 0, C m < √((a' - h')² + 4 a' h' / q)}` there is one ground state with a gap of at
least `g > 0` on every torus with `L ≥ 2`. Let `e a' h'` be the limit of the lowest energy per
vertex. Then

* on the segment from `(a, a/2)` to `(a, 2a)` there is one corner `h_c`, `a/2 < h_c < 2a`: all
  slopes of `e a` before it are at least `2 (1 - ε)`, and all after it at most `2 ε`. In every
  lowest state of a large torus the densities of the plaquettes with nontrivial holonomy and of the
  links with `g_e ≠ 1` are at least `1 - ε` for `h < h_c` (confinement), and at most `ε` for
  `h > h_c` (the Higgs regime);
* the two ends of the segment are joined by a path in `W`, so by a path of couplings with one ground
  state and a gap of at least `g`, and at each point of `W` the energy per vertex `e` is
  differentiable in every direction. -/
theorem exists_line_ends_of_gap {C K ε : ℝ} (hC : 0 < C) (hK2 : 2 ≤ K) (hKC : 2 * C < K)
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J → ∀ g, 0 < g →
    (∀ p ∈ strongRegion (Fintype.card G) (C * max b J), ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      HasGap G L p.1 b J p.2 g) →
    let a := K * max b J
    ∃ e : ℝ → ℝ → ℝ,
      (∀ a' h, 0 < a' → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a' b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e a' h))) ∧
      (∃ h_c, a / 2 < h_c ∧ h_c < 2 * a ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e a y - e a x) ∧
        (∀ x y, h_c < x → x < y → e a y - e a x ≤ 2 * ε * (y - x)) ∧
        ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
            (h < h_c → 1 - ε ≤ vortexDensity f ∧ 1 - ε ≤ fieldDensity f) ∧
            (h_c < h → vortexDensity f ≤ ε ∧ fieldDensity f ≤ ε)) ∧
      JoinedIn (strongRegion (Fintype.card G) (C * max b J)) (a, a / 2) (a, 2 * a) ∧
      ∀ p ∈ strongRegion (Fintype.card G) (C * max b J), ∀ x y : ℝ,
        ∃ e', HasDerivAt (fun t ↦ e (p.1 + t * x) (p.2 + t * y)) e' 0 := by
  obtain ⟨q₁, hq₁⟩ := exists_confinement_higgs (K ^ 2) (ε := ε / 3) (by positivity)
    (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((9 * K ^ 2 / ε + 30) ^ 2)
  refine ⟨max q₁ n, fun G _ _ _ hG b J hb hJ hbJ g hg H ↦ ?_⟩
  intro a
  set m := max b J with hm
  have hbm : b ≤ m := le_max_left _ _
  have hJm : J ≤ m := le_max_right _ _
  have hm0 : 0 < m := hb.trans_le hbm
  have hma : 2 * m ≤ a := mul_le_mul_of_nonneg_right hK2 hm0.le
  have ha : 0 < a := by linarith
  set s := min b J with hs
  have hs0 : 0 < s := lt_min hb hJ
  have hsb : s ≤ b := min_le_left _ _
  have hsJ : s ≤ J := min_le_right _ _
  have haK : a ≤ K ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hbJ (by linarith : 0 ≤ K)
    calc a = K * m := rfl
      _ ≤ K * (K * s) := this
      _ = _ := by ring
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hqn : 9 * K ^ 2 / ε + 30 ≤ √(Fintype.card G : ℝ) := by
    refine Real.le_sqrt_of_sq_le (hn.le.trans ?_)
    exact Nat.cast_le.2 ((le_max_right _ _).trans hG)
  have hsq : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 hq
  obtain ⟨e₁, c, h1, h2, h3, h4, h5, h6⟩ := hq₁ G ((le_max_left _ _).trans hG) a b J ha hb hJ
    (by linarith) (by
      have : min (min a b) J = s := by rw [min_eq_right (by linarith : b ≤ a)]
      rw [this]
      exact max_le haK (by linarith))
  obtain ⟨e, he⟩ := exists_energy_family G hb.le hJ
  -- the two limits agree
  have hee : ∀ h, 0 ≤ h → e₁ h = e a h := fun h hh ↦ by
    obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb.le hh
    exact tendsto_nhds_unique (h1 h hh E hE) (he a h ha hh E hE)
  -- the place of the corner
  have h7 : (2 * a + J) / √(Fintype.card G : ℝ) ≤ a / 10 := by
    rw [div_le_iff₀ hsq]
    have : 30 ≤ √(Fintype.card G : ℝ) := le_trans (by
      have : 0 ≤ 9 * K ^ 2 / ε := by positivity
      linarith) hqn
    nlinarith
  obtain ⟨p1, p2⟩ := abs_le.1 (h2.trans h7)
  -- the error of the densities
  have h8 : (2 * a + J) / (√(Fintype.card G) * s) ≤ ε / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : 9 * K ^ 2 / ε ≤ √(Fintype.card G : ℝ) := by linarith
    rw [div_le_iff₀ hε] at k1
    have k2 := mul_le_mul_of_nonneg_right k1 hs0.le
    linarith
  refine ⟨e, he, ⟨c, by linarith, by linarith, fun x y hx hxy hy ↦ ?_, fun x y hx hxy ↦ ?_,
    fun h hh ↦ ?_⟩, joinedIn_strongRegion hq (by positivity) ?_, fun p hp x y ↦ ?_⟩
  · rw [← hee x hx, ← hee y (hx.trans hxy.le)]
    refine le_trans ?_ (h4 x y hx hxy hy)
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · rw [← hee x (h3.trans hx).le, ← hee y ((h3.trans hx).trans hxy).le]
    refine (h5 x y hx hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · filter_upwards [(h6 s hs0 hsb hsJ (by linarith) h hh).1 (ε / 3) (by positivity)]
      with L h9 _ E₀ f hf
    obtain ⟨m1, m2⟩ := h9 E₀ f hf
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨m3, m4⟩ := m1 h
      constructor <;> linarith
    · obtain ⟨m3, m4⟩ := m2 h
      constructor <;> linarith
  · rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hKC hm0
  · -- a short segment stays in the region
    have hcont : Continuous fun t : ℝ ↦ (p.1 + t * x, p.2 + t * y) := by fun_prop
    have hnhds : (fun t : ℝ ↦ (p.1 + t * x, p.2 + t * y)) ⁻¹'
        strongRegion (Fintype.card G) (C * m) ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_strongRegion _ _).preimage hcont).mem_nhds (by simpa using hp)
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hnhds
    have hW : ∀ t, |t| < r → (p.1 + t * x, p.2 + t * y) ∈
        strongRegion (Fintype.card G) (C * m) := fun t ht ↦ hrW (by simpa using ht)
    exact exists_hasDerivAt_energy (G := G) hg hr (L₀ := 2) (fun t ht L _ hL ↦ H _ (hW t ht) L hL)
      fun t ht ↦ he _ _ (hW t ht).1 (hW t ht).2.1.le

/-- **One ground state and a uniform gap in the strong fields**, for `C = 160 e`. -/
theorem hasGap_of_mem_strongRegion {G : Type} [Group G] [Fintype G] [DecidableEq G] {b J : ℝ}
    (hb : 0 < b) (hJ : 0 < J) {p : ℝ × ℝ}
    (hp : p ∈ strongRegion (Fintype.card G) (160 * Real.exp 1 * max b J)) (L : ℕ) [NeZero L] :
    HasGap G L p.1 b J p.2 (128 * Real.exp 1 * max b J) := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hm : 0 < max b J := hb.trans_le (le_max_left _ _)
  have h4 : 0 < 160 * Real.exp 1 * max b J := by positivity
  have h5 : IsStrong G b J p :=
    ⟨⟨h1.le, h2.le⟩, h4.trans h3, by rw [abs_of_pos hb, abs_of_pos hJ]; exact h3.le⟩
  have h6 := (h5.hasOneLevel_square L).mono (g' := 128 * Real.exp 1 * max b J) (by
    rw [strongGap]
    linarith)
  obtain ⟨E₀, f, h7, h8, h9, h10⟩ :=
    h6.exists_le_inner (isSymmetric_twoFieldHamiltonian _ _ _ _ _ _) (by positivity)
  exact ⟨E₀, f, ⟨h7, h8, h9⟩, h10⟩

/-- **The line of first-order transitions between confinement and the Higgs regime ends**, for
every finite group of large order, abelian or not.

Let `C = 160 e`, `K > 2C` and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite group `G` with
`q ≥ q₀` elements and all `b, J > 0` with `max(b, J) ≤ K min(b, J)` the following holds with
`m = max(b, J)` and `a = K m`. Let `e a' h'` be the limit of the lowest energy per vertex. Then

* on the segment from `(a, a/2)` to `(a, 2a)` there is one corner `h_c` of `e a`, from confinement
  to the Higgs regime, as in `LGT.GroupElement.exists_line_ends_of_gap`;
* the two ends of the segment are joined by a path in the region
  `W = {a', h' > 0, C m < √((a' - h')² + 4 a' h' / q)}`;
* at each point of `W` there is one ground state with a gap of at least `128 e m` on every torus
  with `L ≥ 2`, and `e` is differentiable in every direction. -/
theorem exists_line_ends {K ε : ℝ} (hK : 2 * (160 * Real.exp 1) < K) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let C := 160 * Real.exp 1
    let a := K * max b J
    (∀ p ∈ strongRegion (Fintype.card G) (C * max b J), ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      HasGap G L p.1 b J p.2 (128 * Real.exp 1 * max b J)) ∧
    ∃ e : ℝ → ℝ → ℝ,
      (∀ a' h, 0 < a' → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a' b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e a' h))) ∧
      (∃ h_c, a / 2 < h_c ∧ h_c < 2 * a ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e a y - e a x) ∧
        (∀ x y, h_c < x → x < y → e a y - e a x ≤ 2 * ε * (y - x)) ∧
        ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
            (h < h_c → 1 - ε ≤ vortexDensity f ∧ 1 - ε ≤ fieldDensity f) ∧
            (h_c < h → vortexDensity f ≤ ε ∧ fieldDensity f ≤ ε)) ∧
      JoinedIn (strongRegion (Fintype.card G) (C * max b J)) (a, a / 2) (a, 2 * a) ∧
      ∀ p ∈ strongRegion (Fintype.card G) (C * max b J), ∀ x y : ℝ,
        ∃ e', HasDerivAt (fun t ↦ e (p.1 + t * x) (p.2 + t * y)) e' 0 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨q₀, h⟩ := exists_line_ends_of_gap (C := 160 * Real.exp 1) (by positivity)
    (by linarith) hK hε hε4
  refine ⟨q₀, fun G _ _ _ hG b J hb hJ hbJ ↦ ?_⟩
  have hgap : ∀ p ∈ strongRegion (Fintype.card G) (160 * Real.exp 1 * max b J),
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → HasGap G L p.1 b J p.2 (128 * Real.exp 1 * max b J) :=
    fun p hp L _ _ ↦ hasGap_of_mem_strongRegion hb hJ hp L
  have hm : 0 < max b J := hb.trans_le (le_max_left _ _)
  exact ⟨hgap, h G hG b J hb hJ hbJ _ (by positivity) hgap⟩

end LGT.GroupElement

end
