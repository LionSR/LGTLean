/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LabelCorner
import LGTLean.Examples.LabelTiles

/-!
# A corner of the ground-state energy for a compact gauge group

Let `G` be a compact group with a countable base and the normalized Haar measure `μ`, for instance
`SU(N)` with a fixed `N`, and `B ⊆ G` an open set that contains `1` and is invariant under
conjugation and inversion. On `L²` of the links of the torus `(ℤ/L)^d`, `d ≥ 2`, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

be the energy in two fields of `LGTLean/Models/PureGauge/CompactTwoField.lean`: `P_e` is the average
over `U_e`, `R_v` that over the gauge transformations at `v`, and `Q_p` and `P'_e` are the
projections on the functions that vanish unless the holonomy of `p`, or `U_e`, is in `B`. Let
`e(h)` be the limit of the lowest energy per vertex (`LGT.CompactGroup.IsCompactDensity`).

`LGT.CompactGroup.exists_compact_corner`: **if `μ(B)` is at most a number that depends on `d`, on
the quotients of the couplings and on `ε` only, then `e` has one corner `h_c`**: all slopes of `e`
before `h_c` are at least `d (1 - ε)`, and all slopes after it at most `d ε`. The place of the
corner is known up to `2 √μ(B) (d a + J) / d`.

An infinite compact Hausdorff group has such sets `B` of arbitrarily small measure
(`LGT.CompactGroup.exists_small_ball`). So for every such group, for instance `SU(2)`, there are
Hamiltonians of this kind for which the energy of the infinite system has a corner in `h`
(`LGT.CompactGroup.exists_corner_of_infinite`). The group is fixed.

*Proof.* On a fixed torus the energy is the limit of the energies of systems with finitely many
labels for the group elements, for which a condition allows at most the part `μ(B)` of the values
(`LGT.CompactGroup.lowestEnergy_le_labels`, `LGT.CompactGroup.eventually_labels_le`). The terms
across the boundary of a cube change the energy by a part that does not depend on the labels
(`LGT.Hypercubic.mul_top_le`), so the energies per vertex converge too. For the labels the
estimate of bad cubes gives one jump of the slope (`LGT.Hypercubic.exists_jump_label`), and the
jumps converge along a subsequence.

**What is not proved.** The electric term is a sum of projections, not the Casimir operator, and the
term of the plaquettes is not that of Wilson. The sets `B` must have a small measure, and the bound
is not computed. Nothing is said on gaps, on states, or on a continuum limit.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G) {d : ℕ}

/-- **`x` is the lowest energy per vertex** in the limit of large tori. The limit exists
(`LGT.CompactGroup.exists_compactEnergyDensity`). -/
def IsCompactDensity (d : ℕ) (a b J h x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], E₀ L =
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- The lowest energies for all sides. -/
def torusEnergy (d : ℕ) (a b J h : ℝ) (L : ℕ) : ℝ :=
  if hL : L = 0 then 0 else
    have : NeZero L := ⟨hL⟩
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h

omit [SecondCountableTopology G] in
theorem torusEnergy_eq (a b J h : ℝ) (L : ℕ) [NeZero L] : torusEnergy μ B d a b J h L =
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h := by
  rw [torusEnergy, dite_eq_right (NeZero.ne L)]

variable {μ B} {a b J h : ℝ}

omit [SecondCountableTopology G] in
theorem IsCompactDensity.tendsto {x : ℝ} (hx : IsCompactDensity μ B d a b J h x) :
    Tendsto (fun L : ℕ ↦ torusEnergy μ B d a b J h L / (L : ℝ) ^ d) atTop (𝓝 x) :=
  hx _ fun L _ ↦ torusEnergy_eq μ B a b J h L

/-- The sum of all couplings for each vertex. -/
def vertexWeight (d : ℕ) (a b J h : ℝ) : ℝ := d * a + squaresPerVertex d * b + J + d * h

theorem torusWeight_eq (hd : 2 ≤ d) (L : ℕ) [NeZero L] (a b J h : ℝ) :
    torusWeight L d a b J h = vertexWeight d a b J h * (L : ℝ) ^ d := by
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := L) hd
  rw [torusWeight, totalWeight, c0, c1, c2, vertexWeight, squaresPerVertex]
  ring

/-- The two-sided bound of the energy per vertex. -/
theorem IsCompactDensity.bounds {x : ℝ} (hx : IsCompactDensity μ B d a b J h x) (hB : IsBall B)
    (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    (1 - √(μ.real B)) * leastOfThree d a b J h ≤ x ∧ x ≤ leastOfThree d a b J h := by
  have h1 : ∀ᶠ L : ℕ in atTop, (1 - √(μ.real B)) * leastOfThree d a b J h ≤
      torusEnergy μ B d a b J h L / (L : ℝ) ^ d ∧
        torusEnergy μ B d a b J h L / (L : ℝ) ^ d ≤ leastOfThree d a b J h := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    have h2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
    have h3 := lowestEnergy_dimensions (μ := μ) hB.isOpen.measurableSet
      (hB.isOpen.mem_nhds hB.one_mem) hB.conj hd hL ha hb hJ hh
    rw [torusEnergy_eq, le_div_iff₀ h2, div_le_iff₀ h2]
    exact h3
  exact ⟨ge_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.1),
    le_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.2)⟩

omit [SecondCountableTopology G] in
/-- The energy per vertex is concave in a parameter on which the couplings `b` and `h` depend in an
affine way. -/
theorem concaveOn_density {e b h : ℝ → ℝ}
    (he : ∀ x, 0 ≤ x → IsCompactDensity μ B d a (b x) J (h x) (e x)) (ha : 0 ≤ a)
    (hb : ∀ x, 0 ≤ x → 0 ≤ b x) (hJ : 0 ≤ J) (hh : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hb' : ∀ x y s s' : ℝ, s + s' = 1 → b (s * x + s' * y) = s * b x + s' * b y)
    (hh' : ∀ x y s s' : ℝ, s + s' = 1 → h (s * x + s' * y) = s * h x + s' * h y) :
    ConcaveOn ℝ (Set.Ici 0) e := by
  refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hz : 0 ≤ s * x + s' * y := by positivity
  refine le_of_tendsto_of_tendsto (((he x hx).tendsto.const_mul s).add
    ((he y hy).tendsto.const_mul s')) (he _ hz).tendsto ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : NeZero L := ⟨by omega⟩
  have h2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [torusEnergy_eq, torusEnergy_eq, torusEnergy_eq]
  refine le_lowestValue (exists_ne_zero (μ := μ) (d := d) L) fun f _ ↦ ?_
  have h3 := lowestValue_mul_le (W := ⊤) (twoFieldForm_nonneg (μ := μ) (B := B)
    (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) ha (hb x hx) hJ (hh x hx))
      (f := f) trivial
  have h4 := lowestValue_mul_le (W := ⊤) (twoFieldForm_nonneg (μ := μ) (B := B)
    (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) ha (hb y hy) hJ (hh y hy))
      (f := f) trivial
  have h5 := add_le_add (mul_le_mul_of_nonneg_left h3 hs) (mul_le_mul_of_nonneg_left h4 hs')
  refine (le_of_eq ?_).trans (h5.trans (le_of_eq ?_))
  · simp only [lowestEnergy]; ring
  · simp only [twoFieldForm]
    rw [hb' x y s s' hss, hh' x y s s' hss]
    linear_combination (a * excitedForm (fluxFree μ) f + J * excitedForm
      (chargeFree μ (hypercubicTorus L d)) f) * hss

/-! ### The energies of the labels -/

theorem tendsto_div_natDiv (L₀ : ℕ) (hL₀ : 0 < L₀) (d : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M / L₀ : ℕ) : ℝ) ^ d / (M : ℝ) ^ d) atTop (𝓝 ((1 / (L₀ : ℝ)) ^ d)) := by
  have h0 : (0 : ℝ) < L₀ := Nat.cast_pos.2 hL₀
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (L₀ : ℝ))
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h1.pow d).congr fun M ↦ ?_
  simp only [comp_apply]
  rw [one_div, inv_mul_eq_div, Nat.floor_div_eq_div, div_pow]

/-- A choice of the largest eigenvalues for the labels. -/
theorem exists_label_tops (d : ℕ) {X : Type} [SquareValues X] [Fintype X] (ha : 0 < a) (hJ : 0 < J)
    (b h : ℝ) : ∃ l : ℕ → ℝ, ∀ m : ℕ, ∃ φ, VariableRates.IsTop (Squares.rate a J)
      (labelPot (X := X) (2 * (m + 1)) d b h) (l m) φ := by
  choose l φ h using fun m : ℕ ↦ VariableRates.exists_isTop (G := X)
    (z := Squares.rate (E := Link (2 * (m + 1)) d) (V := Fin d → ZMod (2 * (m + 1))) a J)
    (fun u ↦ by rcases u with e | v; exacts [ha, hJ]) (labelPot (2 * (m + 1)) d b h)
  exact ⟨l, fun m ↦ ⟨φ m, h m⟩⟩

theorem top_nonneg {X : Type} [SquareValues X] [Fintype X] {L : ℕ} [Fact (1 < L)] [NeZero L]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ}
    (hφ : VariableRates.IsTop (Squares.rate a J) (labelPot L d b h) l φ) : 0 ≤ l := by
  refine hφ.ge_of_le_op (Φ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    ⟨fun _ ↦ SquareValues.one, one_ne_zero⟩ fun x ↦ ?_
  rw [zero_mul, VariableRates.op]
  refine add_nonneg (sum_nonneg fun u _ ↦ mul_nonneg (rate_nonneg ha hJ u) ?_)
    (mul_nonneg (add_nonneg (mul_nonneg hb (count_mem _ _).1) (mul_nonneg hh (count_mem _ _).1))
      zero_le_one)
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ zero_le_one)

/-- The eigenvalues per vertex for the labels are bounded by the energy of the compact group. -/
theorem label_top_le (hd : 2 ≤ d) (hB : IsBall B) (Y : Labels μ) (hY : Y.IsNear B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {L : ℕ} [Fact (1 < L)] [NeZero L] {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ}
    (hφ : VariableRates.IsTop (Squares.rate a J) (@labelPot _ (Y.values hB hY) L d _ _ b h) l φ) :
    l / (L : ℝ) ^ d ≤ vertexWeight d a b J h - torusEnergy μ B d a b J h L / (L : ℝ) ^ d := by
  have h2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have h1 := lowestEnergy_le_labels hB Y hY ha hb hJ hh hφ
  rw [torusWeight_eq hd, ← torusEnergy_eq] at h1
  rw [div_le_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
  linarith

omit [SecondCountableTopology G] in
/-- A torus that is large enough for the energy and for the terms across the boundary. -/
theorem exists_side {e : ℝ} (he : IsCompactDensity μ B d a b J h e) {ε : ℝ}
    (hε : 0 < ε) : ∃ L : ℕ, 2 ≤ L ∧ torusEnergy μ B d a b J h L / (L : ℝ) ^ d ≤ e + ε ∧
      boundaryWeight d L b h / (L : ℝ) ^ d ≤ ε := by
  have h1 := he.tendsto.eventually (ge_mem_nhds (lt_add_of_pos_right e hε))
  have h2 : Tendsto (fun L : ℕ ↦ boundaryWeight d L b h / (L : ℝ) ^ d) atTop (𝓝 0) := by
    have h3 : Tendsto (fun L : ℕ ↦ (((L - 1 : ℕ) : ℝ) / L) ^ d) atTop (𝓝 1) := by
      have h4 : Tendsto (fun L : ℕ ↦ 1 - 1 / (L : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_one_div_atTop_nhds_zero_nat.const_sub 1
      have h5 := (h4.pow d)
      rw [sub_zero, one_pow] at h5
      refine h5.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with L hL
      have h6 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Nat.cast_sub hL, Nat.cast_one, sub_div, div_self h6]
    have h4 := (h3.const_sub 1).const_mul (b * Fintype.card (Plane d) + h * d)
    rw [sub_self, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have h6 : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    rw [boundaryWeight, mul_div_assoc, sub_div, div_self h6, div_pow]
  obtain ⟨L, h3, h4, h5⟩ := (h1.and ((h2.eventually (ge_mem_nhds hε)).and
    (eventually_ge_atTop 2))).exists
  exact ⟨L, h5, h3, h4⟩

/-- **The energies per vertex of the labels converge to that of the compact group.** The sizes go
to infinity along a filter for which the limits `t k` exist. -/
theorem tendsto_label_limits (hd : 2 ≤ d) (hB : IsBall B) {Y : ℕ → Labels μ}
    (hY : ∀ k, (Y k).IsNear B) (hfine : IsFine Y) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) {e : ℝ} (he : IsCompactDensity μ B d a b J h e) {F : Filter ℕ} [F.NeBot]
    (hF : F ≤ atTop) {l : ℕ → ℕ → ℝ} (hl : ∀ k m, ∃ φ, VariableRates.IsTop (Squares.rate a J)
      (@labelPot _ ((Y k).values hB (hY k)) (2 * (m + 1)) d _ _ b h) (l k m) φ) {t : ℕ → ℝ}
    (ht : ∀ k, Tendsto (fun m : ℕ ↦ l k m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t k))) :
    Tendsto t atTop (𝓝 (vertexWeight d a b J h - e)) := by
  have hsize : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by simp only [id]; omega) tendsto_id
  have hup : ∀ k, t k ≤ vertexWeight d a b J h - e := fun k ↦ by
    refine le_of_tendsto_of_tendsto' (ht k)
      (((he.tendsto.comp hsize).mono_left hF).const_sub (vertexWeight d a b J h)) fun m ↦ ?_
    obtain ⟨φ, hφ⟩ := hl k m
    exact label_top_le hd hB (Y k) (hY k) ha.le hb hJ.le hh hφ
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ .of_forall fun k ↦ (hup k).trans_lt hx⟩
  set ε := (vertexWeight d a b J h - e - x) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨L, hL, h1, h2⟩ := exists_side he hε0
  have : Fact (1 < L) := ⟨hL⟩
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  filter_upwards [eventually_labels_le (d := d) (L := L) hB hY hfine ha.le hb hJ.le hh
    (mul_pos hε0 hL0)] with k hk
  let := (Y k).values hB (hY k)
  obtain ⟨l', φ', hφ'⟩ := VariableRates.exists_isTop (G := (Y k).X)
    (z := Squares.rate (E := Link L d) (V := Fin d → ZMod L) a J)
    (fun u ↦ by rcases u with e | v; exacts [ha, hJ]) (labelPot L d b h)
  have h3 := hk l' φ' hφ'
  rw [torusWeight_eq hd, ← torusEnergy_eq] at h3
  rw [div_le_iff₀ hL0] at h1 h2
  have h4 : (x + ε) * (L : ℝ) ^ d ≤ l' - boundaryWeight d L b h := by
    have h5 : x = vertexWeight d a b J h - e - 4 * ε := by rw [hε]; ring
    rw [h5]
    linarith
  have h5 : Tendsto (fun m : ℕ ↦ ((2 * (m + 1) / L : ℕ) : ℝ) ^ d / ((2 * (m + 1) : ℕ) : ℝ) ^ d *
      (l' - boundaryWeight d L b h)) F
        (𝓝 ((1 / (L : ℝ)) ^ d * (l' - boundaryWeight d L b h))) :=
    (((tendsto_div_natDiv L (by omega) d).comp hsize).mono_left hF).mul_const _
  have h6 : (1 / (L : ℝ)) ^ d * (l' - boundaryWeight d L b h) ≤ t k := by
    refine le_of_tendsto_of_tendsto h5 (ht k) ?_
    filter_upwards [hF (hsize.eventually (eventually_ge_atTop L))] with m hm
    obtain ⟨φ, hφ⟩ := hl k m
    have h7 := mul_top_le hd (Nat.div_pos hm (by omega)) (Nat.div_mul_le_self (2 * (m + 1)) L)
      ha hb hJ hh hφ hφ'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h7 (by positivity)
  refine lt_of_lt_of_le ?_ h6
  rw [one_div, inv_pow, inv_mul_eq_div, lt_div_iff₀ hL0]
  refine lt_of_lt_of_le ?_ h4
  exact mul_lt_mul_of_pos_right (by linarith) hL0

/-! ### The corner -/

/-- **From the labels to the compact group.** The couplings `b x` and `h x` depend on a parameter
`x` and the sum of all couplings for a vertex grows by `w` for each unit of `x`. If the limits
of the
largest eigenvalues have one jump of the slope for all systems of labels, the energy has one. -/
theorem exists_jump_of_labels (hd : 2 ≤ d) (hB : IsBall B) (ha : 0 < a) (hJ : 0 < J)
    {b h : ℝ → ℝ} {A A' w η : ℝ} (hA : 0 ≤ A) (hb : ∀ x, 0 ≤ x → 0 ≤ b x)
    (hh : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hw : ∀ x y, vertexWeight d a (b y) J (h y) - vertexWeight d a (b x) J (h x) = w * (y - x))
    {e : ℝ → ℝ} (he : ∀ x, 0 ≤ x → IsCompactDensity μ B d a (b x) J (h x) (e x))
    (hjump : ∀ (X : Type) [SquareValues X] [Fintype X] [DecidableEq X] (κ : ℕ),
      SquareValues.IsBounded X κ → (κ : ℝ) ≤ μ.real B * Fintype.card X →
      ∀ (l : ℝ → ℕ → ℝ), (∀ x m, ∃ φ, VariableRates.IsTop (Squares.rate a J)
        (labelPot (X := X) (2 * (m + 1)) d (b x) (h x)) (l x m) φ) → ∀ t : ℝ → ℝ,
      (∀ x ∈ Set.Ioo A A', Tendsto (fun m : ℕ ↦ l x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d)
        (hyperfilter ℕ) (𝓝 (t x))) →
      ∃ c ∈ Set.Icc A A', (∀ x y, A < x → x < y → y < c → t y - t x ≤ w * η * (y - x)) ∧
        ∀ x y, c < x → x < y → y < A' → w * (1 - η) * (y - x) ≤ t y - t x) :
    ∃ c ∈ Set.Icc A A', (∀ x y, A < x → x < y → y < c → w * (1 - η) * (y - x) ≤ e y - e x) ∧
      ∀ x y, c < x → x < y → y < A' → e y - e x ≤ w * η * (y - x) := by
  obtain ⟨Y, hY, hfine⟩ := exists_fine_labels μ hB
  have hBm := hB.isOpen.measurableSet
  have hF : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the eigenvalues and their limits
  choose l hl using fun (k : ℕ) (x : ℝ) ↦
    @exists_label_tops a J d (Y k).X ((Y k).values hB (hY k)) _ ha hJ (b x) (h x)
  have hlim : ∀ (k : ℕ) (x : ℝ), ∃ t : ℝ, 0 ≤ x →
      Tendsto (fun m : ℕ ↦ l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) (hyperfilter ℕ) (𝓝 t) :=
    fun k x ↦ by
      by_cases hx : 0 ≤ x
      swap
      · exact ⟨0, fun h1 ↦ absurd h1 hx⟩
      let := (Y k).values hB (hY k)
      have h1 : ∀ m : ℕ, l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d ∈
          Set.Icc 0 (vertexWeight d a (b x) J (h x)) := fun m ↦ by
        obtain ⟨φ, hφ⟩ := hl k x m
        refine ⟨div_nonneg (top_nonneg ha.le (hb x hx) hJ.le (hh x hx) hφ) (by positivity),
          (label_top_le hd hB (Y k) (hY k) ha.le (hb x hx) hJ.le (hh x hx) hφ).trans
            (sub_le_self _ ?_)⟩
        rw [torusEnergy_eq]
        exact div_nonneg (lowestValue_nonneg (twoFieldForm_nonneg ha.le (hb x hx) hJ.le (hh x hx)))
          (by positivity)
      obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun m : ℕ ↦ l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d)
        (Ultrafilter.mem_map.2 (univ_mem' h1))
      exact ⟨t, fun _ ↦ ht⟩
  choose t ht using hlim
  choose c hc hc1 hc2 using fun k ↦ by
    let := (Y k).values hB (hY k)
    exact hjump (Y k).X _ ((Y k).isBounded B hBm hB.conj hB.inv (hY k).flat (hY k).aligned)
      (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)))
      (l k) (hl k) (t k) fun x hx ↦ ht k x (hA.trans hx.1.le)
  obtain ⟨c₀, hc₀, ψ, hψ, hcψ⟩ := isCompact_Icc.tendsto_subseq hc
  have hconv : ∀ x, 0 ≤ x → Tendsto (fun n ↦ t (ψ n) x) atTop
      (𝓝 (vertexWeight d a (b x) J (h x) - e x)) := fun x hx ↦
    (tendsto_label_limits hd hB hY hfine ha (hb x hx) hJ (hh x hx) (he x hx) hF
      (l := fun k ↦ l k x) (fun k m ↦ hl k x m) fun k ↦ ht k x hx).comp hψ.tendsto_atTop
  refine ⟨c₀, hc₀, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have hx0 : 0 ≤ x := hA.trans hx.le
    have h1 := le_of_tendsto ((hconv y (hx0.trans hxy.le)).sub (hconv x hx0))
      ((hcψ.eventually (lt_mem_nhds hy)).mono fun n hn ↦ hc1 (ψ n) x y hx hxy hn)
    linarith [hw x y]
  · have hx0 : 0 ≤ x := (hA.trans hc₀.1).trans hx.le
    have h1 := ge_of_tendsto ((hconv y (hx0.trans hxy.le)).sub (hconv x hx0))
      ((hcψ.eventually (gt_mem_nhds hx)).mono fun n hn ↦ hc2 (ψ n) x y hn hxy hy)
    linarith [hw x y]

/-- **A corner of the energy for a compact gauge group.** Let `d ≥ 2`, `0 < ε ≤ 1/4`, and let `K`
bound `a` and `J` by the least of `a`, `b`, `J`. There is `θ > 0` such that for every compact group
`G` with a countable base, every open set `B` with `1 ∈ B` and `μ(B) ≤ θ` that is invariant under
conjugation and inversion, and the lowest energy `e h` per vertex in the limit of large tori, there
is one `h_c > 0` with `|h_c - h*| ≤ 2 √μ(B) (d a + J) / d`,
`d h* = d a + J - min (d a) (d(d-1)/2 b)`, such that all slopes of `e` before `h_c` are at least
`d (1 - ε)` and all slopes after it at most `d ε`. See the module docstring. -/
theorem exists_compact_corner (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      μ.real B ≤ θ → ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsCompactDensity μ B d a b J h (e h)) → ∃ h_c : ℝ, 0 < h_c ∧
        |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
          2 * √(μ.real B) * (d * a + J) / d ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  obtain ⟨θ₁, hθ₁, T, hT, H⟩ := exists_densitiesFor hd hK1 hε
  set θ₂ : ℝ := (1 / (8 * ((d + 1) * max K 1))) ^ 2 with hθ₂
  refine ⟨min θ₁ θ₂, lt_min hθ₁ (by positivity), fun G _ _ _ _ _ _ _ μ _ _ B hB hμB a b J ha hb hJ
    hK e he ↦ ?_⟩
  set m := min (min a b) J with hm
  have hm0 : 0 < m := lt_min (lt_min ha hb) hJ
  have hmJ : m ≤ J := min_le_right _ _
  have hK' : max a J ≤ max K 1 * m :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0.le)
  set θ := √(μ.real B) with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  set m₀ := min (d * a) (squaresPerVertex d * b)
  set m₁ := d * a + J with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  have hθm : θ * m₁ ≤ 1 / 8 * J := by
    have h1 : m₁ ≤ (d + 1) * max K 1 * m := by
      have h2 := mul_le_mul_of_nonneg_left ((le_max_left a J).trans hK') hd0.le
      have h3 := (le_max_right a J).trans hK'
      linarith
    have h2 : θ ≤ 1 / (8 * ((d + 1) * max K 1)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, hμB.trans (min_le_right _ _)⟩
    calc θ * m₁ ≤ 1 / (8 * ((d + 1) * max K 1)) * ((d + 1) * max K 1 * m) :=
          mul_le_mul h2 h1 hm₁0.le (by positivity)
      _ = 1 / 8 * m := by field_simp
      _ ≤ _ := by linarith
  have hs : J / d ≤ (m₁ - m₀) / d := div_le_div_of_nonneg_right
    (by linarith [min_le_left (d * a) (squaresPerVertex d * b)]) hd0.le
  have hp : 2 * θ * m₁ / d < J / d := div_lt_div_of_pos_right (by linarith) hd0
  have hp0 : 0 ≤ 2 * θ * m₁ / d := by positivity
  obtain ⟨c, hc, hj1, hj2⟩ := exists_jump_of_labels (b := fun _ ↦ b) (h := fun h ↦ h) (A := 0)
    (A' := (m₁ - m₀) / d + 2 * θ * m₁ / d + 1) (w := d) (η := ε) hd hB ha hJ le_rfl
    (fun _ _ ↦ hb.le) (fun _ hh ↦ hh) (fun x y ↦ by unfold vertexWeight; ring) he
    fun X _ _ _ κ hX hκ l hl t ht ↦ exists_jump_label hd Nat.hyperfilter_le_atTop ha.le hJ.le hε
      (by linarith) (div_pos hT hm0) (by linarith) (fun h hh ↦ (H X κ hX (hκ.trans
        (mul_le_mul_of_nonneg_right (hμB.trans (min_le_left _ _)) (Nat.cast_nonneg _))) hm0
        ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hmJ
        ((le_max_left _ _).trans hK') ((le_max_right _ _).trans hK') hh.1.le).mono
          fun m hm ↦ hm.mono fun r hr _ ↦ hr.1) hl ht
  obtain ⟨p1, p2, p3⟩ := corner_of_jump (concaveOn_density (b := fun _ ↦ b) (h := fun h ↦ h)
    he ha.le (fun _ _ ↦ hb.le) hJ.le (fun _ hh ↦ hh)
      (fun x y s s' h ↦ by rw [← add_mul, h, one_mul]) fun _ _ _ _ _ ↦ rfl) hd0 hθ0 hm₁0.le hε4
    (m₀ := m₀) (m₁ := m₁) (fun x hx ↦ by
      have h1 := (he x hx).bounds hB hd ha.le hb.le hJ.le hx
      rwa [leastOfThree_eq_field] at h1) le_rfl (by linarith) (by linarith) hc hj1 hj2
  exact ⟨c, by linarith [(abs_le.1 p1).1], p1, p2, p3⟩

/-- **Small balls around one** in an infinite compact group. -/
theorem exists_small_ball {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T1Space G] [Infinite G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : Set G, IsBall B ∧ μ.real B ≤ θ := by
  obtain ⟨B, -, hB1, hconj, hμ⟩ := exists_small_neighbourhood (μ := μ) hθ
  have hc : ∀ k, ∀ g ∈ interior B, k * g * k⁻¹ ∈ interior B := fun k g hg ↦ by
    have h1 : IsOpen {x | k⁻¹ * x * k ∈ interior B} :=
      isOpen_interior.preimage ((continuous_const_mul _).mul_const _)
    refine interior_maximal (fun x hx ↦ ?_) h1 ?_
    · have h2 := hconj k _ (interior_subset hx)
      convert h2 using 1
      group
    · change k⁻¹ * (k * g * k⁻¹) * k ∈ interior B
      convert hg using 1
      group
  have h1 := mem_interior_iff_mem_nhds.2 hB1
  refine ⟨interior B ∩ (fun g ↦ g⁻¹) ⁻¹' interior B,
    ⟨isOpen_interior.inter (isOpen_interior.preimage continuous_inv), ⟨h1, by simpa using h1⟩,
      fun k g hg ↦ ⟨hc k g hg.1, ?_⟩, fun g hg ↦ ⟨hg.2, by simpa using hg.1⟩⟩,
    (measureReal_mono (Set.inter_subset_left.trans interior_subset)).trans hμ.le⟩
  have h2 := hc k _ hg.2
  change (k * g * k⁻¹)⁻¹ ∈ interior B
  convert h2 using 1
  group

/-- **Every infinite compact group has Hamiltonians with a corner of the energy.** Let `G` be an
infinite compact group with a countable base, for instance `SU(2)`, `d ≥ 2`, `0 < ε ≤ 1/4`, and `K`
a number. There is an open set `B` around `1`, invariant under conjugation and inversion, such that
for all couplings with `max a J ≤ K min a b J` the lowest energy per vertex `e h` of the infinite
system exists and has one corner `h_c > 0`: its slopes are at least `d (1 - ε)` before `h_c`
and at most `d ε` after it. -/
theorem exists_corner_of_infinite (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T1Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Infinite G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : ∃ B : Set G, IsBall B ∧
      ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∃ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsCompactDensity μ B d a b J h (e h)) ∧ ∃ h_c : ℝ, 0 < h_c ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  obtain ⟨θ, hθ, H⟩ := exists_compact_corner hd K hε hε4
  obtain ⟨B, hB, hμ⟩ := exists_small_ball μ hθ
  refine ⟨B, hB, fun a b J ha hb hJ hK ↦ ?_⟩
  have h1 : ∀ h : ℝ, ∃ x, 0 ≤ h → IsCompactDensity μ B d a b J h x := fun h ↦ by
    by_cases hh : 0 ≤ h
    · obtain ⟨x, hx⟩ := exists_compactEnergyDensity (μ := μ) hB.isOpen.measurableSet
        (by omega : d ≠ 0) ha.le hb.le hJ.le hh
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hh⟩
  choose e he using h1
  obtain ⟨c, hc, -, h2, h3⟩ := H G μ B hB hμ a b J ha hb hJ hK e he
  exact ⟨e, he, c, hc, h2, h3⟩

end LGT.CompactGroup

end
