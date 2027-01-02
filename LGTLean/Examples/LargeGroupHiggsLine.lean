/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupTransition
import LGTLean.Examples.UnitaryGauge

/-!
# Corners of the ground-state energy in two fields, for groups of large order

Let `G` be a finite group with `q` elements, abelian or not, and on all wave functions of the links
of the `L × L` torus

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

with `R_v` the mean over the gauge transformations at `v` and `P'_e` the projection on `g_e = 1`
(`LGT.GroupElement.torusTwoFieldHamiltonian`). This is the gauge theory with a matter field with
values in `G`, in the unitary gauge. By `LGTLean/Examples/LargeGroupTwoFields.lean` the energy per
vertex is nearly `min (2a + 2h) (min (b + 2h) (2a + J))` for large `q`: topological order,
confinement and the Higgs regime.

* `LGT.GroupElement.exists_corner_field`: **for all finite groups of large order the energy per
  vertex, as a function of `h`, has exactly one corner `h_c` with a jump of the slope of more than
  `2 ε`**, near `h* = (2a + J - min (2a) b) / 2`. The mean density of the links with `g_e ≠ 1` is at
  least `1 - ε` before `h_c` and at most `ε` after it.
* `LGT.GroupElement.exists_corner_plaquette`: the same for `b`, near
  `b* = min (2a + 2h) (2a + J) - 2h`, with the density of the plaquettes with nontrivial holonomy.
* `LGT.GroupElement.exists_confinement_higgs`: **for `2a > b` the corner in `h` is between
  confinement and the Higgs regime**: for all `h` before it nearly all plaquettes have nontrivial
  holonomy, and away from `h*` nearly all links no flux; after it nearly all links have the value
  one. Nothing of the topological order is left right before the corner
  (`LGT.GroupElement.eventually_abs_vortex_sub_field_le`).

`ε > 0` is arbitrary, and the group has to be larger than a number that depends on `ε` only. The
quotients of the couplings may be as large as `q^(1/200)`: **the line of the corners between
confinement and the Higgs regime is long for a large group.** With a fixed bound `K` of the
quotients the statement is `LGT.GroupElement.exists_confinement_higgs`, with the larger range
`LGT.GroupElement.exists_confinement_higgs_rpow`. The exponent is not the best one.

*Proof.* The lowest energy is that of the theory with matter variables at the vertices without a
Gauss law (`LGT.MatterCells.lowest_eq`), where every variable changes alone. In its histories in
time a cell shows one of three phases or is improbable (`LGTLean/Examples/MatterPhases.lean`), and
between cells in different phases there is an improbable one. So the density that belongs to `h`, or
to `b`, is nearly zero or nearly one, and `LGT.PressureJump.exists_jump` applies. The two-sided
bound of the energy gives the place.

**What is not proved.** Nothing on gaps, on the number of the low levels, or on what the corner
means for a string tension. The quotients of the couplings are bounded by `q^(1/200)`: for
larger `a` and `h` nothing is said here. There the line of these corners ends, see
`LGT.GroupElement.exists_line_ends`. `q₀` is not computed; for `ε ≤ 1/4` the numbers of the proof
(`LGT.GroupElement.exists_order`) need more than `10^22000` elements.
-/

open Finset Function Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.GroupElement

/-! ### A concave function with one jump of the slope -/

/-- A concave function between two bounds with a corner, and with only small and large slopes, has
these slopes on the two sides of one point near the corner of the bounds. -/
theorem corner_of_jump {e : ℝ → ℝ} {κ m₀ m₁ θ ε A B c : ℝ} (he : ConcaveOn ℝ (Set.Ici 0) e)
    (hκ : 0 < κ) (hθ : 0 ≤ θ) (hm : 0 ≤ m₁) (hε : ε ≤ 1 / 4)
    (hbd : ∀ x, 0 ≤ x → (1 - θ) * min (m₀ + κ * x) m₁ ≤ e x ∧ e x ≤ min (m₀ + κ * x) m₁)
    (hA : 0 ≤ A) (h1 : A + 2 * θ * m₁ / κ < (m₁ - m₀) / κ)
    (h2 : (m₁ - m₀) / κ + 2 * θ * m₁ / κ < B) (hc : c ∈ Set.Icc A B)
    (hs1 : ∀ x y, A < x → x < y → y < c → κ * (1 - ε) * (y - x) ≤ e y - e x)
    (hs2 : ∀ x y, c < x → x < y → y < B → e y - e x ≤ κ * ε * (y - x)) :
    |c - (m₁ - m₀) / κ| ≤ 2 * θ * m₁ / κ ∧
      (∀ x y, 0 ≤ x → x < y → y < c → κ * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, c < x → x < y → e y - e x ≤ κ * ε * (y - x) := by
  set s := (m₁ - m₀) / κ with hs
  set d := 2 * θ * m₁ / κ with hd
  have hd0 : 0 ≤ d := by positivity
  have hκs : m₀ + κ * s = m₁ := by rw [hs]; field_simp; ring
  have hκd : κ * d = 2 * (θ * m₁) := by rw [hd]; field_simp
  have hs0 : 0 ≤ s := by linarith
  have hes := (hbd s hs0).1
  rw [hκs, min_self] at hes
  have hplace : |c - s| ≤ d := by
    rw [abs_le]
    constructor
    · by_contra! h
      set δ := ((s - c) + d) / 2 with hδ
      have h3 : d < δ := by rw [hδ]; linarith
      have h4 : c < s - δ := by rw [hδ]; linarith
      have h5 := hs2 (s - δ) s h4 (by linarith) (by linarith)
      have h6 := (hbd (s - δ) (by linarith [hc.1])).2.trans (min_le_left _ _)
      nlinarith [mul_pos hκ (hd0.trans_lt h3)]
    · by_contra! h
      set δ := ((c - s) + d) / 2 with hδ
      have h3 : d < δ := by rw [hδ]; linarith
      have h4 : s + δ < c := by rw [hδ]; linarith
      have h5 := hs1 s (s + δ) (by linarith) (by linarith) h4
      have h6 := (hbd (s + δ) (by linarith)).2.trans (min_le_right _ _)
      nlinarith [mul_pos hκ (hd0.trans_lt h3)]
  obtain ⟨p1, p2⟩ := abs_le.1 hplace
  have hAc : A < c := by linarith
  have hcB : c < B := by linarith
  refine ⟨hplace, fun x y hx hxy hy ↦ ?_, fun x y hx hxy ↦ ?_⟩
  · set w := (max y A + c) / 2 with hw
    have w1 : max y A < c := max_lt hy hAc
    have w2 := le_max_left y A
    have w3 := le_max_right y A
    have k1 := hs1 w ((w + c) / 2) (by linarith) (by linarith) (by linarith)
    exact slope_left he hx hxy (by linarith : y < w)
      (slope_left he (by linarith) (by linarith : y < w) (by linarith : w < (w + c) / 2) k1)
  · set w := (min x B + c) / 2 with hw
    have w1 : c < min x B := lt_min hx hcB
    have w2 := min_le_left x B
    have w3 := min_le_right x B
    have hc0 : 0 ≤ c := hA.trans hc.1
    have k1 := hs2 ((w + c) / 2) w (by linarith) (by linarith) (by linarith)
    exact slope_right he (by linarith) (by linarith : w < x) hxy
      (slope_right he (by linarith) (by linarith : (w + c) / 2 < w) (by linarith : w < x) k1)

/-! ### The energy per vertex -/

section Energy

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

open MatterCells (rate pot Var)

theorem IsLowest.energy_unique {L : ℕ} [NeZero L] {a b J h E₀ E₁ : ℝ}
    {f f' : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hf : IsLowest a b J h E₀ f)
    (hf' : IsLowest a b J h E₁ f') : E₀ = E₁ := by
  have key : ∀ {E₀ E₁ : ℝ} {f f' : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)},
      IsLowest a b J h E₀ f → IsLowest a b J h E₁ f' → E₀ ≤ E₁ := fun {E₀ E₁ f f'} hf hf' ↦ by
    have hn : 0 < ‖f'‖ ^ 2 := by have := hf'.ne_zero; positivity
    have h1 := hf.lowest f'
    rw [re_inner_eq a b J h hf'.ne_zero, ← hf'.energy_eq] at h1
    exact le_of_mul_le_mul_right h1 hn
  exact le_antisymm (key hf hf') (key hf' hf)

/-- **The energy at other couplings**, from any ground state: the densities are slopes. -/
theorem IsLowest.energy_le_add {L : ℕ} [NeZero L] {a b b' J h h' E₀ E₁ : ℝ}
    {f f' : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)} (hf : IsLowest a b J h E₀ f)
    (hf' : IsLowest a b' J h' E₁ f') : E₁ ≤ E₀ + L ^ 2 * ((b' - b) * vortexDensity f +
      2 * (h' - h) * fieldDensity f) := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  have h1 := hf'.lowest f
  rw [re_inner_eq a b' J h' hf.ne_zero] at h1
  have h2 := le_of_mul_le_mul_right h1 hn
  rw [hf.energy_eq]
  linarith

/-- A choice of the eigenvalues with positive eigenvectors. -/
theorem exists_tops {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) (b h : ℝ) :
    ∃ l : ℕ → ℝ, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      VariableRates.IsTop (rate a J) (pot b h) (l L) φ := by
  have h2 : ∀ L : ℕ, ∃ l, ∀ [NeZero L], ∃ φ : (Var L → G) → ℝ,
      VariableRates.IsTop (rate a J) (pot b h) l φ := fun L ↦ by
    by_cases hL : L = 0
    · exact ⟨0, fun {h} ↦ absurd hL h.out⟩
    · have : NeZero L := ⟨hL⟩
      obtain ⟨l, φ, h⟩ := VariableRates.exists_isTop (G := G) (z := rate (L := L) a J)
        (fun e ↦ by
          rcases e with e | v
          exacts [ha, hJ]) (pot b h)
      exact ⟨l, ⟨φ, h⟩⟩
  choose l hl using h2
  exact ⟨l, fun L _ ↦ hl L⟩

/-- **The energy per vertex of a large torus**, with its two-sided bound, and its relation to the
eigenvalue with a positive eigenvector. -/
theorem exists_energy {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) : ∃ e : ℝ → ℝ → ℝ,
    (∀ b h, 0 ≤ b → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b h))) ∧
    (∀ b h, 0 ≤ b → 0 ≤ h → ∀ l : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      VariableRates.IsTop (rate a J) (pot b h) (l L) φ) →
        Tendsto (fun L : ℕ ↦ l L / (L : ℝ) ^ 2) atTop (𝓝 (2 * a + b + J + 2 * h - e b h))) ∧
    (∀ b h, 0 ≤ b → 0 ≤ h → (1 - 1 / √(Fintype.card G)) * threeMin a b J h ≤ e b h ∧
      e b h ≤ threeMin a b J h) := by
  have h0 : ∀ b h, ∃ g : ℝ, 0 ≤ b → 0 ≤ h → ∀ l : ℕ → ℝ, (∀ (L : ℕ) [NeZero L],
      ∃ φ : (Var L → G) → ℝ, VariableRates.IsTop (rate a J) (pot b h) (l L) φ) →
        Tendsto (fun L : ℕ ↦ l L / (L : ℝ) ^ 2) atTop (𝓝 g) := fun b h ↦ by
    by_cases hb : 0 ≤ b
    · by_cases hh : 0 ≤ h
      · obtain ⟨g, hg⟩ := MatterCells.exists_tendsto (G := G) ha hJ hb hh
        exact ⟨g, fun _ _ ↦ hg⟩
      · exact ⟨0, fun _ h ↦ absurd h hh⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose g hg using h0
  have h1 := exists_tops (G := G) ha hJ
  have hlim : ∀ b h, 0 ≤ b → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop
          (𝓝 (2 * a + b + J + 2 * h - g b h)) := fun b h hb hh E₀ hE ↦ by
    obtain ⟨l, hl⟩ := h1 b h
    refine ((hg b h hb hh l hl).const_sub (2 * a + b + J + 2 * h)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with L hL
    have : NeZero L := ⟨by omega⟩
    have hL2 : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
    obtain ⟨f, hf⟩ := hE L hL
    obtain ⟨φ, hφ⟩ := hl L
    rw [MatterCells.lowest_eq ha.le hb hJ.le hh hf hφ, sub_div, mul_div_cancel_right₀ _ hL2]
  refine ⟨fun b h ↦ 2 * a + b + J + 2 * h - g b h, hlim, fun b h hb hh l hl ↦ ?_,
    fun b h hb hh ↦ ?_⟩
  · rw [sub_sub_cancel]
    exact hg b h hb hh l hl
  · have h2 : ∀ L : ℕ, ∃ E₀ : ℝ, ∀ [NeZero L], 2 ≤ L →
        (∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h E₀ f) ∧
          (1 - 1 / √(Fintype.card G)) * threeMin a b J h * L ^ 2 ≤ E₀ ∧
            E₀ ≤ threeMin a b J h * L ^ 2 := fun L ↦ by
      by_cases hL : 2 ≤ L
      · have : NeZero L := ⟨by omega⟩
        obtain ⟨E₀, f, h3, h4, h5⟩ := exists_groundEnergy_two_fields (G := G) hL ha.le hb hJ.le hh
        exact ⟨E₀, fun _ ↦ ⟨⟨f, h3⟩, h4, h5⟩⟩
      · exact ⟨0, fun h ↦ absurd h hL⟩
    choose E₀ hE using h2
    have h3 := hlim b h hb hh E₀ fun L _ hL ↦ (hE L hL).1
    have h4 : ∀ᶠ L : ℕ in atTop, (1 - 1 / √(Fintype.card G)) * threeMin a b J h ≤
        E₀ L / (L : ℝ) ^ 2 ∧ E₀ L / (L : ℝ) ^ 2 ≤ threeMin a b J h := by
      filter_upwards [eventually_ge_atTop 2] with L hL
      have : NeZero L := ⟨by omega⟩
      have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hL2, div_le_iff₀ hL2]
      exact (hE L hL).2
    exact ⟨ge_of_tendsto h3 (h4.mono fun _ h ↦ h.1), le_of_tendsto h3 (h4.mono fun _ h ↦ h.2)⟩

/-- A choice of lowest states. -/
theorem exists_states {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    ∃ E₀ : ℕ → ℝ, ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f := by
  have h2 : ∀ L : ℕ, ∃ E₀ : ℝ, ∀ [NeZero L], 2 ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h E₀ f := fun L ↦ by
    by_cases hL : 2 ≤ L
    · have : NeZero L := ⟨by omega⟩
      obtain ⟨E₀, f, h3, -⟩ := exists_groundEnergy_two_fields (G := G) hL ha.le hb hJ.le hh
      exact ⟨E₀, fun _ ↦ ⟨f, h3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hL⟩
  choose E₀ hE using h2
  exact ⟨E₀, fun L _ hL ↦ hE L hL⟩

variable (G) in
/-- `e b h` is the energy per vertex. -/
def IsEnergy (a J : ℝ) (e : ℝ → ℝ → ℝ) : Prop :=
  ∀ b h, 0 ≤ b → 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b h))

/-- **The energy is concave in the couplings `b` and `h`.** -/
theorem IsEnergy.concave {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) {e : ℝ → ℝ → ℝ}
    (he : IsEnergy G a J e) {b h b' h' s s' : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hb' : 0 ≤ b')
    (hh' : 0 ≤ h') (hs : 0 ≤ s) (hs' : 0 ≤ s') (hss : s + s' = 1) :
    s * e b h + s' * e b' h' ≤ e (s * b + s' * b') (s * h + s' * h') := by
  have hb₀ : 0 ≤ s * b + s' * b' := by positivity
  have hh₀ : 0 ≤ s * h + s' * h' := by positivity
  obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb hh
  obtain ⟨E', hE'⟩ := exists_states (G := G) ha hJ hb' hh'
  obtain ⟨F, hF⟩ := exists_states (G := G) ha hJ hb₀ hh₀
  refine le_of_tendsto_of_tendsto (((he b h hb hh E hE).const_mul s).add
    ((he b' h' hb' hh' E' hE').const_mul s')) (he _ _ hb₀ hh₀ F hF) ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have : NeZero L := ⟨by omega⟩
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨f, hf⟩ := hF L hL
  obtain ⟨f₁, hf₁⟩ := hE L hL
  obtain ⟨f₂, hf₂⟩ := hE' L hL
  have h2 := mul_le_mul_of_nonneg_left (hf.energy_le_add hf₁) hs
  have h3 := mul_le_mul_of_nonneg_left (hf.energy_le_add hf₂) hs'
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ((add_le_add h2 h3).trans (le_of_eq ?_)) hL2.le
  have h4 : s' = 1 - s := by linarith
  rw [h4]
  ring

/-- The slope of the energy bounds the densities of all lowest states of large tori. -/
theorem IsEnergy.eventually_densities {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) {e : ℝ → ℝ → ℝ}
    (he : IsEnergy G a J e) {b h b' h' : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hb' : 0 ≤ b')
    (hh' : 0 ≤ h') {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
        e b' h' - e b h - δ ≤ (b' - b) * vortexDensity f + 2 * (h' - h) * fieldDensity f := by
  obtain ⟨E, hE⟩ := exists_states (G := G) ha hJ hb hh
  obtain ⟨E', hE'⟩ := exists_states (G := G) ha hJ hb' hh'
  have h1 := (he b' h' hb' hh' E' hE').sub (he b h hb hh E hE)
  filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self _ hδ)), eventually_ge_atTop 2]
    with L h2 hL _ E₀ f hf
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨f₁, hf₁⟩ := hE L hL
  obtain ⟨f₂, hf₂⟩ := hE' L hL
  have h3 := hf.energy_le_add hf₂
  rw [hf.energy_unique hf₁] at h3
  refine h2.le.trans ?_
  rw [← sub_div, div_le_iff₀ hL2]
  linarith

end Energy

/-! ### The numbers -/

/-- The numbers for a group of large order: `t ^ 1024 = q`. -/
theorem eventually_numbers {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ in atTop, 1 < t ∧
    400 * t ^ 6 ≤ t ^ 512 ∧ 51 * (8 * (1024 * Real.log t) * (4 * t ^ 6)) ≤ t ^ 8 ∧
      ∃ u : ℝ, 0 ≤ u ∧ 32 * Real.exp 1 * u ≤ 1 ∧ 18 / t ≤ u ^ 4 ∧
        4 * (768 * Real.exp 1 + 2) * u ≤ ε ^ 2 := by
  set u : ℝ → ℝ := fun t ↦ √√(18 / t) with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 18 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at h3
  have h1 := hu0.const_mul (32 * Real.exp 1)
  have h2 := hu0.const_mul (4 * (768 * Real.exp 1 + 2))
  rw [mul_zero] at h1 h2
  filter_upwards [eventually_ge_atTop (51 * 8 * 1024 * 4), h1.eventually (gt_mem_nhds one_pos),
    h2.eventually (gt_mem_nhds (pow_pos hε 2))] with t ht h4 h5
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  refine ⟨by linarith, ?_, ?_, u t, Real.sqrt_nonneg _, h4.le, ?_, h5.le⟩
  · calc 400 * t ^ 6 ≤ t * t ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = t ^ 7 := by ring
      _ ≤ t ^ 512 := pow_le_pow_right₀ ht1 (by norm_num)
  · have h6 : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    calc 51 * (8 * (1024 * Real.log t) * (4 * t ^ 6)) = 51 * 8 * 1024 * 4 * Real.log t * t ^ 6 := by
          ring
      _ ≤ t * t * t ^ 6 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul ht h6 (Real.log_nonneg ht1) ht0.le
      _ = t ^ 8 := by ring
  · simp only [hu]
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]

/-- The order of the group from which on the numbers are as needed. The quotients of the couplings
may be as large as `q ^ (1/200)`. -/
theorem exists_order {ε : ℝ} (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    ∃ t u : ℝ, 1 < t ∧ t ^ 1024 = q ∧ 1 ≤ (q : ℝ) ^ (1 / 200 : ℝ) ∧
      1 / √q * (400 * (q : ℝ) ^ (1 / 200 : ℝ)) ≤ 1 ∧
      51 * (8 * Real.log q * (4 * (q : ℝ) ^ (1 / 200 : ℝ))) ≤ t ^ 8 ∧ 0 ≤ u ∧
      32 * Real.exp 1 * u ≤ 1 ∧ 18 / t ≤ u ^ 4 ∧ 4 * (768 * Real.exp 1 + 2) * u ≤ ε ^ 2 := by
  have h1 : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ ((1024 : ℕ) : ℝ)⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (h1.eventually (eventually_numbers hε))
  refine ⟨q₀, fun q hq ↦ ?_⟩
  obtain ⟨h2, h3, h4, u, h5, h6, h7, h8⟩ := hq₀ q hq
  have h9 : ((q : ℝ) ^ ((1024 : ℕ) : ℝ)⁻¹) ^ 1024 = q :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg q) (by norm_num)
  set t := (q : ℝ) ^ ((1024 : ℕ) : ℝ)⁻¹ with ht
  have ht0 : 0 < t := by linarith
  have hQ : (q : ℝ) ^ (1 / 200 : ℝ) = t ^ (1024 / 200 : ℝ) := by
    rw [← h9, ← Real.rpow_natCast t 1024, ← Real.rpow_mul ht0.le]
    norm_num
  have hQ1 : 1 ≤ (q : ℝ) ^ (1 / 200 : ℝ) := by
    rw [hQ]
    exact Real.one_le_rpow h2.le (by norm_num)
  have hQ6 : (q : ℝ) ^ (1 / 200 : ℝ) ≤ t ^ 6 := by
    rw [hQ, ← Real.rpow_natCast t 6]
    exact Real.rpow_le_rpow_of_exponent_le h2.le (by norm_num)
  have h10 : Real.log q = 1024 * Real.log t := by
    rw [← h9, Real.log_pow]
    norm_num
  have h11 : √(q : ℝ) = t ^ 512 := by
    rw [← h9, show 1024 = 512 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  refine ⟨t, u, h2, h9, hQ1, ?_, ?_, h5, h6, h7, h8⟩
  · rw [h11, one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  · rw [h10]
    have : 0 ≤ Real.log t := Real.log_nonneg h2.le
    exact le_trans (by gcongr) h4

/-- A fixed bound of the quotients of the couplings is allowed for large `q`. -/
theorem exists_le_rpow (K : ℝ) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → K ≤ (q : ℝ) ^ (1 / 200 : ℝ) :=
  eventually_atTop.1 (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop K))

/-- The error of the densities is small, also for such quotients. -/
theorem exists_mul_rpow_le (C : ℝ) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → C * (q : ℝ) ^ (1 / 200 : ℝ) ≤ √q := by
  have h1 : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (99 / 200 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, h2⟩ := eventually_atTop.1 (h1.eventually (eventually_ge_atTop C))
  refine ⟨max q₀ 1, fun q hq ↦ ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 ((le_max_right _ _).trans hq)
  calc _ ≤ (q : ℝ) ^ (99 / 200 : ℝ) * (q : ℝ) ^ (1 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right (h2 q ((le_max_left _ _).trans hq)) (by positivity)
    _ = √q := by
        rw [← Real.rpow_add hq0, Real.sqrt_eq_rpow]
        norm_num

/-! ### The corners -/

theorem threeMin_eq_field (a b J h : ℝ) :
    threeMin a b J h = min (min (2 * a) b + 2 * h) (2 * a + J) := by
  rw [threeMin, ← min_assoc, min_add_add_right]

theorem threeMin_eq_plaquette (a b J h : ℝ) :
    threeMin a b J h = min (2 * h + 1 * b) (min (2 * a + 2 * h) (2 * a + J)) := by
  rw [threeMin, min_left_comm, one_mul, add_comm b]

/-- **A corner of the energy in the field `h`**, for all finite groups of large order. Let
`0 < ε ≤ 1/4`. There is `q₀` such that for every finite group `G` with `q ≥ q₀` elements, abelian or
not, and all couplings with `max a J ≤ q^(1/200) min a b J`, the lowest energy per vertex has a
limit `e h` for all `h ≥ 0`, over all sizes `L`; it is concave in `h`; and there is one `h_c`
with `|h_c - h*| ≤ (2a + J) / √q`, `h* = (2a + J - min (2a) b) / 2`, such that

* all slopes of `e` before `h_c` are at least `2 (1 - ε)` and all slopes after it at most `2 ε`;
* for `h < h_c` in every lowest state of a large torus the density of the links with `g_e ≠ 1` is at
  least `1 - ε - δ`, and for `h > h_c` at most `ε + δ`, for every `δ > 0`.

For `2a < b` the corner separates topological order from the Higgs regime, and for `2a > b`
confinement from the Higgs regime, see `LGT.GroupElement.exists_confinement_higgs`. -/
theorem exists_corner_field {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J →
    max a J ≤ (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) * min (min a b) J →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      ConcaveOn ℝ (Set.Ici 0) e ∧
      |h_c - (2 * a + J - min (2 * a) b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧ 0 < h_c ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * ε * (y - x)) ∧
      ∀ h δ, 0 ≤ h → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
          (h < h_c → 1 - ε - δ ≤ fieldDensity f) ∧ (h_c < h → fieldDensity f ≤ ε + δ) := by
  obtain ⟨q₀, hq₀⟩ := exists_order hε
  refine ⟨q₀, fun G _ _ _ hG a b J ha hb hJ hK ↦ ?_⟩
  obtain ⟨t, u, ht, hq, hK1, hθQ, hM, hu0, hu, htu, huε⟩ := hq₀ _ hG
  set Q := (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) with hQ
  set μ := min (min a b) J with hμ
  have hμ0 : 0 < μ := lt_min (lt_min ha hb) hJ
  have hK' : max a J ≤ Q * μ := hK
  have ht0 : 0 < t := by linarith
  have hq1 : (1 : ℝ) < Fintype.card G := by rw [← hq]; exact one_lt_pow₀ ht (by norm_num)
  have hlq : 0 < Real.log (Fintype.card G) := Real.log_pos hq1
  obtain ⟨e, he, hl, hbd⟩ := exists_energy (G := G) ha hJ
  have he : IsEnergy G a J e := he
  -- the jump
  set τ := 8 * Real.log (Fintype.card G) / μ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτμ : τ * μ = 8 * Real.log (Fintype.card G) := by rw [hτ]; field_simp
  have hτle : ∀ x, μ ≤ x → 8 * Real.log (Fintype.card G) ≤ τ * x := fun x hx ↦ by
    rw [← hτμ]
    exact mul_le_mul_of_nonneg_left hx hτ0.le
  have hla := fun h ↦ exists_tops (G := G) ha hJ b h
  choose l hl' using hla
  set θ := 1 / √(Fintype.card G : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθK : θ * (100 * Q) ≤ 1 := by
    have : 0 ≤ θ * Q := by positivity
    linarith
  set m₀ := min (2 * a) b with hm₀
  set m₁ := 2 * a + J with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  have hm₁K : m₁ ≤ 3 * (Q * μ) := by
    have h1 := (le_max_left a J).trans hK'
    have h2 := (le_max_right a J).trans hK'
    linarith
  have hθm : θ * m₁ ≤ 3 / 100 * μ := by
    calc θ * m₁ ≤ θ * (3 * (Q * μ)) := mul_le_mul_of_nonneg_left hm₁K hθ0
      _ = θ * (100 * Q) * (3 / 100 * μ) := by ring
      _ ≤ 1 * (3 / 100 * μ) := mul_le_mul_of_nonneg_right hθK (by positivity)
      _ = _ := one_mul _
  have hs0 : J / 2 ≤ (m₁ - m₀) / 2 := by
    have := min_le_left (2 * a) b
    linarith
  have hμJ : μ ≤ J := min_le_right _ _
  set B := (m₁ - m₀) / 2 + 2 * θ * m₁ / 2 + 1 with hB
  obtain ⟨c, hc, hj1, hj2⟩ := MatterCells.exists_jump_aligned (G := G) ht.le hq hu0 hu htu hε
    (by linarith) huε ha hJ hτ0 (b := b) (hτle a ((min_le_left _ _).trans (min_le_left _ _)))
    (hτle J hμJ) (le_trans (by linarith) (hτle b ((min_le_left _ _).trans (min_le_right _ _))))
    (by
      refine le_trans ?_ hM
      have h1 : τ * max a J ≤ τ * (Q * μ) := mul_le_mul_of_nonneg_left hK' hτ0.le
      have h2 : τ * (Q * μ) = 8 * Real.log (Fintype.card G) * Q := by
        rw [← hτμ]
        ring
      have h3 : 0 ≤ Real.log (Fintype.card G) * Q := by positivity
      linarith) (A := 0) (B := B) le_rfl (by
        have : 0 ≤ θ * m₁ := by positivity
        rw [hB]
        linarith)
    (g := fun h ↦ (2 * a + b + J + 2 * h - e b h) / 2) hl' (fun h hh ↦ by
      have h1 := (hl b h hb.le hh.1.le (l h) (hl' h)).div_const 2
      refine h1.congr fun L ↦ ?_
      rw [div_div, mul_comm])
  have hconc : ConcaveOn ℝ (Set.Ici 0) (e b) := by
    refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
    have h1 := he.concave ha hJ hb.le hx hb.le hy hs hs' hss
    simp only [smul_eq_mul]
    rwa [← add_mul, hss, one_mul] at h1
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc two_pos hθ0 hm₁0.le hε4 (m₀ := m₀) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := hbd b x hb.le hx
      rwa [threeMin_eq_field] at h1) le_rfl (by linarith) (by rw [hB]; linarith) hc
    (fun x y hx hxy hy ↦ by linarith [hj1 x y hx hxy hy])
    (fun x y hx hxy hy ↦ by linarith [hj2 x y hx hxy hy])
  have hp : 2 * θ * m₁ / 2 = m₁ / √(Fintype.card G : ℝ) := by rw [hθ]; ring
  have hc0 : 0 < c := by
    have := (abs_le.1 p1).1
    linarith
  refine ⟨e b, c, fun h hh ↦ he b h hb.le hh, hconc, hp ▸ p1, hc0, p2, p3, fun h δ hh hδ ↦ ?_⟩
  have key : ∀ h', 0 ≤ h' → h' ≠ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
        e b h' - e b h - 2 * δ * |h' - h| ≤ 2 * (h' - h) * fieldDensity f := fun h' hh' hne ↦ by
    have hpos : 0 < |h' - h| := abs_pos.2 (sub_ne_zero.2 hne)
    filter_upwards [he.eventually_densities ha hJ hb.le hh hb.le hh'
      (δ := 2 * δ * |h' - h|) (by positivity)] with L h1 _ E₀ f hf
    have h2 := h1 E₀ f hf
    rwa [sub_self, zero_mul, zero_add] at h2
  rcases lt_trichotomy h c with h1 | rfl | h1
  · filter_upwards [key ((h + c) / 2) (by linarith) (by linarith [h1])] with L h2 _ E₀ f hf
    refine ⟨fun _ ↦ ?_, fun h3 ↦ absurd h3 (not_lt.2 h1.le)⟩
    have h3 := h2 E₀ f hf
    have h4 := p2 h ((h + c) / 2) hh (by linarith) (by linarith)
    have h5 : 0 < (h + c) / 2 - h := by linarith
    rw [abs_of_pos h5] at h3
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  · exact .of_forall fun L _ E₀ f _ ↦ ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦
      absurd h (lt_irrefl _)⟩
  · filter_upwards [key ((h + c) / 2) (by linarith) (by linarith [h1])] with L h2 _ E₀ f hf
    refine ⟨fun h3 ↦ absurd h3 (not_lt.2 h1.le), fun _ ↦ ?_⟩
    have h3 := h2 E₀ f hf
    have h4 := p3 ((h + c) / 2) h (by linarith) (by linarith)
    have h5 : 0 < h - (h + c) / 2 := by linarith
    rw [abs_of_neg (by linarith)] at h3
    refine le_of_mul_le_mul_left ?_ h5
    linarith

/-- **A corner of the energy in the coupling `b` of the plaquettes**, for all finite groups of large
order, at fixed `a, J > 0` and `h ≥ 0`. Let `b* = min (2a + 2h) (2a + J) - 2h > 0`, that is `2a` for
`2h ≤ J` and `2a + J - 2h` for `2h ≥ J`, and let `a` and `J` be at most `q^(1/200)` times
the least of `a`, `J`, `b*`. There is one `b_c` with `|b_c - b*| ≤ 2 min (2a + 2h) (2a + J) / √q`
such that the slopes of the energy per vertex as a function of `b ≥ 0` are at least `1 - ε` before
`b_c` and at most `ε` after it, and so is the density of the plaquettes with nontrivial holonomy in
every lowest state of a large torus, up to every `δ > 0`.

For small `b` this is confinement, and for large `b` topological order if `2h < J` and the Higgs
regime if `2h > J`. -/
theorem exists_corner_plaquette {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a J h : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < min (2 * a + 2 * h) (2 * a + J) - 2 * h →
    max a J ≤ (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) *
      min (min a J) (min (2 * a + 2 * h) (2 * a + J) - 2 * h) →
    ∃ (e : ℝ → ℝ) (b_c : ℝ),
      (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      ConcaveOn ℝ (Set.Ici 0) e ∧
      |b_c - (min (2 * a + 2 * h) (2 * a + J) - 2 * h)| ≤
        2 * min (2 * a + 2 * h) (2 * a + J) / √(Fintype.card G) ∧ 0 < b_c ∧
      (∀ x y, 0 ≤ x → x < y → y < b_c → (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, b_c < x → x < y → e y - e x ≤ ε * (y - x)) ∧
      ∀ b δ, 0 ≤ b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
          (b < b_c → 1 - ε - δ ≤ vortexDensity f) ∧ (b_c < b → vortexDensity f ≤ ε + δ) := by
  obtain ⟨q₀, hq₀⟩ := exists_order hε
  refine ⟨q₀, fun G _ _ _ hG a J h ha hJ hh hs0 hK ↦ ?_⟩
  obtain ⟨t, u, ht, hq, hK1, hθQ, hM, hu0, hu, htu, huε⟩ := hq₀ _ hG
  set Q := (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) with hQ
  set m₁ := min (2 * a + 2 * h) (2 * a + J) with hm₁
  set s := m₁ - 2 * h with hs
  set ν := min (min a J) s with hν
  have hν0 : 0 < ν := lt_min (lt_min ha hJ) hs0
  set μ := ν / 4 with hμ
  have hμ0 : 0 < μ := by positivity
  have hKν : max a J ≤ Q * ν := hK
  have hK' : max a J ≤ 4 * Q * μ := hKν.trans (le_of_eq (by rw [hμ]; ring))
  have ht0 : 0 < t := by linarith
  have hq1 : (1 : ℝ) < Fintype.card G := by rw [← hq]; exact one_lt_pow₀ ht (by norm_num)
  have hlq : 0 < Real.log (Fintype.card G) := Real.log_pos hq1
  obtain ⟨e, he, hl, hbd⟩ := exists_energy (G := G) ha hJ
  have he : IsEnergy G a J e := he
  -- the jump
  set τ := 8 * Real.log (Fintype.card G) / μ with hτ
  have hτ0 : 0 < τ := by positivity
  have hτμ : τ * μ = 8 * Real.log (Fintype.card G) := by rw [hτ]; field_simp
  have hτle : ∀ x, μ ≤ x → 8 * Real.log (Fintype.card G) ≤ τ * x := fun x hx ↦ by
    rw [← hτμ]
    exact mul_le_mul_of_nonneg_left hx hτ0.le
  have hνa : ν ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hνJ : ν ≤ J := (min_le_left _ _).trans (min_le_right _ _)
  have hνs : ν ≤ s := min_le_right _ _
  have hla := fun b ↦ exists_tops (G := G) ha hJ b h
  choose l hl' using hla
  set θ := 1 / √(Fintype.card G : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθK : θ * (100 * (4 * Q)) ≤ 1 := by linarith
  have hm₁0 : 0 < m₁ := lt_min (by positivity) (by positivity)
  have hm₁K : m₁ ≤ 3 * (Q * ν) := by
    have h1 := (le_max_left a J).trans hKν
    have h2 := (le_max_right a J).trans hKν
    have h3 : m₁ ≤ 2 * a + J := min_le_right _ _
    linarith
  have hθm : θ * m₁ ≤ 1 / 100 * s := by
    calc θ * m₁ ≤ θ * (3 * (Q * ν)) := mul_le_mul_of_nonneg_left hm₁K hθ0
      _ = θ * (100 * (4 * Q)) * (3 / 400 * ν) := by ring
      _ ≤ 1 * (3 / 400 * ν) := mul_le_mul_of_nonneg_right hθK (by positivity)
      _ ≤ _ := by linarith
  have hs1 : (m₁ - 2 * h) / 1 = s := div_one _
  obtain ⟨c, hc, hj1, hj2⟩ := MatterCells.exists_jump_flat (G := G) ht.le hq hu0 hu htu hε
    (by linarith) huε ha hJ hh hτ0 (hτle a (by linarith)) (hτle J (by linarith)) (A := s / 4)
    (B := 2 * s) (le_trans (by linarith) (hτle (s / 4) (by linarith))) (by
      refine le_trans ?_ hM
      have h1 : τ * max a J ≤ τ * (4 * Q * μ) := mul_le_mul_of_nonneg_left hK' hτ0.le
      have h2 : τ * (4 * Q * μ) =
          8 * Real.log (Fintype.card G) * (4 * Q) := by
        rw [← hτμ]
        ring
      linarith) (by linarith)
    (g := fun b ↦ 2 * a + b + J + 2 * h - e b h) hl' (fun b hb ↦ by
      have h1 := hl b h ((by linarith : 0 ≤ s / 4).trans hb.1.le) hh (l b) (hl' b)
      refine h1.congr fun L ↦ ?_
      rw [one_mul])
  have hconc : ConcaveOn ℝ (Set.Ici 0) fun b ↦ e b h := by
    refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
    have h1 := he.concave ha hJ hx hh hy hh hs hs' hss
    simp only [smul_eq_mul]
    rwa [← add_mul s s' h, hss, one_mul] at h1
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc one_pos hθ0 hm₁0.le hε4 (m₀ := 2 * h) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := hbd x h hx hh
      rwa [threeMin_eq_plaquette] at h1) (by linarith : 0 ≤ s / 4) (by rw [hs1]; linarith)
    (by rw [hs1]; linarith) hc
    (fun x y hx hxy hy ↦ by linarith [hj1 x y hx hxy hy])
    (fun x y hx hxy hy ↦ by linarith [hj2 x y hx hxy hy])
  rw [hs1, div_one] at p1
  have hp : 2 * θ * m₁ = 2 * m₁ / √(Fintype.card G : ℝ) := by rw [hθ]; ring
  have hc0 : 0 < c := by linarith [hc.1]
  simp only [one_mul] at p2 p3
  refine ⟨fun b ↦ e b h, c, fun b hb ↦ he b h hb hh, hconc, hp ▸ p1, hc0, p2, p3,
    fun b δ hb hδ ↦ ?_⟩
  have key : ∀ b', 0 ≤ b' → b' ≠ b → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
        e b' h - e b h - δ * |b' - b| ≤ (b' - b) * vortexDensity f := fun b' hb' hne ↦ by
    have hpos : 0 < |b' - b| := abs_pos.2 (sub_ne_zero.2 hne)
    filter_upwards [he.eventually_densities ha hJ hb hh hb' hh
      (δ := δ * |b' - b|) (by positivity)] with L h1 _ E₀ f hf
    have h2 := h1 E₀ f hf
    rwa [sub_self, mul_zero, zero_mul, add_zero] at h2
  rcases lt_trichotomy b c with h1 | rfl | h1
  · filter_upwards [key ((b + c) / 2) (by linarith) (by linarith [h1])] with L h2 _ E₀ f hf
    refine ⟨fun _ ↦ ?_, fun h3 ↦ absurd h3 (not_lt.2 h1.le)⟩
    have h3 := h2 E₀ f hf
    have h4 := p2 b ((b + c) / 2) hb (by linarith) (by linarith)
    have h5 : 0 < (b + c) / 2 - b := by linarith
    rw [abs_of_pos h5] at h3
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  · exact .of_forall fun L _ E₀ f _ ↦ ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦
      absurd h (lt_irrefl _)⟩
  · filter_upwards [key ((b + c) / 2) (by linarith) (by linarith [h1])] with L h2 _ E₀ f hf
    refine ⟨fun h3 ↦ absurd h3 (not_lt.2 h1.le), fun _ ↦ ?_⟩
    have h3 := h2 E₀ f hf
    have h4 := p3 ((b + c) / 2) b (by linarith) (by linarith)
    have h5 : 0 < b - (b + c) / 2 := by linarith
    rw [abs_of_neg (by linarith)] at h3
    refine le_of_mul_le_mul_left ?_ h5
    linarith

/-- **For `2a > b` nontrivial holonomies and links with `g_e ≠ 1` have nearly the same density**,
for every `h ≥ 0`, also at a corner of the energy. If `0 < s ≤ b, J, 2a - b`, then in every lowest
state of a large torus the two densities differ by at most `(2a + J) / (√q s) + δ`. So there is no
topological order, in which the first density is small and the second one large.

The point `(b, h)` is moved to `(b + s, h - s/2)`, or to `(b + s, h)` if `2h < s`, and to
`(0, h + b/2)`. The first and the last keep `b + 2h`, and the energy is concave. -/
theorem eventually_abs_vortex_sub_field_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a b J h s δ : ℝ} (ha : 0 < a) (hJ : 0 < J) (hh : 0 ≤ h) (hs : 0 < s) (hsb : s ≤ b)
    (hsJ : s ≤ J) (hsa : b + s ≤ 2 * a) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
        |vortexDensity f - fieldDensity f| ≤ (2 * a + J) / (√(Fintype.card G) * s) + δ := by
  obtain ⟨e, he, -, hbd⟩ := exists_energy (G := G) ha hJ
  have he : IsEnergy G a J e := he
  have hb : 0 < b := hs.trans_le hsb
  have hq : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  set r := (2 * a + J) / (√(Fintype.card G : ℝ) * s) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrs : 1 / √(Fintype.card G : ℝ) * (2 * a + J) = r * s := by rw [hr]; field_simp
  have hθ : 0 ≤ 1 / √(Fintype.card G : ℝ) := by positivity
  -- the energy at the new point
  have low : ∀ b' h', 0 ≤ b' → 0 ≤ h' → ∀ m, m ≤ threeMin a b' J h' →
      m - r * s ≤ e b' h' := fun b' h' hb' hh' m hm ↦ by
    have h1 := (hbd b' h' hb' hh').1
    have h2 : threeMin a b' J h' ≤ 2 * a + J := (min_le_right _ _).trans (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 hθ
    rw [hrs] at h3
    linarith
  have up := (hbd b h hb.le hh).2
  have u1 : threeMin a b J h ≤ b + 2 * h := (min_le_right _ _).trans (min_le_left _ _)
  have u2 : threeMin a b J h ≤ 2 * a + J := (min_le_right _ _).trans (min_le_right _ _)
  -- from above
  have k1 := low 0 (h + b / 2) le_rfl (by linarith) (threeMin a b J h)
    (le_min (by linarith) (le_min (by linarith) u2))
  have e1 := he.eventually_densities ha hJ hb.le hh (b' := 0) (h' := h + b / 2) le_rfl
    (by linarith) (δ := δ * b) (by positivity)
  have hrb : r * s ≤ r * b := mul_le_mul_of_nonneg_left hsb hr0
  rcases le_or_gt s (2 * h) with h2 | h2
  · have k2 := low (b + s) (h - s / 2) (by linarith) (by linarith) (threeMin a b J h)
      (le_min (by linarith) (le_min (by linarith) u2))
    filter_upwards [e1, he.eventually_densities ha hJ hb.le hh (b' := b + s) (h' := h - s / 2)
      (by linarith) (by linarith) (δ := δ * s) (by positivity)] with L e1 e2 _ E₀ f hf
    have e1 := e1 E₀ f hf
    have e2 := e2 E₀ f hf
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hs
      linarith
    · refine le_of_mul_le_mul_left ?_ hb
      linarith
  · have k2 := low (b + s) h (by linarith) hh (b + s + 2 * h)
      (le_min (by linarith) (le_min le_rfl (by linarith)))
    filter_upwards [e1, he.eventually_densities ha hJ hb.le hh (b' := b + s) (h' := h)
      (by linarith) hh (δ := δ * s) (by positivity)] with L e1 e2 _ E₀ f hf
    have e1 := e1 E₀ f hf
    have e2 := e2 E₀ f hf
    obtain ⟨-, -, -, -, d3⟩ := density_mem hf.ne_zero
    rw [abs_le]
    constructor
    · refine le_of_mul_le_mul_left ?_ hs
      have := mul_le_mul_of_nonneg_left d3 hs.le
      linarith
    · refine le_of_mul_le_mul_left ?_ hb
      linarith

/-- **A first-order transition between confinement and the Higgs regime**, for all finite groups of
large order, in the sense of a corner of the energy. Let `2a > b`, and let `ε` and the couplings be
as in `LGT.GroupElement.exists_corner_field`: `max a J ≤ q^(1/200) min a b J`. Then the energy per
vertex as a function of `h` has one corner `h_c`, with `|h_c - h*| ≤ (2a + J) / √q`,
`h* = (2a + J - b) / 2`: all slopes before it are at least `2 (1 - ε)`, and all after it at most
`2 ε`. And for `0 < s ≤ b, J, 2a - b` with `r = (2a + J) / (√q s)`,

* for **every** `h < h_c` in every lowest state of a large torus the densities of the plaquettes
  with nontrivial holonomy and of the links with `g_e ≠ 1` are at least `1 - ε - r - δ`, and for
  every `h > h_c` they are at most `ε + r + δ`;

and in every lowest state on **every** torus with `L ≥ 2`

* for `h ≤ h* - s` the density of the links with flux is at most `r`, and that of the plaquettes
  with nontrivial holonomy and of the links with `g_e ≠ 1` at least `1 - 2 r`: confinement;
* for `h ≥ h* + s` the densities of the plaquettes with nontrivial holonomy and of the links with
  `g_e ≠ 1` are at most `r`, and that of the links with flux is at least `1 - 2 r`: the Higgs
  regime.

So no topological order lies between them. The name confinement refers to these densities; nothing
is proved here on the energy of charges. -/
theorem exists_confinement_higgs_rpow {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → b < 2 * a →
    max a J ≤ (Fintype.card G : ℝ) ^ (1 / 200 : ℝ) * min (min a b) J →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧ 0 < h_c ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * ε * (y - x)) ∧
      ∀ s, 0 < s → s ≤ b → s ≤ J → b + s ≤ 2 * a → ∀ h, 0 ≤ h →
        let r := (2 * a + J) / (√(Fintype.card G) * s)
        (∀ δ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
            (h < h_c → 1 - ε - r - δ ≤ vortexDensity f ∧ 1 - ε - r - δ ≤ fieldDensity f) ∧
            (h_c < h → vortexDensity f ≤ ε + r + δ ∧ fieldDensity f ≤ ε + r + δ)) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
          (h + s ≤ (2 * a + J - b) / 2 → fluxDensity f ≤ r ∧ 1 - 2 * r ≤ vortexDensity f ∧
            1 - 2 * r ≤ fieldDensity f) ∧
          ((2 * a + J - b) / 2 + s ≤ h → vortexDensity f ≤ r ∧ fieldDensity f ≤ r ∧
            1 - 2 * r ≤ fluxDensity f) := by
  obtain ⟨q₀, hq₀⟩ := exists_corner_field hε hε4
  refine ⟨q₀, fun G _ _ _ hG a b J ha hb hJ hab hK ↦ ?_⟩
  obtain ⟨e, c, h1, -, h3, h4, h5, h6, h7⟩ := hq₀ G hG a b J ha hb hJ hK
  rw [min_eq_right hab.le] at h3
  refine ⟨e, c, h1, h3, h4, h5, h6, fun s hs hsb hsJ hsa h hh ↦ ?_⟩
  intro r
  have hr0 : 0 ≤ r := by positivity
  refine ⟨fun δ hδ ↦ ?_, fun L _ hL E₀ f hf ↦ ?_⟩
  · filter_upwards [h7 h (δ / 2) hh (by positivity), eventually_abs_vortex_sub_field_le (G := G)
      (δ := δ / 2) ha hJ hh hs hsb hsJ hsa (by positivity)] with L l1 l2 _ E₀ f hf
    obtain ⟨m1, m2⟩ := l1 E₀ f hf
    obtain ⟨m3, m4⟩ := abs_le.1
      (show |vortexDensity f - fieldDensity f| ≤ r + δ / 2 from l2 E₀ f hf)
    refine ⟨fun h8 ↦ ?_, fun h8 ↦ ?_⟩
    · have := m1 h8
      constructor <;> linarith
    · have := m2 h8
      constructor <;> linarith
  obtain ⟨-, k1, k2⟩ := hf.three_regimes hL ha.le hb.le hJ.le hh hs
  obtain ⟨⟨d1, -⟩, ⟨d2, -⟩, ⟨d3, -⟩, d4, -⟩ := density_mem hf.ne_zero
  have hq : 0 < √(Fintype.card G : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have r1 : 1 / √(Fintype.card G : ℝ) * threeMin a b J h / s ≤ r := by
    have h7 : threeMin a b J h ≤ 2 * a + J := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ 1 / √(Fintype.card G : ℝ) * (2 * a + J) / s := by gcongr
      _ = _ := by simp only [r]; field_simp
  have r2 : 1 / √(Fintype.card G : ℝ) ≤ r := by
    simp only [r]
    rw [div_le_div_iff₀ hq (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * a + J by linarith) hq.le]
  constructor
  · intro h7
    obtain ⟨l1, l2, l3⟩ := k1 hsa (by linarith) hsJ
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h7
    obtain ⟨l1, l2, l3⟩ := k2 (by linarith) (by linarith) hsb
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **The same for quotients of the couplings that are at most a fixed `K`.** -/
theorem exists_confinement_higgs (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → b < 2 * a → max a J ≤ K * min (min a b) J →
    ∃ (e : ℝ → ℝ) (h_c : ℝ),
      (∀ h, 0 ≤ h → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G), IsLowest a b J h (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e h))) ∧
      |h_c - (2 * a + J - b) / 2| ≤ (2 * a + J) / √(Fintype.card G) ∧ 0 < h_c ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → 2 * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ 2 * ε * (y - x)) ∧
      ∀ s, 0 < s → s ≤ b → s ≤ J → b + s ≤ 2 * a → ∀ h, 0 ≤ h →
        let r := (2 * a + J) / (√(Fintype.card G) * s)
        (∀ δ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
            (h < h_c → 1 - ε - r - δ ≤ vortexDensity f ∧ 1 - ε - r - δ ≤ fieldDensity f) ∧
            (h_c < h → vortexDensity f ≤ ε + r + δ ∧ fieldDensity f ≤ ε + r + δ)) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (E₀ : ℝ)
          (f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)), IsLowest a b J h E₀ f →
          (h + s ≤ (2 * a + J - b) / 2 → fluxDensity f ≤ r ∧ 1 - 2 * r ≤ vortexDensity f ∧
            1 - 2 * r ≤ fieldDensity f) ∧
          ((2 * a + J - b) / 2 + s ≤ h → vortexDensity f ≤ r ∧ fieldDensity f ≤ r ∧
            1 - 2 * r ≤ fluxDensity f) := by
  obtain ⟨q₁, hq₁⟩ := exists_confinement_higgs_rpow hε hε4
  obtain ⟨q₂, hq₂⟩ := exists_le_rpow K
  refine ⟨max q₁ q₂, fun G _ _ _ hG a b J ha hb hJ hab hK ↦ ?_⟩
  refine hq₁ G ((le_max_left _ _).trans hG) a b J ha hb hJ hab (hK.trans ?_)
  exact mul_le_mul_of_nonneg_right (hq₂ _ ((le_max_right _ _).trans hG))
    (lt_min (lt_min ha hb) hJ).le

end LGT.GroupElement

end
