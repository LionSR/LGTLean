/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleJump
import LGTLean.Examples.CubePhases
import LGTLean.Examples.LargeGroupDimensions
import LGTLean.Examples.LargeGroupHiggsLine
import LGTLean.Gauge.Lattices.HypercubicCosts
import LGTLean.Models.PureGauge.MatterVariables

/-!
# Corners of the ground-state energy in every dimension, with matter

Let `G` be a finite group, abelian or not, and on all wave functions of the links of the torus
`(ℤ/L)^d`, `d ≥ 2`,

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`,

the gauge theory with a matter field with values in `G` in the unitary gauge
(`LGT.GroupElement.IsLowestTwoField`).

* `LGT.Hypercubic.exists_corner_field`: **for all finite groups of large order the lowest energy per
  vertex, as a function of `h`, has exactly one corner `h_c`**. Its slopes are nearly `d` before
  `h_c` and nearly zero after it, and so are `d` times the densities of the links with `g_e ≠ 1` in
  all lowest states of large tori.
* `LGT.Hypercubic.exists_corner_plaquette`: the same for the coupling `b` of the plaquettes.
* `LGT.Hypercubic.exists_corner_field_rate`, `LGT.Hypercubic.exists_corner_plaquette_rate`: **the
  error is at most `C |G| ^ (-1 / (48 · 2 ^ d))`**, `C` a number that depends on `d` and `K`.
* `LGT.Hypercubic.exists_corner_field_large`: the case that `a` is a large multiple of `b` and `J`,
  with `h_c` between `a/2` and `2a`.

*Proof.* The lowest energy is that of the theory with matter variables at the vertices without a
Gauss law (`LGT.MatterVariables.lowest_eq`). In its histories in time bad cubes are improbable
(`LGT.Hypercubic.exists_costs`), so the densities are nearly zero or nearly one
(`LGTLean/Examples/CubePhases.lean`), and the slope of the energy jumps once
(`LGT.CircleLaw.exists_jump`). The two-sided bound of the energy gives the place.

The theorems are about every function with the limits of the lowest energy per vertex as its values
(`LGT.Hypercubic.IsEnergyDensity`). That the limits exist is `LGT.Hypercubic.exists_energyDensity`,
in `LGTLean/Examples/CubeCornerLimit.lean`.

**What is not proved.** Nothing on gaps, on the number of the low levels, or on a string tension.
The quotients of the couplings are bounded by `K`, and the order `q₀` is not computed.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-! ### The operator and the weight of a step -/

section Operator

variable {L : ℕ} [Fact (1 < L)]

omit [Fintype G] [DecidableEq G] in
/-- The diagonal part of the operator, by the numbers of the flat plaquettes and the aligned
links. -/
theorem pot_eq [NeZero L] (b h : ℝ) (U : Link L d ⊕ (Fin d → ZMod L) → G) :
    MatterVariables.pot (hypercubicSquares L d) b h U =
      b * CircleLaw.count (squares L d).Flat U + h * CircleLaw.count (squares L d).Aligned U := by
  classical
  unfold MatterVariables.pot CircleLaw.count
  have h1 : ∀ p, MatterVariables.FlatAt (hypercubicSquares L d) p U ↔ (squares L d).Flat p U :=
    fun p ↦ (flat_iff p U).symm
  have h2 : ∀ e, MatterVariables.Aligned (hypercubicTorus L d) e U ↔ (squares L d).Aligned e U :=
    fun _ ↦ Iff.rfl
  simp only [h1, h2]

end Operator

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

omit [Fintype G] [DecidableEq G] in
theorem conWeight_eq_exp {s t : ℝ} (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    conWeight (Real.exp s) (Real.exp t) U = Real.exp (s * CircleLaw.count (squares (2 * ℓ) d).Flat U
      + t * CircleLaw.count (squares (2 * ℓ) d).Aligned U) := by
  classical
  have h3 : ∀ (P : Prop) [Decidable P] (y : ℝ), (if P then Real.exp y else 1) =
      Real.exp (y * if P then 1 else 0) := fun P _ y ↦ by split_ifs <;> simp
  rw [conWeight, prod_conFactor, Squares.weight]
  simp only [h3, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
  unfold CircleLaw.count
  congr!

/-- **The law of the histories in slabs** of the length `τ` is that of the estimate of bad cubes. -/
theorem slabLaw_eq {m : ℕ} [NeZero m] (hd : 2 ≤ d) (τ a b J h : ℝ) (g : Hist G d ℓ m r) :
    CircleLaw.slabLaw τ (Squares.rate a J)
      (MatterVariables.pot (hypercubicSquares (2 * ℓ) d) b h) r g =
    CircleLaw.law (byType (τ * a / (r * Fintype.card G)) (τ * J / (r * Fintype.card G)))
      (conWeight (Real.exp (τ * b / r)) (Real.exp (τ * h / (r * linkDegree d)) ^ linkDegree d))
        g := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  rw [CircleLaw.slabLaw, ← Real.exp_natCast_mul]
  congr 1
  · funext u
    rcases u with e | v <;> simp only [Squares.rate, byType, Sum.elim_inl, Sum.elim_inr] <;>
      field_simp
  · funext U
    rw [conWeight_eq_exp, pot_eq]
    congr 1
    field_simp

/-! ### The jump -/

theorem peierls_pos (d : ℕ) : 0 < peierls d := by unfold peierls; positivity

theorem rate_nonneg {V E : Type*} {a J : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J) (u : E ⊕ V) :
    0 ≤ Squares.rate a J u := by
  rcases u with e | v
  exacts [ha, hJ]

/-- The exponent of the corner. -/
def densityExponent (d : ℕ) : ℝ := 1 / (48 * 2 ^ d)

theorem densityExponent_pos (d : ℕ) : 0 < densityExponent d := by
  unfold densityExponent
  positivity

/-- **The densities in the slabs are nearly zero or nearly one**, up to a power of `1/|G|`, for
groups of large order. The length of a slab is `T / μ`. -/
theorem exists_densities (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G → ∃ T : ℝ, 0 < T ∧
    ∀ {η μ a b J h : ℝ}, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ η → 0 < μ → μ ≤ a →
    μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ → 0 ≤ h →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      (∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g) ∧
      (∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g) := by
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_costs_rate hd K
  have hp := peierls_pos d
  set κ := costExponent d with hκ
  have hκ0 : 0 < κ := by rw [hκ]; unfold costExponent; positivity
  have hκd : densityExponent d = κ / 8 := by
    rw [hκ, costExponent, densityExponent]
    field_simp
    norm_num
  -- the fourth root of the cost
  have hlim : Tendsto (fun q : ℕ ↦ 32 * Real.exp 1 * (C ^ (1 / 4 : ℝ) * (q : ℝ) ^ (-(κ / 4))))
      atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < κ / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (32 * Real.exp 1 * C ^ (1 / 4 : ℝ))
    rw [mul_zero] at h1
    exact h1.congr fun q ↦ by simp only [comp_apply]; ring
  obtain ⟨q₂, hq₂⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨2 * √(peierls d * C ^ (1 / 4 : ℝ)), by positivity, max q₁ q₂, fun G _ _ _ hG ↦ ?_⟩
  obtain ⟨T, hT, h⟩ := hq₁ _ ((le_max_left _ _).trans hG)
  refine ⟨T, hT, fun {η μ a b J h'} hη hμ ha hb hJ haK hJK hh ↦ ?_⟩
  have hq0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set u : ℝ := C ^ (1 / 4 : ℝ) * (Fintype.card G : ℝ) ^ (-(κ / 4)) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : 32 * Real.exp 1 * u ≤ 1 := (hq₂ _ ((le_max_right _ _).trans hG)).le
  have hu4 : C * (Fintype.card G : ℝ) ^ (-κ) = u ^ 4 := by
    rw [hu, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hq0.le]
    congr 1
    · norm_num
    · congr 1
      push_cast
      ring
  have hu2 : 2 * (peierls d * u) ≤ η ^ 2 / 2 := by
    have h1 : (2 * √(peierls d * C ^ (1 / 4 : ℝ)) *
        (Fintype.card G : ℝ) ^ (-densityExponent d)) ^ 2 = 4 * (peierls d * u) := by
      have h2 : ((Fintype.card G : ℝ) ^ (-densityExponent d)) ^ 2 =
          (Fintype.card G : ℝ) ^ (-(κ / 4)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, hκd]
        congr 1
        push_cast
        ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h2, hu]
      ring
    have h3 := pow_le_pow_left₀ (by positivity) hη 2
    rw [h1] at h3
    linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (h hμ ha hb hJ haK hJK hh)] with m hm
  filter_upwards [hm] with r hr _
  obtain ⟨A, B, Λ, w, ε, z, θ, ξl, ξv, H, hΛ, hcost⟩ := hr
  have hcost' : badCost (Fintype.card G) d (m + 1) r (T / μ * a / (r * Fintype.card G))
      (T / μ * J / (r * Fintype.card G)) w ε z θ ≤ u ^ 4 := hcost.trans_eq hu4
  have hnn : 0 ≤ ∑ g : Hist G d (m + 1) (m + 1) r,
      CircleLaw.law (byType (T / μ * a / (r * Fintype.card G)) (T / μ * J / (r * Fintype.card G)))
        (conWeight (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h' / (r * linkDegree d)) ^ linkDegree d)) g :=
    sum_nonneg fun g _ ↦ CircleLaw.law_nonneg (byType_nonneg H.x_nonneg H.y_nonneg)
      (conWeight_pos (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)) g
  simp only [slabLaw_eq hd]
  have h3 : ∀ S : ℝ, 0 ≤ S → 2 * (peierls d * u * S) ≤ η ^ 2 / 2 * S := fun S hS ↦ by
    calc _ = 2 * (peierls d * u) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu2 hS
  have hG := SquareValues.isBounded_group G
  exact ⟨(aligned_density_le hG hd H hΛ hu0.le hu1 hcost').trans (h3 _ hnn),
    (flat_density_le hG hd H hΛ hu0.le hu1 hcost').trans (h3 _ hnn)⟩

end LGT.Hypercubic

/-! ### The energy at other couplings -/

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x}

/-- **The energy at other couplings**, from any lowest state: the densities are slopes. -/
theorem IsLowestTwoField.energy_le_add {a b b' J h h' E₀ E₁ : ℝ}
    {f f' : EuclideanSpace ℂ (E → G)} (hf : IsLowestTwoField Λ plaq a b J h E₀ f)
    (hf' : IsLowestTwoField Λ plaq a b' J h' E₁ f') :
    E₁ ≤ E₀ + (b' - b) * Fintype.card P * vortexMean Λ plaq f +
      (h' - h) * Fintype.card E * fieldMean f := by
  have hn : 0 < ‖f‖ ^ 2 := by have := hf.ne_zero; positivity
  have h1 := hf'.lowest f
  rw [inner_twoFieldHamiltonian] at h1
  have h2 := h1.trans_eq (Complex.ofReal_re _)
  rw [energy_eq_means a b' J h' hf.ne_zero] at h2
  have h3 := le_of_mul_le_mul_right h2 hn
  rw [hf.energy_eq]
  linarith

end LGT.GroupElement

/-! ### The energy per vertex -/

namespace LGT.Hypercubic

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

/-- The number of the plaquettes for each vertex. -/
def squaresPerVertex (d : ℕ) : ℝ := d * (d - 1) / 2

theorem squaresPerVertex_pos (hd : 2 ≤ d) : 0 < squaresPerVertex d := by
  have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold squaresPerVertex
  nlinarith

variable (G) in
/-- **The sequence `E₀` consists of lowest energies** on the tori `(ℤ/L)^d`. -/
def AreLowest (d : ℕ) (a b J h : ℝ) (E₀ : ℕ → ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∃ f : EuclideanSpace ℂ (Link L d → G),
    IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h (E₀ L) f

variable (G) in
/-- **`x` is the lowest energy per vertex** in the limit of large tori. -/
def IsEnergyDensity (d : ℕ) (a b J h x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, AreLowest G d a b J h E₀ →
    Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- The least of the energies per vertex of the three simple states. -/
def leastOfThree (d : ℕ) (a b J h : ℝ) : ℝ :=
  min (d * a + d * h) (min (squaresPerVertex d * b + d * h) (d * a + J))

/-- A choice of lowest energies with their two-sided bound. -/
theorem exists_lowest (hd : 2 ≤ d) {a b J h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) : ∃ E₀ : ℕ → ℝ, AreLowest G d a b J h E₀ ∧ ∀ L : ℕ, 2 ≤ L →
      (1 - 1 / √(Fintype.card G)) * leastOfThree d a b J h * L ^ d ≤ E₀ L ∧
        E₀ L ≤ leastOfThree d a b J h * L ^ d := by
  have h2 : ∀ L : ℕ, ∃ E₀ : ℝ, (∀ [NeZero L], 2 ≤ L → ∃ f : EuclideanSpace ℂ (Link L d → G),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f) ∧
      (2 ≤ L → (1 - 1 / √(Fintype.card G)) * leastOfThree d a b J h * L ^ d ≤ E₀ ∧
        E₀ ≤ leastOfThree d a b J h * L ^ d) := fun L ↦ by
    by_cases hL : 2 ≤ L
    · have : NeZero L := ⟨by omega⟩
      obtain ⟨E₀, f, h3, h4⟩ := exists_groundEnergy_two_fields_dimensions (G := G) hd hL ha hb hJ hh
      exact ⟨E₀, fun _ ↦ ⟨f, h3⟩, fun _ ↦ h4⟩
    · exact ⟨0, fun h ↦ absurd h hL, fun h ↦ absurd h hL⟩
  choose E₀ hE using h2
  exact ⟨E₀, fun L _ hL ↦ (hE L).1 hL, fun L hL ↦ (hE L).2 hL⟩

namespace IsEnergyDensity

variable {a b J h x : ℝ} (he : IsEnergyDensity G d a b J h x)
include he

theorem bounds (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    (1 - 1 / √(Fintype.card G)) * leastOfThree d a b J h ≤ x ∧
      x ≤ leastOfThree d a b J h := by
  obtain ⟨E₀, h1, h2⟩ := exists_lowest (G := G) hd ha hb hJ hh
  have h3 := he E₀ h1
  have h4 : ∀ᶠ L : ℕ in atTop, (1 - 1 / √(Fintype.card G)) * leastOfThree d a b J h ≤
      E₀ L / (L : ℝ) ^ d ∧ E₀ L / (L : ℝ) ^ d ≤ leastOfThree d a b J h := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have hL2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
    rw [le_div_iff₀ hL2, div_le_iff₀ hL2]
    exact h2 L hL
  exact ⟨ge_of_tendsto h3 (h4.mono fun _ h ↦ h.1), le_of_tendsto h3 (h4.mono fun _ h ↦ h.2)⟩

/-- **The energy is concave in the couplings `b` and `h`.** -/
theorem concave (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {b' h' x' s s' y : ℝ} (he' : IsEnergyDensity G d a b' J h' x') (hb' : 0 ≤ b') (hh' : 0 ≤ h')
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (hss : s + s' = 1)
    (hy : IsEnergyDensity G d a (s * b + s' * b') J (s * h + s' * h') y) :
    s * x + s' * x' ≤ y := by
  have hb₀ : 0 ≤ s * b + s' * b' := by positivity
  have hh₀ : 0 ≤ s * h + s' * h' := by positivity
  obtain ⟨E, hE, -⟩ := exists_lowest (G := G) hd ha hb hJ hh
  obtain ⟨E', hE', -⟩ := exists_lowest (G := G) hd ha hb' hJ hh'
  obtain ⟨F, hF, -⟩ := exists_lowest (G := G) hd ha hb₀ hJ hh₀
  refine le_of_tendsto_of_tendsto (((he E hE).const_mul s).add ((he' E' hE').const_mul s'))
    (hy F hF) ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have : NeZero L := ⟨by omega⟩
  have hL2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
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
theorem eventually_densities (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {b' h' x' δ : ℝ} (he' : IsEnergyDensity G d a b' J h' x') (hb' : 0 ≤ b') (hh' : 0 ≤ h')
    (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ) (f : EuclideanSpace ℂ (Link L d → G)),
      IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
        x' - x - δ ≤ squaresPerVertex d * (b' - b) *
          vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f +
            d * (h' - h) * fieldMean f := by
  obtain ⟨E, hE, -⟩ := exists_lowest (G := G) hd ha hb hJ hh
  obtain ⟨E', hE', -⟩ := exists_lowest (G := G) hd ha hb' hJ hh'
  have h1 := (he' E' hE').sub (he E hE)
  filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self _ hδ)), eventually_ge_atTop 2]
    with L h2 hL _ E₀ f hf
  have hL2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  obtain ⟨f₁, hf₁⟩ := hE L hL
  obtain ⟨f₂, hf₂⟩ := hE' L hL
  have h3 := hf.energy_le_add hf₂
  have h4 := hf₁.energy_le_add hf
  simp only [sub_self, zero_mul, add_zero] at h4
  obtain ⟨-, c1, c2⟩ := cards_hypercubic (L := L) hd
  rw [c1, c2] at h3
  refine h2.le.trans ?_
  rw [← sub_div, div_le_iff₀ hL2, squaresPerVertex]
  linarith

/-- **The limit of the eigenvalue** of the theory with matter variables. -/
theorem tendsto_top (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {l : ℕ → ℝ} (hl : ∀ m : ℕ, ∃ φ : (Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))) → G) → ℝ,
      VariableRates.IsTop (Squares.rate a J)
        (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) (l m) φ) :
    Tendsto (fun m : ℕ ↦ l m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) atTop
      (𝓝 (d * a + squaresPerVertex d * b + (J + d * h) - x)) := by
  obtain ⟨E, hE, -⟩ := exists_lowest (G := G) hd ha hb hJ hh
  have h1 : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by simp only [id]; omega) tendsto_id
  have h2 := ((he E hE).comp h1).const_sub (d * a + squaresPerVertex d * b + (J + d * h))
  refine h2.congr fun m ↦ ?_
  have hL2 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  obtain ⟨f, hf⟩ := hE (2 * (m + 1)) (by omega)
  obtain ⟨φ, hφ⟩ := hl m
  obtain ⟨c0, c1, c2⟩ := cards_hypercubic (L := 2 * (m + 1)) hd
  have h3 := MatterVariables.lowest_eq (hypercubicSquares (2 * (m + 1)) d) ha hb hJ hh hf hφ
  rw [MatterVariables.volume, c0, c1, c2] at h3
  simp only [comp_apply]
  rw [h3, squaresPerVertex, eq_div_iff hL2.ne', sub_mul, div_mul_cancel₀ _ hL2.ne']
  ring

end IsEnergyDensity

/-! ### The corners -/

/-- The slopes of the energy on the two sides of `c` bound the densities. `S L` is the set of the
densities of the lowest states at the coupling `x`. -/
theorem densities_of_slopes {e : ℝ → ℝ} {κ ε c x δ : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (h1 : ∀ x y, 0 ≤ x → x < y → y < c → κ * (1 - ε) * (y - x) ≤ e y - e x)
    (h2 : ∀ x y, c < x → x < y → e y - e x ≤ κ * ε * (y - x)) (hx : 0 ≤ x) (hδ : 0 < δ)
    {S : ℕ → Set ℝ} (hS : ∀ y δ', 0 ≤ y → 0 < δ' → ∀ᶠ L in atTop, ∀ ρ ∈ S L,
      e y - e x - δ' ≤ κ * (y - x) * ρ) :
    ∀ᶠ L in atTop, ∀ ρ ∈ S L, (x < c → 1 - ε - δ ≤ ρ) ∧ (c < x → ρ ≤ ε + δ) := by
  rcases lt_trichotomy x c with h3 | rfl | h3
  · have h4 : 0 < κ * ((x + c) / 2 - x) := mul_pos hκ (by linarith)
    filter_upwards [hS ((x + c) / 2) _ (by linarith) (mul_pos h4 hδ)] with L h5 ρ hρ
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (not_lt.2 h3.le)⟩
    refine le_of_mul_le_mul_left ?_ h4
    linarith [h5 ρ hρ, h1 x ((x + c) / 2) hx (by linarith) (by linarith)]
  · exact .of_forall fun L ρ _ ↦ ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · have h4 : 0 < κ * (x - (x + c) / 2) := mul_pos hκ (by linarith)
    filter_upwards [hS ((x + c) / 2) _ (by linarith) (mul_pos h4 hδ)] with L h5 ρ hρ
    refine ⟨fun h ↦ absurd h (not_lt.2 h3.le), fun _ ↦ ?_⟩
    refine le_of_mul_le_mul_left ?_ h4
    linarith [h5 ρ hρ, h2 ((x + c) / 2) x (by linarith) (by linarith)]

omit [DecidableEq G] in
/-- A choice of the eigenvalues with positive eigenvectors. -/
theorem exists_tops (d : ℕ) {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) (b h : ℝ) :
    ∃ l : ℕ → ℝ, ∀ m : ℕ, ∃ φ : (Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))) → G) → ℝ,
      VariableRates.IsTop (Squares.rate a J)
        (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) (l m) φ := by
  choose l φ h using fun m : ℕ ↦ VariableRates.exists_isTop (G := G)
    (z := Squares.rate (E := Link (2 * (m + 1)) d) (V := Fin d → ZMod (2 * (m + 1))) a J)
    (fun u ↦ by rcases u with e | v; exacts [ha, hJ])
    (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h)
  exact ⟨l, fun m ↦ ⟨φ m, h m⟩⟩

/-- The number of the variables is at most three times that of the links, and of the plaquettes. -/
theorem card_variables_le (hd : 2 ≤ d) {n : ℝ} (hn : 1 ≤ n) (m : ℕ) {N : ℝ}
    (hN : N = n * ((2 * (m + 1) : ℕ) : ℝ) ^ d) :
    (Fintype.card (Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1)))) : ℝ) ≤ (d + 1) * N := by
  obtain ⟨c0, c1, -⟩ := cards_hypercubic (L := 2 * (m + 1)) hd
  have h1 : (0 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) ^ d := by positivity
  rw [Fintype.card_sum, Nat.cast_add, c0, c1, hN]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ d + 1) (sub_nonneg.2 hn)) h1]

theorem one_le_squaresPerVertex (hd : 2 ≤ d) : 1 ≤ squaresPerVertex d := by
  have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold squaresPerVertex
  nlinarith

/-- The error of the two-sided bound of the energy is small for groups of large order. -/
theorem exists_order_sqrt (M : ℝ) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → 1 / √(q : ℝ) * M ≤ 1 / 8 := by
  have h1 : Tendsto (fun q : ℕ ↦ 1 / √(q : ℝ) * M) atTop (𝓝 (0 * M)) :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1).mul_const M
  rw [zero_mul] at h1
  exact eventually_atTop.1 (h1.eventually (ge_mem_nhds (by norm_num)))

/-- **The jump of the energy in the field `h`**: between `A` and `B` all slopes of the energy per
vertex are nearly `d` before one point and nearly zero after it. -/
theorem exists_jump_field (hd : 2 ≤ d) {a J η T μ b A B : ℝ} {e : ℝ → ℝ}
    (he : ∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) (ha : 0 < a) (hb : 0 ≤ b)
    (hJ : 0 < J) (hη : 0 < η) (hη1 : η < 1 / 2) (hT : 0 < T) (hμ : 0 < μ) (hA : 0 ≤ A) (hAB : A < B)
    (hdens : ∀ h, 0 ≤ h → ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g) :
    ∃ c ∈ Set.Icc A B,
      (∀ x y, A < x → x < y → y < c → d * (1 - η) * (y - x) ≤ e y - e x) ∧
        ∀ x y, c < x → x < y → y < B → e y - e x ≤ d * η * (y - x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  choose l hl using exists_tops (G := G) d ha hJ b
  have hcard := fun m : ℕ ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.1
  have hpot : ∀ h (m : ℕ), (fun U ↦ b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U +
      h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U) =
        MatterVariables.pot (G := G) (hypercubicSquares (2 * (m + 1)) d) b h :=
    fun h m ↦ funext fun U ↦ (pot_eq b h U).symm
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump (X := G) (ι := fun m ↦ Link (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Aligned) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha.le hJ.le)
    (fun m U ↦ b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Link (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd hd1 m (hcard m)) hAB (div_pos hT hμ) hη hη1
    (fun h hh ↦ by simp only [hpot]; exact hdens h (hA.trans hh.1.le))
    (g := fun h ↦ (d * a + squaresPerVertex d * b + (J + d * h) - e h) / d) (l := l)
    (fun h m ↦ by rw [hpot]; exact hl h m)
    (fun h hh ↦ by
      have hh0 := hA.trans hh.1.le
      refine (((he h hh0).tendsto_top hd ha.le hb hJ.le hh0 (hl h)).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, ((d * a + squaresPerVertex d * b + (J + d * y) - e y) / d -
      (d * a + squaresPerVertex d * b + (J + d * x) - e x) / d) * d =
        d * (y - x) - (e y - e x) := fun x y ↦ by field_simp; ring
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith

/-- **The jump of the energy in the coupling `b`** of the plaquettes, as
`LGT.Hypercubic.exists_jump_field`. -/
theorem exists_jump_plaquette (hd : 2 ≤ d) {a J η T μ h A B : ℝ} {e : ℝ → ℝ}
    (he : ∀ b, 0 ≤ b → IsEnergyDensity G d a b J h (e b)) (ha : 0 < a) (hh : 0 ≤ h)
    (hJ : 0 < J) (hη : 0 < η) (hη1 : η < 1 / 2) (hT : 0 < T) (hμ : 0 < μ) (hA : 0 ≤ A) (hAB : A < B)
    (hdens : ∀ b, A < b → ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G d (m + 1) (m + 1) r, CircleLaw.slabLaw (T / μ) (Squares.rate a J)
          (MatterVariables.pot (hypercubicSquares (2 * (m + 1)) d) b h) r g) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c →
      squaresPerVertex d * (1 - η) * (y - x) ≤ e y - e x) ∧
        ∀ x y, c < x → x < y → y < B → e y - e x ≤ squaresPerVertex d * η * (y - x) := by
  have hD0 := squaresPerVertex_pos hd
  choose l hl using fun b ↦ exists_tops (G := G) d ha hJ b h
  have hcard : ∀ m : ℕ, (Fintype.card (Square (2 * (m + 1)) d) : ℝ) =
      squaresPerVertex d * ((2 * (m + 1) : ℕ) : ℝ) ^ d :=
    fun m ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.2
  have hpot : ∀ b (m : ℕ), (fun U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U +
      b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) =
        MatterVariables.pot (G := G) (hypercubicSquares (2 * (m + 1)) d) b h :=
    fun b m ↦ funext fun U ↦ by rw [pot_eq, add_comm]
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump (X := G) (ι := fun m ↦ Square (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Flat) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha.le hJ.le)
    (fun m U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Square (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd (one_le_squaresPerVertex hd) m (hcard m)) hAB (div_pos hT hμ)
    hη hη1 (fun b hb ↦ by simp only [hpot]; exact hdens b hb.1)
    (g := fun b ↦ (d * a + squaresPerVertex d * b + (J + d * h) - e b) / squaresPerVertex d)
    (l := l) (fun b m ↦ by rw [hpot]; exact hl b m)
    (fun b hb ↦ by
      have hb0 := hA.trans hb.1.le
      refine (((he b hb0).tendsto_top hd ha.le hb0 hJ.le hh (hl b)).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, ((d * a + squaresPerVertex d * y + (J + d * h) - e y) / squaresPerVertex d -
      (d * a + squaresPerVertex d * x + (J + d * h) - e x) / squaresPerVertex d) *
        squaresPerVertex d = squaresPerVertex d * (y - x) - (e y - e x) := fun x y ↦ by
    rw [← sub_div, div_mul_cancel₀ _ hD0.ne']; ring
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hD0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hD0.le
    rw [h3] at h4
    linarith

theorem leastOfThree_eq_field (d : ℕ) (a b J h : ℝ) :
    leastOfThree d a b J h = min (min (d * a) (squaresPerVertex d * b) + d * h) (d * a + J) := by
  rw [leastOfThree, ← min_assoc, min_add_add_right]

theorem leastOfThree_eq_plaquette (d : ℕ) (a b J h : ℝ) :
    leastOfThree d a b J h =
      min (d * h + squaresPerVertex d * b) (min (d * a + d * h) (d * a + J)) := by
  rw [leastOfThree, min_left_comm, add_comm (squaresPerVertex d * b)]

/-- A power of `1/q` is small for large `q`. -/
theorem exists_order_rpow (d : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    C * (q : ℝ) ^ (-densityExponent d) ≤ ε := by
  have h1 := ((tendsto_rpow_neg_atTop (densityExponent_pos d)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at h1
  exact eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))

/-- **The corner in `h` with a power of the order of the group**: as
`LGT.Hypercubic.exists_corner_field`, with `ε = C |G| ^ (-1 / (48 · 2 ^ d))`, and for every larger
`ε ≤ 1/4`. The number `C` depends on `d` and `K` only. -/
theorem exists_corner_field_rate (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
    ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) → ∃ h_c : ℝ, 0 < h_c ∧
      |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
        2 * (1 / √(Fintype.card G)) * (d * a + J) / d ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) ∧
      ∀ h δ, 0 ≤ h → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε - δ ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε + δ) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_densities hd K
  obtain ⟨q₂, hq₂⟩ := exists_order_sqrt ((d + 1) * K)
  refine ⟨C, hC, max q₁ q₂, fun G _ _ _ hG ε hCε hε4 a b J ha hb hJ hK e he ↦ ?_⟩
  obtain ⟨T, hT, hq₁⟩ := hq₁ G ((le_max_left _ _).trans hG)
  have hε : 0 < ε :=
    (mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)).trans_le hCε
  set μ := min (min a b) J with hμ
  have hμ0 : 0 < μ := lt_min (lt_min ha hb) hJ
  have hμJ : μ ≤ J := min_le_right _ _
  have hdens := fun h (hh : 0 ≤ h) ↦ hq₁ hCε hμ0
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hμJ
    ((le_max_left _ _).trans hK) ((le_max_right _ _).trans hK) hh
  have hθ := hq₂ _ ((le_max_right _ _).trans hG)
  set θ := 1 / √(Fintype.card G : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  set m₀ := min (d * a) (squaresPerVertex d * b)
  set m₁ := d * a + J with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  have hθm : θ * m₁ ≤ 1 / 8 * J := by
    have h1 : m₁ ≤ (d + 1) * K * μ := by
      have h2 := mul_le_mul_of_nonneg_left ((le_max_left a J).trans hK) hd0.le
      have h3 := (le_max_right a J).trans hK
      linarith
    calc θ * m₁ ≤ θ * ((d + 1) * K * μ) := mul_le_mul_of_nonneg_left h1 hθ0
      _ = θ * ((d + 1) * K) * μ := by ring
      _ ≤ 1 / 8 * μ := mul_le_mul_of_nonneg_right hθ hμ0.le
      _ ≤ _ := by linarith
  have hs : J / d ≤ (m₁ - m₀) / d := div_le_div_of_nonneg_right
    (by linarith [min_le_left (d * a) (squaresPerVertex d * b)]) hd0.le
  have hp : 2 * θ * m₁ / d < J / d := div_lt_div_of_pos_right (by linarith) hd0
  have hp0 : 0 ≤ 2 * θ * m₁ / d := by positivity
  obtain ⟨c, hc, hj1, hj2⟩ := exists_jump_field hd he ha hb.le hJ hε (by linarith) hT hμ0 le_rfl
    (B := (m₁ - m₀) / d + 2 * θ * m₁ / d + 1) (by linarith) fun h hh ↦ by
      filter_upwards [hdens h hh] with m hm
      filter_upwards [hm] with r hr _ using hr.1
  have hconc : ConcaveOn ℝ (Set.Ici 0) e := by
    refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
    refine (he x hx).concave hd ha.le hb.le hJ.le hx (he y hy) hb.le hy hs hs' hss ?_
    rw [← add_mul, hss, one_mul]
    exact he _ (add_nonneg (mul_nonneg hs hx) (mul_nonneg hs' hy))
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc hd0 hθ0 hm₁0.le hε4 (m₀ := m₀) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := (he x hx).bounds hd ha.le hb.le hJ.le hx
      rwa [leastOfThree_eq_field] at h1) le_rfl (by linarith) (by linarith) hc hj1 hj2
  have hc0 : 0 < c := by linarith [(abs_le.1 p1).1]
  refine ⟨c, hc0, p1, p2, p3, fun h δ hh hδ ↦ ?_⟩
  filter_upwards [densities_of_slopes hd0 hc0 p2 p3 hh hδ (S := fun L ↦ {ρ | ∃ (_ : NeZero L)
      (E₀ : ℝ) (f : EuclideanSpace ℂ (Link L d → G)), IsLowestTwoField (hypercubicTorus L d)
        (hypercubicSquares L d) a b J h E₀ f ∧ ρ = fieldMean f}) fun y δ' hy hδ' ↦ by
    filter_upwards [(he h hh).eventually_densities hd ha.le hb.le hJ.le hh (he y hy) hb.le hy hδ']
      with L h1 ρ ⟨_, E₀, f, hf, hρ⟩
    have h2 := h1 E₀ f hf
    rwa [sub_self, mul_zero, zero_mul, zero_add, ← hρ] at h2] with L h1 _ E₀ f hf
  exact h1 _ ⟨_, E₀, f, hf, rfl⟩

/-- **A corner of the energy in the field `h`, in every dimension `d ≥ 2`**, for all finite groups
of large order. Let `0 < ε ≤ 1/4` and let `K` bound `a` and `J` by the least of `a`, `b`, `J`.
There is `q₀` such that for every finite group `G` with at least `q₀` elements, abelian or not,
and the lowest energy `e h` per vertex in the limit of large tori, there is one `h_c > 0` with
`|h_c - h*| ≤ 2 (d a + J) / (d √|G|)`, `d h* = d a + J - min (d a) (d(d-1)/2 b)`, such that

* all slopes of `e` before `h_c` are at least `d (1 - ε)` and all slopes after it at most `d ε`;
* for `h < h_c` in every lowest state of a large torus the density of the links with `g_e ≠ 1` is at
  least `1 - ε - δ`, and for `h > h_c` at most `ε + δ`, for every `δ > 0`. -/
theorem exists_corner_field (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
    ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) → ∃ h_c : ℝ, 0 < h_c ∧
      |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
        2 * (1 / √(Fintype.card G)) * (d * a + J) / d ∧
      (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) ∧
      ∀ h δ, 0 ≤ h → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε - δ ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε + δ) := by
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_corner_field_rate hd K
  obtain ⟨q₂, hq₂⟩ := exists_order_rpow d C hε
  exact ⟨max q₁ q₂, fun G _ _ _ hG ↦ hq₁ G ((le_max_left _ _).trans hG) ε
    (hq₂ _ ((le_max_right _ _).trans hG)) hε4⟩

/-- **The corner in `b` with a power of the order of the group**: as
`LGT.Hypercubic.exists_corner_plaquette`, with `ε = C |G| ^ (-1 / (48 · 2 ^ d))`, and for every
larger `ε ≤ 1/4`. The number `C` depends on `d` and `K` only. -/
theorem exists_corner_plaquette_rate (hd : 2 ≤ d) (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ,
    ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, C * (Fintype.card G : ℝ) ^ (-densityExponent d) ≤ ε → ε ≤ 1 / 4 →
    ∀ a J h s : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < s →
    s = (min (d * a + d * h) (d * a + J) - d * h) / squaresPerVertex d →
    max a J ≤ K * min (min a J) s →
    ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsEnergyDensity G d a b J h (e b)) → ∃ b_c : ℝ, 0 < b_c ∧
      |b_c - s| ≤ 2 * (1 / √(Fintype.card G)) * min (d * a + d * h) (d * a + J) /
        squaresPerVertex d ∧
      (∀ x y, 0 ≤ x → x < y → y < b_c →
        squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
      ∀ b δ, 0 ≤ b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (b < b_c → 1 - ε - δ ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) ∧
          (b_c < b → vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε + δ) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hD0 := squaresPerVertex_pos hd
  have hD1 := one_le_squaresPerVertex hd
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_densities hd (2 * K)
  obtain ⟨q₂, hq₂⟩ := exists_order_sqrt ((d + 1) * K)
  refine ⟨C, hC, max q₁ q₂, fun G _ _ _ hG ε hCε hε4 a J h s ha hJ hh hs0 hs hK e he ↦ ?_⟩
  obtain ⟨T, hT, hq₁⟩ := hq₁ G ((le_max_left _ _).trans hG)
  have hε : 0 < ε :=
    (mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)).trans_le hCε
  set ν := min (min a J) s with hν
  have hν0 : 0 < ν := lt_min (lt_min ha hJ) hs0
  have hνs : ν ≤ s := min_le_right _ _
  have hνa : ν ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hνJ : ν ≤ J := (min_le_left _ _).trans (min_le_right _ _)
  have haK := (le_max_left a J).trans hK
  have hJK := (le_max_right a J).trans hK
  have hdens := fun b (hb : s / 2 < b) ↦ hq₁ hCε (half_pos hν0)
    (b := b) (by linarith : ν / 2 ≤ a) (by linarith) (by linarith : ν / 2 ≤ J) (by linarith)
    (by linarith) hh
  have hθ := hq₂ _ ((le_max_right _ _).trans hG)
  set θ := 1 / √(Fintype.card G : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  set m₁ := min (d * a + d * h) (d * a + J) with hm₁
  have hm₁0 : 0 < m₁ := lt_min (by positivity) (by positivity)
  have hθm : θ * m₁ ≤ 1 / 8 * s := by
    have h1 : m₁ ≤ (d + 1) * K * ν := by
      have h2 := mul_le_mul_of_nonneg_left haK hd0.le
      have h3 : m₁ ≤ d * a + J := min_le_right _ _
      linarith
    calc θ * m₁ ≤ θ * ((d + 1) * K * ν) := mul_le_mul_of_nonneg_left h1 hθ0
      _ = θ * ((d + 1) * K) * ν := by ring
      _ ≤ 1 / 8 * ν := mul_le_mul_of_nonneg_right hθ hν0.le
      _ ≤ _ := by linarith
  have hp : 2 * θ * m₁ / squaresPerVertex d ≤ s / 4 :=
    (div_le_self (by positivity) hD1).trans (by linarith)
  obtain ⟨c, hc, hj1, hj2⟩ := exists_jump_plaquette hd he ha hh hJ hε (by linarith) hT
    (half_pos hν0) (half_pos hs0).le (B := 2 * s) (by linarith) fun b hb ↦ by
      filter_upwards [hdens b hb] with m hm
      filter_upwards [hm] with r hr _ using hr.2
  have hconc : ConcaveOn ℝ (Set.Ici 0) e := by
    refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
    refine (he x hx).concave hd ha.le hx hJ.le hh (he y hy) hy hh hs hs' hss ?_
    rw [← add_mul s s' h, hss, one_mul]
    exact he _ (add_nonneg (mul_nonneg hs hx) (mul_nonneg hs' hy))
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc hD0 hθ0 hm₁0.le hε4 (m₀ := d * h) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := (he x hx).bounds hd ha.le hx hJ.le hh
      rwa [leastOfThree_eq_plaquette] at h1) (half_pos hs0).le (by rw [← hs]; linarith)
    (by rw [← hs]; linarith) hc hj1 hj2
  rw [← hs] at p1
  have hc0 : 0 < c := by linarith [(abs_le.1 p1).1]
  refine ⟨c, hc0, p1, p2, p3, fun b δ hb hδ ↦ ?_⟩
  filter_upwards [densities_of_slopes hD0 hc0 p2 p3 hb hδ (S := fun L ↦ {ρ | ∃ (_ : NeZero L)
      (E₀ : ℝ) (f : EuclideanSpace ℂ (Link L d → G)), IsLowestTwoField (hypercubicTorus L d)
        (hypercubicSquares L d) a b J h E₀ f ∧
          ρ = vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f}) fun y δ' hy hδ' ↦ by
    filter_upwards [(he b hb).eventually_densities hd ha.le hb hJ.le hh (he y hy) hy hh hδ']
      with L h1 ρ ⟨_, E₀, f, hf, hρ⟩
    have h2 := h1 E₀ f hf
    rwa [sub_self, mul_zero, zero_mul, add_zero, ← hρ] at h2] with L h1 _ E₀ f hf
  exact h1 _ ⟨_, E₀, f, hf, rfl⟩

/-- **A corner of the energy in the coupling `b` of the plaquettes, in every dimension `d ≥ 2`**,
for all finite groups of large order, at fixed `a, J > 0` and `h ≥ 0`. Let
`d(d-1)/2 b* = min (d a + d h) (d a + J) - d h > 0`, and let `K` bound `a` and `J` by the least of
`a`, `J`, `b*`. There is one `b_c` with `|b_c - b*| ≤ 4 min (d a + d h) (d a + J) / (d(d-1) √|G|)`
such that the slopes of the energy per vertex in `b` are at least `d(d-1)/2 (1 - ε)` before `b_c`
and at most `d(d-1)/2 ε` after it, and the density of the plaquettes with nontrivial holonomy in
every lowest state of a large torus is at least `1 - ε - δ` before `b_c` and at most `ε + δ` after
it. -/
theorem exists_corner_plaquette (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a J h s : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < s →
    s = (min (d * a + d * h) (d * a + J) - d * h) / squaresPerVertex d →
    max a J ≤ K * min (min a J) s →
    ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsEnergyDensity G d a b J h (e b)) → ∃ b_c : ℝ, 0 < b_c ∧
      |b_c - s| ≤ 2 * (1 / √(Fintype.card G)) * min (d * a + d * h) (d * a + J) /
        squaresPerVertex d ∧
      (∀ x y, 0 ≤ x → x < y → y < b_c →
        squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
      (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
      ∀ b δ, 0 ≤ b → 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (b < b_c → 1 - ε - δ ≤ vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f) ∧
          (b_c < b → vortexMean (hypercubicTorus L d) (hypercubicSquares L d) f ≤ ε + δ) := by
  obtain ⟨C, hC, q₁, hq₁⟩ := exists_corner_plaquette_rate hd K
  obtain ⟨q₂, hq₂⟩ := exists_order_rpow d C hε
  exact ⟨max q₁ q₂, fun G _ _ _ hG ↦ hq₁ G ((le_max_left _ _).trans hG) ε
    (hq₂ _ ((le_max_right _ _).trans hG)) hε4⟩

/-- **The corner in `h` for large `a`**: if `b` and `J` are comparable and `a = K max b J` with
`K ≥ 2 d`, then the one corner `h_c` is between `a/2` and `2a`, and the density of the links with
`g_e ≠ 1` in every lowest state of a large torus is at least `1 - ε` before it and at most `ε` after
it. -/
theorem exists_corner_field_large (hd : 2 ≤ d) {K : ℝ} (hK : 2 * d ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ a b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J → a = K * max b J →
    ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsEnergyDensity G d a b J h (e h)) →
    ∃ h_c : ℝ, a / 2 < h_c ∧ h_c < 2 * a ∧
      ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
        (f : EuclideanSpace ℂ (Link L d → G)),
        IsLowestTwoField (hypercubicTorus L d) (hypercubicSquares L d) a b J h E₀ f →
          (h < h_c → 1 - ε ≤ fieldMean f) ∧ (h_c < h → fieldMean f ≤ ε) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hε' : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  obtain ⟨q₁, hq₁⟩ := exists_corner_field hd (K * K) hε' (min_le_right _ _)
  obtain ⟨q₂, hq₂⟩ := exists_order_sqrt 2
  refine ⟨max q₁ q₂, fun G _ _ _ hG a b J hb hJ hbJ ha e he ↦ ?_⟩
  have hθ := hq₂ _ ((le_max_right _ _).trans hG)
  have hM0 : 0 < max b J := lt_max_of_lt_left hb
  have hKM : 2 * d * max b J ≤ a := ha ▸ mul_le_mul_of_nonneg_right hK hM0.le
  have hMa : max b J ≤ a := by nlinarith
  have hdM : 2 * max b J ≤ d * max b J := mul_le_mul_of_nonneg_right hd2 hM0.le
  have ha0 : 0 < a := by linarith
  have hba := (le_max_left b J).trans hMa
  have hJ1 := le_max_right b J
  have hμ : min (min a b) J = min b J := by rw [min_eq_right hba]
  have haK : a ≤ K * K * min b J := by
    rw [ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbJ (by linarith)
  obtain ⟨c, -, hc, -, -, hden⟩ := hq₁ G ((le_max_left _ _).trans hG) a b J ha0 hb hJ
    (by rw [hμ]; exact max_le haK ((hJ1.trans hMa).trans haK)) e he
  have hD : squaresPerVertex d * b ≤ d * a / 4 := by
    have h1 : d * (d - 1) / 2 * b ≤ d * (d / 2) * max b J :=
      mul_le_mul (by nlinarith) (le_max_left _ _) hb.le (by positivity)
    unfold squaresPerVertex
    nlinarith [mul_le_mul_of_nonneg_left hKM hd0.le]
  have hmin : min (d * a) (squaresPerVertex d * b) = squaresPerVertex d * b :=
    min_eq_right (hD.trans (by linarith [mul_pos hd0 ha0]))
  have hJd : J ≤ d * a / 8 := by nlinarith
  have hDb : 0 < squaresPerVertex d * b := mul_pos (squaresPerVertex_pos hd) hb
  have herr : 2 * (1 / √(Fintype.card G : ℝ)) * (d * a + J) ≤ 1 / 8 * (d * a + J) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [hmin, show c - (d * a + J - squaresPerVertex d * b) / d =
    (d * c - (d * a + J - squaresPerVertex d * b)) / d by field_simp, abs_div, abs_of_pos hd0,
    div_le_div_iff_of_pos_right hd0, abs_le] at hc
  have hda : 0 < d * a := mul_pos hd0 ha0
  refine ⟨c, lt_of_mul_lt_mul_left (by linarith [hc.1]) hd0.le,
    lt_of_mul_lt_mul_left (by linarith [hc.2]) hd0.le, fun h hh ↦ ?_⟩
  have hmε := min_le_left (ε / 2) (1 / 4)
  filter_upwards [hden h (ε / 2) hh (by linarith)] with L h1 _ E₀ f hf
  obtain ⟨h2, h3⟩ := h1 E₀ f hf
  exact ⟨fun h4 ↦ by linarith [h2 h4], fun h4 ↦ by linarith [h3 h4]⟩

end LGT.Hypercubic

end
