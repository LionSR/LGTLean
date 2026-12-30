/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.MagneticBand
import LGTLean.Models.YangMills.ExteriorFlux.QuadraticPotential

/-!
# Quadratic width of the lowest magnetic string band

At fixed rank and incidence bounds, the sufficient separation condition
for a string with a height certificate of length `R` scales as `η = O(1/√R)`. No
assumption rules out crossings or degeneracy within the band.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions LGT.QubitEmbedding

noncomputable section

namespace LGT.YangMills

private theorem separate_quadratic_intervals {t u g h δ s L : ℝ} {b : ℕ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ g / 2)
    (hs : s ≤ L + b) (ht : u + g * b ≤ t) (hgap : t = u ∨ u + h ≤ t) :
    let r := δ * s + g / 2 * b
    (u - δ * L ≤ t - r ∧ t + r ≤ u + δ * L) ∨
      u + min h (g / 2) - δ * (L + 1) ≤ t - r := by
  intro r
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have hs' : s ≤ L := by simpa only [hb, Nat.cast_zero, add_zero] using hs
    have hr : r ≤ δ * L := by
      simpa only [r, hb, Nat.cast_zero, mul_zero, add_zero] using mul_le_mul_of_nonneg_left hs' hδ
    rcases hgap with rfl | ht
    · exact Or.inl ⟨sub_le_sub le_rfl hr, add_le_add le_rfl hr⟩
    exact Or.inr (sub_le_sub ((add_le_add_right (min_le_left _ _) _).trans ht)
      (hr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ)))
  right
  refine le_trans ?_ (unforced_interval_lower hδ hs ht)
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h2 := le_mul_of_one_le_right (sub_nonneg.mpr hδ') h1
  linarith only [h2, min_le_right h (g / 2)]

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}
  {P : Type*} [Fintype P] {w : ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
  {p : Λ.Path x y} {Δ v : ℝ} {k d : ℕ}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "C₁" => fundamentalCasimir (Fin N)
local notation "M₀" => staticPair D₀ (exteriorHom N a.val) x y
local notation "B₀" => pairBasis (CompoundIndex N a.val) x y
local notation "𝓢" => GaugeSystem.physical (system Λ M₀)

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- **Quadratic stability with exact multiplicity.** The electric string
band of `M` shortest paths survives with half-width at most `δ R` above
the pure vacuum. This counts the first `M` variational levels of the
full Hamiltonian, numbered from zero. The next level, if present, has
a certified gap of at least `min(w linkPrice, g/2) - (2R+1)δ`. -/
theorem exteriorPair_magnetic_band_quadratic
    (hT : IsColourBasis T) (hxy : x ≠ y) (ha : a ≠ 0) (hw : 0 < w)
    (hheight : HasStringHeight Λ plaq x y p.length a.valMinAbs.natAbs)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (hs : IsStrongCoupling Λ N (fun _ ↦ w) plaq β C₁ Δ v k d)
    (hsmall : 4 * k * d * dressingError v k d ≤ w * unforcedPrice a)
    (hsep : (2 * (p.length : ℝ) + 1) *
      packingError (w * unforcedPrice a) Δ (dressingError v k d) k d <
        min (w * linkPrice N) (w * unforcedPrice a / 2)) (m : ℕ) :
    let U := w * (p.length * fluxCost a)
    let g := w * unforcedPrice a
    let δ := packingError g Δ (dressingError v k d) k d
    let M := Nat.card {q : Λ.Path x y // ∀ r : Λ.Path x y, q.length ≤ r.length}
    let A := couplingHamiltonian Λ M₀ T (fun _ ↦ w) β plaq
    let Z := minMaxValue B₀ μ A 𝓢 m - vacuumEnergy Λ T μ (fun _ ↦ w) plaq β
    (m < M → (rayleighBounds B₀ μ A 𝓢 m).Nonempty ∧ |Z - U| ≤ δ * p.length) ∧
    (M ≤ m → (rayleighBounds B₀ μ A 𝓢 m).Nonempty →
      U + min (w * linkPrice N) (g / 2) - δ * (p.length + 1) ≤ Z) := by
  intro U g δ M A Z
  have hshort := hheight.le_length
  have hδ : δ ∈ Set.Icc 0 (g / 2) :=
    hs.packingError_mem_Icc (mul_pos hw (unforcedPrice_pos ha)) hsmall
  obtain ⟨φ, hφ, hx, hy, hmark⟩ := hheight
  refine exteriorPair_magnetic_band_of_intervals ha hT hxy hw hshort μ hs
    (ρ := fun J ↦ δ * J.card + g / 2 * (Λ.unforcedLinks φ p.length J).card)
    (fun h ↦ isCutoffError_exterior μ hxy ha hw hp hs hsmall hφ hx hy hmark h)
    (mul_nonneg hδ.1 (Nat.cast_nonneg _)) ?_ ?_ ?_ m
  · change (2 * (p.length : ℝ) + 1) * δ < min (w * linkPrice N) (g / 2) at hsep
    linarith only [hsep]
  · exact (sub_le_self _ (mul_nonneg hδ.1 (by positivity))).trans
      (add_le_add_right (min_le_left _ _) _)
  intro ξ hξ
  let J := univ.filter fun e ↦ ξ e ≠ 0
  let B := Λ.unforcedLinks φ p.length J
  have he := (physicalLinkEnergies_unforced hT hxy ha hφ hx hy hξ).2
  have ht : U + g * B.card ≤ ∑ e, w * ξ e := by
    unfold U g
    rw [← mul_sum, mul_assoc w, mul_comm (unforcedPrice a), ← mul_add]
    exact mul_le_mul_of_nonneg_left he hw.le
  have hJ : (J.card : ℝ) ≤ p.length + (B.card : ℝ) := by
    exact_mod_cast Λ.card_le_add_card_unforcedLinks φ p.length J
  exact separate_quadratic_intervals hδ.1 hδ.2 hJ ht
    (physicalLinkEnergies_exteriorPair_gap ha hT hxy hw hshort hξ)

end LGT.YangMills
