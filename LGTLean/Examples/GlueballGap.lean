/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimum
import LGTLean.Examples.GlueballOrientedBand
import LGTLean.Reduction.BandComparison

/-!
# The mass gap of `SU(N)` lattice gauge theory on a torus for `N ≥ 4`

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)`
gauge theory on the torus `(ℤ/L)^D`, acting on gauge-invariant states. Its first band consists of
the states near the electric energy `4 a C_F` of one plaquette loop above the vacuum,
`C_F = (N² - 1) / (2 N)`. `IsLinkBasis.IsOrientedBand` (in
`LGTLean/Examples/GlueballOrientedBand.lean`) contains the vacuum `Ψ 0`, the other eigenstates
`Ψ k` of the band with energies `E k`, and the matrix `t` of `H` in an orthonormal basis indexed
by the oriented plaquettes, known to second order in the coupling.

For `N ≥ 4`, `D ≥ 2`, `L ≥ 5` and small `|x| / a`, the least excitation energy, over all
gauge-invariant states orthogonal to the vacuum, is

    a · 4 C_F + c(N, D) x² / a + O(|x|³ / a²),

with an error constant independent of `L`, and it is attained at a state of the band. The
coefficient `c(N, D)` is `parityLower N D r`, where `r = lightParity N D` is the charge
conjugation parity with the lower energy: odd for `D = 2`, `N ≥ 5`, and even otherwise.

The proof matches the energies of the band with the eigenvalues of the explicit second-order
matrix and uses its least eigenvalue.

## Main definitions

* `LGT.YangMills.massSecond`: the energy through second order.

## Main results

* `LGT.YangMills.exists_glueball_gap_torus`: the expansion of the gap on all tori of side `L ≥ 5`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Band

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c}
  {L D : ℕ} [NeZero L]

variable {ε a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- Suppose that `M - a ε` is the least eigenvalue of the second-order matrix (`orientedShifts`).
Then the least energy `E k`, `k ≠ 0`, of the band satisfies `|E k - E 0 - M| ≤ K (θ³ / a²) S`, with
`S = plaquetteSum D (D (D - 1))`. -/
theorem IsLinkBasis.IsOrientedBand.minimum_of_isLeast
    {β : PlaquetteIndex L D → ℂ} {M : ℝ} (h : hb.IsOrientedBand β ε a θ K g Ψ E Φ t)
    (hL : 5 ≤ L) (hK : 0 < K) (hθ : 0 < θ)
    (hleast : IsLeast (Set.range (orientedShifts N a β)) (M - a * ε)) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - M| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Plane D × Bool)) := by
  obtain ⟨Ψ', τ, hΨ', hs, he, hτ⟩ := h.matching hL hK hθ
  have hr : Set.range τ = Set.range (fun j : Fin m ↦ E j.succ) :=
    range_energy_eq_of_span_eq
      (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
      hΨ' (h.isolated.orthonormal.comp Fin.succ (Fin.succ_injective _))
      he (fun j ↦ h.isolated.eigen j.succ) (hs.trans h.isolated.span_eq)
  obtain ⟨⟨i, hi⟩, hle⟩ := hleast
  have hm : τ i ∈ Set.range (fun j : Fin m ↦ E j.succ) := hr ▸ (Set.mem_range_self i)
  obtain ⟨j, hj⟩ := hm
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase (0 : Fin (m + 1))) E
    ⟨j.succ, by simp⟩
  have hk0 := (Finset.mem_erase.1 hk).1
  refine ⟨k, hk0, fun l hl ↦ hk' l (by simp [hl]), abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    have hm' : E l.succ ∈ Set.range τ := by rw [hr]; exact ⟨l, rfl⟩
    obtain ⟨r, hr'⟩ := hm'
    have h1 := (abs_le.1 (hτ r)).1
    rw [hr'] at h1
    linarith [hle (Set.mem_range_self r)]
  · have h1 := (abs_le.1 (hτ i)).2
    rw [hi] at h1
    change E j.succ = τ i at hj
    linarith [hk' j.succ (by simp)]

omit [μ.IsMulLeftInvariant] in
/-- If `g ≤ ε / 8`, every energy of the band satisfies `E 0 < E k ≤ E 0 + a (ε + g)`. -/
theorem IsLinkBasis.IsOrientedBand.window
    {β : PlaquetteIndex L D → ℂ} (h : hb.IsOrientedBand β ε a θ K g Ψ E Φ t)
    (ha : 0 < a) (he : 0 < ε) (hg' : g ≤ ε / 8) {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + a * (ε + g) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (h.energy k hk)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg' ha.le]

/-- The mass gap through second order at the coupling `-x` of all plaquettes, for `N ≥ 4`:
`4 a C_F + parityLower N D r · x² / a`, where `r = lightParity N D` is the parity with the lower
energy. -/
def massSecond (N D : ℕ) (a x : ℝ) : ℝ :=
  a * (4 * fundamentalCasimir (Fin N)) + parityLower N D (lightParity N D) * (x ^ 2 / a)

omit [μ.IsMulLeftInvariant] in
/-- For `N ≥ 4`, `D ≥ 2` and `L ≥ 5`, the least energy `E k`, `k ≠ 0`, of the band at the uniform
coupling `-x` satisfies `|E k - E 0 - massSecond N D a x| ≤ K (θ³ / a²) S`, with
`S = plaquetteSum D (D (D - 1))`. -/
theorem IsLinkBasis.IsOrientedBand.minimum {x : ℝ}
    (h : hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N)) a θ K g Ψ E Φ t)
    (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a)
    (hK : 0 < K) (hθ : 0 < θ) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - massSecond N D a x| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Plane D × Bool)) := by
  refine h.minimum_of_isLeast hL hK hθ ?_
  rw [orientedShifts_eq hN, massSecond, add_sub_cancel_left]
  exact isLeast_glueballShifts hN hD (by omega) ha x

end Band

/-- **The mass gap of `SU(N)` on a torus through second order, for `N ≥ 4`.** Let `D ≥ 2`. There are
`x₀, K' > 0` such that for all `L ≥ 5`, `a > 0` and `0 < |x| ≤ x₀ a`, the least energy above the
vacuum of a gauge-invariant state orthogonal to it is attained at an eigenstate of the band and
differs from `massSecond N D a x` by at most `K' |x|³ / a²`. The constants depend on `N` and `D`,
and not on `L`. -/
theorem exists_glueball_gap_torus {N : ℕ} (hN : 4 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
        g ≤ fundamentalCasimir (Fin N) / 2 ∧
      ∀ {L : ℕ} [NeZero L] {a x : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N))
            a |x| K g Ψ E Φ t ∧
          ∃ k, k ≠ 0 ∧ E 0 < E k ∧
            IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
              (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ e, a * C (y e).1)
              (∑ p : PlaquetteIndex L D, hb.magneticOperator (-(x : ℂ))
                (hypercubicSquares L D p).2.steps) (Ψ 0) (E 0)) (E k - E 0) ∧
            |E k - E 0 - massSecond N D a x| ≤ K' * (|x| ^ 3 / a ^ 2) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isOrientedBand (by omega) hT hR hb hl D
  have hsum := one_le_plaquetteSum D (Fintype.card (Plane D × Bool))
  refine ⟨b, C, o, hb, hR, x₀, K, K * plaquetteSum D (Fintype.card (Plane D × Bool)),
    g, by positivity, hK, by positivity, hg, hg', ?_⟩
  intro L _ a x m hL ha hx' hxa hm
  have hβ : ‖-(x : ℂ)‖ ≤ |x| := by simp
  have hθ := abs_pos.2 hx'
  obtain ⟨Ψ, E, Φ, t, h⟩ := H hL ha hθ hxa (fun _ ↦ hβ) hm
  obtain ⟨k, hk, hle, hu⟩ := h.minimum hN hD hL ha hK hθ
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨h0, h1⟩ := h.window ha (by positivity) (by linarith) hk
  exact ⟨Ψ, E, Φ, t, h, k, hk, h0, h.isolated.isLeast_excitationEnergies
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hk hle h1,
    hu.trans_eq (by ring)⟩

end LGT.YangMills
