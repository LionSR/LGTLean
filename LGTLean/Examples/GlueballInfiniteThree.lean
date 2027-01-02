/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballBlochThree
import LGTLean.Reduction.SpectralMatching
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# The first band of `SU(3)` lattice gauge theory on `ℤ^D` through second order

Let `H = a ∑_e E_e² + β ∑_p (tr U_p + h.c.)` be the Hamiltonian of pure `SU(3)` gauge theory on
`ℤ^D`, with `β` real of either sign, in the gauge-invariant sector of the Hilbert space of the
vacuum. For `|β| ≤ θ ≤ x₀ a` there are matrices `M(k)`, with one index for each coordinate plane
with an orientation, such that

* the spectrum of `H` consists of `0`, of the eigenvalues of `M(k)` at real `k`, which lie in
  `[a, a (16/3 + g/4)]`, and of numbers at least `a (16/3 + g/2)`;
* the eigenvalues of `M(k)`, with multiplicity, can be matched with those of the explicit
  second-order matrix `blochThree a β k`, up to an error of order `θ³ / a²` uniform in `k`.

The number `16 a / 3` is the electric energy of one plaquette loop. The bands of the tori of side
`L ≥ 5` have the same constants.

## Main definitions

* `LGT.YangMills.IsGlueballSpectrumThree`: the two properties above.
* `LGT.YangMills.absoluteConstantThree`: the constant of the error.

## Main results

* `LGT.YangMills.exists_glueball_dispersion_three`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ
local notation "D₃" => specialUnitaryHom (Fin 3)

variable {L D : ℕ} {p q r w : PlaquetteIndex L D} {s t : Bool}

open FluxTail PatternGap ProductVacuum
open scoped TensorProduct

/-- The constant of the error of the eigenvalues, if the entries of the hopping matrix have the
error `K u e^{-dist / 4}`: `max 1 (D (D - 1)) · K · cubeMass D (1 / 4)`, where `cubeMass D (1 / 4)`
bounds the sum of the exponential over the lattice. -/
def absoluteConstantThree (D : ℕ) (K : ℝ) :=
  max 1 (Fintype.card (Plane D × Bool) : ℝ) * (K * cubeMass D (1 / 4))

theorem absoluteConstantThree_pos (D : ℕ) {K : ℝ} (hK : 0 < K) :
    0 < absoluteConstantThree D K :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (mul_pos hK (cubeMass_pos _ (by norm_num)))

/-- For `K > 0` and `u ≥ 0`, `D (D - 1) · K u cubeMass D (1 / 4) ≤ absoluteConstantThree D K · u`.
-/
theorem absoluteConstantThree_bound (D : ℕ) {K u : ℝ} (hK : 0 < K) (hu : 0 ≤ u) :
    Fintype.card (Plane D × Bool) * (K * u * cubeMass D (1 / 4)) ≤
      absoluteConstantThree D K * u := by
  have h := cubeMass_pos D (by norm_num : (0 : ℝ) < 1 / 4)
  unfold absoluteConstantThree
  exact le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
    (le_of_eq (by ring))

/-- The set `σ` is the spectrum of a Hamiltonian with vacuum energy `0` whose excitations below
`a (16 / 3 + g / 2)` are the eigenvalues of the matrices `M(k)`, and these agree with the
second-order matrices `blochThree a β k` up to `δ`. -/
structure IsGlueballSpectrumThree (a β g δ : ℝ) (σ : Set ℂ)
    (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ) : Prop where
  /-- At every real momentum the eigenvalues of `M(k)`, with multiplicity, can be paired with those
  of `blochThree a β k` such that the members of each pair differ by at most `δ`. -/
  matched : ∀ k : Fin D → ℝ, MatchesSpectrum (M fun μ ↦ k μ) (blochThree a β fun μ ↦ k μ) δ
  /-- The eigenvalues of `M(k)` belong to `σ` and are real numbers in `[a, a (16 / 3 + g / 4)]`. -/
  band : ∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
    z ∈ σ ∧ z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ a * (16 / 3 + g / 4)
  /-- Every other point of `σ` is `0` or a real number at least `a (16 / 3 + g / 2)`. -/
  rest : ∀ z ∈ σ, z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
    ∃ e : ℝ, z = e ∧ a * (16 / 3 + g / 2) ≤ e

variable (μ : Measure G₃) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G₃ d) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra D₃} (hT : IsColourBasis T)

/-- **The first band of `SU(3)` in infinite volume, with a cubic error.** There are `x₀, K, g > 0`
such that for `|β| ≤ θ ≤ x₀ a` the gauge-invariant spectrum below `a (16 / 3 + g / 2)` consists of
`0` and of the eigenvalues of matrices `M(k)`, `k` real. These eigenvalues are matched, with
multiplicity, with those of the explicit matrix `blochThree a β k`, up to
`absoluteConstantThree D K · θ³ / a²`. The matrices `M(k)` are the limits of those of the tori of
side `L ≥ 5`, whose bands have the same constants. -/
theorem exists_glueball_dispersion_three (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space D₃)) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a β θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → |β| ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D (fundamentalCasimir (Fin 3))
            a (β : ℂ) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd β a θ K g (blochConstant K D) M ∧
          IsGlueballSpectrumThree a β g (absoluteConstantThree D K * (θ ^ 3 / a ^ 2))
            (spectrumSet (hb.gaugeInvariantFlow hT hs).generator) M ∧
          ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) (Σ J, d J × d J))
            (t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ) (lam : (Fin D → ZMod L) → ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (β : ℂ)) a θ K g Ψ E Φ t lam := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool le_rfl hT hR hb hl D
  have hc := fundamentalCasimir_three
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Plane D × Bool)
    (dir := Prod.fst) (ori := Prod.snd) hR hT (by rw [hc]; norm_num) hx₀ hK hg
      fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  have hD : 0 < cubeMass D (1 / 4) := cubeMass_pos _ (by norm_num)
  refine ⟨b, C, o, hb, hR, x₁, K, g, hx₁, hK, hg, ?_⟩
  intro a β θ ha hθ hθx hβ
  have hβ' : ‖(β : ℂ)‖ ≤ θ := by simpa using hβ
  obtain ⟨M, hM, h1, hs, h2, h3⟩ := Hx ha hθ hθx hβ'
  have hband (L : ℕ) [NeZero L] (hL : 5 ≤ L) :=
    H (β := fun _ ↦ (β : ℂ)) hL ha hθ (hθx.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le))
      (fun _ ↦ hβ') rfl
  refine ⟨hs, M, hM, ⟨fun k ↦ ?_, fun k z hz ↦ ?_, fun z hz ↦ ?_⟩, fun L _ hL ↦ ⟨_, hband L hL⟩⟩
  · have hS : Continuous (fun k : Fin D → ℝ ↦ blochThree a β fun μ ↦ k μ) :=
      (continuous_blochThree a β).comp
        (show Continuous (fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ)) by fun_prop)
    let ε := K * (θ ^ 3 / a ^ 2) * cubeMass D (1 / 4)
    have hε : 0 ≤ ε := by unfold ε; positivity
    obtain ⟨N, hN, hNM, hNS⟩ := hM.exists_isHermitian_of_approx hS (ε := ε)
      (fun L _ hL ↦ by
        obtain ⟨Ψ, E, Φ, t, lam, h⟩ := hband L hL
        exact ⟨_, Ψ, E, Φ, t, lam, h, fun k hk ↦ h.norm_blochMatrix_sub_three hT hL ha hk⟩) k
    refine MatchesSpectrum.of_close hNM hN (blochThree_hermitian _ _ _) hε hNS ?_
    exact absoluteConstantThree_bound D hK (by positivity)
  · obtain ⟨hi, he⟩ := h1 k z hz
    have h4 : |z.re - 4 * a * fundamentalCasimir (Fin 3)| ≤
        a * min (min 1 (fundamentalCasimir (Fin 3))) (g / 4) :=
      (Complex.abs_re_le_norm (z - ((4 * a * fundamentalCasimir (Fin 3) : ℝ) : ℂ))).trans he
    have h5 := mul_le_mul_of_nonneg_left
      ((min_le_left (min 1 (fundamentalCasimir (Fin 3))) (g / 4)).trans (min_le_left _ _)) ha.le
    have h6 := mul_le_mul_of_nonneg_left
      (min_le_right (min 1 (fundamentalCasimir (Fin 3))) (g / 4)) ha.le
    rw [hc] at h4 h5 h6
    exact ⟨h2 k z hz, hi, by linarith [(abs_le.mp h4).1], by linarith [(abs_le.mp h4).2]⟩
  · refine (h3 z hz).imp_right (Or.imp_right fun ⟨e, he, h4⟩ ↦ ⟨e, he, le_trans (le_of_eq ?_) h4⟩)
    rw [hc]
    ring

end LGT.YangMills

end
