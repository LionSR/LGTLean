/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors, TNLean contributors
-/
import LGTLean.Net.ProductTerms.CutBudget
import LGTLean.Net.ProductTerms.TruncationConstant
import LGTLean.States.PEPS.SiteDimensions.EnergyTerms
import QICLean.ManyBody.Entropy.SupportedMarginalTails
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Marginal tails of the truncated constraints for sites of different dimensions

The sum of the truncated constraints of `LGTLean/States/PEPS/SiteDimensions/EnergyTerms.lean` has a
gapped ground state `Ω₀` close to `Ω`, and every marginal of `Ω₀` satisfies the bounds of Lemma 3.1
of the area-law manuscript on the moments and the tail of the surprisal. This is the content of
`TNLean/PEPS/AreaLaw/Scanner/Statuses/ActualMarginalTails.lean`, there for sites of one dimension
`q` and for the constraints of a finite-range Hamiltonian.

Here the sites have dimensions `q v`, and the constraints are a finite family `k_i` with anchors on
an arbitrary finite graph: `0 ≤ k_i ≤ 1`, `k_i Ω = 0`, `∑ k_i ≥ g (1 - |Ω⟩⟨Ω|)`, with tails
`C e^{-c √l}` about the anchors. **The gap `g` of the sum is a hypothesis.** A site at distance `d`
from the compact set `S₀` of the scanner may anchor `μ (d + 1)²` constraints, and
`μ |S₀| ≤ C₀ n²` is assumed. The constant of the base radius depends on `C, c, g, K_b, C₀` only
(`LGT.SiteDimensions.exists_moment_tail_bounds`).

**The dimensions near the region only.** The dimensions enter through the budget of the cut. For a
cut `B ⊆ S₀` it is bounded with the dimensions within distance `2 r₀` of `B` and the number of
constraints within distance `r₀` of `B` (`LGT.SiteDimensions.surprisalTail_le_of_near`).

This file generalizes the file of TNLean and is to be moved there, in its place. It is a pilot for
`docs/conjectures/area_law_site_dimensions.md`.

## Main results

* `LGT.SiteDimensions.log_surprisalMoment_regionState_le`,
  `LGT.SiteDimensions.surprisalTail_regionState_le` — the two bounds for a gapped ground state of
  the truncated sum.
* `LGT.SiteDimensions.surprisalTail_le_of_near` — the tail with the data near the cut.
* `LGT.SiteDimensions.moment_tail_bounds_explicit`,
  `LGT.SiteDimensions.exists_moment_tail_bounds` — **the ground state of the truncated sum, close to
  `Ω`, with both bounds for every cut**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.1 and
  Proposition 4.5, as formalized in QICLean and TNLean. The manuscript was not consulted for this
  file; the numbers are those recorded there.
-/

open Matrix ManyBody LGT.ProductTerms
open TNLean.PEPS.AreaLaw.Scan (CollarScan)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

namespace LGT

namespace SiteDimensions

section GroundState

variable {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] {q : V → ℕ}
  {S : CollarScan V I} {k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ}

/-- The budget of the cut `B` for the truncated constraints. -/
def scanBudget (S : CollarScan V I) (q : V → ℕ) (L : ℕ) (B : Finset V) : ℝ :=
  cutLogBudget (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) q B

/-- **The moments of the surprisal** of every marginal of a gapped ground state of the truncated
sum. -/
theorem log_surprisalMoment_regionState_le (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (L : ℕ) {e g : ℝ} (hg : 0 < g) {Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ₀ : ‖Ω₀‖ = 1)
    (hgap : IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2))
    (hspan : groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀})
    (B : Finset V) {u : ℝ} (hu : |u| ≤ Entropy.tailRadius (2 / g) (scanBudget S q L B)) :
    Real.log (Entropy.surprisalMoment (regionState_isHermitian B Ω₀).eigenvalues u) ≤
      u * regionEntropy Ω₀ B + 512 * Real.exp 1 * (2 / g) * scanBudget S q L B * u ^ 2 := by
  have hc := fun i => truncatedEnergyTerm_mem_Icc (S := S) hk L i
  have hθ : (1 : ℝ) / (g / 2) = 2 / g := by rw [div_div_eq_mul_div, one_mul]
  simpa only [hθ, scanBudget, regionEntropy] using
    (Entropy.log_surprisalMoment_cut_le (B := B)
      (fun i => truncatedEnergyTerm_isSupportedOn hsupp L i)
      (fun i => (Matrix.nonneg_iff_posSemidef.mp (hc i).1).isHermitian)
      (show (0 : ℝ) ≤ 1 by norm_num)
      (fun i => Matrix.norm_le_one_of_nonneg_of_le_one (hc i).1 (hc i).2)
      hΩ₀ (half_pos hg) (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω₀))
      (hgap.posSemidef_sub_smul_one (isHermitian_sum_truncatedEnergyTerm hk L) hΩ₀ hspan)
      (regionState_eq_partialTraceRight_cutVector B Ω₀).symm
      (regionState_isHermitian B Ω₀) (by rw [hθ]; exact hu))

/-- **The tail of the surprisal** of every marginal of a gapped ground state of the truncated
sum. -/
theorem surprisalTail_regionState_le (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (L : ℕ) {e g : ℝ} (hg : 0 < g) {Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ₀ : ‖Ω₀‖ = 1)
    (hgap : IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2))
    (hspan : groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀})
    (B : Finset V) (w : ℝ) :
    Entropy.surprisalTail (regionState_isHermitian B Ω₀).eigenvalues (regionEntropy Ω₀ B) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-(w / (32 * Real.sqrt ((1 + 2 / g) * scanBudget S q L B))))) := by
  have hc := fun i => truncatedEnergyTerm_mem_Icc (S := S) hk L i
  have hθ : (1 : ℝ) / (g / 2) = 2 / g := by rw [div_div_eq_mul_div, one_mul]
  simpa only [hθ, scanBudget, regionEntropy] using
    (Entropy.surprisalTail_cut_le (B := B)
      (fun i => truncatedEnergyTerm_isSupportedOn hsupp L i)
      (fun i => (Matrix.nonneg_iff_posSemidef.mp (hc i).1).isHermitian)
      (show (0 : ℝ) ≤ 1 by norm_num)
      (fun i => Matrix.norm_le_one_of_nonneg_of_le_one (hc i).1 (hc i).2)
      hΩ₀ (half_pos hg) (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω₀))
      (hgap.posSemidef_sub_smul_one (isHermitian_sum_truncatedEnergyTerm hk L) hΩ₀ hspan)
      (regionState_eq_partialTraceRight_cutVector B Ω₀).symm
      (regionState_isHermitian B Ω₀) w)

/-- **The tail with the data near the cut.** For a cut `B` inside the compact set of the scanner,
let a site within distance `r₀` of `B` anchor at most `μ` constraints, and let a site within
distance `2 r₀` of `B` have dimension at most `q₀`. On a graph whose balls of radius `d` have at
most `K_b (d + 1)²` sites the budget of the cut is at most
`max {1, 2 μ K_b (1 + K_b log q₀)²} (1 + |∂B|) (r₀ + 1)⁶`. The dimensions of the other sites and
their numbers of constraints do not enter. -/
theorem surprisalTail_le_of_near [∀ v, NeZero (q v)] [DecidableRel S.graph.Adj]
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (L : ℕ) {e g : ℝ} (hg : 0 < g) {Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ₀ : ‖Ω₀‖ = 1)
    (hgap : IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2))
    (hspan : groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀})
    {B : Finset V} (hB : B ⊆ S.truncationSet L) {Kb μ : ℝ} (hKb : 0 ≤ Kb) (hμ : 0 ≤ μ)
    (hBall : ∀ x (d : ℕ), ((graphBall S.graph x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2)
    (hMult : ∀ x, (∃ y ∈ B, S.graph.edist x y ≤ S.r₀) →
      ((Finset.univ.filter fun i ↦ S.anchor i = x).card : ℝ) ≤ μ)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hq : ∀ x, (∃ y ∈ B, S.graph.edist x y ≤ 2 * S.r₀) → q x ≤ q₀)
    {w : ℝ} (hw : 0 ≤ w) :
    Entropy.surprisalTail (regionState_isHermitian B Ω₀).eigenvalues (regionEntropy Ω₀ B) w ≤
      min 1 (2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-(w / (32 * Real.sqrt ((1 + 2 / g) *
          (max 1 (2 * μ * Kb * (1 + Kb * Real.log q₀) ^ 2) *
            (1 + (S.graph.interedges B Bᶜ).card) * ((S.r₀ : ℝ) + 1) ^ 6)))))) := by
  have hbudget : scanBudget S q L B ≤ max 1 (2 * μ * Kb * (1 + Kb * Real.log q₀) ^ 2) *
      (1 + (S.graph.interedges B Bᶜ).card) * ((S.r₀ : ℝ) + 1) ^ 6 :=
    cutLogBudget_le hB hKb hμ hBall hMult (fun x ↦ Nat.pos_of_ne_zero (NeZero.ne (q x)))
      (Real.log_nonneg (by exact_mod_cast hq₀)) fun x hx ↦
        Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q x)))
          (by exact_mod_cast hq x hx)
  have h1 : 1 ≤ scanBudget S q L B := Entropy.one_le_cutLogBudget _ _
  have h2 : 0 < 1 + 2 / g := by positivity
  have h3 : 0 < Real.sqrt ((1 + 2 / g) * scanBudget S q L B) :=
    Real.sqrt_pos.2 (mul_pos h2 (zero_lt_one.trans_le h1))
  refine (surprisalTail_regionState_le hk hsupp L hg hΩ₀ hgap hspan B w).trans ?_
  gcongr

end GroundState

/-- **The ground state of the truncated constraints and its marginals, with a named constant.** Let
the sites `v` of a finite graph, whose balls of radius `d` have at most `K_b (d + 1)²` sites, have
dimensions `q v`. Let `k_i` be positive contractions with `k_i Ω = 0` and `∑ k_i ≥ g (1 - |Ω⟩⟨Ω|)`,
localized at the anchors of the scanner with tails `C e^{-c √l}`. Let a site at distance `d` from
the compact set `S₀` anchor at most `μ (d + 1)²` of them, let `N ≥ 2` and `μ |S₀| ≤ C₀ N²`, and let
the base radius be `⌈C₁ (log N)²⌉` with `C₁ = truncationConstant C c g K_b C₀`. Then the sum of the
truncated constraints has a unique ground state `Ω₀`, with energy at most
`ε = min {N^{-1000}, g/4}`, gap `g/2` and distance at most `2 √(ε/g)` from `Ω` up to a phase, and
every marginal of `Ω₀` satisfies the bounds of Lemma 3.1. The number `N` need not be the scale `n`
of the scanner: with a power of `n` the constraints may be more numerous. -/
theorem moment_tail_bounds_explicit {C c g Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g)
    (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] {q : V → ℕ}
      (S : CollarScan V I) (k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
      (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))), ‖Ω‖ = 1 →
      (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) →
      ((g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i) →
      (∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
        (componentFinset S.graph (S.anchor i))) →
      (∀ i (l : ℕ), ‖k i - regionExpectation (X := fun v ↦ Fin (q v))
          (graphBall S.graph (S.anchor i) l) (k i)‖ ≤
        C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ)))) →
      (∀ x (d : ℕ), ((graphBall S.graph x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2) →
      ∀ (L : ℕ) (μ : ℝ), 0 ≤ μ →
      (∀ x, setEdist S.graph (S.truncationSet L) x ≠ ⊤ →
        ((Finset.univ.filter fun i ↦ S.anchor i = x).card : ℝ) ≤
          μ * (((setEdist S.graph (S.truncationSet L) x).toNat : ℝ) + 1) ^ 2) →
      ∀ N : ℝ, 2 ≤ N → μ * (S.truncationSet L).card ≤ C₀ * N ^ 2 →
      S.r₀ = ⌈truncationConstant C c g Kb C₀ * Real.log N ^ 2⌉₊ →
      let ε := min (N ^ (-1000 : ℝ)) (g / 4)
      ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))),
        (‖Ω₀‖ = 1 ∧ IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2) ∧
          groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀}) ∧
        0 ≤ e ∧ e ≤ ε ∧
        (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
        traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
            (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) ∧
        (∀ (B : Finset V) (u : ℝ),
          |u| ≤ Entropy.tailRadius (2 / g) (scanBudget S q L B) →
          Real.log (Entropy.surprisalMoment (regionState_isHermitian B Ω₀).eigenvalues u) ≤
            u * regionEntropy Ω₀ B +
              512 * Real.exp 1 * (2 / g) * scanBudget S q L B * u ^ 2) ∧
        (∀ (B : Finset V) (w : ℝ),
          Entropy.surprisalTail (regionState_isHermitian B Ω₀).eigenvalues
            (regionEntropy Ω₀ B) w ≤
            min 1 (2 * Real.exp (Real.exp 1 / 2) *
              Real.exp (-(w / (32 * Real.sqrt ((1 + 2 / g) * scanBudget S q L B)))))) := by
  intro V _ _ I _ q S k Ω hΩ hk hsum hsupp htail hBall L μ hμ hMult N hn hcard hr ε
  obtain ⟨-, -, e, Ω₀, hΩ₀, heig, he0, he, hpsd, hphase, htrace⟩ :=
    truncation_explicit hC hc hg hKb hC₀ (X := fun v ↦ Fin (q v)) S.graph S.anchor k Ω hΩ hk hsum
      htail hBall (S.truncationSet L) μ hμ hMult N hn hcard
  rw [← hr] at heig hpsd
  have hk' := fun i ↦ (⟨(hk i).1, (hk i).2.1⟩ : 0 ≤ k i ∧ k i ≤ 1)
  have h0 : ‖Ω₀‖ = 1 ∧ IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2) ∧
      groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀} := by
    refine ((isGapped_and_groundSpace_eq_span_iff (half_pos hg) Ω₀).mp ⟨hΩ₀, ?_, hpsd⟩).2
    rw [← (WithLp.ofLp_injective 2).eq_iff, Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact heig
  exact ⟨e, Ω₀, h0, he0, he, hphase, htrace,
    fun B _ hu ↦ log_surprisalMoment_regionState_le hk' hsupp L hg h0.1 h0.2.1 h0.2.2 B hu,
    fun B w ↦ surprisalTail_regionState_le hk' hsupp L hg h0.1 h0.2.1 h0.2.2 B w⟩

/-- **The ground state of the truncated constraints and its marginals.** Let `C ≥ 0`, `c > 0`,
`g > 0`, `K_b, C₀ ≥ 0`. There is `C₁ > 0`, a function of these numbers only, with the following
property. Let the sites `v` of a finite graph, whose balls of radius `d` have at most
`K_b (d + 1)²` sites, have dimensions `q v`. Let `k_i` be positive contractions with `k_i Ω = 0` and
`∑ k_i ≥ g (1 - |Ω⟩⟨Ω|)`, localized at the anchors of the scanner with tails `C e^{-c √l}`. Let a
site at distance `d` from the compact set `S₀` anchor at most `μ (d + 1)²` of them, let
`μ |S₀| ≤ C₀ n²`, `n ≥ 2`, and let the base radius be `⌈C₁ (log n)²⌉`. Then the sum of the truncated
constraints has a unique ground state `Ω₀`, with energy at most `ε = min {n^{-1000}, g/4}`, gap
`g/2` and distance at most `2 √(ε/g)` from `Ω` up to a phase, and every marginal of `Ω₀` satisfies
the bounds of Lemma 3.1. -/
theorem exists_moment_tail_bounds {C c g Kb C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g)
    (hKb : 0 ≤ Kb) (hC₀ : 0 ≤ C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] {q : V → ℕ}
        (S : CollarScan V I) (k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))), ‖Ω‖ = 1 →
        (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) →
        ((g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i) →
        (∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
          (componentFinset S.graph (S.anchor i))) →
        (∀ i (l : ℕ), ‖k i - regionExpectation (X := fun v ↦ Fin (q v))
            (graphBall S.graph (S.anchor i) l) (k i)‖ ≤
          C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ)))) →
        (∀ x (d : ℕ), ((graphBall S.graph x d).card : ℝ) ≤ Kb * ((d : ℝ) + 1) ^ 2) →
        ∀ (L : ℕ) (μ : ℝ), 0 ≤ μ →
        (∀ x, setEdist S.graph (S.truncationSet L) x ≠ ⊤ →
          ((Finset.univ.filter fun i ↦ S.anchor i = x).card : ℝ) ≤
            μ * (((setEdist S.graph (S.truncationSet L) x).toNat : ℝ) + 1) ^ 2) →
        2 ≤ S.n → μ * (S.truncationSet L).card ≤ C₀ * (S.n : ℝ) ^ 2 →
        S.r₀ = ⌈C₁ * Real.log (S.n : ℝ) ^ 2⌉₊ →
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))),
          (‖Ω₀‖ = 1 ∧ IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2) ∧
            groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
              (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) ∧
          (∀ (B : Finset V) (u : ℝ),
            |u| ≤ Entropy.tailRadius (2 / g) (scanBudget S q L B) →
            Real.log (Entropy.surprisalMoment (regionState_isHermitian B Ω₀).eigenvalues u) ≤
              u * regionEntropy Ω₀ B +
                512 * Real.exp 1 * (2 / g) * scanBudget S q L B * u ^ 2) ∧
          (∀ (B : Finset V) (w : ℝ),
            Entropy.surprisalTail (regionState_isHermitian B Ω₀).eigenvalues
              (regionEntropy Ω₀ B) w ≤
              min 1 (2 * Real.exp (Real.exp 1 / 2) *
                Real.exp (-(w / (32 * Real.sqrt ((1 + 2 / g) * scanBudget S q L B)))))) := by
  refine ⟨truncationConstant C c g Kb C₀, truncationConstant_pos hC hc hg hKb hC₀, ?_⟩
  intro V _ _ I _ q S k Ω hΩ hk hsum hsupp htail hBall L μ hμ hMult hn hcard hr
  exact moment_tail_bounds_explicit hC hc hg hKb hC₀ S k Ω hΩ hk hsum hsupp htail hBall L μ hμ hMult
    S.n (by exact_mod_cast hn) hcard hr

end SiteDimensions

end LGT

end
