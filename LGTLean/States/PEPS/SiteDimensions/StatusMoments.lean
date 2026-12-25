/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors, TNLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.States.PEPS.SiteDimensions.MarginalTails
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalMoments

/-!
# Moments of the marginals at every status of the scanner, for sites of different dimensions

The scanner of the area-law proof moves through partitions of a domain of the square lattice, the
statuses, and needs one bound on the moments of the surprisal for the five regions of every status.
TNLean proves it in `Scanner/Statuses/StatusMarginalBudget.lean` and
`Scanner/Statuses/StatusMarginalMoments.lean`, for sites of one dimension `q` and the constraints of
a finite-range Hamiltonian. This is the first place in the scanner where the number of states of a
site enters a bound.

Here the sites have dimensions `q v` and the constraints are a finite family `k_i` with anchors,
with tails `C e^{-c √l}`, `k_i Ω = 0` and `∑ k_i ≥ g (1 - |Ω⟩⟨Ω|)`. **The gap `g` is a hypothesis.**

**The data near the region.** The hypotheses on the number of states and of constraints are one
structure, `LGT.SiteDimensions.NearBounds S q L q₀ μ`: `q v ≤ q₀` within distance `2 r₀` of the
compact set `S₀` of the scanner, and at most `μ` constraints anchored at a site within distance
`r₀` of `S₀`. All five regions of a status, or their complements, lie in `S₀`, so that no region has
to be named. The budget is at most
`statusBudgetConstant q₀ μ C_r · n D (log n)¹²`, an explicit function of `q₀` and `μ`, as both may
grow with `n`. If `log q₀ ≤ C_q log n` and `μ ≤ C_μ (log n)²`, it is at most a constant times
`n D (log n)¹⁶` (`LGT.SiteDimensions.statusBudget_le_log_pow`).

**Constraints far away.** The truncation needs a bound for the number of constraints at every
distance `d` from `S₀`. Here it is `n² (d + 1)²`. The coefficient `n²` costs a factor four in the
constant of the base radius: the truncation is made with `N = n²` in place of `n`.

This file generalizes the two files of TNLean and is to be moved there, in their place. It is a
pilot for `docs/conjectures/area_law_site_dimensions.md`.

## Main definitions

* `LGT.SiteDimensions.NearBounds` — the bounds on the sites near the compact set.
* `LGT.SiteDimensions.statusBudgetConstant` — the coefficient of the budget.
* `LGT.SiteDimensions.HasStatusMoments` — the bound of the moments at every status.

## Main results

* `LGT.SiteDimensions.scanBudget_status_le` — one budget for all regions of all statuses.
* `LGT.SiteDimensions.statusBudget_le_log_pow` — a coefficient without `q₀` and `μ`, for one more
  factor `(log n)⁴`.
* `LGT.SiteDimensions.hasStatusMoments_of_gapped` — the moments for a given ground state of the
  truncated sum.
* `LGT.SiteDimensions.status_moment_bounds` — **a ground state of the truncated sum close to `Ω`,
  with the moments at every status**.
* `LGT.SiteDimensions.exists_source_status_moment_bounds` — the same at the scales of the source.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, as formalized
  in QICLean and TNLean. The manuscript was not consulted for this file.
-/

open Matrix ManyBody LGT.ProductTerms Filter
open TNLean.PEPS.AreaLaw.Scan
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open private statusMarginalRegions_containment statusMarginalRegions_boundary from
  TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget

noncomputable section

namespace LGT

namespace SiteDimensions

/-- **The bounds near the compact set** `S₀` of the scanner: a site within distance `2 r₀` of `S₀`
has at most `q₀` states, and a site within distance `r₀` anchors at most `μ` constraints. -/
structure NearBounds {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] (S : CollarScan V I)
    (q : V → ℕ) (L q₀ : ℕ) (μ : ℝ) : Prop where
  /-- The number of states. -/
  dim : ∀ v, setEdist S.graph (S.truncationSet L) v ≤ 2 * S.r₀ → q v ≤ q₀
  /-- The number of constraints. -/
  count : ∀ v, setEdist S.graph (S.truncationSet L) v ≤ S.r₀ →
    ((Finset.univ.filter fun i ↦ S.anchor i = v).card : ℝ) ≤ μ

/-- The coefficient of the budget of the five regions, for `q₀` states and `μ` constraints near the
compact set and the base radius `⌈C_r (log n)²⌉`. -/
def statusBudgetConstant (q₀ : ℕ) (μ Cr : ℝ) : ℝ :=
  max 1 (2 * μ * 2 * (1 + 2 * Real.log q₀) ^ 2) * (1 + 40) * (Cr + 2 / Real.log 2 ^ 2) ^ 6 + 1

theorem statusBudgetConstant_pos (q₀ : ℕ) (μ : ℝ) {Cr : ℝ} (hCr : 0 ≤ Cr) :
    0 < statusBudgetConstant q₀ μ Cr := by
  have := le_max_left 1 (2 * μ * 2 * (1 + 2 * Real.log q₀) ^ 2)
  unfold statusBudgetConstant
  positivity

/-- The coefficient of the budget `n D (log n)¹⁶` if the numbers of states and of constraints near
the region grow with `n`. -/
def growingBudgetConstant (Cq Cμ Cr : ℝ) : ℝ :=
  (4 * Cμ * (1 / Real.log 2 + 2 * Cq) ^ 2 + (1 / Real.log 2) ^ 4) * 41 *
    (Cr + 2 / Real.log 2 ^ 2) ^ 6 + (1 / Real.log 2) ^ 4

/-- **A coefficient without `q₀` and `μ`.** If `log q₀ ≤ C_q log n` and `μ ≤ C_μ (log n)²`, the
budget `statusBudgetConstant q₀ μ C_r · n D (log n)¹²` is at most `C' n D (log n)¹⁶`, and `C'`
depends on `C_q`, `C_μ` and `C_r` only. The later steps choose thresholds for `n` that depend on the
coefficient of the budget, and so need one that does not grow with `n`. -/
theorem statusBudget_le_log_pow {q₀ n : ℕ} {μ Cq Cμ Cr x : ℝ} (hn : 2 ≤ n) (hq₀ : 1 ≤ q₀)
    (hμ : 0 ≤ μ) (hCq : 0 ≤ Cq) (hCr : 0 ≤ Cr) (hx : 0 ≤ x)
    (hq : Real.log q₀ ≤ Cq * Real.log n) (hμn : μ ≤ Cμ * Real.log n ^ 2) :
    statusBudgetConstant q₀ μ Cr * (x * Real.log n ^ 12) ≤
      growingBudgetConstant Cq Cμ Cr * (x * Real.log n ^ 16) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (by exact_mod_cast hn)
  set y := Real.log n
  set a := 1 / Real.log 2 with ha
  have hy : 0 < y := hl2.trans_le hl
  have hay : 1 ≤ a * y := by
    rw [ha, one_div_mul_eq_div, one_le_div hl2]; exact hl
  have h4 : 1 ≤ a ^ 4 * y ^ 4 := by rw [← mul_pow]; exact one_le_pow₀ hay
  have hq0 : 0 ≤ Real.log q₀ := Real.log_nonneg (by exact_mod_cast hq₀)
  have hCμ : 0 ≤ Cμ := nonneg_of_mul_nonneg_left (hμ.trans hμn) (by positivity)
  have h5 : 1 + 2 * Real.log q₀ ≤ (a + 2 * Cq) * y := by nlinarith
  have h6 : 2 * μ * 2 * (1 + 2 * Real.log q₀) ^ 2 ≤ 4 * Cμ * (a + 2 * Cq) ^ 2 * y ^ 4 := by
    calc _ ≤ 2 * (Cμ * y ^ 2) * 2 * ((a + 2 * Cq) * y) ^ 2 := by gcongr
      _ = _ := by ring
  have h7 : max 1 (2 * μ * 2 * (1 + 2 * Real.log q₀) ^ 2) ≤
      (4 * Cμ * (a + 2 * Cq) ^ 2 + a ^ 4) * y ^ 4 := by
    have h8 : 0 ≤ 4 * Cμ * (a + 2 * Cq) ^ 2 * y ^ 4 := by positivity
    refine max_le ?_ ?_ <;> nlinarith
  calc _ ≤ ((4 * Cμ * (a + 2 * Cq) ^ 2 + a ^ 4) * y ^ 4 * (1 + 40) *
          (Cr + 2 / Real.log 2 ^ 2) ^ 6 + a ^ 4 * y ^ 4) * (x * y ^ 12) := by
        unfold statusBudgetConstant
        gcongr
    _ = _ := by unfold growingBudgetConstant; ring

section Status

variable {Λ T : Finset (ℤ × ℤ)} {I : Type*} [Fintype I] [LinearOrder I] {q : ↥Λ → ℕ}
  [∀ v, NeZero (q v)] {S : CollarScan ↥Λ I} {L q₀ : ℕ} {μ Cr : ℝ}

omit [LinearOrder I] in
/-- The budget of a cut inside the compact set. -/
theorem scanBudget_le_of_subset (hq₀ : 1 ≤ q₀) (hμ : 0 ≤ μ) (hCr : 0 ≤ Cr)
    (hnear : NearBounds S q L q₀ μ) (hgraph : S.graph = planeDomainGraph Λ) (hn : 2 ≤ S.n)
    (hDpos : 1 ≤ S.D) (hradius : S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊) {Q : Finset ↥Λ}
    (hQ : Q ⊆ S.truncationSet L)
    (hcut : (edgeBoundary (planeDomainGraph Λ) Q).card ≤ 40 * S.n * S.D) :
    scanBudget S q L Q ≤
      statusBudgetConstant q₀ μ Cr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12) := by
  classical
  have hdist : ∀ x, ∀ y ∈ Q,
      setEdist S.graph (S.truncationSet L) x ≤ (planeDomainGraph Λ).edist x y :=
    fun x y hy ↦ hgraph ▸ setEdist_le_edist (hQ hy)
  have h1 : scanBudget S q L Q ≤ max 1 (2 * μ * 2 * (1 + 2 * Real.log q₀) ^ 2) *
      (1 + ((planeDomainGraph Λ).interedges Q Qᶜ).card) * ((S.r₀ : ℝ) + 1) ^ 6 := by
    unfold scanBudget
    rw [hgraph]
    exact cutLogBudget_le hQ zero_le_two hμ
      card_graphBall_planeDomainGraph_le
      (fun x ⟨y, hy, hxy⟩ ↦ hnear.count x ((hdist x y hy).trans hxy))
      (fun x ↦ Nat.pos_of_ne_zero (NeZero.ne (q x))) (Real.log_nonneg (by exact_mod_cast hq₀))
      fun x ⟨y, hy, hxy⟩ ↦ Real.log_le_log
        (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q x)))
        (by exact_mod_cast hnear.dim x ((hdist x y hy).trans hxy))
  rw [hradius] at h1
  have h2 : (((planeDomainGraph Λ).interedges Q Qᶜ).card : ℝ) ≤ 40 * S.n * S.D := by
    exact_mod_cast (card_interedges_compl_le_card_edgeBoundary Q).trans hcut
  refine (le_of_cutBudget_le (zero_le_one.trans (le_max_left _ _)) hCr (by norm_num)
    (by exact_mod_cast hn) (by exact_mod_cast hDpos) h2 h1).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold statusBudgetConstant; linarith) (by positivity)

/-- **One budget for all regions of all statuses**, before and after a charge. The hypotheses on the
scales and on the geometry are those of TNLean. -/
theorem scanBudget_status_le (hq₀ : 1 ≤ q₀) (hμ : 0 ≤ μ) (hCr : 0 ≤ Cr)
    (hnear : NearBounds S q L q₀ μ) (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val)) (hn : 2 ≤ S.n)
    (hradius : S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D)
    (hD : 4 * S.D ≤ S.m) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) :
    let B := statusBudgetConstant q₀ μ Cr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
    1 ≤ B ∧ ∀ (k : ℕ) (h : History S.K S.m S.M k) (g : Fin S.K),
      (k ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state h g),
        scanBudget S q L Q ≤ B) ∧
      (k + 1 ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState h g),
        scanBudget S q L Q ≤ B) := by
  classical
  have hbound (Q : Finset ↥Λ) (hQ : Q ⊆ S.truncationSet L)
      (hcut : (edgeBoundary (planeDomainGraph Λ) Q).card ≤ 40 * S.n * S.D) :=
    scanBudget_le_of_subset hq₀ hμ hCr hnear hgraph hn hDpos hradius hQ hcut
  have hboundEither (Q : Finset ↥Λ)
      (hQ : Q ⊆ S.truncationSet L ∨ Qᶜ ⊆ S.truncationSet L)
      (hcut : (edgeBoundary (planeDomainGraph Λ) Q).card ≤ 40 * S.n * S.D) :
      scanBudget S q L Q ≤
        statusBudgetConstant q₀ μ Cr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12) := by
    rcases hQ with hQ | hQ
    · exact hbound Q hQ hcut
    · simpa only [scanBudget, cutLogBudget_compl] using
        hbound Qᶜ hQ (by simpa only [edgeBoundary_compl] using hcut)
  refine ⟨(Entropy.one_le_cutLogBudget _ _).trans
    (hbound ∅ (Finset.empty_subset _) (by simp [edgeBoundary_empty])), ?_⟩
  intro k h g
  constructor
  · intro hk Q hQ
    exact hboundEither Q
      (statusMarginalRegions_containment S.depth (S.state h g)
        (S.state_far_compl_subset_truncationSet h g hL) hQ)
      (statusMarginalRegions_boundary S.depth (S.state h g)
        (CollarScan.state_cut_bounds_planeDomainGraph hT S hgraph hdepth h g (by omega) hk
          hr hDpos hD hL hrows hclear) hQ)
  · intro hk Q hQ
    exact hboundEither Q
      (statusMarginalRegions_containment S.depth (S.oldChargeState h g)
        (S.oldChargeState_far_compl_subset_truncationSet h g hL) hQ)
      (statusMarginalRegions_boundary S.depth (S.oldChargeState h g)
        (CollarScan.oldChargeState_cut_bounds_planeDomainGraph hT S hgraph hdepth h g (by omega) hk
          hr hDpos hD hL hrows hclear) hQ)

/-- **The moments at every status.** For the five regions of every status, before and after a
charge, `log E e^{u K} ≤ u S + 512 e (2/g) B u²` for `|u| ≤ (32 √(1 + 2/g))⁻¹ / √B`. -/
def HasStatusMoments (S : CollarScan ↥Λ I) (Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))) (g B : ℝ) :
    Prop :=
  ∀ (k : ℕ) (hist : History S.K S.m S.M k) (band : Fin S.K),
    (k ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist band),
      ∀ u : ℝ, |u| ≤ 1 / (32 * Real.sqrt (1 + 2 / g)) / Real.sqrt B →
        Real.log (Entropy.surprisalMoment (regionState_isHermitian Q Ω₀).eigenvalues u) ≤
          u * regionEntropy Ω₀ Q + 512 * Real.exp 1 * (2 / g) * B * u ^ 2) ∧
    (k + 1 ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist band),
      ∀ u : ℝ, |u| ≤ 1 / (32 * Real.sqrt (1 + 2 / g)) / Real.sqrt B →
        Real.log (Entropy.surprisalMoment (regionState_isHermitian Q Ω₀).eigenvalues u) ≤
          u * regionEntropy Ω₀ Q + 512 * Real.exp 1 * (2 / g) * B * u ^ 2)

variable {k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ}

omit [LinearOrder I] [∀ v, NeZero (q v)] in
/-- A bound `B` for the budget of a cut gives the moments with `B` in its place. -/
theorem log_surprisalMoment_le_common (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (L : ℕ) {e g B : ℝ} (hg : 0 < g) {Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ₀ : ‖Ω₀‖ = 1)
    (hgap : IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2))
    (hspan : groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀})
    (Q : Finset ↥Λ) (hB : scanBudget S q L Q ≤ B) {u : ℝ}
    (hu : |u| ≤ 1 / (32 * Real.sqrt (1 + 2 / g)) / Real.sqrt B) :
    Real.log (Entropy.surprisalMoment (regionState_isHermitian Q Ω₀).eigenvalues u) ≤
      u * regionEntropy Ω₀ Q + 512 * Real.exp 1 * (2 / g) * B * u ^ 2 := by
  have hϑ : 0 ≤ 2 / g := by positivity
  have hr := tailRadius_antitone_budget hϑ
    (lt_of_lt_of_le zero_lt_one (Entropy.one_le_cutLogBudget _ _)) hB
  have hu' : |u| ≤ Entropy.tailRadius (2 / g) B := by
    rw [tailRadius_eq_div_sqrt hϑ]
    exact hu
  refine (log_surprisalMoment_regionState_le hk hsupp L hg hΩ₀ hgap hspan Q (hu'.trans hr)).trans ?_
  gcongr

/-- **The moments for a given ground state** of the truncated sum, at every status. -/
theorem hasStatusMoments_of_gapped (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (hq₀ : 1 ≤ q₀) (hμ : 0 ≤ μ) (hCr : 0 ≤ Cr)
    (hnear : NearBounds S q L q₀ μ) (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val)) (hn : 2 ≤ S.n)
    (hradius : S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊) (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D)
    (hD : 4 * S.D ≤ S.m) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ))
    {e g : ℝ} (hg : 0 < g) {Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ₀ : ‖Ω₀‖ = 1)
    (hgap : IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2))
    (hspan : groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀}) :
    HasStatusMoments S Ω₀ g
      (statusBudgetConstant q₀ μ Cr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)) := by
  obtain ⟨-, hb⟩ := scanBudget_status_le hq₀ hμ hCr hnear hT hgraph hdepth hn hradius hr hDpos hD hL
    hrows hclear
  intro s hist band
  exact ⟨fun hs Q hQ u hu ↦ log_surprisalMoment_le_common hk hsupp L hg hΩ₀ hgap hspan Q
      ((hb s hist band).1 hs Q hQ) hu,
    fun hs Q hQ u hu ↦ log_surprisalMoment_le_common hk hsupp L hg hΩ₀ hgap hspan Q
      ((hb s hist band).2 hs Q hQ) hu⟩

/-- **The truncated ground state with the moments at every status.** Let `k_i` be positive
contractions on sites of dimensions `q v`, with `k_i Ω = 0`, `∑ k_i ≥ g (1 - |Ω⟩⟨Ω|)` and tails
`C e^{-c √l}` about their anchors. Let a site at distance `d` from the compact set `S₀` anchor at
most `n² (d + 1)²` of them, and let the bounds `q₀`, `μ` hold near `S₀`. Let `|S₀| ≤ C₀ n²` and let
the base radius be `⌈C_r (log n)²⌉`, `C_r = 4 truncationConstant C c g 2 C₀`, a constant that does
not depend on `q`, `q₀` or `μ`. Then the truncated sum has a ground state `Ω₀` of energy at most
`ε = min {n^{-1000}, g/4}`, with gap `g/2` and at distance at most `2 √(ε/g)` from `Ω` up to a
phase, and it has the moments at every status with the budget
`statusBudgetConstant q₀ μ C_r · n D (log n)¹²`. -/
theorem status_moment_bounds {C c g C₀ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hg : 0 < g) (hC₀ : 0 ≤ C₀)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ : ‖Ω‖ = 1)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0)
    (hsum : (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i)
    (hsupp : ∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
      (componentFinset S.graph (S.anchor i)))
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (X := fun v ↦ Fin (q v))
      (graphBall S.graph (S.anchor i) l) (k i)‖ ≤ C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ))))
    (hcount : ∀ x, setEdist S.graph (S.truncationSet L) x ≠ ⊤ →
      ((Finset.univ.filter fun i ↦ S.anchor i = x).card : ℝ) ≤
        (S.n : ℝ) ^ 2 * (((setEdist S.graph (S.truncationSet L) x).toNat : ℝ) + 1) ^ 2)
    (hq₀ : 1 ≤ q₀) (hμ : 0 ≤ μ) (hnear : NearBounds S q L q₀ μ)
    (hCr : Cr = 4 * truncationConstant C c g 2 C₀)
    (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val)) (hn : 2 ≤ S.n)
    (hradius : S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊)
    (hcard : ((S.truncationSet L).card : ℝ) ≤ C₀ * (S.n : ℝ) ^ 2) (hr : S.r₀ ≤ S.D)
    (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) :
    let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
    ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))),
      (‖Ω₀‖ = 1 ∧ IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2) ∧
        groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀}) ∧
      0 ≤ e ∧ e ≤ ε ∧
      (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
      traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
          (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) ∧
      HasStatusMoments S Ω₀ g
        (statusBudgetConstant q₀ μ Cr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)) := by
  intro ε
  have hCtr := truncationConstant_pos hC hc hg zero_le_two hC₀
  have hn' : (2 : ℝ) ≤ S.n := by exact_mod_cast hn
  have hε : min (((S.n : ℝ) ^ 2) ^ (-1000 : ℝ)) (g / 4) ≤ ε :=
    min_le_min_right _ (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num))
  have hr' : S.r₀ = ⌈truncationConstant C c g 2 C₀ * Real.log ((S.n : ℝ) ^ 2) ^ 2⌉₊ := by
    rw [hradius, hCr, Real.log_pow]
    congr 1
    push_cast
    ring
  obtain ⟨e, Ω₀, h0, he0, he, ⟨θ, hθ⟩, htrace, -, -⟩ :=
    moment_tail_bounds_explicit hC hc hg zero_le_two hC₀ S k Ω hΩ hk hsum hsupp htail
      (fun x d ↦ by rw [hgraph]; exact card_graphBall_planeDomainGraph_le x d) L ((S.n : ℝ) ^ 2)
      (by positivity) hcount ((S.n : ℝ) ^ 2) (by nlinarith)
      (by nlinarith [mul_le_mul_of_nonneg_left hcard (sq_nonneg (S.n : ℝ))]) hr'
  refine ⟨e, Ω₀, h0, he0, he.trans hε, ⟨θ, hθ.trans (by gcongr)⟩, htrace.trans (by gcongr), ?_⟩
  exact hasStatusMoments_of_gapped (fun i ↦ ⟨(hk i).1, (hk i).2.1⟩) hsupp hq₀ hμ
    (by rw [hCr]; positivity) hnear hT hgraph hdepth hn hradius hr hDpos hD hL hrows hclear hg h0.1
    h0.2.1 h0.2.2

end Status

/-- **The same at the scales of the source**: `L = ⌊n^(1-ℓ)⌋`, `m = ⌊n^μ'⌋`, `D = ⌈n^κ⌉`,
`K = L / (8 m)`, for `0 < κ < μ' < 1 - ℓ`. The threshold `N` for `n` depends on the exponents and on
the constant of the base radius. It does not depend on the numbers of states, on `q₀` or on `μ`. -/
theorem exists_source_status_moment_bounds {C c g Ct ell kappa mu : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hg : 0 < g) (hCt : 0 ≤ Ct) (hell : 0 < ell) (hkappa : 0 < kappa) (hkm : kappa < mu)
    (hmuL : mu < 1 - ell) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ (Λ T : Finset (ℤ × ℤ)) {I : Type*} [Fintype I] [LinearOrder I] {q : ↥Λ → ℕ}
        [∀ v, NeZero (q v)] (S : CollarScan ↥Λ I)
        (k : I → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
        (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))) (hT : T.Nonempty) (L q₀ : ℕ) (μ : ℝ),
        ‖Ω‖ = 1 →
        (∀ i, 0 ≤ k i ∧ k i ≤ 1 ∧ k i *ᵥ WithLp.ofLp Ω = 0) →
        ((g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, k i) →
        (∀ i, k i ∈ supportedOperators (fun v ↦ Fin (q v))
          (componentFinset S.graph (S.anchor i))) →
        (∀ i (l : ℕ), ‖k i - regionExpectation (X := fun v ↦ Fin (q v))
          (graphBall S.graph (S.anchor i) l) (k i)‖ ≤ C * Real.exp (-(c * (l : ℝ) ^ (1 / 2 : ℝ)))) →
        (∀ x, setEdist S.graph (S.truncationSet L) x ≠ ⊤ →
          ((Finset.univ.filter fun i ↦ S.anchor i = x).card : ℝ) ≤
            (S.n : ℝ) ^ 2 * (((setEdist S.graph (S.truncationSet L) x).toNat : ℝ) + 1) ^ 2) →
        1 ≤ q₀ → 0 ≤ μ → NearBounds S q L q₀ μ →
        S.graph = planeDomainGraph Λ →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        N ≤ S.n →
        L = ⌊(S.n : ℝ) ^ (1 - ell)⌋₊ →
        S.m = ⌊(S.n : ℝ) ^ mu⌋₊ →
        S.D = ⌈(S.n : ℝ) ^ kappa⌉₊ →
        S.K = L / (8 * S.m) →
        S.r₀ = ⌈4 * truncationConstant C c g 2 (Ct + 1) * Real.log (S.n : ℝ) ^ 2⌉₊ →
        (T.card : ℝ) ≤ Ct * (S.n : ℝ) ^ 2 →
        (∀ d : ℕ, 1 ≤ d → d ≤ L →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
          ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        1 ≤ S.K ∧
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        ∃ (e : ℝ) (Ω₀ : EuclideanSpace ℂ (∀ v, Fin (q v))),
          (‖Ω₀‖ = 1 ∧ IsGapped (∑ i, truncatedEnergyTerm S k L i) e (g / 2) ∧
            groundSpace (∑ i, truncatedEnergyTerm S k L i) e = Submodule.span ℂ {Ω₀}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ω₀ - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          traceDistance (vecMulVec (WithLp.ofLp Ω₀) (star (WithLp.ofLp Ω₀)))
              (vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ Real.sqrt (2 * ε / g) ∧
          HasStatusMoments S Ω₀ g
            (statusBudgetConstant q₀ μ (4 * truncationConstant C c g 2 (Ct + 1)) *
              ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)) := by
  classical
  have hCtr := truncationConstant_pos hC hc hg zero_le_two (show 0 ≤ Ct + 1 by linarith)
  have hscales := (eventually_status_scale_separation (ell := ell)
    (show 0 ≤ 4 * truncationConstant C c g 2 (Ct + 1) by positivity) hkappa hkm).and
    (eventually_one_le_source_bandCount (hkappa.trans hkm) hmuL)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hscales
  refine ⟨max N 2, le_max_right _ _, ?_⟩
  intro Λ T I _ _ q _ S k Ω hT L q₀ μ hΩ hk hsum hsupp htail hcount hq₀ hμ hnear hgraph hdepth hn hL
    hm hD hK hradius hsize hrows hclear
  obtain ⟨hscales, hKpos⟩ := hN S.n ((le_max_left N 2).trans hn)
  dsimp only [roundedLogRadius] at hscales
  rw [← hL, ← hm, ← hD, ← hK, ← hradius] at hscales
  rw [← hL, ← hm, ← hK] at hKpos
  obtain ⟨hn2, hr, hDpos, hDm, hKL⟩ := hscales
  have hLn : L ≤ S.n := by
    rw [hL]
    exact (CollarScan.source_lengths_le (n := S.n) (mu := mu) (by omega) hell.le (by linarith)).1
  have hcard : ((S.truncationSet L).card : ℝ) ≤ (Ct + 1) * (S.n : ℝ) ^ 2 := by
    simpa only [CollarScan.truncationSet, hdepth] using
      card_filter_ambientDepth_le_quadratic hT S.A hLn hsize hrows
  exact ⟨hKpos, status_moment_bounds hC hc hg (by linarith) hΩ hk hsum hsupp htail hcount hq₀ hμ
    hnear rfl hT hgraph hdepth hn2 hradius hcard hr hDpos hDm hKL hrows hclear⟩

end SiteDimensions

end LGT

end
