/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.SiteDimensions.SharpComparison
import LGTLean.States.ScanReplicas
import LGTLean.States.ScanScales

/-!
# The sharp comparison in the scan of a collar

This file proves part (c) of the conclusion of the scan (`LGT.AreaLawInterface.ScanConclusion`) for
every charge of the scan, if the number of replicas is large: the comparison of the entropies of the
terminal partitions with the excess `δ` of the energy at that charge.

The input is the bound of the moments of the surprisal for all regions of the scan
(`LGT.SiteDimensions.HasStatusMoments`). For the ground state of truncated constraints it is proved
in `StatusMoments.lean`. Here the state `Ψ` is an eigenvector of a sum of local terms with a gap
(`LGT.AreaLawInterface.LocalTerms`). A term that acts outside the compact set `S₀` crosses the
boundary of no region of the scan, because each region or its complement lies in `S₀`. So only the
terms near `S₀` enter the budget of a cut.

## Main results

* `LGT.AreaLawInterface.LocalTerms.hasStatusMoments` — the moments, from a bound of the budgets of
  the regions of the scan.
* `LGT.AreaLawInterface.LocalTerms.hasStatusMoments_of_near` — **the moments with an explicit
  budget** `max {1, 4 μ₀ (1 + 2 λ₀)²} (1 + 40 n D) (r₀ + 1)⁶`, for at most `μ₀` anchors at a site
  and `log q_v ≤ λ₀` within distance `2 r₀` of `S₀`.
* `LGT.AreaLawInterface.eventually_sharp` — **the sharp comparison at every charge**. The threshold
  for the number of replicas is uniform in the stage and in the parameter.
* `LGT.AreaLawInterface.exists_sharp_scanOf` — **part (c) of the conclusion**, for the scan of
  `ScanStatement`: the budget is `C (log n)^k n D` if the data near `S₀` are at most `B₀ (log n)^b`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open Matrix ManyBody Filter TensorPower LGT.ProductTerms
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

open private statusMarginalRegions_containment from
  TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget

noncomputable section

namespace LGT

namespace AreaLawInterface

/-! ### The moments -/

/-- Terms that do not cross the cut do not enter its budget. -/
theorem cutLogBudget_sumElim {V I J : Type*} [Fintype I] [Fintype J] {D : I → Finset V}
    {D' : J → Finset V} {B : Finset V} (h : ∀ j, j ∉ crossingTerms D' B) (n : V → ℕ) :
    cutLogBudget (Sum.elim D D') n B = cutLogBudget D n B := by
  classical
  have hc : crossingTerms (Sum.elim D D') B =
      (crossingTerms D B).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext i
    rcases i with i | j
    · simp [mem_crossingTerms]
    · have := h j
      simp only [mem_crossingTerms] at this
      simpa [mem_crossingTerms] using this
  unfold cutLogBudget Entropy.cutLogBudget
  rw [hc, Finset.sum_map]
  rfl

section Moments

variable {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))}
  {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ] [LinearOrder κ] [Fintype κ'] {e g : ℝ}
  (t : LocalTerms Ψ S₀ r₀ κ κ' e g) {S : CollarScan ↥Λ κ} {L : ℕ}

omit [LinearOrder κ] in
include t in
/-- The moment of the surprisal on one region that lies in `S₀`, or whose complement does. -/
theorem LocalTerms.log_surprisalMoment_le (hΨ : ‖Ψ‖ = 1) (hg : 0 < g)
    (hgraph : S.graph = planeDomainGraph Λ) (hanchor : S.anchor = t.anchor) (hr₀ : S.r₀ = r₀)
    (hS₀ : S.truncationSet L = S₀) {Q : Finset ↥Λ} (hQ : Q ⊆ S₀ ∨ Qᶜ ⊆ S₀) {B : ℝ}
    (hB : SiteDimensions.scanBudget S q L Q ≤ B) {u : ℝ}
    (hu : |u| ≤ 1 / (32 * Real.sqrt (1 + 2 / (2 * g))) / Real.sqrt B) :
    Real.log (Entropy.surprisalMoment (regionState_isHermitian Q Ψ).eigenvalues u) ≤
      u * regionEntropy Ψ Q + 512 * Real.exp 1 * (2 / (2 * g)) * B * u ^ 2 := by
  classical
  have hϑ : 2 / (2 * g) = 1 / g := by field_simp
  rw [hϑ] at hu ⊢
  have hϑ0 : 0 ≤ 1 / g := by positivity
  set D : κ ⊕ κ' → Finset ↥Λ :=
    Sum.elim (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)) fun _ ↦ S₀ᶜ with hD
  have hbudget : cutLogBudget D q Q = SiteDimensions.scanBudget S q L Q := by
    rw [hD, cutLogBudget_sumElim (fun j ↦ ?_)]
    · simp only [SiteDimensions.scanBudget, hgraph, hanchor, hr₀, hS₀]
    · rcases hQ with hQ | hQ
      · exact notMem_crossingTerms_of_disjoint
          (Finset.disjoint_left.2 fun x hx hxQ ↦ Finset.mem_compl.1 hx (hQ hxQ))
      · refine notMem_crossingTerms_of_subset fun x hx ↦ ?_
        by_contra hxQ
        exact Finset.mem_compl.1 hx (hQ (Finset.mem_compl.2 hxQ))
  have hsum : ∑ i, (Sum.elim t.near t.far) i = t.total := by
    rw [Fintype.sum_sum_type]; rfl
  have hr := tailRadius_antitone_budget hϑ0
    (lt_of_lt_of_le zero_lt_one (Entropy.one_le_cutLogBudget _ _)) hB
  have hu' : |u| ≤ Entropy.tailRadius (1 / g) B := by
    rw [tailRadius_eq_div_sqrt hϑ0]
    exact hu
  have hmain := Entropy.log_surprisalMoment_cut_le (B := Q) (D := D) (h := Sum.elim t.near t.far)
    (n := q) (c₀ := 1) (E₀ := e) (g₀ := g) (Ψ := Ψ) (u := u)
    (by
      rintro (i | j)
      · exact t.near_isSupportedOn i
      · exact t.far_mem j)
    (by
      rintro (i | j)
      · exact (Matrix.nonneg_iff_posSemidef.mp (t.near_nonneg i)).isHermitian
      · exact (Matrix.nonneg_iff_posSemidef.mp (t.far_nonneg j)).isHermitian)
    zero_le_one
    (by
      rintro (i | j)
      · exact Matrix.norm_le_one_of_nonneg_of_le_one (t.near_nonneg i) (t.near_le_one i)
      · exact Matrix.norm_le_one_of_nonneg_of_le_one (t.far_nonneg j) (t.far_le_one j))
    hΨ hg
    (by
      rw [hsum]
      exact WithLp.ofLp_injective 2 t.mulVec_eq)
    (by rw [hsum]; exact t.gap)
    (regionState_eq_partialTraceRight_cutVector Q Ψ).symm (regionState_isHermitian Q Ψ)
    (by rw [hbudget]; exact hu'.trans hr)
  rw [hbudget] at hmain
  refine hmain.trans ?_
  unfold regionEntropy
  gcongr

include t in
/-- **The moments at every status**, from a bound `B` of the budgets of the cuts inside `S₀` with at
most `40 n D` boundary edges. -/
theorem LocalTerms.hasStatusMoments (hΨ : ‖Ψ‖ = 1) (hg : 0 < g) {B : ℝ}
    (hbound : ∀ Q ⊆ S.truncationSet L,
      (edgeBoundary (planeDomainGraph Λ) Q).card ≤ 40 * S.n * S.D →
        SiteDimensions.scanBudget S q L Q ≤ B)
    (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val)) (hanchor : S.anchor = t.anchor)
    (hr₀ : S.r₀ = r₀) (hS₀ : S.truncationSet L = S₀) (hn : 0 < S.n)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ x ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist x z : ℤ)) :
    1 ≤ B ∧ SiteDimensions.HasStatusMoments S Ψ (2 * g) B := by
  obtain ⟨hB, hb⟩ := SiteDimensions.scanBudget_status_le_of_cut hbound hT hgraph hdepth hn hr hDpos
    hD hL hrows hclear
  refine ⟨hB, fun s hist band ↦ ⟨fun hs Q hQ u hu ↦ ?_, fun hs Q hQ u hu ↦ ?_⟩⟩
  · exact t.log_surprisalMoment_le hΨ hg hgraph hanchor hr₀ hS₀
      (hS₀ ▸ statusMarginalRegions_containment S.depth (S.state hist band)
        (fun x hx ↦ (S.isBandStatus_state hist band).mem_truncationSet hL
          (by simpa [receiving] using hx)) hQ)
      ((hb s hist band).1 hs Q hQ) hu
  · exact t.log_surprisalMoment_le hΨ hg hgraph hanchor hr₀ hS₀
      (hS₀ ▸ statusMarginalRegions_containment S.depth (S.oldChargeState hist band)
        (fun x hx ↦ (S.isBandStatus_oldChargeState hist band).mem_truncationSet hL
          (by simpa [receiving] using hx)) hQ)
      ((hb s hist band).2 hs Q hQ) hu

include t in
/-- **The moments with an explicit budget**, for at most `μ₀` anchors at a site and `log q_v ≤ λ₀`
within distance `2 r₀` of `S₀`. The budget `B` may be any larger number. -/
theorem LocalTerms.hasStatusMoments_of_near [∀ v, NeZero (q v)] (hΨ : ‖Ψ‖ = 1) (hg : 0 < g)
    {μ₀ : ℕ} {lam₀ B : ℝ} (hlam₀ : 0 ≤ lam₀)
    (hcount : ∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ μ₀)
    (hdim : ∀ v, (∃ y ∈ S₀, (planeDomainGraph Λ).edist v y ≤ (2 * r₀ : ℕ)) →
      Real.log (q v) ≤ lam₀)
    (hB : max 1 (2 * (μ₀ : ℝ) * 2 * (1 + 2 * lam₀) ^ 2) * (1 + 40 * (S.n : ℝ) * S.D) *
      ((r₀ : ℝ) + 1) ^ 6 ≤ B)
    (hT : T.Nonempty) (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val)) (hanchor : S.anchor = t.anchor)
    (hr₀ : S.r₀ = r₀) (hS₀ : S.truncationSet L = S₀) (hn : 0 < S.n)
    (hr : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hD : 4 * S.D ≤ S.m) (hL : 8 * S.K * S.m ≤ L)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ L →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ x ∈ T, ∀ z ∈ boundaryEndpoints Λ S.A,
      ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist x z : ℤ)) :
    1 ≤ B ∧ SiteDimensions.HasStatusMoments S Ψ (2 * g) B := by
  classical
  refine t.hasStatusMoments hΨ hg (fun Q hQ hcut ↦ ?_) hT hgraph hdepth hanchor hr₀ hS₀ hn hr hDpos
    hD hL hrows hclear
  refine le_trans ?_ hB
  have h1 : SiteDimensions.scanBudget S q L Q ≤ max 1 (2 * (μ₀ : ℝ) * 2 * (1 + 2 * lam₀) ^ 2) *
      (1 + ((planeDomainGraph Λ).interedges Q Qᶜ).card) * ((S.r₀ : ℝ) + 1) ^ 6 := by
    unfold SiteDimensions.scanBudget
    rw [hgraph]
    refine cutLogBudget_le hQ zero_le_two (Nat.cast_nonneg μ₀)
      card_graphBall_planeDomainGraph_le (fun x _ ↦ by exact_mod_cast hcount x)
      (fun x ↦ Nat.pos_of_ne_zero (NeZero.ne (q x))) hlam₀ fun x ⟨y, hy, hxy⟩ ↦
        hdim x ⟨y, hS₀ ▸ hQ hy, hr₀ ▸ ?_⟩
    exact_mod_cast hxy
  have h2 : (((planeDomainGraph Λ).interedges Q Qᶜ).card : ℝ) ≤ 40 * S.n * S.D := by
    exact_mod_cast (card_interedges_compl_le_card_edgeBoundary Q).trans hcut
  rw [hr₀] at h1
  refine h1.trans ?_
  gcongr

end Moments

/-! ### The comparison -/

section Sharp

variable {Λ T : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} [∀ v, NeZero (q v)]
  {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))} {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ]
  [LinearOrder κ] [Fintype κ'] {e g : ℝ}

open Classical in
/-- **The sharp comparison at every charge**, part (c) of `ScanConclusion`: for all large numbers of
replicas, at all stages `s` and all parameters `p`, the excess `δ = chargeExcess` is nonnegative and
the entropies of the terminal partitions, averaged with the tree `chargeTree`, satisfy the
comparison with an error `η`. The moments of `Ψ` with the budget `B` are a hypothesis; they are
supplied by `LocalTerms.hasStatusMoments_of_near`. -/
theorem eventually_sharp (hT : T.Nonempty) (S : CollarScan ↥Λ κ)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val) (hm : 0 < S.m) (hM : 0 < S.M)
    (hK : 0 < S.K) (t : LocalTerms Ψ S₀ r₀ κ κ' e g) (hΨ : ‖Ψ‖ = 1) (hg : 0 < g) {L : ℕ}
    (hL : 8 * S.K * S.m ≤ L) {B : ℝ} (hB : 1 ≤ B)
    (hmom : SiteDimensions.HasStatusMoments S Ψ (2 * g) B)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) (S.A.filter fun x ↦ x.val ∈ T))) [NeZero E.card]
    (hz : 0 < (regionState_isHermitian (X := fun v ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T) Ψ).spectralRestrictionMass E)
    {ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))}
    (hell : IsLabelSequence Ψ (S.A.filter fun x ↦ x.val ∈ T) E ell) {W η : ℝ} (hW : 0 < W)
    (hη : 0 < η)
    (hsmall : 10 * (W / (S.K : ℝ)) ≤ min 1 (1 / (32 * √((1 + 1 / g) * B)))) :
    let a := W / (S.K : ℝ)
    let logd := Real.log E.card
    let logz := Real.log ((regionState_isHermitian (X := fun v ↦ Fin (q v))
      (S.A.filter fun x ↦ x.val ∈ T) Ψ).spectralRestrictionMass E)
    let Sent := selectedEntropy Ψ (S.A.filter fun x ↦ x.val ∈ T) E
    ∀ᶠ k : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
      let δ := chargeExcess S hm hM t E.card ell W k s p
      let tree := chargeTree S hm hM s p
      0 ≤ δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
        2 * Sent + treeMean S _ tree (preGap Ψ S _) - treeMean S _ tree (postGap Ψ S _) ≤
          2 * (2 * logd - logz) / W + τ * treeMean S _ tree (preGap Ψ S _) + 2 * τ * logd +
            (3 + 1 / a) * Real.binEntropy τ + 37 * (512 * Real.exp 1 / g * B) * a -
            logz / a + δ / τ * max 0 (2 * Sent + maxGap Ψ S (S.n * S.m)) + η := by
  intro a logd logz Sent
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.mpr hK
  have ha : 0 < a := div_pos hW hKr
  have hWa : a * (S.K : ℝ) = W := div_mul_cancel₀ W hKr.ne'
  have hϑ : 2 / (2 * g) = 1 / g := by field_simp
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hrad : 10 * a ≤ 1 / (32 * Real.sqrt (1 + 2 / (2 * g))) / Real.sqrt B := by
    refine (hsmall.trans (min_le_right _ _)).trans_eq ?_
    rw [hϑ, Real.sqrt_mul (by positivity), div_div, mul_assoc]
  obtain ⟨cU, cL, Cf, -, -, -, hlimU, hlimL, hmain⟩ :=
    SiteDimensions.eventually_charge_suppliedPrevector_sharp_comparison hT S hdepth hm hM hK t.total
      L hL Ψ e g hΨ t.gap hg a (512 * Real.exp 1 * (2 / (2 * g)) * B) _ ha hrad
      (hsmall.trans (min_le_left _ _)) (by positivity) E (t.energy E.card)
      (t.sum_energy_term E.card) ell hmom hz hell.unit hell.mass hell.dim
  have hrem : ∀ᶠ k : ℕ in atTop, 2 * Real.bellOverlapRemainder E.card cU S.K k / W +
      sharpLowerRemainder a cL Cf ell Sent k ≤ η := by
    have h := ((hlimU.const_mul 2).div_const W).add hlimL
    simp only [mul_zero, zero_div, add_zero] at h
    exact h.eventually_le_const hη
  filter_upwards [hmain, hrem] with k hk hr s p
  obtain ⟨-, hδ, hcomp⟩ := hk s p
  refine ⟨hδ, fun τ hτ hτ2 ↦ ?_⟩
  have h := hcomp τ hτ hτ2
  rw [hWa] at h
  have hcoeff : 512 * Real.exp 1 * (2 / (2 * g)) * B = 512 * Real.exp 1 / g * B := by
    rw [hϑ]; ring
  rw [hcoeff] at h
  refine (h.trans ?_)
  have : ∀ x : ℝ, x + 2 * Real.bellOverlapRemainder E.card cU S.K k / W +
      sharpLowerRemainder a cL Cf ell Sent k ≤ x + η := fun x ↦ by linarith
  exact this _

/-! ### The scan of the statement -/

/-- The explicit budget for data that are at most `B₀ (log n)^b`. -/
theorem budget_le_log {B₀ l μ lam r x : ℝ} {b : ℕ} (hB₀ : 0 ≤ B₀) (hl : 1 ≤ l)
    (hlam0 : 0 ≤ lam) (hr0 : 0 ≤ r) (hx : 1 ≤ x) (hμ : μ ≤ B₀ * l ^ b) (hlam : lam ≤ B₀ * l ^ b)
    (hr : r ≤ B₀ * l ^ b) :
    max 1 (2 * μ * 2 * (1 + 2 * lam) ^ 2) * (1 + 40 * x) * (r + 1) ^ 6 ≤
      41 * (1 + 4 * B₀ * (1 + 2 * B₀) ^ 2) * (B₀ + 1) ^ 6 * l ^ (9 * b) * x := by
  have hy : 1 ≤ l ^ b := one_le_pow₀ hl
  have hpow : l ^ (9 * b) = (l ^ b) ^ 9 := by rw [mul_comm, pow_mul]
  rw [hpow]
  generalize l ^ b = y at hy hμ hlam hr
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h1 : 1 + 2 * lam ≤ (1 + 2 * B₀) * y := by nlinarith
  have h2 : r + 1 ≤ (B₀ + 1) * y := by nlinarith
  have h3 : 2 * μ * 2 * (1 + 2 * lam) ^ 2 ≤ (4 * B₀ * (1 + 2 * B₀) ^ 2) * y ^ 3 := by
    calc 2 * μ * 2 * (1 + 2 * lam) ^ 2 ≤ 2 * (B₀ * y) * 2 * ((1 + 2 * B₀) * y) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : max 1 (2 * μ * 2 * (1 + 2 * lam) ^ 2) ≤ (1 + 4 * B₀ * (1 + 2 * B₀) ^ 2) * y ^ 3 := by
    have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy
    have h0 : 0 ≤ (4 * B₀ * (1 + 2 * B₀) ^ 2) * y ^ 3 := by positivity
    rw [add_mul, one_mul]
    exact max_le (by linarith) (by linarith)
  calc max 1 (2 * μ * 2 * (1 + 2 * lam) ^ 2) * (1 + 40 * x) * (r + 1) ^ 6
      ≤ (1 + 4 * B₀ * (1 + 2 * B₀) ^ 2) * y ^ 3 * (41 * x) * ((B₀ + 1) * y) ^ 6 := by
        gcongr
        linarith
    _ = _ := by ring

/-- **Part (c) of the conclusion of the scan**, for the scan of `ScanStatement`. There are `C ≥ 0`,
`k` and `N`, which depend on the exponents, `B₀` and `b` only, such that for all `n ≥ N`, all
data near the region that are at most `B₀ (log n)^b`, all coefficients `c ≥ C (log n)^k`, all
weights `W > 0` and errors `η > 0`: for all large numbers `j` of replicas, at every stage `s` and
every parameter `p`, the excess `δ` is nonnegative and the comparison (c) holds with `c`. -/
theorem exists_sharp_scanOf (F : ScannerExponents) {g B₀ : ℝ} (hg : 0 < g) (hB₀ : 0 ≤ B₀) (b : ℕ) :
    ∃ (C : ℝ) (k N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
    ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) [∀ v, NeZero (q v)]
      (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ) (T : Finset (ℤ × ℤ))
      (hT : T.Nonempty) (r₀ μ₀ : ℕ) (κ κ' : Type) [Fintype κ] [LinearOrder κ] [Fintype κ'] (e : ℝ)
      (t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n)) r₀ κ κ' e g)
      (C_T lam₀ b_sh : ℝ)
      (E : Finset (RegionConfig (fun v ↦ Fin (q v)) (A.filter fun x ↦ x.val ∈ T))) [NeZero E.card],
      ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E →
      (r₀ : ℝ) ≤ B₀ * Real.log n ^ b → (μ₀ : ℝ) ≤ B₀ * Real.log n ^ b → 0 ≤ lam₀ →
      lam₀ ≤ B₀ * Real.log n ^ b →
      let S := scanOf hT A t.anchor F n r₀ μ₀
      let X := A.filter fun x ↦ x.val ∈ T
      ∀ (hm : 0 < S.m) (hM : 0 < S.M) (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))),
        IsLabelSequence Ψ X E ell →
      ∀ c W η : ℝ, C * Real.log n ^ k ≤ c → 0 < W → 0 < η →
      let a := W / (S.K : ℝ)
      let logd := Real.log E.card
      let logz := Real.log ((regionState_isHermitian (X := fun v ↦ Fin (q v)) X
        Ψ).spectralRestrictionMass E)
      let Sent := selectedEntropy Ψ X E
      10 * a ≤ min 1 (1 / (32 * √((1 + 1 / g) * (c * (S.n : ℝ) * S.D)))) →
      ∀ᶠ j : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let δ := chargeExcess S hm hM t E.card ell W j s p
        let tree := chargeTree S hm hM s p
        0 ≤ δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          2 * Sent + treeMean S _ tree (preGap Ψ S _) - treeMean S _ tree (postGap Ψ S _) ≤
            2 * (2 * logd - logz) / W + τ * treeMean S _ tree (preGap Ψ S _) + 2 * τ * logd +
              (3 + 1 / a) * Real.binEntropy τ +
              37 * (512 * Real.exp 1 / g * (c * (S.n : ℝ) * S.D)) * a -
              logz / a + δ / τ * max 0 (2 * Sent + maxGap Ψ S (S.n * S.m)) + η := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_scanOf_scales F B₀ b)
  refine ⟨41 * (1 + 4 * B₀ * (1 + 2 * B₀) ^ 2) * (B₀ + 1) ^ 6, 9 * b, N, by positivity, ?_⟩
  intro n hn Λ q _ Ψ A T hT r₀ μ₀ κ κ' _ _ _ e t C_T lam₀ b_sh E hE hin hr₀ hμ₀ hlam0 hlam₀ S X
    hm hM ell hell c W η hc hW hη a logd logz Sent hsmall
  obtain ⟨hF, hlog, hr⟩ := hN n hn
  obtain ⟨h2r, h4D, hKL⟩ := hr r₀ hr₀
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := hF.two_le_n; omega : 1 ≤ n)
  have hD1 : (1 : ℝ) ≤ F.D n := by exact_mod_cast hF.one_le_D
  have hbudget := budget_le_log (x := (n : ℝ) * F.D n) hB₀ hlog hlam0
    (Nat.cast_nonneg r₀) (one_le_mul_of_one_le_of_one_le hn1 hD1) hμ₀ hlam₀ hr₀
  obtain ⟨hB, hmom⟩ := t.hasStatusMoments_of_near (S := S) (L := F.L n) (T := T)
    (B := c * (S.n : ℝ) * S.D) hin.norm_eq_one hg
    hlam0 hin.count_le hin.log_dim_le
    (by
      change max 1 (2 * (μ₀ : ℝ) * 2 * (1 + 2 * lam₀) ^ 2) * (1 + 40 * (n : ℝ) * F.D n) *
        ((r₀ : ℝ) + 1) ^ 6 ≤ c * (n : ℝ) * F.D n
      rw [mul_assoc 40, mul_assoc c]
      exact hbudget.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    hT rfl rfl rfl rfl (truncationSet_scanOf hT A t.anchor F n r₀ μ₀ (F.L n))
    (by have := hF.two_le_n; change 0 < n; omega) (by change r₀ ≤ F.D n; omega) hF.one_le_D
    (by change 4 * F.D n ≤ F.m n; omega) hKL hin.layer_card_le
    (fun x hx z hz ↦ by exact_mod_cast hin.clear x hx z hz)
  have : NeZero (Finset.card (α := RegionConfig (fun v ↦ Fin (q v))
    (S.A.filter fun x ↦ x.val ∈ T)) E) := hE
  exact eventually_sharp hT S rfl hm hM hF.one_le_K t hin.norm_eq_one hg hKL hB hmom E hin.mass_pos
    hell hW hη hsmall

end Sharp

end AreaLawInterface

end LGT

end
