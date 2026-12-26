/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegionTrace
import LGTLean.Net.ThermalNetwork

/-!
# The parts of a Gibbs operator in a net of matrices

Let `u_s` be energies of the sites of a finite system, functions of the state of the site, and let
`h_k` be Hermitian operators in the regions `T k` of a net. For a set `S` of labels let

`E_S = ∑_{D ⊆ S} (-1)^{|S \ D|} exp(-β (∑_{s ∈ T(S)} u_s + ∑_{k ∈ D} h_k))`, `T(S) = ⋃_{k ∈ S} T k`

(`ManyBody.localPart`), so that `e^{-βH} = ∑_S E_S ∏_{s ∉ T(S)} e^{-β u_s}`
(`ManyBody.exp_eq_sum_localPart_mul`).

* `ManyBody.localPart_mem`: `E_S` is an operator on `T(S)`.
* `ManyBody.localPart_union`: `E_{S ∪ S'} = E_S E_{S'}` if `T(S)` and `T(S')` are disjoint.
* `ManyBody.norm_trace_mul_localPart_mul_le`: **the trace bound.** For numbers `g_s(x) ≥ 0`,
  `|tr (O E_S ∏_{s ∉ T(S)} g_s)| ≤ ‖O‖ ∏_{k ∈ S} (e^{β ‖h_k‖} - 1) ∏_s ∑_x g_s(x)`, with
  `g_s = e^{-β u_s}` on `T(S)`. The energies `u_s` may have any size.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix NormedSpace ClusterExpansion
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ s, Fintype (X s)]
  [∀ s, DecidableEq (X s)] {K : Type*} [DecidableEq K]

/-- The product of functions of the states of the sites, as a diagonal matrix. -/
def siteDiagonal (g : ∀ s, X s → ℂ) : Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  diagonal fun x ↦ ∏ s, g s (x s)

theorem siteDiagonal_mul (g g' : ∀ s, X s → ℂ) :
    siteDiagonal g * siteDiagonal g' = siteDiagonal fun s x ↦ g s x * g' s x := by
  rw [siteDiagonal, siteDiagonal, diagonal_mul_diagonal, siteDiagonal]
  exact congrArg _ (funext fun x ↦ prod_mul_distrib.symm)

theorem siteDiagonal_one : siteDiagonal (fun (s : V) (_ : X s) ↦ (1 : ℂ)) = 1 := by
  simp [siteDiagonal]

/-- The energies of the sites in `A`. -/
def siteEnergyMatrix (u : ∀ s, X s → ℝ) (A : Finset V) : Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  diagonal fun x ↦ ((∑ s ∈ A, u s (x s) : ℝ) : ℂ)

/-- The factor `e^{-β u_s}` for `s ∈ A`, and one for the other sites. -/
def gibbsFactor (u : ∀ s, X s → ℝ) (β : ℝ) (A : Finset V) (s : V) (x : X s) : ℂ :=
  if s ∈ A then (Real.exp (-(β * u s x)) : ℂ) else 1

/-- **The sites on which the terms of `S` act.** -/
def termSites (T : K → Finset V) (S : Finset K) : Finset V := S.biUnion T

/-- **The part of the Gibbs operator with exactly the terms of `S`**, on the sites of `S`. -/
def localPart (u : ∀ s, X s → ℝ) (h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ) (T : K → Finset V)
    (β : ℝ) (S : Finset K) : Matrix (∀ s, X s) (∀ s, X s) ℂ :=
  gibbsPart (siteEnergyMatrix u (termSites T S)) h S β

variable {u : ∀ s, X s → ℝ} {h : K → Matrix (∀ s, X s) (∀ s, X s) ℂ} {T : K → Finset V} {β : ℝ}

theorem siteEnergyMatrix_union {A B : Finset V} (hAB : Disjoint A B) :
    siteEnergyMatrix u (A ∪ B) = siteEnergyMatrix u A + siteEnergyMatrix u B := by
  rw [siteEnergyMatrix, siteEnergyMatrix, siteEnergyMatrix, diagonal_add]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [sum_union hAB, Complex.ofReal_add]

theorem isHermitian_siteEnergyMatrix (A : Finset V) : (siteEnergyMatrix u A).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

theorem exp_neg_siteEnergyMatrix (A : Finset V) :
    exp (-(β • siteEnergyMatrix u A)) = siteDiagonal (gibbsFactor u β A) := by
  have h1 : -(β • siteEnergyMatrix u A) =
      diagonal fun x ↦ ((-(β * ∑ s ∈ A, u s (x s)) : ℝ) : ℂ) := by
    rw [siteEnergyMatrix, ← diagonal_smul, diagonal_neg]
    refine congrArg _ (funext fun x ↦ ?_)
    simp
  rw [h1, Matrix.exp_diagonal, siteDiagonal]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, mul_sum, ← sum_neg_distrib,
    Real.exp_sum, Complex.ofReal_prod, ← prod_filter_mul_prod_filter_not univ (· ∈ A)]
  have h2 : ∏ s with s ∉ A, gibbsFactor u β A s (x s) = 1 :=
    prod_eq_one fun s hs ↦ ite_eq_right (mem_filter.1 hs).2
  rw [h2, mul_one, filter_mem_eq_inter, univ_inter]
  exact prod_congr rfl fun s hs ↦ (ite_eq_left hs).symm

variable {𝔅 : LocalNet ℂ V (Matrix (∀ s, X s) (∀ s, X s) ℂ)}
  (hdiag : ∀ s (g : X s → ℂ), diagonal (fun x : ∀ s, X s ↦ g (x s)) ∈ 𝔅.region {s})

include hdiag

theorem siteEnergyMatrix_mem (A : Finset V) : siteEnergyMatrix u A ∈ 𝔅.region A := by
  have h1 : siteEnergyMatrix u A = ∑ s ∈ A, diagonal fun x : ∀ s, X s ↦ (u s (x s) : ℂ) := by
    ext x y
    rw [siteEnergyMatrix, Matrix.sum_apply, diagonal_apply]
    simp only [diagonal_apply]
    split_ifs with hxy
    · push_cast; rfl
    · simp
  rw [h1]
  exact sum_mem fun s hs ↦ 𝔅.mem_region_of_subset (singleton_subset_iff.2 hs)
    (hdiag s fun x ↦ (u s x : ℂ))

theorem siteDiagonal_mem {g : ∀ s, X s → ℂ} {A : Finset V} (hg : ∀ s ∉ A, ∀ x, g s x = 1) :
    siteDiagonal g ∈ 𝔅.region A := by
  have key : ∀ B : Finset V, diagonal (fun x : ∀ s, X s ↦ ∏ s ∈ B, g s (x s)) ∈ 𝔅.region B := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert s B hs ih =>
      have h1 : diagonal (fun x : ∀ s, X s ↦ ∏ s ∈ insert s B, g s (x s)) =
          diagonal (fun x : ∀ s, X s ↦ g s (x s)) *
            diagonal fun x : ∀ s, X s ↦ ∏ s ∈ B, g s (x s) := by
        rw [diagonal_mul_diagonal]
        exact congrArg _ (funext fun x ↦ prod_insert hs)
      rw [h1]
      exact mul_mem (𝔅.mem_region_of_subset (singleton_subset_iff.2 (mem_insert_self _ _))
        (hdiag s _)) (𝔅.mem_region_of_subset (subset_insert _ _) ih)
  have h1 : siteDiagonal g = diagonal fun x : ∀ s, X s ↦ ∏ s ∈ A, g s (x s) :=
    congrArg _ (funext fun x ↦ (prod_subset (subset_univ A) fun s _ hs ↦ hg s hs _).symm)
  rw [h1]
  exact key A

variable (hT : ∀ k, h k ∈ 𝔅.region (T k))

include hT

private theorem exponent_mem {S D : Finset K} (hD : D ⊆ S) :
    siteEnergyMatrix u (termSites T S) + ∑ k ∈ D, h k ∈ 𝔅.region (termSites T S) :=
  add_mem (siteEnergyMatrix_mem hdiag _) (sum_mem fun k hk ↦
    𝔅.mem_region_of_subset (subset_biUnion_of_mem T (hD hk)) (hT k))

omit hdiag hT in
theorem exp_mem_region {A : Finset V} {M : Matrix (∀ s, X s) (∀ s, X s) ℂ} (hM : M ∈ 𝔅.region A)
    (t : ℝ) : exp (-(t • M)) ∈ 𝔅.region A := by
  have hc : IsClosed (𝔅.region A : Set (Matrix (∀ s, X s) (∀ s, X s) ℂ)) :=
    Submodule.isClosed_of_finiteDimensional (Subalgebra.toSubmodule (𝔅.region A))
  have h1 : -(t • M) ∈ 𝔅.region A := by
    refine neg_mem ?_
    have h2 := (𝔅.region A).smul_mem hM (t : ℂ)
    rwa [Complex.coe_smul] at h2
  rw [exp_eq_tsum ℂ]
  refine hc.mem_of_tendsto (expSeries_summable' (𝕂 := ℂ) _).hasSum (.of_forall fun F ↦ ?_)
  exact sum_mem fun n _ ↦ (𝔅.region A).smul_mem (pow_mem h1 n) _

theorem localPart_mem (S : Finset K) : localPart u h T β S ∈ 𝔅.region (termSites T S) :=
  sum_mem fun _ hD ↦ (𝔅.region _).smul_mem
    (exp_mem_region (exponent_mem hdiag hT (mem_powerset.1 hD)) β) _

/-- **The parts of two sets of terms with disjoint sites multiply.** -/
theorem localPart_union {S S' : Finset K} (hS : Disjoint S S')
    (hSS : Disjoint (termSites T S) (termSites T S')) :
    localPart u h T β (S ∪ S') = localPart u h T β S * localPart u h T β S' := by
  rw [localPart, localPart, localPart, gibbsPart, gibbsPart, gibbsPart, sum_mul_sum,
    ← sum_product']
  refine sum_bij' (fun D _ ↦ (D ∩ S, D ∩ S')) (fun D _ ↦ D.1 ∪ D.2) (fun D _ ↦ ?_) (fun D hD ↦ ?_)
    (fun D hD ↦ ?_) (fun D hD ↦ ?_) fun D hD ↦ ?_
  · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · obtain ⟨h1, h2⟩ := mem_product.1 hD
    exact mem_powerset.2 (union_subset_union (mem_powerset.1 h1) (mem_powerset.1 h2))
  · rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hD)]
  · obtain ⟨h1, h2⟩ := mem_product.1 hD
    rw [mem_powerset] at h1 h2
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [union_inter_distrib_right, inter_eq_left.2 h1,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h2 hS.symm), union_empty]
    · dsimp only
      rw [union_inter_distrib_right, inter_eq_left.2 h2,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h1 hS), empty_union]
  · have hD' := mem_powerset.1 hD
    have h1 : D = D ∩ S ∪ D ∩ S' := by rw [← inter_union_distrib_left, inter_eq_left.2 hD']
    have hd : Disjoint (D ∩ S) (D ∩ S') :=
      disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hS)
    have h2 : #((S ∪ S') \ D) = #(S \ (D ∩ S)) + #(S' \ (D ∩ S')) := by
      rw [union_sdiff_distrib, card_union_of_disjoint (disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right sdiff_subset hS)), inter_comm, sdiff_inter_self_left,
        inter_comm D S', sdiff_inter_self_left]
    have h3 : siteEnergyMatrix u (termSites T (S ∪ S')) + ∑ k ∈ D, h k =
        (siteEnergyMatrix u (termSites T S) + ∑ k ∈ D ∩ S, h k) +
          (siteEnergyMatrix u (termSites T S') + ∑ k ∈ D ∩ S', h k) := by
      have h4 : termSites T (S ∪ S') = termSites T S ∪ termSites T S' := union_biUnion
      rw [h4, siteEnergyMatrix_union hSS]
      conv_lhs => rw [h1, sum_union hd]
      abel
    have hcomm := 𝔅.commute_of_disjoint hSS
      (exponent_mem (u := u) hdiag hT inter_subset_right (D := D ∩ S))
      (exponent_mem (u := u) hdiag hT inter_subset_right (D := D ∩ S'))
    dsimp only
    rw [h2, h3, pow_add, smul_mul_smul_comm, smul_add, neg_add, Matrix.exp_add_of_commute]
    exact ((hcomm.smul_left β).smul_right β).neg_left.neg_right

variable [Fintype K]

/-- **The Gibbs operator as a sum over the sets of terms.** -/
theorem exp_eq_sum_localPart_mul :
    exp (-(β • (siteEnergyMatrix u univ + ∑ k, h k))) =
      ∑ S : Finset K, localPart u h T β S * siteDiagonal (gibbsFactor u β (termSites T S)ᶜ) := by
  rw [← sum_gibbsPart, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [localPart, gibbsPart, gibbsPart, sum_mul]
  refine sum_congr rfl fun D hD ↦ ?_
  have hd : Disjoint (termSites T S) (termSites T S)ᶜ := disjoint_compl_right
  have hcomm := 𝔅.commute_of_disjoint hd (exponent_mem (u := u) hdiag hT (mem_powerset.1 hD))
    (siteEnergyMatrix_mem (u := u) hdiag (termSites T S)ᶜ)
  have h1 : siteEnergyMatrix u univ + ∑ k ∈ D, h k =
      (siteEnergyMatrix u (termSites T S) + ∑ k ∈ D, h k) +
        siteEnergyMatrix u (termSites T S)ᶜ := by
    rw [← union_compl (termSites T S), siteEnergyMatrix_union hd]
    abel
  rw [h1, smul_mul_assoc, ← exp_neg_siteEnergyMatrix, smul_add, neg_add,
    Matrix.exp_add_of_commute]
  exact ((hcomm.smul_left β).smul_right β).neg_left.neg_right

omit [Fintype K]

/-- **The trace bound for a part of the Gibbs operator** and any nonnegative functions of the states
of the other sites. -/
theorem norm_trace_mul_localPart_mul_le (hβ : 0 ≤ β) (hh : ∀ k, (h k).IsHermitian)
    (S : Finset K) {g : ∀ s, X s → ℝ} (hg : ∀ s x, 0 ≤ g s x)
    (hg1 : ∀ s ∈ termSites T S, ∀ x, g s x = 1) (O : Matrix (∀ s, X s) (∀ s, X s) ℂ) :
    ‖(O * (localPart u h T β S * siteDiagonal fun s x ↦ (g s x : ℂ))).trace‖ ≤
      ‖O‖ * (∏ k ∈ S, (Real.exp (β * ‖h k‖) - 1)) *
        ∏ s, ∑ x, (if s ∈ termSites T S then Real.exp (-(β * u s x)) else g s x) := by
  -- for positive functions the product is a part of a Gibbs operator
  have key : ∀ g : ∀ s, X s → ℝ, (∀ s x, 0 < g s x) → (∀ s ∈ termSites T S, ∀ x, g s x = 1) →
      ‖(O * (localPart u h T β S * siteDiagonal fun s x ↦ (g s x : ℂ))).trace‖ ≤
        ‖O‖ * (∏ k ∈ S, (Real.exp (β * ‖h k‖) - 1)) *
          ∏ s, ∑ x, (if s ∈ termSites T S then Real.exp (-(β * u s x)) else g s x) :=
    fun g hg hg1 ↦ by
      set u' : ∀ s, X s → ℝ := fun s x ↦ -Real.log (g s x) with hu'
      set Λ := siteEnergyMatrix u' univ with hΛ
      have h0 : siteEnergyMatrix u' (termSites T S)ᶜ = Λ := by
        have h1 : siteEnergyMatrix u' (termSites T S) = 0 := by
          ext x y
          rw [siteEnergyMatrix, diagonal_apply, sum_eq_zero fun s hs ↦ by rw [hu']; simp [hg1 s hs]]
          simp
        rw [hΛ, ← union_compl (termSites T S), siteEnergyMatrix_union disjoint_compl_right, h1,
          zero_add]
      have hΛe : exp (-Λ) = siteDiagonal fun s x ↦ (g s x : ℂ) := by
        have h1 := exp_neg_siteEnergyMatrix (u := u') (β := 1) univ
        rw [one_smul] at h1
        rw [hΛ, h1]
        refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
        rw [gibbsFactor, ite_eq_left (mem_univ s), hu', one_mul, neg_neg, Real.exp_log (hg s x)]
      set Y := β • siteEnergyMatrix u (termSites T S) + Λ with hY
      have hYh : Y.IsHermitian := ((isHermitian_siteEnergyMatrix _).smul
        (IsSelfAdjoint.all β)).add (isHermitian_siteEnergyMatrix _)
      have h1 : localPart u h T β S * siteDiagonal (fun s x ↦ (g s x : ℂ)) =
          ∑ D ∈ S.powerset, (-1 : ℂ) ^ (#S - #D) • exp (-(Y + ∑ k ∈ D, β • h k)) := by
        rw [← hΛe, localPart, gibbsPart, sum_mul]
        refine sum_congr rfl fun D hD ↦ ?_
        have hcomm := 𝔅.commute_of_disjoint disjoint_compl_right
          (exponent_mem (u := u) hdiag hT (mem_powerset.1 hD))
          (siteEnergyMatrix_mem (u := u') hdiag (termSites T S)ᶜ)
        rw [h0] at hcomm
        rw [card_sdiff_of_subset (mem_powerset.1 hD), smul_mul_assoc,
          ← Matrix.exp_add_of_commute _ _ ((hcomm.smul_left β).neg_left.neg_right)]
        congr 2
        rw [hY, ← smul_sum, smul_add]
        abel
      have h2 := Matrix.norm_trace_mul_sum_powerset_exp_le S hYh (fun k ↦ β • h k)
        (fun k _ ↦ (hh k).smul (IsSelfAdjoint.all β)) O
      rw [h1]
      refine h2.trans (le_of_eq ?_)
      congr 1
      · refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg hβ]
      · have h3 : exp (-Y) = siteDiagonal fun s x ↦
            ((if s ∈ termSites T S then Real.exp (-(β * u s x)) else g s x : ℝ) : ℂ) := by
          have h4 : Commute (-(β • siteEnergyMatrix u (termSites T S))) (-Λ) := by
            have h5 : Commute (siteEnergyMatrix u (termSites T S)) Λ := by
              rw [siteEnergyMatrix, hΛ, siteEnergyMatrix]
              exact commute_diagonal _ _
            exact (h5.smul_left β).neg_left.neg_right
          rw [hY, neg_add, Matrix.exp_add_of_commute _ _ h4, exp_neg_siteEnergyMatrix, hΛe,
            siteDiagonal_mul]
          refine congrArg siteDiagonal (funext fun s ↦ funext fun x ↦ ?_)
          rw [gibbsFactor]
          split_ifs with hs
          · rw [hg1 s hs, Complex.ofReal_one, mul_one]
          · rw [one_mul]
        rw [h3, siteDiagonal, trace_diagonal, ← Complex.ofReal_re (∏ s, ∑ x, _)]
        congr 1
        rw [prod_univ_sum, Fintype.piFinset_univ]
        push_cast
        rfl
  -- the general case is a limit
  set g' : ℝ → ∀ s, X s → ℝ := fun ε s x ↦ if s ∈ termSites T S then 1 else g s x + ε with hg'
  have hlim : ∀ s x, Filter.Tendsto (fun ε ↦ g' ε s x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (g s x)) := fun s x ↦ by
    rw [hg']
    dsimp only
    split_ifs with hs
    · rw [hg1 s hs x]
      exact tendsto_const_nhds
    · have h1 : Filter.Tendsto (fun ε : ℝ ↦ g s x + ε) (nhds 0) (nhds (g s x + 0)) :=
        tendsto_const_nhds.add Filter.tendsto_id
      rw [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (b := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (f := fun ε ↦ ‖(O * (localPart u h T β S * siteDiagonal fun s x ↦ (g' ε s x : ℂ))).trace‖)
    (g := fun ε ↦ ‖O‖ * (∏ k ∈ S, (Real.exp (β * ‖h k‖) - 1)) *
      ∏ s, ∑ x, (if s ∈ termSites T S then Real.exp (-(β * u s x)) else g' ε s x)) ?_ ?_ ?_
  · refine Filter.Tendsto.norm ?_
    have h1 : Filter.Tendsto (fun ε ↦ siteDiagonal fun s x ↦ (g' ε s x : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (siteDiagonal fun s x ↦ (g s x : ℂ))) := by
      refine ((continuous_id.matrix_diagonal).tendsto _).comp (tendsto_pi_nhds.2 fun x ↦ ?_)
      exact tendsto_finsetProd _ fun s _ ↦ (Complex.continuous_ofReal.tendsto _).comp (hlim s _)
    have h2 : Continuous fun M : Matrix (∀ s, X s) (∀ s, X s) ℂ ↦
        (O * (localPart u h T β S * M)).trace :=
      (continuous_const.mul (continuous_const.mul continuous_id)).matrix_trace
    exact (h2.tendsto _).comp h1
  · refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun s _ ↦ tendsto_finsetSum _ fun x _ ↦ ?_)
    split_ifs
    · exact tendsto_const_nhds
    · exact hlim s x
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine key _ (fun s x ↦ ?_) fun s hs x ↦ ite_eq_left hs
    rw [hg']
    dsimp only
    split_ifs
    · exact one_pos
    · exact add_pos_of_nonneg_of_pos (hg s x) hε

end ManyBody

end
