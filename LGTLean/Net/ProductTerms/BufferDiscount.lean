/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Batteries.Tactic.OpenPrivate
import LGTLean.Net.FilteredSurprisal
import LGTLean.Net.InvariantFilter.Pins

/-!
# The entropy discount from a buffer, without the local dimension

Let `H = ∑_i h_i` be a Hamiltonian on finitely many sites with an eigenvector `Ω` and a gap `Δ`.
QICLean's `Entropy.two_mul_condEntropy_le`, Lemma 3.2 of the area-law manuscript, bounds the
entropy of a region conditioned on a buffer around it. Its error depends on a bound of the norms of
all terms and on the dimensions of their supports. This file states the same bound for terms that
are sums of few products across every cut:

* a term that crosses a cut has norm at most `J` and is a sum of at most `N²` products `c ⊗ d` with
  `‖c‖ ‖d‖ ≤ J`;
* **no bound is assumed for a term that crosses no cut**, in particular for a term on one site.

This is `LGT.ProductTerms.HasProductTerms`. The error then depends on `J / Δ`, on `N` and on the
number of crossing terms only, neither on the dimension of a site nor on the size of the on-site
terms (`LGT.ProductTerms.two_mul_condEntropy_le`). For a rotor, a boson or the link of a gauge
theory, the interaction is a sum of products of bounded operators, while the on-site energy is
unbounded and the dimension is that of a cutoff.

**The gap is assumed on the vectors that are invariant under an on-site symmetry only**
(`Entropy.HasInvariantGap`), such as the gauge-invariant states. The filters of the proof are then
invariant filters, and the bound contains the cost of the symmetry on the region
(`Entropy.HasInvariantPins`), which vanishes for the trivial symmetry. See
`LGTLean/Net/InvariantFilter/`.

The proof is that of QICLean with two further changes. The estimate of the energy of the optimal
filters uses the sharp form `a² ∑ ‖c‖ ‖d‖` of the conjugation bound, which holds for every
decomposition into products. In the moment bound for the marginal, a term on one side of the cut is
replaced by many equal fractions of itself, each of norm at most `J`: a term on one side does not
contribute to the error, so their number does not matter.

The statements mention no gauge theory. They belong in QICLean, next to
`QICLean/ManyBody/Entropy/Filter/BufferDiscount.lean`, and are stated here while their form is
unsettled.

## Main definitions

* `LGT.ProductTerms.HasProductTerms` — Hermitian terms, with a bound of the products across a cut
  for the crossing terms only.
* `LGT.ProductTerms.budget` — the number `1 + k log² (e N)` for `k` crossing terms.

## Main results

* `LGT.ProductTerms.norm_place_sq_le_exp` — the norm of one filter.
* `LGT.ProductTerms.re_inner_sub_le_of_chain` — the energy of a nested product of filters.
* `LGT.ProductTerms.two_mul_condEntropy_le` — **the discount from a buffer**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemmas 3.1
  and 3.2, as formalized in QICLean. The manuscript was not consulted for this file; the lemma
  numbers are those recorded in QICLean.
-/

open Matrix Entropy
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator

open private abs_re_inner_sub_chain_conj_le_of_local_bound re_inner_sub_le_of_term_bounds
  from QICLean.ManyBody.Entropy.Filter.ChainEnergy

noncomputable section

namespace LGT

namespace ProductTerms

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ} {ι : Type*} [Fintype ι]

/-- **Terms that are sums of few products across every cut.** The Hermitian terms `h i` are
supported on `S i`. For every region `B`, a term whose support meets both `B` and its complement has
norm at most `J` and is, in the coordinates of the cut, a sum of at most `N²` products `c ⊗ d` with
`‖c‖ ‖d‖ ≤ J`. There is no bound on the other terms: the terms on one site are arbitrary. -/
structure HasProductTerms (h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ)
    (S : ι → Finset V) (J : ℝ) (N : ℕ) : Prop where
  isSupportedOn : ∀ i, ManyBody.IsSupportedOn (h i) (S i)
  isHermitian : ∀ i, (h i).IsHermitian
  pos : 0 < J
  one_le : 1 ≤ N
  norm_le : ∀ B, ∀ i ∈ ManyBody.crossingTerms S B, ‖h i‖ ≤ J
  decomposition : ∀ B, ∀ i ∈ ManyBody.crossingTerms S B,
    Matrix.HasProductDecomposition (ManyBody.cutOperator B (h i)) J (N ^ 2)

/-- The budget `1 + k log² (e N)` of `k` terms across a cut, each a sum of at most `N²` products. -/
def budget (k N : ℕ) : ℝ := 1 + k * Real.log (Real.exp 1 * N) ^ 2

theorem one_le_budget (k N : ℕ) : 1 ≤ budget k N := by
  unfold budget
  have : 0 ≤ (k : ℝ) * Real.log (Real.exp 1 * N) ^ 2 := by positivity
  linarith

theorem cutLogBudget_const {κ : Type*} (Cr : Finset κ) (N : ℕ) :
    Entropy.cutLogBudget Cr (fun _ ↦ N) = budget Cr.card N := by
  rw [Entropy.cutLogBudget, Finset.sum_const, nsmul_eq_mul, budget]

variable {h : ι → Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} {S : ι → Finset V} {J : ℝ} {N : ℕ}
  {G : ManyBody.OnsiteSymmetry fun v ↦ Fin (n v)}
  {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} {E₀ Δ : ℝ}

/-! ### Terms on one side of a cut -/

section OneSided

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] [Fintype β] in
theorem isOneSided_smul {X : Matrix (α × β) (α × β) ℂ} (hX : X.IsOneSided) (c : ℂ) :
    (c • X).IsOneSided := by
  rcases hX with ⟨A, rfl⟩ | ⟨A, rfl⟩
  · exact Or.inl ⟨c • A, by rw [Matrix.smul_kronecker]⟩
  · exact Or.inr ⟨c • A, by rw [Matrix.kronecker_smul]⟩

omit [Fintype α] [Fintype β] in
theorem isOneSided_zero : (0 : Matrix (α × β) (α × β) ℂ).IsOneSided :=
  Or.inl ⟨0, by rw [Matrix.zero_kronecker]⟩

/-- **The moment bound without a norm bound on the terms on one side.** This is QICLean's
`Entropy.log_surprisalMoment_eigenvalues_le`, where the bound `J` of the norm is assumed for the
crossing terms only, and the gap for the functions of the marginal only. A term on one side is
replaced by `K` copies of its `K`-th part. -/
theorem log_surprisalMoment_eigenvalues_le {k : ι → Matrix (α × β) (α × β) ℂ} {Cr : Finset ι}
    {Ψ : EuclideanSpace ℂ (α × β)} {ρ : Matrix α α ℂ} (hherm : ∀ i, (k i).IsHermitian)
    (hJ : 0 < J) (hN : 1 ≤ N) (hnorm : ∀ i ∈ Cr, ‖k i‖ ≤ J) (hone : ∀ i ∉ Cr, (k i).IsOneSided)
    (hcross : ∀ i ∈ Cr, (k i).HasProductDecomposition J (N ^ 2)) (hΨ : ‖Ψ‖ = 1) (hΔ : 0 < Δ)
    (heig : toEuclideanLin (∑ i, k i) Ψ = (E₀ : ℂ) • Ψ)
    (hgap : HasMarginalGap (∑ i, k i) Ψ ρ E₀ Δ)
    (hρdef : partialTraceRight (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) = ρ)
    (hρ : ρ.IsHermitian) {u : ℝ} (hu : |u| ≤ tailRadius (J / Δ) (budget Cr.card N)) :
    Real.log (surprisalMoment hρ.eigenvalues u) ≤
      u * vonNeumannEntropy ρ hρ + 512 * Real.exp 1 * (J / Δ) * budget Cr.card N * u ^ 2 := by
  classical
  -- a number of copies for which every part has norm at most `J`
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℕ, 0 < K ∧ ∀ i, ‖k i‖ ≤ K * J := by
    obtain ⟨K, hK⟩ := exists_nat_ge ((∑ i, ‖k i‖) / J)
    refine ⟨K + 1, K.succ_pos, fun i ↦ ?_⟩
    have h1 : ‖k i‖ ≤ ∑ i, ‖k i‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖k i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have h2 := (div_le_iff₀ hJ).1 hK
    push_cast
    linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  let k' : ι ⊕ (ι × Fin K) → Matrix (α × β) (α × β) ℂ := Sum.elim
    (fun i ↦ if i ∈ Cr then k i else 0) fun p ↦ if p.1 ∈ Cr then 0 else ((K : ℂ)⁻¹) • k p.1
  let Cr' : Finset (ι ⊕ (ι × Fin K)) := Cr.map ⟨Sum.inl, Sum.inl_injective⟩
  have hmem : ∀ i, Sum.inl i ∈ Cr' ↔ i ∈ Cr := fun i ↦ by simp [Cr']
  have hmem' : ∀ p, Sum.inr p ∉ Cr' := fun p ↦ by simp [Cr']
  have hsum : ∑ x, k' x = ∑ i, k i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ Cr
    · simp [k', hi]
    · have h1 : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
      simp only [k', Sum.elim_inl, Sum.elim_inr, hi, ite_false, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hcard : budget Cr.card N = Entropy.cutLogBudget Cr' fun _ ↦ N := by
    rw [cutLogBudget_const, Finset.card_map]
  rw [hcard] at hu ⊢
  refine Entropy.log_surprisalMoment_eigenvalues_le_of_marginalGap (h := k') (Cr := Cr')
    (dim := fun _ ↦ N)
    ?_ hJ.le ?_ ?_ (fun _ _ ↦ hN) ?_ hΨ hΔ (by rw [hsum]; exact heig) (by rw [hsum]; exact hgap)
    hρdef hρ hu
  · rintro (i | p)
    · by_cases hi : i ∈ Cr
      · simpa [k', hi] using hherm i
      · simp [k', hi]
    · by_cases hi : p.1 ∈ Cr
      · simp [k', hi]
      · simp only [k', Sum.elim_inr, hi, ite_false]
        rw [IsHermitian, conjTranspose_smul, (hherm p.1).eq]
        simp
  · rintro (i | p)
    · by_cases hi : i ∈ Cr
      · simpa [k', hi] using hnorm i hi
      · simpa [k', hi] using hJ.le
    · by_cases hi : p.1 ∈ Cr
      · simpa [k', hi] using hJ.le
      · simp only [k', Sum.elim_inr, hi, ite_false]
        rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hKr]
        exact hK p.1
  · rintro (i | p) hx
    · have hi : i ∉ Cr := fun hi ↦ hx ((hmem i).2 hi)
      simp only [k', Sum.elim_inl, hi, ite_false]
      exact isOneSided_zero
    · by_cases hi : p.1 ∈ Cr
      · simp only [k', Sum.elim_inr, hi, ite_true]
        exact isOneSided_zero
      · simp only [k', Sum.elim_inr, hi, ite_false]
        exact isOneSided_smul (hone p.1 hi) _
  · rintro (i | p) hx
    · have hi := (hmem i).1 hx
      simpa [k', hi] using hcross i hi
    · exact (hmem' p hx).elim

end OneSided

/-! ### The norm of one filter -/

/-- **The norm of one filter.** This is QICLean's `Entropy.norm_localLift_sq_le_exp` with the budget
of `HasProductTerms` and a gap on the invariant vectors. -/
theorem norm_place_sq_le_exp (hh : HasProductTerms h S J N) (hΩ : ‖Ω‖ = 1)
    (hΩG : G.IsInvariantVector Ω) (hΔ : 0 < Δ)
    (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : HasInvariantGap G (∑ i, h i) Ω E₀ Δ)
    {B : Finset V} {f a : ℝ} (hf : 0 < f) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    {L : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) B)
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) B) ℂ} (hL : IsFeasibleFilter f a L)
    (hu : a / (1 - a) ≤ tailRadius (J / Δ) (budget (ManyBody.crossingTerms S B).card N)) :
    ‖toEuclideanLin (ManyBody.place B L) Ω‖ ^ 2 ≤
      Real.exp (-a * ManyBody.regionEntropy Ω B + 1024 * Real.exp 1 * (J / Δ) *
        budget (ManyBody.crossingTerms S B).card N * a ^ 2) := by
  classical
  have ha1 : a < 1 := by linarith
  have h1a : 0 < 1 - a := by linarith
  set ρ := ManyBody.regionState Ω B
  have hρ := ManyBody.regionState_isHermitian B Ω
  have hρdef : partialTraceRight (vecMulVec (WithLp.ofLp (ManyBody.cutVector B Ω))
      (star (WithLp.ofLp (ManyBody.cutVector B Ω)))) = ρ :=
    (ManyBody.regionState_eq_partialTraceRight_cutVector B Ω).symm
  have hH : L.IsHermitian := (hL.posDef hf).1
  obtain ⟨hLnn, hL1⟩ := hL.eigenvalues hf ha hH
  have hnormeq : ‖toEuclideanLin (ManyBody.place B L) Ω‖ =
      ‖toEuclideanLin (L ⊗ₖ (1 : Matrix ((v : {v // v ∉ B}) → Fin (n v))
        ((v : {v // v ∉ B}) → Fin (n v)) ℂ)) (ManyBody.cutVector B Ω)‖ := by
    rw [← norm_cutVector B, cutVector_toEuclideanLin, ManyBody.cutOperator_place]
  have hΩ' : ‖ManyBody.cutVector B Ω‖ = 1 := by rw [norm_cutVector, hΩ]
  have hΩ0 : WithLp.ofLp Ω ≠ 0 := fun h0 ↦ by
    rw [(WithLp.ofLp_eq_zero 2).mp h0, norm_zero] at hΩ
    exact zero_ne_one hΩ
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hΩ0
  have hp : ∀ i, 0 ≤ hρ.eigenvalues i := (ManyBody.regionState_posSemidef B Ω).eigenvalues_nonneg
  have hs := sum_eigenvalues_partialTraceRight_eq_one hΩ' hρdef hρ
  have hM := surprisalMoment_pos hp hs (-a / (1 - a))
  have hrpow := norm_kronecker_one_apply_sq_le_rpow hH hLnn ha ha1 hL1 (Ψ := ManyBody.cutVector B Ω)
    (ρ := ρ) hρdef hρ
  have hsum : ∑ i, ManyBody.cutOperator B (h i) = ManyBody.cutOperator B (∑ i, h i) := by
    ext a b
    simp [ManyBody.cutOperator, Matrix.sum_apply]
  have hmom := log_surprisalMoment_eigenvalues_le (k := fun i ↦ ManyBody.cutOperator B (h i))
    (Cr := ManyBody.crossingTerms S B) (Ψ := ManyBody.cutVector B Ω) (E₀ := E₀) (Δ := Δ)
    (fun i ↦ (hh.isHermitian i).submatrix _) hh.pos hh.one_le
    (fun i hi ↦ by
      rw [show ‖ManyBody.cutOperator B (h i)‖ = ‖h i‖ from Matrix.l2_opNorm_reindex_equiv _ _]
      exact hh.norm_le B i hi)
    (fun i hi ↦ by
      simp only [ManyBody.mem_crossingTerms, not_and, not_exists, not_not] at hi
      by_cases hDB : ∃ v ∈ S i, v ∈ B
      · exact (hh.isSupportedOn i).isOneSided_of_subset (fun v hv ↦ hi hDB v hv)
          (ManyBody.cutEquiv (fun v ↦ Fin (n v)) B σ₀).2
      · push Not at hDB
        exact (hh.isSupportedOn i).isOneSided_of_disjoint (Finset.disjoint_left.mpr hDB)
          (ManyBody.cutEquiv (fun v ↦ Fin (n v)) B σ₀).1)
    (hh.decomposition B) hΩ' hΔ
    (by rw [hsum, ← cutVector_toEuclideanLin, heig]; rfl)
    (fun g ↦ by
      -- the vectors `g(ρ) Ω` are invariant
      have h1 := hgap _ (((hΩG.regionState B).cfc hρ g).place_apply hΩG)
      have h2 : toEuclideanLin (cfc g ρ ⊗ₖ (1 : Matrix ((v : {v // v ∉ B}) → Fin (n v))
          ((v : {v // v ∉ B}) → Fin (n v)) ℂ)) (ManyBody.cutVector B Ω) =
          ManyBody.cutVector B (toEuclideanLin (ManyBody.place B (cfc g ρ)) Ω) := by
        rw [cutVector_toEuclideanLin, ManyBody.cutOperator_place]
      have h3 (a b : EuclideanSpace ℂ (∀ v, Fin (n v))) :
          ⟪ManyBody.cutVector B a, ManyBody.cutVector B b⟫_ℂ = ⟪a, b⟫_ℂ :=
        LinearIsometryEquiv.inner_map_map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (ManyBody.cutEquiv (fun v ↦ Fin (n v)) B)) a b
      intro y
      have h4 : y = _ := h2
      rw [h4, hsum, ← cutVector_toEuclideanLin, norm_cutVector, h3, h3]
      exact h1)
    hρdef hρ (u := -a / (1 - a)) (by
      rw [abs_div, abs_neg, abs_of_pos ha, abs_of_pos h1a]; exact hu)
  have hK : 0 ≤ Real.exp 1 * (J / Δ) * budget (ManyBody.crossingTerms S B).card N := by
    have h1 := one_le_budget (ManyBody.crossingTerms S B).card N
    have h2 : 0 ≤ J / Δ := div_nonneg hh.pos.le hΔ.le
    positivity
  rw [hnormeq]
  refine hrpow.trans ((rpow_one_sub_le_exp_of_log_le (S := vonNeumannEntropy ρ hρ) hM hK ha
    ha2 ?_).trans_eq ?_)
  · refine hmom.trans_eq ?_
    ring
  · rw [ManyBody.regionEntropy]
    congr 1
    ring

/-! ### The energy of the optimal filters -/

variable {m : ℕ}

/-- **The energy of a stationary nested product of filters**, with the number of products across a
cut in place of the dimension of the supports. Let the `K j` be invertible filters on nested regions
`D j`, each commuting with the regional state of the unit vector `φ` and clipped relative to it,
with weights `a j ≤ 1`, let the support of every term be split by at most one region, and let `φ` be
an eigenvector of `K H K⁻¹` with the eigenvalue `E₀`, `K` the product of the `K j`. Then the energy
of `φ` is at most `E₀ + ∑ j, a j² k j N² J`, with `k j` the number of terms that cross the boundary
of `D j`. This is QICLean's `Entropy.re_inner_sub_le_of_chain_sharp`. -/
theorem re_inner_sub_le_of_chain (hh : HasProductTerms h S J N) (D : ℕ → Finset V)
    (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j)
    (K : (i : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ)
    (hunit : ∀ i, IsUnit (K i).det) {φ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hφ : ‖φ‖ = 1)
    (a : Fin m → ℝ) (ha1 : ∀ j, a j ≤ 1)
    (hcl : ∀ j, K j * ManyBody.regionState φ (D j) = ManyBody.regionState φ (D j) * K j ∧
      ∃ (W : Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j))
          (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) ℂ)
        (l q : (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) → ℝ),
        Wᴴ * W = 1 ∧ (∀ i, 0 < l i) ∧ K j = W * diagonal (fun i ↦ (l i : ℂ)) * Wᴴ ∧
        ManyBody.regionState φ (D j) = W * diagonal (fun i ↦ (q i : ℂ)) * Wᴴ ∧
        ∀ i k, 0 < q i → 0 < q k →
          |Real.log (l i) - Real.log (l k)| ≤ a j / 2 * |Real.log (q i) - Real.log (q k)|)
    (σ₀ : ∀ v, Fin (n v))
    (hsingle : ∀ i, ∀ j ∈ splitIndices (S i) D m, ∀ j' ∈ splitIndices (S i) D m, j = j')
    (heig : toEuclideanLin (liftProd (chainList D K fun _ ↦ True) * (∑ i, h i) *
      liftProdInv (chainList D K fun _ ↦ True)) φ = (E₀ : ℂ) • φ) :
    (⟪φ, toEuclideanLin (∑ i, h i) φ⟫_ℂ).re - E₀ ≤
      ∑ j : Fin m, a j ^ 2 * ((ManyBody.crossingTerms S (D j)).card * (N ^ 2 * J)) := by
  classical
  have h1 := re_inner_sub_le_of_term_bounds D h S hφ heig
    (fun j _ ↦ a j ^ 2 * (N ^ 2 * J)) fun i ↦
      abs_re_inner_sub_chain_conj_le_of_local_bound D hD K hunit (fun j ↦ (hcl j).1)
        (hh.isSupportedOn i) σ₀ (fun j ↦ a j ^ 2 * (N ^ 2 * J)) (hsingle i) fun j hj ↦ by
          obtain ⟨-, W, l, q, hW, hl, hL, hρ, hclip⟩ := hcl j
          have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
          have hLinv : (K j)⁻¹ = W * diagonal (fun i ↦ ((l i)⁻¹ : ℂ)) * Wᴴ := by
            rw [hL, inv_conj_diagonal hW fun i ↦ (hl i).ne']
          obtain ⟨M, c, d, hM, hdec, hcd⟩ := hh.decomposition (D j) i (by
            rw [ManyBody.mem_crossingTerms]
            exact mem_splitIndices.1 hj)
          rw [← inner_cutOperator (D j) (h i), ← inner_cutOperator (D j)
              (ManyBody.place (D j) (K j) * h i * ManyBody.place (D j) (K j)⁻¹),
            cutOperator_mul, cutOperator_mul, ManyBody.cutOperator_place,
            ManyBody.cutOperator_place, hLinv, hL]
          refine (abs_re_inner_sub_conj_le_of_common_basis_sharp
            (by rw [norm_cutVector]; exact hφ) hW hW' hl
            ((ManyBody.regionState_eq_partialTraceRight_cutVector (D j) _).symm.trans hρ)
            ((hh.isHermitian i).submatrix _) c d hdec (ha1 j) hclip).trans ?_
          gcongr
          calc ∑ α', ‖c α'‖ * ‖d α'‖ ≤ ∑ _α' : Fin M, J := Finset.sum_le_sum fun α' _ ↦ hcd α'
            _ = M * J := by simp
            _ ≤ N ^ 2 * J := by
              have := hh.pos.le
              gcongr
              exact_mod_cast hM
  refine h1.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The energy of the optimal nested filters**, with the number of products across a cut in place
of the dimension of the supports, for filters that are optimal among the invariant ones. For the
trivial symmetry this is QICLean's `Entropy.re_inner_sub_le_of_max_sharp`. -/
theorem re_inner_sub_le_of_max (hh : HasProductTerms h S J N) (D : ℕ → Finset V)
    (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j)
    (f a : Fin m → ℝ) (hf : ∀ j, 0 < f j) (ha : ∀ j, 0 < a j) (ha1 : ∀ j, a j ≤ 1)
    (hcard : ∀ j : Fin m, Fintype.card (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D j)) * f j < 1)
    (K : (i : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ)
    (hK : ∀ j, IsFeasibleFilter (f j) (a j) (K j)) (hKG : ∀ j : Fin m, G.IsInvariant (D j) (K j))
    (hΩ : Ω ≠ 0) (hΩG : G.IsInvariantVector Ω) (σ₀ : ∀ v, Fin (n v))
    (hmax : ∀ K' : (i : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j, IsFeasibleFilter (f j) (a j) (K' j)) → (∀ j : Fin m, G.IsInvariant (D j) (K' j)) →
      ‖toEuclideanLin (liftProd (chainList D K' fun _ ↦ True)) Ω‖ ≤
        ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖)
    (hsingle : ∀ i, ∀ j ∈ splitIndices (S i) D m, ∀ j' ∈ splitIndices (S i) D m, j = j')
    (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω) :
    let ψ := toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω
    let φ := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    (⟪φ, toEuclideanLin (∑ i, h i) φ⟫_ℂ).re - E₀ ≤
      ∑ j : Fin m, a j ^ 2 * ((ManyBody.crossingTerms S (D j)).card * (N ^ 2 * J)) := by
  intro ψ φ
  have hψ : ψ ≠ 0 := toEuclideanLin_liftProd_chainList_ne_zero D hf hK _ hΩ
  have hunit : ∀ i, IsUnit (K i).det := fun i ↦
    (Matrix.isUnit_iff_isUnit_det _).mp ((hK i).posDef (hf i)).isUnit
  have hc : (((‖ψ‖⁻¹ : ℝ)) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact inv_ne_zero (norm_ne_zero_iff.mpr hψ)
  have hφ : ‖φ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ)]
  have hinv : liftProdInv (chainList D K fun _ ↦ True) *
      liftProd (chainList D K fun _ ↦ True) = 1 := by
    refine liftProdInv_mul_liftProd_of_isUnit fun p hp ↦ ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact hunit i
  exact re_inner_sub_le_of_chain hh D hD K hunit hφ a ha1
    (fun j ↦ clipped_smul hc
      (forall_clipped_of_max_invariant D hD f a hf ha hcard K hK hKG hΩ hΩG σ₀ hmax j))
    σ₀ hsingle (toEuclideanLin_conj_apply_eq heig hinv _)

/-- **The norm of nested filters.** If the energy budget is at most `E < Δ` and every filter on
`D k` has norm at most `x k`, then a product of nested invariant filters has norm at most
`∏ x k / √(1 - E/Δ) ^ m`. The gap `Δ` is that on the invariant vectors. -/
theorem pow_sqrt_mul_norm_le (hh : HasProductTerms h S J N) (D : ℕ → Finset V)
    (hD : ∀ i j, i ≤ j → D i ⊆ D j) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2)
    (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ D j) ∧ ∃ v ∈ S i, v ∉ D j) →
      ((∃ v ∈ S i, v ∈ D j') ∧ ∃ v ∈ S i, v ∉ D j') → j = j')
    (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : HasInvariantGap G (∑ i, h i) Ω E₀ Δ)
    {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      a j ^ 2 * ((ManyBody.crossingTerms S (D j)).card * (N ^ 2 * J)) ≤ E)
    {x : ℕ → ℝ} (hx0 : ∀ k, 0 ≤ x k)
    (hx : ∀ k < m, ∀ f, 0 < f → ∀ L, IsFeasibleFilter f (a k) L →
      ‖toEuclideanLin (ManyBody.place (D k) L) Ω‖ ≤ x k)
    {K : (i : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i))
        (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ}
    (hK : ∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j))
    (hKG : ∀ j : Fin m, G.IsInvariant (D j) (K j)) :
    √(1 - E / Δ) ^ m * ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤
      ∏ k ∈ Finset.range m, x k := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp fun h0 : WithLp.ofLp Ω = 0 ↦
    hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  have hterm : ∀ j, 0 ≤ a j ^ 2 * ((ManyBody.crossingTerms S (D j)).card * (N ^ 2 * J)) :=
    fun j ↦ by have := hh.pos.le; positivity
  refine pow_sqrt_mul_norm_le_of_invariantGap D a ha hΩ hΩG hΔ hgap hEΔ
    (fun f hf hcard k hk K hK hKG hmax ↦ ?_) hx0 (fun k hk f hf L hL _ ↦ hx k hk f hf L hL) hK hKG
  have hen := re_inner_sub_le_of_max hh D (m := k + 1) (fun i j hij ↦ hD i j hij)
    (fun j ↦ f j) (fun j ↦ a j) (fun j ↦ hf j) (fun j ↦ ha j) (fun j ↦ by linarith [ha2 j])
    (fun j ↦ hcard j) K hK hKG hΩ0 hΩG σ₀ hmax (fun i j hj j' hj' ↦ Fin.ext
      (hsingle i j j' (mem_splitIndices.mp hj) (mem_splitIndices.mp hj'))) heig
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ a j ^ 2 *
    ((ManyBody.crossingTerms S (D j)).card * (N ^ 2 * J)))] at hen
  exact hen.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk)
    fun j _ _ ↦ hterm j).trans hE)

/-! ### The discount -/

/-- **The entropy discount from a buffer, without the local dimension.** Let the unit
vector `Ω` be an eigenvector with gap `Δ` of `∑ i, h i`, where `h` has product terms with constants
`J` and `N`. Let `X` be a region, `T 0 ⊆ T 1 ⊆ ⋯` regions disjoint from `X`, every support
split by at most one of the regions `X ∪ T j`, and `k j` the number of terms across the boundary of
`X ∪ T j`. Let the weights `0 < a j ≤ 1/2` have sum two, let `∑ j, a j² k j N² J ≤ E < Δ`, and let
`a j / (1 - a j)` be at most `1 / (32 √((1 + J/Δ) (1 + k j log² (e N))))`. Then, for a region `T'`
that contains all `T j` and is disjoint from `X`,

`2 (S(X ∪ T') - S(T')) ≤ S(X) + ∑ j, 1024 e (J/Δ) (1 + k j log² (e N)) a j² - m log (1 - E/Δ) + δ`.

**The gap is assumed on the vectors that are invariant under an on-site symmetry `G`**, `Ω` being
one of them, and `δ` is the cost of the symmetry on `X` (`Entropy.HasInvariantPins`). For a gap on
all vectors take the trivial symmetry, with `δ = 0` (`Entropy.hasInvariantPins_trivial`).

Neither the dimension of a site nor the norm of the on-site terms occurs. This is QICLean's
`Entropy.two_mul_condEntropy_le`, Lemma 3.2 of the area-law manuscript, under the hypotheses of
`HasProductTerms`. -/
theorem two_mul_condEntropy_le (hh : HasProductTerms h S J N) (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (ha2 : ∀ j, a j ≤ 1 / 2) (hΩ : ‖Ω‖ = 1)
    (hΩG : G.IsInvariantVector Ω) {δ : ℝ} (hpin : HasInvariantPins G Ω X δ)
    (hsingle : ∀ i j j', ((∃ v ∈ S i, v ∈ X ∪ T j) ∧ ∃ v ∈ S i, v ∉ X ∪ T j) →
      ((∃ v ∈ S i, v ∈ X ∪ T j') ∧ ∃ v ∈ S i, v ∉ X ∪ T j') → j = j')
    (hΔ : 0 < Δ) (heig : toEuclideanLin (∑ i, h i) Ω = (E₀ : ℂ) • Ω)
    (hgap : HasInvariantGap G (∑ i, h i) Ω E₀ Δ)
    {E : ℝ} (hEΔ : E < Δ) (hE : ∑ j ∈ Finset.range m,
      a j ^ 2 * ((ManyBody.crossingTerms S (X ∪ T j)).card * (N ^ 2 * J)) ≤ E)
    (hu : ∀ j < m, a j / (1 - a j) ≤
      tailRadius (J / Δ) (budget (ManyBody.crossingTerms S (X ∪ T j)).card N))
    (hmass : ∑ j ∈ Finset.range m, a j = 2) {T' : Finset V} (hXT' : Disjoint X T')
    (hTT' : ∀ j < m, T j ⊆ T') :
    2 * (ManyBody.regionEntropy Ω (X ∪ T') - ManyBody.regionEntropy Ω T') ≤
      ManyBody.regionEntropy Ω X + ∑ j ∈ Finset.range m, 1024 * Real.exp 1 * (J / Δ) *
        budget (ManyBody.crossingTerms S (X ∪ T j)).card N * a j ^ 2 -
        m * Real.log (1 - E / Δ) + δ := by
  have hΩ0 : Ω ≠ 0 := fun h0 ↦ by simp [h0] at hΩ
  have hcoord : WithLp.ofLp Ω ≠ 0 := fun h0 ↦ hΩ0 ((WithLp.ofLp_eq_zero 2).mp h0)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp hcoord
  set D : ℕ → Finset V := fun j ↦ X ∪ T j
  set c : ℕ → ℝ := fun k ↦ -a k * ManyBody.regionEntropy Ω (D k) + 1024 * Real.exp 1 * (J / Δ) *
    budget (ManyBody.crossingTerms S (D k)).card N * a k ^ 2 with hc
  set x : ℕ → ℝ := fun k ↦ Real.exp (c k / 2) with hxdef
  have hx0 : ∀ k, 0 < x k := fun k ↦ Real.exp_pos _
  have hx : ∀ k < m, ∀ f, 0 < f → ∀ L, IsFeasibleFilter f (a k) L →
      ‖toEuclideanLin (ManyBody.place (D k) L) Ω‖ ≤ x k := by
    intro k hk f hf L hL
    have h2 := norm_place_sq_le_exp hh hΩ hΩG hΔ heig hgap hf (ha k) (ha2 k) hL (hu k hk)
    have hxk : x k ^ 2 = Real.exp (c k) := by
      simp only [x]
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (hx0 k).le two_ne_zero).mp ?_
    rw [hxk]
    exact h2
  have hs : 0 < √(1 - E / Δ) := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hΔ]; exact hEΔ)
  set B := (∏ k ∈ Finset.range m, x k) / √(1 - E / Δ) ^ m with hBdef
  have hB0 : 0 < B := div_pos (Finset.prod_pos fun k _ ↦ hx0 k) (pow_pos hs m)
  have hB : ∀ K : (i : Fin m) → Matrix (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i))
      (ManyBody.RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ,
      (∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) → (∀ j : Fin m, G.IsInvariant (D j) (K j)) →
      ‖toEuclideanLin (liftProd (chainList D K fun _ ↦ True)) Ω‖ ≤ B := by
    intro K hK hKG
    have h1 := pow_sqrt_mul_norm_le hh D
      (fun i j hij ↦ Finset.union_subset_union le_rfl (hT i j hij)) a ha ha2 hΩ hΩG hsingle hΔ heig
      hgap hEΔ hE (fun k ↦ (hx0 k).le) hx hK hKG
    rw [hBdef, le_div_iff₀ (pow_pos hs m), mul_comm]
    exact h1
  have hup := neg_two_mul_log_le_entropy_of_pins σ₀ X T hT hXT a ha m hmass hΩ hΩG hpin hB0 hB
  have hlogB : Real.log B = ∑ k ∈ Finset.range m, c k / 2 - m * (Real.log (1 - E / Δ) / 2) := by
    rw [hBdef, Real.log_div (Finset.prod_pos fun k _ ↦ hx0 k).ne' (pow_pos hs m).ne',
      Real.log_prod (fun k _ ↦ (hx0 k).ne'), Real.log_pow, Real.log_sqrt
        (by rw [sub_nonneg, div_le_one hΔ]; exact hEΔ.le)]
    simp only [hxdef, Real.log_exp]
  have hsplit : ∑ k ∈ Finset.range m, c k =
      -∑ k ∈ Finset.range m, a k * ManyBody.regionEntropy Ω (D k) +
      ∑ k ∈ Finset.range m, 1024 * Real.exp 1 * (J / Δ) *
        budget (ManyBody.crossingTerms S (D k)).card N * a k ^ 2 := by
    simp only [hc, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  rw [hlogB, ← Finset.sum_div, hsplit] at hup
  have hmain : ∑ j ∈ Finset.range m, a j *
      (ManyBody.regionEntropy Ω (X ∪ T j) - ManyBody.regionEntropy Ω (T j)) =
      ∑ k ∈ Finset.range m, a k * ManyBody.regionEntropy Ω (D k) -
        ∑ j ∈ Finset.range m, a j * ManyBody.regionEntropy Ω (T j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hssa : 2 * (ManyBody.regionEntropy Ω (X ∪ T') - ManyBody.regionEntropy Ω T') ≤
      ∑ j ∈ Finset.range m, a j *
        (ManyBody.regionEntropy Ω (X ∪ T j) - ManyBody.regionEntropy Ω (T j)) := by
    rw [← hmass, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (regionEntropy_cond_anti hXT' (hTT' j (Finset.mem_range.mp hj)) Ω) (ha j).le
  rw [hmain] at hssa
  linarith

end ProductTerms

end LGT

end
