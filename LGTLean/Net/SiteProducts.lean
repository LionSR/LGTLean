/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.Analysis.Norm.BipartiteDecomposition
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.ManyBody.Sites.Support

/-!
# Operators that are sums of few products over the sites

The operator `O` on `ℓ²(𝔼 → κ)`, `𝔼` finite and `κ` arbitrary, is a sum of at most `N` products
`z ⊗_e K_e` with `|z| ≤ J`, contractions `K_e` of `ℓ²(κ)`, and `K_e = 1` for the sites `e` outside
`S` (`ManyBody.HasSiteProducts`). The notion is one for bounded operators on infinitely many states
of a site. It passes to every cutoff of the states of the sites, one finite set of states for each
site, with the same numbers `J` and `N`:

* the matrix of `O` on the cutoff is a sum of at most `N` Kronecker products of contractions
  (`ManyBody.HasKroneckerTerms`, `ManyBody.HasSiteProducts.hasKroneckerTerms`), of norm at most
  `N J` (`ManyBody.HasSiteProducts.norm_compressMatrix_le`);
* **across every cut of the sites it is a sum of at most `N` products `c ⊗ d` with
  `‖c‖ ‖d‖ ≤ J`** (`ManyBody.HasSiteProducts.hasProductDecomposition`), as the sub-volume law of
  `LGTLean/Net/ProductTerms/` asks for.

Sums, multiples and products of operators on disjoint sets of sites have the property, with the
expected numbers (`ManyBody.HasSiteProducts.add`, `.sum`, `.smul`, `.mul`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped lp Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} [Fintype 𝔼]

/-- **A sum of at most `N` products over the sites**: `O = Σ_a z_a ⊗_e K_{a,e}` with `|z_a| ≤ J`,
`‖K_{a,e}‖ ≤ 1`, and `K_{a,e} = 1` for the sites outside `S`, in terms of matrix elements. -/
def HasSiteProducts (S : Finset 𝔼) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (J : ℝ) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (K : ι → 𝔼 → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)),
    Fintype.card ι ≤ N ∧ (∀ a, ‖z a‖ ≤ J) ∧ (∀ a e, ‖K a e‖ ≤ 1) ∧ (∀ a, ∀ e ∉ S, K a e = 1) ∧
      ∀ x y, O (ketL2 y) x = ∑ a, z a * ∏ e, K a e (ketL2 (y e)) (x e)

namespace HasSiteProducts

variable {S S' : Finset 𝔼} {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J J' : ℝ} {N N' : ℕ}

theorem mono (h : HasSiteProducts S O J N) (hS : S ⊆ S') (hJ : J ≤ J') (hN : N ≤ N') :
    HasSiteProducts S' O J' N' := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ι, inferInstance, z, K, h1.trans hN, fun a ↦ (h2 a).trans hJ, h3,
    fun a e he ↦ h4 a e fun h ↦ he (hS h), h5⟩

theorem zero : HasSiteProducts S (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) J 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun a ↦ a.elim, by simp, fun a ↦ a.elim, fun a ↦ a.elim,
    fun a ↦ a.elim, fun x y ↦ by simp⟩

theorem add (h : HasSiteProducts S O J N) (h' : HasSiteProducts S O' J N') :
    HasSiteProducts S (O + O') J (N + N') := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ι', _, z', K', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim z z', Sum.elim K K', ?_, ?_, ?_, ?_, fun x y ↦ ?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (a | a); exacts [h2 a, h2' a]
  · rintro (a | a); exacts [h3 a, h3' a]
  · rintro (a | a); exacts [h4 a, h4' a]
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (h5 x y) (h5' x y)

theorem sum {α : Type*} (s : Finset α) {O : α → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ i ∈ s, HasSiteProducts S (O i) J N) :
    HasSiteProducts S (∑ i ∈ s, O i) J (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm (_ * N)]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem smul (h : HasSiteProducts S O J N) (c : ℂ) : HasSiteProducts S (c • O) (‖c‖ * J) N := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ι, inferInstance, fun a ↦ c * z a, K, h1, fun a ↦ ?_, h3, h4, fun x y ↦ ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 a) (norm_nonneg c)
  · change c * O (ketL2 y) x = _
    rw [h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm

theorem one : HasSiteProducts S (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) 1 1 := by
  classical
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ _ ↦ 1, by simp, by simp,
    fun _ _ ↦ ContinuousLinearMap.norm_id_le, fun _ _ _ ↦ rfl, fun x y ↦ ?_⟩
  rw [Fintype.sum_unique, one_mul, one_apply_eq_self, ketL2_apply]
  simp only [one_apply_eq_self, ketL2_apply]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

/-- **A sum of products over the sites in `S`** is an operator on these sites. -/
theorem mem_region (h : HasSiteProducts S O J N) : O ∈ (configNet 𝔼 κ).region S := by
  classical
  obtain ⟨ι, _, z, K, -, -, -, h4, h5⟩ := h
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [h5]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
    rw [h4 a e he, one_apply_eq_self, ketL2_apply, ite_eq_right hne]
  · rw [h5, h5]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (z a * ·) (Finset.prod_congr rfl fun e _ ↦ ?_)
    by_cases he : e ∈ S
    · rw [hx e he, hy e he]
    · rw [h4 a e he, one_apply_eq_self, one_apply_eq_self, ketL2_apply, ketL2_apply,
        ite_eq_left (hxy e he), ite_eq_left (hxy' e he)]

/-- **The product of operators on disjoint sets of sites.** -/
theorem mul [DecidableEq 𝔼] (h : HasSiteProducts S O J N) (h' : HasSiteProducts S' O' J' N')
    (hS : Disjoint S S') (hO : O ∈ (configNet 𝔼 κ).region S)
    (hO' : O' ∈ (configNet 𝔼 κ).region S') :
    HasSiteProducts (S ∪ S') (O * O') (J * J') (N * N') := by
  classical
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨ι', _, z', K', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p ↦ z p.1 * z' p.2,
    fun p e ↦ if e ∈ S then K p.1 e else K' p.2 e, ?_, fun p ↦ ?_, fun p e ↦ ?_, fun p e he ↦ ?_,
    fun x y ↦ ?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul h1 h1'
  · rw [norm_mul]
    exact mul_le_mul (h2 _) (h2' _) (norm_nonneg _) ((norm_nonneg _).trans (h2 p.1))
  · dsimp only
    split_ifs; exacts [h3 _ _, h3' _ _]
  · rw [Finset.mem_union, not_or] at he
    dsimp only
    rw [ite_eq_right he.1, h4' _ _ he.2]
  · rw [configNet_mul_apply hS hO hO', h5, h5', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    dsimp only
    by_cases he : e ∈ S
    · rw [ite_eq_left he, S.piecewise_eq_of_mem _ _ he, h4' b e (Finset.disjoint_left.1 hS he)]
      simp [ketL2_apply]
    · rw [ite_eq_right he, S.piecewise_eq_of_notMem _ _ he, h4 a e he]
      simp [ketL2_apply]

/-! ### Cutoffs -/

variable (s : 𝔼 → Finset κ)

variable {s} in
omit [Fintype 𝔼] in
theorem _root_.ManyBody.boxConfig_injective :
    Function.Injective fun (x : ∀ e, s e) (e : 𝔼) ↦ (x e : κ) :=
  fun _ _ h ↦ funext fun e ↦ Subtype.ext (congrFun h e)

/-- The configurations in which the state of the site `e` lies in the finite set `s e`. -/
def _root_.ManyBody.boxConfig (s : 𝔼 → Finset κ) : (∀ e, s e) ↪ (𝔼 → κ) :=
  ⟨fun x e ↦ x e, boxConfig_injective⟩

end HasSiteProducts

/-! ### Kronecker products across a cut -/

section Cut

/-- Across a cut, a Kronecker product over the sites is one product. -/
theorem cutOperator_piKronecker {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    (B : Finset V) (K : ∀ v, Matrix (X v) (X v) ℂ) :
    cutOperator B (piKronecker K) =
      piKronecker (fun v : {v // v ∈ B} ↦ K v) ⊗ₖ piKronecker (fun v : {v // v ∉ B} ↦ K v) := by
  classical
  ext x y
  rw [cutOperator, reindex_apply, submatrix_apply, piKronecker_apply, kroneckerMap_apply,
    piKronecker_apply, piKronecker_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun v ↦ v ∈ B)]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by
      rw [cutEquiv_symm_apply_mem _ _ v.property, cutEquiv_symm_apply_mem _ _ v.property]
  · exact Finset.prod_congr (by ext; simp) fun v _ ↦ by
      rw [cutEquiv_symm_apply_not_mem _ _ v.property, cutEquiv_symm_apply_not_mem _ _ v.property]

/-- A Kronecker product of contractions is a contraction. -/
theorem norm_piKronecker_le_one {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {K : ∀ v, Matrix (X v) (X v) ℂ}
    (hK : ∀ v, ‖K v‖ ≤ 1) : ‖piKronecker K‖ ≤ 1 := by
  induction hn : Fintype.card V generalizing V with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    have h1 : piKronecker K = 1 := by
      ext x y
      rw [piKronecker_apply, Finset.univ_eq_empty, Finset.prod_empty, Subsingleton.elim x y,
        one_apply_eq]
    rw [h1, ← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  | succ n ih =>
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have h1 : ‖cutOperator {v₀} (piKronecker K)‖ = ‖piKronecker K‖ :=
      Matrix.l2_opNorm_reindex_equiv _ _
    rw [← h1, cutOperator_piKronecker]
    refine l2_opNorm_kronecker_le_one ?_ (ih (fun v ↦ hK v) ?_)
    · have h2 : piKronecker (fun v : {v // v ∈ ({v₀} : Finset V)} ↦ K v) =
          reindex (Equiv.piUnique fun v : {v // v ∈ ({v₀} : Finset V)} ↦ X v).symm
            (Equiv.piUnique fun v : {v // v ∈ ({v₀} : Finset V)} ↦ X v).symm
            (K (default : {v // v ∈ ({v₀} : Finset V)})) := by
        ext x y
        rw [piKronecker_apply, Fintype.prod_unique]
        rfl
      rw [h2]
      exact (Matrix.l2_opNorm_reindex_equiv _ _).trans_le (hK _)
    · rw [Fintype.card_subtype_compl, hn]
      simp

end Cut

/-! ### Sums of Kronecker products of contractions -/

section Terms

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **A sum of at most `N` Kronecker products of contractions** `Y = Σ_a z_a ⊗_v K_{a,v}`, with
`|z_a| ≤ J` and `K_{a,v} = 1` for the sites outside `S`. -/
def HasKroneckerTerms (S : Finset V) (Y : Matrix (∀ v, X v) (∀ v, X v) ℂ) (J : ℝ) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → ℂ) (K : ι → ∀ v, Matrix (X v) (X v) ℂ),
    Fintype.card ι ≤ N ∧ (∀ a, ‖z a‖ ≤ J) ∧ (∀ a v, ‖K a v‖ ≤ 1) ∧ (∀ a, ∀ v ∉ S, K a v = 1) ∧
      Y = ∑ a, z a • piKronecker (K a)

namespace HasKroneckerTerms

variable {S S' : Finset V} {Y Y' : Matrix (∀ v, X v) (∀ v, X v) ℂ} {J : ℝ} {N N' : ℕ}

omit [DecidableEq V] in
theorem zero : HasKroneckerTerms S (0 : Matrix (∀ v, X v) (∀ v, X v) ℂ) J 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun a ↦ a.elim, by simp, fun a ↦ a.elim, fun a ↦ a.elim,
    fun a ↦ a.elim, by simp⟩

omit [DecidableEq V] in
theorem mono (h : HasKroneckerTerms S Y J N) (hS : S ⊆ S') {J' : ℝ} (hJ : J ≤ J') (hN : N ≤ N') :
    HasKroneckerTerms S' Y J' N' := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  exact ⟨ι, inferInstance, z, K, h1.trans hN, fun a ↦ (h2 a).trans hJ, h3,
    fun a e he ↦ h4 a e fun h ↦ he (hS h), h5⟩

omit [DecidableEq V] in
theorem add (h : HasKroneckerTerms S Y J N) (h' : HasKroneckerTerms S Y' J N') :
    HasKroneckerTerms S (Y + Y') J (N + N') := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, rfl⟩ := h
  obtain ⟨ι', _, z', K', h1', h2', h3', h4', rfl⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim z z', Sum.elim K K', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; omega
  · rintro (a | a); exacts [h2 a, h2' a]
  · rintro (a | a); exacts [h3 a, h3' a]
  · rintro (a | a); exacts [h4 a, h4' a]
  · rw [Fintype.sum_sum_type]; rfl

omit [DecidableEq V] in
theorem sum {α : Type*} (s : Finset α) {Y : α → Matrix (∀ v, X v) (∀ v, X v) ℂ}
    (h : ∀ i ∈ s, HasKroneckerTerms S (Y i) J N) :
    HasKroneckerTerms S (∑ i ∈ s, Y i) J (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm (_ * N)]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem norm_le (h : HasKroneckerTerms S Y J N) (hJ : 0 ≤ J) : ‖Y‖ ≤ N * J := by
  obtain ⟨ι, _, z, K, h1, h2, h3, -, rfl⟩ := h
  refine (norm_sum_le_of_le _ fun a _ ↦ (norm_smul_le _ _).trans (mul_le_mul (h2 a)
    (norm_piKronecker_le_one (h3 a)) (norm_nonneg _) hJ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hJ

/-- **Across every cut** the matrix is a sum of at most `N` products. -/
theorem hasProductDecomposition (h : HasKroneckerTerms S Y J N) (B : Finset V) :
    Matrix.HasProductDecomposition (cutOperator B Y) J N := by
  obtain ⟨ι, _, z, K, h1, h2, h3, -, rfl⟩ := h
  let q := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun a ↦ z (q a) • piKronecker (fun v : {v // v ∈ B} ↦ K (q a) v),
    fun a ↦ piKronecker (fun v : {v // v ∉ B} ↦ K (q a) v), h1, ?_, fun a ↦ ?_⟩
  · have h5 : cutOperator B (∑ a, z a • piKronecker (K a)) =
        ∑ a, z a • cutOperator B (piKronecker (K a)) := by
      ext x y
      simp only [cutOperator, reindex_apply, submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [h5, ← q.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [cutOperator_piKronecker, smul_kronecker]
  · have h5 := norm_piKronecker_le_one (K := fun v : {v // v ∈ B} ↦ K (q a) v) fun v ↦ h3 _ _
    have h6 := norm_piKronecker_le_one (K := fun v : {v // v ∉ B} ↦ K (q a) v) fun v ↦ h3 _ _
    rw [norm_smul, mul_assoc]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [norm_nonneg (piKronecker
      fun v : {v // v ∈ B} ↦ K (q a) v)])).trans (h2 _)

/-- The matrix acts on the sites in `S`. -/
theorem mem_supportedOperators (h : HasKroneckerTerms S Y J N) : Y ∈ supportedOperators X S := by
  obtain ⟨ι, _, z, K, -, -, -, h4, rfl⟩ := h
  have h5 : ∀ a, piKronecker (K a) ∈ supportedOperators X S := fun a ↦ by
    refine mem_supportedOperators_iff.2 ⟨?_, ?_⟩
    · rintro σ τ ⟨v, hv, hne⟩
      rw [piKronecker_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [h4 a v hv, one_apply_ne hne])
    · intro σ τ σ' τ' hσ hτ h1 h2
      rw [piKronecker_apply, piKronecker_apply]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ S
      · rw [hσ v hv, hτ v hv]
      · rw [h4 a v hv, h1 v hv, h2 v hv, one_apply_eq, one_apply_eq]
  exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.smul_mem _ (h5 a) _

end HasKroneckerTerms

end Terms

/-- **The cutoff of a sum of products over the sites**, for one finite set of states for each
site. -/
theorem HasSiteProducts.hasKroneckerTerms [DecidableEq 𝔼] [DecidableEq κ]
    {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J : ℝ} {N : ℕ}
    (h : HasSiteProducts S O J N) (s : 𝔼 → Finset κ) :
    HasKroneckerTerms S (compressMatrix (boxConfig s) O) J N := by
  obtain ⟨ι, _, z, K, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ι, inferInstance, z, fun a e ↦ compressMatrix (Function.Embedding.subtype _) (K a e), h1,
    h2, fun a e ↦ (ManyBody.norm_compressMatrix_le _ _).trans (h3 a e), fun a e he ↦ ?_, ?_⟩
  · ext x y
    change compressMatrix _ (K a e) x y = _
    rw [compressMatrix_apply, h4 a e he, one_apply_eq_self, ketL2_apply, Matrix.one_apply]
    split_ifs with h6 h7 h7
    exacts [rfl, absurd (Subtype.ext h6) h7, absurd (congrArg _ h7) h6, rfl]
  · ext x y
    rw [compressMatrix_apply, h5, Matrix.sum_apply]
    rfl

namespace HasSiteProducts

variable {S : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J : ℝ} {N : ℕ} [DecidableEq 𝔼]
  [DecidableEq κ]

/-- **The norm of every cutoff** is at most `N J`. -/
theorem norm_compressMatrix_le (h : HasSiteProducts S O J N) (hJ : 0 ≤ J) (s : 𝔼 → Finset κ) :
    ‖compressMatrix (boxConfig s) O‖ ≤ N * J :=
  (h.hasKroneckerTerms s).norm_le hJ

/-- **Across every cut, every cutoff is a sum of at most `N` products** `c ⊗ d` with
`‖c‖ ‖d‖ ≤ J`. Neither the number of the states of a site nor the number of the sites enters. -/
theorem hasProductDecomposition (h : HasSiteProducts S O J N) (s : 𝔼 → Finset κ) (B : Finset 𝔼) :
    Matrix.HasProductDecomposition (cutOperator B (compressMatrix (boxConfig s) O)) J N :=
  (h.hasKroneckerTerms s).hasProductDecomposition B

end HasSiteProducts

end ManyBody

end
