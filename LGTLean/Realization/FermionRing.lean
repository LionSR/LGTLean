/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionCut

/-!
# The trace of a ring of fermionic cells as the supertrace of a product of transfer maps

A finite set `m` of modes, a *cell*, is repeated `N` times along a ring. In every cell some of the
modes, `R`, are joined to the next cell, and others, `S`, to the previous one. Let `X_j` be an even
operator of the cell `j`, and `Q_j` an even operator of the modes `R` of the cell `j - 1` and the
modes `S` of the cell `j`, for `j` modulo `N`. Then

`ntr(∏_j X_j ∏_j Q_j) = Tr(Π 𝒯_0 𝒯_1 ⋯ 𝒯_{N-1})`,   `𝒯_j(Y) = 𝒯_{Q_j}(Y X_j)`,

with `𝒯_Q` the transfer map of the cut between two cells (`LGT.FermionFock.cutTransfer`), a linear
map on the operators of *one* cell, and `Π` the conjugation by the parity of the cell
(`LGT.FermionFock.normTrace_ring`). For equal cells this is `Tr(Π 𝒯^N)`. The conjugation `Π`, which
makes the trace a supertrace, comes from moving the odd operators of the seam past all the others:
it is the usual sign of a trace over fermions with periodic boundary conditions, for which the
operator of the seam is that of the other bonds.

The cells and the bonds are allowed to be different. An open chain is the case in which the operator
of the seam is a product of an operator of the first and one of the last cell.

This file mentions no gauge theory; it belongs in QICLean.

Source for the use of the construction: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115,
`SU2PEPS.tex`, `transfer` and `contract-transfer`, lines 1227–1250, where the rows of a cylinder are
contracted.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace FermionFock

/-! ### Products of matrices of operators -/

/-- A product of matrices whose entries factorize, with the scalar parts collected on the left. -/
private theorem prod_matrix_apply {A K : Type*} [Ring A] [Fintype K] [DecidableEq K] (X : ℕ → A)
    (q p : ℕ → K → A) (h : ∀ i j, i < j → ∀ k, Commute (X j) (q i k) ∧ Commute (X j) (p i k)) :
    ∀ (n : ℕ) (k k' : K), ((List.range (n + 1)).map fun j ↦
        (Matrix.of fun k k' ↦ X j * p j k * q j k' : Matrix K K A)).prod k k' =
      ((List.range (n + 1)).map X).prod * p 0 k *
        ((List.range n).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * q n k'
  | 0, k, k' => by simp
  | n + 1, k, k' => by
    have hB : Commute (X (n + 1)) ((List.range n).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod := by
      refine Commute.list_prod_right _ _ fun y hy ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      have hi' := List.mem_range.mp hi
      exact Commute.sum_right _ _ _ fun l _ ↦
        ((h i (n + 1) (by omega) l).1.mul_right (h (i + 1) (n + 1) (by omega) l).2)
    rw [List.prod_range_succ, Matrix.mul_apply, List.prod_range_succ X (n + 1),
      List.prod_range_succ (fun i ↦ ∑ l, q i l * p (i + 1) l) n]
    simp only [prod_matrix_apply X q p h n, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have h1 := (h 0 (n + 1) (by omega) k).2.eq
    have h2 := (h n (n + 1) (by omega) l).1.eq
    calc ((List.range (n + 1)).map X).prod * p 0 k * _ * q n l *
          (X (n + 1) * p (n + 1) l * q (n + 1) k')
        = ((List.range (n + 1)).map X).prod * (p 0 k *
          (((List.range n).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * (q n l * X (n + 1)))) *
            p (n + 1) l * q (n + 1) k' := by simp only [mul_assoc]
      _ = ((List.range (n + 1)).map X).prod * (X (n + 1) * (p 0 k *
          (((List.range n).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * q n l))) *
            p (n + 1) l * q (n + 1) k' := by
          rw [← h2, ← mul_assoc _ (X (n + 1)), ← hB.eq, mul_assoc (X (n + 1)),
            ← mul_assoc (p 0 k), ← h1, mul_assoc (X (n + 1))]
      _ = _ := by simp only [mul_assoc]

section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The normalized trace of a product of matrices of operators of disjoint cells** is, entry by
entry, the product of the matrices of the normalized traces. -/
theorem normTrace_list_prod_matrix {K : Type*} [Fintype K] [DecidableEq K]
    {M : ℕ → Matrix K K (Module.End ℂ (Fock n))} {C : ℕ → Set n} :
    ∀ (N : ℕ), (∀ j < N, ∀ k k', M j k k' ∈ modeAlgebra (C j)) →
      (∀ i < N, ∀ j < N, i ≠ j → Disjoint (C i) (C j)) →
      (∀ k k', ((List.range N).map M).prod k k' ∈ modeAlgebra (⋃ j ∈ Finset.range N, C j)) ∧
        (((List.range N).map M).prod).map (normTrace n) =
          ((List.range N).map fun j ↦ (M j).map (normTrace n)).prod
  | 0, _, _ => by
    refine ⟨fun k k' ↦ ?_, ?_⟩
    · rw [List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · ext k k'
      simp only [List.range_zero, List.map_nil, List.prod_nil, Matrix.map_apply, Matrix.one_apply]
      split_ifs
      exacts [normTrace_one, map_zero _]
  | N + 1, hM, hC => by
    obtain ⟨h1, h2⟩ := normTrace_list_prod_matrix (M := M) (C := C) N
      (fun j hj ↦ hM j (by omega)) fun i hi j hj ↦ hC i (by omega) j (by omega)
    have hle : modeAlgebra (⋃ j ∈ Finset.range N, C j) ≤
        modeAlgebra (⋃ j ∈ Finset.range (N + 1), C j) :=
      modeAlgebra_mono (Set.biUnion_subset_biUnion_left fun j hj ↦ by
        simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢
        omega)
    have hN : modeAlgebra (C N) ≤ modeAlgebra (⋃ j ∈ Finset.range (N + 1), C j) :=
      modeAlgebra_mono (Set.subset_biUnion_of_mem (u := C)
        (show N ∈ (Finset.range (N + 1) : Set ℕ) by simp))
    have hd : Disjoint (⋃ j ∈ Finset.range N, C j) (C N) := by
      refine Set.disjoint_iUnion₂_left.mpr fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      exact hC j (by omega) N (by omega) (by omega)
    rw [List.prod_range_succ, List.prod_range_succ]
    refine ⟨fun k k' ↦ ?_, ?_⟩
    · rw [Matrix.mul_apply]
      exact sum_mem fun l _ ↦ mul_mem (hle (h1 k l)) (hN (hM N (by omega) l k'))
    · rw [← h2]
      ext k k'
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦
        normTrace_mul_of_disjoint hd (h1 k l) (hM N (by omega) l k')

/-- Homogeneous operators of disjoint sets of modes with the same parity commute up to the sign of
that parity. -/
theorem mul_eq_smul_mul_of_disjoint {S T : Set n} (hST : Disjoint S T)
    {X Y : Module.End ℂ (Fock n)} (hX : X ∈ modeAlgebra S) (hY : Y ∈ modeAlgebra T) {ε : ℂ}
    (hε : ε * ε = 1) (hX' : parity * X = ε • (X * parity)) (hY' : parity * Y = ε • (Y * parity)) :
    X * Y = ε • (Y * X) := by
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl
  · rw [one_smul] at hX' ⊢
    exact (commute_of_mem_evenModeAlgebra hST (mem_evenModeAlgebra_iff.mpr ⟨hX, hX'⟩) hY).eq
  · rw [neg_one_smul] at hX' hY' ⊢
    exact mul_eq_neg_mul_of_disjoint hST hX hY hX' hY'

/-! ### A ring of cells with decomposed bonds -/

/-- **The ring formula with decomposed bonds.** For even operators `X_j` of disjoint cells and bonds
`Σ_k q_{j,k} p_{j+1,k}` with `q_{j,k}` and `p_{j,k}` operators of disjoint sets of modes of the cell
`j`, homogeneous of parity `ε_k`, the normalized trace of the ring is
`Σ_k ε_k (T_0 ⋯ T_M)_{kk}` with the matrices `T_j = (ntr(X_j p_{j,k} q_{j,k'}))`. -/
theorem normTrace_ring_of_cut {K : Type*} [Fintype K] [DecidableEq K] (M : ℕ)
    {X : ℕ → Module.End ℂ (Fock n)} {q p : ℕ → K → Module.End ℂ (Fock n)} {ε : K → ℂ}
    {R S C : ℕ → Set n} (hR : ∀ j, R j ⊆ C j) (hS : ∀ j, S j ⊆ C j)
    (hRS : ∀ j, Disjoint (R j) (S j)) (hC : ∀ i ≤ M, ∀ j ≤ M, i ≠ j → Disjoint (C i) (C j))
    (hX : ∀ j, X j ∈ evenModeAlgebra (C j)) (hq : ∀ j k, q j k ∈ modeAlgebra (R j))
    (hp : ∀ j k, p j k ∈ modeAlgebra (S j)) (hε : ∀ k, ε k * ε k = 1)
    (hq' : ∀ j k, parity * q j k = ε k • (q j k * parity))
    (hp' : ∀ j k, parity * p j k = ε k • (p j k * parity)) :
    normTrace n (((List.range (M + 1)).map X).prod *
        ((List.range M).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * ∑ k, q M k * p 0 k) =
      ∑ k, ε k * ((List.range (M + 1)).map fun j ↦
        (Matrix.of fun k k' ↦ normTrace n (X j * p j k * q j k') : Matrix K K ℂ)).prod k k := by
  -- outside the ring the operators are irrelevant: replace the cells beyond `M` by scalars
  have hchain : ∀ k k', ((List.range (M + 1)).map fun j ↦
        (Matrix.of fun k k' ↦ X j * p j k * q j k' :
          Matrix K K (Module.End ℂ (Fock n)))).prod k k' =
      ((List.range (M + 1)).map X).prod * p 0 k *
        ((List.range M).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * q M k' := by
    let X' : ℕ → Module.End ℂ (Fock n) := fun j ↦ if j ≤ M then X j else 1
    have hX' : (List.range (M + 1)).map X = (List.range (M + 1)).map X' :=
      List.map_congr_left fun j hj ↦ (ite_eq_left (by have := List.mem_range.mp hj; omega)).symm
    have hT' : ((List.range (M + 1)).map fun j ↦ (Matrix.of fun k k' ↦ X j * p j k * q j k' :
          Matrix K K (Module.End ℂ (Fock n)))) =
        (List.range (M + 1)).map fun j ↦ (Matrix.of fun k k' ↦ X' j * p j k * q j k' :
          Matrix K K (Module.End ℂ (Fock n))) :=
      List.map_congr_left fun j hj ↦ by
        rw [show X' j = X j from ite_eq_left (by have := List.mem_range.mp hj; omega)]
    rw [hX', hT']
    refine prod_matrix_apply X' q p (fun i j hij k ↦ ?_) M
    by_cases hj : j ≤ M
    · have hd := hC j hj i (by omega) (by omega)
      rw [show X' j = X j from ite_eq_left hj]
      exact ⟨commute_of_mem_evenModeAlgebra (hd.mono_right (hR i)) (hX j) (hq i k),
        commute_of_mem_evenModeAlgebra (hd.mono_right (hS i)) (hX j) (hp i k)⟩
    · rw [show X' j = 1 from ite_eq_right hj]
      exact ⟨.one_left _, .one_left _⟩
  have hentry := (normTrace_list_prod_matrix (M := fun j ↦
    (Matrix.of fun k k' ↦ X j * p j k * q j k' : Matrix K K (Module.End ℂ (Fock n)))) (C := C)
      (M + 1) (fun j _ k k' ↦ mul_mem (mul_mem (mem_evenModeAlgebra_iff.mp (hX j)).1
        (modeAlgebra_mono (hS j) (hp j k))) (modeAlgebra_mono (hR j) (hq j k')))
      fun i hi j hj ↦ hC i (by omega) j (by omega)).2
  have hT : ∀ k, ((List.range (M + 1)).map fun j ↦
        (Matrix.of fun k k' ↦ normTrace n (X j * p j k * q j k') : Matrix K K ℂ)).prod k k =
      normTrace n (((List.range (M + 1)).map X).prod * p 0 k *
        ((List.range M).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod * q M k) := fun k ↦ by
    rw [← hchain]
    exact (congrFun₂ hentry k k).symm
  simp only [hT]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- the operator of the seam in the first cell passes all bonds
  have hB : Commute (p 0 k) ((List.range M).map fun i ↦ ∑ l, q i l * p (i + 1) l).prod := by
    refine Commute.list_prod_right _ _ fun y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' := List.mem_range.mp hi
    refine (commute_of_mem_evenModeAlgebra (S := R i ∪ S (i + 1)) (T := S 0) ?_ ?_ (hp 0 k)).symm
    · refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hRS 0
        · exact (hC i (by omega) 0 (by omega) (by omega)).mono (hR i) (hS 0)
      · exact (hC (i + 1) (by omega) 0 (by omega) (by omega)).mono (hS _) (hS 0)
    · refine sum_mem fun l _ ↦ mem_evenModeAlgebra_iff.mpr ⟨mul_mem
        (modeAlgebra_mono Set.subset_union_left (hq i l))
          (modeAlgebra_mono Set.subset_union_right (hp (i + 1) l)), ?_⟩
      change parity * (q i l * p (i + 1) l) = q i l * p (i + 1) l * parity
      rw [← mul_assoc, hq', smul_mul_assoc, mul_assoc, hp', mul_smul_comm, smul_smul, hε, one_smul,
        mul_assoc]
  have hd : Disjoint (R M) (S 0) := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact hRS 0
    · exact (hC M le_rfl 0 (by omega) (by omega)).mono (hR M) (hS 0)
  rw [mul_eq_smul_mul_of_disjoint hd (hq M k) (hp 0 k) (hε k) (hq' M k) (hp' 0 k), mul_smul_comm,
    map_smul, smul_eq_mul, mul_assoc, ← mul_assoc _ (p 0 k), ← hB.eq]
  simp only [mul_assoc]

end

/-! ### The trace of a product of finite-rank maps -/

/-- The trace of a cyclic product of maps `u_{j} ∘ v_j` factoring through a common space, in terms
of the product of the matrices `v_j ∘ u_{j+1}`. -/
private theorem trace_list_prod_factor (M : ℕ) {A K : Type*} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] [Fintype K] [DecidableEq K] (u : ℕ → (K → ℂ) →ₗ[ℂ] A)
    (v : ℕ → A →ₗ[ℂ] (K → ℂ)) (T : ℕ → Matrix K K ℂ)
    (hT : ∀ j, v j ∘ₗ u (j + 1) = Matrix.mulVecLin (T j)) (P : Module.End ℂ A) (D : Matrix K K ℂ)
    (w : (K → ℂ) →ₗ[ℂ] A) (T' : Matrix K K ℂ) (hw : v M ∘ₗ w = Matrix.mulVecLin T')
    (hP : P ∘ₗ w = w ∘ₗ Matrix.mulVecLin D) (Φ : ℕ → Module.End ℂ A) (hΦ0 : Φ 0 = w ∘ₗ v 0)
    (hΦ : ∀ j < M, Φ (j + 1) = u (j + 1) ∘ₗ v (j + 1)) :
    LinearMap.trace ℂ A (P * ((List.range (M + 1)).map Φ).prod) =
      (D * (((List.range M).map T).prod * T')).trace := by
  have key : ∀ n ≤ M, ((List.range (n + 1)).map Φ).prod =
      w ∘ₗ Matrix.mulVecLin ((List.range n).map T).prod ∘ₗ v n := by
    intro n hn
    induction n with
    | zero =>
      rw [List.prod_range_succ, List.range_zero, List.map_nil, List.prod_nil, one_mul, hΦ0,
        List.map_nil, List.prod_nil, Matrix.mulVecLin_one, LinearMap.id_comp]
    | succ n ih =>
      rw [List.prod_range_succ, ih (by omega), hΦ n (by omega), List.prod_range_succ _ n,
        Matrix.mulVecLin_mul, ← hT]
      rfl
  rw [key M le_rfl]
  change LinearMap.trace ℂ A (P ∘ₗ w ∘ₗ Matrix.mulVecLin ((List.range M).map T).prod ∘ₗ v M) = _
  rw [← LinearMap.comp_assoc, hP, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, LinearMap.comp_assoc, hw, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
  exact Matrix.trace_mulVecLin_eq _

/-! ### The ring formula -/

variable {m n : Type*}

variable (m) in
/-- The conjugation by the parity, `Y ↦ (-1)^F Y (-1)^F`. -/
def parityConj : Module.End ℂ (Module.End ℂ (Fock m)) :=
  LinearMap.mulRight ℂ parity ∘ₗ LinearMap.mulLeft ℂ parity

theorem parityConj_apply (Y : Module.End ℂ (Fock m)) : parityConj m Y = parity * Y * parity :=
  rfl

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The transfer map of a cell with a bond**: `Y ↦ 𝒯_Q(Y X)`, that is
`Σ_k ntr(X p_k Y) q_k` for `Q = Σ_k q_k p_k`. -/
def cellTransfer (R : Set m) (Q X : Module.End ℂ (Fock m)) :
    Module.End ℂ (Module.End ℂ (Fock m)) :=
  cutTransfer R Q ∘ₗ LinearMap.mulRight ℂ X

theorem cellTransfer_apply (R : Set m) (Q X Y : Module.End ℂ (Fock m)) :
    cellTransfer R Q X Y = cutTransfer R Q (Y * X) :=
  rfl

omit [Fintype m] [DecidableEq m] in
theorem parityConj_mul_self : parityConj m * parityConj m = 1 := LinearMap.ext fun Y ↦ by
  change parity * (parity * Y * parity) * parity = Y
  rw [mul_assoc, mul_assoc (parity * Y), parity_mul_self, mul_one, ← mul_assoc, parity_mul_self,
    one_mul]

/-- **The transfer map of a cell of even operators commutes with the conjugation by the parity.** -/
theorem commute_parityConj_cellTransfer {R S : Set m} (hRS : Disjoint R S)
    {Q X : Module.End ℂ (Fock m)} (hQ : Q ∈ evenModeAlgebra (R ∪ S)) (hX : Commute parity X) :
    Commute (parityConj m) (cellTransfer R Q X) := by
  have hc : ∀ {Z : Module.End ℂ (Fock m)}, Commute parity Z → parity * Z * parity = Z :=
    fun h ↦ by rw [h.eq, mul_assoc, parity_mul_self, mul_one]
  refine LinearMap.ext fun Y ↦ ?_
  change parity * cutTransfer R Q (Y * X) * parity = cutTransfer R Q (parity * Y * parity * X)
  rw [← cutTransfer_conj hRS hQ parity_mul_self (fun Z ↦ parity_conj_mem)
    (fun Z ↦ parity_conj_mem), hc (mem_evenModeAlgebra_iff.mp hQ).2, mul_assoc (parity * Y),
    hX.eq]
  simp only [mul_assoc]

/-- A sum over the pairs with first component `j`. -/
private theorem sum_sigma_ite {A : Type*} [AddCommMonoid A] {M : ℕ} {L : ℕ → ℕ} {j : ℕ} (hj : j ≤ M)
    (f : ∀ i, Fin (L i) → A) :
    ∑ k : Σ j : Fin (M + 1), Fin (L j), (if (k.1 : ℕ) = j then f k.1 k.2 else 0) = ∑ k, f j k := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨j, by omega⟩ : Fin (M + 1))]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h)
    simp [this]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The trace of a ring of fermionic cells.** The cells are `M + 1` copies of the modes `m`,
placed by the embeddings `ι_0, …, ι_M`; the bond `j` is placed by `κ_j`, which agrees with `ι_j` on
the modes `S` and with `ι_{j-1}` on the modes `R`, with `ι_{-1} = ι_M`. For even operators `X_j` of
the cells and `Q_j` of the bonds,

`ntr(∏_j ι_j(X_j) ∏_j κ_j(Q_j)) = Tr(Π 𝒯_0 𝒯_1 ⋯ 𝒯_M)`,   `𝒯_j(Y) = 𝒯_{Q_j}(Y X_j)`. -/
theorem normTrace_ring (M : ℕ) {R S : Set m} (hRS : Disjoint R S) {ι κ : ℕ → m ↪ n}
    (hι : ∀ i ≤ M, ∀ j ≤ M, i ≠ j → Disjoint (Set.range (ι i)) (Set.range (ι j)))
    (hκS : ∀ j, ∀ a ∈ S, κ j a = ι j a) (hκR : ∀ j, ∀ a ∈ R, κ (j + 1) a = ι j a)
    (hκ0 : ∀ a ∈ R, κ 0 a = ι M a) {X Q : ℕ → Module.End ℂ (Fock m)}
    (hX : ∀ j, X j ∈ evenModeAlgebra Set.univ) (hQ : ∀ j, Q j ∈ evenModeAlgebra (R ∪ S)) :
    normTrace n (((List.range (M + 1)).map fun j ↦ embedModes (ι j) (X j)).prod *
        ((List.range (M + 1)).map fun j ↦ embedModes (κ j) (Q j)).prod) =
      LinearMap.trace ℂ _ (parityConj m *
        ((List.range (M + 1)).map fun j ↦ cellTransfer R (Q j) (X j)).prod) := by
  choose L q p ε hq hp hε hq' hp' hsum using fun j ↦ exists_cut hRS (hQ j)
  -- a common index set for the decompositions of all bonds
  let K : Type := Σ j : Fin (M + 1), Fin (L j)
  let next : ℕ → ℕ := fun j ↦ if j = M then 0 else j + 1
  let q₁ : ℕ → K → Module.End ℂ (Fock m) := fun j k ↦ if (k.1 : ℕ) = next j then q k.1 k.2 else 0
  let p₁ : ℕ → K → Module.End ℂ (Fock m) := fun j k ↦ if (k.1 : ℕ) = j then p k.1 k.2 else 0
  let ε₁ : K → ℂ := fun k ↦ ε k.1 k.2
  have hq₁ : ∀ j k, q₁ j k ∈ modeAlgebra R := fun j k ↦ by
    simp only [q₁]
    split_ifs
    exacts [hq _ _, zero_mem _]
  have hp₁ : ∀ j k, p₁ j k ∈ modeAlgebra S := fun j k ↦ by
    simp only [p₁]
    split_ifs
    exacts [hp _ _, zero_mem _]
  have hq₁' : ∀ j k, parity * q₁ j k = ε₁ k • (q₁ j k * parity) := fun j k ↦ by
    simp only [q₁, ε₁]
    split_ifs
    exacts [hq' _ _, by simp]
  have hp₁' : ∀ j k, parity * p₁ j k = ε₁ k • (p₁ j k * parity) := fun j k ↦ by
    simp only [p₁, ε₁]
    split_ifs
    exacts [hp' _ _, by simp]
  have hε₁ : ∀ k, ε₁ k * ε₁ k = 1 := fun k ↦ hε _ _
  have hnext : ∀ j ≤ M, next j ≤ M := fun j hj ↦ by
    simp only [next]
    split_ifs <;> omega
  -- the bonds in terms of the decompositions
  have hbond : ∀ i < M, ∑ l : K, embedModes (ι i) (q₁ i l) * embedModes (ι (i + 1)) (p₁ (i + 1) l) =
      embedModes (κ (i + 1)) (Q (i + 1)) := fun i hi ↦ by
    have hn : next i = i + 1 := ite_eq_right (by omega)
    rw [hsum (i + 1), map_sum, ← sum_sigma_ite (M := M) (by omega) fun j k ↦
      embedModes (κ (i + 1)) (q j k * p j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [q₁, p₁, hn]
    split_ifs with h
    · rw [map_mul, embedModes_congr (hκR i) (hq _ _), embedModes_congr (hκS (i + 1)) (hp _ _)]
    · simp
  have hseam : ∑ l : K, embedModes (ι M) (q₁ M l) * embedModes (ι 0) (p₁ 0 l) =
      embedModes (κ 0) (Q 0) := by
    have hn : next M = 0 := ite_eq_left rfl
    rw [hsum 0, map_sum, ← sum_sigma_ite (M := M) (by omega) fun j k ↦
      embedModes (κ 0) (q j k * p j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [q₁, p₁, hn]
    split_ifs with h
    · rw [map_mul, embedModes_congr hκ0 (hq _ _), embedModes_congr (hκS 0) (hp _ _)]
    · simp
  have hring := normTrace_ring_of_cut (n := n) M (X := fun j ↦ embedModes (ι j) (X j))
    (q := fun j k ↦ embedModes (ι j) (q₁ j k)) (p := fun j k ↦ embedModes (ι j) (p₁ j k))
    (ε := ε₁) (R := fun j ↦ ι j '' R) (S := fun j ↦ ι j '' S) (C := fun j ↦ Set.range (ι j))
    (fun j ↦ Set.image_subset_range _ _) (fun j ↦ Set.image_subset_range _ _)
    (fun j ↦ (Set.disjoint_image_iff (ι j).injective).mpr hRS) hι
    (fun j ↦ Set.image_univ (f := ι j) ▸ embedModes_mem_evenModeAlgebra (ι j) (hX j))
    (fun j k ↦ embedModes_mem_modeAlgebra _ (hq₁ j k))
    (fun j k ↦ embedModes_mem_modeAlgebra _ (hp₁ j k)) hε₁
    (fun j k ↦ parity_mul_embedModes _ (hq₁' j k)) (fun j k ↦ parity_mul_embedModes _ (hp₁' j k))
  rw [hseam, List.map_congr_left (g := fun i ↦ embedModes (κ (i + 1)) (Q (i + 1)))
    fun i hi ↦ hbond i (List.mem_range.mp hi)] at hring
  simp only [← map_mul, normTrace_embedModes] at hring
  -- the seam commutes with the other bonds, and comes first in the product
  have hbonds : ((List.range (M + 1)).map fun j ↦ embedModes (κ j) (Q j)).prod =
      ((List.range M).map fun i ↦ embedModes (κ (i + 1)) (Q (i + 1))).prod *
        embedModes (κ 0) (Q 0) := by
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    refine (Commute.list_prod_right _ _ fun y hy ↦ ?_).eq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' := List.mem_range.mp hi
    refine commute_of_mem_evenModeAlgebra (S := κ 0 '' (R ∪ S)) (T := κ (i + 1) '' (R ∪ S)) ?_
      (embedModes_mem_evenModeAlgebra _ (hQ 0))
      (embedModes_mem_modeAlgebra _ (mem_evenModeAlgebra_iff.mp (hQ (i + 1))).1)
    have hdis : ∀ a b (i j : ℕ), i ≤ M → j ≤ M → (a ≠ b ∨ i ≠ j) → ι i a ≠ ι j b := by
      intro a b i j hi hj hab h
      by_cases hij : i = j
      · subst hij
        exact hab.elim (fun h' ↦ h' ((ι i).injective h)) fun h' ↦ h' rfl
      · exact Set.disjoint_left.mp (hι i hi j hj hij) ⟨a, rfl⟩ ⟨b, h.symm⟩
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hne : ∀ x ∈ R, ∀ y ∈ S, x ≠ y := fun x hx y hy h ↦ Set.disjoint_left.mp hRS hx (h ▸ hy)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [hκ0 a ha, hκR i b hb] at hab
      exact hdis b a i M (by omega) le_rfl (.inr (by omega)) hab
    · rw [hκ0 a ha, hκS (i + 1) b hb] at hab
      exact hdis b a (i + 1) M (by omega) le_rfl (.inl (hne a ha b hb).symm) hab
    · rw [hκS 0 a ha, hκR i b hb] at hab
      exact hdis b a i 0 (by omega) (by omega) (.inl (hne b hb a ha)) hab
    · rw [hκS 0 a ha, hκS (i + 1) b hb] at hab
      exact hdis b a (i + 1) 0 (by omega) (by omega) (.inr (by omega)) hab
  rw [hbonds, ← mul_assoc, hring]
  -- the transfer maps factor through the common index set
  let uq : ℕ → (K → ℂ) →ₗ[ℂ] Module.End ℂ (Fock m) := fun j ↦
    ∑ k : K, (LinearMap.proj k).smulRight (q₁ j k)
  let v : ℕ → Module.End ℂ (Fock m) →ₗ[ℂ] (K → ℂ) := fun j ↦
    LinearMap.pi fun k ↦ normTrace m ∘ₗ LinearMap.mulLeft ℂ (p₁ j k) ∘ₗ LinearMap.mulRight ℂ (X j)
  have huq : ∀ j c, uq j c = ∑ k, c k • q₁ j k := fun j c ↦ by simp [uq]
  let T : ℕ → Matrix K K ℂ := fun j ↦ Matrix.of fun k k' ↦ normTrace m (X j * p₁ j k * q₁ j k')
  have hT : ∀ j, v j ∘ₗ uq j = Matrix.mulVecLin (T j) := fun j ↦ by
    refine LinearMap.ext fun c ↦ funext fun k ↦ ?_
    change normTrace m (p₁ j k * (uq j c * X j)) = ∑ k', T j k k' * c k'
    rw [huq, Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_comm, ← mul_assoc,
      normTrace_mul_comm, ← mul_assoc]
    rfl
  have hcell : ∀ i j, j ≤ M → next i = j → cellTransfer R (Q j) (X j) = uq i ∘ₗ v j :=
    fun i j hj hij ↦ by
      refine LinearMap.ext fun Y ↦ ?_
      rw [cellTransfer_apply, hsum j, cutTransfer_apply_eq_sum hRS (hq j) (hp j),
        LinearMap.comp_apply, huq, ← sum_sigma_ite (M := M) hj fun j' k ↦
          normTrace m (p j' k * (Y * X j)) • q j' k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = normTrace m (p₁ j k * (Y * X j)) • q₁ i k
      simp only [q₁, p₁, hij]
      split_ifs <;> simp
  rw [trace_list_prod_factor M (fun j ↦ uq (j - 1)) v T (fun j ↦ hT j) (parityConj m)
    (Matrix.diagonal ε₁) (uq M) (T M) (hT M) ?_ (fun j ↦ cellTransfer R (Q j) (X j))
      (hcell M 0 (by omega) (ite_eq_left rfl))
        fun j hj ↦ hcell j (j + 1) (by omega) (ite_eq_right (by omega))]
  · rw [← List.prod_range_succ, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
  · refine LinearMap.ext fun c ↦ ?_
    change parity * uq M c * parity = uq M (Matrix.diagonal ε₁ *ᵥ c)
    rw [huq, huq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, hq₁', smul_mul_assoc, mul_assoc, parity_mul_self, mul_one,
      smul_smul, Matrix.mulVec_diagonal, mul_comm]

end FermionFock

end LGT

end
