/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HoppingLie
import Mathlib.Algebra.Lie.Classical
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Particle number conserving rotations on a graph with a triangle

For a connected graph that contains a triangle, the rotations `σᵢ⁺ σⱼ⁻ - σᵢ⁻ σⱼ⁺` on the edges
generate the Lie algebra of all antisymmetric real matrices that conserve the particle number, the
direct sum over `k` of `so (D_k)` with `D_k = (card V).choose k` (`ManyBody.lieSpan_pairRot`). In
the sector with `k` particles they generate `so (D_k)` (`ManyBody.lieSpan_sectorRot`).

The ring with one additional bond between next nearest neighbours is an example, for every number
`N ≥ 4` of sites and every `k` (`ManyBody.lieSpan_ring`). For these circuits arXiv:2610.07173v1
(`main.tex`, line 174) finds the full algebra numerically "for all finite systems and sectors
examined".

If the generators are the rotations on *all* pairs of sites, the statement for a sector is
Proposition `prop:universal_so_w` of arXiv:2605.00979v2 (`lie_qc.tex`, line 217). The file
mentions no gauge theory and is to be moved to QICLean.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairRot_swap (i j : V) : pairRot j i = -pairRot i j := by
  rw [pairRot, pairRot, Finset.pair_comm j i, localRot, unitRot_swap]

/-- **All number conserving rotations** are generated on a connected graph with a triangle. -/
theorem isFullOn_univ {𝔤 : LieSubalgebra ℝ (Matrix (Finset V) (Finset V) ℝ)} {G : SimpleGraph V}
    (hG : G.Connected) (h𝔤 : ∀ i j, G.Adj i j → pairRot i j ∈ 𝔤) {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) : IsFullOn 𝔤 Finset.univ := by
  have h0 : IsFullOn 𝔤 {a, b, c} := by
    refine .triangle (Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩) ?_
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hij
        | exact h𝔤 _ _ (by assumption)
        | exact h𝔤 _ _ (SimpleGraph.Adj.symm (by assumption))
  have key : ∀ n : ℕ, ∀ K : Finset V, 3 ≤ K.card → IsFullOn 𝔤 K → (Finset.univ \ K).card = n →
      IsFullOn 𝔤 Finset.univ := by
    intro n
    induction n with
    | zero =>
      intro K _ hK hn
      have h1 : Finset.univ ⊆ K := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
      rwa [Finset.univ_subset_iff.1 h1] at hK
    | succ n ih =>
      intro K h3 hK hn
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (Finset.univ \ K).card by lia)
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (show 0 < K.card by lia)
      obtain ⟨w⟩ := hG.preconnected z y
      obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (K : Set V) hz
        (by simpa using hy)
      have hx : d.snd ∉ K := hd2
      refine ih (insert d.snd K) (h3.trans (Finset.card_le_card (Finset.subset_insert _ _)))
        (hK.add_site h3 hd1 hx (h𝔤 _ _ d.adj)) ?_
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simpa using hx), hn]
      rfl
  refine key _ _ (le_of_eq (Finset.card_eq_three.2 ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩).symm)
    h0 rfl

/-! ### The number conserving antisymmetric matrices -/

variable (V) in
/-- **The antisymmetric real matrices that conserve the particle number**. -/
def numberLie : LieSubalgebra ℝ (Matrix (Finset V) (Finset V) ℝ) where
  carrier := {A | Aᵀ = -A ∧ ∀ S T, S.card ≠ T.card → A S T = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨by rw [Matrix.transpose_add, h1, h3, neg_add], fun S T h ↦ ?_⟩
    rw [Matrix.add_apply, h2 S T h, h4 S T h, add_zero]
  smul_mem' := by
    rintro r A ⟨h1, h2⟩
    refine ⟨by rw [Matrix.transpose_smul, h1, smul_neg], fun S T h ↦ ?_⟩
    rw [Matrix.smul_apply, h2 S T h, smul_zero]
  lie_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, fun S T h ↦ ?_⟩
    · rw [LieRing.of_associative_ring_bracket, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_mul, h1, h3, neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.mul_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro U _
        by_cases hU : S.card = U.card
        · rw [h2 U T (hU ▸ h), mul_zero]
        · rw [h4 S U hU, zero_mul]
      · intro U _
        by_cases hU : S.card = U.card
        · rw [h4 U T (hU ▸ h), mul_zero]
        · rw [h2 S U hU, zero_mul]

theorem mem_numberLie_iff (A : Matrix (Finset V) (Finset V) ℝ) :
    A ∈ numberLie V ↔ Aᵀ = -A ∧ ∀ S T, S.card ≠ T.card → A S T = 0 := Iff.rfl

theorem pairRot_apply {i j : V} (hij : i ≠ j) (S T : Finset V) :
    pairRot i j S T =
      (if i ∈ S ∧ j ∉ S ∧ i ∉ T ∧ j ∈ T ∧ S \ {i, j} = T \ {i, j} then 1 else 0) -
        if j ∈ S ∧ i ∉ S ∧ j ∉ T ∧ i ∈ T ∧ S \ {i, j} = T \ {i, j} then 1 else 0 := by
  have h : ∀ (k l : V) (U : Finset V), k ≠ l → (U ∩ {k, l} = {k} ↔ k ∈ U ∧ l ∉ U) := by
    intro k l U hkl
    constructor
    · intro h
      have h1 := Finset.ext_iff.1 h k
      have h2 := Finset.ext_iff.1 h l
      grind
    · rintro ⟨h1, h2⟩; grind
  have h' : ∀ U : Finset V, (U ∩ {i, j} = {j} ↔ j ∈ U ∧ i ∉ U) := fun U ↦ by
    rw [Finset.pair_comm]; exact h j i U hij.symm
  rw [pairRot, localRot, unitRot, Matrix.sub_apply, localUnit, localUnit]
  simp only [h i j _ hij, h']
  congr 1 <;> refine if_congr (by tauto) rfl rfl

theorem pairRot_mem_numberLie {i j : V} (hij : i ≠ j) : pairRot i j ∈ numberLie V := by
  have hc : ∀ {S T : Finset V} {k l : V}, k ≠ l → k ∈ S → l ∉ S → k ∉ T → l ∈ T →
      S \ {k, l} = T \ {k, l} → S.card = T.card := by
    intro S T k l hkl h1 h2 h3 h4 h5
    have h6 : S.erase k = T.erase l := by
      rw [show S.erase k = S \ {k, l} by grind, show T.erase l = T \ {k, l} by grind, h5]
    rw [← Finset.card_erase_add_one h1, ← Finset.card_erase_add_one h4, h6]
  refine ⟨?_, fun S T h ↦ ?_⟩
  · ext S T
    rw [Matrix.transpose_apply, Matrix.neg_apply, pairRot_apply hij, pairRot_apply hij, neg_sub]
    congr 1 <;> refine if_congr ?_ rfl rfl <;> constructor <;>
      (rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h4, h3, h2, h1, h5.symm⟩)
  · rw [pairRot_apply hij, ite_eq_right, ite_eq_right, sub_zero]
    · rintro ⟨h1, h2, h3, h4, h5⟩
      rw [Finset.pair_comm] at h5
      exact h (hc hij.symm h1 h2 h3 h4 h5)
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact h (hc hij h1 h2 h3 h4 h5)

/-- The rotations on the edges of a graph. -/
def edgeRot (G : SimpleGraph V) : Set (Matrix (Finset V) (Finset V) ℝ) :=
  {A | ∃ i j, G.Adj i j ∧ A = pairRot i j}

/-- **The rotations on the edges of a connected graph with a triangle generate all antisymmetric
real matrices that conserve the particle number**, for all particle numbers at the same time. -/
theorem lieSpan_pairRot {G : SimpleGraph V} (hG : G.Connected) {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) :
    LieSubalgebra.lieSpan ℝ (Matrix (Finset V) (Finset V) ℝ) (edgeRot G) = numberLie V := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_) fun A hA ↦ ?_
  · rintro _ ⟨i, j, h, rfl⟩
    exact pairRot_mem_numberLie h.ne
  · have hF := isFullOn_univ (𝔤 := LieSubalgebra.lieSpan ℝ _ (edgeRot G)) hG
      (fun i j h ↦ LieSubalgebra.subset_lieSpan ⟨i, j, h, rfl⟩) hab hbc hac
    obtain ⟨h1, h2⟩ := (mem_numberLie_iff A).1 hA
    have h3 : A = ∑ S : Finset V, ∑ T : Finset V, (2⁻¹ * A S T) • localRot Finset.univ S T := by
      ext S T
      have hsd : ∀ U : Finset V, U \ Finset.univ = ∅ := fun U ↦
        Finset.sdiff_eq_empty_iff_subset.2 (Finset.subset_univ U)
      have h4 : A T S = -A S T := congrFun (congrFun h1 S) T
      simp only [Matrix.sum_apply, Matrix.smul_apply, localRot, unitRot, Matrix.sub_apply,
        localUnit, Finset.inter_univ, hsd, and_true, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single S (fun U _ h ↦ Finset.sum_eq_zero fun W _ ↦ by simp [h.symm])
        (by simp), Finset.sum_eq_single T (fun W _ h ↦ by simp [h.symm]) (by simp),
        Finset.sum_eq_single T (fun U _ h ↦ Finset.sum_eq_zero fun W _ ↦ by simp [h.symm])
        (by simp), Finset.sum_eq_single S (fun W _ h ↦ by simp [h.symm]) (by simp), h4]
      simp; ring
    rw [h3]
    refine Submodule.sum_mem (LieSubalgebra.lieSpan ℝ _ (edgeRot G)).toSubmodule fun S _ ↦
      Submodule.sum_mem _ fun T _ ↦ ?_
    by_cases hc : S.card = T.card
    · exact Submodule.smul_mem _ _ (hF S (Finset.subset_univ S) T (Finset.subset_univ T) hc)
    · rw [h2 S T hc, mul_zero, zero_smul]
      exact Submodule.zero_mem _

/-! ### A sector -/

/-- The configurations with `k` particles. -/
abbrev Sector (V : Type*) (k : ℕ) : Type _ := {S : Finset V // S.card = k}

/-- The rotations on the edges, restricted to the sector with `k` particles. -/
def sectorRot (G : SimpleGraph V) (k : ℕ) : Set (Matrix (Sector V k) (Sector V k) ℝ) :=
  {A | ∃ i j, G.Adj i j ∧ A = (pairRot i j).submatrix Subtype.val Subtype.val}

/-- **In every sector the rotations on the edges of a connected graph with a triangle generate the
full orthogonal Lie algebra.** -/
theorem lieSpan_sectorRot {G : SimpleGraph V} (hG : G.Connected) {a b c : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) (k : ℕ) :
    LieSubalgebra.lieSpan ℝ (Matrix (Sector V k) (Sector V k) ℝ) (sectorRot G k) =
      LieAlgebra.Orthogonal.so (Sector V k) ℝ := by
  have hmul : ∀ A ∈ numberLie V, ∀ B : Matrix (Finset V) (Finset V) ℝ,
      (A * B).submatrix (Subtype.val : Sector V k → _) (Subtype.val : Sector V k → _) =
        A.submatrix (Subtype.val : Sector V k → _) (Subtype.val : Sector V k → _) *
          B.submatrix Subtype.val Subtype.val := by
    intro A hA B
    ext S T
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun U : Finset V ↦ U.card = k)),
      Finset.sum_subtype _ (p := fun U : Finset V ↦ U.card = k) (by simp)]
    · rfl
    · intro U _ hU
      have hne : S.1.card ≠ U.card := by
        rw [S.2]; exact fun h ↦ hU (by simp [h])
      rw [hA.2 S.1 U hne, zero_mul]
  have hlie : ∀ A ∈ numberLie V, ∀ B ∈ numberLie V,
      ⁅A, B⁆.submatrix (Subtype.val : Sector V k → _) (Subtype.val : Sector V k → _) =
        ⁅A.submatrix (Subtype.val : Sector V k → _) (Subtype.val : Sector V k → _),
          B.submatrix Subtype.val Subtype.val⁆ := by
    intro A hA B hB
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket,
      ← hmul A hA B, ← hmul B hB A]
    rfl
  refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_) fun A hA ↦ ?_
  · rintro _ ⟨i, j, h, rfl⟩
    rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so, Matrix.transpose_submatrix,
      (pairRot_mem_numberLie h.ne).1]
    rfl
  · rw [LieAlgebra.Orthogonal.mem_so] at hA
    let B : Matrix (Finset V) (Finset V) ℝ := fun S T ↦
      if h : S.card = k ∧ T.card = k then A ⟨S, h.1⟩ ⟨T, h.2⟩ else 0
    have hB : B ∈ numberLie V := by
      refine ⟨?_, fun S T h ↦ ?_⟩
      · ext S T
        rw [Matrix.transpose_apply, Matrix.neg_apply]
        by_cases h : S.card = k ∧ T.card = k
        · simp only [B, h, and_self, dite_true]
          exact congrFun (congrFun hA ⟨S, h.1⟩) ⟨T, h.2⟩
        · rw [show B S T = 0 from dite_eq_right h, neg_zero]
          exact dite_eq_right fun h' ↦ h h'.symm
      · exact dite_eq_right fun h' ↦ h (h'.1.trans h'.2.symm)
    have hBA : B.submatrix Subtype.val Subtype.val = A := by
      ext S T
      exact dite_eq_left ⟨S.2, T.2⟩
    rw [← hBA]
    rw [← lieSpan_pairRot hG hab hbc hac] at hB
    have key : ∀ C ∈ LieSubalgebra.lieSpan ℝ (Matrix (Finset V) (Finset V) ℝ) (edgeRot G),
        C ∈ numberLie V ∧ C.submatrix Subtype.val Subtype.val ∈
          LieSubalgebra.lieSpan ℝ (Matrix (Sector V k) (Sector V k) ℝ) (sectorRot G k) := by
      intro C hC
      induction hC using LieSubalgebra.lieSpan_induction with
      | mem x hx =>
        obtain ⟨i, j, h, rfl⟩ := hx
        exact ⟨pairRot_mem_numberLie h.ne, LieSubalgebra.subset_lieSpan ⟨i, j, h, rfl⟩⟩
      | zero => exact ⟨LieSubalgebra.zero_mem _, LieSubalgebra.zero_mem _⟩
      | add x y _ _ hx hy =>
        exact ⟨LieSubalgebra.add_mem _ hx.1 hy.1, LieSubalgebra.add_mem _ hx.2 hy.2⟩
      | smul r x _ hx =>
        exact ⟨LieSubalgebra.smul_mem _ r hx.1, LieSubalgebra.smul_mem _ r hx.2⟩
      | lie x y _ _ hx hy =>
        refine ⟨LieSubalgebra.lie_mem _ hx.1 hy.1, ?_⟩
        rw [hlie x hx.1 y hy.1]
        exact LieSubalgebra.lie_mem _ hx.2 hy.2
    exact (key B hB).2

/-! ### The ring -/

/-- **The ring of `N = n + 4` sites with one bond between next nearest neighbours**: in every sector
the rotations on the bonds generate the full orthogonal Lie algebra. -/
theorem lieSpan_ring (n k : ℕ) (i : Fin (n + 4)) :
    LieSubalgebra.lieSpan ℝ (Matrix (Sector (Fin (n + 4)) k) (Sector (Fin (n + 4)) k) ℝ)
        (sectorRot (SimpleGraph.cycleGraph (n + 4) ⊔ SimpleGraph.edge i (i + 2)) k) =
      LieAlgebra.Orthogonal.so (Sector (Fin (n + 4)) k) ℝ := by
  have h2 : i ≠ i + 2 := by
    intro h
    have h' : (2 : Fin (n + 4)) = 0 := by simpa using h.symm
    have h3 : ((2 : Fin (n + 4)) : ℕ) = 2 := Nat.mod_eq_of_lt (by lia)
    rw [h'] at h3
    exact absurd h3 (by simp)
  refine lieSpan_sectorRot (a := i) (b := i + 1) (c := i + 2)
    ((SimpleGraph.connected_cycleGraph_add_one (n := n + 3)).mono le_sup_left)
    (Or.inl ?_) (Or.inl ?_) (Or.inr ?_) k
  · rw [SimpleGraph.cycleGraph_adj]; right; simp
  · rw [SimpleGraph.cycleGraph_adj]; right
    rw [add_sub_add_left_eq_sub]
    apply Fin.ext
    simp only [Fin.sub_def, Fin.val_one, show ((2 : Fin (n + 4)) : ℕ) = 2 from
      Nat.mod_eq_of_lt (by lia)]
    rw [show n + 4 - 1 + 2 = 1 + (n + 4) by lia, Nat.add_mod_right, Nat.mod_eq_of_lt (by lia)]
  · rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, h2⟩

omit [DecidableEq V] in
/-- The dimension of the sector with `k` particles. -/
theorem card_sector (k : ℕ) : Fintype.card (Sector V k) = (Fintype.card V).choose k := by
  rw [Fintype.card_finset_len]

end ManyBody
