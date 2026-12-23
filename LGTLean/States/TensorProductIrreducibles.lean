/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import LGTLean.States.CompactReducibility
import LGTLean.States.InvariantDecomposition

/-!
# Commuting projective representations and tensor products of irreducibles

Let `L` and `R` be unitary projective representations of a group `G` on `ℂ^d`, or continuous
projective representations of a compact group, for instance any projective representations of a
finite group with the discrete topology, with multipliers `γ'` and `γ`, and `W` a subspace
invariant under both on which they commute. Then `(g, h) ↦ L(g) R(h)` is a projective
representation of `G × G` on `W` with multiplier `γ' × γ`, and `W = ⊕_k ℂ^{l_k} ⊗ ℂ^{r_k}`, with
a basis `b_{k,m,n}` on which `L = ⊕_k D^{l_k} ⊗ 1` and `R = ⊕_k 1 ⊗ D^{r_k}`, every `D^{l_k}` and
`D^{r_k}` an irreducible projective representation with the multiplier `γ'`, resp. `γ`
(`ProjectiveRepresentation.TensorDecomposition`). These are the two facts that the proof of
Proposition `prop:HBsturct` of arXiv:1708.00362v2 (lines 1940–1949) quotes from the literature:
complete reducibility of projective representations of `G × G`, and the description of the
irreducible ones as tensor products.

* **Complete reducibility**: invariant subspaces of `W` have invariant complements in `W`
  (`Matrix.HasComplementsIn`). For unitary `L` and `R` the orthogonal complement serves. For a
  compact group (`hasComplementsIn_of_continuous`), a projection onto `S` is averaged against the
  normalized Haar measure, first over `L`, then over `R`; the multipliers cancel in each
  conjugation (`ProjectiveRepresentation.conj_mul`), and the kernel of the average in `W` is an
  invariant complement.
* **Irreducibles are tensor products** (`exists_tensor_basis_of_minimal`): in a jointly
  irreducible `S`, take a subspace on which `R` acts by an irreducible `D^r`. On the space `ℳ` of
  matrices `T` with `R(h) T = T D^r(h)` and columns in `S`, `L` acts by left multiplication; take a
  subspace of `ℳ`, with basis `T_m`, on which it acts by an irreducible `D^l`. The columns
  `T_m e_n` are linearly independent by Burnside's theorem for `D^r` (`Matrix.burnside_matrix`):
  for every matrix `P` there is `Q` with `Q T_m = T_m P` for all `m`. Their span is jointly
  invariant, hence `S`.
* The induction on the dimension is `Matrix.exists_basis_of_hasComplementsIn`.

The representations of the source are unitary (lines 457–463), and
`ProjectiveRepresentation.exists_tensor_decomposition_of_unitary` has its hypotheses, for any
group. **Scope restriction (continuous representations):**
`ProjectiveRepresentation.exists_tensor_decomposition_of_continuous` takes `L` and `R`
continuous as maps to the invertible matrices in place of unitary, for a compact group; the
source allows finite or compact Lie groups (line 446) and requires the multipliers of a compact
Lie group to be continuous (line 456). See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

This file mentions no gauge theory; it belongs in QICLean next to `ProjectiveRepresentation`, and
moves there with `LGTLean.States.InvariantDecomposition`.

## Main definitions

* `ProjectiveRepresentation.TensorDecomposition` — the decomposition of `W`.

## Main results

* `ProjectiveRepresentation.val_inv_mul`, `ProjectiveRepresentation.conj_mul` — inverses and
  conjugation for a projective representation.
* `ProjectiveRepresentation.exists_tensor_decomposition_of_unitary`,
  `ProjectiveRepresentation.exists_tensor_decomposition_of_continuous` — the decomposition of `W`,
  for unitary representations of any group and for a compact group.
-/

open Matrix Module
open scoped Kronecker

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {γ : ScalarCocycle G} {D₁ : ℕ}

/-- The inverse of a projective representation: `X(gh)⁻¹ = γ(g, h) X(h)⁻¹ X(g)⁻¹`. -/
theorem val_inv_mul (X : ProjectiveRepresentation (D := D₁) γ) (g h : G) :
    (↑(X.X (g * h))⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) =
      (γ (g, h) : ℂ) • ((↑(X.X h)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) *
        (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)) := by
  refine (Units.eq_inv_of_mul_eq_one_right ?_).symm
  rw [Matrix.smul_mul, ← Matrix.mul_smul, ← X.map_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ), Units.inv_mul, Matrix.one_mul,
    Units.inv_mul]

/-- The identity of a projective representation is a scalar: `X(1) = γ(1, 1)`. -/
theorem val_one (X : ProjectiveRepresentation (D := D₁) γ) :
    (X.X 1 : Matrix (Fin D₁) (Fin D₁) ℂ) = (γ (1, 1) : ℂ) • 1 := by
  have h := X.map_mul 1 1
  rw [mul_one] at h
  calc (X.X 1 : Matrix (Fin D₁) (Fin D₁) ℂ) = X.X 1 * X.X 1 * ↑(X.X 1)⁻¹ := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [h, Matrix.smul_mul, Units.mul_inv]

/-- **Conjugation by a projective representation is an action:**
`X(gh) M X(gh)⁻¹ = X(g) (X(h) M X(h)⁻¹) X(g)⁻¹`, since the multipliers cancel. -/
theorem conj_mul (X : ProjectiveRepresentation (D := D₁) γ) (g h : G)
    (M : Matrix (Fin D₁) (Fin D₁) ℂ) :
    (X.X (g * h) : Matrix (Fin D₁) (Fin D₁) ℂ) * M *
        (↑(X.X (g * h))⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) =
      (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) * ((X.X h : Matrix (Fin D₁) (Fin D₁) ℂ) * M *
        (↑(X.X h)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ)) *
        (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) := by
  rw [val_inv_mul, Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.smul_mul, ← X.map_mul]
  simp only [Matrix.mul_assoc]

/-- The inverse of a projective representation preserves its invariant subspaces: `X(g)⁻¹` is a
multiple of `X(g⁻¹)`. -/
theorem inv_mulVec_mem (X : ProjectiveRepresentation (D := D₁) γ) {S : Submodule ℂ (Fin D₁ → ℂ)}
    (hS : ∀ g, ∀ v ∈ S, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) *ᵥ v ∈ S) (g : G) {v : Fin D₁ → ℂ}
    (hv : v ∈ S) : (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) *ᵥ v ∈ S := by
  have h := X.val_inv_mul g⁻¹ g
  have h1 : (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) =
      (((γ (g⁻¹, g) * γ (1, 1) : ℂˣ) : ℂ))⁻¹ • (X.X g⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) := by
    rw [eq_inv_smul_iff₀ (Units.ne_zero _)]
    have h2 := X.map_mul g⁻¹ g
    rw [inv_mul_cancel, val_one, smul_smul] at h2
    calc _ = (X.X g⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * X.X g * ↑(X.X g)⁻¹ := by
          rw [h2, Matrix.smul_mul, Matrix.one_mul, Units.val_mul]
      _ = _ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h1, smul_mulVec]
  exact S.smul_mem _ (hS _ _ hv)

/-- Conjugation by a continuous projective representation is continuous. -/
theorem continuous_conj [TopologicalSpace G] (X : ProjectiveRepresentation (D := D₁) γ)
    (hX : Continuous X.X) (M : Matrix (Fin D₁) (Fin D₁) ℂ) :
    Continuous fun g ↦ (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) * M *
      (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) :=
  ((Units.continuous_val.comp hX).matrix_mul continuous_const).matrix_mul
    (Units.continuous_coe_inv.comp hX)

end ProjectiveRepresentation

/-! ### An irreducible representation of `G × G` is a tensor product -/

namespace Matrix

section Kronecker

variable {m n V : Type*} [Fintype m] [Fintype n] [AddCommGroup V] [Module ℂ V]

private theorem sum_kronecker_one_smul [DecidableEq n] (A : Matrix m m ℂ) (f : m × n → V) (i : m)
    (j : n) : ∑ q, (A ⊗ₖ (1 : Matrix n n ℂ)) q (i, j) • f q = ∑ i', A i' i • f (i', j) := by
  have h : ∀ i' j', (A ⊗ₖ (1 : Matrix n n ℂ)) (i', j') (i, j) =
      A i' i * (1 : Matrix n n ℂ) j' j := fun _ _ ↦ rfl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦
    (Finset.sum_eq_single j (fun j' _ hj ↦ ?_) fun hj ↦ (hj (Finset.mem_univ j)).elim).trans ?_
  · rw [h, one_apply_ne hj, mul_zero, zero_smul]
  · rw [h, one_apply_eq, mul_one]

private theorem sum_one_kronecker_smul [DecidableEq m] (A : Matrix n n ℂ) (f : m × n → V) (i : m)
    (j : n) : ∑ q, ((1 : Matrix m m ℂ) ⊗ₖ A) q (i, j) • f q = ∑ j', A j' j • f (i, j') := by
  have h : ∀ i' j', ((1 : Matrix m m ℂ) ⊗ₖ A) (i', j') (i, j) =
      (1 : Matrix m m ℂ) i' i * A j' j := fun _ _ ↦ rfl
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j' _ ↦
    (Finset.sum_eq_single i (fun i' _ hi ↦ ?_) fun hi ↦ (hi (Finset.mem_univ i)).elim).trans ?_
  · rw [h, one_apply_ne hi, zero_mul, zero_smul]
  · rw [h, one_apply_eq, one_mul]

end Kronecker

/-- **An irreducible representation of `G × G` is a tensor product.** Let `S ≠ 0` be invariant
under two families `L` and `R` that commute on `S`, with no invariant subspace other than `0`
and `S`. Then `S ≅ ℂ^l ⊗ ℂ^r` with `L = D^l ⊗ 1` and `R = 1 ⊗ D^r`, both irreducible. The proof
uses neither a group structure nor finiteness. -/
private theorem exists_tensor_basis_of_minimal {G ι : Type*} [Fintype ι] {L R : G → Matrix ι ι ℂ}
    {S : Submodule ℂ (ι → ℂ)} (hL : ∀ g, ∀ v ∈ S, L g *ᵥ v ∈ S) (hR : ∀ g, ∀ v ∈ S, R g *ᵥ v ∈ S)
    (hcomm : ∀ g h, ∀ v ∈ S, L g *ᵥ (R h *ᵥ v) = R h *ᵥ (L g *ᵥ v)) (hS0 : S ≠ ⊥)
    (hmin : ∀ S' ≤ S, (∀ x, ∀ v ∈ S', Sum.elim L R x *ᵥ v ∈ S') → S' = ⊥ ∨ S' = S) :
    ∃ (l r : ℕ) (Dl : G → Matrix (Fin l) (Fin l) ℂ) (Dr : G → Matrix (Fin r) (Fin r) ℂ)
      (b : Fin l × Fin r → ι → ℂ), IsIrreducibleAction Dl ∧ IsIrreducibleAction Dr ∧ 0 < l ∧
      0 < r ∧ LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = S ∧
      (∀ g p, L g *ᵥ b p = ∑ q, (Dl g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) q p • b q) ∧
      ∀ g p, R g *ᵥ b p = ∑ q, ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ Dr g) q p • b q := by
  classical
  obtain ⟨r, u, Dr, hr, huli, huS, hDr, hRu⟩ :=
    exists_irreducible_family (fun h ↦ (R h).mulVecLin) S hR hS0
  -- The multiplicity space.
  have hcol : ∀ (M : Matrix ι ι ℂ) (T : Matrix ι (Fin r) ℂ) n, (M * T).col n = M *ᵥ T.col n :=
    fun M T n ↦ by ext; simp [Matrix.mul_apply, mulVec, dotProduct]
  let ℳ : Submodule ℂ (Matrix ι (Fin r) ℂ) :=
    { carrier := {T | (∀ h, R h * T = T * Dr h) ∧ ∀ n, T.col n ∈ S}
      add_mem' := fun hT hT' ↦ ⟨fun h ↦ by rw [Matrix.mul_add, Matrix.add_mul, hT.1, hT'.1],
        fun n ↦ S.add_mem (hT.2 n) (hT'.2 n)⟩
      zero_mem' := ⟨fun h ↦ by simp, fun n ↦ S.zero_mem⟩
      smul_mem' := fun c T hT ↦ ⟨fun h ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hT.1],
        fun n ↦ S.smul_mem c (hT.2 n)⟩ }
  have hℳL : ∀ g, ∀ T ∈ ℳ, mulLeftLinearMap (Fin r) ℂ (L g) T ∈ ℳ := fun g T hT ↦ by
    change (∀ h, R h * (L g * T) = L g * T * Dr h) ∧ ∀ n, (L g * T).col n ∈ S
    refine ⟨fun h ↦ ?_, fun n ↦ by rw [hcol]; exact hL g _ (hT.2 n)⟩
    rw [Matrix.mul_assoc, ← hT.1 h]
    refine Matrix.ext_col fun n ↦ ?_
    rw [hcol, hcol, hcol, hcol, hcomm g h _ (hT.2 n)]
  have hℳ0 : ℳ ≠ ⊥ := fun h ↦ huli.ne_zero ⟨0, hr⟩ <| by
    have hT₀ : (of fun i n ↦ u n i : Matrix ι (Fin r) ℂ) ∈ ℳ := by
      refine ⟨fun h ↦ Matrix.ext_col fun n ↦ (hcol _ _ n).trans ((hRu h n).trans ?_), huS⟩
      ext i
      simp [Matrix.mul_apply, mul_comm]
    rw [h, Submodule.mem_bot] at hT₀
    exact funext fun i ↦ congrFun (congrFun hT₀ i) _
  obtain ⟨l, T, Dl, hl, hTli, hTℳ, hDl, hLT⟩ :=
    exists_irreducible_family (fun g ↦ mulLeftLinearMap (Fin r) ℂ (L g)) ℳ hℳL hℳ0
  let b : Fin l × Fin r → ι → ℂ := fun p ↦ (T p.1).col p.2
  have hLb : ∀ g p, L g *ᵥ b p =
      ∑ q, (Dl g ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) q p • b q := fun g p ↦ by
    have h : L g * T p.1 = ∑ m, Dl g m p.1 • T m := hLT g p.1
    rw [← hcol, h, sum_kronecker_one_smul]
    ext i
    simp [b, Matrix.sum_apply]
  have hRb : ∀ h p, R h *ᵥ b p =
      ∑ q, ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ Dr h) q p • b q := fun h p ↦ by
    rw [← hcol, (hTℳ p.1).1 h, sum_one_kronecker_smul]
    ext i
    simp [b, Matrix.mul_apply, mul_comm]
  -- Linear independence of the columns, by Burnside's theorem for `D^r`.
  have hall : ∀ P : Matrix (Fin r) (Fin r) ℂ, ∃ Q : Matrix ι ι ℂ, ∀ j, Q * T j = T j * P := by
    intro P
    have : NeZero r := ⟨hr.ne'⟩
    have hP : P ∈ algSpan Dr := by rw [burnside_matrix Dr hDr]; exact Algebra.mem_top
    induction hP using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨h, rfl⟩ := h; exact ⟨R h, fun j ↦ (hTℳ j).1 h⟩
    | algebraMap c =>
      exact ⟨algebraMap ℂ _ c, fun j ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ h h' =>
      obtain ⟨⟨Q, hQ⟩, Q', hQ'⟩ := And.intro h h'
      exact ⟨Q + Q', fun j ↦ by rw [Matrix.add_mul, Matrix.mul_add, hQ, hQ']⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨⟨Q, hQ⟩, Q', hQ'⟩ := And.intro h h'
      exact ⟨Q * Q', fun j ↦ by
        rw [Matrix.mul_assoc, hQ', ← Matrix.mul_assoc, hQ, Matrix.mul_assoc]⟩
  have hbli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha p
    refine Fintype.linearIndependent_iff.1 hTli (fun j ↦ a (j, p.2))
      (Matrix.ext_col fun n₀ ↦ ?_) p.1
    obtain ⟨Q, hQ⟩ := hall (Matrix.single n₀ p.2 1)
    have hQb : ∀ j n, Q *ᵥ b (j, n) = if n = p.2 then b (j, n₀) else 0 := fun j n ↦ by
      rw [show b (j, n) = (T j).col n from rfl, ← hcol, hQ]
      ext x
      split_ifs with hn
      · simp [b, hn, Matrix.mul_apply, single_apply]
      · simp [Matrix.mul_apply, Ne.symm hn]
    calc (∑ j, a (j, p.2) • T j).col n₀ = Q *ᵥ ∑ p, a p • b p := by
          simp only [mulVec_sum, mulVec_smul, hQb, Fintype.sum_prod_type, smul_ite, smul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ext x
          simp [b, Matrix.sum_apply]
      _ = _ := by rw [ha, mulVec_zero]; rfl
  refine ⟨l, r, Dl, Dr, b, hDl, hDr, hl, hr, hbli, ?_, hLb, hRb⟩
  refine (hmin _ (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact (hTℳ p.1).2 p.2))
    ?_).resolve_left fun h ↦ hbli.ne_zero (⟨0, hl⟩, ⟨0, hr⟩) ?_
  · rintro (g | g) v hv
    · exact apply_mem_span_range (A := (L g).mulVecLin) (hLb g) hv
    · exact apply_mem_span_range (A := (R g).mulVecLin) (hRb g) hv
  · rw [← Submodule.mem_bot ℂ, ← h]
    exact Submodule.subset_span ⟨_, rfl⟩

end Matrix

namespace ProjectiveRepresentation

variable {G : Type} [Group G] {d : ℕ} {γ γ' : ScalarCocycle G}

/-! ### Complements for a compact group -/

section Averaging

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Averaging a projection over a compact group.** Let `P` be a projection onto a subspace `S`
invariant under a continuous projective representation `X`, and `S ≤ V` with `V` invariant. The
Haar average `Q = ∫ X(g) P X(g)⁻¹ dg` is a projection onto `S` that commutes with `X`, and it
commutes on `V` with every matrix that preserves `V` and commutes on `V` with `X` and `P`. -/
private theorem exists_averaged_projection (X : ProjectiveRepresentation (D := d) γ)
    (hX : Continuous X.X) {S V : Submodule ℂ (Fin d → ℂ)}
    (hS : ∀ g, ∀ v ∈ S, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ S)
    (hV : ∀ g, ∀ v ∈ V, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ V) (hSV : S ≤ V)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : ∀ v, P *ᵥ v ∈ S) (hP1 : ∀ v ∈ S, P *ᵥ v = v) :
    ∃ Q : Matrix (Fin d) (Fin d) ℂ, (∀ v, Q *ᵥ v ∈ S) ∧ (∀ v ∈ S, Q *ᵥ v = v) ∧
      (∀ g v, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ (Q *ᵥ v) =
        Q *ᵥ ((X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v)) ∧
      ∀ A : Matrix (Fin d) (Fin d) ℂ, (∀ v ∈ V, A *ᵥ v ∈ V) →
        (∀ g, ∀ v ∈ V, A *ᵥ ((X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) =
          (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ (A *ᵥ v)) →
        (∀ v ∈ V, A *ᵥ (P *ᵥ v) = P *ᵥ (A *ᵥ v)) → ∀ v ∈ V, A *ᵥ (Q *ᵥ v) = Q *ᵥ (A *ᵥ v) := by
  borelize G
  obtain ⟨μ, _, _⟩ := MeasureTheory.exists_isProbabilityMeasure_isMulLeftInvariant (G := G)
  have hc := X.continuous_conj hX P
  refine ⟨conjAverage μ (fun g ↦ (X.X g : Matrix (Fin d) (Fin d) ℂ))
    (fun g ↦ (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ)) P, conjAverage_mulVec_mem hc hS hP,
    fun v hv ↦ ?_, fun g v ↦ ?_, fun A hA hAX hAP v hv ↦ ?_⟩
  · rw [conjAverage_mulVec_of_mem hc (fun g _ ↦ X.inv_mulVec_mem hS g) (fun _ ↦ Units.mul_inv _)
      (c := 1) (fun v hv ↦ by rw [hP1 v hv, one_smul]) hv, one_smul]
  · rw [mulVec_mulVec, mulVec_mulVec,
      mul_conjAverage hc (fun g h ↦ X.conj_mul g h P) g (Units.inv_mul _)]
  · have hAX' : ∀ g, A *ᵥ ((↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) =
        (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ (A *ᵥ v) := fun g ↦ by
      have h1 : ∀ w, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) = w := fun w ↦ by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      have h2 : ∀ w, (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ w) = w := fun w ↦ by
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
      rw [← h2 (A *ᵥ _), ← hAX g _ (X.inv_mulVec_mem hV g hv), h1]
    funext i
    rw [conjAverage, mulVec_mulVec, mul_entrywiseIntegral hc,
      entrywiseIntegral_mulVec_apply (continuous_const.matrix_mul hc),
      entrywiseIntegral_mulVec_apply hc]
    refine congrArg _ (funext fun g ↦ congrFun ?_ i)
    simp only [← mulVec_mulVec]
    rw [hAX g _ (hSV (hP _)), hAP _ (X.inv_mulVec_mem hV g hv), hAX' g]

/-- **Complete reducibility for two projective representations commuting on a subspace.** If `W`
is invariant under continuous projective representations `L` and `R` of a compact group, which
commute on `W`, every jointly invariant `S ≤ W` has a jointly invariant complement in `W`: the
kernel in `W` of the average `∫ R(h) (∫ L(g) P L(g)⁻¹ dg) R(h)⁻¹ dh` of a projection `P`
onto `S`. -/
private theorem hasComplementsIn_of_continuous {L : ProjectiveRepresentation (D := d) γ'}
    {R : ProjectiveRepresentation (D := d) γ} (hLc : Continuous L.X) (hRc : Continuous R.X)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hLW : ∀ g, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hRW : ∀ g, ∀ v ∈ W, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hLR : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v)) :
    HasComplementsIn (Sum.elim (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) W := by
  intro S hSW hS
  obtain ⟨S', hS'⟩ := exists_isCompl S
  obtain ⟨P, hP, hP1, hLP, -⟩ := exists_averaged_projection L hLc (fun g ↦ hS (.inl g)) hLW hSW
    (P := LinearMap.toMatrix' (S.projection S' hS'))
    (fun v ↦ by rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_mem hS' v)
    fun v hv ↦ by
      rw [LinearMap.toMatrix'_mulVec]; exact Submodule.projection_apply_left hS' ⟨v, hv⟩
  obtain ⟨Q, hQ, hQ1, hRQ, hQA⟩ :=
    exists_averaged_projection R hRc (fun g ↦ hS (.inr g)) hRW hSW hP hP1
  refine ⟨W ⊓ LinearMap.ker Q.mulVecLin, inf_le_left, ?_, ?_, ?_⟩
  · rintro (g | g) v ⟨hvW, hv⟩
    · refine ⟨hLW g v hvW, ?_⟩
      change Q *ᵥ ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) = 0
      rw [← hQA _ (hLW g) (hLR g) (fun v _ ↦ hLP g v) v hvW, show Q *ᵥ v = 0 from hv, mulVec_zero]
    · refine ⟨hRW g v hvW, ?_⟩
      change Q *ᵥ ((R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) = 0
      rw [← hRQ, show Q *ᵥ v = 0 from hv, mulVec_zero]
  · exact (Submodule.eq_bot_iff _).2 fun v hv ↦ (hQ1 v hv.1).symm.trans hv.2.2
  · refine le_antisymm (sup_le hSW inf_le_left) fun v hv ↦ ?_
    rw [← add_sub_cancel (Q *ᵥ v) v]
    refine Submodule.add_mem_sup (hQ v) ⟨W.sub_mem hv (hSW (hQ v)), ?_⟩
    change Q *ᵥ (v - Q *ᵥ v) = 0
    rw [mulVec_sub, hQ1 _ (hQ v), sub_self]

end Averaging

/-! ### The decomposition -/

/-- **A decomposition into tensor products of irreducibles.** For projective representations `L`
and `R` on `ℂ^d` with multipliers `γ'` and `γ`, a decomposition `W = ⊕_k ℂ^{l_k} ⊗ ℂ^{r_k}`: a
basis `b_{k,m,n}` of `W` with `L(g) b_{k,m,n} = Σ_{m'} D^{l_k}(g)_{m'm} b_{k,m',n}` and
`R(g) b_{k,m,n} = Σ_{n'} D^{r_k}(g)_{n'n} b_{k,m,n'}`, where `D^{l_k}` and `D^{r_k}` are
irreducible projective representations of positive dimension with the multipliers `γ'` and `γ`.
Source: arXiv:1708.00362v2, `prop:HBsturct` (line 900) and its proof (lines 1940–1949). -/
structure TensorDecomposition (L : ProjectiveRepresentation (D := d) γ')
    (R : ProjectiveRepresentation (D := d) γ) (W : Submodule ℂ (Fin d → ℂ)) where
  /-- The number of tensor products. -/
  K : ℕ
  /-- The dimension of `D^{l_k}`. -/
  l : Fin K → ℕ
  /-- The dimension of `D^{r_k}`. -/
  r : Fin K → ℕ
  /-- The representation `D^{l_k}`. -/
  Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ
  /-- The representation `D^{r_k}`. -/
  Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ
  /-- The basis `b_{k,m,n}`. -/
  b : (Σ k, Fin (l k) × Fin (r k)) → Fin d → ℂ
  linearIndependent : LinearIndependent ℂ b
  span_range : Submodule.span ℂ (Set.range b) = W
  irreducible_left : ∀ k, IsIrreducibleAction (Dl k)
  irreducible_right : ∀ k, IsIrreducibleAction (Dr k)
  pos_left : ∀ k, 0 < l k
  pos_right : ∀ k, 0 < r k
  mul_left : ∀ k g h, Dl k g * Dl k h = (γ' (g, h) : ℂ) • Dl k (g * h)
  mul_right : ∀ k g h, Dr k g * Dr k h = (γ (g, h) : ℂ) • Dr k (g * h)
  mulVec_left : ∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
    ∑ m', Dl k g m' m • b ⟨k, m', n⟩
  mulVec_right : ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
    ∑ n', Dr k g n' n • b ⟨k, m, n'⟩

/-- A tensor product `D^l ⊗ D^r` of irreducible families of positive dimension. -/
private structure TensorBlock (G : Type) where
  (l r : ℕ)
  Dl : G → Matrix (Fin l) (Fin l) ℂ
  Dr : G → Matrix (Fin r) (Fin r) ℂ
  irreducible_left : IsIrreducibleAction Dl
  irreducible_right : IsIrreducibleAction Dr
  pos_left : 0 < l
  pos_right : 0 < r

/-- The decomposition of `W` when invariant subspaces of `W` have invariant complements
in `W`. -/
private theorem exists_tensor_decomposition_of_hasComplementsIn
    {L : ProjectiveRepresentation (D := d) γ'} {R : ProjectiveRepresentation (D := d) γ}
    {W : Submodule ℂ (Fin d → ℂ)}
    (hLW : ∀ g, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hRW : ∀ g, ∀ v ∈ W, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hLR : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v))
    (hcompl : HasComplementsIn (Sum.elim (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) W) : Nonempty (TensorDecomposition L R W) := by
  obtain ⟨K, β, b, hli, hspan, hb⟩ := exists_basis_of_hasComplementsIn (𝔅 := TensorBlock G)
    (m := fun B ↦ Fin B.l × Fin B.r)
    (D := fun B ↦ Sum.elim (fun g ↦ B.Dl g ⊗ₖ 1) fun g ↦ 1 ⊗ₖ B.Dr g)
    (Sum.rec hLW hRW) hcompl fun S hSW hS hS0 hmin ↦ by
      obtain ⟨l, r, Dl, Dr, b, hDl, hDr, hl, hr, hli, hspan, hL, hR⟩ :=
        exists_tensor_basis_of_minimal (fun g ↦ hS (.inl g)) (fun g ↦ hS (.inr g))
          (fun g h v hv ↦ hLR g h v (hSW hv)) hS0 hmin
      exact ⟨⟨l, r, Dl, Dr, hDl, hDr, hl, hr⟩, b, hli, hspan, Sum.rec hL hR⟩
  have hL : ∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
      ∑ m', (β k).Dl g m' m • b ⟨k, m', n⟩ := fun g k m n ↦ (hb (.inl g) k (m, n)).trans <|
    sum_kronecker_one_smul _ (fun q ↦ b ⟨k, q⟩) m n
  have hR : ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
      ∑ n', (β k).Dr g n' n • b ⟨k, m, n'⟩ := fun g k m n ↦ (hb (.inr g) k (m, n)).trans <|
    sum_one_kronecker_smul _ (fun q ↦ b ⟨k, q⟩) m n
  exact ⟨{
    K, b, linearIndependent := hli, span_range := hspan
    l := fun k ↦ (β k).l
    r := fun k ↦ (β k).r
    Dl := fun k ↦ (β k).Dl
    Dr := fun k ↦ (β k).Dr
    irreducible_left := fun k ↦ (β k).irreducible_left
    irreducible_right := fun k ↦ (β k).irreducible_right
    pos_left := fun k ↦ (β k).pos_left
    pos_right := fun k ↦ (β k).pos_right
    mul_left := fun k ↦ mul_eq_smul_of_mulVec_eq_sum
      (hli.comp (fun m ↦ ⟨k, m, ⟨0, (β k).pos_right⟩⟩) fun m m' h ↦ by simpa using h)
      (fun g m ↦ hL g k m _) (c := fun p ↦ (γ' p : ℂ)) L.map_mul
    mul_right := fun k ↦ mul_eq_smul_of_mulVec_eq_sum
      (hli.comp (fun n ↦ ⟨k, ⟨0, (β k).pos_left⟩, n⟩) fun n n' h ↦ by simpa using h)
      (fun g n ↦ hR g k _ n) (c := fun p ↦ (γ p : ℂ)) R.map_mul
    mulVec_left := hL
    mulVec_right := hR }⟩

/-- **Two projective representations of a compact group commuting on a subspace: tensor
products of irreducibles.** Let `L` and `R` be continuous projective representations of a
compact group on `ℂ^d`, and `W` a subspace invariant under both on which they commute. Then `W`
is a direct sum of tensor products `D^{l_k} ⊗ D^{r_k}` of irreducibles. In other words
`(g, h) ↦ L(g) R(h)` on `W` is a projective representation of `G × G` with multiplier
`γ' × γ`, completely reducible, and its irreducible constituents are tensor products. Continuity
is that of `L` and `R` as maps to the invertible matrices, the continuity of the source's
projective representations of a compact Lie group (multipliers are continuous, line 456). A
finite group is the case of the discrete topology. Source: arXiv:1708.00362v2, line 446 (`G`
finite or compact Lie), proof of `prop:HBsturct` (lines 1940–1949), which quotes both facts from
the literature. -/
theorem exists_tensor_decomposition_of_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (L : ProjectiveRepresentation (D := d) γ')
    (R : ProjectiveRepresentation (D := d) γ) (hLc : Continuous L.X) (hRc : Continuous R.X)
    (W : Submodule ℂ (Fin d → ℂ))
    (hLW : ∀ g, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hRW : ∀ g, ∀ v ∈ W, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hLR : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v)) :
    Nonempty (TensorDecomposition L R W) :=
  exists_tensor_decomposition_of_hasComplementsIn hLW hRW hLR
    (hasComplementsIn_of_continuous hLc hRc hLW hRW hLR)

/-- **Two unitary projective representations commuting on a subspace: tensor products of
irreducibles**, for any group and with no topology: a subspace invariant under all `L(g)` and
`R(h)` has an invariant orthogonal complement (`Matrix.hasInvariantComplements_of_unitary`).
Source: arXiv:1708.00362v2, proof of `prop:HBsturct` (lines 1940–1949); the representations of
the source are unitary and finite dimensional (lines 457–463). -/
theorem exists_tensor_decomposition_of_unitary (L : ProjectiveRepresentation (D := d) γ')
    (R : ProjectiveRepresentation (D := d) γ)
    (hLu : ∀ g, (L.X g : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Fin d) ℂ)
    (hRu : ∀ g, (R.X g : Matrix (Fin d) (Fin d) ℂ) ∈ unitaryGroup (Fin d) ℂ)
    (W : Submodule ℂ (Fin d → ℂ))
    (hLW : ∀ g, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hRW : ∀ g, ∀ v ∈ W, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hLR : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v)) :
    Nonempty (TensorDecomposition L R W) :=
  exists_tensor_decomposition_of_hasComplementsIn hLW hRW hLR
    ((hasInvariantComplements_of_unitary (Sum.rec hLu hRu)).hasComplementsIn (Sum.rec hLW hRW))

end ProjectiveRepresentation
