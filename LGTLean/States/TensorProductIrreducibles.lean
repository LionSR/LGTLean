/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction

/-!
# Commuting projective representations and tensor products of irreducibles

Let `L` and `R` be projective representations of a finite group `G` on `ℂ^d`, with multipliers
`γ'` and `γ`, and `W` a subspace invariant under both on which they commute. Then
`(g, h) ↦ L(g) R(h)` is a projective representation of `G × G` on `W` with multiplier `γ' × γ`,
and `W` decomposes into tensor products of irreducibles:

* `ProjectiveRepresentation.exists_tensor_decomposition`: `W = ⊕_k ℂ^{l_k} ⊗ ℂ^{r_k}`, with a
  basis `b_{k,m,n}` on which `L = ⊕_k D^{l_k} ⊗ 1` and `R = ⊕_k 1 ⊗ D^{r_k}`, every `D^{l_k}` and
  `D^{r_k}` an irreducible projective representation with the multiplier `γ'`, resp. `γ`.

These are the two facts that the proof of Proposition `prop:HBsturct` of arXiv:1708.00362v2
(lines 1940–1949) quotes from the literature: complete reducibility of projective
representations of `G × G`, and the description of the irreducible ones as tensor products.

The proof has three steps.

* **Complete reducibility** (`exists_isJointlyInvariant_compl`): a projection `P` onto a jointly
  invariant subspace is averaged first over `L`, then over `R`,
  `Σ_h R(h) (Σ_g L(g) P L(g)⁻¹) R(h)⁻¹`. The multipliers cancel in each conjugation, so the
  average commutes with `R`, and with `L` on `W`; its kernel is an invariant complement.
* **Irreducibles are tensor products** (`isTensorAdapted_of_minimal`): in a jointly irreducible
  `S`, pick a minimal `R`-invariant subspace `U`, on which `R` acts by an irreducible `D^r`. The
  multiplicity space is the space `ℳ` of matrices `T` with `R(h) T = T D^r(h)` and columns in
  `S`, on which `L` acts by left multiplication, with matrix `D^l` in a basis `T_j` of `ℳ`. The
  columns `T_j e_n` span `S` (their span is jointly invariant and contains `U`), and they are
  linearly independent by Burnside's theorem for `D^r` (`Matrix.burnside_matrix`): for every
  matrix `P` there is `Q` with `Q T_j = T_j P` for all `j`. Irreducibility of `D^l` follows
  from that of `S` and a dimension count. This step uses neither the group structure nor
  finiteness.
* **Induction on the dimension**, as in `LGTLean.States.CompleteReducibility`.

That the coefficient matrices `D^{l_k}`, `D^{r_k}` carry the multipliers of `L` and `R` is
`Matrix.mul_eq_smul_of_mulVec_eq_sum`.

This file mentions no gauge theory; it belongs in QICLean next to `ProjectiveRepresentation` and
`Matrix.IsIrreducibleAction`, and moves there with the next QICLean pin, together with
`LGTLean.States.CompleteReducibility`.

## Main results

* `Matrix.exists_irreducible_basis_of_minimal` — a minimal invariant subspace carries an
  irreducible family.
* `Matrix.mul_eq_smul_of_mulVec_eq_sum` — coefficient matrices inherit the multiplier.
* `ProjectiveRepresentation.exists_tensor_decomposition` — the decomposition of `W`.
-/

open Matrix Module

namespace Matrix

section Basis

variable {κ ι : Type*} [Fintype ι]

/-- The column `n` of a product `M T` is `M` applied to the column `n` of `T`. -/
private theorem col_mul {μ : Type*} (M : Matrix ι ι ℂ) (T : Matrix ι μ ℂ) (n : μ) :
    (fun i ↦ (M * T) i n) = M *ᵥ fun i ↦ T i n := by
  ext i
  simp [mul_apply, mulVec, dotProduct]

/-- **A minimal invariant subspace carries an irreducible family.** If `U` is invariant under the
matrices `T x` and contains no invariant subspace other than `0` and `U`, a basis `u` of `U`
transforms by an irreducible family `D`: `T(x) u_n = Σ_{n'} D(x)_{n'n} u_{n'}`. -/
theorem exists_irreducible_basis_of_minimal (T : κ → Matrix ι ι ℂ) (U : Submodule ℂ (ι → ℂ))
    (hU : ∀ x, ∀ v ∈ U, T x *ᵥ v ∈ U)
    (hmin : ∀ U' : Submodule ℂ (ι → ℂ), U' ≤ U → (∀ x, ∀ v ∈ U', T x *ᵥ v ∈ U') →
      U' = ⊥ ∨ U' = U) :
    ∃ (r : ℕ) (u : Fin r → ι → ℂ) (D : κ → Matrix (Fin r) (Fin r) ℂ),
      LinearIndependent ℂ u ∧ Submodule.span ℂ (Set.range u) = U ∧ IsIrreducibleAction D ∧
      ∀ x n, T x *ᵥ u n = ∑ n', D x n' n • u n' := by
  classical
  let bU : Basis (Fin (finrank ℂ U)) ℂ U := Module.finBasis ℂ U
  let f : κ → U →ₗ[ℂ] U := fun x ↦ (toLin' (T x)).restrict (hU x)
  let D : κ → Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) ℂ :=
    fun x ↦ LinearMap.toMatrix bU bU (f x)
  let u : Fin (finrank ℂ U) → ι → ℂ := fun n ↦ bU n
  have hu : ∀ x n, T x *ᵥ u n = ∑ n', D x n' n • u n' := fun x n ↦ by
    have h := bU.sum_repr (f x (bU n))
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h'
    simp only [Submodule.coe_smul] at h'
    simp only [u, D, LinearMap.toMatrix_apply]
    rw [h']
    rfl
  have hli : LinearIndependent ℂ u := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype _)
  have hspan : Submodule.span ℂ (Set.range u) = U := by
    rw [show u = U.subtype ∘ bU from rfl, Set.range_comp, ← Submodule.map_span, bU.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hDmul : ∀ x y, bU.equivFun (f x y) = D x *ᵥ bU.equivFun y :=
    fun x y ↦ by simp only [Basis.equivFun_apply, D, LinearMap.toMatrix_mulVec_repr]
  refine ⟨_, u, D, hli, hspan, fun S hS ↦ ?_, hu⟩
  let S' : Submodule ℂ (ι → ℂ) := (S.map bU.equivFun.symm.toLinearMap).map U.subtype
  have hmem : ∀ x, x ∈ S' ↔ ∃ s ∈ S, (bU.equivFun.symm s : ι → ℂ) = x := fun x ↦ by
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hinv : ∀ x, ∀ v ∈ S', T x *ᵥ v ∈ S' := by
    intro x v hv
    obtain ⟨s, hs, rfl⟩ := (hmem v).1 hv
    refine (hmem _).2 ⟨D x *ᵥ s, hS x s hs, ?_⟩
    have : bU.equivFun.symm (D x *ᵥ s) = f x (bU.equivFun.symm s) :=
      bU.equivFun.injective (by rw [hDmul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply])
    rw [this]
    rfl
  have hle : S' ≤ U := fun x hx ↦ by
    obtain ⟨s, -, rfl⟩ := (hmem x).1 hx
    exact (bU.equivFun.symm s).2
  rcases hmin S' hle hinv with h | h
  · refine Or.inl ((Submodule.eq_bot_iff S).2 fun s hs ↦ ?_)
    have hx : (bU.equivFun.symm s : ι → ℂ) ∈ S' := (hmem _).2 ⟨s, hs, rfl⟩
    rw [h, Submodule.mem_bot, ZeroMemClass.coe_eq_zero] at hx
    exact (LinearEquiv.map_eq_zero_iff _).1 hx
  · refine Or.inr (eq_top_iff.2 fun s _ ↦ ?_)
    have hx : (bU.equivFun.symm s : ι → ℂ) ∈ S' := by
      rw [h]
      exact (bU.equivFun.symm s).2
    obtain ⟨t, ht, hts⟩ := (hmem _).1 hx
    rwa [← bU.equivFun.symm.injective (Subtype.ext hts)]

end Basis

section TensorAdapted

variable {G ι : Type*} [Fintype ι] (L R : G → Matrix ι ι ℂ)

/-- `S` is invariant under both families. -/
private def IsJointlyInvariant (S : Submodule ℂ (ι → ℂ)) : Prop :=
  (∀ g, ∀ v ∈ S, L g *ᵥ v ∈ S) ∧ ∀ g, ∀ v ∈ S, R g *ᵥ v ∈ S

/-- A basis of `S` adapted to `S = ⊕_k ℂ^{l_k} ⊗ ℂ^{r_k}`, on which `L` acts by
`⊕_k D^{l_k} ⊗ 1` and `R` by `⊕_k 1 ⊗ D^{r_k}`, with all `D^{l_k}`, `D^{r_k}` irreducible. -/
private def IsTensorAdapted (S : Submodule ℂ (ι → ℂ)) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (l r : K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
    (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ)
    (b : (Σ k, Fin (l k) × Fin (r k)) → ι → ℂ),
    LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = S ∧
    (∀ k, IsIrreducibleAction (Dl k)) ∧ (∀ k, IsIrreducibleAction (Dr k)) ∧
    (∀ k, 0 < l k) ∧ (∀ k, 0 < r k) ∧
    (∀ g k m n, L g *ᵥ b ⟨k, m, n⟩ = ∑ m', Dl k g m' m • b ⟨k, m', n⟩) ∧
    (∀ g k m n, R g *ᵥ b ⟨k, m, n⟩ = ∑ n', Dr k g n' n • b ⟨k, m, n'⟩)

/-- **An irreducible representation of `G × G` is a tensor product.** Let `S` be invariant under
two families `L` and `R` that commute on `S`, with no invariant subspace other than `0` and `S`.
Then `S ≅ ℂ^l ⊗ ℂ^r` with `L = D^l ⊗ 1` and `R = 1 ⊗ D^r`, both irreducible. For a minimal
`R`-invariant subspace `U` with irreducible action `D^r`, the multiplicity space is the space `ℳ`
of matrices `T` with `R T = T D^r` and columns in `S`, on which `L` acts by left multiplication;
the columns of a basis of `ℳ` form the basis of `S`. Their linear independence is Burnside's
theorem for `D^r`. -/
private theorem isTensorAdapted_of_minimal (S : Submodule ℂ (ι → ℂ))
    (hS : IsJointlyInvariant L R S)
    (hcomm : ∀ g h, ∀ v ∈ S, L g *ᵥ (R h *ᵥ v) = R h *ᵥ (L g *ᵥ v))
    (hmin : ∀ S', S' ≤ S → IsJointlyInvariant L R S' → S' = ⊥ ∨ S' = S) (hS0 : S ≠ ⊥) :
    IsTensorAdapted L R S := by
  classical
  -- A minimal nonzero `R`-invariant subspace `U ≤ S`.
  obtain ⟨U, ⟨hUS, hU0, hUR⟩, hUmin⟩ := (wellFounded_lt (α := Submodule ℂ (ι → ℂ))).has_min
    {U | U ≤ S ∧ U ≠ ⊥ ∧ ∀ h, ∀ v ∈ U, R h *ᵥ v ∈ U} ⟨S, le_rfl, hS0, hS.2⟩
  have hUmin' : ∀ U' : Submodule ℂ (ι → ℂ), U' ≤ U → (∀ h, ∀ v ∈ U', R h *ᵥ v ∈ U') →
      U' = ⊥ ∨ U' = U := fun U' hle hinv ↦ by
    by_cases h0 : U' = ⊥
    · exact Or.inl h0
    · exact Or.inr (by_contra fun hne ↦ hUmin U' ⟨hle.trans hUS, h0, hinv⟩ (lt_of_le_of_ne hle hne))
  obtain ⟨r, u, Dr, hli, hspan, hirr, hRu⟩ := exists_irreducible_basis_of_minimal R U hUR hUmin'
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      exact absurd (by rw [← hspan, Set.range_eq_empty, Submodule.span_empty]) hU0
    · exact h
  have hu0 : u ⟨0, hr⟩ ≠ 0 := hli.ne_zero _
  have huS : ∀ n, u n ∈ S := fun n ↦ hUS (hspan ▸ Submodule.subset_span ⟨n, rfl⟩)
  -- The multiplicity space.
  let ℳ : Submodule ℂ (Matrix ι (Fin r) ℂ) :=
    { carrier := {T | (∀ h, R h * T = T * Dr h) ∧ ∀ n, (fun i ↦ T i n) ∈ S}
      add_mem' := fun {T T'} hT hT' ↦ ⟨fun h ↦ by rw [Matrix.mul_add, Matrix.add_mul, hT.1, hT'.1],
        fun n ↦ S.add_mem (hT.2 n) (hT'.2 n)⟩
      zero_mem' := ⟨fun h ↦ by simp, fun n ↦ S.zero_mem⟩
      smul_mem' := fun c T hT ↦ ⟨fun h ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, hT.1],
        fun n ↦ S.smul_mem c (hT.2 n)⟩ }
  have hLℳ : ∀ g, ∀ T ∈ ℳ, L g * T ∈ ℳ := fun g T hT ↦ by
    refine ⟨fun h ↦ ?_, fun n ↦ ?_⟩
    · have : R h * (L g * T) = L g * (R h * T) := by
        ext i n
        have e1 := congrFun (col_mul (R h) (L g * T) n) i
        have e2 := congrFun (col_mul (L g) (R h * T) n) i
        rw [col_mul] at e1 e2
        rw [e1, e2, hcomm g h _ (hT.2 n)]
      rw [this, hT.1 h, Matrix.mul_assoc]
    · rw [col_mul]
      exact hS.1 g _ (hT.2 n)
  let Lmap : G → ℳ →ₗ[ℂ] ℳ := fun g ↦
    { toFun := fun T ↦ ⟨L g * (T : Matrix ι (Fin r) ℂ), hLℳ g T T.2⟩
      map_add' := fun T T' ↦ Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c T ↦ Subtype.ext (Matrix.mul_smul _ _ _) }
  let bM : Basis (Fin (finrank ℂ ℳ)) ℂ ℳ := Module.finBasis ℂ ℳ
  let Dl : G → Matrix (Fin (finrank ℂ ℳ)) (Fin (finrank ℂ ℳ)) ℂ :=
    fun g ↦ LinearMap.toMatrix bM bM (Lmap g)
  have hLbM : ∀ g j, L g * (bM j : Matrix ι (Fin r) ℂ) =
      ∑ i, Dl g i j • (bM i : Matrix ι (Fin r) ℂ) := fun g j ↦ by
    have h := bM.sum_repr (Lmap g (bM j))
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_sum] at h'
    simp only [Submodule.coe_smul] at h'
    simp only [Dl, LinearMap.toMatrix_apply]
    rw [h']
    rfl
  let b : Fin (finrank ℂ ℳ) × Fin r → ι → ℂ := fun p i ↦ (bM p.1 : Matrix ι (Fin r) ℂ) i p.2
  have hLb : ∀ g j n, L g *ᵥ b (j, n) = ∑ i, Dl g i j • b (i, n) := fun g j n ↦ by
    rw [show b (j, n) = fun x ↦ (bM j : Matrix ι (Fin r) ℂ) x n from rfl, ← col_mul, hLbM]
    ext x
    simp [b, Matrix.sum_apply, Finset.sum_apply]
  have hRb : ∀ h j n, R h *ᵥ b (j, n) = ∑ n', Dr h n' n • b (j, n') := fun h j n ↦ by
    rw [show b (j, n) = fun x ↦ (bM j : Matrix ι (Fin r) ℂ) x n from rfl, ← col_mul,
      (bM j).2.1 h]
    ext x
    simp [b, mul_apply, Finset.sum_apply, mul_comm]
  -- Linear independence of the columns, by Burnside's theorem for `D^r`.
  have hburn : algSpan Dr = ⊤ := by
    have : NeZero r := ⟨hr.ne'⟩
    exact burnside_matrix Dr hirr
  let 𝒮 : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
    { carrier := {P | ∃ Q : Matrix ι ι ℂ, ∀ j,
        Q * (bM j : Matrix ι (Fin r) ℂ) = (bM j : Matrix ι (Fin r) ℂ) * P}
      mul_mem' := fun {P P'} ⟨Q, hQ⟩ ⟨Q', hQ'⟩ ↦ ⟨Q * Q', fun j ↦ by
        rw [Matrix.mul_assoc, hQ', ← Matrix.mul_assoc, hQ, Matrix.mul_assoc]⟩
      add_mem' := fun {P P'} ⟨Q, hQ⟩ ⟨Q', hQ'⟩ ↦ ⟨Q + Q', fun j ↦ by
        rw [Matrix.add_mul, Matrix.mul_add, hQ, hQ']⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ _ c, fun j ↦ by
        simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hle : algSpan Dr ≤ 𝒮 :=
    Algebra.adjoin_le (by rintro _ ⟨h, rfl⟩; exact ⟨R h, fun j ↦ (bM j).2.1 h⟩)
  have hall : ∀ P, ∃ Q : Matrix ι ι ℂ, ∀ j,
      Q * (bM j : Matrix ι (Fin r) ℂ) = (bM j : Matrix ι (Fin r) ℂ) * P :=
    fun P ↦ hle (hburn ▸ Algebra.mem_top : P ∈ algSpan Dr)
  have hbMli : LinearIndependent ℂ fun j ↦ (bM j : Matrix ι (Fin r) ℂ) :=
    bM.linearIndependent.map' ℳ.subtype (Submodule.ker_subtype _)
  have hbli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha p
    have hcol : ∀ n₀ n₁, ∑ j, a (j, n₁) • b (j, n₀) = 0 := fun n₀ n₁ ↦ by
      obtain ⟨Q, hQ⟩ := hall (Matrix.single n₀ n₁ 1)
      have hQb : ∀ j n, Q *ᵥ b (j, n) = if n = n₁ then b (j, n₀) else 0 := fun j n ↦ by
        rw [show b (j, n) = fun x ↦ (bM j : Matrix ι (Fin r) ℂ) x n from rfl, ← col_mul, hQ]
        split_ifs with hn
        · subst hn
          ext x
          simp [b, mul_apply, single_apply]
        · ext x
          simp [mul_apply, Ne.symm hn]
      calc ∑ j, a (j, n₁) • b (j, n₀) = Q *ᵥ ∑ p, a p • b p := by
            simp only [mulVec_sum, mulVec_smul, hQb, Fintype.sum_prod_type, smul_ite, smul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = 0 := by rw [ha, mulVec_zero]
    have hmat : ∀ n₁, ∑ j, a (j, n₁) • (bM j : Matrix ι (Fin r) ℂ) = 0 := fun n₁ ↦ by
      ext x n₀
      have := congrFun (hcol n₀ n₁) x
      simpa [b, Finset.sum_apply, Matrix.sum_apply] using this
    exact Fintype.linearIndependent_iff.1 hbMli (fun j ↦ a (j, p.2)) (hmat p.2) p.1
  -- The inclusion of `U`.
  let T₀ : Matrix ι (Fin r) ℂ := Matrix.of fun i n ↦ u n i
  have hT₀ : T₀ ∈ ℳ := by
    refine ⟨fun h ↦ ?_, fun n ↦ huS n⟩
    ext i n
    have := congrFun (hRu h n) i
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [T₀, mul_apply, of_apply, this]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hT₀sum := congrArg Subtype.val (bM.sum_repr ⟨T₀, hT₀⟩)
  rw [Submodule.coe_sum] at hT₀sum
  simp only [Submodule.coe_smul] at hT₀sum
  have hu_mem : ∀ n, u n ∈ Submodule.span ℂ (Set.range b) := fun n ↦ by
    have : u n = ∑ j, bM.repr ⟨T₀, hT₀⟩ j • b (j, n) := by
      have h := congrArg (fun T : Matrix ι (Fin r) ℂ ↦ fun i ↦ T i n) hT₀sum
      rw [show u n = fun i ↦ T₀ i n from rfl, ← h]
      ext x
      simp [b, Finset.sum_apply, Matrix.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hspanS : Submodule.span ℂ (Set.range b) = S := by
    have hle : Submodule.span ℂ (Set.range b) ≤ S :=
      Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact (bM p.1).2.2 p.2)
    have hinv : IsJointlyInvariant L R (Submodule.span ℂ (Set.range b)) := by
      constructor
      · intro g v hv
        induction hv using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨⟨j, n⟩, rfl⟩ := h
          rw [hLb]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        | zero => simp
        | add _ _ _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
        | smul _ _ _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
      · intro h v hv
        induction hv using Submodule.span_induction with
        | mem _ h' =>
          obtain ⟨⟨j, n⟩, rfl⟩ := h'
          rw [hRb]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        | zero => simp
        | add _ _ _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
        | smul _ _ _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
    refine (hmin _ hle hinv).resolve_left fun h ↦ hu0 ?_
    have := hu_mem ⟨0, hr⟩
    rwa [h, Submodule.mem_bot] at this
  have hm : 0 < finrank ℂ ℳ := by
    refine Nat.pos_of_ne_zero fun h ↦ hu0 ?_
    have h' : T₀ ∈ (⊥ : Submodule ℂ (Matrix ι (Fin r) ℂ)) := Submodule.finrank_eq_zero.1 h ▸ hT₀
    rw [Submodule.mem_bot] at h'
    funext i
    simpa [T₀] using congrFun (congrFun h' i) ⟨0, hr⟩
  -- Irreducibility of `D^l`.
  have hDl : IsIrreducibleAction Dl := by
    intro K hK
    let Φ : (Fin r → K) →ₗ[ℂ] ι → ℂ :=
      { toFun := fun f ↦ ∑ n, ∑ j, (f n : Fin (finrank ℂ ℳ) → ℂ) j • b (j, n)
        map_add' := fun f f' ↦ by
          simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
    have hΦ : ∀ f, Φ f = ∑ n, ∑ j, (f n : Fin (finrank ℂ ℳ) → ℂ) j • b (j, n) := fun _ ↦ rfl
    have hinv : IsJointlyInvariant L R (LinearMap.range Φ) := by
      constructor
      · rintro g _ ⟨f, rfl⟩
        refine ⟨fun n ↦ ⟨Dl g *ᵥ (f n : Fin (finrank ℂ ℳ) → ℂ), hK g _ (f n).2⟩, ?_⟩
        simp only [hΦ, mulVec_sum, mulVec_smul, hLb, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mulVec, dotProduct, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      · rintro h _ ⟨f, rfl⟩
        refine ⟨fun n' ↦ ∑ n, Dr h n' n • f n, ?_⟩
        simp only [hΦ, mulVec_sum, mulVec_smul, hRb, Finset.smul_sum, smul_smul,
          Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_smul]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    have hle : LinearMap.range Φ ≤ S := by
      rintro _ ⟨f, rfl⟩
      rw [← hspanS, hΦ]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rcases hmin _ hle hinv with h | h
    · refine Or.inl ((Submodule.eq_bot_iff K).2 fun k hk ↦ ?_)
      have hz : Φ (Pi.single ⟨0, hr⟩ ⟨k, hk⟩) = 0 := by
        rw [← Submodule.mem_bot ℂ, ← h]
        exact ⟨_, rfl⟩
      have hz' : ∑ j, k j • b (j, ⟨0, hr⟩) = 0 := by
        rw [← hz, hΦ, eq_comm, Finset.sum_eq_single ⟨0, hr⟩
          (fun n _ hn ↦ by simp [hn]) (by simp)]
        simp
      funext j
      exact Fintype.linearIndependent_iff.1
        (hbli.comp (fun j ↦ (j, ⟨0, hr⟩)) fun _ _ h ↦ (Prod.ext_iff.1 h).1) k hz' j
    · refine Or.inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le K) ?_))
      have h1 : finrank ℂ S = finrank ℂ ℳ * r := by
        rw [← hspanS, finrank_span_eq_card hbli, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
      have h2 : finrank ℂ (LinearMap.range Φ) ≤ r * finrank ℂ K := by
        refine (LinearMap.finrank_range_le Φ).trans_eq ?_
        rw [Module.finrank_pi_fintype]
        simp
      have h3 : r * finrank ℂ ℳ ≤ r * finrank ℂ K := by
        rw [mul_comm, ← h1, ← h]
        exact h2
      rw [Module.finrank_fin_fun]
      exact Nat.le_of_mul_le_mul_left h3 hr
  have hinj : Function.Injective fun p : (Σ _ : Unit, Fin (finrank ℂ ℳ) × Fin r) ↦ p.2 := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ (h : p = q)
    rw [h]
  refine ⟨Unit, inferInstance, fun _ ↦ finrank ℂ ℳ, fun _ ↦ r, fun _ ↦ Dl, fun _ ↦ Dr,
    fun p ↦ b p.2, hbli.comp _ hinj, ?_, fun _ ↦ hDl, fun _ ↦ hirr, fun _ ↦ hm, fun _ ↦ hr,
    fun g _ m n ↦ hLb g m n, fun g _ m n ↦ hRb g m n⟩
  rw [← hspanS]
  exact congrArg _ ((show Function.Surjective fun p : Σ _ : Unit, Fin (finrank ℂ ℳ) × Fin r ↦
    p.2 from fun p ↦ ⟨⟨(), p⟩, rfl⟩).range_comp b)

/-- Adapted bases of two independent subspaces combine to one of their sum. -/
private theorem isTensorAdapted_sup {S₁ S₂ : Submodule ℂ (ι → ℂ)} (h₁ : IsTensorAdapted L R S₁)
    (h₂ : IsTensorAdapted L R S₂) (h : Disjoint S₁ S₂) : IsTensorAdapted L R (S₁ ⊔ S₂) := by
  obtain ⟨K₁, _, l₁, r₁, Dl₁, Dr₁, b₁, hli₁, hspan₁, hDl₁, hDr₁, hl₁, hr₁, hL₁, hR₁⟩ := h₁
  obtain ⟨K₂, _, l₂, r₂, Dl₂, Dr₂, b₂, hli₂, hspan₂, hDl₂, hDr₂, hl₂, hr₂, hL₂, hR₂⟩ := h₂
  let l : K₁ ⊕ K₂ → ℕ := Sum.elim l₁ l₂
  let r : K₁ ⊕ K₂ → ℕ := Sum.elim r₁ r₂
  let e : (Σ k : K₁ ⊕ K₂, Fin (l k) × Fin (r k)) ≃
      (Σ k, Fin (l₁ k) × Fin (r₁ k)) ⊕ (Σ k, Fin (l₂ k) × Fin (r₂ k)) :=
    Equiv.sumSigmaDistrib fun k ↦ Fin (l k) × Fin (r k)
  refine ⟨K₁ ⊕ K₂, inferInstance, l, r, fun | .inl k => Dl₁ k | .inr k => Dl₂ k,
    fun | .inl k => Dr₁ k | .inr k => Dr₂ k, Sum.elim b₁ b₂ ∘ e,
    (hli₁.sum_type hli₂ (by rwa [hspan₁, hspan₂])).comp e e.injective, ?_,
    fun | .inl k => hDl₁ k | .inr k => hDl₂ k, fun | .inl k => hDr₁ k | .inr k => hDr₂ k,
    fun | .inl k => hl₁ k | .inr k => hl₂ k, fun | .inl k => hr₁ k | .inr k => hr₂ k, ?_, ?_⟩
  · rw [e.surjective.range_comp, Set.Sum.elim_range, Submodule.span_union, hspan₁, hspan₂]
  · rintro g (k | k) m n
    · exact hL₁ g k m n
    · exact hL₂ g k m n
  · rintro g (k | k) m n
    · exact hR₁ g k m n
    · exact hR₂ g k m n

end TensorAdapted

section Averaging

variable {G : Type} [Group G] {d : ℕ} {γ : ScalarCocycle G}

/-- The inverse of a projective representation is a multiple of the representation at the
inverse: `X(g)⁻¹ = (γ(g, g⁻¹) γ(1, 1))⁻¹ X(g⁻¹)`. -/
private theorem inv_eq_smul (X : ProjectiveRepresentation (D := d) γ) (g : G) :
    (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
      ((γ (g, g⁻¹) : ℂ) * γ (1, 1))⁻¹ • (X.X g⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  have h1 := X.map_mul 1 1
  rw [one_mul] at h1
  have hone : (X.X 1 : Matrix (Fin d) (Fin d) ℂ) = (γ (1, 1) : ℂ) • 1 := by
    calc (X.X 1 : Matrix (Fin d) (Fin d) ℂ) = X.X 1 * X.X 1 * ↑(X.X 1)⁻¹ := by
          rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = _ := by rw [h1, Matrix.smul_mul, Units.mul_inv]
  have h := X.map_mul g g⁻¹
  rw [mul_inv_cancel, hone, smul_smul] at h
  have hc : (γ (g, g⁻¹) : ℂ) * γ (1, 1) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  calc (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) = ((γ (g, g⁻¹) : ℂ) * γ (1, 1))⁻¹ •
        ((↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) * (((γ (g, g⁻¹) : ℂ) * γ (1, 1)) • 1)) := by
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = _ := by rw [← h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The inverse of a projective representation preserves its invariant subspaces. -/
private theorem inv_mulVec_mem (X : ProjectiveRepresentation (D := d) γ)
    {S : Submodule ℂ (Fin d → ℂ)} (hS : ∀ g, ∀ v ∈ S, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ S)
    (g : G) {v : Fin d → ℂ} (hv : v ∈ S) :
    (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ S := by
  rw [inv_eq_smul, smul_mulVec]
  exact S.smul_mem _ (hS _ _ hv)

variable [Fintype G]

/-- The average `Σ_g X(g) P X(g)⁻¹` of a matrix over a projective representation. -/
private noncomputable def average (X : ProjectiveRepresentation (D := d) γ)
    (P : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g, (X.X g : Matrix (Fin d) (Fin d) ℂ) * P * (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ)

/-- The average commutes with the representation: the multipliers cancel in `X(g) P X(g)⁻¹`. -/
private theorem mul_average (X : ProjectiveRepresentation (D := d) γ)
    (P : Matrix (Fin d) (Fin d) ℂ) (h : G) :
    (X.X h : Matrix (Fin d) (Fin d) ℂ) * average X P = average X P * X.X h := by
  have key : ∀ g, (X.X h : Matrix (Fin d) (Fin d) ℂ) *
      (X.X g * P * (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ)) =
      X.X (h * g) * P * (↑(X.X (h * g))⁻¹ : Matrix (Fin d) (Fin d) ℂ) * X.X h := fun g ↦ by
    have h1 := X.map_mul h g
    have h2 : (↑(X.X (h * g))⁻¹ : Matrix (Fin d) (Fin d) ℂ) * X.X h =
        (γ (h, g) : ℂ) • (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
      calc (↑(X.X (h * g))⁻¹ : Matrix (Fin d) (Fin d) ℂ) * X.X h =
          ↑(X.X (h * g))⁻¹ * (X.X h * X.X g) * (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
            simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = _ := by rw [h1, Matrix.mul_smul, Units.inv_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc ((X.X (h * g) : Matrix (Fin d) (Fin d) ℂ) * P), h2, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.smul_mul]
  simp only [average, Finset.mul_sum, key, ← Finset.sum_mul]
  exact congrArg (· * _) (Equiv.sum_comp (Equiv.mulLeft h)
    fun g ↦ (X.X g : Matrix (Fin d) (Fin d) ℂ) * P * (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ))

/-- The average of a matrix with values in an invariant subspace has values in it. -/
private theorem average_mulVec_mem (X : ProjectiveRepresentation (D := d) γ)
    {S : Submodule ℂ (Fin d → ℂ)} (hS : ∀ g, ∀ v ∈ S, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ S)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : ∀ v, P *ᵥ v ∈ S) (v : Fin d → ℂ) :
    average X P *ᵥ v ∈ S := by
  rw [average, sum_mulVec]
  exact S.sum_mem fun g _ ↦ by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact hS g _ (hP _)

/-- On an invariant subspace on which `P` is `c`, the average is `|G| c`. -/
private theorem average_mulVec_of_mem (X : ProjectiveRepresentation (D := d) γ)
    {S : Submodule ℂ (Fin d → ℂ)} (hS : ∀ g, ∀ v ∈ S, (X.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ S)
    {P : Matrix (Fin d) (Fin d) ℂ} {c : ℂ} (hP : ∀ v ∈ S, P *ᵥ v = c • v) {v : Fin d → ℂ}
    (hv : v ∈ S) : average X P *ᵥ v = ((Fintype.card G : ℂ) * c) • v := by
  rw [average, sum_mulVec]
  have : ∀ g, ((X.X g : Matrix (Fin d) (Fin d) ℂ) * P *
      (↑(X.X g)⁻¹ : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v = c • v := fun g ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP _ (inv_mulVec_mem X hS g hv), mulVec_smul,
      mulVec_mulVec, Units.mul_inv, one_mulVec]
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

end Averaging

section CompleteReducibility

variable {G : Type} [Group G] [Finite G] {d : ℕ} {γ γ' : ScalarCocycle G}
  (L : ProjectiveRepresentation (D := d) γ') (R : ProjectiveRepresentation (D := d) γ)

/-- **Complete reducibility for two projective representations commuting on a subspace.** If
`V` is invariant under `L` and `R`, which commute on `V`, every jointly invariant `S ≤ V` has a
jointly invariant complement in `V`. The averaged projection `Σ_h R(h) (Σ_g L(g) P L(g)⁻¹) R(h)⁻¹`
commutes with `R` everywhere and with `L` on `V`. -/
private theorem exists_isJointlyInvariant_compl {V S : Submodule ℂ (Fin d → ℂ)}
    (hV : IsJointlyInvariant (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) V)
    (hcomm : ∀ g h, ∀ v ∈ V, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v))
    (hS : IsJointlyInvariant (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) S) (hSV : S ≤ V) :
    ∃ C : Submodule ℂ (Fin d → ℂ), IsJointlyInvariant (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) C ∧ C ≤ V ∧ S ⊓ C = ⊥ ∧ S ⊔ C = V := by
  have := Fintype.ofFinite G
  obtain ⟨S', hS'⟩ := exists_isCompl S
  let P : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' (S.projection S' hS')
  have hP : ∀ v, P *ᵥ v ∈ S := fun v ↦ by
    rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_mem hS' v
  have hP1 : ∀ v ∈ S, P *ᵥ v = (1 : ℂ) • v := fun v hv ↦ by
    rw [LinearMap.toMatrix'_mulVec, one_smul]
    exact Submodule.projection_apply_left hS' ⟨v, hv⟩
  let P₁ := average L P
  let P₂ := average R P₁
  let c : ℂ := (Fintype.card G : ℂ) * ((Fintype.card G : ℂ) * 1)
  have hc : c ≠ 0 := by simp [c, Fintype.card_ne_zero]
  have hP₂S : ∀ v, P₂ *ᵥ v ∈ S := average_mulVec_mem R hS.2 (average_mulVec_mem L hS.1 hP)
  have hP₂c : ∀ v ∈ S, P₂ *ᵥ v = c • v :=
    fun v hv ↦ average_mulVec_of_mem R hS.2 (fun w hw ↦ average_mulVec_of_mem L hS.1 hP1 hw) hv
  have hRP₂ : ∀ h v, (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ (P₂ *ᵥ v) =
      P₂ *ᵥ ((R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) := fun h v ↦ by
    rw [mulVec_mulVec, mulVec_mulVec, mul_average]
  have hLinv : ∀ g h, ∀ v ∈ V, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) =
      (↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) :=
    fun g h v hv ↦ by
      have h1 := hcomm g h _ (inv_mulVec_mem R hV.2 h hv)
      have e : (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) = v := by
        rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      rw [e] at h1
      rw [h1, mulVec_mulVec (M := (↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ)), Units.inv_mul,
        one_mulVec]
  have hLP₂ : ∀ g, ∀ v ∈ V, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ (P₂ *ᵥ v) =
      P₂ *ᵥ ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) := fun g v hv ↦ by
    simp only [P₂, average, sum_mulVec, mulVec_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hw : P₁ *ᵥ ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) ∈ V :=
      hSV (average_mulVec_mem L hS.1 hP _)
    have hP₁ : (L.X g : Matrix (Fin d) (Fin d) ℂ) * P₁ = P₁ * L.X g := mul_average L P g
    calc (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ (((R.X h : Matrix (Fin d) (Fin d) ℂ) * P₁ *
          (↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v) =
        (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (P₁ *ᵥ ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v))) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          (P₁ *ᵥ ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v))) := hcomm g h _ hw
      _ = (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ (P₁ *ᵥ ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v))) := by
          rw [mulVec_mulVec (M := (L.X g : Matrix (Fin d) (Fin d) ℂ)) (N := P₁), hP₁,
            ← mulVec_mulVec]
      _ = (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ (P₁ *ᵥ ((↑(R.X h)⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ
          ((L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v))) := by rw [hLinv g h v hv]
      _ = _ := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  let C : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | v ∈ V ∧ P₂ *ᵥ v = 0}
      add_mem' := fun hx hy ↦ ⟨V.add_mem hx.1 hy.1, by rw [mulVec_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨V.zero_mem, mulVec_zero _⟩
      smul_mem' := fun a x hx ↦ ⟨V.smul_mem a hx.1, by rw [mulVec_smul, hx.2, smul_zero]⟩ }
  refine ⟨C, ⟨fun g v hv ↦ ⟨hV.1 g v hv.1, ?_⟩, fun h v hv ↦ ⟨hV.2 h v hv.1, ?_⟩⟩,
    fun v hv ↦ hv.1, ?_, le_antisymm (sup_le hSV fun v hv ↦ hv.1) fun v hv ↦ ?_⟩
  · rw [← hLP₂ g v hv.1, hv.2, mulVec_zero]
  · rw [← hRP₂, hv.2, mulVec_zero]
  · refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    have h1 := hP₂c v hv.1
    rw [hv.2.2] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hc
  · have hv' : v = c⁻¹ • (P₂ *ᵥ v) + (v - c⁻¹ • (P₂ *ᵥ v)) := by abel
    rw [hv']
    refine Submodule.add_mem_sup (S.smul_mem _ (hP₂S v)) ⟨V.sub_mem hv (hSV (S.smul_mem _
      (hP₂S v))), ?_⟩
    rw [mulVec_sub, mulVec_smul, hP₂c _ (hP₂S v), smul_smul, inv_mul_cancel₀ hc, one_smul,
      sub_self]

/-- **Complete reducibility, by induction on the dimension.** Every jointly invariant subspace of
`W` has an adapted basis: it is irreducible, and then a tensor product, or it splits as `S₁ ⊕ C`
with `C` the complement of `exists_isJointlyInvariant_compl`. -/
private theorem isTensorAdapted_of_le {W : Submodule ℂ (Fin d → ℂ)}
    (hcomm : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v))
    (S : Submodule ℂ (Fin d → ℂ)) (hS : IsJointlyInvariant
      (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ)) (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) S)
    (hSW : S ≤ W) : IsTensorAdapted (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) S := by
  induction h : finrank ℂ S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
  have hcommS : ∀ g h, ∀ v ∈ S, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      ((R.X h : Matrix _ _ ℂ) *ᵥ v) = (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      ((L.X g : Matrix _ _ ℂ) *ᵥ v) := fun g h v hv ↦ hcomm g h v (hSW hv)
  by_cases h0 : S = ⊥
  · subst h0
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun k ↦ k.elim, fun k ↦ k.elim,
      fun x ↦ isEmptyElim x, linearIndependent_empty_type, ?_, fun k ↦ k.elim, fun k ↦ k.elim,
      fun k ↦ k.elim, fun k ↦ k.elim, fun _ k ↦ k.elim, fun _ k ↦ k.elim⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
  by_cases hmin : ∀ S', S' ≤ S → IsJointlyInvariant (fun g ↦ (L.X g : Matrix (Fin d) (Fin d) ℂ))
      (fun g ↦ (R.X g : Matrix (Fin d) (Fin d) ℂ)) S' → S' = ⊥ ∨ S' = S
  · exact isTensorAdapted_of_minimal _ _ S hS hcommS hmin h0
  push Not at hmin
  obtain ⟨S₁, hle, hJ₁, hbot, hne⟩ := hmin
  obtain ⟨C, hJC, hCS, hdisj, hsup⟩ := exists_isJointlyInvariant_compl L R hS hcommS hJ₁ hle
  have hlt₁ : finrank ℂ S₁ < k := h ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hlt₂ : finrank ℂ C < k := h ▸ Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hCS fun hC ↦ hbot (by rwa [hC, inf_eq_left.2 hle] at hdisj))
  rw [← hsup]
  exact isTensorAdapted_sup _ _ (ih _ hlt₁ S₁ hJ₁ (hle.trans hSW) rfl)
    (ih _ hlt₂ C hJC (hCS.trans hSW) rfl) (disjoint_iff.2 hdisj)

end CompleteReducibility

section Multiplier

variable {G ι κ : Type*} [Group G] [Fintype ι] [Fintype κ]

/-- **The coefficient matrices inherit the multiplier.** If a linearly independent family
transforms by `T(g) v_μ = Σ_ν D(g)_{νμ} v_ν` and `T(g) T(h) = c(g, h) T(gh)`, then
`D(g) D(h) = c(g, h) D(gh)`. -/
theorem mul_eq_smul_of_mulVec_eq_sum {T : G → Matrix ι ι ℂ} {D : G → Matrix κ κ ℂ}
    {v : κ → ι → ℂ} (hv : LinearIndependent ℂ v) (hT : ∀ g μ, T g *ᵥ v μ = ∑ ν, D g ν μ • v ν)
    {c : G × G → ℂ} (hmul : ∀ g h, T g * T h = c (g, h) • T (g * h)) (g h : G) :
    D g * D h = c (g, h) • D (g * h) := by
  ext ν μ
  have e1 : T g *ᵥ (T h *ᵥ v μ) = ∑ ν, (D g * D h) ν μ • v ν := by
    simp only [hT, mulVec_sum, mulVec_smul, Finset.smul_sum, smul_smul, mul_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have e2 : T g *ᵥ (T h *ᵥ v μ) = ∑ ν, (c (g, h) • D (g * h)) ν μ • v ν := by
    rw [mulVec_mulVec, hmul, smul_mulVec, hT, Finset.smul_sum]
    simp only [smul_apply, smul_eq_mul, smul_smul]
  have := Fintype.linearIndependent_iff.1 hv (fun ν ↦ (D g * D h) ν μ - (c (g, h) • D (g * h)) ν μ)
    (by simp only [sub_smul, Finset.sum_sub_distrib, ← e1, ← e2, sub_self]) ν
  exact sub_eq_zero.1 this

end Multiplier

end Matrix

namespace ProjectiveRepresentation

open Matrix

variable {G : Type} [Group G] [Finite G] {d : ℕ} {γ γ' : ScalarCocycle G}

/-- **Two projective representations commuting on a subspace: tensor products of irreducibles.**
Let `L` and `R` be projective representations of a finite group on `ℂ^d`, with multipliers `γ'`
and `γ`, and `W` a subspace invariant under both on which they commute. Then
`W = ⊕_k ℂ^{l_k} ⊗ ℂ^{r_k}`: there is a basis `b_{k,m,n}` of `W` with
`L(g) b_{k,m,n} = Σ_{m'} D^{l_k}(g)_{m'm} b_{k,m',n}` and
`R(g) b_{k,m,n} = Σ_{n'} D^{r_k}(g)_{n'n} b_{k,m,n'}`, where `D^{l_k}` and `D^{r_k}` are
irreducible projective representations with the multipliers `γ'` and `γ`. In other words
`(g, h) ↦ L(g) R(h)` on `W` is a projective representation of `G × G` with multiplier
`γ' × γ`, completely reducible, and its irreducible constituents are the tensor products
`D^{l_k} ⊗ D^{r_k}`. Source: arXiv:1708.00362v2, proof of `prop:HBsturct` (lines 1940–1949),
which quotes both facts from the literature. -/
theorem exists_tensor_decomposition (L : ProjectiveRepresentation (D := d) γ')
    (R : ProjectiveRepresentation (D := d) γ) (W : Submodule ℂ (Fin d → ℂ))
    (hLW : ∀ g, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hRW : ∀ g, ∀ v ∈ W, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ v ∈ W)
    (hLR : ∀ g h, ∀ v ∈ W, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((R.X h : Matrix _ _ ℂ) *ᵥ v) =
      (R.X h : Matrix (Fin d) (Fin d) ℂ) *ᵥ ((L.X g : Matrix _ _ ℂ) *ᵥ v)) :
    ∃ (K : ℕ) (l r : Fin K → ℕ) (Dl : ∀ k, G → Matrix (Fin (l k)) (Fin (l k)) ℂ)
      (Dr : ∀ k, G → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (b : (Σ k, Fin (l k) × Fin (r k)) → Fin d → ℂ),
      LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = W ∧
      (∀ k, IsIrreducibleAction (Dl k)) ∧ (∀ k, IsIrreducibleAction (Dr k)) ∧
      (∀ k, 0 < l k) ∧ (∀ k, 0 < r k) ∧
      (∀ k g h, Dl k g * Dl k h = (γ' (g, h) : ℂ) • Dl k (g * h)) ∧
      (∀ k g h, Dr k g * Dr k h = (γ (g, h) : ℂ) • Dr k (g * h)) ∧
      (∀ g k m n, (L.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ m', Dl k g m' m • b ⟨k, m', n⟩) ∧
      ∀ g k m n, (R.X g : Matrix (Fin d) (Fin d) ℂ) *ᵥ b ⟨k, m, n⟩ =
        ∑ n', Dr k g n' n • b ⟨k, m, n'⟩ := by
  obtain ⟨K, _, l, r, Dl, Dr, b, hli, hspan, hDl, hDr, hl, hr, hL, hR⟩ :=
    isTensorAdapted_of_le L R hLR W ⟨hLW, hRW⟩ le_rfl
  let e := (Fintype.equivFin K).symm
  let f := Equiv.sigmaCongrLeft (β := fun k ↦ Fin (l k) × Fin (r k)) e
  have hli' : ∀ k (n : Fin (r k)), LinearIndependent ℂ fun m ↦ b ⟨k, m, n⟩ := fun k n ↦
    hli.comp _ fun m m' h ↦ by simpa using h
  have hri' : ∀ k (m : Fin (l k)), LinearIndependent ℂ fun n ↦ b ⟨k, m, n⟩ := fun k m ↦
    hli.comp _ fun n n' h ↦ by simpa using h
  refine ⟨Fintype.card K, fun k ↦ l (e k), fun k ↦ r (e k), fun k ↦ Dl (e k), fun k ↦ Dr (e k),
    b ∘ f, hli.comp f f.injective, by rw [f.surjective.range_comp, hspan], fun k ↦ hDl _,
    fun k ↦ hDr _, fun k ↦ hl _, fun k ↦ hr _, fun k g h ↦ ?_, fun k g h ↦ ?_,
    fun g k m n ↦ hL g (e k) m n, fun g k m n ↦ hR g (e k) m n⟩
  · exact mul_eq_smul_of_mulVec_eq_sum (hli' (e k) ⟨0, hr _⟩) (fun g m ↦ hL g _ m _)
      (c := fun p ↦ (γ' p : ℂ)) L.map_mul g h
  · exact mul_eq_smul_of_mulVec_eq_sum (hri' (e k) ⟨0, hl _⟩) (fun g n ↦ hR g _ _ n)
      (c := fun p ↦ (γ p : ℂ)) R.map_mul g h

end ProjectiveRepresentation
