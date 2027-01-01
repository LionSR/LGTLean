/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
import LGTLean.States.UnitaryReducibility

/-!
# Decomposition of an invariant subspace into irreducible blocks

Let `T` be a family of matrices on `ℂ^ι` and `W` an invariant subspace in which invariant
subspaces have invariant complements (`Matrix.HasComplementsIn`). By induction on the dimension
`W` is a direct sum of minimal invariant subspaces. `Matrix.exists_basis_of_hasComplementsIn`
states this for a list of model blocks `D β`: if every minimal invariant subspace has a basis on
which `T` acts by one of the `D β`, then `W` has a basis on which `T` acts by `⊕_k D (β k)`. The
two decompositions that arXiv:1708.00362v2 takes from the literature are instances:

* the blocks are one fixed family `D^{J₀}` or irreducible families not equivalent to it
  (`LGTLean.States.CompleteReducibility`, for `thm:GenWigEck`, line 560);
* the blocks are tensor products `D^l ⊗ D^r` of irreducible families of two commuting
  representations (`LGTLean.States.TensorProductIrreducibles`, for the proof of
  `prop:HBsturct`, lines 1940–1949).

A basis `u_μ` on which `A` acts by the matrix `D`, `A u_μ = Σ_ν D_{νμ} u_ν`, is an injective
linear map `s ↦ Σ_μ s_μ u_μ` that intertwines `D` with `A` (`Matrix.apply_linearCombination`).

This file mentions no gauge theory; it belongs in QICLean next to `Matrix.IsIrreducibleAction` and
moves there with the next QICLean pin, together with `LGTLean.States.UnitaryReducibility`,
`LGTLean.States.CompactReducibility`, `LGTLean.States.TensorProductIrreducibles` and
`LGTLean.States.CompleteReducibility`.

## Main definitions

* `Matrix.HasComplementsIn` — invariant subspaces of `W` have invariant complements in `W`.

## Main results

* `Matrix.exists_irreducible_basis_of_minimal` — a minimal invariant subspace carries an
  irreducible family; `Matrix.exists_irreducible_family` — a nonzero invariant subspace contains
  one that does.
* `Matrix.mul_eq_smul_of_mulVec_eq_sum` — coefficient matrices inherit the multiplier.
* `Matrix.exists_basis_of_hasComplementsIn` — the decomposition into model blocks.
-/

open Module

namespace Matrix

section Basis

variable {κ V m : Type*} [Fintype m] [AddCommGroup V] [Module ℂ V]

/-- **A family on which `A` acts by the matrix `D` is an intertwiner:** if
`A u_μ = Σ_ν D_{νμ} u_ν`, then `A (Σ_μ s_μ u_μ) = Σ_μ (D s)_μ u_μ`. -/
theorem apply_linearCombination {A : Module.End ℂ V} {u : m → V} {D : Matrix m m ℂ}
    (h : ∀ μ, A (u μ) = ∑ ν, D ν μ • u ν) (s : m → ℂ) :
    A (Fintype.linearCombination ℂ u s) = Fintype.linearCombination ℂ u (D *ᵥ s) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, h, Finset.smul_sum, smul_smul,
    mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The span of a family on which `A` acts by a matrix is invariant under `A`. -/
theorem apply_mem_span_range {A : Module.End ℂ V} {u : m → V} {D : Matrix m m ℂ}
    (h : ∀ μ, A (u μ) = ∑ ν, D ν μ • u ν) {v : V} (hv : v ∈ Submodule.span ℂ (Set.range u)) :
    A v ∈ Submodule.span ℂ (Set.range u) := by
  rw [← Fintype.range_linearCombination] at hv ⊢
  obtain ⟨s, rfl⟩ := hv
  exact ⟨_, (apply_linearCombination h s).symm⟩

/-- **A minimal invariant subspace carries an irreducible family.** If `U` is invariant under the
endomorphisms `T x` and contains no invariant subspace other than `0` and `U`, a basis `u` of `U`
transforms by an irreducible family `D`: `T(x) u_n = Σ_{n'} D(x)_{n'n} u_{n'}`. -/
theorem exists_irreducible_basis_of_minimal (T : κ → Module.End ℂ V) (U : Submodule ℂ V)
    [FiniteDimensional ℂ U] (hU : ∀ x, ∀ v ∈ U, T x v ∈ U)
    (hmin : ∀ U' ≤ U, (∀ x, ∀ v ∈ U', T x v ∈ U') → U' = ⊥ ∨ U' = U) :
    ∃ (r : ℕ) (u : Fin r → V) (D : κ → Matrix (Fin r) (Fin r) ℂ),
      LinearIndependent ℂ u ∧ Submodule.span ℂ (Set.range u) = U ∧ IsIrreducibleAction D ∧
      ∀ x n, T x (u n) = ∑ n', D x n' n • u n' := by
  let bU : Basis (Fin (finrank ℂ U)) ℂ U := Module.finBasis ℂ U
  let u : Fin (finrank ℂ U) → V := fun n ↦ bU n
  have hli : LinearIndependent ℂ u := bU.linearIndependent.map' U.subtype (Submodule.ker_subtype _)
  have hspan : Submodule.span ℂ (Set.range u) = U := by
    rw [show u = U.subtype ∘ bU from rfl, Set.range_comp, ← Submodule.map_span, bU.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hex : ∀ x n, ∃ c : Fin (finrank ℂ U) → ℂ, ∑ ν, c ν • u ν = T x (u n) := fun x n ↦
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan.symm ▸ hU x _ (bU n).property)
  choose c hc using hex
  have hu : ∀ x n, T x (u n) = ∑ n', (of fun ν n ↦ c x n ν) n' n • u n' := fun x n ↦ (hc x n).symm
  refine ⟨_, u, fun x ↦ of fun ν n ↦ c x n ν, hli, hspan, fun S hS ↦ ?_, hu⟩
  have hinj := hli.fintypeLinearCombination_injective
  have hrange : (⊤ : Submodule ℂ (Fin (finrank ℂ U) → ℂ)).map (Fintype.linearCombination ℂ u) = U :=
    by rw [Submodule.map_top, Fintype.range_linearCombination, hspan]
  rcases hmin (S.map (Fintype.linearCombination ℂ u))
    ((Submodule.map_mono le_top).trans_eq hrange) (by
    rintro x _ ⟨s, hs, rfl⟩
    exact ⟨_, hS x s hs, (apply_linearCombination (hu x) s).symm⟩) with h | h
  · exact Or.inl (Submodule.map_injective_of_injective hinj (h.trans (Submodule.map_bot _).symm))
  · exact Or.inr (Submodule.map_injective_of_injective hinj (h.trans hrange.symm))

/-- **A nonzero invariant subspace contains an irreducible one:** there is a nonempty linearly
independent family in `S` on which the endomorphisms `T x` act by an irreducible family. -/
theorem exists_irreducible_family [FiniteDimensional ℂ V] (T : κ → Module.End ℂ V)
    (S : Submodule ℂ V) (hS : ∀ x, ∀ v ∈ S, T x v ∈ S) (hS0 : S ≠ ⊥) :
    ∃ (r : ℕ) (u : Fin r → V) (D : κ → Matrix (Fin r) (Fin r) ℂ), 0 < r ∧
      LinearIndependent ℂ u ∧ (∀ n, u n ∈ S) ∧ IsIrreducibleAction D ∧
      ∀ x n, T x (u n) = ∑ n', D x n' n • u n' := by
  obtain ⟨U, ⟨hUS, hU0, hU⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min
    {U | U ≤ S ∧ U ≠ ⊥ ∧ ∀ x, ∀ v ∈ U, T x v ∈ U} ⟨S, le_rfl, hS0, hS⟩
  obtain ⟨r, u, D, hli, hspan, hD, hu⟩ := exists_irreducible_basis_of_minimal T U hU
    fun U' hle hinv ↦ or_iff_not_imp_left.2 fun h0 ↦ by_contra fun hne ↦
      hmin U' ⟨hle.trans hUS, h0, hinv⟩ (lt_of_le_of_ne hle hne)
  refine ⟨r, u, D, Nat.pos_of_ne_zero ?_, hli,
    fun n ↦ hUS (hspan ▸ Submodule.subset_span ⟨n, rfl⟩), hD, hu⟩
  rintro rfl
  exact hU0 (by rw [← hspan, Set.range_eq_empty, Submodule.span_empty])

/-- **The coefficient matrices inherit the multiplier.** If a linearly independent family
transforms by `T(g) v_μ = Σ_ν D(g)_{νμ} v_ν` and `T(g) T(h) = c(g, h) T(gh)`, then
`D(g) D(h) = c(g, h) D(gh)`. -/
theorem mul_eq_smul_of_mulVec_eq_sum {G ι : Type*} [Mul G] [Fintype ι] {T : G → Matrix ι ι ℂ}
    {D : G → Matrix m m ℂ} {v : m → ι → ℂ} (hv : LinearIndependent ℂ v)
    (hT : ∀ g μ, T g *ᵥ v μ = ∑ ν, D g ν μ • v ν) {c : G × G → ℂ}
    (hmul : ∀ g h, T g * T h = c (g, h) • T (g * h)) (g h : G) :
    D g * D h = c (g, h) • D (g * h) := by
  classical
  have hΦ : ∀ g s, T g *ᵥ Fintype.linearCombination ℂ v s =
      Fintype.linearCombination ℂ v (D g *ᵥ s) := fun g ↦
    apply_linearCombination (A := (T g).mulVecLin) (hT g)
  refine mulVec_injective (funext fun s ↦ hv.fintypeLinearCombination_injective ?_)
  rw [← mulVec_mulVec, ← hΦ, ← hΦ, mulVec_mulVec, hmul, smul_mulVec, smul_mulVec, hΦ, map_smul]

end Basis

section Decomposition

variable {κ ι 𝔅 : Type*} [Fintype ι]

/-- **Relative complements:** every invariant subspace of `W` has an invariant complement
in `W`. -/
def HasComplementsIn (T : κ → Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ S ≤ W, (∀ x, ∀ v ∈ S, T x *ᵥ v ∈ S) →
    ∃ C ≤ W, (∀ x, ∀ v ∈ C, T x *ᵥ v ∈ C) ∧ S ⊓ C = ⊥ ∧ S ⊔ C = W

/-- Complements in an invariant subspace `W` are the intersections of complements in `ℂ^ι` with
`W`, by the modular law: `S ⊔ (C ⊓ W) = (S ⊔ C) ⊓ W = W`. -/
theorem HasInvariantComplements.hasComplementsIn {T : κ → Matrix ι ι ℂ}
    (h : HasInvariantComplements T) {W : Submodule ℂ (ι → ℂ)}
    (hW : ∀ x, ∀ v ∈ W, T x *ᵥ v ∈ W) : HasComplementsIn T W := fun S hSW hS ↦ by
  obtain ⟨C, hC, hSC⟩ := h S hS
  refine ⟨C ⊓ W, inf_le_right, fun x v hv ↦ ⟨hC x v hv.1, hW x v hv.2⟩, ?_, ?_⟩
  · rw [← inf_assoc, disjoint_iff.1 hSC.disjoint, bot_inf_eq]
  · rw [← sup_inf_assoc_of_le C hSW, codisjoint_iff.1 hSC.codisjoint, top_inf_eq]

/-- A basis of `S` on which `T` acts by the direct sum `⊕_k D (β k)` of the model blocks
`D (β k)`. -/
def HasBlockBasis (T : κ → Matrix ι ι ℂ) {m : 𝔅 → Type} [∀ β, Fintype (m β)]
    (D : ∀ β, κ → Matrix (m β) (m β) ℂ) (S : Submodule ℂ (ι → ℂ)) {K : Type} (β : K → 𝔅) : Prop :=
  ∃ b : (Σ k, m (β k)) → ι → ℂ, LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = S ∧
    ∀ x k μ, T x *ᵥ b ⟨k, μ⟩ = ∑ ν, D (β k) x ν μ • b ⟨k, ν⟩

variable {T : κ → Matrix ι ι ℂ} {m : 𝔅 → Type} [∀ β, Fintype (m β)]
  {D : ∀ β, κ → Matrix (m β) (m β) ℂ} {S S₁ S₂ : Submodule ℂ (ι → ℂ)}

/-- The blocks of a block basis may be relabelled. -/
theorem HasBlockBasis.comp_equiv {K K' : Type} {β : K → 𝔅} (h : HasBlockBasis T D S β)
    (e : K' ≃ K) : HasBlockBasis T D S (β ∘ e) := by
  obtain ⟨b, hli, hspan, hb⟩ := h
  let f := Equiv.sigmaCongrLeft (β := fun k ↦ m (β k)) e
  exact ⟨b ∘ f, hli.comp f f.injective, by rw [f.surjective.range_comp, hspan],
    fun x k ↦ hb x (e k)⟩

/-- Block bases of two independent subspaces combine to one of their sum. -/
theorem HasBlockBasis.sup {K₁ K₂ : Type} {β₁ : K₁ → 𝔅} {β₂ : K₂ → 𝔅}
    (h₁ : HasBlockBasis T D S₁ β₁) (h₂ : HasBlockBasis T D S₂ β₂) (h : Disjoint S₁ S₂) :
    HasBlockBasis T D (S₁ ⊔ S₂) (Sum.elim β₁ β₂) := by
  obtain ⟨b₁, hli₁, hspan₁, hb₁⟩ := h₁
  obtain ⟨b₂, hli₂, hspan₂, hb₂⟩ := h₂
  let e : (Σ k : K₁ ⊕ K₂, m (Sum.elim β₁ β₂ k)) ≃ (Σ k, m (β₁ k)) ⊕ (Σ k, m (β₂ k)) :=
    Equiv.sumSigmaDistrib fun k ↦ m (Sum.elim β₁ β₂ k)
  refine ⟨Sum.elim b₁ b₂ ∘ e, (hli₁.sum_type hli₂ (by rwa [hspan₁, hspan₂])).comp e e.injective,
    by rw [e.surjective.range_comp, Set.Sum.elim_range, Submodule.span_union, hspan₁, hspan₂], ?_⟩
  rintro x (k | k) μ
  exacts [hb₁ x k μ, hb₂ x k μ]

/-- **Decomposition into model blocks.** Let invariant subspaces of an invariant subspace `W` have
invariant complements in `W`, and let every minimal invariant subspace of `W` have a basis on
which `T` acts by one of the matrices `D β`. Then `W` has a basis on which `T` acts by
`⊕_{k < K} D (β k)`. By induction on the dimension: an invariant subspace is minimal or splits as
`S₁ ⊕ (C ⊓ S)`. -/
theorem exists_basis_of_hasComplementsIn {W : Submodule ℂ (ι → ℂ)}
    (hW : ∀ x, ∀ v ∈ W, T x *ᵥ v ∈ W) (hcompl : HasComplementsIn T W)
    (hmin : ∀ S ≤ W, (∀ x, ∀ v ∈ S, T x *ᵥ v ∈ S) → S ≠ ⊥ →
      (∀ S' ≤ S, (∀ x, ∀ v ∈ S', T x *ᵥ v ∈ S') → S' = ⊥ ∨ S' = S) →
      ∃ (β : 𝔅) (b : m β → ι → ℂ), LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = S ∧
        ∀ x μ, T x *ᵥ b μ = ∑ ν, D β x ν μ • b ν) :
    ∃ (K : ℕ) (β : Fin K → 𝔅), HasBlockBasis T D W β := by
  suffices h : ∀ (n : ℕ) (S : Submodule ℂ (ι → ℂ)), finrank ℂ S = n → S ≤ W →
      (∀ x, ∀ v ∈ S, T x *ᵥ v ∈ S) → ∃ (K : ℕ) (β : Fin K → 𝔅), HasBlockBasis T D S β from
    h _ W rfl le_rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hSW hS
  by_cases h0 : S = ⊥
  · subst h0
    exact ⟨0, Fin.elim0, fun p ↦ p.1.elim0, linearIndependent_empty_type,
      by rw [Set.range_eq_empty, Submodule.span_empty], fun _ k ↦ k.elim0⟩
  by_cases hS' : ∀ S' ≤ S, (∀ x, ∀ v ∈ S', T x *ᵥ v ∈ S') → S' = ⊥ ∨ S' = S
  · obtain ⟨β, b, hli, hspan, hb⟩ := hmin S hSW hS h0 hS'
    let e : (Σ _ : Fin 1, m β) ≃ m β :=
      ⟨Sigma.snd, fun μ ↦ ⟨0, μ⟩, fun p ↦ by
        obtain ⟨k, μ⟩ := p; rw [Subsingleton.elim k 0], fun _ ↦ rfl⟩
    exact ⟨1, fun _ ↦ β, fun p ↦ b (e p), hli.comp e e.injective,
      (congrArg _ (e.surjective.range_comp b)).trans hspan, fun x _ μ ↦ hb x μ⟩
  push Not at hS'
  obtain ⟨S₁, hle, hS₁, hbot, hne⟩ := hS'
  obtain ⟨C, -, hC, hdisj, hsup⟩ := hcompl S₁ (hle.trans hSW) hS₁
  have hdisj' : S₁ ⊓ (C ⊓ S) = ⊥ := by rw [← inf_assoc, hdisj, bot_inf_eq]
  have hsup' : S₁ ⊔ C ⊓ S = S := by rw [← sup_inf_assoc_of_le C hle, hsup, inf_eq_right.2 hSW]
  obtain ⟨K₁, β₁, h₁⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)) S₁
    rfl (hle.trans hSW) hS₁
  obtain ⟨K₂, β₂, h₂⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_right fun h ↦ hbot (by rwa [h, inf_eq_left.2 hle] at hdisj'))) (C ⊓ S)
    rfl (inf_le_right.trans hSW) fun x v hv ↦ ⟨hC x v hv.1, hS x v hv.2⟩
  exact ⟨K₁ + K₂, _, hsup' ▸ (h₁.sup h₂ (disjoint_iff.2 hdisj')).comp_equiv finSumFinEquiv.symm⟩

end Decomposition

end Matrix
