/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
import TNLean.MPS.CanonicalForm.BlockSeparation.FirstSiteInsertion
import LGTLean.States.CompleteReducibility
import LGTLean.States.GaugingGlobalSymmetry
import LGTLean.States.PureGaugeSymmetryCF
import LGTLean.States.WordProducts

/-!
# Coupling matter to a gauge field with a local symmetry

Propositions `prop:invGauge1` and `prop:InverseGaugeNES` of Kull, Molnár, Zohar and Cirac: the
converse constructions to Theorem `thm:VirtualGroupTrans`. Let `B` generate a gauge-field matrix
product state `ψ_B` with the local symmetry `𝓡(g) ⊗ 𝓛(g)` of Definition `def:BBSymm`, so that
`𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B` (Theorem `thm:OnlyFieldGaugeGroup`).

* **`prop:invGauge1`.** There are a matter tensor `A` and a representation `Θ` such that the
  matter and gauge field state `ψ_{AB}` has the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of
  Definition `def:BABSymm` and `ψ_A` the global symmetry `Θ`. The construction here takes the
  matrix units `A^{(m,n)} = |m⟩⟨n|` on `ℂ^D ⊗ ℂ^D` (`LGT.MPS.matrixUnitTensor`) with the linear
  representation `Θ = X^∨ ⊗ X` (`ProjectiveRepresentation.contragredientKronecker`), for which
  `Θ(g) · A = X(g)⁻¹ A X(g)`; the invariance is then
  `LGT.MPS.TripleTransformsBy.ringTripleInvariant`. The source (lines 2381–2398) instead picks one
  irreducible `D^{J(k)}` in `\overline{D^{j_k}} ⊗ D^{j_k}` for each irreducible block of `X` and
  the Clebsch–Gordan tensor of Example `ex:Aconstr1`. The proposition asserts existence, so
  either construction proves it. The source calls the representations "non-trivial" (line 1047)
  without a statement; here `Θ(g) = 1` exactly when `X(g)` is a scalar
  (`LGT.MPS.contragredientKronecker_self_eq_one_iff`). When every `X(g)` is a scalar, every
  representation coupling through `Θ(g) · A = X(g)⁻¹ A X(g)` acts trivially on the span of `A`,
  the source's choice `J(k) = 0` included.
* **`prop:InverseGaugeNES`, first part.** If moreover the identity lies in the span of the
  matrices of `B`, then any `A` and `Θ` with the local symmetry of Definition `def:BABSymm` give
  `ψ_A` the global symmetry `Θ`. The proof is the source's (lines 2050–2105): the transformation
  laws of `B` turn `𝓡 ⊗ Θ ⊗ 𝓛` into `X (Θ · A) X⁻¹` between the matrices of `B`
  (`LGT.MPS.trace_evalWord_replace`, one matter site at a time), the expansion
  `Σ_b c_b B^b = 1` removes the `B`s (`LGT.MPS.trace_prod_ofFn_eq_sum`), and the `X`s cancel.
* **`prop:InverseGaugeNES`, second part.** If in addition `A` is in canonical form with the block
  structure of `B` (`eq:BsBlockStructure`, `LGT.MPS.withBlocks`), then `Θ(g) · A = X(g)⁻¹ A X(g)`
  with the same `X(g)`. The proof is the source's (lines 2107–2143): Lemma `lem:BAAAA_CFequ`
  (TNLean's `MPSTensor.SectorDecomposition.eq_zero_of_sum_coeff_mul_trace_eq_zero`)
  with `S = A` and `T = X (Θ · A) X⁻¹`, block by block since `X` is block diagonal along the
  blocks of `A`.

The canonical forms are TNLean's presentation `IsLeftCanonicalBNTPresentation`, the library's
reading of `eq:BsBlockStructure` with left-canonical basis tensors and nonzero weights, as in
`LGTLean.States.PureGaugeSymmetryCF` (see `docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`).

The hypotheses are otherwise weaker than the source's. Definition `def:BBSymm` is required on the
first pair of every ring of `N ≥ 2` pairs, and Definition `def:BABSymm` at the first matter site
of every ring of `N ≥ 2` pairs (the translation invariance of the coefficients gives the other
sites, but the proof does not need them); on the ring of one pair the gauge-field sites of the
two neighbouring pairs coincide, and Definition `def:BABSymm` is read as `Θ(g)` on the matter
site and `𝓡(g) 𝓛(g)` on the gauge-field site, `LGT.MPS.SingleTripleInvariant`.
The first part of `prop:InverseGaugeNES` uses only `𝓡(g) · B = B X(g)`, `𝓛(g) · B = X(g)⁻¹ B`
and the span condition, not the canonical form of `B` beyond Lemma `thm:InvFieldTensor`
(`LGT.MPS.IsBNTExpansion.copySum_exists_gl_of_pair_invariant`); the second part, stated for any
block-diagonal `X` with these transformation laws, needs no canonical form of `B` at all. The
source's proof also mentions Theorem `thm:GlobalSymmVirtTrans` for `A` in canonical form (line
2106); that remark is not part of the statement and is not used.

The first lemmas of the section `Elimination`, on traces and ordered products, mention no gauge
theory; they belong in TNLean next to `MPTensor.mpv`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Propositions `prop:invGauge1`
(line 1048, proof at lines 2381–2398) and `prop:InverseGaugeNES` (line 1055, proof at
lines 2050–2144), Definitions `def:BBSymm` (line 644) and `def:BABSymm` (line 666), Theorem
`thm:OnlyFieldGaugeGroup` (line 848), `eq:BsBlockStructure` (line 842) and Lemma
`lem:BAAAA_CFequ` (line 1367).

## Main results

* `LGT.MPS.exists_matter_coupling_of_twist_eq` — the coupling from the virtual action `X`:
  `A`, `Θ = X^∨ ⊗ X`, Definition `def:BABSymm` and the global symmetry of `ψ_A`.
* `LGT.MPS.exists_matter_coupling_of_gauge_invariant` — Proposition `prop:invGauge1`.
* `LGT.MPS.mpv_twist_eq_of_triple_invariant`,
  `LGT.MPS.mpv_twist_eq_of_single_triple_invariant` — the global symmetry of `ψ_A` on `N ≥ 2`
  sites and on one site.
* `LGT.MPS.isOnSiteSymmetric_of_triple_invariant`,
  `LGT.MPS.isOnSiteSymmetric_of_matter_gauge_invariant` — Proposition `prop:InverseGaugeNES`,
  first part.
* `LGT.MPS.basis_twist_eq_of_triple_invariant`,
  `LGT.MPS.tripleTransformsBy_toTensor_of_triple_invariant`,
  `LGT.MPS.exists_projectiveRepresentation_withBlocksTensor_twist_eq` — Proposition
  `prop:InverseGaugeNES`, second part.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

open MPTensor MPSTensor

section Elimination

variable {α κ β : Type*} [Fintype α] [Fintype κ] [Fintype β] [DecidableEq β]
  {A : α → Matrix β β ℂ} {B : κ → Matrix β β ℂ} {R L : Matrix κ κ ℂ} {Θ : Matrix α α ℂ}
  {X : GL β ℂ}

omit [DecidableEq β] in
/-- Two matrices with the same traces against a set of matrices have the same traces against its
span. -/
theorem trace_mul_eq_of_mem_span {S : Set (Matrix β β ℂ)} {M M' N : Matrix β β ℂ}
    (hN : N ∈ Submodule.span ℂ S) (h : ∀ N ∈ S, (M * N).trace = (M' * N).trace) :
    (M * N).trace = (M' * N).trace :=
  LinearMap.eqOn_span (f := Matrix.traceLinearMap β ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ M)
    (g := Matrix.traceLinearMap β ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ M') h hN

omit [Fintype α] in
/-- **Eliminating a tensor that spans the identity.** If `Σ_b c_b B^b = 1`, the trace of an
ordered product `U_0 ⋯ U_{N-1}` is the sum over `b_0, …, b_{N-1}` of
`c_{b_0} ⋯ c_{b_{N-1}} tr(U_0 B^{b_0} ⋯ U_{N-1} B^{b_{N-1}})`. Source: arXiv:1708.00362v2,
proof of `prop:InverseGaugeNES` (line 2092, "use the assumption `𝟙 ∈ span{B^{k;m,n}}`
to eliminate the `B`s"). -/
theorem trace_prod_ofFn_eq_sum {c : κ → ℂ} (hc : ∑ b, c b • B b = 1) {N : ℕ}
    (U : Fin N → Matrix β β ℂ) :
    ((List.ofFn U).prod).trace = ∑ ch : Fin N → κ, (∏ l, c (ch l)) *
      ((List.ofFn fun l ↦ U l * B (ch l)).prod).trace := by
  have hU : U = fun l ↦ ∑ b, c b • (U l * B b) := by
    funext l
    simp only [← Matrix.mul_smul, ← Matrix.mul_sum, hc, Matrix.mul_one]
  conv_lhs => rw [hU]
  exact Matrix.trace_prod_ofFn_sum_smul (fun _ ↦ c) fun l b ↦ U l * B b

/-- The matter tensor `T^a = X (Θ · A)^a X⁻¹` which replaces `A^a` after the gauge transformations
at every matter site. Source: arXiv:1708.00362v2, proof of `prop:InverseGaugeNES`
(lines 2052–2078). -/
def conjTwist (Θ : Matrix α α ℂ) (A : α → Matrix β β ℂ) (X : GL β ℂ) : MPTensor α β :=
  fun a ↦ (X : Matrix β β ℂ) * (∑ i, Θ a i • A i) * (↑X⁻¹ : Matrix β β ℂ)

/-- **The gauge transformation at one matter site on three consecutive matrices**: if `𝓡 · B = B X`
and `𝓛 · B = X⁻¹ B`, then `B^b T^a B^{b'}` is the combination of the products `B^j A^i B^k` with the
coefficients `𝓡_{b j} Θ_{a i} 𝓛_{b' k}`. -/
theorem mul_conjTwist_mul (h : TransformsBy R L B X X) (U : Matrix β β ℂ) (b : κ) (a : α) (b' : κ) :
    U * B b * (conjTwist Θ A X a * B b') =
      ∑ j, ∑ i, ∑ k, (R b j * Θ a i * L b' k) • (U * B j * (A i * B k)) := by
  rw [← mul_sum_smul_mul_sum_smul_mul_sum_smul U B A B R Θ L, h.right, h.left]
  simp only [conjTwist, Matrix.mul_assoc]

/-- The products `B^b (TB)^u` are combinations of the products `B^j (AB)^w` with `|w| = |u|`. -/
theorem mul_evalWord_conjTwist_mem_span (h : TransformsBy R L B X X) (u : List (α × κ)) (b : κ) :
    B b * Kraus.evalWord (pairTensor (conjTwist Θ A X) B) u ∈ Submodule.span ℂ
      {M | ∃ j w, w.length = u.length ∧ B j * Kraus.evalWord (pairTensor A B) w = M} := by
  induction u generalizing b with
  | nil => exact Submodule.subset_span ⟨b, [], rfl, rfl⟩
  | cons p u ih =>
    have e : B b * Kraus.evalWord (pairTensor (conjTwist Θ A X) B) (p :: u) =
        LinearMap.mulLeft ℂ (B b * conjTwist Θ A X p.1)
          (B p.2 * Kraus.evalWord (pairTensor (conjTwist Θ A X) B) u) := by
      simp only [Kraus.evalWord_cons, LinearMap.mulLeft_apply, Matrix.mul_assoc]
    rw [e]
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft ℂ
      (B b * conjTwist Θ A X p.1)) (Submodule.span ℂ _))).2 ?_ (ih p.2)
    rintro _ ⟨j, w, hw, rfl⟩
    have e' := mul_conjTwist_mul (Θ := Θ) (A := A) h 1 b p.1 j
    simp only [Matrix.one_mul] at e'
    change B b * conjTwist Θ A X p.1 * (B j * _) ∈ Submodule.span ℂ _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (conjTwist Θ A X p.1), ← Matrix.mul_assoc, e']
    simp only [Matrix.sum_mul, Matrix.smul_mul]
    refine Submodule.sum_mem _ fun j' _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _
      fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', (i, k) :: w, by simp [hw], ?_⟩)
    simp only [Kraus.evalWord_cons, Matrix.mul_assoc]

/-- **One matter site.** The local symmetry `def:BABSymm` replaces one letter `A^a` by `T^a` in the
trace of a word of at least two pairs. -/
theorem trace_conjTwist_mul (h : TransformsBy R L B X X) (hsym : ∀ n, TripleInvariant R L Θ A B n)
    (a : α) (b : κ) {w : List (α × κ)} (hw : w ≠ []) :
    (conjTwist Θ A X a * (B b * Kraus.evalWord (pairTensor A B) w)).trace =
      (A a * (B b * Kraus.evalWord (pairTensor A B) w)).trace := by
  obtain ⟨v, x, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  have key := hsym v.length x.1 x.2 a b v.get
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get,
    Kraus.evalWord_cons] at key
  have e : ∀ T : Matrix β β ℂ, (T * (B b * Kraus.evalWord (pairTensor A B) (v.concat x))).trace =
      (A x.1 * B x.2 * (T * B b) * Kraus.evalWord (pairTensor A B) v).trace := fun T ↦ by
    rw [List.concat_eq_append, Kraus.evalWord_append, Matrix.mul_assoc (A x.1 * B x.2),
      Matrix.trace_mul_comm (A x.1 * B x.2)]
    simp only [Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc]
  rw [e, e, mul_conjTwist_mul h, Matrix.mul_assoc (A x.1 * B x.2), ← key]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc]

/-- **Replacing the matter tensor site by site.** Let `𝓡 · B = B X`, `𝓛 · B = X⁻¹ B`, and let
`𝓡 ⊗ Θ ⊗ 𝓛` fix `ψ_{AB}` on every chain of `N ≥ 2` pairs. Then the coefficients `tr(A B ⋯ A B)` of
these chains do not change when the first sites carry the letters `T^a B^b` in place of `A^a B^b`.
The source applies the local operators at every matter site at once (lines 2052–2078); here they
are applied one after the other. -/
theorem trace_evalWord_replace (h : TransformsBy R L B X X)
    (hsym : ∀ n, TripleInvariant R L Θ A B n) (u v : List (α × κ))
    (huv : 2 ≤ u.length + v.length) :
    (Kraus.evalWord (pairTensor (conjTwist Θ A X) B) u * Kraus.evalWord (pairTensor A B) v).trace =
      (Kraus.evalWord (pairTensor A B) (u ++ v)).trace := by
  induction u generalizing v with
  | nil => simp
  | cons p u ih =>
    have hspan : ∀ M : Matrix β β ℂ, (M * (B p.2 * Kraus.evalWord
        (pairTensor (conjTwist Θ A X) B) u) * Kraus.evalWord (pairTensor A B) v).trace =
        (Kraus.evalWord (pairTensor A B) v * M * (B p.2 * Kraus.evalWord
          (pairTensor (conjTwist Θ A X) B) u)).trace := fun M ↦ by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hrep := trace_mul_eq_of_mem_span (M := Kraus.evalWord (pairTensor A B) v *
      conjTwist Θ A X p.1) (M' := Kraus.evalWord (pairTensor A B) v * A p.1)
      (mul_evalWord_conjTwist_mem_span (Θ := Θ) (A := A) h u p.2) (by
        rintro _ ⟨j, w, hw, rfl⟩
        have hne : w ++ v ≠ [] := List.ne_nil_of_length_pos (by simp at huv ⊢; omega)
        have := trace_conjTwist_mul h hsym p.1 j hne
        rw [Kraus.evalWord_append, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (Kraus.evalWord _ v),
          Matrix.trace_mul_comm _ (Kraus.evalWord _ v)] at this
        simpa only [Matrix.mul_assoc] using this)
    rw [← hspan, ← hspan] at hrep
    have hv := ih (v ++ [p]) (by simp at huv ⊢; omega)
    simp only [Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil,
      Matrix.mul_one] at hv
    calc (Kraus.evalWord (pairTensor (conjTwist Θ A X) B) (p :: u) *
          Kraus.evalWord (pairTensor A B) v).trace =
        (A p.1 * (B p.2 * Kraus.evalWord (pairTensor (conjTwist Θ A X) B) u *
          Kraus.evalWord (pairTensor A B) v)).trace := by
          simpa only [Kraus.evalWord_cons, Matrix.mul_assoc] using hrep
      _ = (Kraus.evalWord (pairTensor A B) u * (Kraus.evalWord (pairTensor A B) v *
          (A p.1 * B p.2))).trace := by
          rw [← hv, ← Matrix.mul_assoc (Kraus.evalWord _ u) _ (A p.1 * B p.2),
            Matrix.trace_mul_comm _ (A p.1 * B p.2)]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [List.cons_append, Kraus.evalWord_cons, Kraus.evalWord_append]

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, on `N ≥ 2` sites.** Let
`𝓡 · B = B X` and `𝓛 · B = X⁻¹ B`, let the identity lie in the span of the matrices of `B`, and let
`𝓡 ⊗ Θ ⊗ 𝓛` at one matter site fix the matrix product vector `ψ_{AB}` of every chain of `n + 2`
pairs. Then `Θ^{⊗N}` fixes the matrix product vector `ψ_A` of `N ≥ 2` sites: `ψ_{Θ · A} = ψ_A`.
Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at lines 2050–2105. -/
theorem mpv_twist_eq_of_triple_invariant (h : TransformsBy R L B X X)
    (hone : (1 : Matrix β β ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ n, TripleInvariant R L Θ A B n) {n : ℕ} (σ : Fin (n + 2) → α) :
    mpv (fun a ↦ ∑ i, Θ a i • A i) σ = mpv A σ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hone
  have hT : GaugeEquiv (fun a ↦ ∑ i, Θ a i • A i) (conjTwist Θ A X) := ⟨X, fun _ ↦ rfl⟩
  rw [hT.sameMPV]
  simp only [mpv_eq, coeff_eq, evalWord_eq_prod, List.map_ofFn, Function.comp_def]
  rw [trace_prod_ofFn_eq_sum hc, trace_prod_ofFn_eq_sum hc]
  refine Finset.sum_congr rfl fun ch _ ↦ congrArg _ ?_
  simpa [evalWord_eq_prod, List.map_ofFn, Function.comp_def] using
    trace_evalWord_replace h hsym (List.ofFn fun l ↦ (σ l, ch l)) [] (by simp)

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, on one site**, from the one-pair
reading `SingleTripleInvariant` of Definition `def:BABSymm`. Source: arXiv:1708.00362v2,
`prop:InverseGaugeNES` (line 1055). -/
theorem mpv_twist_eq_of_single_triple_invariant (h : TransformsBy R L B X X)
    (hone : (1 : Matrix β β ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym₁ : SingleTripleInvariant R L Θ A B) (σ : Fin 1 → α) :
    mpv (fun a ↦ ∑ i, Θ a i • A i) σ = mpv A σ := by
  have hT : GaugeEquiv (fun a ↦ ∑ i, Θ a i • A i) (conjTwist Θ A X) := ⟨X, fun _ ↦ rfl⟩
  rw [hT.sameMPV]
  have key := trace_mul_eq_of_mem_span (M := conjTwist Θ A X (σ 0)) (M' := A (σ 0)) hone (by
    rintro _ ⟨b, rfl⟩
    rw [← singleTripleInvariant_iff.1 hsym₁, h.sum_mul_smul, conjTwist, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc])
  simpa [mpv_eq, coeff_eq] using key

/-- **The one-site relation of `prop:InverseGaugeNES`.** Under the hypotheses of
`mpv_twist_eq_of_triple_invariant`, `T^s = X (Θ · A)^s X⁻¹` and `A^s` have the same traces against
every word of `A` of positive length: `tr(T^s A^{i_1} ⋯ A^{i_N}) = tr(A^s A^{i_1} ⋯ A^{i_N})`.
This is the hypothesis of `lem:BAAAA_CFequ` with `S = A` and `T` in the source's proof (lines
2107–2143). -/
theorem trace_conjTwist_mul_evalWord_eq (h : TransformsBy R L B X X)
    (hone : (1 : Matrix β β ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ n, TripleInvariant R L Θ A B n) (s : α) {m : ℕ} (w : Fin (m + 1) → α) :
    (conjTwist Θ A X s * Kraus.evalWord A (List.ofFn w)).trace =
      (A s * Kraus.evalWord A (List.ofFn w)).trace := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hone
  have e : ∀ M : Matrix β β ℂ, (M * Kraus.evalWord A (List.ofFn w)).trace =
      ((List.ofFn (Fin.cons M fun l ↦ A (w l) : Fin (m + 2) → Matrix β β ℂ)).prod).trace :=
    fun M ↦ by
      rw [List.ofFn_cons, List.prod_cons, evalWord_eq_prod, List.map_ofFn, Function.comp_def]
  rw [e, e, trace_prod_ofFn_eq_sum hc, trace_prod_ofFn_eq_sum hc]
  refine Finset.sum_congr rfl fun ch _ ↦ congrArg _ ?_
  have := trace_evalWord_replace h hsym [(s, ch 0)] (List.ofFn fun l ↦ (w l, ch l.succ))
    (by simp; omega)
  simp only [List.cons_append, List.nil_append, evalWord_eq_prod, List.map_ofFn,
    Function.comp_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one] at this
  simpa only [List.ofFn_succ (n := m + 1), List.prod_cons, Fin.cons_zero, Fin.cons_succ] using this

end Elimination

section CanonicalForm

variable {κ : Type*} [Fintype κ] {d : ℕ} {Q : SectorDecomposition (Fin d)}

/-- The marked tensor of a sector decomposition is the matrix `⊕_j ⊕_q μ_{j,q} M_j^s`. -/
theorem markedTensor_eq_copyDiagonal
    (M : (j : Fin Q.basisCount) → MPTensor (Fin d) (Fin (Q.basisDim j))) (s : Fin d) :
    copySum Q (fun p ↦ M p.1) s = copyDiagonal Q fun p ↦ Q.weight p.1 p.2 • M p.1 s :=
  rfl

/-- `Σ_i Θ_{s i} A^i` for `A = ⊕_j ⊕_q μ_{j,q} A_j` is the marked tensor of the blocks
`Σ_i Θ_{s i} A_j^i`. -/
theorem sum_smul_toTensor_eq_markedTensor (Θ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d) :
    ∑ i, Θ s i • Q.toTensor i =
      copySum Q (fun p s ↦ ∑ i, Θ s i • Q.basis p.1 i) s := by
  rw [← copySum_copyTensor]
  simp only [copySum, sum_smul_copyDiagonal, Finset.smul_sum]
  congr 1
  funext p
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

private theorem trace_copySum_mul (Q : SectorDecomposition (Fin d))
    (M : (j : Fin Q.basisCount) → MPTensor (Fin d) (Fin (Q.basisDim j)))
    (s : Fin d) {n : ℕ} (w : Fin n → Fin d) :
    trace (copySum Q (fun p ↦ M p.1) s * Kraus.evalWord Q.toTensor (List.ofFn w)) =
      ∑ j, Q.coeff (1 + n) j * trace (M j s * Kraus.evalWord (Q.basis j) (List.ofFn w)) := by
  have he (l : List (Fin d)) : Kraus.evalWord Q.toTensor l =
      copyDiagonal Q fun p ↦ Q.weight p.1 p.2 ^ l.length • Kraus.evalWord (Q.basis p.1) l := by
    induction l with
    | nil => simp [copyDiagonal_one]
    | cons i l ih =>
      rw [Kraus.evalWord_cons, ih]
      change copyDiagonal Q (fun p ↦ Q.weight p.1 p.2 • Q.basis p.1 i) * _ = _
      rw [copyDiagonal_mul]
      simp only [List.length_cons, Kraus.evalWord_cons, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, pow_succ]
  rw [he, copySum, copyDiagonal_mul, copyDiagonal, Matrix.trace_reindex, List.length_ofFn]
  refine (Matrix.trace_blockDiagonal' (m := fun s ↦ Fin (Q.flatDim s)) _).trans ?_
  let f (p : Σ j, Fin (Q.copies j)) :=
    trace ((Q.weight p.1 p.2 • M p.1 s) *
      (Q.weight p.1 p.2 ^ n • Kraus.evalWord (Q.basis p.1) (List.ofFn w)))
  change (∑ i, f (Q.flatIndexEquiv.symm i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (∑ q : Fin (Q.copies j), f ⟨j, q⟩) =
    (∑ q : Fin (Q.copies j), Q.weight j q ^ (1 + n)) * _
  rw [Finset.sum_mul]
  simp only [f, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pow_add,
    pow_one, mul_assoc, mul_left_comm]

/-- **Proposition `prop:InverseGaugeNES`, the transformation law of a canonical form.** Let
`A = ⊕_j ⊕_q ν_{j,q} A_j` be in canonical form (TNLean's left-canonical presentation), and let
`𝓡 · B = B X`, `𝓛 · B = X⁻¹ B` with `X = ⊕_j ⊕_q X_j` block diagonal along the blocks of `A`. If
the identity lies in the span of the matrices of `B` and `𝓡 ⊗ Θ ⊗ 𝓛` fixes `ψ_{AB}` at one matter
site of every chain of `n + 2` pairs, then every basis tensor transforms by its block:
`Σ_i Θ_{a i} A_j^i = X_j⁻¹ A_j^a X_j`. The proof is the source's: `lem:BAAAA_CFequ` (TNLean's
`MPSTensor.SectorDecomposition.eq_zero_of_sum_coeff_mul_trace_eq_zero`) with `S = A`
and `T = X (Θ · A) X⁻¹`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof
at lines 2107–2143. -/
theorem basis_twist_eq_of_triple_invariant (hCF : IsLeftCanonicalBNTPresentation Q)
    {B : κ → Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ} {R L : Matrix κ κ ℂ}
    {Θ : Matrix (Fin d) (Fin d) ℂ} {X : (j : Fin Q.basisCount) → GL (Fin (Q.basisDim j)) ℂ}
    (h : TransformsBy R L B (copyDiagonalGL Q fun p ↦ X p.1) (copyDiagonalGL Q fun p ↦ X p.1))
    (hone : (1 : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ n, TripleInvariant R L Θ Q.toTensor B n) (j : Fin Q.basisCount) (a : Fin d) :
    ∑ i, Θ a i • Q.basis j i = (↑(X j)⁻¹ : Matrix _ _ ℂ) * Q.basis j a * (X j : Matrix _ _ ℂ) := by
  let C := fun j ↦ conjTwist Θ (Q.basis j) (X j)
  have key : C j a = Q.basis j a := sub_eq_zero.mp
    (Q.eq_zero_of_sum_coeff_mul_trace_eq_zero hCF.basis_isNormal
      hCF.basis_dim_pos hCF.basis_distinct 1 (C := fun k ↦ C k a - Q.basis k a)
      (fun n hn w ↦ ?_) j)
  · rw [← key]
    unfold C
    rw [conjTwist]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · simp only [Matrix.sub_mul, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [← trace_copySum_mul Q C a w, ← trace_copySum_mul Q Q.basis a w]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : copySum Q (fun p ↦ conjTwist Θ (Q.basis p.1) (X p.1)) a =
        conjTwist Θ Q.toTensor (copyDiagonalGL Q fun p ↦ X p.1) a := by
      rw [conjTwist, sum_smul_toTensor_eq_markedTensor]
      simp only [copySum, copyTensor, coe_copyDiagonalGL, coe_copyDiagonalGL_inv,
        copyDiagonal_mul, conjTwist, Matrix.mul_smul, Matrix.smul_mul]
    unfold C
    rw [e]
    exact trace_conjTwist_mul_evalWord_eq h hone hsym a w

/-- **Proposition `prop:InverseGaugeNES`, the transformation law of `A`.** Under the hypotheses of
`basis_twist_eq_of_triple_invariant`, `Θ · A = X⁻¹ A X` for `A = ⊕_j ⊕_q ν_{j,q} A_j`. Source:
arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at lines 2107–2143. -/
theorem tripleTransformsBy_toTensor_of_triple_invariant (hCF : IsLeftCanonicalBNTPresentation Q)
    {B : κ → Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ} {R L : Matrix κ κ ℂ}
    {Θ : Matrix (Fin d) (Fin d) ℂ} {X : (j : Fin Q.basisCount) → GL (Fin (Q.basisDim j)) ℂ}
    (h : TransformsBy R L B (copyDiagonalGL Q fun p ↦ X p.1) (copyDiagonalGL Q fun p ↦ X p.1))
    (hone : (1 : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ n, TripleInvariant R L Θ Q.toTensor B n) :
    TripleTransformsBy R L Θ Q.toTensor B (copyDiagonalGL Q fun p ↦ X p.1)
      (copyDiagonalGL Q fun p ↦ X p.1) := by
  refine ⟨h, fun a ↦ ?_⟩
  rw [sum_smul_toTensor_eq_markedTensor]
  simp only [basis_twist_eq_of_triple_invariant hCF h hone hsym]
  change _ = _ * copySum Q (copyTensor Q) a * _
  simp only [copySum, copyTensor, coe_copyDiagonalGL, coe_copyDiagonalGL_inv,
    copyDiagonal_mul, Matrix.mul_smul, Matrix.smul_mul]

end CanonicalForm

section SameBlockStructure

variable {κ α : Type*}

/-- **A canonical form with the block structure of `P`** (`eq:BsBlockStructure`): the same number
of basis tensors, the same bond dimensions and multiplicities `r_j`, with the basis tensors `A_j`
and the nonzero weights `ν_{j,q}`, so that `A = ⊕_j ⊕_q ν_{j,q} A_j` has the blocks of
`B = ⊕_j ⊕_q μ_{j,q} B_j`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1056,
"`A` is in CF with the same block structure as `B`") and `eq:BsBlockStructure` (line 842). -/
noncomputable def withBlocks (P : SectorDecomposition κ)
    (A : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
    (ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) (hν : ∀ j q, ν j q ≠ 0) :
    SectorDecomposition α where
  basisCount := P.basisCount
  basisDim := P.basisDim
  basis := A
  sectors := {
    copies := P.copies
    copies_pos := P.copies_pos
    weight := ν
    weight_ne_zero := hν }

/-- The tensor `A = ⊕_j ⊕_q ν_{j,q} A_j` of `withBlocks P A ν hν`, read on the bond space
`ℂ^{D_B}` of `P` (the two bond dimensions agree by definition). -/
noncomputable def withBlocksTensor (P : SectorDecomposition κ)
    (A : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
    (ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) (hν : ∀ j q, ν j q ≠ 0) :
    MPTensor α (Fin P.totalDim) :=
  (withBlocks P A ν hν).toTensor

end SameBlockStructure

section InverseGauge

variable {G : Type} [Group G] {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] {D : ℕ}

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry.** Let `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = X(g)⁻¹ B`, let the identity lie in the span of the matrices of `B`, and let `ψ_{AB}`
have the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition `def:BABSymm` at the first matter site of
every ring of `N ≥ 2` pairs, and its one-pair reading on one pair. Then `ψ_A` has the global
symmetry `Θ`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at
lines 2050–2105. -/
theorem isOnSiteSymmetric_of_triple_invariant {A : MPTensor α (Fin D)}
    {B : κ → Matrix (Fin D) (Fin D) ℂ} {R L : G → Matrix κ κ ℂ} {Θ : G →* Matrix α α ℂ}
    {X : G → GL (Fin D) ℂ} (h : ∀ g, TransformsBy (R g) (L g) B (X g) (X g))
    (hone : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ g n, TripleInvariant (R g) (L g) (Θ g) A B n)
    (hsym₁ : ∀ g, SingleTripleInvariant (R g) (L g) (Θ g) A B) :
    IsOnSiteSymmetric A Θ := fun g N σ ↦
  match N, σ with
  | 0, σ => by simp only [mpv_eq, coeff_eq, List.ofFn_zero, Kraus.evalWord_nil]
  | 1, σ => (mpv_twist_eq_of_single_triple_invariant (h g) hone (hsym₁ g) σ).symm
  | _ + 2, σ => (mpv_twist_eq_of_triple_invariant (h g) hone (hsym g) σ).symm

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, from the hypotheses of the
source.** Let `B` be in canonical form and let `ψ_B` have the local symmetry `𝓡(g) ⊗ 𝓛(g)` of
Definition `def:BBSymm`, on the first pair of every ring of `N ≥ 2` pairs, and let the identity lie
in the span of the matrices of `B`. If `ψ_{AB}` has the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of
Definition `def:BABSymm`, then `ψ_A` has the global symmetry `Θ`. Theorem
`thm:OnlyFieldGaugeGroup` supplies the virtual actions `X(g)`; the projective and unitary structure
of `𝓡` and `𝓛` is not used. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at
lines 2050–2105. -/
theorem isOnSiteSymmetric_of_matter_gauge_invariant {P : SectorDecomposition κ}
    (hCF : IsLeftCanonicalBNTPresentation P) {R L : G → Matrix κ κ ℂ}
    (hsymB : ∀ g n, PairInvariant (R g) (L g) P.toTensor n)
    (hone : (1 : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Submodule.span ℂ (Set.range P.toTensor))
    {A : MPTensor α (Fin P.totalDim)} {Θ : G →* Matrix α α ℂ}
    (hsym : ∀ g n, TripleInvariant (R g) (L g) (Θ g) A P.toTensor n)
    (hsym₁ : ∀ g, SingleTripleInvariant (R g) (L g) (Θ g) A P.toTensor) :
    IsOnSiteSymmetric A Θ := by
  choose X _ hX using fun g ↦ (isLeftCanonicalBNTExpansion_copyTensor hCF).toIsBNTExpansion
    |>.copySum_exists_gl_of_pair_invariant (isCopyGauge_copyTensor P) (hsymB g)
  exact isOnSiteSymmetric_of_triple_invariant hX hone hsym hsym₁

/-- **Proposition `prop:InverseGaugeNES`, from the hypotheses of the source.** Let `B` be in
canonical form, let `𝓡` be a unitary projective representation and let `ψ_B` have the local
symmetry `𝓡(g) ⊗ 𝓛(g)` of Definition `def:BBSymm` (on the first pair of every ring of `N ≥ 2`
pairs), so that Theorem `thm:OnlyFieldGaugeGroup` holds with the unitary projective
representation `X = ⊕_j ⊕_q X_j`
(`LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant`).
Let the identity lie in the span of the matrices of `B` and let `A` be in canonical form with the
block structure of `B`. If `ψ_{AB}` has the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition
`def:BABSymm`, then `A` transforms with the same `X`: `Θ(g) · A = X(g)⁻¹ A X(g)`. Source:
arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at lines 2107–2143. -/
theorem exists_projectiveRepresentation_withBlocksTensor_twist_eq [DecidableEq κ]
    {P : SectorDecomposition κ} (hCFB : IsLeftCanonicalBNTPresentation P) (γ : ScalarCocycle G)
    {R L : G → Matrix κ κ ℂ} (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup κ ℂ)
    (hsymB : ∀ g n, PairInvariant (R g) (L g) P.toTensor n)
    (hone : (1 : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Submodule.span ℂ (Set.range P.toTensor)) {d : ℕ}
    {A : (j : Fin P.basisCount) → MPTensor (Fin d) (Fin (P.basisDim j))}
    {ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ} {hν : ∀ j q, ν j q ≠ 0}
    (hCF : IsLeftCanonicalBNTPresentation (withBlocks P A ν hν))
    (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (hsym : ∀ g n, TripleInvariant (R g) (L g) (Θ g) (withBlocksTensor P A ν hν) P.toTensor n) :
    ∃ (Xb : (j : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim j) γ)
      (X : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ g, X.X g = copyDiagonalGL P fun p ↦ (Xb p.1).X g) ∧
      (∀ g, (X.X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin P.totalDim) ℂ) ∧
      ∀ g, TripleTransformsBy (R g) (L g) (Θ g) (withBlocksTensor P A ν hν) P.toTensor
        (X.X g) (X.X g) := by
  obtain ⟨Xb, X, -, -, hX, hXB, hXu⟩ :=
    toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant hCFB γ hR hRu hsymB
  refine ⟨Xb, X, hX, hXu, fun g ↦ ?_⟩
  have h := hXB g
  rw [hX g] at h ⊢
  exact tripleTransformsBy_toTensor_of_triple_invariant (Q := withBlocks P A ν hν) (B := P.toTensor)
    (X := fun j ↦ (Xb j).X g) hCF h hone (hsym g)

end InverseGauge

section Coupling

variable {G : Type} [Group G] {γ : ScalarCocycle G} {D : ℕ}

/-- `(Zᵀ ⊗ Y) · E = Z E Y` for the matrix-unit tensor `E^{(m,n)} = |m⟩⟨n|`. -/
theorem sum_transpose_kronecker_smul_matrixUnitTensor (Z Y : Matrix (Fin D) (Fin D) ℂ)
    (p : Fin D × Fin D) :
    ∑ q, (Zᵀ ⊗ₖ Y) p q • matrixUnitTensor D q = Z * matrixUnitTensor D p * Y := by
  have h : Zᵀ ⊗ₖ Y = (Zᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) *
      ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Y) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [h, ← sum_smul_sum_smul]
  simp only [sum_one_kronecker_smul_matrixUnitTensor, ← Matrix.smul_mul, ← Matrix.sum_mul,
    sum_transpose_kronecker_one_smul_matrixUnitTensor]

/-- The coefficients of a combination of matrix units are its entries. -/
theorem sum_smul_matrixUnitTensor_apply (c : Fin D × Fin D → ℂ) (m n : Fin D) :
    (∑ q, c q • matrixUnitTensor D q) m n = c (m, n) := by
  simp [matrixUnitTensor, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and]

/-- `X^∨ ⊗ X` acts on the matrix units by conjugation:
`(X^∨ ⊗ X)(g) · E = X(g)⁻¹ E X(g)`. -/
theorem sum_contragredientKronecker_smul_matrixUnitTensor
    (X : ProjectiveRepresentation (D := D) γ) (g : G) (p : Fin D × Fin D) :
    ∑ q, X.contragredientKronecker X g p q • matrixUnitTensor D q =
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * matrixUnitTensor D p *
        (X.X g : Matrix (Fin D) (Fin D) ℂ) := by
  rw [ProjectiveRepresentation.contragredientKronecker_apply]
  exact sum_transpose_kronecker_smul_matrixUnitTensor _ _ p

/-- `(X^∨ ⊗ X)(g)` is the identity exactly when `X(g)` is a scalar matrix. -/
theorem contragredientKronecker_self_eq_one_iff (X : ProjectiveRepresentation (D := D) γ)
    (g : G) :
    X.contragredientKronecker X g = 1 ↔
      (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Set.range (Matrix.scalar (Fin D)) := by
  have key : X.contragredientKronecker X g = 1 ↔ ∀ p,
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * matrixUnitTensor D p * X.X g =
        matrixUnitTensor D p := by
    simp only [← sum_contragredientKronecker_smul_matrixUnitTensor]
    constructor
    · intro h p
      simp [h, Matrix.one_apply, ite_smul]
    · intro h
      ext p q
      rw [← sum_smul_matrixUnitTensor_apply (X.contragredientKronecker X g p) q.1 q.2, h p]
      simp [matrixUnitTensor, Matrix.single_apply, Matrix.one_apply, Prod.ext_iff]
  rw [key, Matrix.mem_range_scalar_iff_commute_single', Prod.forall]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  rw [Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul]
  exact Iff.rfl

/-- **The coupling of matter to a gauge field with a local symmetry, from the virtual action.**
Let `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B` for a projective representation `X`. The
matrix units `A^{(m,n)} = |m⟩⟨n|` on the matter space `ℂ^D ⊗ ℂ^D`, with the linear
representation `Θ = X^∨ ⊗ X`, satisfy `Θ(g) · A = X(g)⁻¹ A X(g)`; `Θ` is unitary when `X` is,
and `Θ(g)` is trivial exactly when `X(g)` is a scalar. Then `ψ_{AB}` has the local symmetry
`𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition `def:BABSymm` at every pair of every ring of `N ≥ 2` pairs
(and its one-pair reading), and `ψ_A` has the global symmetry `Θ`. Source: arXiv:1708.00362v2,
`prop:invGauge1` (line 1048), proof at lines 2381–2398, with the matrix units in place of the
Clebsch–Gordan tensors `A^{(k)}`. -/
theorem exists_matter_coupling_of_twist_eq {κ : Type*} [Fintype κ]
    (X : ProjectiveRepresentation (D := D) γ) (B : κ → Matrix (Fin D) (Fin D) ℂ)
    {R L : G → Matrix κ κ ℂ} (h : ∀ g, TransformsBy (R g) (L g) B (X.X g) (X.X g)) :
    ∃ (A : MPTensor (Fin D × Fin D) (Fin D))
      (Θ : G →* Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      (∀ g, TripleTransformsBy (R g) (L g) (Θ g) A B (X.X g) (X.X g)) ∧
      (∀ g, Θ g = 1 ↔ (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Set.range (Matrix.scalar (Fin D))) ∧
      ((∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ) →
        ∀ g, Θ g ∈ unitaryGroup (Fin D × Fin D) ℂ) ∧
      (∀ g, RingTripleInvariant (R g) (L g) (Θ g) A B) ∧
      (∀ g, SingleTripleInvariant (R g) (L g) (Θ g) A B) ∧ IsOnSiteSymmetric A Θ := by
  have hΘ := sum_contragredientKronecker_smul_matrixUnitTensor X
  have hT : ∀ g, TripleTransformsBy (R g) (L g) (X.contragredientKronecker X g)
      (matrixUnitTensor D) B (X.X g) (X.X g) := fun g ↦ ⟨h g, hΘ g⟩
  exact ⟨matrixUnitTensor D, X.contragredientKronecker X, hT,
    contragredientKronecker_self_eq_one_iff X,
    fun hX g ↦ ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup hX hX g,
    fun g ↦ (hT g).ringTripleInvariant, fun g ↦ (hT g).singleTripleInvariant,
    fun g ↦ GaugeEquiv.sameMPV ⟨(X.X g)⁻¹, fun a ↦ by rw [inv_inv]; exact hΘ g a⟩⟩

/-- **Proposition `prop:invGauge1`.** Let `B` be in canonical form, let `𝓡` be a unitary
projective representation with multiplier `γ`, and let `ψ_B` have the local symmetry
`𝓡(g) ⊗ 𝓛(g)` of Definition `def:BBSymm` (on the first pair of every ring of `N ≥ 2` pairs),
so that Theorem `thm:OnlyFieldGaugeGroup` gives the unitary projective representation
`X = ⊕_j ⊕_q X_j` with `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B`. Then there are a tensor
`A` and a unitary linear representation `Θ` such that `ψ_{AB}` has the local symmetry
`𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition `def:BABSymm` and `ψ_A` has the global symmetry `Θ`; `Θ(g)`
is trivial exactly when `X(g)` is a scalar. Source: arXiv:1708.00362v2, `prop:invGauge1`
(line 1048), proof at lines 2381–2398. -/
theorem exists_matter_coupling_of_gauge_invariant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : SectorDecomposition κ} (hCF : IsLeftCanonicalBNTPresentation P) (γ : ScalarCocycle G)
    {R L : G → Matrix κ κ ℂ} (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup κ ℂ)
    (hsym : ∀ g n, PairInvariant (R g) (L g) P.toTensor n) :
    ∃ (X : ProjectiveRepresentation (D := P.totalDim) γ)
      (A : MPTensor (Fin P.totalDim × Fin P.totalDim) (Fin P.totalDim))
      (Θ : G →* Matrix (Fin P.totalDim × Fin P.totalDim) (Fin P.totalDim × Fin P.totalDim) ℂ),
      (∀ g, TripleTransformsBy (R g) (L g) (Θ g) A P.toTensor (X.X g) (X.X g)) ∧
      (∀ g, Θ g = 1 ↔ (X.X g : Matrix _ _ ℂ) ∈ Set.range (Matrix.scalar (Fin P.totalDim))) ∧
      (∀ g, Θ g ∈ unitaryGroup (Fin P.totalDim × Fin P.totalDim) ℂ) ∧
      (∀ g, RingTripleInvariant (R g) (L g) (Θ g) A P.toTensor) ∧
      (∀ g, SingleTripleInvariant (R g) (L g) (Θ g) A P.toTensor) ∧ IsOnSiteSymmetric A Θ := by
  obtain ⟨-, X, -, -, -, hX, hXu⟩ :=
    toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant hCF γ hR hRu hsym
  obtain ⟨A, Θ, hT, hΘ1, hΘu, hsym₂, hsym₁, hglob⟩ :=
    exists_matter_coupling_of_twist_eq X P.toTensor hX
  exact ⟨X, A, Θ, hT, hΘ1, hΘu hXu, hsym₂, hsym₁, hglob⟩

end Coupling

end MPS

end LGT
