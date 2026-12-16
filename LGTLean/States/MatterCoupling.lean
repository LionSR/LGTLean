/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Kronecker.FiniteKroneckerProduct
import TNLean.MPS.Tensor.Gauge.OnSiteSymmetry
import TNLean.MPS.MPDO.Vertical.RepresentativeGroupedMarkedLemmaL
import LGTLean.States.CompleteReducibility
import LGTLean.States.GaugingGlobalSymmetry
import LGTLean.States.PureGaugeSymmetryCF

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
  `LGT.MPS.triple_invariant_of_twist_eq`. The source (lines 2381–2398) instead picks one
  irreducible `D^{J(k)}` in `\overline{D^{j_k}} ⊗ D^{j_k}` for each irreducible block of `X` and
  the Clebsch–Gordan tensor of Example `ex:Aconstr1`. The proposition asserts existence, so
  either construction proves it. The source calls the representations "non-trivial" (line 1047)
  without a statement; here `Θ(g) = 1` exactly when `X(g)` is a scalar
  (`LGT.MPS.contragredientKronecker_self_eq_one_iff`). When every `X(g)` is a scalar, every
  representation coupling through `Θ(g) · A = X(g)⁻¹ A X(g)` acts trivially on the span of `A`,
  the source's choice `J(k) = 0` included.
* **`prop:InverseGaugeNES`, first part.** If moreover the identity lies in the span of the
  matrices of `B`, then any `A` and `Θ` with the local symmetry of Definition `def:BABSymm` give
  `ψ_A` the global symmetry `Θ`. The proof is the source's (lines 2050–2101): the transformation
  laws of `B` turn `𝓡 ⊗ Θ ⊗ 𝓛` into `X (Θ · A) X⁻¹` between the matrices of `B`
  (`LGT.MPS.trace_evalWord_replace`, one matter site at a time), the expansion
  `Σ_b c_b B^b = 1` removes the `B`s (`LGT.MPS.trace_prod_ofFn_eq_sum`), and the `X`s cancel.
* **`prop:InverseGaugeNES`, second part.** If in addition `A` is in canonical form with the block
  structure of `B` (`eq:BsBlockStructure`, `LGT.MPS.withBlocks`), then `Θ(g) · A = X(g)⁻¹ A X(g)`
  with the same `X(g)`. The proof is the source's (lines 2102–2143): Lemma `lem:BAAAA_CFequ`
  (TNLean's `MPSTensor.IsLeftCanonicalBNTPresentation.markedTensor_basis_eq_of_trace_agree`)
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
site and `𝓡(g) 𝓛(g)` on the gauge-field site, as in `LGT.MPS.single_triple_invariant_of_twist_eq`.
The first part of `prop:InverseGaugeNES` uses only `𝓡(g) · B = B X(g)`, `𝓛(g) · B = X(g)⁻¹ B`
and the span condition, not the canonical form of `B` beyond Lemma `thm:InvFieldTensor`
(`LGT.MPS.toTensor_exists_gl_of_pair_invariant`); the second part, stated for any block-diagonal
`X` with these transformation laws, needs no canonical form of `B` at all. The source's proof
also mentions Theorem `thm:GlobalSymmVirtTrans` for `A` in canonical form (line 2102); that
remark is not part of the statement and is not used.

The lemmas of the sections `Words` and `Replacement` mention no gauge theory; they belong in
TNLean next to `MPTensor.mpv` and move there with the next TNLean pin, with
`LGT.MPS.mpv_comp_add`.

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
  `LGT.MPS.withBlocksTensor_twist_eq_of_triple_invariant`,
  `LGT.MPS.exists_projectiveRepresentation_withBlocksTensor_twist_eq` — Proposition
  `prop:InverseGaugeNES`, second part.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

open MPTensor MPSTensor

section Words

variable {ι β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- The evaluation of a word is the ordered product of its letters. -/
theorem evalWord_eq_prod_map [Fintype β] [DecidableEq β] (K : ι → Matrix β β ℂ) (w : List ι) :
    Kraus.evalWord K w = (w.map K).prod := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

/-- The trace of a word is invariant under cyclic rotation of the word. -/
theorem trace_evalWord_append_comm (K : ι → Matrix β β ℂ) (u v : List ι) :
    (Kraus.evalWord K (u ++ v)).trace = (Kraus.evalWord K (v ++ u)).trace := by
  rw [Kraus.evalWord_append, Kraus.evalWord_append, Matrix.trace_mul_comm]

/-- Conjugating every letter by `X` and `X' = X⁻¹` conjugates the evaluation of a word. -/
theorem evalWord_conj {X X' : Matrix β β ℂ} (hXX' : X * X' = 1) (hX'X : X' * X = 1)
    (K : ι → Matrix β β ℂ) (w : List ι) :
    Kraus.evalWord (fun i ↦ X * K i * X') w = X * Kraus.evalWord K w * X' := by
  induction w with
  | nil => simp [hXX']
  | cons i w ih =>
    rw [Kraus.evalWord_cons, Kraus.evalWord_cons, ih]
    calc X * K i * X' * (X * Kraus.evalWord K w * X') =
        X * K i * (X' * X) * Kraus.evalWord K w * X' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hX'X, Matrix.mul_one, Matrix.mul_assoc X]

/-- **Eliminating a tensor that spans the identity.** If `Σ_b c_b B^b = 1`, the trace of an
ordered product `U_0 ⋯ U_{N-1}` is the sum over `b_0, …, b_{N-1}` of
`c_{b_0} ⋯ c_{b_{N-1}} tr(U_0 B^{b_0} ⋯ U_{N-1} B^{b_{N-1}})`. Source: arXiv:1708.00362v2,
proof of `prop:InverseGaugeNES` (lines 2080–2081, "use the assumption `𝟙 ∈ span{B^{k;m,n}}`
to eliminate the `B`s"). -/
theorem trace_prod_ofFn_eq_sum {κ : Type*} [Fintype κ] {B : κ → Matrix β β ℂ} {c : κ → ℂ}
    (hc : ∑ b, c b • B b = 1) {N : ℕ} (U : Fin N → Matrix β β ℂ) :
    ((List.ofFn U).prod).trace = ∑ ch : Fin N → κ, (∏ l, c (ch l)) *
      ((List.ofFn fun l ↦ U l * B (ch l)).prod).trace := by
  have hU : U = fun l ↦ ∑ b, c b • (U l * B b) := by
    funext l
    simp only [← Matrix.mul_smul, ← Matrix.mul_sum, hc, Matrix.mul_one]
  conv_lhs => rw [hU]
  exact Matrix.trace_prod_ofFn_sum_smul (fun _ ↦ c) fun l b ↦ U l * B b

/-- Conjugating every letter by `X` and `X' = X⁻¹` does not change the matrix product vector. -/
theorem mpv_conj {X X' : Matrix β β ℂ} (hXX' : X * X' = 1) (hX'X : X' * X = 1)
    (M : ι → Matrix β β ℂ) {N : ℕ} (σ : Fin N → ι) :
    mpv (fun i ↦ X * M i * X') σ = mpv M σ := by
  simp only [mpv_eq, coeff_eq, evalWord_conj hXX' hX'X]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX'X, Matrix.one_mul]

/-- If `Σ_b c_b B^b = 1`, then `tr M = Σ_b c_b tr(M B^b)`. -/
theorem trace_eq_sum_trace_mul {κ : Type*} [Fintype κ] {B : κ → Matrix β β ℂ} {c : κ → ℂ}
    (hc : ∑ b, c b • B b = 1) (M : Matrix β β ℂ) :
    M.trace = ∑ b, c b * (M * B b).trace := by
  conv_lhs => rw [← Matrix.mul_one M, ← hc]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]

end Words

section Replacement

variable {α κ β : Type*} [Fintype α] [Fintype κ] [Fintype β] [DecidableEq β]
  {A : α → Matrix β β ℂ} {B : κ → Matrix β β ℂ} {R L : Matrix κ κ ℂ} {Θ : Matrix α α ℂ}
  {X X' : Matrix β β ℂ}

omit [DecidableEq β] in
/-- **The gauge transformation at one matter site on three consecutive matrices.** If
`𝓡 · B = B X` and `𝓛 · B = X' B`, then for any left factor `U`,
`Σ_{j,i,k} 𝓡_{b j} Θ_{a i} 𝓛_{b' k} U B^j A^i B^k = U B^b T^a B^{b'}` with
`T^a = X (Θ · A)^a X'`. -/
theorem sum_triple_smul_mul (hR : ∀ b, ∑ j, R b j • B j = B b * X)
    (hL : ∀ b, ∑ k, L b k • B k = X' * B b) (U : Matrix β β ℂ) (b : κ) (a : α) (b' : κ) :
    ∑ j, ∑ i, ∑ k, (R b j * Θ a i * L b' k) • (U * B j * (A i * B k)) =
      U * B b * (X * (∑ i, Θ a i • A i) * X' * B b') := by
  calc ∑ j, ∑ i, ∑ k, (R b j * Θ a i * L b' k) • (U * B j * (A i * B k)) =
      ∑ j, R b j • ∑ i, Θ a i • ∑ k, L b' k • (U * B j * (A i * B k)) := by
        simp only [Finset.smul_sum, smul_smul, mul_assoc]
    _ = U * (∑ j, R b j • B j) * ((∑ i, Θ a i • A i) * ∑ k, L b' k • B k) := by
        have e1 : (∑ i, Θ a i • A i) * ∑ k, L b' k • B k =
            ∑ i, Θ a i • ∑ k, L b' k • (A i * B k) := by
          rw [Matrix.sum_mul]
          simp only [Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
        rw [e1, Matrix.mul_sum (M := U), Matrix.sum_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_assoc,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [smul_comm (R b _), smul_comm (R b _)]
    _ = _ := by
        rw [hR, hL]
        simp only [Matrix.mul_assoc]

omit [DecidableEq β] in
/-- The trace form of `sum_triple_smul_mul`, with the products associated to the right and
`T^a = X (Θ · A)^a X'`. -/
theorem trace_mul_triple_eq_sum {T : α → Matrix β β ℂ}
    (hT : ∀ a, X * (∑ i, Θ a i • A i) * X' = T a) (hR : ∀ b, ∑ j, R b j • B j = B b * X)
    (hL : ∀ b, ∑ k, L b k • B k = X' * B b) (P U Q : Matrix β β ℂ) (b : κ) (a : α) (b' : κ) :
    (P * (U * (B b * (T a * (B b' * Q))))).trace =
      ∑ j, ∑ i, ∑ k, R b j * Θ a i * L b' k * (P * (U * (B j * (A i * (B k * Q))))).trace := by
  have h := sum_triple_smul_mul (Θ := Θ) (A := A) hR hL U b a b'
  rw [hT] at h
  rw [show P * (U * (B b * (T a * (B b' * Q)))) = P * (U * B b * (T a * B b')) * Q by
    simp only [Matrix.mul_assoc], ← h]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]

/-- **Replacing the matter tensor site by site.** Let `𝓡 · B = B X`, `𝓛 · B = X' B` with
and let `𝓡 ⊗ Θ ⊗ 𝓛`, on the gauge field of the first pair and the matter and gauge
field of the second, fix the coefficients `tr(A B ⋯ A B)` of the chain of `N ≥ 2` pairs. Then
the coefficients do not change when the first sites of the chain carry the letters
`T^a B^b` with `T^a = X (Θ · A)^a X'` in place of `A^a B^b`. The source applies the local
operators at every matter site at once (lines 2052–2078); here they are applied one after
the other, each to a chain in which the previous sites are already replaced. -/
theorem trace_evalWord_replace {T : α → Matrix β β ℂ}
    (hT : ∀ a, X * (∑ i, Θ a i • A i) * X' = T a) (hR : ∀ b, ∑ j, R b j • B j = B b * X)
    (hL : ∀ b, ∑ k, L b k • B k = X' * B b)
    (hsym : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : List (α × κ)),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) ((a₀, j) :: (i, k) :: w)).trace =
        (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) ((a₀, b₀) :: (a₁, b₁) :: w)).trace)
    (u v : List (α × κ)) (huv : 2 ≤ u.length + v.length) :
    (Kraus.evalWord (fun q : α × κ ↦ T q.1 * B q.2) u *
        Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) v).trace =
      (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) (u ++ v)).trace := by
  have hsym' : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : List (α × κ)),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k * (A a₀ * (B j * (A i * (B k *
          Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) w)))).trace =
        (A a₀ * (B b₀ * (A a₁ * (B b₁ *
          Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) w)))).trace := fun a₀ b₀ a₁ b₁ w ↦ by
    simpa only [Kraus.evalWord_cons, Matrix.mul_assoc] using hsym a₀ b₀ a₁ b₁ w
  have hstep := trace_mul_triple_eq_sum hT hR hL
  suffices h : ∀ (n : ℕ) (u v : List (α × κ)), u.length = n → 2 ≤ n + v.length →
      (Kraus.evalWord (fun q : α × κ ↦ T q.1 * B q.2) u *
        Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) v).trace =
      (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) (u ++ v)).trace from h _ u v rfl huv
  intro n
  induction n with
  | zero =>
    intro u v hu _
    simp [List.length_eq_zero_iff.1 hu]
  | succ n ih =>
    intro u v hu huv
    rcases List.eq_nil_or_concat u with rfl | ⟨u₀, p, rfl⟩
    · simp at hu
    rcases List.eq_nil_or_concat u₀ with rfl | ⟨u₁, x, rfl⟩
    · rcases List.eq_nil_or_concat v with rfl | ⟨v₁, x, rfl⟩
      · simp at hu huv
        omega
      simp only [List.concat_eq_append, List.nil_append, List.cons_append, Kraus.evalWord_append,
        Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc]
      set W := Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) v₁
      have h1 := hstep 1 (A x.1) W x.2 p.1 p.2
      simp only [Matrix.one_mul] at h1
      calc (T p.1 * (B p.2 * (W * (A x.1 * B x.2)))).trace =
          (A x.1 * B x.2 * (T p.1 * (B p.2 * W))).trace := by
            rw [Matrix.trace_mul_comm (A x.1 * B x.2)]
            simp only [Matrix.mul_assoc]
        _ = (A x.1 * B x.2 * (A p.1 * (B p.2 * W))).trace := by
            simp only [Matrix.mul_assoc]
            rw [h1, hsym' x.1 x.2 p.1 p.2 v₁]
        _ = _ := by
            rw [Matrix.trace_mul_comm (A x.1 * B x.2)]
            simp only [Matrix.mul_assoc]
    · simp only [List.concat_eq_append, List.length_append, List.length_cons, List.length_nil]
        at hu
      simp only [List.concat_eq_append, List.append_assoc, List.cons_append, List.nil_append,
        Kraus.evalWord_append, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one,
        Matrix.mul_assoc]
      rw [hstep]
      have hih : ∀ (j : κ) (i : α) (k : κ),
          (Kraus.evalWord (fun q : α × κ ↦ T q.1 * B q.2) u₁ * (T x.1 * (B j * (A i * (B k *
            Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) v))))).trace =
          (A x.1 * (B j * (A i * (B k *
            Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) (v ++ u₁))))).trace := fun j i k ↦ by
        have := ih (u₁ ++ [(x.1, j)]) ((i, k) :: v) (by simp; omega) (by simp; omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append, Kraus.evalWord_append,
          Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Matrix.mul_assoc] at this
        rw [this, Kraus.evalWord_append, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      simp only [hih, hsym']
      rw [Kraus.evalWord_append,
        Matrix.trace_mul_comm (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) u₁)]
      simp only [Matrix.mul_assoc]

/-- Definition `def:BABSymm` at the first matter site, written for words. -/
theorem trace_evalWord_of_triple_invariant
    (hsym : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (n : ℕ) (w : Fin n → α × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : List (α × κ)) :
    ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
        (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) ((a₀, j) :: (i, k) :: w)).trace =
      (Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) ((a₀, b₀) :: (a₁, b₁) :: w)).trace := by
  simpa only [mpv_eq, coeff_eq, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_get] using hsym a₀ b₀ a₁ b₁ w.length w.get

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, on `N ≥ 2` sites.** Let
`𝓡 · B = B X` and `𝓛 · B = X' B` with `X X' = 1`, let the identity be a combination
`Σ_b c_b B^b = 1` of the matrices of `B`, and let `𝓡 ⊗ Θ ⊗ 𝓛` on the gauge field of one pair and
the matter and gauge field of the next fix the matrix product vector `ψ_{AB}` of every chain of
`n + 2` pairs. Then `Θ^{⊗N}` fixes the matrix product vector `ψ_A` of `N ≥ 2` sites:
`ψ_{Θ · A} = ψ_A`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at
lines 2050–2101. -/
theorem mpv_twist_eq_of_triple_invariant (hXX' : X * X' = 1)
    (hR : ∀ b, ∑ j, R b j • B j = B b * X) (hL : ∀ b, ∑ k, L b k • B k = X' * B b)
    {c : κ → ℂ} (hc : ∑ b, c b • B b = 1)
    (hsym : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (n : ℕ) (w : Fin n → α × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    {n : ℕ} (σ : Fin (n + 2) → α) :
    mpv (fun a ↦ ∑ i, Θ a i • A i) σ = mpv A σ := by
  have hX'X : X' * X = 1 := mul_eq_one_comm.mp hXX'
  have hsymL := trace_evalWord_of_triple_invariant hsym
  rw [← mpv_conj hXX' hX'X]
  simp only [mpv_eq, coeff_eq, evalWord_eq_prod_map, List.map_ofFn, Function.comp_def]
  rw [trace_prod_ofFn_eq_sum hc, trace_prod_ofFn_eq_sum hc]
  refine Finset.sum_congr rfl fun ch _ ↦ congrArg _ ?_
  have h := trace_evalWord_replace (T := fun a ↦ X * (∑ i, Θ a i • A i) * X') (fun _ ↦ rfl)
    hR hL hsymL (List.ofFn fun l ↦ (σ l, ch l)) [] (by simp)
  simpa only [evalWord_eq_prod_map, List.map_ofFn, Function.comp_def, List.map_nil,
    List.prod_nil, Matrix.mul_one, List.append_nil] using h

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, on one site.** On the ring of one
pair the gauge-field sites of the two neighbouring pairs coincide, and Definition `def:BABSymm`
is read as `Θ` on the matter site and `𝓡 𝓛` on the gauge-field site (as in
`LGT.MPS.single_triple_invariant_of_twist_eq`). Under the other hypotheses of
`mpv_twist_eq_of_triple_invariant`, `Θ` fixes `ψ_A` on one site. Source: arXiv:1708.00362v2,
`prop:InverseGaugeNES` (line 1055). -/
theorem mpv_twist_eq_of_single_triple_invariant (hXX' : X * X' = 1)
    (hR : ∀ b, ∑ j, R b j • B j = B b * X) (hL : ∀ b, ∑ k, L b k • B k = X' * B b)
    {c : κ → ℂ} (hc : ∑ b, c b • B b = 1)
    (hsym₁ : ∀ σ : Fin 1 → α × κ, ∑ i, ∑ j, Θ (σ 0).1 i * (R * L) (σ 0).2 j *
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Function.update σ 0 (i, j)) =
      mpv (fun q : α × κ ↦ A q.1 * B q.2) σ)
    (σ : Fin 1 → α) :
    mpv (fun a ↦ ∑ i, Θ a i • A i) σ = mpv A σ := by
  have hX'X : X' * X = 1 := mul_eq_one_comm.mp hXX'
  have hRL : ∀ b, ∑ j, (R * L) b j • B j = X' * (B b * X) := fun b ↦ by
    rw [← sum_smul_sum_smul]
    simp only [hL, ← Matrix.mul_smul, ← Matrix.mul_sum, hR]
  have h1 : ∀ b, (X * (∑ i, Θ (σ 0) i • A i) * X' * B b).trace = (A (σ 0) * B b).trace :=
    fun b ↦ by
      have h := hsym₁ fun _ ↦ (σ 0, b)
      simp only [mpv_eq, coeff_eq, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
        Kraus.evalWord_nil, Matrix.mul_one, Function.update_self] at h
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [← hRL]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← mpv_conj hXX' hX'X]
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_one]
  rw [trace_eq_sum_trace_mul hc, trace_eq_sum_trace_mul hc (A (σ 0))]
  simp only [h1]

/-- **The one-site relation of `prop:InverseGaugeNES`.** Under the hypotheses of
`mpv_twist_eq_of_triple_invariant`, `T^s = X (Θ · A)^s X'` and `A^s` have the same traces
against every word of `A` of positive length:
`tr(T^s A^{i_1} ⋯ A^{i_N}) = tr(A^s A^{i_1} ⋯ A^{i_N})`.
This is the hypothesis of `lem:BAAAA_CFequ` with `S = A` and `T` in the source's proof
(lines 2102–2143). -/
theorem trace_twist_mul_evalWord_eq
    (hR : ∀ b, ∑ j, R b j • B j = B b * X) (hL : ∀ b, ∑ k, L b k • B k = X' * B b)
    {c : κ → ℂ} (hc : ∑ b, c b • B b = 1)
    (hsym : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (n : ℕ) (w : Fin n → α × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (s : α) {m : ℕ} (w : Fin (m + 1) → α) :
    (X * (∑ i, Θ s i • A i) * X' * Kraus.evalWord A (List.ofFn w)).trace =
      (A s * Kraus.evalWord A (List.ofFn w)).trace := by
  have hsymL := trace_evalWord_of_triple_invariant hsym
  have e : ∀ M : Matrix β β ℂ, (M * Kraus.evalWord A (List.ofFn w)).trace =
      ((List.ofFn (Fin.cons M fun l ↦ A (w l) : Fin (m + 2) → Matrix β β ℂ)).prod).trace :=
    fun M ↦ by
      rw [List.ofFn_succ (f := (Fin.cons M fun l ↦ A (w l) : Fin (m + 2) → Matrix β β ℂ)),
        List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, evalWord_eq_prod_map, List.map_ofFn,
        Function.comp_def]
  rw [e, e, trace_prod_ofFn_eq_sum hc, trace_prod_ofFn_eq_sum hc]
  refine Finset.sum_congr rfl fun ch _ ↦ congrArg _ ?_
  have h := trace_evalWord_replace (T := fun a ↦ X * (∑ i, Θ a i • A i) * X') (fun _ ↦ rfl)
    hR hL hsymL [(s, ch 0)] (List.ofFn fun l ↦ (w l, ch l.succ)) (by simp; omega)
  simp only [List.cons_append, List.nil_append, evalWord_eq_prod_map, List.map_ofFn,
    Function.comp_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Matrix.mul_one] at h
  simp only [List.ofFn_succ (n := m + 1), List.prod_cons, Fin.cons_zero, Fin.cons_succ]
  exact h

end Replacement

section CanonicalForm

variable {κ : Type*} [Fintype κ] {d : ℕ} {Q : SectorDecomposition (Fin d)}

/-- The marked tensor of a sector decomposition is the matrix `⊕_j ⊕_q μ_{j,q} M_j^s`. -/
theorem markedTensor_eq_copyDiagonal
    (M : (j : Fin Q.basisCount) → MPTensor (Fin d) (Fin (Q.basisDim j))) (s : Fin d) :
    Q.markedTensor M s = copyDiagonal Q fun p ↦ Q.weight p.1 p.2 • M p.1 s :=
  rfl

/-- The marked tensor of the blocks `Y_j M_j Y'_j` is `(⊕_j ⊕_q Y_j) M (⊕_j ⊕_q Y'_j)`. -/
theorem markedTensor_conj
    (Y Y' : (j : Fin Q.basisCount) → Matrix (Fin (Q.basisDim j)) (Fin (Q.basisDim j)) ℂ)
    (M : (j : Fin Q.basisCount) → MPTensor (Fin d) (Fin (Q.basisDim j))) (s : Fin d) :
    Q.markedTensor (fun j s ↦ Y j * M j s * Y' j) s =
      copyBlockDiagonal Q Y * Q.markedTensor M s * copyBlockDiagonal Q Y' := by
  simp only [markedTensor_eq_copyDiagonal, copyBlockDiagonal, copyDiagonal_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- `Σ_i Θ_{s i} A^i` for `A = ⊕_j ⊕_q μ_{j,q} A_j` is the marked tensor of the blocks
`Σ_i Θ_{s i} A_j^i`. -/
theorem sum_smul_toTensor_eq_markedTensor (Θ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d) :
    ∑ i, Θ s i • Q.toTensor i = Q.markedTensor (fun j s ↦ ∑ i, Θ s i • Q.basis j i) s := by
  rw [← copySum_copyTensor, markedTensor_eq_copyDiagonal]
  simp only [copySum, sum_smul_copyDiagonal, Finset.smul_sum]
  congr 1
  funext p
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- **Proposition `prop:InverseGaugeNES`, the transformation law of a canonical form.** Let
`A = ⊕_j ⊕_q ν_{j,q} A_j` be in canonical form (TNLean's left-canonical presentation), and let
`𝓡 · B = B X`, `𝓛 · B = X' B` with `X = ⊕_j ⊕_q Y_j` and `X' = ⊕_j ⊕_q Y'_j`,
`Y_j Y'_j = 1`, block diagonal along the blocks of `A`. If `Σ_b c_b B^b = 1` and
`𝓡 ⊗ Θ ⊗ 𝓛` fixes `ψ_{AB}` at the first matter site of every chain of `n + 2` pairs, then every
basis tensor transforms by its block: `Σ_i Θ_{a i} A_j^i = Y'_j A_j^a Y_j`. The proof is the
source's: `lem:BAAAA_CFequ` (TNLean's
`MPSTensor.IsLeftCanonicalBNTPresentation.markedTensor_basis_eq_of_trace_agree`) with `S = A`
and `T = X (Θ · A) X'`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof
at lines 2102–2143. -/
theorem basis_twist_eq_of_triple_invariant (hCF : IsLeftCanonicalBNTPresentation Q)
    {B : κ → Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ} {R L : Matrix κ κ ℂ}
    {Θ : Matrix (Fin d) (Fin d) ℂ}
    (Y Y' : (j : Fin Q.basisCount) → Matrix (Fin (Q.basisDim j)) (Fin (Q.basisDim j)) ℂ)
    (hYY' : ∀ j, Y j * Y' j = 1)
    (hR : ∀ b, ∑ j, R b j • B j = B b * copyBlockDiagonal Q Y)
    (hL : ∀ b, ∑ k, L b k • B k = copyBlockDiagonal Q Y' * B b)
    {c : κ → ℂ} (hc : ∑ b, c b • B b = 1)
    (hsym : ∀ (a₀ : Fin d) (b₀ : κ) (a₁ : Fin d) (b₁ : κ) (n : ℕ) (w : Fin n → Fin d × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : Fin d × κ ↦ Q.toTensor q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : Fin d × κ ↦ Q.toTensor q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (j : Fin Q.basisCount) (a : Fin d) :
    ∑ i, Θ a i • Q.basis j i = Y' j * Q.basis j a * Y j := by
  have key := hCF.markedTensor_basis_eq_of_trace_agree
    (fun j s ↦ Y j * (∑ i, Θ s i • Q.basis j i) * Y' j) Q.basis (fun n hn s w ↦ ?_) j
  · have h := congrFun key a
    have hY'Y : Y' j * Y j = 1 := mul_eq_one_comm.mp (hYY' j)
    rw [← h]
    simp only [← Matrix.mul_assoc, hY'Y, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hY'Y, Matrix.mul_one]
  · rw [markedTensor_conj, ← sum_smul_toTensor_eq_markedTensor,
      show Q.markedTensor Q.basis s = Q.toTensor s from rfl]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact trace_twist_mul_evalWord_eq hR hL hc hsym s w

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

/-- The block-diagonal matrices of `withBlocks P A ν hν` are those of `P`. -/
theorem copyBlockDiagonal_withBlocks (P : SectorDecomposition κ)
    (A : (j : Fin P.basisCount) → MPTensor α (Fin (P.basisDim j)))
    (ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) (hν : ∀ j q, ν j q ≠ 0)
    (Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ) :
    copyBlockDiagonal (withBlocks P A ν hν) Y = copyBlockDiagonal P Y :=
  rfl

end SameBlockStructure

section InverseGauge

variable {G : Type} [Group G] {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] {D : ℕ}

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry.** Let `𝓡(g) · B = B X(g)` and
`𝓛(g) · B = X'(g) B` with `X(g) X'(g) = 1`, let the identity lie in the span of the matrices of
`B`, and let `ψ_{AB}` have the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition `def:BABSymm`
at the first matter site of every ring of `N ≥ 2` pairs, and its one-pair reading on one pair.
Then `ψ_A` has the global symmetry `Θ`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES`
(line 1055), proof at lines 2050–2101. -/
theorem isOnSiteSymmetric_of_triple_invariant {A : MPTensor α (Fin D)}
    {B : κ → Matrix (Fin D) (Fin D) ℂ} {R L : G → Matrix κ κ ℂ} {Θ : G →* Matrix α α ℂ}
    (X X' : G → Matrix (Fin D) (Fin D) ℂ) (hXX' : ∀ g, X g * X' g = 1)
    (hR : ∀ g b, ∑ j, R g b j • B j = B b * X g) (hL : ∀ g b, ∑ k, L g b k • B k = X' g * B b)
    (hone : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Submodule.span ℂ (Set.range B))
    (hsym : ∀ (g : G) (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (n : ℕ) (w : Fin n → α × κ),
      ∑ j, ∑ i, ∑ k, R g b₀ j * Θ g a₁ i * L g b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (hsym₁ : ∀ (g : G) (σ : Fin 1 → α × κ), ∑ i, ∑ j, Θ g (σ 0).1 i * (R g * L g) (σ 0).2 j *
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Function.update σ 0 (i, j)) =
      mpv (fun q : α × κ ↦ A q.1 * B q.2) σ) :
    IsOnSiteSymmetric A Θ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hone
  intro g N σ
  match N, σ with
  | 0, σ => simp only [mpv_eq, coeff_eq, List.ofFn_zero, Kraus.evalWord_nil]
  | 1, σ => exact (mpv_twist_eq_of_single_triple_invariant (hXX' g) (hR g) (hL g) hc
      (hsym₁ g) σ).symm
  | n + 2, σ => exact (mpv_twist_eq_of_triple_invariant (hXX' g) (hR g) (hL g) hc (hsym g) σ).symm

/-- **Proposition `prop:InverseGaugeNES`, the global symmetry, from the hypotheses of the
source.** Let `B` be in canonical form and let `ψ_B` have the local symmetry `𝓡(g) ⊗ 𝓛(g)` of
Definition `def:BBSymm` (in the form of `LGT.MPS.toTensor_exists_gl_of_pair_invariant`, on the
first pair of every ring of `N ≥ 2` pairs), and let the identity lie in the span of the matrices
of `B`. If `ψ_{AB}` has the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition `def:BABSymm`,
then `ψ_A` has the global symmetry `Θ`. Theorem `thm:OnlyFieldGaugeGroup` supplies the virtual
actions `X(g)`; the projective and unitary structure of `𝓡` and `𝓛` is not used. Source:
arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at lines 2050–2101. -/
theorem isOnSiteSymmetric_of_matter_gauge_invariant {P : SectorDecomposition κ}
    (hCF : IsLeftCanonicalBNTPresentation P) {R L : G → Matrix κ κ ℂ}
    (hsymB : ∀ (g : G) (n : ℕ) (i k : κ) (w : Fin n → κ),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hone : (1 : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Submodule.span ℂ (Set.range P.toTensor))
    {A : MPTensor α (Fin P.totalDim)} {Θ : G →* Matrix α α ℂ}
    (hsym : ∀ (g : G) (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (n : ℕ) (w : Fin n → α × κ),
      ∑ j, ∑ i, ∑ k, R g b₀ j * Θ g a₁ i * L g b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * P.toTensor q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * P.toTensor q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (hsym₁ : ∀ (g : G) (σ : Fin 1 → α × κ), ∑ i, ∑ j, Θ g (σ 0).1 i * (R g * L g) (σ 0).2 j *
        mpv (fun q : α × κ ↦ A q.1 * P.toTensor q.2) (Function.update σ 0 (i, j)) =
      mpv (fun q : α × κ ↦ A q.1 * P.toTensor q.2) σ) :
    IsOnSiteSymmetric A Θ := by
  have hex := fun g ↦ toTensor_exists_gl_of_pair_invariant hCF (R g) (L g) (hsymB g)
  choose X _ _ hR hL using hex
  have hXX' : ∀ g, (copyBlockDiagonalGL P (X g) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
      (↑(copyBlockDiagonalGL P (X g))⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) = 1 :=
    fun g ↦ by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact isOnSiteSymmetric_of_triple_invariant _ _ hXX' hR hL hone hsym hsym₁

/-- **Proposition `prop:InverseGaugeNES`, the transformation law of `A`.** Let `𝓡 · B = B X` and
`𝓛 · B = X⁻¹ B` with `X = ⊕_j ⊕_q X_j` block diagonal along the blocks of
`B = ⊕_j ⊕_q μ_{j,q} B_j`, let the identity lie in the span of the matrices of `B`, and let
`A = ⊕_j ⊕_q ν_{j,q} A_j` be in canonical form with the block structure of `B`
(`LGT.MPS.withBlocks`). If `𝓡 ⊗ Θ ⊗ 𝓛` fixes `ψ_{AB}` at the first matter site of every ring of
`N ≥ 2` pairs, then `Θ · A = X⁻¹ A X`. Source: arXiv:1708.00362v2, `prop:InverseGaugeNES`
(line 1055), proof at lines 2102–2143. -/
theorem withBlocksTensor_twist_eq_of_triple_invariant {P : SectorDecomposition κ} {d : ℕ}
    {A : (j : Fin P.basisCount) → MPTensor (Fin d) (Fin (P.basisDim j))}
    {ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ} {hν : ∀ j q, ν j q ≠ 0}
    (hCF : IsLeftCanonicalBNTPresentation (withBlocks P A ν hν)) {R L : Matrix κ κ ℂ}
    {Θ : Matrix (Fin d) (Fin d) ℂ} (X : (j : Fin P.basisCount) → GL (Fin (P.basisDim j)) ℂ)
    (hR : ∀ b, ∑ j, R b j • P.toTensor j =
      P.toTensor b * (copyBlockDiagonalGL P X : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ))
    (hL : ∀ b, ∑ k, L b k • P.toTensor k =
      (↑(copyBlockDiagonalGL P X)⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * P.toTensor b)
    (hone : (1 : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Submodule.span ℂ (Set.range P.toTensor))
    (hsym : ∀ (a₀ : Fin d) (b₀ : κ) (a₁ : Fin d) (b₁ : κ) (n : ℕ) (w : Fin n → Fin d × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : Fin d × κ ↦ withBlocksTensor P A ν hν q.1 * P.toTensor q.2)
            (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : Fin d × κ ↦ withBlocksTensor P A ν hν q.1 * P.toTensor q.2)
          (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (a : Fin d) :
    ∑ i, Θ a i • withBlocksTensor P A ν hν i =
      (↑(copyBlockDiagonalGL P X)⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
        withBlocksTensor P A ν hν a *
          (copyBlockDiagonalGL P X : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hone
  simp only [coe_copyBlockDiagonalGL, coe_copyBlockDiagonalGL_inv,
    ← copyBlockDiagonal_withBlocks P A ν hν] at hR hL ⊢
  let Y : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ :=
    fun j ↦ X j
  let Y' : (j : Fin P.basisCount) → Matrix (Fin (P.basisDim j)) (Fin (P.basisDim j)) ℂ :=
    fun j ↦ ↑(X j)⁻¹
  have hYY' : ∀ j, Y j * Y' j = 1 := fun j ↦ by
    simp only [Y, Y']
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hb := basis_twist_eq_of_triple_invariant (Q := withBlocks P A ν hν) (B := P.toTensor)
    (R := R) (L := L) (Θ := Θ) hCF Y Y' hYY' hR hL hc hsym
  have h := sum_smul_toTensor_eq_markedTensor (Q := withBlocks P A ν hν) Θ a
  simp only [hb] at h
  exact h.trans (markedTensor_conj _ _ _ a)

/-- **Proposition `prop:InverseGaugeNES`, from the hypotheses of the source.** Let `B` be in
canonical form, let `𝓡` be a unitary projective representation and let `ψ_B` have the local
symmetry `𝓡(g) ⊗ 𝓛(g)` of Definition `def:BBSymm` (on the first pair of every ring of `N ≥ 2`
pairs), so that Theorem `thm:OnlyFieldGaugeGroup` holds with the unitary projective
representation `X = ⊕_j ⊕_q X_j`
(`LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant`).
Let the identity lie in the span of the matrices of `B` and let `A` be in canonical form with the
block structure of `B`. If `ψ_{AB}` has the local symmetry `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` of Definition
`def:BABSymm`, then `A` transforms with the same `X`: `Θ(g) · A = X(g)⁻¹ A X(g)`. Source:
arXiv:1708.00362v2, `prop:InverseGaugeNES` (line 1055), proof at lines 2102–2143. -/
theorem exists_projectiveRepresentation_withBlocksTensor_twist_eq [DecidableEq κ]
    {P : SectorDecomposition κ} (hCFB : IsLeftCanonicalBNTPresentation P) (γ : ScalarCocycle G)
    (R L : G → Matrix κ κ ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup κ ℂ)
    (hsymB : ∀ (g : G) (n : ℕ) (i k : κ) (w : Fin n → κ),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w)))
    (hone : (1 : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      Submodule.span ℂ (Set.range P.toTensor)) {d : ℕ}
    {A : (j : Fin P.basisCount) → MPTensor (Fin d) (Fin (P.basisDim j))}
    {ν : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ} {hν : ∀ j q, ν j q ≠ 0}
    (hCF : IsLeftCanonicalBNTPresentation (withBlocks P A ν hν))
    (Θ : G → Matrix (Fin d) (Fin d) ℂ)
    (hsym : ∀ (g : G) (a₀ : Fin d) (b₀ : κ) (a₁ : Fin d) (b₁ : κ) (n : ℕ)
      (w : Fin n → Fin d × κ),
      ∑ j, ∑ i, ∑ k, R g b₀ j * Θ g a₁ i * L g b₁ k *
          mpv (fun q : Fin d × κ ↦ withBlocksTensor P A ν hν q.1 * P.toTensor q.2)
            (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : Fin d × κ ↦ withBlocksTensor P A ν hν q.1 * P.toTensor q.2)
          (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w))) :
    ∃ (Xb : (j : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim j) γ)
      (X : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ g, X.X g = copyBlockDiagonalGL P fun j ↦ (Xb j).X g) ∧
      (∀ g, (X.X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin P.totalDim) ℂ) ∧
      (∀ g i, ∑ j, R g i j • P.toTensor j = P.toTensor i * (X.X g : Matrix _ _ ℂ)) ∧
      (∀ g i, ∑ j, L g i j • P.toTensor j = (↑(X.X g)⁻¹ : Matrix _ _ ℂ) * P.toTensor i) ∧
      ∀ g a, ∑ i, Θ g a i • withBlocksTensor P A ν hν i =
        (↑(X.X g)⁻¹ : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
          withBlocksTensor P A ν hν a * (X.X g : Matrix _ _ ℂ) := by
  obtain ⟨Xb, X, -, -, -, hX, hRX, hLX, hXu⟩ :=
    toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant hCFB γ R L hR hRu hsymB
  refine ⟨Xb, X, hX, hXu, hRX, hLX, fun g a ↦ ?_⟩
  rw [hX g]
  exact withBlocksTensor_twist_eq_of_triple_invariant hCF (fun j ↦ (Xb j).X g)
    (fun b ↦ by rw [hRX, hX]) (fun b ↦ by rw [hLX, hX]) hone (hsym g) a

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
  have hXX' : (X.X g : Matrix (Fin D) (Fin D) ℂ) *
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hX'X : (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * X.X g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have key : X.contragredientKronecker X g = 1 ↔ ∀ p,
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * matrixUnitTensor D p * X.X g =
        matrixUnitTensor D p := by
    constructor
    · intro h p
      rw [← sum_contragredientKronecker_smul_matrixUnitTensor, h]
      simp [Matrix.one_apply, ite_smul]
    · intro h
      ext p q
      have e := congrFun (congrFun
        ((sum_contragredientKronecker_smul_matrixUnitTensor X g p).trans (h p)) q.1) q.2
      rw [sum_smul_matrixUnitTensor_apply] at e
      rw [e]
      simp [matrixUnitTensor, Matrix.single_apply, Matrix.one_apply, Prod.ext_iff]
  rw [key, Matrix.mem_range_scalar_iff_commute_single']
  constructor
  · intro h i j
    have e := h (i, j)
    simp only [matrixUnitTensor] at e
    change Matrix.single i j 1 * (X.X g : Matrix (Fin D) (Fin D) ℂ) =
      (X.X g : Matrix (Fin D) (Fin D) ℂ) * Matrix.single i j 1
    calc Matrix.single i j 1 * (X.X g : Matrix (Fin D) (Fin D) ℂ) =
        (X.X g : Matrix (Fin D) (Fin D) ℂ) *
          ((↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * Matrix.single i j 1 *
            (X.X g : Matrix (Fin D) (Fin D) ℂ)) := by
          simp only [← Matrix.mul_assoc, hXX', Matrix.one_mul]
      _ = _ := by rw [e]
  · intro h p
    have e := (h p.1 p.2).eq
    simp only [matrixUnitTensor]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hX'X, Matrix.one_mul]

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
    (R L : G → Matrix κ κ ℂ)
    (hR : ∀ g b, ∑ j, R g b j • B j = B b * (X.X g : Matrix (Fin D) (Fin D) ℂ))
    (hL : ∀ g b, ∑ k, L g b k • B k = (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * B b) :
    ∃ (A : MPTensor (Fin D × Fin D) (Fin D))
      (Θ : G →* Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      (∀ g a, ∑ i, Θ g a i • A i =
        (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A a * (X.X g : Matrix (Fin D) (Fin D) ℂ)) ∧
      (∀ g, Θ g = 1 ↔ (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Set.range (Matrix.scalar (Fin D))) ∧
      ((∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ) →
        ∀ g, Θ g ∈ unitaryGroup (Fin D × Fin D) ℂ) ∧
      (∀ g (n : ℕ) (σ : Fin (n + 2) → (Fin D × Fin D) × κ) (K : Fin (n + 2)),
        ∑ j, ∑ i, ∑ k, R g (σ K).2 j * Θ g (σ (K + 1)).1 i * L g (σ (K + 1)).2 k *
          mpv (fun q : (Fin D × Fin D) × κ ↦ A q.1 * B q.2)
            (Function.update (Function.update σ K ((σ K).1, j)) (K + 1) (i, k)) =
          mpv (fun q : (Fin D × Fin D) × κ ↦ A q.1 * B q.2) σ) ∧
      (∀ g (σ : Fin 1 → (Fin D × Fin D) × κ),
        ∑ i, ∑ j, Θ g (σ 0).1 i * (R g * L g) (σ 0).2 j *
          mpv (fun q : (Fin D × Fin D) × κ ↦ A q.1 * B q.2) (Function.update σ 0 (i, j)) =
        mpv (fun q : (Fin D × Fin D) × κ ↦ A q.1 * B q.2) σ) ∧
      IsOnSiteSymmetric A Θ := by
  have hXX' (g : G) : (X.X g : Matrix (Fin D) (Fin D) ℂ) *
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hX'X (g : G) : (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) *
      (X.X g : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hΘ := sum_contragredientKronecker_smul_matrixUnitTensor X
  refine ⟨matrixUnitTensor D, X.contragredientKronecker X, hΘ,
    contragredientKronecker_self_eq_one_iff X,
    fun hX g ↦ ProjectiveRepresentation.contragredientKronecker_mem_unitaryGroup hX hX g,
    fun g n σ K ↦ triple_invariant_of_twist_eq (hXX' g) (hXX' g) (hR g) (hΘ g) (hL g) σ K,
    fun g σ ↦ single_triple_invariant_of_twist_eq (hXX' g) (hXX' g) (hR g) (hΘ g) (hL g) σ,
    fun g N σ ↦ ?_⟩
  have e : twistedTensor (matrixUnitTensor D) (X.contragredientKronecker X) g =
      fun a ↦ (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * matrixUnitTensor D a * X.X g :=
    funext (hΘ g)
  rw [e]
  exact (mpv_conj (hX'X g) (hXX' g) _ σ).symm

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
    (R L : G → Matrix κ κ ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup κ ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : κ) (w : Fin n → κ),
      ∑ j, ∑ l, R g i j * L g k l * mpv P.toTensor (Fin.cons j (Fin.cons l w)) =
        mpv P.toTensor (Fin.cons i (Fin.cons k w))) :
    ∃ (X : ProjectiveRepresentation (D := P.totalDim) γ)
      (A : MPTensor (Fin P.totalDim × Fin P.totalDim) (Fin P.totalDim))
      (Θ : G →* Matrix (Fin P.totalDim × Fin P.totalDim) (Fin P.totalDim × Fin P.totalDim) ℂ),
      (∀ g i, ∑ j, R g i j • P.toTensor j = P.toTensor i * (X.X g : Matrix _ _ ℂ)) ∧
      (∀ g i, ∑ j, L g i j • P.toTensor j = (↑(X.X g)⁻¹ : Matrix _ _ ℂ) * P.toTensor i) ∧
      (∀ g a, ∑ i, Θ g a i • A i =
        (↑(X.X g)⁻¹ : Matrix _ _ ℂ) * A a * (X.X g : Matrix _ _ ℂ)) ∧
      (∀ g, Θ g = 1 ↔ (X.X g : Matrix _ _ ℂ) ∈ Set.range (Matrix.scalar (Fin P.totalDim))) ∧
      (∀ g, Θ g ∈ unitaryGroup (Fin P.totalDim × Fin P.totalDim) ℂ) ∧
      (∀ g (n : ℕ) (σ : Fin (n + 2) → (Fin P.totalDim × Fin P.totalDim) × κ)
        (K : Fin (n + 2)),
        ∑ j, ∑ i, ∑ k, R g (σ K).2 j * Θ g (σ (K + 1)).1 i * L g (σ (K + 1)).2 k *
          mpv (fun q : (Fin P.totalDim × Fin P.totalDim) × κ ↦ A q.1 * P.toTensor q.2)
            (Function.update (Function.update σ K ((σ K).1, j)) (K + 1) (i, k)) =
          mpv (fun q : (Fin P.totalDim × Fin P.totalDim) × κ ↦ A q.1 * P.toTensor q.2) σ) ∧
      (∀ g (σ : Fin 1 → (Fin P.totalDim × Fin P.totalDim) × κ),
        ∑ i, ∑ j, Θ g (σ 0).1 i * (R g * L g) (σ 0).2 j *
          mpv (fun q : (Fin P.totalDim × Fin P.totalDim) × κ ↦ A q.1 * P.toTensor q.2)
            (Function.update σ 0 (i, j)) =
        mpv (fun q : (Fin P.totalDim × Fin P.totalDim) × κ ↦ A q.1 * P.toTensor q.2) σ) ∧
      IsOnSiteSymmetric A Θ := by
  obtain ⟨-, X, -, -, -, -, hRX, hLX, hXu⟩ :=
    toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant hCF γ R L hR hRu hsym
  obtain ⟨A, Θ, hΘ, hΘ1, hΘu, hsym₂, hsym₁, hglob⟩ :=
    exists_matter_coupling_of_twist_eq X P.toTensor R L hRX hLX
  exact ⟨X, A, Θ, hRX, hLX, hΘ, hΘ1, hΘu hXu, hsym₂, hsym₁, hglob⟩

end Coupling

end MPS

end LGT
