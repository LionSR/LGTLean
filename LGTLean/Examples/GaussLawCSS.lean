/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Distance-three CSS codes of length `N + DN + O(log(N + DN))` for the Gauss law

Spagnoli, Roggero and Wiebe state (arXiv:2405.19293v3, `main.tex`, Lemma
`lemma:asymptotic_optimality`, lines 256–262) that concatenating the classical Gauss's law code
`[N + dN, dN, 3]` of the `ℤ₂` gauge theory on a `d`-dimensional lattice gives a CSS code
`[[N + dN + O(log(N + dN)), dN, 3]]` for all `N ≥ 3^d`.

The proof (lines 574–613) uses the quantum Hamming codes `[[2^r - 1, 2^r - 1 - 2r, 3]]` and
chooses `r = log₂(M + 1) + log₂(1 + α log₂(M + 1)/(M + 1))` with `M = N + dN`, `α = 6`
(`eq:rlog`, lines 584–587). This `r` is not an integer in general, and for integer `r` the
length `2^r - 1` can be almost `2M`: for `M = 64` eq. `rlog` gives `r ∉ ℤ`
(`not_exists_int_eq_rlog`), and the smallest admissible integer `r` is `7`, of length
`127 > 64 + 6 log₂ 65` (`hamming_length_ge_of_admissible`). The printed final parameters
(line 609) also have `N + dN` logical qubits in place of `dN`, and eq. `num_qub` (line 596) has
an extra `+1`.

The lemma is true with another inner code. Let `H` be an `r × n` matrix over `𝔽₂` with distinct
nonzero columns and `H Hᵀ = 0`. The CSS code with `Z` checks the rows of `H` and `X` checks a
space between the row space of `H` and its orthogonal complement has distance at least three and
any number `k ≤ n - 2r` of logical qubits (`exists_cssCode_of_matrix`). Such an `H`
with `n = 8t` columns exists whenever `t < 2^m`, `r = m + 3`: the columns `(s, b_j)`, `s ∈ 𝔽₂³`,
`b_j ∈ 𝔽₂^m` distinct and nonzero, form `t` disjoint affine `3`-flats. This gives
`[[n, dN, ≥ 3]]` with `n ≤ M + 2 ⌊log₂ M⌋ + 17` (`exists_cssCode_gauss`), for every `N` and `d`.

The CSS codes here mention no gauge theory; they belong in QICLean and are stated here until
QICLean has stabilizer codes, with the step that moves them being the introduction of CSS codes
there. The result and its proof were found by another session of the project; the record is
`docs/paper-gaps/srw24_css_hamming_length.tex`.

**Local fix (arXiv:2405.19293v3, lines 578–609):** the inner quantum Hamming code is replaced by
the code of a self-orthogonal matrix with distinct nonzero columns; the conclusion is the
source's, with the explicit constant `n ≤ M + 2 log₂ M + 17`.

## Main results

* `LGT.GaussLawCSS.CSSCode` — a CSS code, given by its spaces of `X` and `Z` checks.
* `LGT.GaussLawCSS.exists_cssCode_of_matrix` — the code of a self-orthogonal matrix with distinct
  nonzero columns.
* `LGT.GaussLawCSS.exists_cssCode_gauss` — the corrected Lemma `lemma:asymptotic_optimality`.
* `LGT.GaussLawCSS.not_exists_int_eq_rlog` — eq. `rlog` gives no integer `r` for `M = 64`.
* `LGT.GaussLawCSS.hamming_length_ge_of_admissible` — integer `r` costs `127` qubits for `M = 64`.
-/

open Finset Module

namespace LGT

namespace GaussLawCSS

/-! ### CSS codes -/

/-- The orthogonal complement `C^⊥ = {x | y ⬝ x = 0 for all y ∈ C}` in `𝔽₂^n`. -/
def orth {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∀ y ∈ C, y ⬝ᵥ x = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro x x' hx hx' y hy
    simp [dotProduct_add, hx y hy, hx' y hy]
  smul_mem' := by
    intro c x hx y hy
    simp [dotProduct_smul, hx y hy]

theorem orth_antitone {n : ℕ} {C C' : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : C ≤ C') :
    orth C' ≤ orth C :=
  fun _ hx y hy ↦ hx y (h hy)

/-- A CSS code on `n` qubits: the spaces `X` and `Z` spanned by the `X` and `Z` checks, with
every `X` check orthogonal to every `Z` check. -/
structure CSSCode (n : ℕ) where
  /-- The space of `X` checks. -/
  X : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- The space of `Z` checks. -/
  Z : Submodule (ZMod 2) (Fin n → ZMod 2)
  le_orth : X ≤ orth Z

namespace CSSCode

variable {n : ℕ} (C : CSSCode n)

/-- The number of logical qubits `k = n - dim X - dim Z`. -/
noncomputable def numLogical : ℕ := n - finrank (ZMod 2) C.X - finrank (ZMod 2) C.Z

/-- The distance is at least `d`: every `X` error commuting with the `Z` checks and not an `X`
check, and every `Z` error commuting with the `X` checks and not a `Z` check, has weight at least
`d`. -/
def IsDistanceAtLeast (d : ℕ) : Prop :=
  (∀ x ∈ orth C.Z, x ∉ C.X → d ≤ hammingNorm x) ∧ (∀ z ∈ orth C.X, z ∉ C.Z → d ≤ hammingNorm z)

end CSSCode

/-! ### The code of a self-orthogonal matrix -/

section Matrix

variable {ρ : Type*} [Fintype ρ] {n : ℕ} (H : Matrix ρ (Fin n) (ZMod 2))

omit [Fintype ρ] in
theorem mem_orth_span_iff (x : Fin n → ZMod 2) :
    x ∈ orth (Submodule.span (ZMod 2) (Set.range H)) ↔ ∀ i, H i ⬝ᵥ x = 0 := by
  refine ⟨fun hx i ↦ hx _ (Submodule.subset_span ⟨i, rfl⟩), fun hx y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
  | zero => simp
  | add y y' _ _ h h' => simp [add_dotProduct, h, h']
  | smul c y _ h => simp [smul_dotProduct, h]

omit [Fintype ρ] in
theorem orth_span_eq_ker :
    orth (Submodule.span (ZMod 2) (Set.range H)) = LinearMap.ker H.mulVecLin := by
  ext x
  rw [mem_orth_span_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

theorem finrank_orth_span :
    finrank (ZMod 2) (orth (Submodule.span (ZMod 2) (Set.range H))) =
      n - finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H)) := by
  have h := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [orth_span_eq_ker]
  have hr : finrank (ZMod 2) (LinearMap.range H.mulVecLin) =
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H)) :=
    H.rank_eq_finrank_span_row
  rw [Module.finrank_fin_fun] at h
  omega

/-- A space of every dimension between two nested spaces. -/
theorem exists_between_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] :
    ∀ (j : ℕ) {A B : Submodule (ZMod 2) V}, A ≤ B → finrank (ZMod 2) A + j ≤ finrank (ZMod 2) B →
      ∃ C : Submodule (ZMod 2) V, A ≤ C ∧ C ≤ B ∧ finrank (ZMod 2) C = finrank (ZMod 2) A + j
  | 0, A, _, hAB, _ => ⟨A, le_rfl, hAB, rfl⟩
  | j + 1, A, B, hAB, hj => by
    have hlt : A < B := lt_of_le_of_ne hAB fun h ↦ by rw [h] at hj; omega
    obtain ⟨v, hvB, hvA⟩ := IsConcreteLE.exists_of_lt hlt
    have hA' := Submodule.finrank_sup_span_singleton hvA
    obtain ⟨C, h₁, h₂, h₃⟩ := exists_between_finrank j (A := A ⊔ Submodule.span (ZMod 2) {v})
      (B := B) (sup_le hAB ((Submodule.span_singleton_le_iff_mem _ _).2 hvB)) (by omega)
    exact ⟨C, le_sup_left.trans h₁, h₂, by omega⟩

omit [Fintype ρ] in
/-- A nonzero vector in the kernel of a matrix with distinct nonzero columns has weight at
least three. -/
theorem three_le_hammingNorm (hne : ∀ k, H.transpose k ≠ 0) (hinj : Function.Injective H.transpose)
    {x : Fin n → ZMod 2} (hx : ∀ i, H i ⬝ᵥ x = 0) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x := by
  have hone : ∀ k, x k ≠ 0 → x k = 1 := fun k hk ↦ by
    generalize x k = a at hk ⊢
    fin_cases a
    · exact absurd rfl hk
    · rfl
  have hpos : hammingNorm x ≠ 0 := hammingNorm_ne_zero_iff.2 hx0
  by_contra hlt
  push Not at hlt
  have hcard : hammingNorm x = 1 ∨ hammingNorm x = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨a, ha⟩ := card_eq_one.1 h1
    have hz : ∀ k, k ≠ a → x k = 0 := fun k hk ↦ by
      by_contra h
      have : k ∈ ({a} : Finset (Fin n)) := ha ▸ (by simpa using h)
      exact hk (mem_singleton.1 this)
    have hxa : x a = 1 := hone a (by
      have : a ∈ ({a} : Finset (Fin n)) := mem_singleton_self a
      rw [← ha] at this; simpa using this)
    refine hne a (funext fun i ↦ ?_)
    have := hx i
    rw [dotProduct, sum_eq_single a (fun k _ hk ↦ by simp [hz k hk]) (by simp), hxa,
      mul_one] at this
    simpa using this
  · obtain ⟨a, b, hab, hS⟩ := card_eq_two.1 h2
    have hmem : ∀ k, x k ≠ 0 ↔ k = a ∨ k = b := fun k ↦ by
      have : k ∈ ({i | x i ≠ 0} : Finset (Fin n)) ↔ k ∈ ({a, b} : Finset (Fin n)) := by
        rw [show ({i | x i ≠ 0} : Finset (Fin n)) = {a, b} from hS]
      simpa using this
    have hxa : x a = 1 := hone a ((hmem a).2 (Or.inl rfl))
    have hxb : x b = 1 := hone b ((hmem b).2 (Or.inr rfl))
    refine hab (hinj (funext fun i ↦ ?_))
    have := hx i
    rw [dotProduct, ← sum_subset (subset_univ {a, b}) (fun k _ hk ↦ by
      have : x k = 0 := by by_contra h; exact hk (by simpa using (hmem k).1 h)
      simp [this]), sum_pair hab, hxa, hxb, mul_one, mul_one] at this
    have h' : H i a = H i b := by
      have := congrArg (· + H i b) this
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    simpa [Matrix.transpose_apply] using h'

/-- **The CSS code of a self-orthogonal matrix.** If `H Hᵀ = 0` and the columns of `H` are
distinct and nonzero, then for every `k` with `k + 2 |ρ| ≤ n` there is a CSS code on `n` qubits
with exactly `k` logical qubits and distance at least three; its `Z` checks are the rows of
`H`. -/
theorem exists_cssCode_of_matrix (hHH : H * H.transpose = 0) (hne : ∀ k, H.transpose k ≠ 0)
    (hinj : Function.Injective H.transpose) {k : ℕ} (hk : k + 2 * Fintype.card ρ ≤ n) :
    ∃ C : CSSCode n, C.numLogical = k ∧ C.IsDistanceAtLeast 3 := by
  have hrow : H.rank = finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H)) :=
    H.rank_eq_finrank_span_row
  have hdim := finrank_orth_span H
  have hrank := H.rank_le_card_height
  set Z := Submodule.span (ZMod 2) (Set.range H) with hZdef
  have hZ : Z ≤ orth Z := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i', rfl⟩
    refine (mem_orth_span_iff H _).2 fun i ↦ ?_
    have := congrFun (congrFun hHH i) i'
    simpa [Matrix.mul_apply, dotProduct] using this
  obtain ⟨X, hZX, hX, hXdim⟩ := exists_between_finrank
    (n - finrank (ZMod 2) Z - k - finrank (ZMod 2) Z) hZ (by omega)
  refine ⟨⟨X, Z, hX⟩, ?_, ?_, ?_⟩
  · simp only [CSSCode.numLogical, hXdim]
    omega
  · intro x hx hxX
    have hx0 : x ≠ 0 := fun h ↦ hxX (h ▸ X.zero_mem)
    exact three_le_hammingNorm H hne hinj ((mem_orth_span_iff H x).1 hx) hx0
  · intro z hz hzZ
    have hz0 : z ≠ 0 := fun h ↦ hzZ (h ▸ Z.zero_mem)
    exact three_le_hammingNorm H hne hinj ((mem_orth_span_iff H z).1 (orth_antitone hZX hz)) hz0

end Matrix

/-! ### A self-orthogonal matrix: disjoint affine `3`-flats -/

section Flats

private theorem sum_coord (a : Fin 3) : ∑ s : Fin 3 → ZMod 2, s a = 0 := by
  revert a; decide

private theorem sum_coord_mul (a a' : Fin 3) : ∑ s : Fin 3 → ZMod 2, s a * s a' = 0 := by
  revert a a'; decide

variable {t m : ℕ} (b : Fin t → Fin m → ZMod 2)

/-- The matrix with columns `(s, b_j)`, `s ∈ 𝔽₂³`. -/
def flatMatrix : Matrix (Fin 3 ⊕ Fin m) (Fin t × (Fin 3 → ZMod 2)) (ZMod 2) :=
  fun r c ↦ Sum.elim c.2 (b c.1) r

theorem flatMatrix_mul_transpose (r r' : Fin 3 ⊕ Fin m) :
    ∑ c, flatMatrix b r c * flatMatrix b r' c = 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ ↦ ?_
  rcases r with a | c <;> rcases r' with a' | c' <;> simp only [flatMatrix, Sum.elim_inl,
    Sum.elim_inr]
  · exact sum_coord_mul a a'
  · rw [← sum_mul, sum_coord, zero_mul]
  · rw [← mul_sum, sum_coord, mul_zero]
  · simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_fin, ZMod.card,
      prod_const, nsmul_eq_mul]
    norm_num
    exact Or.inl (by decide)

theorem flatMatrix_col_ne_zero (hb : ∀ j, b j ≠ 0) (c : Fin t × (Fin 3 → ZMod 2)) :
    (flatMatrix b).transpose c ≠ 0 := by
  intro h
  refine hb c.1 (funext fun i ↦ ?_)
  simpa [flatMatrix] using congrFun h (Sum.inr i)

theorem flatMatrix_col_injective (hb : Function.Injective b) :
    Function.Injective (flatMatrix b).transpose := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ h
  have hs : s = s' := funext fun a ↦ by simpa [flatMatrix] using congrFun h (Sum.inl a)
  have hj : b j = b j' := funext fun i ↦ by simpa [flatMatrix] using congrFun h (Sum.inr i)
  rw [hb hj, hs]

/-- For `t < 2^m` there are `t` distinct nonzero vectors in `𝔽₂^m`. -/
theorem exists_injective_ne_zero (h : t < 2 ^ m) :
    ∃ b : Fin t → Fin m → ZMod 2, Function.Injective b ∧ ∀ j, b j ≠ 0 := by
  have hcard : t ≤ Fintype.card {v : Fin m → ZMod 2 // v ≠ 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_pi]
    simp only [ZMod.card, prod_const, card_univ, Fintype.card_fin, Fintype.card_unique]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin t) (β := {v : Fin m → ZMod 2 // v ≠ 0}) (by simpa using hcard)
  exact ⟨fun j ↦ (e j).1, fun j j' h ↦ e.injective (Subtype.ext h), fun j ↦ (e j).2⟩

/-- **The code of `t` disjoint affine `3`-flats.** For `t < 2^m` and `k + 2(m + 3) ≤ 8t` there is a
CSS code on `8t` qubits with `k` logical qubits and distance at least three. -/
theorem exists_cssCode_flats (h : t < 2 ^ m) {k : ℕ} (hk : k + 2 * (m + 3) ≤ 8 * t) :
    ∃ C : CSSCode (8 * t), C.numLogical = k ∧ C.IsDistanceAtLeast 3 := by
  obtain ⟨b, hbinj, hb⟩ := exists_injective_ne_zero h
  have hc : Fintype.card (Fin t × (Fin 3 → ZMod 2)) = 8 * t := by
    simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, mul_comm]
  set e := Fintype.equivFinOfCardEq hc
  set H : Matrix (Fin 3 ⊕ Fin m) (Fin (8 * t)) (ZMod 2) := (flatMatrix b).submatrix id e.symm
  refine exists_cssCode_of_matrix H ?_ (fun c ↦ ?_) ?_ (by simpa [add_comm] using hk)
  · ext r r'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.submatrix_apply, id,
      Matrix.zero_apply]
    rw [Equiv.sum_comp e.symm (fun c ↦ flatMatrix b r c * flatMatrix b r' c)]
    exact flatMatrix_mul_transpose b r r'
  · exact flatMatrix_col_ne_zero b hb (e.symm c)
  · intro c c' hcc
    exact e.symm.injective (flatMatrix_col_injective b hbinj hcc)

end Flats

/-! ### The corrected lemma -/

/-- **Lemma `lemma:asymptotic_optimality`, corrected.** For every `N` and `D` there is a CSS code
`[[n, DN, ≥ 3]]` with `n ≤ M + 2 ⌊log₂ M⌋ + 17`, `M = N + DN`. Source: arXiv:2405.19293v3,
`main.tex`, lines 256–262 (statement, `[[N + dN + O(log(N + dN)), dN, 3]]` for `N ≥ 3^d`); the
proof of lines 574–613 is replaced (see the module docstring). -/
theorem exists_cssCode_gauss (N D : ℕ) :
    ∃ n, ∃ C : CSSCode n, C.numLogical = D * N ∧ C.IsDistanceAtLeast 3 ∧
      n ≤ N + D * N + 2 * Nat.log 2 (N + D * N) + 17 := by
  set M := N + D * N
  set l := Nat.log 2 M
  set t := (M + 2 * (l + 2 + 3) + 7) / 8
  have hM : M < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hl : l < 2 ^ l := Nat.lt_two_pow_self
  have hpow : 2 ^ (l + 2) = 4 * 2 ^ l := by ring
  have hpow' : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  have ht : t < 2 ^ (l + 2) := by omega
  obtain ⟨C, hk, hd⟩ := exists_cssCode_flats ht (k := D * N) (by omega)
  exact ⟨8 * t, C, hk, hd, by omega⟩

/-! ### The proof step of the source -/

/-- **Eq. `rlog` does not give an integer.** For `M = N + dN = 64` and `α = 6`, the
`r = log₂(M + 1) + log₂(1 + α log₂(M + 1)/(M + 1))` of arXiv:2405.19293v3, `main.tex`,
lines 584–587, lies strictly between `6` and `7`. -/
theorem not_exists_int_eq_rlog :
    ¬ ∃ r : ℤ, (r : ℝ) = Real.logb 2 (64 + 1) +
      Real.logb 2 (1 + 6 * Real.logb 2 (64 + 1) / (64 + 1)) := by
  rintro ⟨r, hr⟩
  set x := Real.logb 2 (64 + 1)
  have h64 : Real.logb 2 64 = 6 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have h128 : Real.logb 2 128 = 7 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hx₁ : 6 < x := by
    rw [← h64]; exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)
  have hx₂ : x < 7 := by
    rw [← h128]; exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)
  have hsum : (r : ℝ) = Real.logb 2 (65 + 6 * x) := by
    rw [hr, ← Real.logb_mul (by norm_num) (by nlinarith)]
    congr 1
    field_simp
    ring
  have hr₁ : (6 : ℝ) < r := by
    rw [hsum, ← h64]
    exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by nlinarith)).2 (by nlinarith)
  have hr₂ : (r : ℝ) < 7 := by
    rw [hsum, ← h128]
    exact (Real.logb_lt_logb_iff (by norm_num) (by nlinarith) (by norm_num)).2 (by nlinarith)
  have h₁ : (6 : ℤ) < r := by exact_mod_cast hr₁
  have h₂ : r < 7 := by exact_mod_cast hr₂
  omega

/-- **Integer `r` costs almost twice the qubits.** For `M = 64`, every integer `r` with
`2^r - 1 - 2r ≥ M` (the condition of arXiv:2405.19293v3, `main.tex`, line 582) has
`2^r - 1 ≥ 127`, which exceeds the `M + 6 log₂(M + 1)` of eq. `num_qub` (line 596). -/
theorem hamming_length_ge_of_admissible (r : ℕ) (hr : 64 ≤ 2 ^ r - 1 - 2 * r) :
    127 ≤ 2 ^ r - 1 ∧ (64 : ℝ) + 6 * Real.logb 2 (64 + 1) < 2 ^ r - 1 := by
  have h7 : 7 ≤ r := by
    by_contra h
    push Not at h
    interval_cases r <;> simp at hr
  have hpow : 2 ^ 7 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h7
  refine ⟨by omega, ?_⟩
  have h128 : Real.logb 2 128 = 7 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hx : Real.logb 2 (64 + 1) < 7 := by
    rw [← h128]; exact (Real.logb_lt_logb_iff (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)
  have hpow' : (128 : ℝ) ≤ 2 ^ r := by exact_mod_cast hpow
  linarith

end GaussLawCSS

end LGT
