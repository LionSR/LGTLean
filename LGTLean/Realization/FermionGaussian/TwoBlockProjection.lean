/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The normal form of a projection on a sum of two spaces

Let `P = [[A, X], [X†, 1 - B]]` be an orthogonal projection on `ℂ^m ⊕ ℂ^k`, that is `A` and `B`
Hermitian with

`A² + X X† = A`, `B² + X† X = B`, `A X = X B`.

There are orthonormal bases `w_i` of `ℂ^m` and `v_j` of `ℂ^k`, numbers `a_i, b_j ∈ [0, 1]` and a
matching `e_s ↔ f_s` of some of the labels `i` with some of the labels `j` such that

* `A w_i = a_i w_i`, `B v_j = b_j v_j`, and `a_{e_s} = b_{f_s}`;
* `X v_{f_s} = (a (1 - a))^{1/2} w_{e_s}` with `a = a_{e_s}`, and `X v_j = 0` for the labels `j`
  that are not matched;
* the labels that are not matched have `a_i ∈ {0, 1}` and `b_j ∈ {0, 1}`, and no unmatched `a_i` is
  equal to an unmatched `b_j`

(`LGT.exists_unitary_twoBlockProjection`). The plane spanned by `w_{e_s}` and `v_{f_s}` is
invariant under `P`, which acts on it as the projection onto `(√a, √(1 - a))`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the compact singular
value decomposition, and is here until its interface is settled.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

variable {m k : Type*} [Fintype m] [Fintype k]

/-- **A maximal matching of equal values**: a matching of labels with `a = b` extends to one for
which no unmatched value of `a` is equal to an unmatched value of `b`. -/
theorem exists_maximal_matching {m k α : Type*} [Finite m] (a : m → α) (b : k → α) {N : ℕ}
    {e : Fin N → m} {f : Fin N → k} (he : Function.Injective e) (hf : Function.Injective f)
    (h : ∀ s, a (e s) = b (f s)) :
    ∃ (N' : ℕ) (e' : Fin N' → m) (f' : Fin N' → k), Function.Injective e' ∧
      Function.Injective f' ∧ (∀ s, a (e' s) = b (f' s)) ∧
      (∀ s, ∃ s', e' s' = e s ∧ f' s' = f s) ∧
      ∀ i j, i ∉ Set.range e' → j ∉ Set.range f' → a i ≠ b j := by
  have := Fintype.ofFinite m
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card m - N = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases hmax : ∀ i j, i ∉ Set.range e → j ∉ Set.range f → a i ≠ b j
    · exact ⟨N, e, f, he, hf, h, fun s ↦ ⟨s, rfl, rfl⟩, hmax⟩
    push Not at hmax
    obtain ⟨i, j, hi, hj, hij⟩ := hmax
    have he' : Function.Injective (Fin.cons i e : Fin (N + 1) → m) :=
      Fin.cons_injective_iff.mpr ⟨hi, he⟩
    have hf' : Function.Injective (Fin.cons j f : Fin (N + 1) → k) :=
      Fin.cons_injective_iff.mpr ⟨hj, hf⟩
    have hN : N + 1 ≤ Fintype.card m := by simpa using Fintype.card_le_of_injective _ he'
    obtain ⟨N', e', f', h1, h2, h3, h4, h5⟩ := ih (Fintype.card m - (N + 1)) (by omega) he' hf'
      (fun s ↦ Fin.cases hij (fun s ↦ by simpa using h s) s) rfl
    exact ⟨N', e', f', h1, h2, h3, fun s ↦ by simpa using h4 s.succ, h5⟩

variable [DecidableEq m] [DecidableEq k]

/-- The orthonormal eigenvectors of a Hermitian matrix, as a unitary matrix. -/
private theorem exists_unitary_mul_diagonal {A : Matrix m m ℂ} (hA : Aᴴ = A) :
    ∃ (W : Matrix m m ℂ) (a : m → ℝ), Wᴴ * W = 1 ∧ A * W = W * diagonal fun i ↦ (a i : ℂ) := by
  have h : A.IsHermitian := hA
  have hU : (h.eigenvectorUnitary : Matrix m m ℂ)ᴴ * (h.eigenvectorUnitary : Matrix m m ℂ) = 1 :=
    Unitary.coe_star_mul_self h.eigenvectorUnitary
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, hU, ?_⟩
  have h1 := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h1
  have h2 := congrArg (· * (h.eigenvectorUnitary : Matrix m m ℂ)) h1
  refine h2.trans ?_
  change _ * _ᴴ * _ = _
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  rfl

/-- The normal form of the block `M` of `X` in the eigenbases of `A` and `B`: a second change `Q`
of the basis of `ℂ^k` within the eigenspaces of `B` matches the labels. -/
private theorem exists_unitary_match {M : Matrix m k ℂ} {a : m → ℝ} {b : k → ℝ}
    (hMM : M * Mᴴ = diagonal (fun i ↦ (a i : ℂ)) -
      diagonal (fun i ↦ (a i : ℂ)) * diagonal fun i ↦ (a i : ℂ))
    (hMM' : Mᴴ * M = diagonal (fun j ↦ (b j : ℂ)) -
      diagonal (fun j ↦ (b j : ℂ)) * diagonal fun j ↦ (b j : ℂ))
    (hcomm : diagonal (fun i ↦ (a i : ℂ)) * M = M * diagonal fun j ↦ (b j : ℂ)) :
    ∃ (Q : Matrix k k ℂ) (b' : k → ℝ) (N : ℕ) (e : Fin N → m) (f : Fin N → k), Qᴴ * Q = 1 ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ (∀ j, 0 ≤ b' j ∧ b' j ≤ 1) ∧
      (diagonal fun j ↦ (b j : ℂ)) * Q = Q * diagonal (fun j ↦ (b' j : ℂ)) ∧
      Function.Injective e ∧ Function.Injective f ∧ (∀ s, a (e s) = b' (f s)) ∧
      M * Q = Matrix.of (fun i j ↦
        ∑ s, if e s = i ∧ f s = j then (Real.sqrt (a i * (1 - a i)) : ℂ) else 0) ∧
      (∀ i, i ∉ Set.range e → a i = 0 ∨ a i = 1) ∧
      (∀ j, j ∉ Set.range f → b' j = 0 ∨ b' j = 1) ∧
      ∀ i j, i ∉ Set.range e → j ∉ Set.range f → a i ≠ b' j := by
  let ca : m → ℝ := fun i ↦ a i * (1 - a i)
  let cb : k → ℝ := fun j ↦ b j * (1 - b j)
  have hMMa : ∀ i i', ∑ j, M i j * star (M i' j) = if i = i' then (ca i : ℂ) else 0 := by
    intro i i'
    have h := congrFun₂ hMM i i'
    rw [Matrix.mul_apply] at h
    simp only [conjTranspose_apply] at h
    rw [h, diagonal_mul_diagonal, Matrix.sub_apply, diagonal_apply, diagonal_apply]
    split_ifs with hii
    · simp only [ca]; push_cast; ring
    · exact sub_zero _
  have hMMb : ∀ j j', ∑ i, star (M i j) * M i j' = if j = j' then (cb j : ℂ) else 0 := by
    intro j j'
    have h := congrFun₂ hMM' j j'
    rw [Matrix.mul_apply] at h
    simp only [conjTranspose_apply] at h
    rw [h, diagonal_mul_diagonal, Matrix.sub_apply, diagonal_apply, diagonal_apply]
    split_ifs with hii
    · simp only [cb]; push_cast; ring
    · exact sub_zero _
  have hca : ∀ i, 0 ≤ ca i := fun i ↦ by
    have h := hMMa i i
    rw [ite_eq_left rfl] at h
    have h' : ((∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = (ca i : ℂ) := by
      rw [← h]
      push_cast
      exact Finset.sum_congr rfl fun j _ ↦ (Complex.mul_conj' _).symm
    rw [← Complex.ofReal_injective h']
    positivity
  have hcb : ∀ j, 0 ≤ cb j := fun j ↦ by
    have h := hMMb j j
    rw [ite_eq_left rfl] at h
    have h' : ((∑ i, ‖M i j‖ ^ 2 : ℝ) : ℂ) = (cb j : ℂ) := by
      rw [← h]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ (Complex.conj_mul' _).symm
    rw [← Complex.ofReal_injective h']
    positivity
  have hM0 : ∀ j, cb j = 0 → ∀ i, M i j = 0 := fun j hj i ↦ by
    have h := hMMb j j
    rw [ite_eq_left rfl, hj] at h
    have h' : (∑ i, ‖M i j‖ ^ 2 : ℝ) = 0 := by
      apply Complex.ofReal_injective
      push_cast
      rw [← Complex.ofReal_zero, ← h]
      exact Finset.sum_congr rfl fun i _ ↦ (Complex.conj_mul' _).symm
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).mp h' i
      (Finset.mem_univ i)
    simpa using h2
  -- the numbers of labels with `0 < a < 1` and with `0 < b < 1` agree
  have hcard : Fintype.card {i // (ca i : ℂ) ≠ 0} = Fintype.card {j // (cb j : ℂ) ≠ 0} := by
    have e1 : M * Mᴴ = diagonal fun i ↦ (ca i : ℂ) := by
      ext i i'
      rw [diagonal_apply, ← hMMa, Matrix.mul_apply]
      rfl
    have e2 : Mᴴ * M = diagonal fun j ↦ (cb j : ℂ) := by
      ext j j'
      rw [diagonal_apply, ← hMMb, Matrix.mul_apply]
      rfl
    rw [← rank_diagonal, ← rank_diagonal, ← e1, ← e2, rank_self_mul_conjTranspose,
      rank_conjTranspose_mul_self]
  let σ : {i // (ca i : ℂ) ≠ 0} ≃ {j // (cb j : ℂ) ≠ 0} := Fintype.equivOfCardEq hcard
  let c : m → ℝ := fun i ↦ Real.sqrt (ca i)
  have hcc : ∀ i, (c i : ℂ) * c i = ca i := fun i ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hca i)]
  have hc0 : ∀ i, (ca i : ℂ) ≠ 0 → (c i : ℂ) ≠ 0 := fun i hi h ↦ hi (by rw [← hcc, h, zero_mul])
  -- the new basis of the second space
  let Q : Matrix k k ℂ := fun j j' ↦ if h : (cb j' : ℂ) ≠ 0 then
    star (M (σ.symm ⟨j', h⟩) j) / c (σ.symm ⟨j', h⟩) else if j = j' then 1 else 0
  let b' : k → ℝ := fun j' ↦ if h : (cb j' : ℂ) ≠ 0 then a (σ.symm ⟨j', h⟩) else b j'
  have hQ1 : ∀ {j'} (h : (cb j' : ℂ) ≠ 0) (j : k),
      Q j j' = star (M (σ.symm ⟨j', h⟩) j) / c (σ.symm ⟨j', h⟩) := fun h j ↦ dite_eq_left h
  have hQ0 : ∀ {j'}, ¬ (cb j' : ℂ) ≠ 0 → ∀ j, Q j j' = if j = j' then 1 else 0 :=
    fun h j ↦ dite_eq_right h
  have hQ : Qᴴ * Q = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [conjTranspose_apply]
    by_cases hj : (cb j : ℂ) ≠ 0 <;> by_cases hj' : (cb j' : ℂ) ≠ 0
    · have e1 : ∀ x : k, star (Q x j) * Q x j' =
          (M (σ.symm ⟨j, hj⟩) x * star (M (σ.symm ⟨j', hj'⟩) x)) /
            (c (σ.symm ⟨j, hj⟩) * c (σ.symm ⟨j', hj'⟩)) := fun x ↦ by
        rw [hQ1 hj, hQ1 hj', star_div₀, star_star, RCLike.star_def,
          Complex.conj_ofReal]
        ring
      simp only [e1]
      rw [← Finset.sum_div, hMMa]
      by_cases hjj : j = j'
      · subst hjj
        rw [ite_eq_left rfl, ite_eq_left rfl, hcc, div_self (σ.symm ⟨j, hj⟩).property]
      · rw [ite_eq_right hjj, ite_eq_right, zero_div]
        intro h
        exact hjj (Subtype.ext_iff.mp (σ.symm.injective (Subtype.ext h)))
    · have hjj : j ≠ j' := fun h ↦ hj' (h ▸ hj)
      simp [hQ1 hj, hQ0 hj', hM0 j' (by simpa using hj'), hjj]
    · have hjj : j ≠ j' := fun h ↦ hj (h ▸ hj')
      simp [hQ1 hj', hQ0 hj, hM0 j (by simpa using hj), hjj]
    · simp [hQ0 hj, hQ0 hj', eq_comm]
  have hbQ : (diagonal fun j ↦ (b j : ℂ)) * Q = Q * diagonal fun j ↦ (b' j : ℂ) := by
    ext j j'
    rw [diagonal_mul, mul_diagonal]
    by_cases h : (cb j' : ℂ) ≠ 0
    · rw [hQ1 h, show b' j' = a (σ.symm ⟨j', h⟩) from dite_eq_left h]
      have e := congrFun₂ hcomm (σ.symm ⟨j', h⟩) j
      rw [diagonal_mul, mul_diagonal] at e
      have e' := congrArg star e
      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal] at e'
      simp only [RCLike.star_def]
      rw [mul_div_assoc', div_mul_eq_mul_div, mul_comm (b j : ℂ), ← e', mul_comm]
    · rw [hQ0 h, show b' j' = b j' from dite_eq_right h]
      split_ifs with h'
      · rw [h', mul_comm]
      · rw [mul_zero, zero_mul]
  have hMQ : ∀ i j', (M * Q) i j' = if h : (cb j' : ℂ) ≠ 0 then
      if (σ.symm ⟨j', h⟩ : m) = i then (c i : ℂ) else 0 else 0 := fun i j' ↦ by
    rw [Matrix.mul_apply]
    split_ifs with h h'
    · simp only [hQ1 h, ← mul_div_assoc]
      rw [← Finset.sum_div, hMMa, h', ite_eq_left rfl, ← hcc,
        mul_div_cancel_right₀ _ (hc0 _ (h' ▸ (σ.symm ⟨j', h⟩).property))]
    · simp only [hQ1 h, ← mul_div_assoc]
      rw [← Finset.sum_div, hMMa, ite_eq_right (Ne.symm h'), zero_div]
    · simp [hQ0 h, hM0 j' (by simpa using h)]
  -- the matching
  let E := Fintype.equivFin {i // (ca i : ℂ) ≠ 0}
  obtain ⟨N, e, f, he, hf, hef, hsub, hmax⟩ := exists_maximal_matching a b'
    (e := fun s ↦ (E.symm s : m)) (f := fun s ↦ (σ (E.symm s) : k))
    (fun s t h ↦ E.symm.injective (Subtype.ext h))
    (fun s t h ↦ E.symm.injective (σ.injective (Subtype.ext h)))
    (fun s ↦ by
      rw [show b' (σ (E.symm s)) = _ from dite_eq_left (σ (E.symm s)).property, Subtype.coe_eta,
        Equiv.symm_apply_apply])
  have h01 : ∀ x : ℝ, x * (1 - x) = 0 → x = 0 ∨ x = 1 := fun x hx ↦
    (mul_eq_zero.mp hx).imp_right fun h ↦ by linarith
  have h01' : ∀ x : ℝ, 0 ≤ x * (1 - x) → 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (1 - x)]
  have he1 : ∀ i, i ∉ Set.range e → ca i = 0 := fun i hi ↦ by
    by_contra h
    obtain ⟨s, hs, -⟩ := hsub (E ⟨i, by exact_mod_cast h⟩)
    exact hi ⟨s, by rw [hs, Equiv.symm_apply_apply]⟩
  have hf1 : ∀ j, j ∉ Set.range f → (cb j : ℂ) = 0 := fun j hj ↦ by
    by_contra h
    obtain ⟨s, -, hs⟩ := hsub (E (σ.symm ⟨j, h⟩))
    exact hj ⟨s, by rw [hs, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩
  have hb' : ∀ j, 0 ≤ b' j * (1 - b' j) := fun j ↦ by
    simp only [b']
    split_ifs with h
    · exact hca _
    · exact hcb j
  refine ⟨Q, b', N, e, f, hQ, fun i ↦ h01' _ (hca i), fun j ↦ h01' _ (hb' j), hbQ, he, hf, hef,
    ?_, fun i hi ↦ h01 _ (he1 i hi), fun j hj ↦ h01 _ ?_, hmax⟩
  · ext i j
    rw [hMQ, of_apply]
    split_ifs with h h'
    · obtain ⟨s, hs1, hs2⟩ := hsub (E (σ.symm ⟨j, h⟩))
      rw [Equiv.symm_apply_apply] at hs1 hs2
      rw [Equiv.apply_symm_apply] at hs2
      rw [Finset.sum_eq_single s, ite_eq_left ⟨hs1.trans h', hs2⟩]
      · intro t _ hts
        rw [ite_eq_right fun ht ↦ hts (hf (ht.2.trans hs2.symm))]
      · simp
    · obtain ⟨s, hs1, hs2⟩ := hsub (E (σ.symm ⟨j, h⟩))
      rw [Equiv.symm_apply_apply] at hs1 hs2
      rw [Equiv.apply_symm_apply] at hs2
      refine (Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun ht ↦ h' ?_).symm
      rw [← hs1, ← ht.1, hf (ht.2.trans hs2.symm)]
    · refine (Finset.sum_eq_zero fun t _ ↦ ?_).symm
      split_ifs with ht
      · have hb : b' j = b j := by simp only [b', h, dite_false]
        have h' : cb j = 0 := by simpa using h
        rw [← ht.1, hef, ht.2, hb]
        simp only [cb] at h'
        rw [h', Real.sqrt_zero, Complex.ofReal_zero]
      · rfl
  · have h := hf1 j hj
    have hb : b' j = b j := by simp only [b', h, ne_eq, not_true_eq_false, dite_false]
    rw [hb]
    exact_mod_cast h

/-- **The normal form of a projection on a sum of two spaces.** -/
theorem exists_unitary_twoBlockProjection {A : Matrix m m ℂ} {B : Matrix k k ℂ}
    {X : Matrix m k ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (h1 : A * A + X * Xᴴ = A)
    (h2 : B * B + Xᴴ * X = B) (h3 : A * X = X * B) :
    ∃ (W : Matrix m m ℂ) (V : Matrix k k ℂ) (a : m → ℝ) (b : k → ℝ) (N : ℕ) (e : Fin N → m)
      (f : Fin N → k), Wᴴ * W = 1 ∧ Vᴴ * V = 1 ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧ A * W = W * diagonal (fun i ↦ (a i : ℂ)) ∧
      B * V = V * diagonal (fun j ↦ (b j : ℂ)) ∧ Function.Injective e ∧ Function.Injective f ∧
      (∀ s, a (e s) = b (f s)) ∧
      X * V = W * Matrix.of (fun i j ↦
        ∑ s, if e s = i ∧ f s = j then (Real.sqrt (a i * (1 - a i)) : ℂ) else 0) ∧
      (∀ i, i ∉ Set.range e → a i = 0 ∨ a i = 1) ∧
      (∀ j, j ∉ Set.range f → b j = 0 ∨ b j = 1) ∧
      ∀ i j, i ∉ Set.range e → j ∉ Set.range f → a i ≠ b j := by
  obtain ⟨W, a, hW, hAW⟩ := exists_unitary_mul_diagonal hA
  obtain ⟨V, b, hV, hBV⟩ := exists_unitary_mul_diagonal hB
  have hW' := mul_eq_one_comm.mp hW
  have hV' := mul_eq_one_comm.mp hV
  set da : Matrix m m ℂ := diagonal fun i ↦ (a i : ℂ) with hda
  set db : Matrix k k ℂ := diagonal fun j ↦ (b j : ℂ) with hdb
  have hda' : Wᴴ * A * W = da := by rw [Matrix.mul_assoc, hAW, ← Matrix.mul_assoc, hW, one_mul]
  have hdb' : Vᴴ * B * V = db := by rw [Matrix.mul_assoc, hBV, ← Matrix.mul_assoc, hV, one_mul]
  -- the block `X` in the two eigenbases
  set M : Matrix m k ℂ := Wᴴ * X * V with hM
  have hWA : Wᴴ * A = da * Wᴴ := by
    rw [← hda', Matrix.mul_assoc, Matrix.mul_assoc, hW', Matrix.mul_one]
  have hVB : Vᴴ * B = db * Vᴴ := by
    rw [← hdb', Matrix.mul_assoc, Matrix.mul_assoc, hV', Matrix.mul_one]
  have hMM : M * Mᴴ = da - da * da := by
    have h : X * Xᴴ = A - A * A := eq_sub_of_add_eq' h1
    calc M * Mᴴ = Wᴴ * X * (V * Vᴴ) * Xᴴ * W := by
          simp only [hM, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Wᴴ * (X * Xᴴ) * W := by rw [hV']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = da - da * da := by
          rw [h, Matrix.mul_sub, Matrix.sub_mul, hda', ← Matrix.mul_assoc, hWA, Matrix.mul_assoc,
            Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hda']
  have hMM' : Mᴴ * M = db - db * db := by
    have h : Xᴴ * X = B - B * B := eq_sub_of_add_eq' h2
    calc Mᴴ * M = Vᴴ * Xᴴ * (W * Wᴴ) * X * V := by
          simp only [hM, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Vᴴ * (Xᴴ * X) * V := by rw [hW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = db - db * db := by
          rw [h, Matrix.mul_sub, Matrix.sub_mul, hdb', ← Matrix.mul_assoc, hVB, Matrix.mul_assoc,
            Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hdb']
  have hcomm : da * M = M * db := by
    calc da * M = Wᴴ * A * X * V := by rw [hWA, hM]; simp only [Matrix.mul_assoc]
      _ = Wᴴ * X * (B * V) := by rw [Matrix.mul_assoc Wᴴ, h3]; simp only [Matrix.mul_assoc]
      _ = M * db := by rw [hBV, hM]; simp only [Matrix.mul_assoc]
  obtain ⟨Q, b', N, e, f, hQ, ha, hb, hbQ, he, hf, hef, hMQ, h01, h01', hmax⟩ :=
    exists_unitary_match hMM hMM' hcomm
  refine ⟨W, V * Q, a, b', N, e, f, hW, ?_, ha, hb, hAW, ?_, he, hf, hef, ?_, h01, h01', hmax⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hQ]
  · rw [← Matrix.mul_assoc, hBV, Matrix.mul_assoc, hbQ, Matrix.mul_assoc]
  · rw [← hMQ, hM]
    simp only [← Matrix.mul_assoc, hW', Matrix.one_mul]

end LGT
