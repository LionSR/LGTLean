/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Order

/-!
# The order of a product formula and the number of its stages

Let the list `l` of pairs `(a_j, k_j)` define a product formula that has order `p` for every family
of operators `A_k`. The coefficient of a word `A_{w_{p-1}} ⋯ A_{w_0}` in the exponential of
`t ∑_k A_k` is `t^p / p!`, and therefore the word also occurs in the expansion of the formula. If
neighbouring letters of the word are distinct, each letter comes from another exponential, so that
the word is a sublist of the list `(k_j)`.

* `ProductFormula.IsFormulaOfOrder` — order `p` for all operators on the spaces `ℝ^n`;
* `ProductFormula.IsFormulaOfOrder.sublist` — the words of length `p` are sublists of the formula;
* `ProductFormula.IsFormulaOfOrder.le_stages_add_one` — a formula of `Υ` stages in which two of the
  parts occur in alternating order has order at most `Υ + 1`. This applies to the formulas of
  Suzuki, and to the formulas of arXiv:1912.08854, `app.tex`, `eq:loc_pf`, in which the parts with
  an even and with an odd index alternate.

The second statement is used for the comparison of the evolutions of a local observable in
`LGTLean.Net.ProductFormula.LightConeHamiltonian`: the source takes `Γ = Υ + 1` shells for a formula
of `Υ` stages, and the order is at most this number.

*Proof of the first statement.* For the word `w` take the operators `A_k e_i = e_{i+1}` if
`w_i = k`, and `A_k e_i = 0` otherwise, on the space with basis `e_0, …, e_p`. Then
`A_k^2 = 0`, the component of `e^{t ∑ A_k} e_0` along `e_p` is `t^p / p!`, and the component of the
formula along `e_i` vanishes unless the first `i` letters of `w` are a sublist of the formula.

These statements mention no gauge theory and belong in QICLean.
-/

open NormedSpace Finset Filter Asymptotics
open scoped Nat Topology

noncomputable section

namespace ProductFormula

variable {κ : Type*}

/-- **A formula of order `p` for all operators**: the product formula of the list `l` satisfies
`𝒮(t) = e^{t ∑_k A_k} + O(t^{p+1})` for every family of operators `A_k` on a space `ℝ^n`. -/
def IsFormulaOfOrder [Fintype κ] (l : List (ℝ × κ)) (p : ℕ) : Prop :=
  ∀ (n : ℕ) (A : κ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)),
    IsOrder (productFormula A l) (∑ k, A k) p

section Words

variable [DecidableEq κ]

/-- The operator `A_k` of the word `w`: `e_i ↦ e_{i+1}` if `w_i = k`, and `e_i ↦ 0` otherwise. -/
private def wordOp (w : List κ) (k : κ) :
    (Fin (w.length + 1) → ℝ) →L[ℝ] (Fin (w.length + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ if h : ∃ j : Fin w.length, j.succ = i ∧ w[j] = k then
    ContinuousLinearMap.proj h.choose.castSucc else 0

private theorem wordOp_zero (w : List κ) (k : κ) (v : Fin (w.length + 1) → ℝ) :
    wordOp w k v 0 = 0 := by
  have h : ¬∃ j : Fin w.length, j.succ = 0 ∧ w[j] = k := fun ⟨j, hj, _⟩ ↦ Fin.succ_ne_zero j hj
  simp only [wordOp, ContinuousLinearMap.coe_pi', h, dite_false]
  rfl

private theorem wordOp_succ (w : List κ) (k : κ) (v : Fin (w.length + 1) → ℝ)
    (j : Fin w.length) : wordOp w k v j.succ = if w[j] = k then v j.castSucc else 0 := by
  by_cases h : w[j] = k
  · have h1 : ∃ j' : Fin w.length, j'.succ = j.succ ∧ w[j'] = k := ⟨j, rfl, h⟩
    have h2 : h1.choose = j := Fin.succ_injective _ h1.choose_spec.1
    simp only [wordOp, ContinuousLinearMap.coe_pi', h1, dite_true, h, ite_true]
    rw [ContinuousLinearMap.proj_apply, h2]
  · have h1 : ¬∃ j' : Fin w.length, j'.succ = j.succ ∧ w[j'] = k := fun ⟨j', h1, h2⟩ ↦
      h (Fin.succ_injective _ h1 ▸ h2)
    simp only [wordOp, ContinuousLinearMap.coe_pi', h1, dite_false, h, ite_false]
    rfl

/-- If neighbouring letters are distinct, `A_k^2 = 0`. -/
private theorem wordOp_mul_self {w : List κ} (hw : w.IsChain (· ≠ ·)) (k : κ) :
    wordOp w k * wordOp w k = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [mul_apply_eq_comp]
  refine Fin.cases (wordOp_zero _ _ _) (fun j ↦ ?_) i
  rw [wordOp_succ]
  split_ifs with h
  · obtain ⟨j, hj⟩ := j
    rcases j with - | j
    · exact wordOp_zero _ _ _
    · have h1 := wordOp_succ w k v ⟨j, by omega⟩
      have h2 : w[j]'(by omega) ≠ k := fun h2 ↦
        List.isChain_iff_getElem.1 hw j (by omega) (h2.trans h.symm)
      exact h1.trans (ite_eq_right h2)
  · rfl

/-- `e^{X} = 1 + X` for `X^2 = 0`. -/
private theorem exp_of_mul_self {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {X : 𝔸}
    (hX : X * X = 0) : exp X = 1 + X := by
  rw [exp_eq_tsum ℝ]
  change (∑' n : ℕ, ((n ! : ℝ)⁻¹) • X ^ n) = _
  rw [tsum_eq_sum (s := range 2) fun n hn ↦ ?_]
  · simp [sum_range_succ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (mem_range.not.1 hn))
    rw [pow_add, pow_two, hX, zero_mul, smul_zero]

/-- The component along `e_i` of the formula applied to `e_0` vanishes unless the first `i` letters
of the word are a sublist of the letters of the formula. -/
private theorem take_sublist_of_ne_zero {w : List κ} (hw : w.IsChain (· ≠ ·)) (l : List (ℝ × κ))
    (t : ℝ) (i : Fin (w.length + 1))
    (h : productFormula (wordOp w) l t (Pi.single 0 1) i ≠ 0) :
    (w.take i).Sublist (l.map Prod.snd) := by
  induction l using List.reverseRecOn generalizing i with
  | nil =>
    have h1 : i = 0 := by
      by_contra h1
      exact h (by simp [productFormula, h1])
    simp [h1]
  | append_singleton l x ih =>
    have h1 : productFormula (wordOp w) (l ++ [x]) t =
        (1 + t • x.1 • wordOp w x.2) * productFormula (wordOp w) l t := by
      rw [productFormula, exponents_append, expProd_append, exponents_cons, exponents_nil,
        expProd_cons, expProd_nil, one_mul, exp_of_mul_self, productFormula]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, wordOp_mul_self hw, smul_zero, smul_zero]
    rw [h1] at h
    set v := productFormula (wordOp w) l t (Pi.single 0 1) with hv
    replace h : v i + t * (x.1 * wordOp w x.2 v i) ≠ 0 := h
    rw [List.map_append, List.map_singleton]
    by_cases h2 : v i = 0
    · refine Fin.cases (fun _ _ ↦ by simp) (fun j h h2 ↦ ?_) i h h2
      rw [h2, zero_add, wordOp_succ] at h
      by_cases h3 : w[j] = x.2
      · rw [ite_eq_left h3] at h
        have h4 := ih j.castSucc (right_ne_zero_of_mul (right_ne_zero_of_mul h))
        rw [Fin.val_succ, List.take_add_one, List.getElem?_eq_getElem j.isLt]
        refine h4.append ?_
        simpa using h3
      · rw [ite_eq_right h3, mul_zero, mul_zero] at h
        exact absurd rfl h
    · exact (ih i h2).trans (List.sublist_append_left _ _)

end Words

/-- **The words of length `p` occur in a formula of order `p`.** If the product formula of `l` has
order `p` for all operators, then every word of length `p` in the parts whose neighbouring letters
are distinct is a sublist of the list of the parts of the formula. In particular the formula has at
least `p` exponentials. -/
theorem IsFormulaOfOrder.sublist [Fintype κ] {l : List (ℝ × κ)} {p : ℕ}
    (h : IsFormulaOfOrder l p) {w : List κ} (hw : w.IsChain (· ≠ ·)) (hp : w.length = p) :
    w.Sublist (l.map Prod.snd) := by
  classical
  subst hp
  by_contra hne
  let _ : NormedAlgebra ℚ ((Fin (w.length + 1) → ℝ) →L[ℝ] (Fin (w.length + 1) → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  set H := ∑ k, wordOp w k with hH
  let e : ℕ → Fin (w.length + 1) → ℝ := fun n i ↦ if (i : ℕ) = n then 1 else 0
  have he0 : (Pi.single 0 1 : Fin (w.length + 1) → ℝ) = e 0 := by
    funext i
    simp only [e, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
  -- the powers of the sum
  have hHe : ∀ n, (H ^ n) (Pi.single 0 1) = e n := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, he0]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hH, sum_apply]
      funext i
      rw [Finset.sum_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [wordOp_zero, e]
      · simp only [wordOp_succ, sum_ite_eq, mem_univ, ite_true]
        simp [e]
  let ψ : ((Fin (w.length + 1) → ℝ) →L[ℝ] (Fin (w.length + 1) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (Fin.last w.length) : (Fin (w.length + 1) → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ _ (Pi.single 0 1))
  have hψ : ∀ t : ℝ, ψ (exp (t • H)) = t ^ w.length * (w.length ! : ℝ)⁻¹ := fun t ↦ by
    have h1 := (ψ.hasSum (expSeries_summable' (𝕂 := ℝ) (t • H)).hasSum).tsum_eq
    rw [exp_eq_tsum ℝ]
    refine h1.symm.trans ((tsum_eq_single w.length fun n hn ↦ ?_).trans ?_)
    · have h2 : ψ (H ^ n) = 0 := (congrFun (hHe n) (Fin.last w.length)).trans (by
        simp [e, hn.symm])
      rw [smul_pow, map_smul, map_smul, h2, smul_zero, smul_zero]
    · have h2 : ψ (H ^ w.length) = 1 := (congrFun (hHe _) (Fin.last w.length)).trans (by simp [e])
      rw [smul_pow, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have hS : ∀ t : ℝ, ψ (productFormula (wordOp w) l t) = 0 := fun t ↦ by
    by_contra h1
    have h2 := take_sublist_of_ne_zero hw l t (Fin.last w.length) h1
    rw [Fin.val_last, List.take_length] at h2
    exact hne h2
  have h1 := (ψ.isBigO_comp (fun t ↦ productFormula (wordOp w) l t - exp (t • H))
    (𝓝 (0 : ℝ))).trans (h _ (wordOp w))
  have h2 := eq_zero_of_sum_pow_smul_isBigO (n := w.length + 1)
    (c := fun i ↦ if i = w.length then (w.length ! : ℝ)⁻¹ else 0)
    (h1.neg_left.congr_left fun t ↦ by simp [map_sub, hS, hψ]) w.length (Nat.lt_succ_self _)
  simp [Nat.factorial_ne_zero] at h2

/-- The alternating word `x y x …` with `n` letters. -/
private def altWord (x y : κ) : ℕ → List κ
  | 0 => []
  | n + 1 => x :: altWord y x n

private theorem length_altWord (x y : κ) (n : ℕ) : (altWord x y n).length = n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [altWord, List.length_cons, ih]

private theorem isChain_altWord {x y : κ} (h : x ≠ y) (n : ℕ) :
    (altWord x y n).IsChain (· ≠ ·) := by
  induction n generalizing x y with
  | zero => exact .nil
  | succ n ih =>
    rcases n with - | n
    · exact .singleton _
    · exact .cons_cons h (ih h.symm)

/-- The lists of the parts of the stages in which `y` does not precede `x` in the first stage, `x`
does not precede `y` in the second one, and so on. -/
private def AltStages (x y : κ) : List (List κ) → Prop
  | [] => True
  | s :: ss => ¬[y, x].Sublist s ∧ AltStages y x ss

/-- An alternating word that begins with `x` and is a sublist of `Υ` alternating stages has at most
`Υ + 1` letters, and one that begins with `y` at most `Υ`. -/
private theorem le_of_altWord_sublist {x y : κ} (ss : List (List κ)) (h : AltStages x y ss)
    (n : ℕ) :
    ((altWord x y n).Sublist ss.flatten → n ≤ ss.length + 1) ∧
      ((altWord y x n).Sublist ss.flatten → n ≤ ss.length) := by
  induction ss generalizing x y n with
  | nil =>
    have h2 : ∀ {x y : κ}, (altWord x y n).Sublist [] → n = 0 := fun h1 ↦ by
      simpa [length_altWord] using h1.length_le
    exact ⟨fun h1 ↦ (h2 h1).trans_le (Nat.zero_le _), fun h1 ↦ (h2 h1).le⟩
  | cons s ss ih =>
    obtain ⟨hs, hss⟩ := h
    rw [List.flatten_cons]
    -- the letters that the first stage contributes, and the rest
    have key : ∀ {x' y' : κ}, (altWord x' y' n).Sublist (s ++ ss.flatten) →
        (altWord x' y' n).Sublist ss.flatten ∨
        (∃ m, n = m + 1 ∧ (altWord y' x' m).Sublist ss.flatten) ∨
        (∃ m, n = m + 2 ∧ [x', y'].Sublist s ∧ (altWord x' y' m).Sublist ss.flatten) ∨
        [x', y', x'].Sublist s := fun {x' y'} h1 ↦ by
      obtain ⟨u, v, huv, hu, hv⟩ := List.sublist_append_iff.1 h1
      rcases u with - | ⟨a, - | ⟨b, - | ⟨c, u⟩⟩⟩
      · exact .inl (huv ▸ hv)
      · rcases n with - | n
        · simp [altWord] at huv
        · simp only [altWord, List.cons_append, List.nil_append, List.cons.injEq] at huv
          exact .inr (.inl ⟨n, rfl, huv.2 ▸ hv⟩)
      · rcases n with - | - | n
        · simp [altWord] at huv
        · simp [altWord] at huv
        · simp only [altWord, List.cons_append, List.nil_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl, huv⟩ := huv
          exact .inr (.inr (.inl ⟨n, rfl, hu, huv ▸ hv⟩))
      · rcases n with - | - | - | n
        · simp [altWord] at huv
        · simp [altWord] at huv
        · simp [altWord] at huv
        · simp only [altWord, List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl, rfl, -⟩ := huv
          exact .inr (.inr (.inr ((List.Sublist.cons_cons _ (.cons_cons _ (.cons_cons _
            (List.nil_sublist u)))).trans hu)))
    rw [List.length_cons]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · rcases key h1 with h2 | ⟨m, rfl, h2⟩ | ⟨m, rfl, -, h2⟩ | h2
      · exact ((ih hss n).2 h2).trans (by omega)
      · exact Nat.succ_le_succ ((ih hss m).1 h2)
      · exact Nat.add_le_add_right ((ih hss m).2 h2) 2
      · exact absurd ((List.sublist_cons_self x [y, x]).trans h2) hs
    · rcases key h1 with h2 | ⟨m, rfl, h2⟩ | ⟨m, rfl, h2, -⟩ | h2
      · exact (ih hss n).1 h2
      · exact Nat.succ_le_succ ((ih hss m).2 h2)
      · exact absurd h2 hs
      · exact absurd ((List.Sublist.cons_cons y (.cons_cons x (List.nil_sublist [y]))).trans h2) hs

private theorem altStages_ofFn {x y : κ} {Υ : ℕ} (f : Fin Υ → List κ)
    (h : ∀ υ : Fin Υ, ¬(if Even (υ : ℕ) then [y, x] else [x, y]).Sublist (f υ)) :
    AltStages x y (List.ofFn f) := by
  induction Υ generalizing x y with
  | zero => rw [List.ofFn_zero]; trivial
  | succ Υ ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using h 0, ih _ fun υ ↦ ?_⟩
    have h1 := h υ.succ
    rw [Fin.val_succ] at h1
    by_cases h2 : Even (υ : ℕ)
    · simpa [Nat.even_add_one, h2] using h1
    · simpa [Nat.even_add_one, h2] using h1

/-- **The order is at most the number of stages plus one.** Let a formula with `Υ` stages have order
`p` for all operators, and let the relative order of two of the parts be reversed from each stage to
the next. Then `p ≤ Υ + 1`. In arXiv:1912.08854, `app.tex`, `eq:loc_pf`, the parts `1` and `2` have
this property, and `Υ + 1` is the number `Γ` of the shells. -/
theorem IsFormulaOfOrder.le_stages_add_one {Υ Γ p : ℕ} {a : Fin Υ → Fin Γ → ℝ}
    {π : Fin Υ → Equiv.Perm (Fin Γ)} (h : IsFormulaOfOrder (stages a π) p) {x y : Fin Γ}
    (hne : x ≠ y) (hπ : ∀ υ : Fin Υ, if Even (υ : ℕ) then (π υ).symm x < (π υ).symm y
      else (π υ).symm y < (π υ).symm x) : p ≤ Υ + 1 := by
  have h1 := h.sublist (isChain_altWord hne p) (length_altWord x y p)
  have h2 : (stages a π).map Prod.snd = (List.ofFn fun υ ↦ List.ofFn (π υ)).flatten := by
    simp only [stages, List.map_flatten, List.map_ofFn]
    congr 2
    funext υ
    exact List.map_ofFn
  have h3 : ∀ (σ : Equiv.Perm (Fin Γ)) (b c : Fin Γ), [b, c].Sublist (List.ofFn σ) →
      σ.symm b < σ.symm c := fun σ b c h3 ↦ by
    have h4 : (List.ofFn σ).Pairwise fun b c ↦ σ.symm b < σ.symm c :=
      List.pairwise_ofFn.2 fun i j hij ↦ by simpa using hij
    simpa using h4.sublist h3
  rw [h2] at h1
  have h5 := (le_of_altWord_sublist _ (altStages_ofFn (x := x) (y := y) (fun υ ↦ List.ofFn (π υ))
    fun υ h4 ↦ ?_) p).1 h1
  · simpa using h5
  · have h6 := hπ υ
    split_ifs at h4 h6 with h7
    · exact lt_asymm h6 (h3 _ _ _ h4)
    · exact lt_asymm h6 (h3 _ _ _ h4)

end ProductFormula
