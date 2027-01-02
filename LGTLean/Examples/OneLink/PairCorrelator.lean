/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HaarIntegral
import LGTLean.Examples.OneLink.TwirlBranch

/-!
# The character expansion of the Itzykson–Zuber pair correlator

For diagonal `X = diag x`, `Y = diag y` and the Haar measure of `U(N)`,

`∫ U_{ij} (U†)_{ji} exp (Tr (X U Y U†)) dU
  = ∑_λ ∑_{μ = λ - □} (d_λ)² / (s_λ(1^N) d_μ) P^{(i)}_{λμ}(x) P^{(j)}_{λμ}(y)`

(`hasSum_pairTerm`), `d_λ = S_λ{δ_{k,1}} = f^λ / |λ|!`, with the corner components `P_{λμ}` of
`LGTLean.Examples.OneLink.SchurCorner`; and `∫ U_{ij} (U†)_{kl} exp (Tr (X U Y U†)) dU = 0` unless
`i = l` and `j = k` (`integral_pair_eq_zero`).

This is the formula proposed by A. Morozov and H. Sifat, arXiv:2611.34829, Eq. `master201` (TeX
lines 210–233), stated there from comparison with known cases; arXiv:2612.07961 lists a general
proof among the open problems (TeX line 4218). A proof was claimed in a preprint of Z. He,
"Skew-path character formulas for Itzykson–Zuber correlators" (Zenodo record 25066726), which has
been removed and was not available to us. The source writes the index `i` on both factors; the
second is built from `Y_{jj}`, and carries `j` here.

The integral is the link correlator of the Kazakov–Migdal model.
-/

open Finset Matrix PermutationRepresentation TensorPower MeasureTheory MvPolynomial

open scoped Nat

namespace LGT.OneLink

variable {N m k : ℕ}

/-! ### One degree -/

theorem trace_ten (A : Fin k → Matrix (Fin N) (Fin N) ℂ) : (ten A).trace = ∏ c, (A c).trace := by
  simp only [trace, diag_apply, ten, of_apply]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- `x^{⊗m} ⊗ E_{ii}`. -/
noncomputable def slotOp (m : ℕ) (x : Fin N → ℂ) (i : Fin N) :
    Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ :=
  ten (slot (m := m) x (single i i 1))

theorem trace_slotOp_conj (x y : Fin N → ℂ) (i j : Fin N) (U : Matrix (Fin N) (Fin N) ℂ) :
    (slotOp m x i * (tensorPow U * slotOp m y j * tensorPow (star U))).trace =
      U i j * star (U i j) * (diagonal x * U * diagonal y * Uᴴ).trace ^ m := by
  have hU : ∀ V : Matrix (Fin N) (Fin N) ℂ, tensorPow (k := m + 1) V = ten fun _ ↦ V := fun V ↦ by
    ext w v; rw [ten, of_apply, tensorPow_apply]
  rw [slotOp, slotOp, hU, hU, ten_mul, ten_mul, ten_mul, trace_ten, Fin.prod_univ_castSucc]
  simp only [slot_castSucc, slot_last]
  rw [prod_const, card_univ, Fintype.card_fin, mul_comm]
  congr 1
  · rw [trace_single_mul, one_smul, Matrix.mul_apply, sum_eq_single j]
    · rw [mul_single_apply_same, mul_one, star_apply]
    · intro b _ hb
      rw [mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  · rw [star_eq_conjTranspose]; simp only [Matrix.mul_assoc]

theorem commute_slotOp (y : Fin N → ℂ) (j : Fin N) (σ : Equiv.Perm (Fin m)) :
    Commute (permOp (copyPerm (Fin N) (m + 1)) (firstCopies m σ)) (slotOp m y j) := by
  refine commute_permOp_of_apply_eq _ _ fun w v ↦ ?_
  have hc : ∀ (z : Fin (m + 1) → Fin N) (c : Fin m),
      copyPerm (Fin N) (m + 1) (firstCopies m σ) z c.castSucc = z (σ⁻¹ c).castSucc := fun z c ↦ by
    rw [copyPerm_apply, ← map_inv, firstCopies_castSucc]
  have hl : ∀ z : Fin (m + 1) → Fin N,
      copyPerm (Fin N) (m + 1) (firstCopies m σ) z (Fin.last m) = z (Fin.last m) := fun z ↦ by
    rw [copyPerm_apply, ← map_inv, firstCopies_last]
  rw [slotOp, ten, of_apply, of_apply, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [slot_castSucc, slot_last, hc, hl]
  congr 1
  exact Fintype.prod_equiv σ⁻¹ _ _ fun c ↦ rfl

theorem eval_slotPoly (x : Fin N → ℂ) (i : Fin N)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    eval x (slotPoly i a) =
      (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a * slotOp m x i).trace := by
  rw [slotPoly, eval_pTr, pTr_complex, slotOp]
  congr 3
  funext c
  refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · rw [slot_last, slot_last]
    ext a b; simp [single_apply, apply_ite (eval x)]
  · rw [slot_castSucc, slot_castSucc]
    ext a b; simp [diagonal_apply, apply_ite (eval x)]

/-- The integral of one degree of the exponential. -/
theorem integral_pow_eq_trace (x y : Fin N → ℂ) (i j : Fin N) (m : ℕ) :
    ∫ U, inclU N U i j * star (inclU N U i j) *
        (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace ^ m ∂(unitaryHaar (Fin N)) =
      (slotOp m x i * unitaryTwirl (slotOp m y j)).trace := by
  have hint := integrable_twirlIntegrand (slotOp m y j)
  have e : ∀ w, (slotOp m x i * unitaryTwirl (slotOp m y j)) w w =
      ∫ U, (slotOp m x i * (tensorPow (k := m + 1) (U : Matrix (Fin N) (Fin N) ℂ) *
        slotOp m y j * tensorPow (k := m + 1) (star U : Matrix (Fin N) (Fin N) ℂ))) w w
          ∂(unitaryHaar (Fin N)) := fun w ↦ by
    have := integral_mul_mul_apply (slotOp m x i) 1 _ hint
      (T := unitaryTwirl (slotOp m y j)) (fun _ _ ↦ rfl) w w
    simp only [mul_one] at this
    exact this
  simp only [trace, Matrix.diag_apply, e]
  rw [← integral_finsetSum _ fun w _ ↦
    (integrable_finsetSum univ fun z _ ↦ (hint z w).const_mul (slotOp m x i w z)).congr
      (Filter.Eventually.of_forall fun U ↦ Matrix.mul_apply.symm)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  exact (trace_slotOp_conj (m := m) x y i j (U : Matrix (Fin N) (Fin N) ℂ)).symm

/-! ### Labels and partitions -/

theorem planch_part {l : IrrepLabel (Equiv.Perm (Fin k))} (hl : HasRows N l) :
    planch (part N l) = (l.dim : ℂ) / k ! := by
  rw [planch, sum_part hl, ← dim_eq_hookFormula_of_rows l hl]
  push_cast
  rfl

/-- For a partition the defining equation of `schurPoly` holds: the quotient of the alternants
exists. -/
theorem altPoly_mul_schurPoly {p : Fin N → ℕ} (hp : Antitone p) :
    altPoly 0 * schurPoly p = altPoly p := by
  obtain ⟨k, hk⟩ : ∃ k, ∑ a, p a = k := ⟨_, rfl⟩
  obtain ⟨l, hl, rfl⟩ := exists_part_eq hp hk
  have hd : (l.dim : ℂ) ≠ 0 := by exact_mod_cast l.dim_pos.ne'
  refine MvPolynomial.funext fun y ↦ ?_
  have h := congrArg (eval y) (pTr_labelProj hl)
  have h1 : (fun _ : Fin k ↦ (diagonal (X : Fin N → MvPolynomial (Fin N) ℂ)).map (eval y)) =
      fun _ ↦ diagonal y := by
    funext c
    ext a b
    simp [diagonal_apply, apply_ite (eval y)]
  rw [map_mul, eval_C, eval_pTr, pTr_complex, h1, ten_const_diagonal,
    trace_labelProj_mul_tensorPow] at h
  rw [map_mul, eval_altPoly, eval_altPoly, ← mul_left_cancel₀ hd h, alternant_mul_glChar hl]

/-- The sum over the labels of `S_m` for one label of `S_{m+1}`. -/
theorem sum_branch_eq (x y : Fin N → ℂ) (i j : Fin N) {l : IrrepLabel (Equiv.Perm (Fin (m + 1)))}
    (hl : HasRows N l) :
    (∑ n, (branchOp N l n * slotOp m x i).trace * (branchOp N l n * slotOp m y j).trace /
      (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l)) / m ! =
      ∑ r ∈ corners (part N l), planch (part N l) ^ 2 /
        (eval 1 (schurPoly (part N l)) * planch (removeBox (part N l) r)) *
          (eval x (cornerComp i (part N l) r) * eval y (cornerComp j (part N l) r)) := by
  classical
  obtain ⟨ν, h1, h2, h3⟩ := exists_corner_label hl
  have hcomp : ∀ (z : Fin N → ℂ) (a : Fin N), ∀ r ∈ corners (part N l),
      ((m : ℂ) + 1) * (branchOp N l (ν r) * slotOp m z a).trace =
        l.dim * eval z (cornerComp a (part N l) r) := fun z a r hr ↦ by
    have h := congrArg (eval z) (slotPoly_branchElt a hl (fun s hs ↦ (h1 s hs).2.2.2) h2 h3 hr)
    rw [smul_eval, smul_eval, eval_slotPoly] at h
    exact h
  have hsum : (∑ n, (branchOp N l n * slotOp m x i).trace * (branchOp N l n * slotOp m y j).trace /
      (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l)) = ∑ r ∈ corners (part N l),
        (branchOp N l (ν r) * slotOp m x i).trace * (branchOp N l (ν r) * slotOp m y j).trace /
          ((ν r).dim * multiplicity (copyPerm (Fin N) (m + 1)) l) := by
    rw [← sum_image (f := fun n ↦ (branchOp N l n * slotOp m x i).trace *
      (branchOp N l n * slotOp m y j).trace /
        (n.dim * multiplicity (copyPerm (Fin N) (m + 1)) l)) (g := ν) h2]
    refine (sum_subset (subset_univ _) fun n _ hn ↦ ?_).symm
    have : branchOp N l n = 0 := by
      refine rep_branchElt_eq_zero ?_
      by_contra hne
      obtain ⟨s, hs, hsn⟩ := h3 n hne
      exact hn (mem_image.2 ⟨s, hs, hsn⟩)
    simp [this]
  rw [hsum, sum_div]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨g1, g2, -, -⟩ := h1 r hr
  rw [← g2, planch_part hl, planch_part g1, eval_one_schurPoly hl]
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have e1 : ∀ (z : Fin N → ℂ) (a : Fin N), (branchOp N l (ν r) * slotOp m z a).trace =
      l.dim * eval z (cornerComp a (part N l) r) / (m + 1) := fun z a ↦ by
    rw [eq_div_iff hm, mul_comm]; exact hcomp z a r hr
  have hn : ((ν r).dim : ℂ) ≠ 0 := by exact_mod_cast (ν r).dim_pos.ne'
  have hmu : (multiplicity (copyPerm (Fin N) (m + 1)) l : ℂ) ≠ 0 := by
    exact_mod_cast (multiplicity_pos hl).ne'
  have hf : (m ! : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [e1, e1, Nat.factorial_succ]
  push_cast
  field_simp

/-- The part of the integral with `|λ| = m + 1`. -/
theorem trace_twirl_eq_pairTerm (x y : Fin N → ℂ) (i j : Fin N) (m : ℕ) :
    (slotOp m x i * unitaryTwirl (slotOp m y j)).trace / m ! = pairTerm i j x y (m + 1) := by
  classical
  rw [trace_mul_twirl fun σ ↦ commute_slotOp y j σ, sum_div, pairTerm]
  rw [← sum_filter_add_sum_filter_not univ (fun l : IrrepLabel (Equiv.Perm (Fin (m + 1))) ↦
    HasRows N l), sum_eq_zero (s := univ.filter fun l ↦ ¬HasRows N l), add_zero]
  · refine sum_bij (fun l _ ↦ part N l) (fun l hl ↦ ?_) (fun l hl l' hl' h ↦ ?_)
      (fun p hp ↦ ?_) fun l hl ↦ sum_branch_eq x y i j (mem_filter.1 hl).2
    · rw [partsOf, mem_filter, mem_piAntidiag]
      exact ⟨⟨sum_part (mem_filter.1 hl).2, fun a _ ↦ mem_univ a⟩, antitone_part l⟩
    · exact TensorPower.hasRows_iff_part (mem_filter.1 hl).2 (mem_filter.1 hl').2 h
    · rw [partsOf, mem_filter, mem_piAntidiag] at hp
      obtain ⟨l, h1, h2⟩ := exists_part_eq hp.2 hp.1.1
      exact ⟨l, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
  · intro l hl
    simp [branchOp_eq_zero_of_not_hasRows (mem_filter.1 hl).2]

/-! ### The exponential series -/

theorem unitaryHaar_eq (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ = unitaryHaar (Fin N) := by
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem continuous_izTrace (x y : Fin N → ℂ) : Continuous fun U : unitaryGroup (Fin N) ℂ ↦
    (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace := by
  have h := continuous_inclU (N := N)
  exact (((continuous_const.matrix_mul h).matrix_mul continuous_const).matrix_mul
    h.matrix_conjTranspose).matrix_trace

/-- **The character expansion of the Itzykson–Zuber pair correlator** (arXiv:2611.34829, Eq.
`master201`): the integral `∫ U_{ij} (U†)_{ji} exp (Tr (X U Y U†)) dU` over `U(N)`, `X = diag x`,
`Y = diag y`, is the sum over the partitions `λ ≠ ∅` with at most `N` rows, ordered by their size,
and over their corners.

**Local fix (index of the second factor):** the source prints `P^{(i)}(Y)`, defined with `Y_{jj}`;
here it is `P^{(j)}(Y)`, see `docs/paper-gaps/ms26_pair_correlator_index.tex`. -/
theorem hasSum_pairTerm (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (x y : Fin N → ℂ) (i j : Fin N) :
    HasSum (fun n ↦ pairTerm i j x y (n + 1))
      (∫ U, inclU N U i j * star (inclU N U i j) *
        Complex.exp (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace ∂μ) := by
  rw [unitaryHaar_eq μ]
  let t : unitaryGroup (Fin N) ℂ → ℂ := fun U ↦
    (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace
  let u : unitaryGroup (Fin N) ℂ → ℂ := fun U ↦ inclU N U i j * star (inclU N U i j)
  have ht : Continuous t := continuous_izTrace x y
  have hu : Continuous u := by
    have h := (continuous_inclU (N := N)).matrix_elem i j
    exact h.mul h.star
  let F : ℕ → unitaryGroup (Fin N) ℂ → ℂ := fun n U ↦ u U * (t U ^ n / n !)
  have hFc : ∀ n, Continuous (F n) := fun n ↦ hu.mul ((ht.pow n).div_const _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Set.mem_univ _))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 (Set.mem_univ _))
  have hbound : ∀ n U, ‖F n U‖ ≤ D * (C ^ n / n !) := fun n U ↦ by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (hD U (Set.mem_univ _)) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC U (Set.mem_univ _)) n) (by positivity))
        (by positivity) hD0
  have hint : ∀ n, Integrable (F n) (unitaryHaar (Fin N)) := fun n ↦
    (hFc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : Summable fun n ↦ ∫ U, ‖F n U‖ ∂(unitaryHaar (Fin N)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun U ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial C).mul_left D)
    refine (integral_mono (hint n).norm (integrable_const _) (hbound n)).trans ?_
    simp
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have e1 : ∀ n, ∫ U, F n U ∂(unitaryHaar (Fin N)) = pairTerm i j x y (n + 1) := fun n ↦ by
    rw [← trace_twirl_eq_pairTerm, ← integral_pow_eq_trace, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [F, u, t]
    ring
  have e2 : ∀ U, ∑' n, F n U = u U * Complex.exp (t U) := fun U ↦ by
    simp only [F]
    rw [tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp only [e1, e2] at h
  exact h

/-! ### The other matrix elements -/

theorem isMulRightInvariant_haar (V : unitaryGroup (Fin N) ℂ)
    (F : unitaryGroup (Fin N) ℂ → ℂ) :
    ∫ U, F (U * V) ∂(unitaryHaar (Fin N)) = ∫ U, F U ∂(unitaryHaar (Fin N)) := by
  have h1 : Measure.map (· * V) (unitaryHaar (Fin N)) = unitaryHaar (Fin N) := by
    have : IsProbabilityMeasure (Measure.map (· * V) (unitaryHaar (Fin N))) :=
      ⟨by rw [Measure.map_apply (measurable_mul_const V) MeasurableSet.univ]; simp⟩
    exact unitaryHaar_eq _
  conv_rhs => rw [← h1]
  exact (integral_map_equiv (MeasurableEquiv.mulRight V) F).symm

/-- A diagonal unitary matrix with one entry `-1`. -/
noncomputable def signU (a : Fin N) : unitaryGroup (Fin N) ℂ :=
  ⟨diagonal fun b ↦ if b = a then -1 else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext b
    by_cases h : b = a <;> simp [h]⟩

/-- **The other matrix elements vanish**: `∫ U_{ij} (U†)_{kl} exp (Tr (X U Y U†)) dU = 0` unless
`i = l` and `j = k`. -/
theorem integral_pair_eq_zero (μ : Measure (unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (x y : Fin N → ℂ) {i j k l : Fin N} (h : ¬(i = l ∧ j = k)) :
    ∫ U, inclU N U i j * star (inclU N U l k) *
      Complex.exp (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace ∂μ = 0 := by
  rw [unitaryHaar_eq μ]
  set F : unitaryGroup (Fin N) ℂ → ℂ := fun U ↦ inclU N U i j * star (inclU N U l k) *
    Complex.exp (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace with hF
  have hneg : (∀ U, F (signU i * U) = -F U) ∨ (∀ U, F (U * signU j) = -F U) := by
    by_cases hil : i = l
    · right
      have hjk : j ≠ k := fun e ↦ h ⟨hil, e⟩
      intro U
      have hs : inclU N (signU j) = diagonal fun b ↦ if b = j then -1 else 1 := rfl
      have h1 : inclU N U * inclU N (signU j) * diagonal y *
          (inclU N U * inclU N (signU j))ᴴ = inclU N U * diagonal y * (inclU N U)ᴴ := by
        rw [conjTranspose_mul, hs, diagonal_conjTranspose]
        have : diagonal (fun b ↦ if b = j then (-1 : ℂ) else 1) * diagonal y *
            diagonal (star fun b ↦ if b = j then (-1 : ℂ) else 1) = diagonal y := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext b
          by_cases hb : b = j <;> simp [hb]
        calc _ = inclU N U * (diagonal (fun b ↦ if b = j then (-1 : ℂ) else 1) * diagonal y *
              diagonal (star fun b ↦ if b = j then (-1 : ℂ) else 1)) * (inclU N U)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [this]
      simp only [hF, map_mul]
      rw [show diagonal x * (inclU N U * inclU N (signU j)) * diagonal y *
        (inclU N U * inclU N (signU j))ᴴ = diagonal x * (inclU N U * inclU N (signU j) *
          diagonal y * (inclU N U * inclU N (signU j))ᴴ) by simp only [Matrix.mul_assoc], h1, hs,
        mul_diagonal, mul_diagonal]
      simp [hjk.symm, Matrix.mul_assoc]
    · left
      intro U
      have hs : inclU N (signU i) = diagonal fun b ↦ if b = i then -1 else 1 := rfl
      have h1 : (diagonal x * (inclU N (signU i) * inclU N U) * diagonal y *
          (inclU N (signU i) * inclU N U)ᴴ).trace =
            (diagonal x * inclU N U * diagonal y * (inclU N U)ᴴ).trace := by
        rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_comm, hs, diagonal_conjTranspose]
        have : diagonal (star fun b ↦ if b = i then (-1 : ℂ) else 1) * (diagonal x *
            diagonal (fun b ↦ if b = i then (-1 : ℂ) else 1)) = diagonal x := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext b
          by_cases hb : b = i <;> simp [hb]
        calc _ = (diagonal (star fun b ↦ if b = i then (-1 : ℂ) else 1) * (diagonal x *
              diagonal (fun b ↦ if b = i then (-1 : ℂ) else 1)) * inclU N U * diagonal y *
                (inclU N U)ᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [this]
      simp only [hF, map_mul]
      rw [h1, hs, diagonal_mul, diagonal_mul]
      simp [Ne.symm hil]
  have h0 : ∫ U, F U ∂(unitaryHaar (Fin N)) = -∫ U, F U ∂(unitaryHaar (Fin N)) := by
    rcases hneg with h | h
    · conv_lhs => rw [← integral_mul_left_eq_self F (signU i)]
      simp only [h, integral_neg]
    · conv_lhs => rw [← isMulRightInvariant_haar (signU j) F]
      simp only [h, integral_neg]
  exact self_eq_neg.1 h0

end LGT.OneLink
