/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.BCS
import LGTLean.Realization.FermionGaussian.GaugeInvariance
import LGTLean.Realization.FermionGaussian.MomentumContraction
import LGTLean.Realization.FermionGaussian.TwoBlockProjection

/-!
# The BCS form of a Gaussian vector of definite charge

Let `a_i`, `i ∈ m`, be modes of charge `-1` and `b_j`, `j ∈ k`, modes of charge `+1`, and
`G = Σ_j b†_j b_j - Σ_i a†_i a_i`. Every Gaussian vector `F` with `G F = q F` is, up to a factor,

`F ∝ ∏_s (u_s + v_s ã†_{e_s} b̃†_{f_s}) ∏_{x ∈ O} c̃†_x |Ω⟩`, `u_s, v_s ≥ 0`, `u_s² + v_s² = 1`,

where `ã_i = Σ_x (U_n)_{ix} a_x` and `b̃_j = Σ_y (U_p)_{jy} b_y` for unitary matrices `U_n`, `U_p`,
`e_s ↔ f_s` is a matching of modes `ã` with modes `b̃`, and `O` is a set of unmatched modes, all of
them negative or all of them positive (`LGT.FermionFock.IsGaussian.exists_bcsForm`). Here
`q = Σ_{x ∈ O} (charge of x)` (`LGT.FermionFock.gaussOp_bcsForm`), so `|q| = |O|`, and for `q = 0`
there are no filled modes besides the pairs (`LGT.FermionFock.IsGaussian.exists_bcsForm_zero`). The
change of modes does not mix the negative with the positive modes, so it commutes with `G`
(`LGT.FermionFock.commute_secondQ_fromBlocks_phase`): the transformation into the BCS form
preserves the gauge symmetry.

For `F = exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩` this is the singular value decomposition of `T`
(`LGT.FermionFock.exists_pairingState_bcsForm`): with `T = U_nᵀ Λ U_p` and the singular values
`λ_s`,

`F = ∏_s (1 + λ_s²)^{1/2} ∏_s (u_s + v_s ã†_{e_s} b̃†_{f_s}) |Ω⟩`,
`u_s = (1 + λ_s²)^{-1/2}`, `v_s = λ_s (1 + λ_s²)^{-1/2}`.

The source writes `T = W_n Λ W_p†` with `𝒰_n = W_n†` and `𝒰_p = W_pᵀ`; its `𝒰` are the matrices of
the annihilation operators, the complex conjugates of `U_n`, `U_p` above.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2042–2186
(Statement `lemma:A4`, "The Bogoliubov transformation into the BCS form preserves the gauge
symmetry"). The source proves it for the form `eqA`, with `q = 0`; a Gaussian vector of charge
`q = 0` that is orthogonal to the vacuum, such as `a†_1 b†_1 |Ω⟩`, has `u_s = 0` for some pair and
is covered by the general statement.

## Main definitions

* `LGT.matchSwap` — the involution of `m ⊕ k` that exchanges `e_s` and `f_s`.
-/

open Matrix

noncomputable section

namespace LGT

/-! ### Matchings -/

section Matching

variable {m k r : Type*}

open Classical in
/-- **The involution of a matching** `e_s ↔ f_s` of labels in `m` with labels in `k`: it exchanges
`e_s` and `f_s`, and fixes the labels that are not matched. -/
def matchSwap (e : r → m) (f : r → k) : m ⊕ k → m ⊕ k :=
  Sum.elim (fun i ↦ if h : ∃ s, e s = i then Sum.inr (f h.choose) else Sum.inl i)
    fun j ↦ if h : ∃ s, f s = j then Sum.inl (e h.choose) else Sum.inr j

variable {e : r → m} {f : r → k}

theorem matchSwap_inl (he : Function.Injective e) (s : r) :
    matchSwap e f (Sum.inl (e s)) = Sum.inr (f s) := by
  have h : ∃ t, e t = e s := ⟨s, rfl⟩
  rw [matchSwap, Sum.elim_inl, dite_eq_left h, he h.choose_spec]

theorem matchSwap_inr (hf : Function.Injective f) (s : r) :
    matchSwap e f (Sum.inr (f s)) = Sum.inl (e s) := by
  have h : ∃ t, f t = f s := ⟨s, rfl⟩
  rw [matchSwap, Sum.elim_inr, dite_eq_left h, hf h.choose_spec]

theorem matchSwap_inl_of_notMem {i : m} (h : i ∉ Set.range e) :
    matchSwap e f (Sum.inl i) = Sum.inl i :=
  dite_eq_right h

theorem matchSwap_inr_of_notMem {j : k} (h : j ∉ Set.range f) :
    matchSwap e f (Sum.inr j) = Sum.inr j :=
  dite_eq_right h

theorem involutive_matchSwap (he : Function.Injective e) (hf : Function.Injective f) :
    Function.Involutive (matchSwap e f) := by
  rintro (i | j)
  · by_cases h : i ∈ Set.range e
    · obtain ⟨s, rfl⟩ := h
      rw [matchSwap_inl he, matchSwap_inr hf]
    · rw [matchSwap_inl_of_notMem h, matchSwap_inl_of_notMem h]
  · by_cases h : j ∈ Set.range f
    · obtain ⟨s, rfl⟩ := h
      rw [matchSwap_inr hf, matchSwap_inl he]
    · rw [matchSwap_inr_of_notMem h, matchSwap_inr_of_notMem h]

theorem matchSwap_eq_self_iff (he : Function.Injective e) (hf : Function.Injective f)
    (x : m ⊕ k) : matchSwap e f x = x ↔
      x ∉ Set.range (Sum.inl ∘ e : r → m ⊕ k) ∧ x ∉ Set.range (Sum.inr ∘ f : r → m ⊕ k) := by
  rcases x with i | j
  · by_cases h : i ∈ Set.range e
    · obtain ⟨s, rfl⟩ := h
      simp [matchSwap_inl he]
    · have h' : ∀ s, e s ≠ i := fun s hs ↦ h ⟨s, hs⟩
      simp [matchSwap_inl_of_notMem h, h']
  · by_cases h : j ∈ Set.range f
    · obtain ⟨s, rfl⟩ := h
      simp [matchSwap_inr hf]
    · have h' : ∀ s, f s ≠ j := fun s hs ↦ h ⟨s, hs⟩
      simp [matchSwap_inr_of_notMem h, h']

end Matching

namespace FermionFock

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-! ### Changes of modes that preserve the charge -/

/-- **A change of modes that does not mix the negative with the positive modes commutes with the
gauge transformations** `e^{iφG}`. Source: arXiv:1507.08837, `eq:CanTrans`, lines 2043–2056
(`[𝒰, V_0] = 0`). -/
theorem commute_secondQ_fromBlocks_phase (U : Matrix m m ℂ) (W : Matrix k k ℂ) (φ : ℝ) :
    Commute (secondQ (fromBlocks U 0 0 W)) (phase (gaussCharge m k) φ) := by
  rw [phase, Commute, SemiconjBy, ← secondQ_mul, ← secondQ_mul]
  congr 1
  ext (i | i) (j | j) <;> simp [gaussCharge, mul_comm]

section Charge

variable (U : Matrix m m ℂ) (W : Matrix k k ℂ)

/-- `[G, c̃†_x] = q_x c̃†_x` for the modes of a change that does not mix the charges. -/
theorem gaussOp_mul_modeCdag (x : m ⊕ k) :
    gaussOp m k * modeCdag (fromBlocks U 0 0 W) x =
      modeCdag (fromBlocks U 0 0 W) x * gaussOp m k +
        (gaussCharge m k x : ℂ) • modeCdag (fromBlocks U 0 0 W) x := by
  have h : ∀ y : m ⊕ k, gaussOp m k * cdag y =
      cdag y * gaussOp m k + (gaussCharge m k y : ℂ) • cdag y := fun y ↦ by
    rw [gaussOp, chargeOp_eq_oneBody, oneBody_mul_cdag]
    simp [diagonal_apply]
  simp only [modeCdag, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_comm]
  rcases x with x | x <;> rcases y with y | y <;> simp [gaussCharge]

/-- The charge of a state with the modes of a set filled. -/
theorem gaussOp_filledState (O : Finset (m ⊕ k)) :
    gaussOp m k (filledState (fromBlocks U 0 0 W) O) =
      ((∑ x ∈ O, gaussCharge m k x : ℤ) : ℂ) • filledState (fromBlocks U 0 0 W) O := by
  have key : ∀ l : List (m ⊕ k),
      gaussOp m k ((l.map (modeCdag (fromBlocks U 0 0 W))).prod 1) =
        (((l.map (gaussCharge m k)).sum : ℤ) : ℂ) •
          (l.map (modeCdag (fromBlocks U 0 0 W))).prod 1 := by
    intro l
    induction l with
    | nil => simp [gaussOp, chargeOp_eq_oneBody, oneBody_apply_one]
    | cons x l ih =>
      have h := LinearMap.congr_fun (gaussOp_mul_modeCdag U W x)
        ((l.map (modeCdag (fromBlocks U 0 0 W))).prod 1)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp] at h
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, h, ih, map_smul, ← add_smul,
        List.map_cons, List.sum_cons]
      push_cast
      rw [add_comm]
  rw [filledState, key, Finset.sum_map_toList]

/-- **The charge of a state of BCS type that pairs negative with positive modes** is the charge of
the filled modes besides the pairs. Source: arXiv:1507.08837, lines 2157–2159. -/
theorem gaussOp_bcsForm {r : Type*} {e : r → m} {f : r → k} (he : Function.Injective e)
    (α β : m ⊕ k → ℂ) {S : Finset (m ⊕ k)} (hS : ∀ x ∈ S, x ∈ Set.range (Sum.inl ∘ e))
    (O : Finset (m ⊕ k)) :
    gaussOp m k (bcsState (fromBlocks U 0 0 W) (matchSwap e f) α β S
        (filledState (fromBlocks U 0 0 W) O)) =
      ((∑ x ∈ O, gaussCharge m k x : ℤ) : ℂ) •
        bcsState (fromBlocks U 0 0 W) (matchSwap e f) α β S
          (filledState (fromBlocks U 0 0 W) O) := by
  rw [apply_bcsState, gaussOp_filledState, bcsState, map_smul]
  · rfl
  · intro x hx
    obtain ⟨s, rfl⟩ := hS x hx
    rw [Function.comp_apply, matchSwap_inl he, Commute, SemiconjBy, ← mul_assoc,
      gaussOp_mul_modeCdag, add_mul, mul_assoc, gaussOp_mul_modeCdag, mul_add, smul_mul_assoc,
      mul_smul_comm, add_assoc, ← add_smul, mul_assoc]
    simp [gaussCharge]

end Charge

/-! ### The matrix `⟨X_A X_B†⟩` of a vector of definite charge -/

section Blocks

variable {F : Fock (m ⊕ k)}

/-- The matrix `⟨a†_i a_{i'}⟩`. -/
private def occA (F : Fock (m ⊕ k)) : Matrix m m ℂ :=
  Matrix.of fun i i' ↦ corr F (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i'))

/-- The matrix `1 - ⟨b_j b†_{j'}⟩`. -/
private def occB (F : Fock (m ⊕ k)) : Matrix k k ℂ :=
  1 - Matrix.of fun j j' ↦ corr F (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j'))

/-- The matrix `⟨a†_i b†_j⟩`. -/
private def occX (F : Fock (m ⊕ k)) : Matrix m k ℂ :=
  Matrix.of fun i j ↦ corr F (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inr j))

/-- Operators of different charge are not correlated. -/
private theorem corr_eq_zero (hF : F ≠ 0) {q : ℂ} (hq : gaussOp m k F = q • F) :
    (∀ i j, corr F (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0) ∧
      (∀ i i', corr F (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inl i')) = 0) ∧
      (∀ j j', corr F (Sum.inr (Sum.inr j)) (Sum.inl (Sum.inr j')) = 0) ∧
      ∀ j i, corr F (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl i)) = 0 := by
  obtain ⟨z, rfl⟩ := exists_int_of_charge (gaussCharge m k) hF hq
  obtain ⟨h1, h2, h3, h4⟩ := (covDirac_phase_eq_iff_blocks hF).mp
    (covDirac_phase_of_charge _ hF ⟨z, hq⟩)
  have g1 : ∀ i j, covR F (Sum.inl i) (Sum.inr j) = 0 := fun i j ↦ congrFun₂ h1 i j
  have g2 : ∀ i j, covR F (Sum.inr i) (Sum.inl j) = 0 := fun i j ↦ congrFun₂ h2 i j
  have g3 : ∀ i j, covQ F (Sum.inl i) (Sum.inl j) = 0 := fun i j ↦ congrFun₂ h3 i j
  have g4 : ∀ i j, covQ F (Sum.inr i) (Sum.inr j) = 0 := fun i j ↦ congrFun₂ h4 i j
  rw [corr_eq_covDirac hF]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [covDirac, g1, g2, g3, g4, Matrix.sub_apply, Matrix.smul_apply]

private theorem occ_relations (hF : IsGaussian F) {q : ℂ} (hq : gaussOp m k F = q • F) :
    (occA F)ᴴ = occA F ∧ (occB F)ᴴ = occB F ∧
      occA F * occA F + occX F * (occX F)ᴴ = occA F ∧
      occB F * occB F + (occX F)ᴴ * occX F = occB F ∧
      occA F * occX F = occX F * occB F := by
  obtain ⟨h1, h2, h3, h4⟩ := corr_eq_zero hF.ne_zero hq
  have hs : ∀ A B, star (corr F A B) = corr F B A := fun A B ↦
    congrFun₂ (corr_conjTranspose F) B A
  have hm : ∀ A B, ∑ D, corr F A D * corr F D B = corr F A B := fun A B ↦ by
    rw [← Matrix.mul_apply, hF.corr_mul_self]
  set P : Matrix k k ℂ :=
    Matrix.of fun j j' ↦ corr F (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j')) with hP
  have hB : occB F = 1 - P := rfl
  have hPs : Pᴴ = P := by ext i j; exact hs _ _
  have e1 : occA F * occA F + occX F * (occX F)ᴴ = occA F := by
    ext i i'
    have h := hm (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl i'))
    simp only [Fintype.sum_sum_type, h1, h2, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa only [occA, occX, conjTranspose_apply, of_apply, hs] using h
  have e2 : occA F * occX F + occX F * P = occX F := by
    ext i j
    have h := hm (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inr j))
    simp only [Fintype.sum_sum_type, h1, h2, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact h
  have e3 : (occX F)ᴴ * occX F + P * P = P := by
    ext i j
    have h := hm (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
    simp only [Fintype.sum_sum_type, h3, h4, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simpa only [hP, occX, conjTranspose_apply, of_apply, hs] using h
  refine ⟨by ext i j; exact hs _ _, by rw [hB, conjTranspose_sub, conjTranspose_one, hPs], e1, ?_,
    ?_⟩
  · rw [hB, eq_sub_of_add_eq e3]
    noncomm_ring
  · rw [hB, Matrix.mul_sub, Matrix.mul_one]
    exact eq_sub_of_add_eq e2

/-- **The annihilators of a vector of definite charge from the kernel of the projection.** -/
private theorem annihilate_of_kernel (hF : F ≠ 0) {q : ℂ} (hq : gaussOp m k F = q • F)
    {x : m → ℂ} {y : k → ℂ} (h1 : occA F *ᵥ x + occX F *ᵥ y = 0)
    (h2 : (occX F)ᴴ *ᵥ x + (y - occB F *ᵥ y) = 0) :
    ∑ i, x i • c (Sum.inl i) F + ∑ j, y j • cdag (Sum.inr j) F = 0 := by
  obtain ⟨g1, g2, g3, g4⟩ := corr_eq_zero hF hq
  have hs : ∀ A B, star (corr F A B) = corr F B A := fun A B ↦
    congrFun₂ (corr_conjTranspose F) B A
  have h := (corr_mulVec_eq_zero_iff hF (Sum.elim (Sum.elim x 0) (Sum.elim 0 y))).mp ?_
  · simpa [Fintype.sum_sum_type] using h
  · ext ((i | j) | (i | j))
    · simpa [mulVec, dotProduct, Fintype.sum_sum_type, occA, occX] using congrFun h1 i
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, ← hs (Sum.inl (Sum.inl _)), g1,
        ← hs (Sum.inr (Sum.inr _)), g3]
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, ← hs (Sum.inl (Sum.inl _)), g2,
        ← hs (Sum.inr (Sum.inr _)), g4]
    · have h := congrFun h2 j
      rw [occB, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel] at h
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, occX, hs] using h

/-- The same for the kernel of the complementary projection. -/
private theorem annihilate_of_range (hF : F ≠ 0) {q : ℂ} (hq : gaussOp m k F = q • F)
    {x : m → ℂ} {y : k → ℂ} (h1 : occA F *ᵥ x + occX F *ᵥ y = x)
    (h2 : (occX F)ᴴ *ᵥ x + (y - occB F *ᵥ y) = y) :
    ∑ i, star (x i) • cdag (Sum.inl i) F + ∑ j, star (y j) • c (Sum.inr j) F = 0 := by
  obtain ⟨g1, g2, g3, g4⟩ := corr_eq_zero hF hq
  have hs : ∀ A B, star (corr F A B) = corr F B A := fun A B ↦
    congrFun₂ (corr_conjTranspose F) B A
  have h := (one_sub_corr_mulVec_eq_zero_iff hF (Sum.elim (Sum.elim x 0) (Sum.elim 0 y))).mp ?_
  · simpa [Fintype.sum_sum_type] using h
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext ((i | j) | (i | j))
    · simpa [mulVec, dotProduct, Fintype.sum_sum_type, occA, occX] using (congrFun h1 i).symm
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, ← hs (Sum.inl (Sum.inl _)), g1,
        ← hs (Sum.inr (Sum.inr _)), g3]
    · simp [mulVec, dotProduct, Fintype.sum_sum_type, ← hs (Sum.inl (Sum.inl _)), g2,
        ← hs (Sum.inr (Sum.inr _)), g4]
    · have h := congrFun h2 j
      rw [occB, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel] at h
      simpa [mulVec, dotProduct, Fintype.sum_sum_type, occX, hs] using h.symm

end Blocks

/-! ### The BCS form -/

/-- The new modes, their occupation numbers and their annihilators. -/
private theorem exists_modes {F : Fock (m ⊕ k)} (hF : IsGaussian F) {q : ℂ}
    (hq : gaussOp m k F = q • F) :
    ∃ (Un : Matrix m m ℂ) (Up : Matrix k k ℂ) (N : ℕ) (e : Fin N → m) (f : Fin N → k)
      (u v occ : m ⊕ k → ℝ), Un * Unᴴ = 1 ∧ Up * Upᴴ = 1 ∧
      fromBlocks Un 0 0 Up * (fromBlocks Un 0 0 Up)ᴴ = 1 ∧
      Function.Injective e ∧ Function.Injective f ∧
      (∀ x, 0 ≤ u x ∧ 0 ≤ v x ∧ u x ^ 2 + v x ^ 2 = 1) ∧
      (∀ s, (u (Sum.inl (e s)) : ℂ) • modeC (fromBlocks Un 0 0 Up) (Sum.inl (e s)) F =
          (v (Sum.inl (e s)) : ℂ) • modeCdag (fromBlocks Un 0 0 Up) (Sum.inr (f s)) F ∧
        (u (Sum.inl (e s)) : ℂ) • modeC (fromBlocks Un 0 0 Up) (Sum.inr (f s)) F =
          -((v (Sum.inl (e s)) : ℂ) • modeCdag (fromBlocks Un 0 0 Up) (Sum.inl (e s)) F)) ∧
      (∀ x, matchSwap e f x = x → occ x = 1 → modeCdag (fromBlocks Un 0 0 Up) x F = 0) ∧
      (∀ x, matchSwap e f x = x → occ x ≠ 1 → modeC (fromBlocks Un 0 0 Up) x F = 0) ∧
      ∀ i j, matchSwap e f (Sum.inl i) = Sum.inl i → matchSwap e f (Sum.inr j) = Sum.inr j →
        occ (Sum.inl i) ≠ occ (Sum.inr j) := by
  obtain ⟨hA, hB, e1, e2, e3⟩ := occ_relations hF hq
  obtain ⟨W, V, a, b, N, e, f, hW, hV, ha, hb, hAW, hBV, he, hf, hef, hXV, ha1, hb1, hmax⟩ :=
    exists_unitary_twoBlockProjection hA hB e1 e2 e3
  have hF0 := hF.ne_zero
  have hW' := mul_eq_one_comm.mp hW
  have hV' := mul_eq_one_comm.mp hV
  set U : Matrix (m ⊕ k) (m ⊕ k) ℂ := fromBlocks Wᴴ 0 0 Vᵀ with hU
  have hUn : Wᴴ * Wᴴᴴ = 1 := by rw [conjTranspose_conjTranspose, hW]
  have hUp : Vᵀ * Vᵀᴴ = 1 := by
    have h : Vᵀᴴ = Vᴴᵀ := rfl
    rw [h, ← transpose_mul, hV, transpose_one]
  have hUU : U * Uᴴ = 1 := by
    rw [hU, fromBlocks_conjTranspose, fromBlocks_multiply, hUn, hUp]
    simp
  -- the columns of `W` and `V`
  have hAc : ∀ i, occA F *ᵥ Wᵀ i = (a i : ℂ) • Wᵀ i := fun i ↦ by
    ext x
    have h := congrFun₂ hAW x i
    rw [mul_diagonal] at h
    exact h.trans (mul_comm _ _)
  have hBc : ∀ j, occB F *ᵥ Vᵀ j = (b j : ℂ) • Vᵀ j := fun j ↦ by
    ext x
    have h := congrFun₂ hBV x j
    rw [mul_diagonal] at h
    exact h.trans (mul_comm _ _)
  let r : m → ℝ := fun i ↦ Real.sqrt (a i * (1 - a i))
  set M : Matrix m k ℂ := Matrix.of fun i j ↦
    ∑ s, if e s = i ∧ f s = j then (r i : ℂ) else 0 with hM
  have hXW : (occX F)ᴴ * W = V * Mᴴ := by
    have h : occX F = W * M * Vᴴ := by
      rw [← hXV, Matrix.mul_assoc, hV', Matrix.mul_one]
    rw [h]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hW,
      Matrix.mul_one]
  have hMs : ∀ i s, M i (f s) = if i = e s then (r (e s) : ℂ) else 0 := fun i s ↦ by
    rw [hM, of_apply, Finset.sum_eq_single s (fun t _ hts ↦ ite_eq_right fun h ↦ hts (hf h.2))
      (by simp)]
    by_cases h : i = e s
    · simp [h]
    · simp [h, Ne.symm h]
  have hMs' : ∀ j s, M (e s) j = if j = f s then (r (e s) : ℂ) else 0 := fun j s ↦ by
    rw [hM, of_apply, Finset.sum_eq_single s (fun t _ hts ↦ ite_eq_right fun h ↦ hts (he h.1))
      (by simp)]
    by_cases h : j = f s
    · simp [h]
    · simp [h, Ne.symm h]
  have hM0 : ∀ i j, j ∉ Set.range f → M i j = 0 := fun i j hj ↦ by
    rw [hM, of_apply]
    exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ hj ⟨s, h.2⟩
  have hM0' : ∀ i j, i ∉ Set.range e → M i j = 0 := fun i j hi ↦ by
    rw [hM, of_apply]
    exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ hi ⟨s, h.1⟩
  have hXc : ∀ s, occX F *ᵥ Vᵀ (f s) = (r (e s) : ℂ) • Wᵀ (e s) := fun s ↦ by
    ext x
    have h := congrFun₂ hXV x (f s)
    simp only [Matrix.mul_apply, hMs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact h.trans (mul_comm _ _)
  have hXc' : ∀ s, (occX F)ᴴ *ᵥ Wᵀ (e s) = (r (e s) : ℂ) • Vᵀ (f s) := fun s ↦ by
    ext x
    have h := congrFun₂ hXW x (e s)
    simp only [Matrix.mul_apply (M := V), conjTranspose_apply, hMs', apply_ite star, star_zero,
      RCLike.star_def, Complex.conj_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h.trans (mul_comm _ _)
  have hX0 : ∀ j, j ∉ Set.range f → occX F *ᵥ Vᵀ j = 0 := fun j hj ↦ by
    ext x
    have h := congrFun₂ hXV x j
    simp only [Matrix.mul_apply (M := W), hM0 _ j hj, mul_zero, Finset.sum_const_zero] at h
    exact h
  have hX0' : ∀ i, i ∉ Set.range e → (occX F)ᴴ *ᵥ Wᵀ i = 0 := fun i hi ↦ by
    ext x
    have h := congrFun₂ hXW x i
    simp only [Matrix.mul_apply (M := V), conjTranspose_apply, hM0' i _ hi, star_zero, mul_zero,
      Finset.sum_const_zero] at h
    exact h
  -- the operators of the new modes
  have m1 : ∀ i, modeC U (Sum.inl i) F = ∑ x, Wᵀ i x • c (Sum.inl x) F := fun i ↦ by
    simp [modeC, hU, Fintype.sum_sum_type]
  have m2 : ∀ i, modeCdag U (Sum.inl i) F = ∑ x, star (Wᵀ i x) • cdag (Sum.inl x) F := fun i ↦ by
    simp [modeCdag, hU, Fintype.sum_sum_type]
  have m3 : ∀ j, modeC U (Sum.inr j) F = ∑ y, star (Vᵀ j y) • c (Sum.inr y) F := fun j ↦ by
    simp [modeC, hU, Fintype.sum_sum_type]
  have m4 : ∀ j, modeCdag U (Sum.inr j) F = ∑ y, Vᵀ j y • cdag (Sum.inr y) F := fun j ↦ by
    simp [modeCdag, hU, Fintype.sum_sum_type]
  let occ : m ⊕ k → ℝ := Sum.elim a b
  have hocc : ∀ x, 0 ≤ occ x ∧ occ x ≤ 1 := by
    rintro (i | j)
    exacts [ha i, hb j]
  let u : m ⊕ k → ℝ := fun x ↦ Real.sqrt (1 - occ x)
  let v : m ⊕ k → ℝ := fun x ↦ Real.sqrt (occ x)
  have hu2 : ∀ x, u x ^ 2 = 1 - occ x := fun x ↦ Real.sq_sqrt (by linarith [(hocc x).2])
  have hv2 : ∀ x, v x ^ 2 = occ x := fun x ↦ Real.sq_sqrt (hocc x).1
  have huv : ∀ x, 0 ≤ u x ∧ 0 ≤ v x ∧ u x ^ 2 + v x ^ 2 = 1 := fun x ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, by rw [hu2, hv2]; ring⟩
  -- the two annihilators of a pair
  have k1 : ∀ s, (u (Sum.inl (e s)) : ℂ) • modeC U (Sum.inl (e s)) F =
        (v (Sum.inl (e s)) : ℂ) • modeCdag U (Sum.inr (f s)) F ∧
      (u (Sum.inl (e s)) : ℂ) • modeC U (Sum.inr (f s)) F =
        -((v (Sum.inl (e s)) : ℂ) • modeCdag U (Sum.inl (e s)) F) := fun s ↦ by
    have hr : (r (e s) : ℂ) = u (Sum.inl (e s)) * v (Sum.inl (e s)) := by
      rw [← Complex.ofReal_mul, mul_comm]
      exact congrArg _ (Real.sqrt_mul (ha (e s)).1 _)
    have hu : (u (Sum.inl (e s)) : ℂ) ^ 2 = 1 - a (e s) := by
      rw [← Complex.ofReal_pow, hu2]
      push_cast
      rfl
    have hv : (v (Sum.inl (e s)) : ℂ) ^ 2 = a (e s) := by
      rw [← Complex.ofReal_pow, hv2]
      rfl
    set u' : ℂ := (u (Sum.inl (e s)) : ℂ)
    set v' : ℂ := (v (Sum.inl (e s)) : ℂ)
    constructor
    · have h := annihilate_of_kernel hF0 hq (x := u' • Wᵀ (e s)) (y := (-v') • Vᵀ (f s)) (by
          rw [mulVec_smul, mulVec_smul, hAc, hXc, smul_smul, smul_smul, ← add_smul, hr, ← hv]
          convert zero_smul ℂ _
          ring) (by
          rw [mulVec_smul, mulVec_smul, hXc', hBc, ← hef, smul_smul, smul_smul, ← sub_smul,
            ← add_smul, hr]
          convert zero_smul ℂ _
          linear_combination v' * hu)
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at h
      rw [← m1, ← m4, neg_smul] at h
      exact add_neg_eq_zero.mp h
    · have h := annihilate_of_range hF0 hq (x := v' • Wᵀ (e s)) (y := u' • Vᵀ (f s)) (by
          rw [mulVec_smul, mulVec_smul, hAc, hXc, smul_smul, smul_smul, ← add_smul, hr]
          congr 1
          linear_combination v' * hu) (by
          rw [mulVec_smul, mulVec_smul, hXc', hBc, ← hef, smul_smul, smul_smul, ← sub_smul,
            ← add_smul, hr]
          congr 1
          linear_combination u' * hv)
      have su : star u' = u' := Complex.conj_ofReal _
      have sv : star v' = v' := Complex.conj_ofReal _
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', su, sv, mul_smul,
        ← Finset.smul_sum] at h
      rw [← m2, ← m3] at h
      exact eq_neg_of_add_eq_zero_right h
  -- the unmatched modes are empty or filled
  have k2 : ∀ x, matchSwap e f x = x → occ x = 1 → modeCdag U x F = 0 := by
    rintro (i | j) hx h1
    · have hi : i ∉ Set.range e := fun ⟨s, hs⟩ ↦
        ((matchSwap_eq_self_iff he hf _).mp hx).1 ⟨s, congrArg Sum.inl hs⟩
      have h := annihilate_of_range hF0 hq (x := Wᵀ i) (y := 0)
        (by rw [mulVec_zero, add_zero, hAc, show a i = 1 from h1]; simp)
        (by rw [hX0' i hi]; simp)
      rw [m2]
      simpa using h
    · have hj : j ∉ Set.range f := fun ⟨s, hs⟩ ↦
        ((matchSwap_eq_self_iff he hf _).mp hx).2 ⟨s, congrArg Sum.inr hs⟩
      have h := annihilate_of_kernel hF0 hq (x := 0) (y := Vᵀ j)
        (by rw [mulVec_zero, zero_add, hX0 j hj])
        (by rw [hBc, show b j = 1 from h1]; simp)
      rw [m4]
      simpa using h
  have k3 : ∀ x, matchSwap e f x = x → occ x ≠ 1 → modeC U x F = 0 := by
    rintro (i | j) hx h1
    · have hi : i ∉ Set.range e := fun ⟨s, hs⟩ ↦
        ((matchSwap_eq_self_iff he hf _).mp hx).1 ⟨s, congrArg Sum.inl hs⟩
      have h := annihilate_of_kernel hF0 hq (x := Wᵀ i) (y := 0)
        (by rw [mulVec_zero, add_zero, hAc, (ha1 i hi).resolve_right h1]; simp)
        (by rw [hX0' i hi]; simp)
      rw [m1]
      simpa using h
    · have hj : j ∉ Set.range f := fun ⟨s, hs⟩ ↦
        ((matchSwap_eq_self_iff he hf _).mp hx).2 ⟨s, congrArg Sum.inr hs⟩
      have h := annihilate_of_range hF0 hq (x := 0) (y := Vᵀ j)
        (by rw [mulVec_zero, zero_add, hX0 j hj])
        (by rw [hBc, (hb1 j hj).resolve_right h1]; simp)
      rw [m3]
      simpa using h
  refine ⟨Wᴴ, Vᵀ, N, e, f, u, v, occ, hUn, hUp, hUU, he, hf, huv, k1, k2, k3, fun i j hi hj ↦ ?_⟩
  exact hmax i j (fun ⟨s, hs⟩ ↦ ((matchSwap_eq_self_iff he hf _).mp hi).1
    ⟨s, congrArg Sum.inl hs⟩) fun ⟨s, hs⟩ ↦
      ((matchSwap_eq_self_iff he hf _).mp hj).2 ⟨s, congrArg Sum.inr hs⟩

/-- **The BCS form of a Gaussian vector of definite charge.** Let `F` be Gaussian with `G F = q F`.
There are unitary changes `U_n` of the negative and `U_p` of the positive modes, a matching
`e_s ↔ f_s` of new negative with new positive modes, numbers `u, v ≥ 0` with `u² + v² = 1` and a set
`O` of unmatched modes, all negative or all positive, with
`F ∝ ∏_s (u_s + v_s ã†_{e_s} b̃†_{f_s}) ∏_{x ∈ O} c̃†_x |Ω⟩`. The charge of `F` is that of `O`.
Source: arXiv:1507.08837, Statement `lemma:A4`, lines 2065–2069 and 2086–2127. -/
theorem IsGaussian.exists_bcsForm {F : Fock (m ⊕ k)} (hF : IsGaussian F) {q : ℂ}
    (hq : gaussOp m k F = q • F) :
    ∃ (Un : Matrix m m ℂ) (Up : Matrix k k ℂ) (N : ℕ) (e : Fin N → m) (f : Fin N → k)
      (u v : m ⊕ k → ℝ) (O : Finset (m ⊕ k)) (z : ℂ), Un * Unᴴ = 1 ∧ Up * Upᴴ = 1 ∧
      Function.Injective e ∧ Function.Injective f ∧
      (∀ x, 0 ≤ u x ∧ 0 ≤ v x ∧ u x ^ 2 + v x ^ 2 = 1) ∧ (∀ x ∈ O, matchSwap e f x = x) ∧
      ((∀ x ∈ O, x.isLeft) ∨ ∀ x ∈ O, x.isRight) ∧ q = ((∑ x ∈ O, gaussCharge m k x : ℤ) : ℂ) ∧
      z ≠ 0 ∧ F = z • bcsState (fromBlocks Un 0 0 Up) (matchSwap e f) (fun x ↦ (u x : ℂ))
        (fun x ↦ (v x : ℂ)) (Finset.univ.image (Sum.inl ∘ e))
          (filledState (fromBlocks Un 0 0 Up) O) := by
  classical
  obtain ⟨Un, Up, N, e, f, u, v, occ, hUn, hUp, hUU, he, hf, huv, k1, k2, k3, hmax⟩ :=
    exists_modes hF hq
  have hF0 := hF.ne_zero
  have hν := involutive_matchSwap he hf
  let O : Finset (m ⊕ k) := Finset.univ.filter fun x ↦ matchSwap e f x = x ∧ occ x = 1
  have hO : ∀ x ∈ O, matchSwap e f x = x ∧ occ x = 1 := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hSm : ∀ x ∈ Finset.univ.image (Sum.inl ∘ e : Fin N → m ⊕ k), ∃ s, Sum.inl (e s) = x :=
    fun x hx ↦ by simpa using hx
  obtain ⟨z, hz, hFz⟩ := exists_eq_smul_bcsState (α := fun x ↦ (u x : ℂ))
    (β := fun x ↦ (v x : ℂ)) (S := Finset.univ.image (Sum.inl ∘ e)) (O := O) hUU rfl hν
    (fun x hx ↦ by
      obtain ⟨s, rfl⟩ := hSm x hx
      rw [matchSwap_inl he]
      simp)
    (fun x hx ↦ by
      rw [Ne, matchSwap_eq_self_iff he hf, not_and_or, not_not, not_not] at hx
      rcases hx with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (by simp [matchSwap_inr hf]))
    (fun x hx ↦ (hO x hx).1)
    (fun x _ ↦ by
      by_contra h
      push Not at h
      have h1 : u x = 0 := by exact_mod_cast h.1
      have h2 : v x = 0 := by exact_mod_cast h.2
      have h3 := (huv x).2.2
      rw [h1, h2] at h3
      norm_num at h3)
    hF0
    (fun x hx ↦ by
      obtain ⟨s, rfl⟩ := hSm x hx
      rw [matchSwap_inl he]
      exact (k1 s).1)
    (fun x hx ↦ by
      obtain ⟨s, rfl⟩ := hSm x hx
      rw [matchSwap_inl he]
      exact (k1 s).2)
    (fun x hx ↦ k2 x (hO x hx).1 (hO x hx).2)
    (fun x hx hxO ↦ k3 x hx fun h ↦ hxO (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, h⟩))
  refine ⟨Un, Up, N, e, f, u, v, O, z, hUn, hUp, he, hf, huv, fun x hx ↦ (hO x hx).1, ?_, ?_, hz,
    hFz⟩
  · by_contra h
    push Not at h
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := h
    rcases x with i | j
    · simp at hx'
    rcases y with i | j'
    · exact hmax i j (hO _ hy).1 (hO _ hx).1 ((hO _ hy).2.trans (hO _ hx).2.symm)
    · simp at hy'
  · have h := gaussOp_bcsForm Un Up (e := e) (f := f) he (fun x ↦ (u x : ℂ)) (fun x ↦ (v x : ℂ))
      (S := Finset.univ.image (Sum.inl ∘ e)) (fun x hx ↦ by simpa using hx) O
    have h' : gaussOp m k F = ((∑ x ∈ O, gaussCharge m k x : ℤ) : ℂ) • F := by
      rw [hFz, map_smul, h, smul_comm]
    exact smul_left_injective ℂ hF0 (hq.symm.trans h')

/-- **The BCS form of a gauge-invariant Gaussian vector**: for `G F = 0` there are no filled modes
besides the pairs, `F ∝ ∏_s (u_s + v_s ã†_{e_s} b̃†_{f_s}) |Ω⟩`. Source: arXiv:1507.08837,
lines 2065–2069 and 2157–2160. -/
theorem IsGaussian.exists_bcsForm_zero {F : Fock (m ⊕ k)} (hF : IsGaussian F)
    (hq : gaussOp m k F = 0) :
    ∃ (Un : Matrix m m ℂ) (Up : Matrix k k ℂ) (N : ℕ) (e : Fin N → m) (f : Fin N → k)
      (u v : m ⊕ k → ℝ) (z : ℂ), Un * Unᴴ = 1 ∧ Up * Upᴴ = 1 ∧
      Function.Injective e ∧ Function.Injective f ∧
      (∀ x, 0 ≤ u x ∧ 0 ≤ v x ∧ u x ^ 2 + v x ^ 2 = 1) ∧
      z ≠ 0 ∧ F = z • bcsState (fromBlocks Un 0 0 Up) (matchSwap e f) (fun x ↦ (u x : ℂ))
        (fun x ↦ (v x : ℂ)) (Finset.univ.image (Sum.inl ∘ e)) 1 := by
  obtain ⟨Un, Up, N, e, f, u, v, O, z, h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ :=
    hF.exists_bcsForm (q := 0) (by rw [hq, zero_smul])
  have h0 : ∑ x ∈ O, gaussCharge m k x = 0 := by exact_mod_cast h8.symm
  have hO : O = ∅ := by
    by_contra hne
    obtain ⟨y, hy⟩ := Finset.ne_empty_iff_nonempty.mp hne
    rcases h7 with h | h
    · have h' : ∑ x ∈ O, gaussCharge m k x = ∑ x ∈ O, (-1 : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rcases x with i | j
          · rfl
          · simpa using h _ hx
      rw [h', Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_eq_zero, Nat.cast_eq_zero,
        Finset.card_eq_zero] at h0
      exact hne h0
    · have h' : ∑ x ∈ O, gaussCharge m k x = ∑ x ∈ O, (1 : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rcases x with i | j
          · simpa using h _ hx
          · rfl
      rw [h', Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero,
        Finset.card_eq_zero] at h0
      exact hne h0
  rw [hO, filledState_empty] at h10
  exact ⟨Un, Up, N, e, f, u, v, z, h1, h2, h3, h4, h5, h9, h10⟩

/-- Creation operators of positive modes act on a pairing state independently. -/
private theorem sum_smul_cdag_pairingState_eq_zero {T : Matrix m k ℂ} {w : k → ℂ}
    (h : ∑ j, w j • cdag (Sum.inr j) (pairingState T) = 0) : w = 0 := by
  ext j
  have h1 : ∀ j', fockInner (m ⊕ k) (cdag (Sum.inr j) 1) (cdag (Sum.inr j') (pairingState T)) =
      if j = j' then 1 else 0 := fun j' ↦ by
    rw [fockInner_cdag_left, ← mul_apply_eq_comp, eq_sub_of_add_eq (c_cdag _ _),
      LinearMap.sub_apply, map_sub, mul_apply_eq_comp, fockInner_one_cdag, sub_zero]
    by_cases hj : j = j'
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left rfl, one_apply_eq_self, pairingState_eq_gaussianState,
        fockInner_one_gaussianState]
    · rw [ite_eq_right (by simpa using hj), ite_eq_right hj, LinearMap.zero_apply, map_zero]
  have h2 := congrArg (fockInner (m ⊕ k) (cdag (Sum.inr j) 1)) h
  simpa [map_sum, h1] using h2

/-- **The BCS form of a pairing state is the singular value decomposition of its matrix**: for every
`T` there are unitary `U_n`, `U_p`, a matching `e_s ↔ f_s` and `λ ≥ 0` with
`T = U_nᵀ Λ U_p`, `Λ_{e_s f_s} = λ_s`, and
`exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩ = 𝒩^{1/2} ∏_s (u_s + v_s ã†_{e_s} b̃†_{f_s}) |Ω⟩` with
`u_s = (1 + λ_s²)^{-1/2}`, `v_s = λ_s (1 + λ_s²)^{-1/2}` and `𝒩 = ∏_s (1 + λ_s²)`. Source:
arXiv:1507.08837, Statement `lemma:A4`, lines 2086–2130. -/
theorem exists_pairingState_bcsForm (T : Matrix m k ℂ) :
    ∃ (Un : Matrix m m ℂ) (Up : Matrix k k ℂ) (N : ℕ) (e : Fin N → m) (f : Fin N → k)
      (lam : m → ℝ), Un * Unᴴ = 1 ∧ Up * Upᴴ = 1 ∧ Function.Injective e ∧ Function.Injective f ∧
      (∀ i, 0 ≤ lam i) ∧
      T = Unᵀ * Matrix.of (fun i j ↦ ∑ s, if e s = i ∧ f s = j then (lam i : ℂ) else 0) * Up ∧
      pairingState T = ((∏ s, Real.sqrt (1 + lam (e s) ^ 2) : ℝ) : ℂ) •
        bcsState (fromBlocks Un 0 0 Up) (matchSwap e f)
          (Sum.elim (fun i ↦ ((1 / Real.sqrt (1 + lam i ^ 2) : ℝ) : ℂ)) 0)
          (Sum.elim (fun i ↦ ((lam i / Real.sqrt (1 + lam i ^ 2) : ℝ) : ℂ)) 0)
          (Finset.univ.image (Sum.inl ∘ e)) 1 := by
  have hG : IsGaussian (pairingState T) := isGaussian_pairingState T
  have hq : gaussOp m k (pairingState T) = 0 := by
    have h := (chargeOp_gaussianState_eq_smul_iff (fun i ↦ (gaussCharge m k i : ℂ))
      (fromBlocks 0 T 0 0) 0).mpr ⟨rfl, by
        rintro (i | i) (j | j) hij <;> simp [gaussCharge] at hij ⊢⟩
    rw [gaussOp, pairingState_eq_gaussianState, h, zero_smul]
  obtain ⟨Un, Up, N, e, f, u, v, z, hUn, hUp, he, hf, huv, hz, hF⟩ := hG.exists_bcsForm_zero hq
  set S : Finset (m ⊕ k) := Finset.univ.image (Sum.inl ∘ e) with hS
  have hinj : Function.Injective (Sum.inl ∘ e : Fin N → m ⊕ k) := Sum.inl_injective.comp he
  have hSe : ∀ s, Sum.inl (e s) ∈ S := fun s ↦ by simp [hS]
  set U : Matrix (m ⊕ k) (m ⊕ k) ℂ := fromBlocks Un 0 0 Up with hU
  have hUU : U * Uᴴ = 1 := by
    rw [hU, fromBlocks_conjTranspose, fromBlocks_multiply, hUn, hUp]
    simp
  have hν := involutive_matchSwap he hf
  have hSν : ∀ x ∈ S, matchSwap e f x ∉ S := fun x hx ↦ by
    obtain ⟨s, rfl⟩ : ∃ s, Sum.inl (e s) = x := by simpa [hS] using hx
    rw [matchSwap_inl he]
    simp [hS]
  have hx0 : ∀ x, x ∈ S ∨ matchSwap e f x ∈ S → modeC U x (1 : Fock (m ⊕ k)) = 0 :=
    fun x _ ↦ modeC_one U x
  -- the vacuum amplitude
  have hvac : (1 : ℂ) = z * ∏ s, (u (Sum.inl (e s)) : ℂ) := by
    have h : fockInner (m ⊕ k) 1 (pairingState T) = 1 := by
      rw [pairingState_eq_gaussianState, fockInner_one_gaussianState]
    rw [hF, map_smul, fockInner_one_bcsState, smul_eq_mul, hS,
      Finset.prod_image fun a _ b _ h ↦ hinj h] at h
    simpa [fockInner_one_one] using h.symm
  have hu0 : ∀ s, u (Sum.inl (e s)) ≠ 0 := fun s hs ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hs, Complex.ofReal_zero]), mul_zero]
      at hvac
    exact one_ne_zero hvac
  -- the matrix `T` in the new modes
  have hca : ∀ x, c (Sum.inl x) (pairingState T) = ∑ j, T x j • cdag (Sum.inr j) (pairingState T) :=
    fun x ↦ by
      rw [pairingState_eq_gaussianState, c_gaussianState, Fintype.sum_sum_type]
      simp [fromBlocks_transpose]
  have hmC : ∀ i, modeC U (Sum.inl i) (pairingState T) =
      ∑ j, (Un.map star * T) i j • cdag (Sum.inr j) (pairingState T) := fun i ↦ by
    have h : modeC U (Sum.inl i) (pairingState T) =
        ∑ x, star (Un i x) • c (Sum.inl x) (pairingState T) := by
      simp [modeC, hU, Fintype.sum_sum_type]
    rw [h]
    simp only [hca, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, map_apply]
    exact Finset.sum_comm
  have hmCd : ∀ j, modeCdag U (Sum.inr j) (pairingState T) =
      ∑ j', Up j j' • cdag (Sum.inr j') (pairingState T) := fun j ↦ by
    simp [modeCdag, hU, Fintype.sum_sum_type]
  let lam : m → ℝ := fun i ↦ v (Sum.inl i) / u (Sum.inl i)
  have hrow : ∀ s j, (Un.map star * T) (e s) j = (lam (e s) : ℂ) * Up (f s) j := fun s j ↦ by
    have h := smul_modeC_bcsState (α := fun x ↦ (u x : ℂ)) (β := fun x ↦ (v x : ℂ)) hUU hν hSν hx0
      (hSe s)
    have h1 : (u (Sum.inl (e s)) : ℂ) • modeC U (Sum.inl (e s)) (pairingState T) =
        (v (Sum.inl (e s)) : ℂ) • modeCdag U (Sum.inr (f s)) (pairingState T) := by
      rw [hF, map_smul, map_smul, smul_comm, h, smul_comm, matchSwap_inl he]
    rw [hmC, hmCd, Finset.smul_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    simp only [smul_smul, ← sub_smul] at h1
    have h2 := congrFun (sum_smul_cdag_pairingState_eq_zero h1) j
    have h3 : (u (Sum.inl (e s)) : ℂ) ≠ 0 := by exact_mod_cast hu0 s
    simp only [Pi.zero_apply, sub_eq_zero] at h2
    simp only [lam, Complex.ofReal_div]
    rw [div_mul_eq_mul_div, eq_div_iff h3, ← h2, mul_comm]
  have hrow0 : ∀ i j, i ∉ Set.range e → (Un.map star * T) i j = 0 := fun i j hi ↦ by
    have h1 : modeC U (Sum.inl i) (pairingState T) = 0 := by
      rw [hF, map_smul, apply_bcsState, modeC_one, bcsState, map_zero, smul_zero]
      intro x hx
      obtain ⟨s, rfl⟩ : ∃ s, Sum.inl (e s) = x := by simpa [hS] using hx
      refine commute_modeC hUU (fun h ↦ hi ⟨s, (Sum.inl_injective h).symm⟩) ?_
      rw [matchSwap_inl he]
      simp
    rw [hmC] at h1
    exact congrFun (sum_smul_cdag_pairingState_eq_zero h1) j
  have hUT : Un.map star * T = Matrix.of (fun i j ↦
      ∑ s, if e s = i ∧ f s = j then (lam i : ℂ) else 0) * Up := by
    ext i j
    by_cases hi : i ∈ Set.range e
    · obtain ⟨s, rfl⟩ := hi
      rw [hrow, Matrix.mul_apply, Finset.sum_eq_single (f s)]
      · rw [of_apply, Finset.sum_eq_single s, ite_eq_left ⟨rfl, rfl⟩]
        · exact fun t _ ht ↦ ite_eq_right fun h ↦ ht (he h.1)
        · simp
      · intro x _ hx
        rw [of_apply, Finset.sum_eq_zero, zero_mul]
        exact fun t _ ↦ ite_eq_right fun h ↦ hx (by rw [← h.2, he h.1])
      · simp
    · rw [hrow0 i j hi, Matrix.mul_apply, Finset.sum_eq_zero]
      intro x _
      rw [of_apply, Finset.sum_eq_zero, zero_mul]
      exact fun t _ ↦ ite_eq_right fun h ↦ hi ⟨t, h.1⟩
  have hUn' : Unᵀ * Un.map star = 1 := by
    have h : Unᵀ * Un.map star = (Unᴴ * Un)ᵀ := by
      rw [transpose_mul]
      rfl
    rw [h, mul_eq_one_comm.mp hUn, transpose_one]
  -- the normalization
  have hsq : ∀ s, Real.sqrt (1 + lam (e s) ^ 2) = 1 / u (Sum.inl (e s)) := fun s ↦ by
    have h1 : 0 < u (Sum.inl (e s)) := lt_of_le_of_ne (huv _).1 (hu0 s).symm
    have h2 : 1 + lam (e s) ^ 2 = (1 / u (Sum.inl (e s))) ^ 2 := by
      simp only [lam]
      field_simp
      linarith [(huv (Sum.inl (e s))).2.2]
    rw [h2, Real.sqrt_sq (by positivity)]
  refine ⟨Un, Up, N, e, f, lam, hUn, hUp, he, hf, fun i ↦ div_nonneg (huv _).2.1 (huv _).1, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← hUT, ← Matrix.mul_assoc, hUn', Matrix.one_mul]
  · have hz' : ((∏ s, Real.sqrt (1 + lam (e s) ^ 2) : ℝ) : ℂ) = z := by
      have h : ∏ s, (u (Sum.inl (e s)) : ℂ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ ↦ by exact_mod_cast hu0 s
      rw [eq_div_of_mul_eq h hvac.symm]
      simp only [hsq, one_div, Complex.ofReal_prod, Complex.ofReal_inv, Finset.prod_inv_distrib]
    rw [hz']
    conv_lhs => rw [hF]
    congr 1
    refine bcsState_congr (fun x hx ↦ ?_) 1
    obtain ⟨s, rfl⟩ : ∃ s, Sum.inl (e s) = x := by simpa [hS] using hx
    constructor
    · simp only [Sum.elim_inl, hsq, one_div_one_div]
    · simp only [Sum.elim_inl, hsq, lam]
      rw [div_div_eq_mul_div, mul_div_assoc, div_one, div_mul_cancel₀ _ (hu0 s)]

end FermionFock

end LGT
