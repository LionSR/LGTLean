/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxPotential
import LGTLean.Reduction.TrialGroundState

/-!
# The gap of a constrained chain

Let a chain of sites `0, …, L` be subject to a condition on every digit and to an equality
`x_l = y_{l+1}` of labels on every link, as Gauss' law in a one-dimensional gauge theory. Let the
Hamiltonian `H = Σ_v ε_v + Σ_l b_l` have a unique ground state with a gap `Δ` **among the
configurations that satisfy the constraints**. Then the same state is the unique ground state, with
the same gap, of a Hamiltonian on all configurations of the chain,

`Σ_v a_v + Σ_l (P_l b_l P_l + Δ (1 - P_l))`,

with real functions `a_v` of the digits and the projections `P_l` on the constraints of the links
(`LGT.FluxPotential.exists_isGapped_of_constraints`). Its terms on the links act on two neighbouring
sites and have norm at most `‖b_l‖ + Δ` (`LGT.FluxPotential.norm_constrainedTerm_le`). Theorems on
gapped chains without constraints, such as the area law, thus apply to gauge theories with a gap
among the gauge-invariant states only.

The functions `a_v` contain the flux potentials of `LGT.FluxPotential.exists_potentials`, which
raise the energy of all states to the ground state energy, and a constant for the violation of the
conditions on the digits. The terms `Δ (1 - P_l)` then give the gap.

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.FluxPotential.constrain` — the term `P_l b_l P_l`.
* `LGT.FluxPotential.constrainedTerm` — the term `P_l b_l P_l + W (1 - P_l)`.

## Main results

* `LGT.FluxPotential.exists_isGapped_of_constraints` — **a gap among the configurations that satisfy
  the constraints gives a gap on the chain**.
-/

open Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FluxPotential

section Form

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem re_inner_toEuclideanLin (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (⟪v, toEuclideanLin M v⟫_ℂ).re = form M v := by
  rw [PiLp.inner_apply, form]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [RCLike.inner_apply, toLpLin_apply]
  change (M *ᵥ v.ofLp) i * conj (v i) = _
  rw [mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The form of a gapped Hamiltonian** with a unique ground state `Φ`:
`⟨u, M u⟩ ≥ E ‖u‖² + Δ (‖u‖² - |⟨Φ, u⟩|²)`. -/
theorem le_form_of_isGapped {M : Matrix n n ℂ} (hM : M.IsHermitian) {E Δ : ℝ} (hΔ : 0 < Δ)
    {Φ : EuclideanSpace ℂ n} (hΦ : ‖Φ‖ = 1) (hgap : IsGapped M E Δ)
    (hspan : groundSpace M E = Submodule.span ℂ {Φ}) (u : EuclideanSpace ℂ n) :
    E * ‖u‖ ^ 2 + Δ * (‖u‖ ^ 2 - ‖⟪Φ, u⟫_ℂ‖ ^ 2) ≤ form M u := by
  have h1 := ((isGapped_and_groundSpace_eq_span_iff hΔ Φ).2 ⟨hM, hΦ, hgap, hspan⟩).2.2
  have h2 := (isPositive_toEuclideanLin_iff.2 h1).re_inner_nonneg_right u
  have h3 : toEuclideanLin (vecMulVec (fun x ↦ Φ x) (star fun x ↦ Φ x)) u = ⟪Φ, u⟫_ℂ • Φ := by
    ext i
    rw [toLpLin_apply]
    change (vecMulVec (fun x ↦ Φ x) (star fun x ↦ Φ x) *ᵥ u.ofLp) i = ⟪Φ, u⟫_ℂ * Φ i
    rw [vecMulVec_mulVec, PiLp.inner_apply]
    simp [dotProduct, RCLike.inner_apply, mul_comm]
  rw [map_sub, map_sub, map_smul, map_smul, map_sub, toLpLin_one, LinearMap.sub_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, h3, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_sub_right, inner_smul_right, RCLike.re_to_complex, Complex.sub_re, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, re_inner_toEuclideanLin] at h2
  have h4 : (⟪Φ, u⟫_ℂ * ⟪u, Φ⟫_ℂ).re = ‖⟪Φ, u⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm u Φ, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h5 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_num [← Complex.ofReal_pow]
  rw [h4, h5] at h2
  linarith

omit [DecidableEq n] in
/-- The form of a matrix at a function supported on the range of an embedding. -/
theorem form_eq_of_injective {m : Type*} [Fintype m] {e : m → n} (he : Function.Injective e)
    (M : Matrix n n ℂ) {ψ : n → ℂ} (hψ : ∀ i ∉ Set.range e, ψ i = 0) :
    form M ψ = form (M.submatrix e e) fun i ↦ ψ (e i) := by
  refine congrArg Complex.re (Fintype.sum_of_injective e he _ _ (fun i hi ↦ ?_) fun i ↦ ?_).symm
  · simp [hψ i hi]
  · refine Fintype.sum_of_injective e he _ _ (fun j hj ↦ ?_) fun j ↦ rfl
    simp [hψ j hj]

omit [DecidableEq n] in
theorem sum_norm_sq_eq_of_injective {m : Type*} [Fintype m] {e : m → n} (he : Function.Injective e)
    {ψ : n → ℂ} (hψ : ∀ i ∉ Set.range e, ψ i = 0) :
    ∑ i, ‖ψ i‖ ^ 2 = ∑ i, ‖ψ (e i)‖ ^ 2 :=
  (Fintype.sum_of_injective e he _ _ (fun i hi ↦ by simp [hψ i hi]) fun _ ↦ rfl).symm

end Form

/-! ### The penalized Hamiltonian of a chain -/

section Chain

variable {L : ℕ} {D Y : Type*} [Fintype D] [DecidableEq D] [DecidableEq Y]

/-- The part `P b P` of a term `b` between configurations that satisfy the constraint of the link
`l`. -/
def constrain (x y : Fin (L + 1) → D → Y) (l : Fin L)
    (b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ) :
    Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
  Matrix.of fun c c' ↦ if Matched x y l c ∧ Matched x y l c' then b c c' else 0

/-- **The term of a constrained link**: the term `b` between configurations that satisfy the
constraint of the link `l`, plus the energy `W` if the constraint is violated,
`P b P + W (1 - P)`. -/
def constrainedTerm (x y : Fin (L + 1) → D → Y) (l : Fin L) (W : ℝ)
    (b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ) :
    Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
  constrain x y l b + diagonal fun c ↦ ((if Matched x y l c then 0 else W : ℝ) : ℂ)

variable {x y : Fin (L + 1) → D → Y} {l : Fin L} {W : ℝ}
  {b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ}

omit [Fintype D] [DecidableEq D] in
theorem constrain_apply (c c' : Fin (L + 1) → D) : constrain x y l b c c' =
    if Matched x y l c ∧ Matched x y l c' then b c c' else 0 :=
  rfl

omit [Fintype D] [DecidableEq D] in
theorem constrain_ne_zero {c c' : Fin (L + 1) → D} (h : constrain x y l b c c' ≠ 0) :
    Matched x y l c ∧ Matched x y l c' ∧ b c c' ≠ 0 := by
  rw [constrain_apply] at h
  by_cases h1 : Matched x y l c ∧ Matched x y l c'
  · rw [ite_eq_left h1] at h
    exact ⟨h1.1, h1.2, h⟩
  · exact absurd (ite_eq_right h1) h

omit [Fintype D] in
theorem isHermitian_constrainedTerm (hb : b.IsHermitian) :
    (constrainedTerm x y l W b).IsHermitian := by
  refine IsHermitian.add (IsHermitian.ext fun c c' ↦ ?_)
    (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
  rw [constrain_apply, constrain_apply]
  by_cases h : Matched x y l c ∧ Matched x y l c'
  · rw [ite_eq_left h, ite_eq_left h.symm, hb.apply]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm, star_zero]

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
private theorem matched_congr {c c' : Fin (L + 1) → D}
    (h : ∀ v ∈ ({l.castSucc, l.succ} : Finset (Fin (L + 1))), c v = c' v) :
    Matched x y l c ↔ Matched x y l c' := by
  rw [Matched, Matched, h l.castSucc (by simp), h l.succ (by simp)]

omit [Fintype D] [DecidableEq D] in
theorem isSupportedOn_constrain (hb : IsSupportedOn (X := fun _ ↦ D) b {l.castSucc, l.succ}) :
    IsSupportedOn (X := fun _ ↦ D) (constrain x y l b) {l.castSucc, l.succ} := by
  refine ⟨fun c c' h ↦ ?_, fun c d c' d' h1 h2 h3 h4 ↦ ?_⟩
  · rw [constrain_apply, hb.1 c c' h, ite_self]
  · rw [constrain_apply, constrain_apply, hb.2 c d c' d' h1 h2 h3 h4]
    exact if_congr (and_congr (matched_congr h1) (matched_congr h2)) rfl rfl

omit [Fintype D] in
theorem isSupportedOn_constrainedTerm [Finite D]
    (hb : IsSupportedOn (X := fun _ ↦ D) b {l.castSucc, l.succ}) :
    IsSupportedOn (X := fun _ ↦ D) (constrainedTerm x y l W b) {l.castSucc, l.succ} := by
  have := Fintype.ofFinite D
  exact (supportedOperators (fun _ : Fin (L + 1) ↦ D) {l.castSucc, l.succ}).add_mem
    (isSupportedOn_constrain hb) (diagonal_mem_supportedOperators (X := fun _ ↦ D) fun c c' h ↦ by
      rw [if_congr (matched_congr h) rfl rfl])

/-- The norm of the term of a constrained link. -/
theorem norm_constrainedTerm_le (hW : 0 ≤ W) : ‖constrainedTerm x y l W b‖ ≤ ‖b‖ + W := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · set P : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
      diagonal fun c ↦ if Matched x y l c then 1 else 0 with hP
    have h1 : constrain x y l b = P * b * P := by
      ext c c'
      rw [hP, mul_diagonal, diagonal_mul, constrain_apply]
      by_cases h : Matched x y l c <;> by_cases h' : Matched x y l c' <;> simp [h, h']
    have h2 : ‖P‖ ≤ 1 := by
      rw [hP, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c ↦ ?_
      split_ifs <;> simp
    rw [h1]
    calc ‖P * b * P‖ ≤ ‖P‖ * ‖b‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖b‖ * 1 := by gcongr
      _ = ‖b‖ := by ring
  · rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hW).2 fun c ↦ ?_
    split_ifs
    · simpa using hW
    · rw [Complex.norm_real, Real.norm_of_nonneg hW]

/-- **A gapped ground state of a constrained chain is the gapped ground state of a chain without
constraints.** The configurations of an open chain of `L + 1` sites are constrained by a condition
`G_v` on every digit and by the equality `x_l = y_{l+1}` of labels on every link. Let
`H = Σ_v ε_v + Σ_l b_l` with real functions `ε_v` of the digits and Hermitian terms `b_l` on the
links, which between configurations that satisfy the constraint of the link change its label, and
keep the labels of the neighbouring links and the conditions `G_v`. Let the matrix of `H` between
the configurations that satisfy all constraints have the unique ground state `Φ`, of energy `E` and
with a gap `Δ`. Then there are real functions `a_v` of the digits such that `Φ` is also the unique
ground state, of energy `E` and with the same gap, of

`Σ_v a_v + Σ_l (P_l b_l P_l + Δ (1 - P_l))`

on all configurations, `P_l` the projection on the constraint of the link. The norm of the terms on
the links is at most `‖b_l‖ + Δ`, whatever the energy of the configurations that violate the
constraints: that energy is raised by the flux potentials
`LGT.FluxPotential.exists_potentials`, which are terms on the sites. -/
theorem exists_isGapped_of_constraints {G : Fin (L + 1) → D → Prop}
    (ε : Fin (L + 1) → D → ℝ) {b : Fin L → Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ}
    (hbH : ∀ l, (b l).IsHermitian)
    (hbS : ∀ l, IsSupportedOn (X := fun _ ↦ D) (b l) {l.castSucc, l.succ})
    (hb : ∀ l c c', Matched x y l c → Matched x y l c' → b l c c' ≠ 0 →
      y l.castSucc (c l.castSucc) = y l.castSucc (c' l.castSucc) ∧
        x l.succ (c l.succ) = x l.succ (c' l.succ) ∧
          x l.castSucc (c l.castSucc) ≠ x l.castSucc (c' l.castSucc))
    (hG : ∀ l c c', Matched x y l c → Matched x y l c' → b l c c' ≠ 0 →
      ((∀ v, G v (c v)) ↔ ∀ v, G v (c' v)))
    {I : Type*} [Fintype I] [DecidableEq I] {e : I → Fin (L + 1) → D} (he : Function.Injective e)
    (heC : ∀ c, c ∈ Set.range e ↔ (∀ v, G v (c v)) ∧ ∀ l, Matched x y l c)
    {M : Matrix I I ℂ} (hM : ∀ i j, M i j =
      (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε v (c v) : ℝ) : ℂ)) + ∑ l, b l) (e i) (e j))
    {E Δ : ℝ} (hΔ : 0 < Δ) {Φ : EuclideanSpace ℂ I} (hΦ : ‖Φ‖ = 1) (hgap : IsGapped M E Δ)
    (hspan : groundSpace M E = Submodule.span ℂ {Φ}) {Ω : EuclideanSpace ℂ (Fin (L + 1) → D)}
    (hΩ : ∀ i, Ω (e i) = Φ i) (hΩ0 : ∀ c ∉ Set.range e, Ω c = 0) :
    ∃ a : Fin (L + 1) → D → ℝ,
      IsGapped (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, a v (c v) : ℝ) : ℂ)) +
        ∑ l, constrainedTerm x y l Δ (b l)) E Δ ∧
      groundSpace (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, a v (c v) : ℝ) : ℂ)) +
        ∑ l, constrainedTerm x y l Δ (b l)) E = Submodule.span ℂ {Ω} := by
  classical
  -- the terms between configurations that satisfy the constraints
  set b' : Fin L → Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
    fun l ↦ constrain x y l (b l) with hb'
  have hb'm {l c c'} (h : b' l c c' ≠ 0) :
      Matched x y l c ∧ Matched x y l c' ∧ b l c c' ≠ 0 := constrain_ne_zero h
  have hlink (l : Fin L) : IsLinkTerm x y l (b' l) :=
    { supported := isSupportedOn_constrain (hbS l)
      matched := fun c c' h ↦ ⟨(hb'm h).1, (hb'm h).2.1⟩
      left := fun c c' h ↦ (hb l c c' (hb'm h).1 (hb'm h).2.1 (hb'm h).2.2).1
      right := fun c c' h ↦ (hb l c c' (hb'm h).1 (hb'm h).2.1 (hb'm h).2.2).2.1
      ne := fun c c' h ↦ (hb l c c' (hb'm h).1 (hb'm h).2.1 (hb'm h).2.2).2.2 }
  have hentry {d : (Fin (L + 1) → D) → ℂ} {c c' : Fin (L + 1) → D}
      (hcc : (diagonal d + ∑ l, b' l) c c' ≠ 0) : c = c' ∨ ∃ l, b' l c c' ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hcc ?_
    rw [Matrix.add_apply, diagonal_apply_ne _ hne.1, zero_add, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun l _ ↦ hne.2 l
  have hgood {d : (Fin (L + 1) → D) → ℂ} (c c' : Fin (L + 1) → D)
      (hcc : (diagonal d + ∑ l, b' l) c c' ≠ 0) : (∀ v, G v (c v)) ↔ ∀ v, G v (c' v) := by
    rcases hentry hcc with rfl | ⟨l, hl⟩
    · rfl
    · exact hG l c c' (hb'm hl).1 (hb'm hl).2.1 (hb'm hl).2.2
  have hmatched {d : (Fin (L + 1) → D) → ℂ} (c c' : Fin (L + 1) → D)
      (hcc : (diagonal d + ∑ l, b' l) c c' ≠ 0) :
      (∀ l', Matched x y l' c) ↔ ∀ l', Matched x y l' c' := by
    rcases hentry hcc with rfl | ⟨l, hl⟩
    · rfl
    · exact forall_congr' fun l' ↦ (hlink l).matched_iff hl l'
  -- the matrix between the configurations that satisfy the constraints
  have hΦM : M.IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    have h1 : (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε v (c v) : ℝ) : ℂ)) +
        ∑ l, b l).IsHermitian :=
      (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)).add
        (isSelfAdjoint_sum _ fun l _ ↦ hbH l)
    rw [hM, hM, h1.apply]
  have hMdiag {d : (Fin (L + 1) → D) → ℝ} (hd : ∀ i, d (e i) = ∑ v, ε v (e i v)) :
      (diagonal (fun c : Fin (L + 1) → D ↦ ((d c : ℝ) : ℂ)) + ∑ l, b' l).submatrix e e = M := by
    ext i j
    rw [submatrix_apply, hM, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.sum_apply, diagonal_apply, diagonal_apply, hd]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact ite_eq_left ⟨((heC _).1 ⟨i, rfl⟩).2 l, ((heC _).1 ⟨j, rfl⟩).2 l⟩
  -- the energy of a function on the configurations that satisfy the constraints
  have hCform {d : (Fin (L + 1) → D) → ℝ} (hd : ∀ i, d (e i) = ∑ v, ε v (e i v))
      {χ : (Fin (L + 1) → D) → ℂ} (hχ : ∀ c ∉ Set.range e, χ c = 0) :
      (E + Δ) * ∑ c, ‖χ c‖ ^ 2 - Δ * ‖∑ c, conj (Ω c) * χ c‖ ^ 2 ≤
        form (diagonal (fun c ↦ ((d c : ℝ) : ℂ)) + ∑ l, b' l) χ := by
    rw [form_eq_of_injective he _ hχ, hMdiag hd, sum_norm_sq_eq_of_injective he hχ]
    have h1 := le_form_of_isGapped hΦM hΔ hΦ hgap hspan (WithLp.toLp 2 fun i ↦ χ (e i))
    have h2 : ⟪Φ, WithLp.toLp 2 fun i ↦ χ (e i)⟫_ℂ = ∑ c, conj (Ω c) * χ c := by
      rw [PiLp.inner_apply]
      refine Fintype.sum_of_injective e he _ _ (fun c hc ↦ by rw [hχ c hc, mul_zero]) fun i ↦ ?_
      rw [RCLike.inner_apply, hΩ, mul_comm]
    rw [h2, EuclideanSpace.norm_sq_eq] at h1
    change _ ≤ form M fun i ↦ χ (e i) at h1
    refine le_trans (le_of_eq ?_) h1
    ring
  have hΩsum : ∑ c, ‖Ω c‖ ^ 2 = 1 := by
    rw [sum_norm_sq_eq_of_injective he hΩ0]
    simp only [hΩ]
    rw [← EuclideanSpace.norm_sq_eq, hΦ, one_pow]
  have hΩn : ‖Ω‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq, hΩsum, one_pow]
  have hCS (χ : (Fin (L + 1) → D) → ℂ) : ‖∑ c, conj (Ω c) * χ c‖ ^ 2 ≤ ∑ c, ‖χ c‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) Ω (WithLp.toLp 2 χ)
    rw [hΩn, one_mul, PiLp.inner_apply] at h1
    have h2 : ∑ c, conj (Ω c) * χ c = ∑ c, ⟪Ω c, (WithLp.toLp 2 χ) c⟫_ℂ :=
      Finset.sum_congr rfl fun c _ ↦ by rw [RCLike.inner_apply, mul_comm]
    rw [h2]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq]
  -- a large energy for the digits that violate a condition
  obtain ⟨N, hN0, hN⟩ := exists_neg_mul_le_form
    (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε v (c v) : ℝ) : ℂ)) + ∑ l, b' l)
  set K : ℝ := |E| + Δ + N with hK
  have hK0 : 0 ≤ K := by positivity
  set ε' : Fin (L + 1) → D → ℝ := fun v p ↦ ε v p + if G v p then 0 else K with hε'
  have hε'e (i : I) : ∑ v, ε' v (e i v) = ∑ v, ε v (e i v) :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [hε']
      simp only
      rw [ite_eq_left (((heC _).1 ⟨i, rfl⟩).1 v), add_zero]
  have hbad {χ : (Fin (L + 1) → D) → ℂ} (hχ : ∀ c, χ c ≠ 0 → ¬∀ v, G v (c v)) :
      (E + Δ) * ∑ c, ‖χ c‖ ^ 2 ≤
        form (diagonal (fun c ↦ ((∑ v, ε' v (c v) : ℝ) : ℂ)) + ∑ l, b' l) χ := by
    have h1 : diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε' v (c v) : ℝ) : ℂ)) + ∑ l, b' l =
        (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε v (c v) : ℝ) : ℂ)) + ∑ l, b' l) +
          diagonal fun c ↦ ((∑ v, (if G v (c v) then 0 else K) : ℝ) : ℂ) := by
      rw [add_right_comm, diagonal_add]
      refine congrArg (· + ∑ l, b' l) (congrArg diagonal (funext fun c ↦ ?_))
      rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
    have h2 : K * ∑ c, ‖χ c‖ ^ 2 ≤ ∑ c, (∑ v, (if G v (c v) then 0 else K)) * ‖χ c‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hc : χ c = 0
      · simp [hc]
      · obtain ⟨v, hv⟩ := not_forall.1 (hχ c hc)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine le_trans (le_of_eq (ite_eq_right hv).symm) (Finset.single_le_sum
          (f := fun v ↦ if G v (c v) then (0 : ℝ) else K) (fun v _ ↦ ?_) (Finset.mem_univ v))
        split_ifs
        exacts [le_rfl, hK0]
    rw [h1, form_add, form_diagonal]
    have h3 : 0 ≤ ∑ c, ‖χ c‖ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self E) h3
    have h5 := hN χ
    rw [hK] at h2
    linarith
  -- the parts of a function on the configurations with all conditions on the digits
  have hsplit {χ : (Fin (L + 1) → D) → ℂ} (hχ : ∀ c, χ c ≠ 0 → ∀ l, Matched x y l c) :
      (E + Δ) * ∑ c, ‖χ c‖ ^ 2 - Δ * ‖∑ c, conj (Ω c) * χ c‖ ^ 2 ≤
        form (diagonal (fun c ↦ ((∑ v, ε' v (c v) : ℝ) : ℂ)) + ∑ l, b' l) χ := by
    rw [form_eq_add hgood χ, norm_sq_eq_add (P := fun c : Fin (L + 1) → D ↦ ∀ v, G v (c v)) χ]
    have h1 := hCform (d := fun c ↦ ∑ v, ε' v (c v)) hε'e
      (χ := fun c ↦ if ∀ v, G v (c v) then χ c else 0) fun c hc ↦ by
        by_contra h
        have h2 : ∀ v, G v (c v) := by
          by_contra h2
          exact h (ite_eq_right h2)
        exact hc ((heC c).2 ⟨h2, hχ c fun h3 ↦ h (by simp [h3])⟩)
    have h2 := hbad (χ := fun c ↦ if ∀ v, G v (c v) then 0 else χ c) fun c hc h ↦
      hc (ite_eq_left h)
    have h3 : ∑ c, conj (Ω c) * (if ∀ v, G v (c v) then χ c else 0) =
        ∑ c, conj (Ω c) * χ c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : ∀ v, G v (c v)
      · rw [ite_eq_left hc]
      · rw [hΩ0 c fun h ↦ hc ((heC c).1 h).1, map_zero, zero_mul, zero_mul]
    rw [h3] at h1
    linarith
  -- the flux potentials
  obtain ⟨f, hf⟩ := exists_potentials ε' hlink (E := E) fun ψ hψ ↦ by
    have h1 := hsplit hψ
    have h2 := mul_le_mul_of_nonneg_left (hCS ψ) hΔ.le
    linarith
  set a : Fin (L + 1) → D → ℝ := fun v p ↦ ε' v p +
    (Fin.lastCases (motive := fun _ ↦ D → ℝ) (fun _ ↦ 0) (fun l p ↦ f l (x l.castSucc p)) v p -
      Fin.cases (motive := fun _ ↦ D → ℝ) (fun _ ↦ 0) (fun l p ↦ f l (y l.succ p)) v p) with ha
  have hasum (c : Fin (L + 1) → D) :
      ∑ v, a v (c v) = ∑ v, ε' v (c v) + ∑ l, linkPotential x y (f l) l c := by
    rw [ha]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, linkPotential]
    rw [Fin.sum_univ_castSucc (f := fun v ↦ Fin.lastCases (motive := fun _ ↦ D → ℝ) (fun _ ↦ 0)
        (fun l p ↦ f l (x l.castSucc p)) v (c v)),
      Fin.sum_univ_succ (f := fun v ↦ Fin.cases (motive := fun _ ↦ D → ℝ) (fun _ ↦ 0)
        (fun l p ↦ f l (y l.succ p)) v (c v))]
    simp
  have hamatched (c : Fin (L + 1) → D) (hc : ∀ l, Matched x y l c) :
      ∑ v, a v (c v) = ∑ v, ε' v (c v) := by
    rw [hasum, Finset.sum_eq_zero fun l _ ↦ linkPotential_eq_zero (f l) (hc l), add_zero]
  set H₁ : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
    diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, a v (c v) : ℝ) : ℂ)) + ∑ l, b' l with hH₁
  set pen : (Fin (L + 1) → D) → ℝ := fun c ↦ ∑ l, if Matched x y l c then 0 else Δ with hpen
  set H' : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
    diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, a v (c v) : ℝ) : ℂ)) +
      ∑ l, constrainedTerm x y l Δ (b l) with hH'
  have hpen0 (c) (hc : ∀ l, Matched x y l c) : pen c = 0 :=
    Finset.sum_eq_zero fun l _ ↦ ite_eq_left (hc l)
  have hH'eq : H' = H₁ + diagonal fun c ↦ (pen c : ℂ) := by
    rw [hH', hH₁, add_assoc]
    congr 1
    simp only [constrainedTerm, Finset.sum_add_distrib]
    congr 1
    ext c c'
    rw [Matrix.sum_apply]
    by_cases hcc : c = c'
    · subst hcc
      simp [hpen]
    · simp [diagonal_apply_ne _ hcc]
  have hH'herm : H'.IsHermitian :=
    (isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)).add
      (isSelfAdjoint_sum _ fun l _ ↦ isHermitian_constrainedTerm (hbH l))
  have hform (ψ : (Fin (L + 1) → D) → ℂ) :
      (E + Δ) * ∑ c, ‖ψ c‖ ^ 2 - Δ * ‖∑ c, conj (Ω c) * ψ c‖ ^ 2 ≤ form H' ψ := by
    have hpres (c c' : Fin (L + 1) → D) (hcc : H' c c' ≠ 0) :
        (∀ l', Matched x y l' c) ↔ ∀ l', Matched x y l' c' := by
      by_cases h1 : c = c'
      · rw [h1]
      · rw [hH'eq, Matrix.add_apply, diagonal_apply_ne _ h1, add_zero] at hcc
        exact hmatched c c' hcc
    rw [form_eq_add hpres ψ, norm_sq_eq_add (P := fun c : Fin (L + 1) → D ↦
      ∀ l, Matched x y l c) ψ]
    -- configurations that satisfy the constraints of all links
    have h1 := hsplit (χ := fun c ↦ if ∀ l, Matched x y l c then ψ c else 0) fun c hc ↦ by
      by_contra h
      exact hc (ite_eq_right h)
    have h2 : form (diagonal (fun c ↦ ((∑ v, ε' v (c v) : ℝ) : ℂ)) + ∑ l, b' l)
        (fun c ↦ if ∀ l, Matched x y l c then ψ c else 0) =
          form H' fun c ↦ if ∀ l, Matched x y l c then ψ c else 0 := by
      refine form_congr fun c c' hc _ ↦ ?_
      have h3 : ∀ l, Matched x y l c := by
        by_contra h
        exact hc (ite_eq_right h)
      rw [hH'eq, hH₁, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, diagonal_apply,
        diagonal_apply, diagonal_apply, hamatched c h3, hpen0 c h3]
      simp
    have h4 : ∑ c, conj (Ω c) * (if ∀ l, Matched x y l c then ψ c else 0) =
        ∑ c, conj (Ω c) * ψ c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : ∀ l, Matched x y l c
      · rw [ite_eq_left hc]
      · rw [hΩ0 c fun h ↦ hc ((heC c).1 h).2, map_zero, zero_mul, zero_mul]
    rw [h2, h4] at h1
    -- configurations that violate the constraint of a link
    set χ : (Fin (L + 1) → D) → ℂ := fun c ↦ if ∀ l, Matched x y l c then 0 else ψ c with hχ
    have h5 : E * ∑ c, ‖χ c‖ ^ 2 ≤ form H₁ χ := by
      have := hf χ
      simp only [← hasum] at this
      exact this
    have h6 : Δ * ∑ c, ‖χ c‖ ^ 2 ≤ ∑ c, pen c * ‖χ c‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hc : ∀ l, Matched x y l c
      · have : χ c = 0 := ite_eq_left hc
        simp [this]
      · obtain ⟨l, hl⟩ := not_forall.1 hc
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine le_trans (le_of_eq (ite_eq_right hl).symm) (Finset.single_le_sum
          (f := fun l ↦ if Matched x y l c then (0 : ℝ) else Δ) (fun l _ ↦ ?_)
          (Finset.mem_univ l))
        split_ifs
        exacts [le_rfl, hΔ.le]
    have h7 : form H' χ = form H₁ χ + ∑ c, pen c * ‖χ c‖ ^ 2 := by
      rw [hH'eq, form_add, form_diagonal]
    rw [h7]
    linarith
  -- the ground state
  have heig : toEuclideanLin H' Ω = (E : ℂ) • Ω := by
    have h1 : toEuclideanLin M Φ = (E : ℂ) • Φ :=
      mem_groundSpace_iff.1 (hspan ▸ Submodule.mem_span_singleton_self Φ)
    ext c
    rw [toLpLin_apply]
    change ∑ c', H' c c' * Ω c' = (E : ℂ) * Ω c
    by_cases hc : c ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hc
      have h2 : ∑ j, M i j * Φ j = (E : ℂ) * Φ i := by
        have := congrArg (fun w : EuclideanSpace ℂ I ↦ w i) h1
        rw [toLpLin_apply] at this
        exact this
      rw [hΩ, ← h2]
      refine (Fintype.sum_of_injective e he _ _ (fun c' hc' ↦ by rw [hΩ0 c' hc', mul_zero])
        fun j ↦ ?_).symm
      have h3 := ((heC _).1 ⟨i, rfl⟩).2
      have h4 := congrFun (congrFun (hMdiag (d := fun c ↦ ∑ v, a v (c v)) fun i ↦ by
        rw [hamatched _ ((heC _).1 ⟨i, rfl⟩).2, hε'e]) i) j
      rw [submatrix_apply, ← hH₁] at h4
      rw [← hΩ, hH'eq, Matrix.add_apply, h4, diagonal_apply, hpen0 _ h3]
      simp
    · rw [hΩ0 c hc, mul_zero]
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      by_cases hc' : c' ∈ Set.range e
      · have hne : c ≠ c' := fun h ↦ hc (h ▸ hc')
        have h2 : H' c c' = 0 := by
          by_contra hcc
          rw [hH'eq, Matrix.add_apply, diagonal_apply_ne _ hne, add_zero] at hcc
          exact hc ((heC c).2 ⟨(hgood c c' hcc).2 ((heC c').1 hc').1,
            (hmatched c c' hcc).2 ((heC c').1 hc').2⟩)
        rw [h2, zero_mul]
      · rw [hΩ0 c' hc', mul_zero]
  obtain ⟨E', Ω', -, -, h1, h2, h3⟩ := exists_isGapped_of_trial_state hH'herm (E₀ := E)
    (Δ := Δ) (r := 0) hΔ hΩn (by rw [heig, sub_self, norm_zero]) fun v hv ↦ by
      rw [re_inner_toEuclideanLin, EuclideanSpace.norm_sq_eq]
      have h1 := hform v
      have h2 : ∑ c, conj (Ω c) * v c = 0 := by
        rw [← hv, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [RCLike.inner_apply, mul_comm]
      rw [h2, norm_zero] at h1
      linarith
  have hΩ' : Ω = Ω' := by
    rw [mul_zero, zero_div] at h3
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
  rw [← hΩ'] at h2
  have hE' : E' = E := by
    have h4 : toEuclideanLin H' Ω = (E' : ℂ) • Ω :=
      mem_groundSpace_iff.1 (h2 ▸ Submodule.mem_span_singleton_self Ω)
    rw [heig] at h4
    have h5 := smul_left_injective ℂ (norm_ne_zero_iff.1 (by rw [hΩn]; exact one_ne_zero)) h4
    exact_mod_cast h5.symm
  rw [hE', sub_zero] at h1
  rw [hE'] at h2
  exact ⟨a, h1, h2⟩

end Chain

end FluxPotential

end LGT
