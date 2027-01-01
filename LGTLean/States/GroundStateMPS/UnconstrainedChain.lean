/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.Chain

/-!
# Matrix product states for chains with variables on the sites and on the links, without a local law

`LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm` treats a chain of site variables
`n_0, …, n_L ∈ A` and link variables `x_0, …, x_{L-1} ∈ B` in which Gauss' law fixes the label of
the link variable to the left of a site by the variables of the site. In a non-abelian gauge theory
in the basis of the matrix elements of the irreducible representations, Gauss' law is not a
condition on the configurations. If the ground state has a gap **over all static charges**, no
law is needed: this file proves the corresponding theorem for a Hamiltonian on `ℓ²(X)` that on a
finite box of configurations is the sum of functions of one variable and of terms on the links
`(n_l, x_l, n_{l+1})` (`LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm_of_gap`).

The last site of the chain has no link to its right, and its second digit is not used. The chain
Hamiltonian contains the energy `Δ/2` for all values of this digit but one, so that its ground state
is unique (`LGT.GroundStateMPS.isGapped_kronecker_add_penalty`).

An operator on the box whose matrix elements read the variables of one link and its ends only is a
term on this link, with a matrix of no larger norm (`LGT.GroundStateMPS.exists_eq_linkTerm`).

The statements mention no gauge theory; they move to TNLean. They are the library's own.

## Main results

* `LGT.GroundStateMPS.exists_eq_linkTerm` — operators with local matrix elements are terms on a
  link.
* `LGT.GroundStateMPS.isGapped_kronecker_add_penalty` — a spectator with an energy.
* `LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm_of_gap` — **matrix product states for the ground
  state of a chain of sites and links with a gap on all configurations**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail FluxPotential TNLean.MPS.AreaLaw

/-! ### A spectator with an energy -/

section Spectator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The function `Φ ⊗ δ_{b₀}`. -/
def withSpectator (Φ : EuclideanSpace ℂ n) (b₀ : m) : EuclideanSpace ℂ (n × m) :=
  WithLp.toLp 2 fun p ↦ if p.2 = b₀ then Φ p.1 else 0

omit [Fintype n] [DecidableEq n] [Fintype m] in
@[simp]
theorem withSpectator_apply (Φ : EuclideanSpace ℂ n) (b₀ : m) (p : n × m) :
    withSpectator Φ b₀ p = if p.2 = b₀ then Φ p.1 else 0 :=
  rfl

omit [DecidableEq n] in
theorem norm_withSpectator (Φ : EuclideanSpace ℂ n) (b₀ : m) : ‖withSpectator Φ b₀‖ = ‖Φ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- **A spectator with an energy.** If the Hermitian matrix `M` has the unique ground state `Φ` with
gap `Δ`, the matrix `M ⊗ 1 + 1 ⊗ Δ (1 - |b₀⟩⟨b₀|)` has the unique ground state `Φ ⊗ b₀`, with the
same energy and gap. -/
theorem isGapped_kronecker_add_penalty {M : Matrix n n ℂ} (hM : M.IsHermitian) {E Δ : ℝ}
    (hΔ : 0 < Δ) {Φ : EuclideanSpace ℂ n} (hΦ : ‖Φ‖ = 1) (hgap : IsGapped M E Δ)
    (hspan : groundSpace M E = Submodule.span ℂ {Φ}) (b₀ : m) :
    IsGapped (M ⊗ₖ (1 : Matrix m m ℂ) +
        diagonal fun p : n × m ↦ ((if p.2 = b₀ then 0 else Δ : ℝ) : ℂ)) E Δ ∧
      groundSpace (M ⊗ₖ (1 : Matrix m m ℂ) +
        diagonal fun p : n × m ↦ ((if p.2 = b₀ then 0 else Δ : ℝ) : ℂ)) E =
          Submodule.span ℂ {withSpectator Φ b₀} := by
  obtain ⟨-, h1, h2⟩ := (isGapped_and_groundSpace_eq_span_iff hΔ Φ).2 ⟨hM, hΦ, hgap, hspan⟩
  have h1' : ∀ i, ∑ j, M i j * Φ j = E * Φ i := fun i ↦ by
    have h3 := congrFun (congrArg WithLp.ofLp h1) i
    exact h3
  refine ((isGapped_and_groundSpace_eq_span_iff hΔ (withSpectator Φ b₀)).1
    ⟨by rw [norm_withSpectator, hΦ], ?_, ?_⟩).2.2
  · ext ⟨i, b⟩
    change ∑ p : n × m, (M ⊗ₖ (1 : Matrix m m ℂ) + diagonal fun p : n × m ↦
      ((if p.2 = b₀ then 0 else Δ : ℝ) : ℂ)) (i, b) p * withSpectator Φ b₀ p =
        E * withSpectator Φ b₀ (i, b)
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, kronecker_apply,
      Fintype.sum_prod_type, withSpectator_apply]
    have h3 : ∑ j, ∑ b', diagonal (fun p : n × m ↦ ((if p.2 = b₀ then 0 else Δ : ℝ) : ℂ))
        (i, b) (j, b') * (if b' = b₀ then Φ j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b' _ ↦ by
        rw [diagonal_apply]
        by_cases hb : b' = b₀
        · by_cases hij : (i, b) = (j, b')
          · rw [ite_eq_left hij, (Prod.mk.inj hij).2, ite_eq_left hb]
            simp
          · rw [ite_eq_right hij, zero_mul]
        · rw [ite_eq_right hb, mul_zero]
    rw [h3, add_zero]
    have h4 : ∀ j, ∑ b', M i j * (1 : Matrix m m ℂ) b b' * (if b' = b₀ then Φ j else 0) =
        if b = b₀ then M i j * Φ j else 0 := fun j ↦ by
      rw [Finset.sum_eq_single b (fun b' _ hb ↦ by rw [one_apply_ne (Ne.symm hb)]; simp)
        (fun h ↦ absurd (Finset.mem_univ _) h), one_apply_eq, mul_one, mul_ite, mul_zero]
    simp only [h4]
    split_ifs with hb
    · exact h1' i
    · simp
  · have h3 : ((1 : Matrix n n ℂ) - vecMulVec (fun x ↦ Φ x) (star fun x ↦ Φ x)).PosSemidef :=
      one_sub_vecMulVec_posSemidef_of_sum_normSq_le_one _ (by
        rw [← EuclideanSpace.norm_sq_eq, hΦ, one_pow])
    have h4 : (diagonal fun b : m ↦ if b = b₀ then (0 : ℂ) else 1).PosSemidef :=
      posSemidef_diagonal_iff.2 fun b ↦ by split_ifs <;> simp
    refine (iff_of_eq (congrArg PosSemidef ?_)).2
      ((h2.kronecker PosSemidef.one).add ((h3.kronecker h4).smul
        (Complex.zero_le_real.2 hΔ.le)))
    ext ⟨i, b⟩ ⟨j, b'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kronecker_apply,
      vecMulVec_apply, Pi.star_apply, withSpectator_apply, diagonal_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases hb : b = b'
    · subst hb
      by_cases hb₀ : b = b₀ <;> by_cases hij : i = j <;> simp [hb₀, hij]
      all_goals ring
    · by_cases hb₀ : b = b₀
      · subst hb₀
        simp [hb, Ne.symm hb]
      · simp [hb, hb₀]

end Spectator

/-! ### Operators with local matrix elements -/

section LinkMatrix

variable {A B : Type*} {L : ℕ} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

/-- The configuration with the variables `p` on the link `l` and its ends that agrees with `i₀`
elsewhere. -/
def setLinkVars (i₀ : (Fin (L + 1) → A) × (Fin L → B)) (l : Fin L) (p : A × B × A) :
    (Fin (L + 1) → A) × (Fin L → B) :=
  (Function.update (Function.update i₀.1 l.castSucc p.1) l.succ p.2.2,
    Function.update i₀.2 l p.2.1)

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
@[simp]
theorem linkVars_setLinkVars (i₀ : (Fin (L + 1) → A) × (Fin L → B)) (l : Fin L) (p : A × B × A) :
    linkVars l (setLinkVars i₀ l p) = p := by
  simp [linkVars, setLinkVars, Fin.castSucc_lt_succ.ne]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem agreeOff_setLinkVars (i₀ : (Fin (L + 1) → A) × (Fin L → B)) (l : Fin L)
    (p p' : A × B × A) : AgreeOff l (setLinkVars i₀ l p) (setLinkVars i₀ l p') :=
  ⟨fun v h1 h2 ↦ by simp [setLinkVars, h1, h2], fun l' h ↦ by simp [setLinkVars, h]⟩

/-- **An operator with local matrix elements is a term on a link.** If the matrix elements of `M`
vanish between configurations that differ away from the link `l`, and depend on the variables of `l`
and its ends only, `M` is the term on `l` of a matrix of norm at most `‖M‖`, Hermitian if `M` is. -/
theorem exists_eq_linkTerm (l : Fin L) (i₀ : (Fin (L + 1) → A) × (Fin L → B))
    {M : Matrix ((Fin (L + 1) → A) × (Fin L → B)) ((Fin (L + 1) → A) × (Fin L → B)) ℂ}
    (h0 : ∀ i j, ¬AgreeOff l i j → M i j = 0)
    (h1 : ∀ i j i' j', AgreeOff l i j → AgreeOff l i' j' → linkVars l i = linkVars l i' →
      linkVars l j = linkVars l j' → M i j = M i' j') :
    ∃ K : Matrix (A × B × A) (A × B × A) ℂ, M = linkTerm l K ∧ ‖K‖ ≤ ‖M‖ ∧
      (M.IsHermitian → K.IsHermitian) := by
  have hinj : Function.Injective (setLinkVars i₀ l) :=
    Function.LeftInverse.injective (g := linkVars l) (linkVars_setLinkVars i₀ l)
  refine ⟨M.submatrix (setLinkVars i₀ l) (setLinkVars i₀ l), ?_,
    l2_opNorm_submatrix_le_of_injective _ hinj hinj, fun h ↦ h.submatrix _⟩
  ext i j
  rw [linkTerm, of_apply]
  by_cases h : AgreeOff l i j
  · rw [ite_eq_left h, submatrix_apply]
    exact h1 _ _ _ _ h (agreeOff_setLinkVars i₀ l _ _) (linkVars_setLinkVars _ _ _).symm
      (linkVars_setLinkVars _ _ _).symm
  · rw [ite_eq_right h, h0 i j h]

end LinkMatrix

section BoxNorm

variable {X I : Type*} [Fintype I] [DecidableEq I] {e : I ↪ X}

/-- The norm of the matrix of a bounded operator on a box is at most the norm of the operator. -/
theorem norm_boxMatrix_zero_le (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ‖boxMatrix e 0 T‖ ≤ ‖T‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h : toEuclideanLin (boxMatrix e 0 T) v = boxRestr e (T (boxIncl e v)) := by
    ext i
    rw [toEuclideanLin_boxMatrix, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
      boxRestr_apply]
  change ‖toEuclideanLin (boxMatrix e 0 T) v‖ ≤ _
  rw [h]
  exact (norm_boxRestr_le e _).trans ((T.le_opNorm _).trans_eq (by rw [(boxIncl e).norm_map]))

end BoxNorm

/-! ### The theorem -/

variable {A B X : Type*} {q L : ℕ} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (σ : Fin q ≃ A × B) {e : ((Fin (L + 1) → A) × (Fin L → B)) ↪ X} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Matrix product states for the ground state of a chain of sites and links with a gap on all
configurations.** Let `Ω` be a normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀`
and gap `Δ > 0`, `d` a diagonal term and `T` bounded and self-adjoint with `‖T‖ ≤ τ`. Let the box,
the range of `e`, consist of the configurations of site variables `n_0, …, n_L ∈ A` and link
variables `x_0, …, x_{L-1} ∈ B`, let the weight of `Ω` outside the box be at most `η²`, with
`8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`, and let `H` on the box be
`Σ_v f_v(n_v) + Σ_l h_l(x_l) + Σ_l K_l`, with Hermitian matrices `K_l`, `‖K_l‖ ≤ J`, acting on
`(n_l, x_l, n_{l+1})`.

Then there is `Ψ ∈ ℓ²(X)` with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` that vanishes outside the box and is, on
the chain of `L + 1` sites with local basis `A × B`, a matrix product state of bond dimension
`areaLawBondDim (L + 1) |A × B| (2J/Δ) (ε/4)`. The functions `f` and `h` do not enter the bond
dimension. -/
theorem exists_isOpenMPS_of_linkTerm_of_gap (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ)
    {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState d T Ω E₀ Δ) {η ε : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hηε : 8 * η * (1 + 2 * τ / Δ) ≤ ε) (hq : 1 ≤ q) (b₀ : B) {f : Fin (L + 1) → A → ℝ}
    {h : Fin L → B → ℝ} {K : Fin L → Matrix (A × B × A) (A × B × A) ℂ}
    (hK : ∀ l, (K l).IsHermitian) {J : ℝ} (hJ : 0 < J) (hKJ : ∀ l, ‖K l‖ ≤ J)
    (hbox : boxMatrix e d T = diagonal (fun k : (Fin (L + 1) → A) × (Fin L → B) ↦
        ((∑ v, f v (k.1 v) + ∑ l, h l (k.2 l) : ℝ) : ℂ)) + ∑ l, linkTerm l (K l)) :
    ∃ Ψ : ℓ²(X, ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x ∉ Set.range e, Ψ x = 0) ∧
      IsOpenMPS (L + 1) q (areaLawBondDim (L + 1) q (2 * J / Δ) (ε / 4))
        (fun c ↦ Ψ (e (chainCode σ L c).1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans hτ
  have hτη : 0 ≤ η * (2 * τ / Δ) := mul_nonneg hη0 (by positivity)
  -- the ground state on the box
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hdist⟩ :=
    exists_isGapped_boxMatrix (e := e) hT hτ hΔ hΩ hη (by nlinarith) (by
      have h1 : 16 * (η * τ) ≤ Δ := by
        have h2 : 8 * (η * (2 * τ / Δ)) ≤ 1 := by nlinarith
        rwa [show 8 * (η * (2 * τ / Δ)) = 16 * (η * τ) / Δ by ring, div_le_one hΔ] at h2
      nlinarith [mul_nonneg hη0 hτ0])
  -- the ground state on the chain, with an energy for the unused digit
  obtain ⟨hgap', hspan'⟩ := isGapped_kronecker_add_penalty (isHermitian_boxMatrix hT) (half_pos hΔ)
    hΦ hgap hspan b₀
  set Ω' : EuclideanSpace ℂ (Fin (L + 1) → Fin q) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (chainCode σ L).symm (withSpectator Φ b₀) with hΩ'def
  have hΩ' (c : Fin (L + 1) → Fin q) : Ω' c =
      if (chainCode σ L c).2 = b₀ then Φ (chainCode σ L c).1 else 0 := rfl
  have hΩ'n : ‖Ω'‖ = 1 := by
    rw [hΩ'def, LinearIsometryEquiv.norm_map, norm_withSpectator, hΦ]
  set a : Fin (L + 1) → Fin q → ℝ := fun v p ↦ siteEnergy f h v (σ p) +
    if v = Fin.last L then (if (σ p).2 = b₀ then 0 else Δ / 2) else 0 with ha
  have hsum : ∀ c : Fin (L + 1) → Fin q, ∑ v, a v (c v) =
      ∑ v, f v ((chainCode σ L c).1.1 v) + ∑ l, h l ((chainCode σ L c).1.2 l) +
        if (chainCode σ L c).2 = b₀ then 0 else Δ / 2 := fun c ↦ by
    rw [ha]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_siteEnergy]
    rfl
  have hH : (boxMatrix e d T ⊗ₖ (1 : Matrix B B ℂ) +
      diagonal fun p : ((Fin (L + 1) → A) × (Fin L → B)) × B ↦
        ((if p.2 = b₀ then 0 else Δ / 2 : ℝ) : ℂ)).submatrix (chainCode σ L) (chainCode σ L) =
        ∑ v, diagonal (fun c : Fin (L + 1) → Fin q ↦ ((a v (c v) : ℝ) : ℂ)) +
          ∑ l, bondTerm σ l (K l) := by
    have hdiag : ∑ v, diagonal (fun c : Fin (L + 1) → Fin q ↦ ((a v (c v) : ℝ) : ℂ)) =
        diagonal fun c : Fin (L + 1) → Fin q ↦ ((∑ v, a v (c v) : ℝ) : ℂ) := by
      ext c c'
      rw [Matrix.sum_apply]
      by_cases hcc : c = c'
      · subst hcc
        simp
      · simp [diagonal_apply_ne _ hcc]
    rw [hdiag, hbox]
    ext c c'
    rw [submatrix_apply, Matrix.add_apply, Matrix.add_apply, kronecker_apply, Matrix.add_apply,
      add_mul, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    have h1 : ∀ l, linkTerm l (K l) (chainCode σ L c).1 (chainCode σ L c').1 *
        (1 : Matrix B B ℂ) (chainCode σ L c).2 (chainCode σ L c').2 = bondTerm σ l (K l) c c' :=
      fun l ↦ rfl
    simp only [h1]
    rw [add_right_comm]
    congr 1
    by_cases hcc : c = c'
    · subst hcc
      rw [diagonal_apply_eq, one_apply_eq, mul_one, diagonal_apply_eq, diagonal_apply_eq, hsum]
      push_cast
      ring
    · have h2 : chainCode σ L c ≠ chainCode σ L c' := fun h ↦ hcc ((chainCode σ L).injective h)
      rw [diagonal_apply_ne _ hcc, diagonal_apply_ne _ h2, add_zero]
      by_cases h3 : (chainCode σ L c).1 = (chainCode σ L c').1
      · rw [one_apply_ne fun h4 ↦ h2 (Prod.ext h3 h4), mul_zero]
      · rw [diagonal_apply_ne _ h3, zero_mul]
  have hgap'' := (isGapped_submatrix_iff (chainCode σ L)).2 hgap'
  have hspan'' := groundSpace_submatrix_eq_span (chainCode σ L) hspan'
  rw [hH] at hgap'' hspan''
  -- the matrix product state on the chain
  obtain ⟨Φ', -, hΦ'M, hΦ'd⟩ := exists_isOpenMPS_of_onsite_add_bond hq hJ (half_pos hΔ)
    (fun v ↦ diagonal_mem_supportedOperators (X := fun _ : Fin (L + 1) ↦ Fin q) (D := {v})
      fun c c' h ↦ by rw [h v (Finset.mem_singleton_self _)])
    (fun v ↦ isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _))
    (fun l ↦ isSupportedOn_bondTerm σ l (K l)) (fun l ↦ isHermitian_bondTerm σ l (hK l))
    (fun l ↦ (norm_bondTerm_le σ l (K l)).trans (hKJ l)) hΩ'n hgap'' hspan'' (ε := ε / 4)
    (by positivity) (by linarith)
  rw [show J / (Δ / 2) = 2 * J / Δ by field_simp] at hΦ'M
  -- the state on the box
  set j : (Fin (L + 1) → A) × (Fin L → B) → Fin (L + 1) → Fin q :=
    fun i ↦ (chainCode σ L).symm (i, b₀) with hj
  have hjinj : Function.Injective j := fun i i' hii ↦
    congrArg Prod.fst ((chainCode σ L).symm.injective hii)
  set Φ'' : EuclideanSpace ℂ ((Fin (L + 1) → A) × (Fin L → B)) :=
    WithLp.toLp 2 fun i ↦ Φ' (j i) with hΦ''
  have hΦ''d : ‖Φ'' - Φ‖ ≤ ε / 4 := by
    refine le_trans ?_ hΦ'd
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.map ⟨j, hjinj⟩) fun _ ↦ sq_nonneg _)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Φ' (j i) - Φ i‖ ^ 2 = ‖Φ' (j i) - Ω' (j i)‖ ^ 2
    rw [hΩ', hj, Equiv.apply_symm_apply, ite_eq_left rfl]
  set Ψ₁ : ℓ²(X, ℂ) := boxIncl e Φ'' with hΨ₁
  have hΨ₁d : ‖Ψ₁ - Ω‖ ≤ ε / 2 := by
    calc ‖boxIncl e Φ'' - Ω‖
        ≤ ‖boxIncl e Φ'' - boxIncl e Φ‖ + ‖boxIncl e Φ - Ω‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ ε / 4 + ε / 4 := by
        rw [← map_sub, LinearIsometry.norm_map, norm_sub_rev (boxIncl e Φ)]
        exact add_le_add hΦ''d (hdist.trans (by linarith))
      _ = ε / 2 := by ring
  have hΨ₁0 : Ψ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_sub, norm_neg, hΩ.norm_eq_one] at hΨ₁d
    linarith
  have hval (z : X) : ((‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁) z = (‖Ψ₁‖ : ℂ)⁻¹ * Ψ₁ z := rfl
  refine ⟨(‖Ψ₁‖ : ℂ)⁻¹ • Ψ₁, ?_, ?_, fun z hz ↦ ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hΨ₁0)]
  · exact (norm_inv_norm_smul_sub_le_two_mul hΩ.norm_eq_one hΨ₁0).trans (by linarith)
  · rw [hval, hΨ₁, boxIncl_apply_of_notMem e _ hz, mul_zero]
  · refine (iff_of_eq (congrArg _ (funext fun c ↦ ?_))).2
      ((hΦ'M.comp_site (resetLast σ b₀)).smul (‖Ψ₁‖ : ℂ)⁻¹)
    rw [hval, hΨ₁, boxIncl_apply_self]
    change _ = _ * Φ' fun v ↦ resetLast σ b₀ v (c v)
    rw [← chainCode_symm_resetLast]

end GroundStateMPS

end LGT
