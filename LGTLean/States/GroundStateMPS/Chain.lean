/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.Truncation
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.RootChannel

/-!
# Matrix product states for chains with variables on the sites and on the links

A one-dimensional lattice gauge theory has a matter variable `n_v ∈ A` on every site
`v = 0, …, L` and a link variable `x_l ∈ B` on every link `l = (l, l + 1)`, `l < L`. The pair of a
site and the link to its right is one site of a chain with local basis `A × B`; the last site has no
link to its right, and its second digit is not used (`LGT.GroundStateMPS.chainCode`). In this
chain

* a function of one site variable or of one link variable is an on-site term
  (`LGT.GroundStateMPS.siteTerm`);
* an operator that acts on `(n_l, x_l, n_{l+1})` and changes no other variable is a term on the bond
  `{l, l + 1}`, with norm at most that of its matrix (`LGT.GroundStateMPS.bondTerm`).

For a Hamiltonian on `ℓ²(X)` whose truncation to a finite box of configurations is of this form,
`LGT.GroundStateMPS.exists_isOpenMPS_of_box` gives a matrix product state near its ground state,
with a bond dimension that depends on the number `q = |A| |B|` of local levels and on the norm of
the terms that change the link variables, and not on the energies of the link variables, which grow
with the cutoff (`LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm`).

The statements are for arbitrary finite sets `A` and `B`: the values of the electric flux in a
`U(1)` theory, or a basis of the matrix elements of the irreducible representations up to a cutoff
in a non-abelian one.

## Main definitions

* `LGT.GroundStateMPS.chainCode` — the configurations of the chain are those of the sites and links,
  and one unused digit.
* `LGT.GroundStateMPS.linkTerm` — an operator that acts on a link and its two ends.

## Main results

* `LGT.GroundStateMPS.isSupportedOn_bondTerm`, `LGT.GroundStateMPS.norm_bondTerm_le` — it is a term
  on a bond of the chain.
* `LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm` — **matrix product states for the ground state
  of a chain of sites and links**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp Kronecker

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail TNLean.MPS.AreaLaw

variable {A B : Type*} {q L : ℕ}

/-! ### The code -/

/-- **The configurations of the chain**: with a bijection `σ` of the local basis with `A × B`, a
configuration of `L + 1` sites is a configuration of the site variables `n_0, …, n_L`, of the link
variables `x_0, …, x_{L-1}`, where `x_l` is stored at the site `l`, and a digit in `B` at the last
site, which is not used. -/
def chainCode (σ : Fin q ≃ A × B) (L : ℕ) :
    (Fin (L + 1) → Fin q) ≃ ((Fin (L + 1) → A) × (Fin L → B)) × B where
  toFun c := ((fun v ↦ (σ (c v)).1, fun l ↦ (σ (c l.castSucc)).2), (σ (c (Fin.last L))).2)
  invFun p v := σ.symm (p.1.1 v, Fin.lastCases (motive := fun _ ↦ B) p.2 p.1.2 v)
  left_inv c := by
    funext v
    induction v using Fin.lastCases <;> simp
  right_inv p := by simp

variable (σ : Fin q ≃ A × B)

theorem chainCode_apply (c : Fin (L + 1) → Fin q) : chainCode σ L c =
    ((fun v ↦ (σ (c v)).1, fun l ↦ (σ (c l.castSucc)).2), (σ (c (Fin.last L))).2) :=
  rfl

/-- The map of the digits that sets the unused digit of the last site to `b₀`. -/
def resetLast (b₀ : B) (v : Fin (L + 1)) (p : Fin q) : Fin q :=
  if v = Fin.last L then σ.symm ((σ p).1, b₀) else p

theorem chainCode_symm_resetLast (b₀ : B) (c : Fin (L + 1) → Fin q) :
    (chainCode σ L).symm ((chainCode σ L c).1, b₀) = fun v ↦ resetLast σ b₀ v (c v) := by
  funext v
  change σ.symm ((σ (c v)).1,
    Fin.lastCases (motive := fun _ ↦ B) b₀ (fun l : Fin L ↦ (σ (c l.castSucc)).2) v) = _
  induction v using Fin.lastCases with
  | last => simp [resetLast]
  | cast l => simp [resetLast, (Fin.castSucc_lt_last l).ne]

/-! ### On-site terms -/

section Site

variable (f : Fin (L + 1) → A → ℝ) (h : Fin L → B → ℝ)

/-- The energy of the variables stored at a site. -/
def siteEnergy (v : Fin (L + 1)) (p : A × B) : ℝ :=
  f v p.1 + Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun l ↦ h l p.2) v

/-- A function of the site variable and of the link variable stored at a site, as an operator on the
chain. -/
def siteTerm (v : Fin (L + 1)) : Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ :=
  diagonal fun c ↦ (siteEnergy f h v (σ (c v)) : ℂ)

theorem isSupportedOn_siteTerm (v : Fin (L + 1)) :
    IsSupportedOn (X := fun _ ↦ Fin q) (siteTerm σ f h v) {v} :=
  diagonal_mem_supportedOperators (X := fun _ : Fin (L + 1) ↦ Fin q) (D := {v}) fun c c' hc ↦ by
    rw [hc v (Finset.mem_singleton_self _)]

theorem isHermitian_siteTerm (v : Fin (L + 1)) : (siteTerm σ f h v).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

theorem sum_siteEnergy (c : Fin (L + 1) → Fin q) :
    ∑ v, siteEnergy f h v (σ (c v)) =
      ∑ v, f v ((chainCode σ L c).1.1 v) + ∑ l, h l ((chainCode σ L c).1.2 l) := by
  simp only [siteEnergy, Finset.sum_add_distrib, chainCode_apply]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp

end Site

/-! ### Terms on the bonds -/

section Bond

/-- The variables that a term on the link `l` acts on: the site variables of its two ends and its
link variable. -/
def linkVars (l : Fin L) (i : (Fin (L + 1) → A) × (Fin L → B)) : A × B × A :=
  (i.1 l.castSucc, i.2 l, i.1 l.succ)

/-- Two configurations that agree in all other variables. -/
def AgreeOff (l : Fin L) (i j : (Fin (L + 1) → A) × (Fin L → B)) : Prop :=
  (∀ v, v ≠ l.castSucc → v ≠ l.succ → i.1 v = j.1 v) ∧ ∀ l', l' ≠ l → i.2 l' = j.2 l'

theorem AgreeOff.symm {l : Fin L} {i j : (Fin (L + 1) → A) × (Fin L → B)} (h : AgreeOff l i j) :
    AgreeOff l j i :=
  ⟨fun v h1 h2 ↦ (h.1 v h1 h2).symm, fun l' h' ↦ (h.2 l' h').symm⟩

variable [DecidableEq A] [DecidableEq B]

instance (l : Fin L) (i j : (Fin (L + 1) → A) × (Fin L → B)) : Decidable (AgreeOff l i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **An operator on a link and its two ends**: the matrix `K` on the variables
`(n_l, x_l, n_{l+1})` of the link, and the identity on all others. -/
def linkTerm (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ) :
    Matrix ((Fin (L + 1) → A) × (Fin L → B)) ((Fin (L + 1) → A) × (Fin L → B)) ℂ :=
  Matrix.of fun i j ↦ if AgreeOff l i j then K (linkVars l i) (linkVars l j) else 0

variable [Fintype A] [Fintype B]

/-- The norm of a term on a link is at most the norm of its matrix. -/
theorem norm_linkTerm_le (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ) :
    ‖linkTerm l K‖ ≤ ‖K‖ := by
  classical
  set φ : (Fin (L + 1) → A) × (Fin L → B) → (A × B × A) ×
      (({v : Fin (L + 1) // v ≠ l.castSucc ∧ v ≠ l.succ} → A) × ({l' : Fin L // l' ≠ l} → B)) :=
    fun i ↦ (linkVars l i, (fun v ↦ i.1 v, fun l' ↦ i.2 l')) with hφ
  have hagree (i j : (Fin (L + 1) → A) × (Fin L → B)) : (φ i).2 = (φ j).2 ↔ AgreeOff l i j := by
    refine Prod.ext_iff.trans (and_congr ?_ ?_)
    · exact funext_iff.trans ⟨fun h v h1 h2 ↦ h ⟨v, h1, h2⟩, fun h v ↦ h v v.2.1 v.2.2⟩
    · exact funext_iff.trans ⟨fun h v h1 ↦ h ⟨v, h1⟩, fun h v ↦ h v v.2⟩
  have hinj : Function.Injective φ := fun i j hij ↦ by
    have h1 := (hagree i j).1 (congrArg Prod.snd hij)
    have h2 : linkVars l i = linkVars l j := congrArg Prod.fst hij
    simp only [linkVars, Prod.mk.injEq] at h2
    refine Prod.ext (funext fun v ↦ ?_) (funext fun l' ↦ ?_)
    · by_cases hv : v = l.castSucc
      · rw [hv, h2.1]
      · by_cases hv' : v = l.succ
        · rw [hv', h2.2.2]
        · exact h1.1 v hv hv'
    · by_cases hl : l' = l
      · rw [hl, h2.2.1]
      · exact h1.2 l' hl
  have hK : linkTerm l K = (K ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix φ φ := by
    ext i j
    rw [submatrix_apply, kronecker_apply, one_apply, linkTerm, of_apply]
    by_cases h : AgreeOff l i j
    · rw [ite_eq_left h, ite_eq_left ((hagree i j).2 h), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((hagree i j).1 h'), mul_zero]
  rw [hK]
  exact (l2_opNorm_submatrix_le_of_injective _ hinj hinj).trans (l2_opNorm_kronecker_one_le K)

omit [Fintype A] [Fintype B] in
theorem isHermitian_linkTerm (l : Fin L) {K : Matrix (A × B × A) (A × B × A) ℂ}
    (hK : K.IsHermitian) : (linkTerm l K).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, linkTerm, of_apply, of_apply]
  by_cases h : AgreeOff l i j
  · rw [ite_eq_left h, ite_eq_left h.symm, hK.apply]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm, star_zero]

/-- A term on the link `l`, as an operator on the chain. -/
def bondTerm (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ) :
    Matrix (Fin (L + 1) → Fin q) (Fin (L + 1) → Fin q) ℂ :=
  (linkTerm l K ⊗ₖ (1 : Matrix B B ℂ)).submatrix (chainCode σ L) (chainCode σ L)

/-- **The norm of a term on a bond of the chain** is at most the norm of its matrix. -/
theorem norm_bondTerm_le (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ) :
    ‖bondTerm σ l K‖ ≤ ‖K‖ :=
  (l2_opNorm_submatrix_le_of_injective _ (chainCode σ L).injective
    (chainCode σ L).injective).trans ((l2_opNorm_kronecker_one_le _).trans (norm_linkTerm_le l K))

omit [Fintype A] [Fintype B] in
theorem isHermitian_bondTerm (l : Fin L) {K : Matrix (A × B × A) (A × B × A) ℂ}
    (hK : K.IsHermitian) : (bondTerm σ l K).IsHermitian := by
  rw [IsHermitian, bondTerm, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    (isHermitian_linkTerm l hK).eq]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
/-- Two configurations of the chain agree in all variables that are not at the link `l`, and in the
unused digit, if and only if they agree at the sites other than `l`, `l + 1`, and in the link
variable stored at the site `l + 1`. -/
private theorem agreeOff_iff (l : Fin L) (c c' : Fin (L + 1) → Fin q) :
    (AgreeOff l (chainCode σ L c).1 (chainCode σ L c').1 ∧
        (chainCode σ L c).2 = (chainCode σ L c').2) ↔
      (∀ w, w ≠ l.castSucc → w ≠ l.succ → c w = c' w) ∧
        (σ (c l.succ)).2 = (σ (c' l.succ)).2 := by
  have hsucc {l' : Fin L} (h : l'.castSucc = l.succ) : l' ≠ l := fun h' ↦ by
    rw [h'] at h
    exact Fin.castSucc_lt_succ.ne h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hsnd (w : Fin (L + 1)) (hw : w ≠ l.castSucc) : (σ (c w)).2 = (σ (c' w)).2 := by
      induction w using Fin.lastCases with
      | last => exact h3
      | cast l' => exact h2 l' fun h ↦ hw (by rw [h])
    exact ⟨fun w hw hw' ↦ σ.injective (Prod.ext (h1 w hw hw') (hsnd w hw)),
      hsnd _ Fin.castSucc_lt_succ.ne'⟩
  · rintro ⟨h1, h2⟩
    have hsnd (w : Fin (L + 1)) (hw : w ≠ l.castSucc) : (σ (c w)).2 = (σ (c' w)).2 := by
      by_cases hw' : w = l.succ
      · rw [hw', h2]
      · rw [h1 w hw hw']
    exact ⟨⟨fun v hv hv' ↦ congrArg (fun p ↦ (σ p).1) (h1 v hv hv'),
      fun l' hl' ↦ hsnd _ fun h ↦ hl' (Fin.castSucc_injective _ h)⟩,
      hsnd _ (Fin.castSucc_lt_last l).ne'⟩

omit [Fintype A] [Fintype B] in
theorem bondTerm_apply (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ)
    (c c' : Fin (L + 1) → Fin q) :
    bondTerm σ l K c c' = if (∀ w, w ≠ l.castSucc → w ≠ l.succ → c w = c' w) ∧
        (σ (c l.succ)).2 = (σ (c' l.succ)).2 then
      K (linkVars l (chainCode σ L c).1) (linkVars l (chainCode σ L c').1) else 0 := by
  rw [bondTerm, submatrix_apply, kronecker_apply, one_apply, linkTerm, of_apply, mul_ite, mul_one,
    mul_zero, ← ite_and]
  exact if_congr (and_comm.trans (agreeOff_iff σ l c c')) rfl rfl

omit [Fintype A] [Fintype B] in
/-- **A term on a link acts on two neighbouring sites of the chain.** -/
theorem isSupportedOn_bondTerm (l : Fin L) (K : Matrix (A × B × A) (A × B × A) ℂ) :
    IsSupportedOn (X := fun _ ↦ Fin q) (bondTerm σ l K) {l.castSucc, l.succ} := by
  have hmem {w : Fin (L + 1)} : w ∉ ({l.castSucc, l.succ} : Finset (Fin (L + 1))) ↔
      w ≠ l.castSucc ∧ w ≠ l.succ := by simp
  refine ⟨fun c c' ⟨w, hw, hne⟩ ↦ ?_, fun c c' d d' h1 h2 h3 h4 ↦ ?_⟩
  · rw [bondTerm_apply, ite_eq_right fun h ↦ hne (h.1 w (hmem.1 hw).1 (hmem.1 hw).2)]
  · have e1 := h1 l.castSucc (by simp)
    have e2 := h1 l.succ (by simp)
    have e3 := h2 l.castSucc (by simp)
    have e4 := h2 l.succ (by simp)
    rw [bondTerm_apply, bondTerm_apply]
    simp only [linkVars, chainCode_apply, e1, e2, e3, e4]
    refine if_congr (and_congr_left' ?_) rfl rfl
    exact iff_of_true (fun w hw hw' ↦ h3 w (hmem.2 ⟨hw, hw'⟩))
      fun w hw hw' ↦ h4 w (hmem.2 ⟨hw, hw'⟩)

end Bond

/-! ### The theorem -/

variable {X : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {F : ℕ}
  {e : ((Fin (L + 1) → A) × (Fin L → B)) ↪ X} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Matrix product states for the ground state of a chain of sites and links.** Let `Ω` be a
normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀` and gap `Δ > 0`, `d` a diagonal
term and `T` bounded and self-adjoint with `‖T‖ ≤ τ`. Let the box, the range of `e`, consist of the
configurations of site variables `n_0, …, n_L ∈ A` and link variables `x_0, …, x_{L-1} ∈ B`, and
assume the following.

* The weight of `Ω` outside the box is at most `η²`, and `8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`.
* On the box, `H` is `Σ_v f_v(n_v) + Σ_l h_l(x_l) + Σ_l K_l`, with Hermitian matrices `K_l`,
  `‖K_l‖ ≤ J`, acting on `(n_l, x_l, n_{l+1})`.
* `Ω` is supported in the set `S`, whose indicator is on the chain a matrix product state of bond
  dimension `F`.

Then there is `Ψ ∈ ℓ²(X)` with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` that vanishes outside the box and
outside `S` and is, on the chain of `L + 1` sites with local basis `A × B`, a matrix product state
of bond dimension `F · areaLawBondDim (L + 1) |A × B| (2J/Δ) (ε/4)`. The functions `f` and `h` do
not enter the bond dimension. The library's own statement. -/
theorem exists_isOpenMPS_of_linkTerm (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ)
    {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState d T Ω E₀ Δ) {η ε : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hηε : 8 * η * (1 + 2 * τ / Δ) ≤ ε) (hq : 1 ≤ q) (b₀ : B) {f : Fin (L + 1) → A → ℝ}
    {h : Fin L → B → ℝ} {K : Fin L → Matrix (A × B × A) (A × B × A) ℂ}
    (hK : ∀ l, (K l).IsHermitian) {J : ℝ} (hJ : 0 < J) (hKJ : ∀ l, ‖K l‖ ≤ J)
    (hbox : boxMatrix e d T =
      diagonal (fun i ↦ ((∑ v, f v (i.1 v) + ∑ l, h l (i.2 l) : ℝ) : ℂ)) + ∑ l, linkTerm l (K l))
    {S : Set X} [DecidablePred (· ∈ S)] (hΩS : ∀ x ∉ S, Ω x = 0)
    (hS : IsOpenMPS (L + 1) q F fun c ↦ if e (chainCode σ L c).1 ∈ S then 1 else 0) :
    ∃ Ψ : ℓ²(X, ℂ), ‖Ψ‖ = 1 ∧ (∀ x ∉ Set.range e, Ψ x = 0) ∧ (∀ x ∉ S, Ψ x = 0) ∧
      IsOpenMPS (L + 1) q (F * areaLawBondDim (L + 1) q (2 * J / Δ) (ε / 4))
        (fun c ↦ Ψ (e (chainCode σ L c).1)) ∧ ‖Ψ - Ω‖ ≤ ε := by
  refine exists_isOpenMPS_of_box hT hτ hΔ hΩ hη hε hε1 hηε hq (chainCode σ L) b₀
    (v₀ := Fin.last L) (fun c c' hc ↦ by rw [chainCode_apply, chainCode_apply, hc])
    (chainCode_symm_resetLast σ b₀) (isSupportedOn_siteTerm σ f h) (isHermitian_siteTerm σ f h)
    (fun l ↦ isSupportedOn_bondTerm σ l (K l)) (fun l ↦ isHermitian_bondTerm σ l (hK l)) hJ
    (fun l ↦ (norm_bondTerm_le σ l (K l)).trans (hKJ l)) ?_ hΩS hS
  rw [hbox]
  ext c c'
  rw [submatrix_apply, kronecker_apply, Matrix.add_apply, Matrix.add_apply, add_mul,
    Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  congr 1
  · simp only [siteTerm, diagonal_apply]
    by_cases hc : c = c'
    · subst hc
      simp only [ite_true, one_apply_eq, mul_one]
      rw [← sum_siteEnergy σ f h c, Complex.ofReal_sum]
    · simp only [hc, ite_false, Finset.sum_const_zero]
      by_cases h1 : (chainCode σ L c).1 = (chainCode σ L c').1
      · rw [one_apply_ne fun h2 ↦ hc ((chainCode σ L).injective (Prod.ext h1 h2)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]

end GroundStateMPS

end LGT
