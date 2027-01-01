/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GroundStateMPS.ConstrainedChain
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Analysis.Norm.RootChannel

/-!
# Matrix product states for chains with variables on the sites and on the links

A one-dimensional lattice gauge theory has a matter variable `n_v ∈ A` on every site
`v = 0, …, L` and a link variable `x_l ∈ B` on every link `l = (l, l + 1)`, `l < L`. The pair of a
site and the link to its right is one site of a chain with local basis `A × B`; the last site has no
link to its right, and its second digit is not used (`LGT.GroundStateMPS.chainCode`). In this
chain

* a function of one site variable or of one link variable is a function of one digit
  (`LGT.GroundStateMPS.siteEnergy`);
* an operator that acts on `(n_l, x_l, n_{l+1})` and changes no other variable is a term on the bond
  `{l, l + 1}`, with norm at most that of its matrix (`LGT.GroundStateMPS.bondTerm`).

Gauss' law is a local law of the chain: the variables `(n_v, x_v)` of a site determine the label of
the link variable `x_{v-1}` to its left (`LGT.GroundStateMPS.LinkLaw`), which for `U(1)` is
`x_{v-1} = x_v - n_v + s_v`.

For a Hamiltonian on `ℓ²(X)` that has this form on a finite box of configurations,
`LGT.GroundStateMPS.exists_isOpenMPS_of_constraints` gives a matrix product state near its ground
state that satisfies the local law exactly. Its bond dimension depends on the number `q = |A| |B|`
of local levels, on the norm of the terms that change the link variables and on the gap, and not on
the energies of the link variables, which grow with the cutoff
(`LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm`).

The statements are for arbitrary finite sets `A` and `B`: the values of the electric flux in a
`U(1)` theory, or the irreducible representations up to a cutoff in the basis of gauge-invariant
states of a non-abelian one, where `A` contains the matter state of the site and the change of the
representation at the site.

## Main definitions

* `LGT.GroundStateMPS.chainCode` — the configurations of the chain are those of the sites and links,
  and one unused digit.
* `LGT.GroundStateMPS.linkTerm` — an operator that acts on a link and its two ends.
* `LGT.GroundStateMPS.LinkLaw` — the local law.

## Main results

* `LGT.GroundStateMPS.isSupportedOn_bondTerm`, `LGT.GroundStateMPS.norm_bondTerm_le` — it is a term
  on a bond of the chain.
* `LGT.GroundStateMPS.linkLaw_iff` — the local law as an equality of labels on every link.
* `LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm` — **matrix product states for the ground state
  of a chain of sites and links with a local law**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp Kronecker

noncomputable section

namespace LGT

namespace GroundStateMPS

open FluxTail FluxPotential TNLean.MPS.AreaLaw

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
    rw [submatrix_apply, kronecker_apply, Matrix.one_apply, linkTerm, of_apply]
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
  rw [bondTerm, submatrix_apply, kronecker_apply, Matrix.one_apply, linkTerm, of_apply, mul_ite,
    mul_one, mul_zero, ← ite_and]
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

/-! ### The local constraints -/

section Law

variable {Y : Type*} (value : B → Y) (inc : Fin (L + 1) → A × B → Y) (y₀ : Y) (b₀ : B)

/-- The link variable to the right of a site, `b₀` at the last site. -/
def outgoing (x : Fin L → B) (v : Fin (L + 1)) : B :=
  Fin.lastCases (motive := fun _ ↦ B) b₀ x v

/-- The label of the link variable to the left of a site, `y₀` at the first site. -/
def incoming (x : Fin L → B) (v : Fin (L + 1)) : Y :=
  Fin.cases (motive := fun _ ↦ Y) y₀ (fun l ↦ value (x l)) v

/-- **The local law of a chain of sites and links**: at every site `v` the site variable `n_v` and
the link variable `x_v` to its right determine the label of the link variable to its left,
`value(x_{v-1}) = inc_v(n_v, x_v)`. The link variables on the left of the chain and on its right
are fixed. For Gauss' law of a `U(1)` theory `inc_v(n, x) = x - n + s_v`, with static charges `s`,
and `y₀ = b₀ = 0`. -/
def LinkLaw (i : (Fin (L + 1) → A) × (Fin L → B)) : Prop :=
  ∀ v, inc v (i.1 v, outgoing b₀ i.2 v) = incoming value y₀ i.2 v

/-- The condition of the local law on the digits of the first and the last site. -/
def EndLaw (v : Fin (L + 1)) (p : A × B) : Prop :=
  (v = 0 → inc v p = y₀) ∧ (v = Fin.last L → p.2 = b₀)

/-- The local law is the condition of equal labels on the links of the chain, together with
conditions on the digits of the first and the last site. -/
theorem linkLaw_iff (c : Fin (L + 1) → Fin q) :
    ((∀ v, EndLaw inc y₀ b₀ v (σ (c v))) ∧ ∀ l : Fin L,
      Matched (fun _ p ↦ value (σ p).2) (fun v p ↦ inc v (σ p)) l c) ↔
        LinkLaw value inc y₀ b₀ (chainCode σ L c).1 ∧ (chainCode σ L c).2 = b₀ := by
  have hout (hc : (σ (c (Fin.last L))).2 = b₀) (v : Fin (L + 1)) :
      ((chainCode σ L c).1.1 v, outgoing b₀ (chainCode σ L c).1.2 v) = σ (c v) := by
    refine Prod.ext rfl ?_
    change outgoing b₀ (fun l : Fin L ↦ (σ (c l.castSucc)).2) v = (σ (c v)).2
    induction v using Fin.lastCases with
    | last => simp [outgoing, hc]
    | cast l => simp [outgoing]
  constructor
  · rintro ⟨h1, h2⟩
    have hc := (h1 (Fin.last L)).2 rfl
    refine ⟨fun v ↦ ?_, hc⟩
    rw [hout hc]
    induction v using Fin.cases with
    | zero => exact (h1 0).1 rfl
    | succ l => exact (h2 l).symm
  · rintro ⟨h1, hc⟩
    refine ⟨fun v ↦ ⟨?_, ?_⟩, fun l ↦ ?_⟩
    · rintro rfl
      have := h1 0
      rw [hout hc] at this
      exact this
    · rintro rfl
      exact hc
    · have := h1 l.succ
      rw [hout hc] at this
      exact this.symm

end Law

/-! ### The theorem -/

variable {X Y : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {e : ((Fin (L + 1) → A) × (Fin L → B)) ↪ X} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Matrix product states for the ground state of a chain of sites and links with a local law.**
Let `Ω` be a normalized ground state of `H = d + T` on `ℓ²(X)` with energy `E₀` and gap `Δ > 0`, `d`
a diagonal term and `T` bounded and self-adjoint with `‖T‖ ≤ τ`. Let the box, the range of `e`,
consist of the configurations of site variables `n_0, …, n_L ∈ A` and link variables
`x_0, …, x_{L-1} ∈ B`, and assume the following.

* The weight of `Ω` outside the box is at most `η²`, and `8 η (1 + 2 τ/Δ) ≤ ε ≤ 1`.
* `Ω` satisfies the local law `value(x_{v-1}) = inc_v(n_v, x_v)`.
* Between the configurations of the box that satisfy the local law, `H` is
  `Σ_v f_v(n_v) + Σ_l h_l(x_l) + Σ_l K_l`, with Hermitian matrices `K_l`, `‖K_l‖ ≤ J`, acting on
  `(n_l, x_l, n_{l+1})`, that change `x_l` and keep `inc_l(n_l, x_l)`.

Then there is `Ψ ∈ ℓ²(X)` with `‖Ψ‖ = 1` and `‖Ψ - Ω‖ ≤ ε` that vanishes outside the box and on the
configurations of the box that violate the local law, and is, on the chain of `L + 1` sites with
local basis `A × B`, a matrix product state of bond dimension
`|B| · areaLawBondDim (L + 1) |A × B| (2J/Δ + 1) (ε/4)`. The functions `f` and `h` do not enter the
bond dimension. The matrix of `H` is prescribed on the configurations that satisfy the local law
only, so that `d` may contain any energy for its violation. The library's own statement. -/
theorem exists_isOpenMPS_of_linkTerm (hT : IsSelfAdjoint T) {τ : ℝ} (hτ : ‖T‖ ≤ τ)
    {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ) (hΩ : IsGappedGroundState d T Ω E₀ Δ) {η ε : ℝ}
    (hη : ‖cut (Set.range e)ᶜ Ω‖ ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hηε : 8 * η * (1 + 2 * τ / Δ) ≤ ε) (hq : 1 ≤ q) {value : B → Y}
    (hvalue : Function.Injective value) {inc : Fin (L + 1) → A × B → Y} {y₀ : Y} {b₀ : B}
    (hΩlaw : ∀ i, ¬LinkLaw value inc y₀ b₀ i → Ω (e i) = 0) {f : Fin (L + 1) → A → ℝ}
    {h : Fin L → B → ℝ} {K : Fin L → Matrix (A × B × A) (A × B × A) ℂ}
    (hK : ∀ l, (K l).IsHermitian) {J : ℝ} (hJ : 0 < J) (hKJ : ∀ l, ‖K l‖ ≤ J)
    (hKinc : ∀ l p p', K l p p' ≠ 0 →
      inc l.castSucc (p.1, p.2.1) = inc l.castSucc (p'.1, p'.2.1) ∧ p.2.1 ≠ p'.2.1)
    (hbox : ∀ i i', LinkLaw value inc y₀ b₀ i → LinkLaw value inc y₀ b₀ i' →
      boxMatrix e d T i i' = (diagonal (fun k : (Fin (L + 1) → A) × (Fin L → B) ↦
        ((∑ v, f v (k.1 v) + ∑ l, h l (k.2 l) : ℝ) : ℂ)) + ∑ l, linkTerm l (K l)) i i') :
    ∃ Ψ : ℓ²(X, ℂ), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ ε ∧ (∀ x ∉ Set.range e, Ψ x = 0) ∧
      (∀ i, ¬LinkLaw value inc y₀ b₀ i → Ψ (e i) = 0) ∧
      IsOpenMPS (L + 1) q
        (Fintype.card B * areaLawBondDim (L + 1) q (2 * J / Δ + 1) (ε / 4))
        (fun c ↦ Ψ (e (chainCode σ L c).1)) := by
  classical
  set I := {i : (Fin (L + 1) → A) × (Fin L → B) // LinkLaw value inc y₀ b₀ i} with hI
  set e' : I ↪ X := (Function.Embedding.subtype _).trans e with he'
  set j : I → Fin (L + 1) → Fin q := fun i ↦ (chainCode σ L).symm (i.1, b₀) with hj
  have hji (i : I) : chainCode σ L (j i) = (i.1, b₀) := (chainCode σ L).apply_symm_apply _
  have hjinj : Function.Injective j := fun i i' hii ↦ by
    have := congrArg (chainCode σ L) hii
    rw [hji, hji] at this
    exact Subtype.ext (congrArg Prod.fst this)
  have hjC (c : Fin (L + 1) → Fin q) : c ∈ Set.range j ↔
      (∀ v, EndLaw inc y₀ b₀ v (σ (c v))) ∧ ∀ l : Fin L,
        Matched (fun _ p ↦ value (σ p).2) (fun v p ↦ inc v (σ p)) l c := by
    rw [linkLaw_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hji]
      exact ⟨i.2, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(⟨(chainCode σ L c).1, h1⟩ : I), (chainCode σ L).injective ?_⟩
      rw [hji]
      exact Prod.ext rfl h2.symm
  have hreset (c : Fin (L + 1) → Fin q) :
      chainCode σ L (fun v ↦ resetLast σ b₀ v (c v)) = ((chainCode σ L c).1, b₀) := by
    rw [← chainCode_symm_resetLast, Equiv.apply_symm_apply]
  have hrange (x : X) (hx : x ∉ Set.range e') : x ∉ Set.range e ∨
      ∃ i, ¬LinkLaw value inc y₀ b₀ i ∧ e i = x := by
    by_cases h1 : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h1
      exact Or.inr ⟨i, fun hi ↦ hx ⟨⟨i, hi⟩, rfl⟩, rfl⟩
    · exact Or.inl h1
  have hη' : ‖cut (Set.range e')ᶜ Ω‖ ≤ η := by
    refine le_of_eq_of_le (congrArg _ (lp.ext <| funext fun x ↦ ?_)) hη
    by_cases hx : x ∈ Set.range e'
    · have hx' : x ∈ Set.range e := by
        obtain ⟨i, rfl⟩ := hx
        exact ⟨i.1, rfl⟩
      rw [cut_apply_of_notMem (Set.notMem_compl_iff.2 hx),
        cut_apply_of_notMem (Set.notMem_compl_iff.2 hx')]
    · rw [cut_apply_of_mem hx]
      rcases hrange x hx with h1 | ⟨i, hi, rfl⟩
      · rw [cut_apply_of_mem h1]
      · rw [hΩlaw i hi, cut_apply_of_notMem (Set.notMem_compl_iff.2 (Set.mem_range_self i))]
  have hentry {l : Fin L} {c c' : Fin (L + 1) → Fin q} (hcc : bondTerm σ l (K l) c c' ≠ 0) :
      (∀ w, w ≠ l.castSucc → w ≠ l.succ → c w = c' w) ∧ (σ (c l.succ)).2 = (σ (c' l.succ)).2 ∧
        inc l.castSucc (σ (c l.castSucc)) = inc l.castSucc (σ (c' l.castSucc)) ∧
          (σ (c l.castSucc)).2 ≠ (σ (c' l.castSucc)).2 := by
    rw [bondTerm_apply] at hcc
    by_cases h1 : (∀ w, w ≠ l.castSucc → w ≠ l.succ → c w = c' w) ∧
        (σ (c l.succ)).2 = (σ (c' l.succ)).2
    · rw [ite_eq_left h1] at hcc
      obtain ⟨h2, h3⟩ := hKinc l _ _ hcc
      exact ⟨h1.1, h1.2, h2, h3⟩
    · exact absurd (ite_eq_right h1) hcc
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_isOpenMPS_of_constraints (e := e') hT hτ hΔ hΩ hη' hε hε1 hηε
    hq (x := fun _ p ↦ value (σ p).2) (y := fun v p ↦ inc v (σ p))
    (value := fun k ↦ value ((Fintype.equivFin B).symm k))
    (fun v p ↦ ⟨Fintype.equivFin B (σ p).2, by simp⟩)
    (G := fun v p ↦ EndLaw inc y₀ b₀ v (σ p)) hjinj hjC
    (code := fun c ↦ e (chainCode σ L c).1) (fun i ↦ by rw [hji]; rfl)
    (reset := resetLast σ b₀) (fun c ↦ by rw [hreset]) (fun c hc ↦ by
      obtain ⟨i, hi⟩ := hc
      refine ⟨i, (chainCode σ L).injective ?_⟩
      rw [hji, hreset]
      exact Prod.ext (e.injective hi) rfl)
    (u := fun v p ↦ siteEnergy f h v (σ p)) (fun l ↦ isSupportedOn_bondTerm σ l (K l))
    (fun l ↦ isHermitian_bondTerm σ l (hK l)) hJ
    (fun l ↦ (norm_bondTerm_le σ l (K l)).trans (hKJ l))
    (fun l c c' _ _ hcc ↦ by
      obtain ⟨-, h2, h3, h4⟩ := hentry hcc
      exact ⟨h3, congrArg value h2, fun h ↦ h4 (hvalue h)⟩)
    (fun l c c' _ _ hcc ↦ by
      obtain ⟨h1, h2, h3, -⟩ := hentry hcc
      refine forall_congr' fun v ↦ ?_
      by_cases hv : v = l.castSucc
      · rw [hv, EndLaw, EndLaw, h3]
        exact and_congr_right fun _ ↦ iff_of_true (fun h ↦ absurd h (Fin.castSucc_lt_last l).ne)
          fun h ↦ absurd h (Fin.castSucc_lt_last l).ne
      · by_cases hv' : v = l.succ
        · rw [hv', EndLaw, EndLaw, h2]
          exact and_congr_left fun _ ↦ iff_of_true (fun h ↦ absurd h (Fin.succ_ne_zero l))
            fun h ↦ absurd h (Fin.succ_ne_zero l)
        · rw [h1 v hv hv'])
    (fun i i' ↦ by
      have h1 : boxMatrix e' d T i i' = boxMatrix e d T i.1 i'.1 := by
        have h2 : boxIncl e' (EuclideanSpace.single i' 1) =
            boxIncl e (EuclideanSpace.single i'.1 (1 : ℂ)) := by
          refine lp.ext <| funext fun x ↦ ?_
          by_cases hx : x ∈ Set.range e'
          · obtain ⟨k, rfl⟩ := hx
            rw [boxIncl_apply_self]
            change _ = boxIncl e _ (e k.1)
            rw [boxIncl_apply_self]
            simp only [PiLp.single_apply]
            exact if_congr Subtype.ext_iff rfl rfl
          · rw [boxIncl_apply_of_notMem e' _ hx]
            rcases hrange x hx with h1 | ⟨k, hk, rfl⟩
            · rw [boxIncl_apply_of_notMem e _ h1]
            · rw [boxIncl_apply_self]
              have : k ≠ i'.1 := fun h ↦ hk (h ▸ i'.2)
              simp [this]
        rw [boxMatrix, boxMatrix, Matrix.add_apply, Matrix.add_apply, of_apply, of_apply, h2]
        refine congrArg (· + _) ?_
        rw [diagonal_apply, diagonal_apply]
        exact if_congr Subtype.ext_iff rfl rfl
      rw [h1, hbox _ _ i.2 i'.2, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.sum_apply]
      congr 1
      · rw [diagonal_apply, diagonal_apply, sum_siteEnergy, hji]
        exact if_congr ⟨fun h ↦ congrArg j (Subtype.ext h), fun h ↦ congrArg _ (hjinj h)⟩ rfl rfl
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [bondTerm, submatrix_apply, hji, hji, kronecker_apply]
        simp)
  refine ⟨Ψ, h1, h2, fun x hx ↦ h3 x fun ⟨i, hi⟩ ↦ hx ⟨i.1, hi⟩, fun i hi ↦ h3 _ ?_, h4⟩
  rintro ⟨k, hk⟩
  exact hi (e.injective hk ▸ k.2)

end GroundStateMPS

end LGT
