/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Complex.BigOperators
import QICLean.ManyBody.Sites.Support

/-!
# Flux potentials

In a one-dimensional gauge theory Gauss' law can be written as an equality on every link: the flux
that enters the link at its left end is the flux that Gauss' law prescribes at its right end. This
file considers an open chain of sites `0, …, L` whose digits carry two labels each, `y_v` on the
left and `x_v` on the right, with the constraint `x_l = y_{l+1}` on the link `l`
(`LGT.FluxPotential.Matched`), and a Hamiltonian

`H = Σ_v ε_v + Σ_l b_l`,

real functions `ε_v` of the digits and terms `b_l` on the links that connect only configurations
satisfying the constraint of the link, change its label and keep the labels of the neighbouring
links (`LGT.FluxPotential.IsLinkTerm`). The functions supported on the configurations that satisfy
all constraints are an invariant subspace, the gauge-invariant one, and a lower bound `E` of the
energy on this subspace says nothing about the configurations that violate a constraint: their
energy can be lower.

**The result** (`LGT.FluxPotential.exists_potentials`): there are functions `f_l` of the label such
that `H + Σ_l (f_l(x_l) - f_l(y_{l+1}))` has energy at least `E` on all functions. The added terms
act on single sites, and vanish on the configurations that satisfy the constraints. Thus the
constraints can be given up at the price of on-site terms, whose norm is not controlled. The
constants of the area law for a chain do not contain the norm of its on-site terms.

**The proof** treats one link after the other. The link divides the chain into a left part, whose
terms conserve the label `x_l`, and a right part, whose terms conserve `y_{l+1}`. With `f(x)` minus
the least energy of the left part at the label `x`, the left part `H_A + f(x)` is nonnegative, and
vanishes on a state `u_x` for every label `x`. The product of `u_y` and of a state of the right part
with the label `y` satisfies the constraint, which bounds the right part `H_B - f(y)` below by `E`.
On the configurations with `x_l ≠ y_{l+1}` the term on the link vanishes, and the two bounds add to
`E`; on the others nothing has changed (`LGT.FluxPotential.exists_potential`).

The statements mention no gauge theory; the file moves to QICLean.

## Main definitions

* `LGT.FluxPotential.form` — the real quadratic form of a matrix.
* `LGT.FluxPotential.Matched` — the constraint of a link.
* `LGT.FluxPotential.IsLinkTerm` — a term on a link of a constrained chain.
* `LGT.FluxPotential.linkPotential` — the function `f(x_l) - f(y_{l+1})`.

## Main results

* `LGT.FluxPotential.exists_potential` — the potential of one link.
* `LGT.FluxPotential.exists_potentials` — **the potentials of all links of a chain**.
-/

open Matrix ManyBody
open scoped ComplexConjugate

noncomputable section

namespace LGT

namespace FluxPotential

/-! ### The quadratic form of a matrix -/

section Form

variable {n : Type*} [Fintype n]

/-- The real part of the quadratic form `⟨ψ, M ψ⟩` of a matrix. -/
def form (M : Matrix n n ℂ) (ψ : n → ℂ) : ℝ :=
  (∑ i, ∑ j, conj (ψ i) * M i j * ψ j).re

theorem form_add (M N : Matrix n n ℂ) (ψ : n → ℂ) : form (M + N) ψ = form M ψ + form N ψ := by
  rw [form, form, form, ← Complex.add_re, ← Finset.sum_add_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply]
  ring

theorem form_diagonal [DecidableEq n] (d : n → ℝ) (ψ : n → ℂ) :
    form (diagonal fun i ↦ (d i : ℂ)) ψ = ∑ i, d i * ‖ψ i‖ ^ 2 := by
  rw [form, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [diagonal_apply_ne _ hj.symm]; ring) (by simp),
    diagonal_apply_eq, mul_right_comm, mul_comm _ (d i : ℂ), Complex.re_ofReal_mul,
    mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Two matrices with the same entries on the support of `ψ` have the same form at `ψ`. -/
theorem form_congr {M N : Matrix n n ℂ} {ψ : n → ℂ}
    (h : ∀ i j, ψ i ≠ 0 → ψ j ≠ 0 → M i j = N i j) : form M ψ = form N ψ := by
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases hi : ψ i = 0
  · simp [hi]
  · by_cases hj : ψ j = 0
    · simp [hj]
    · rw [h i j hi hj]

theorem form_smul (M : Matrix n n ℂ) (r : ℝ) (ψ : n → ℂ) :
    form M (fun i ↦ (r : ℂ) * ψ i) = r ^ 2 * form M ψ := by
  rw [form, form, ← Complex.re_ofReal_mul, Finset.mul_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
  push_cast
  ring

theorem form_submatrix {m : Type*} [Fintype m] (e : m ≃ n) (M : Matrix n n ℂ) (ψ : n → ℂ) :
    form (M.submatrix e e) (fun i ↦ ψ (e i)) = form M ψ := by
  rw [form, form, ← e.sum_comp]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← e.sum_comp]
  rfl

/-- **The form of a matrix that preserves a label** is the sum of the forms of the parts of the
vector with definite label. -/
theorem form_eq_sum_label {Y : Type*} [DecidableEq Y] {M : Matrix n n ℂ} {p : n → Y}
    (h : ∀ i j, M i j ≠ 0 → p i = p j) (ψ : n → ℂ) :
    form M ψ = ∑ β ∈ Finset.univ.image p, form M fun i ↦ if p i = β then ψ i else 0 := by
  simp only [form]
  rw [← Complex.re_sum]
  refine congrArg Complex.re (Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) Finset.sum_comm)
  rw [Finset.sum_eq_single (p i) (fun β _ hβ ↦ by simp [Ne.symm hβ])
    (fun hi ↦ absurd (Finset.mem_image_of_mem p (Finset.mem_univ i)) hi)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hM : M i j = 0
  · simp [hM]
  · simp [h i j hM]

/-- The form of a matrix that preserves a set of indices splits into the forms of the parts of the
vector on the set and on its complement. -/
theorem form_eq_add {M : Matrix n n ℂ} {P : n → Prop} [DecidablePred P]
    (h : ∀ i j, M i j ≠ 0 → (P i ↔ P j)) (ψ : n → ℂ) :
    form M ψ = form M (fun i ↦ if P i then ψ i else 0) +
      form M fun i ↦ if P i then 0 else ψ i := by
  simp only [form]
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hM : M i j = 0
  · simp [hM]
  · have := h i j hM
    by_cases hi : P i
    · simp [hi, this.1 hi]
    · simp [hi, mt this.2 hi]

omit [Fintype n] in
theorem norm_sq_eq_add {P : n → Prop} [DecidablePred P] [Fintype n] (ψ : n → ℂ) :
    ∑ i, ‖ψ i‖ ^ 2 = ∑ i, ‖if P i then ψ i else 0‖ ^ 2 + ∑ i, ‖if P i then 0 else ψ i‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- The form of a matrix is bounded below. -/
theorem exists_neg_mul_le_form (M : Matrix n n ℂ) :
    ∃ N, 0 ≤ N ∧ ∀ ψ : n → ℂ, -N * ∑ i, ‖ψ i‖ ^ 2 ≤ form M ψ := by
  refine ⟨∑ i, ∑ j, ‖M i j‖, by positivity, fun ψ ↦ ?_⟩
  have h1 (i : n) : ‖ψ i‖ ^ 2 ≤ ∑ i, ‖ψ i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ‖ψ i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖∑ i, ∑ j, conj (ψ i) * M i j * ψ j‖ ≤ (∑ i, ∑ j, ‖M i j‖) * ∑ i, ‖ψ i‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, mul_right_comm, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [h1 i, h1 j, sq_nonneg (‖ψ i‖ - ‖ψ j‖)]
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  rw [form]
  linarith

end Form

/-! ### One link -/

section OneLink

variable {A B Y : Type*} [Fintype A] [Fintype B]

variable [DecidableEq A] [DecidableEq B]

/-- An operator on the left factor. -/
def onLeft (KA : Matrix A A ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun z z' ↦ if z.2 = z'.2 then KA z.1 z'.1 else 0

/-- An operator on the right factor. -/
def onRight (KB : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun z z' ↦ if z.1 = z'.1 then KB z.2 z'.2 else 0

omit [DecidableEq A] in
theorem form_onLeft (KA : Matrix A A ℂ) (ψ : A × B → ℂ) :
    form (onLeft KA) ψ = ∑ b, form KA fun a ↦ ψ (a, b) := by
  simp only [form]
  rw [← Complex.re_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine congrArg Complex.re (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [onLeft, Ne.symm hb']) (by simp)]
  simp [onLeft]

omit [DecidableEq B] in
theorem form_onRight (KB : Matrix B B ℂ) (ψ : A × B → ℂ) :
    form (onRight KB) ψ = ∑ a, form KB fun b ↦ ψ (a, b) := by
  simp only [form]
  rw [← Complex.re_sum, Fintype.sum_prod_type]
  refine congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [onRight, Ne.symm ha'])
    (by simp)]
  simp [onRight]

omit [DecidableEq A] [DecidableEq B] in
theorem norm_sq_prod (ψ : A × B → ℂ) :
    ∑ z, ‖ψ z‖ ^ 2 = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq A] [DecidableEq B] in
/-- The energies of the normalized vectors with a given label are bounded below, and the form is at
least their infimum. -/
private theorem exists_label_energy (KA : Matrix A A ℂ) (p : A → Y) (β : Y) (hβ : ∃ a, p a = β) :
    ∃ e : ℝ, (∀ u : A → ℂ, (∀ a, u a ≠ 0 → p a = β) → e * ∑ a, ‖u a‖ ^ 2 ≤ form KA u) ∧
      ∀ c : ℝ, (∀ u : A → ℂ, (∀ a, u a ≠ 0 → p a = β) → ∑ a, ‖u a‖ ^ 2 = 1 → c ≤ form KA u) →
        c ≤ e := by
  classical
  obtain ⟨N, -, hN⟩ := exists_neg_mul_le_form KA
  set S : Set ℝ := {r | ∃ u : A → ℂ, (∀ a, u a ≠ 0 → p a = β) ∧ ∑ a, ‖u a‖ ^ 2 = 1 ∧
    form KA u = r} with hS
  have hbdd : BddBelow S := by
    refine ⟨-N, ?_⟩
    rintro r ⟨u, -, h1, rfl⟩
    have := hN u
    rwa [h1, mul_one] at this
  have hne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hβ
    refine ⟨_, Pi.single a 1, fun a' ha' ↦ ?_, ?_, rfl⟩
    · by_cases h : a' = a
      · rw [h, ha]
      · exact absurd (Pi.single_eq_of_ne h _) ha'
    · rw [Finset.sum_eq_single a (fun a' _ h ↦ by simp [Pi.single_eq_of_ne h]) (by simp)]
      simp
  refine ⟨sInf S, fun u hu ↦ ?_, fun c hc ↦ le_csInf hne ?_⟩
  · set s := ∑ a, ‖u a‖ ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases hs0.eq_or_lt with h0 | h0
    · have hu0 : u = 0 := funext fun a ↦ by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0.symm a
          (Finset.mem_univ a)
        simpa using this
      rw [← h0, hu0]
      simp [form]
    · have hr : ((√s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt h0.le]
      have h1 : sInf S ≤ form KA fun a ↦ (((√s)⁻¹ : ℝ) : ℂ) * u a := by
        refine csInf_le hbdd ⟨_, fun a ha ↦ hu a (right_ne_zero_of_mul ha), ?_, rfl⟩
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr]
        rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ h0.ne']
      rw [form_smul, hr, inv_mul_eq_div, le_div_iff₀ h0] at h1
      exact h1
  · rintro r ⟨u, hu, h1, rfl⟩
    exact hc u hu h1

/-- **The flux potential of one link.** Let `H = K_A ⊗ 1 + 1 ⊗ K_B + b` act on the functions on
`A × B`, and let the labels `p : A → Y` and `r : B → Y` be conserved by `K_A` and `K_B`. Let `b`
connect only matched configurations, `p(a) = r(b)`, and change the label. If the energy of every
function supported on matched configurations with `b ∈ C` is at least `E`, then there is a function
`f` of the label such that `H + f(p) - f(r)` has energy at least `E` on all functions supported on
`b ∈ C`. The potential is minus the least energy of `K_A` at a given label: a product function with
a definite label is a trial function for the matched configurations. -/
theorem exists_potential {KA : Matrix A A ℂ} {KB : Matrix B B ℂ}
    {b : Matrix (A × B) (A × B) ℂ} {p : A → Y} {r : B → Y} (hA : ∀ a a', KA a a' ≠ 0 → p a = p a')
    (hB : ∀ y y', KB y y' ≠ 0 → r y = r y')
    (hb : ∀ z z', b z z' ≠ 0 → p z.1 = r z.2 ∧ p z'.1 = r z'.2 ∧ p z.1 ≠ p z'.1) {C : B → Prop}
    {E : ℝ} (h : ∀ ψ : A × B → ℂ, (∀ z, ψ z ≠ 0 → C z.2 ∧ p z.1 = r z.2) →
      E * ∑ z, ‖ψ z‖ ^ 2 ≤ form (onLeft KA + onRight KB + b) ψ) :
    ∃ f : Y → ℝ, ∀ ψ : A × B → ℂ, (∀ z, ψ z ≠ 0 → C z.2) → E * ∑ z, ‖ψ z‖ ^ 2 ≤
      form (onLeft KA + onRight KB + b + diagonal fun z ↦ ((f (p z.1) - f (r z.2) : ℝ) : ℂ)) ψ := by
  classical
  obtain ⟨N, -, hN⟩ := exists_neg_mul_le_form KB
  choose e he1 he2 using fun β : {β // ∃ a, p a = β} ↦ exists_label_energy KA p β.1 β.2
  set f : Y → ℝ := fun β ↦ if hβ : ∃ a, p a = β then -e ⟨β, hβ⟩ else -(E + N) with hf
  -- the left part has nonnegative energy
  have hleft (u : A → ℂ) : 0 ≤ form KA u + ∑ a, f (p a) * ‖u a‖ ^ 2 := by
    have h1 : ∑ a, f (p a) * ‖u a‖ ^ 2 = ∑ β ∈ Finset.univ.image p,
        f β * ∑ a, ‖if p a = β then u a else 0‖ ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (p a) (fun β _ hβ ↦ by simp [Ne.symm hβ])
        (fun ha ↦ absurd (Finset.mem_image_of_mem p (Finset.mem_univ a)) ha)]
      simp
    rw [form_eq_sum_label hA, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun β hβ ↦ ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hβ
    have h2 := he1 ⟨β, a, ha⟩ (fun a ↦ if p a = β then u a else 0) fun a' ha' ↦ by
      by_contra h
      exact ha' (ite_eq_right h)
    have h3 : f β = -e ⟨β, a, ha⟩ := by rw [hf]; exact dite_eq_left ⟨a, ha⟩
    rw [h3]
    linarith
  -- the right part has energy at least `E`
  have hright (φ : B → ℂ) (hφ : ∀ y, φ y ≠ 0 → C y) :
      E * ∑ y, ‖φ y‖ ^ 2 ≤ form KB φ + ∑ y, -f (r y) * ‖φ y‖ ^ 2 := by
    have h1 (g : Y → ℝ) : ∑ y, g (r y) * ‖φ y‖ ^ 2 = ∑ β ∈ Finset.univ.image r,
        g β * ∑ y, ‖if r y = β then φ y else 0‖ ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single (r a) (fun β _ hβ ↦ by simp [Ne.symm hβ])
        (fun ha ↦ absurd (Finset.mem_image_of_mem r (Finset.mem_univ a)) ha)]
      simp
    have h0 := h1 fun _ ↦ E
    rw [← Finset.mul_sum] at h0
    rw [h0, h1 fun β ↦ -f β, form_eq_sum_label hB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    set φ' : B → ℂ := fun y ↦ if r y = β then φ y else 0 with hφ'
    have hφ'r (y) (hy : φ' y ≠ 0) : r y = β := by
      by_contra h
      exact hy (ite_eq_right h)
    have hφ'C (y) (hy : φ' y ≠ 0) : C y := hφ y fun h0 ↦ hy (by simp [hφ', h0])
    by_cases hβ : ∃ a, p a = β
    · have h3 : f β = -e ⟨β, hβ⟩ := by rw [hf]; exact dite_eq_left hβ
      rw [h3, neg_neg]
      -- the product trial function
      set s := ∑ y, ‖φ' y‖ ^ 2 with hs
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have key (u : A → ℂ) (hu : ∀ a, u a ≠ 0 → p a = β) (hu1 : ∑ a, ‖u a‖ ^ 2 = 1) :
          E * s ≤ form KA u * s + form KB φ' := by
        have h4 := h (fun z ↦ u z.1 * φ' z.2) fun z hz ↦
          ⟨hφ'C _ (right_ne_zero_of_mul hz),
            (hu _ (left_ne_zero_of_mul hz)).trans (hφ'r _ (right_ne_zero_of_mul hz)).symm⟩
        have h5 : ∑ z : A × B, ‖u z.1 * φ' z.2‖ ^ 2 = s := by
          rw [norm_sq_prod]
          simp only [norm_mul, mul_pow]
          simp only [← Finset.sum_mul, hu1, one_mul]
          rfl
        have h6 : form (onLeft KA) (fun z : A × B ↦ u z.1 * φ' z.2) = form KA u * s := by
          rw [form_onLeft, hs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [form, map_mul]
          rw [mul_comm _ (‖φ' y‖ ^ 2), ← Complex.re_ofReal_mul, Finset.mul_sum]
          refine congrArg Complex.re (Finset.sum_congr rfl fun a _ ↦ ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          ring
        have h7 : form (onRight KB) (fun z : A × B ↦ u z.1 * φ' z.2) = form KB φ' := by
          rw [form_onRight]
          have (a : A) : form KB (fun y ↦ u a * φ' y) = ‖u a‖ ^ 2 * form KB φ' := by
            simp only [form, map_mul]
            rw [← Complex.re_ofReal_mul, Finset.mul_sum]
            refine congrArg Complex.re (Finset.sum_congr rfl fun y _ ↦ ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            ring
          simp only [this]
          rw [← Finset.sum_mul, hu1, one_mul]
        have h8 : form b (fun z : A × B ↦ u z.1 * φ' z.2) = 0 := by
          rw [form_congr (N := 0) fun z z' hz hz' ↦ ?_]
          · simp [form]
          · by_contra hbz
            exact (hb z z' hbz).2.2 ((hu _ (left_ne_zero_of_mul hz)).trans
              (hu _ (left_ne_zero_of_mul hz')).symm)
        rw [form_add, form_add, h5, h6, h7, h8, add_zero] at h4
        exact h4
      rcases hs0.eq_or_lt with h0 | h0
      · have hφ0 : φ' = 0 := funext fun y ↦ by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0.symm y
            (Finset.mem_univ y)
          simpa using this
        rw [← h0, hφ0]
        simp [form]
      · have h4 := he2 ⟨β, hβ⟩ (E - form KB φ' / s) fun u hu hu1 ↦ by
          have := key u hu hu1
          rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h0]
          linarith
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h0] at h4
        linarith
    · have h3 : f β = -(E + N) := by rw [hf]; exact dite_eq_right hβ
      rw [h3, neg_neg]
      have := hN φ'
      linarith
  refine ⟨f, fun ψ hψ ↦ ?_⟩
  set M := onLeft KA + onRight KB + b + diagonal fun z : A × B ↦
    ((f (p z.1) - f (r z.2) : ℝ) : ℂ) with hM
  -- the Hamiltonian does not mix matched and mismatched configurations
  have hpres (z z' : A × B) (hz : M z z' ≠ 0) : p z.1 = r z.2 ↔ p z'.1 = r z'.2 := by
    by_cases h1 : b z z' = 0
    · by_cases h2 : z = z'
      · rw [h2]
      · rw [hM, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, h1, diagonal_apply_ne _ h2,
          add_zero, add_zero] at hz
        by_cases h3 : z.2 = z'.2
        · have h4 : z.1 ≠ z'.1 := fun h ↦ h2 (Prod.ext h h3)
          have h5 : KA z.1 z'.1 ≠ 0 := by simpa [onLeft, onRight, h3, h4] using hz
          rw [hA _ _ h5, h3]
        · have h4 : KB z.2 z'.2 ≠ 0 ∧ z.1 = z'.1 := by
            by_cases h5 : z.1 = z'.1
            · exact ⟨by simpa [onLeft, onRight, h3, h5] using hz, h5⟩
            · simp [onLeft, onRight, h3, h5] at hz
          rw [hB _ _ h4.1, h4.2]
    · exact iff_of_true (hb z z' h1).1 (hb z z' h1).2.1
  rw [form_eq_add hpres ψ, norm_sq_eq_add (P := fun z : A × B ↦ p z.1 = r z.2) ψ, mul_add]
  refine add_le_add ?_ ?_
  · -- matched configurations
    set χ : A × B → ℂ := fun z ↦ if p z.1 = r z.2 then ψ z else 0 with hχ
    have hχm (z) (hz : χ z ≠ 0) : p z.1 = r z.2 := by
      by_contra h
      exact hz (ite_eq_right h)
    refine (h χ fun z hz ↦ ⟨hψ z fun h0 ↦ hz (by simp [hχ, h0]), hχm z hz⟩).trans_eq ?_
    refine form_congr fun z z' hz _ ↦ ?_
    rw [hM, Matrix.add_apply _ (diagonal _), diagonal_apply]
    by_cases hzz : z = z'
    · rw [ite_eq_left hzz, hχm z hz]
      simp
    · rw [ite_eq_right hzz, add_zero]
  · -- mismatched configurations
    set χ : A × B → ℂ := fun z ↦ if p z.1 = r z.2 then 0 else ψ z with hχ
    have hχm (z) (hz : χ z ≠ 0) : p z.1 ≠ r z.2 := fun h ↦ hz (ite_eq_left h)
    have hχC (z) (hz : χ z ≠ 0) : C z.2 := hψ z fun h0 ↦ hz (by simp [hχ, h0])
    have h1 : form b χ = 0 := by
      rw [form_congr (N := 0) fun z z' hz _ ↦ ?_]
      · simp [form]
      · by_contra hbz
        exact hχm z hz (hb z z' hbz).1
    rw [hM, form_add, form_add, form_add, h1, add_zero, form_diagonal, form_onLeft, form_onRight]
    have h2 : ∑ z : A × B, (f (p z.1) - f (r z.2)) * ‖χ z‖ ^ 2 =
        ∑ y, ∑ a, f (p a) * ‖χ (a, y)‖ ^ 2 + ∑ a, ∑ y, -f (r y) * ‖χ (a, y)‖ ^ 2 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset B)), ← Finset.sum_add_distrib,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    have h3 : 0 ≤ ∑ y, (form KA (fun a ↦ χ (a, y)) + ∑ a, f (p a) * ‖χ (a, y)‖ ^ 2) :=
      Finset.sum_nonneg fun y _ ↦ hleft _
    have h4 : E * ∑ z, ‖χ z‖ ^ 2 ≤
        ∑ a, (form KB (fun y ↦ χ (a, y)) + ∑ y, -f (r y) * ‖χ (a, y)‖ ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ ↦ hright _ fun y hy ↦ hχC (a, y) hy
    rw [Finset.sum_add_distrib] at h3 h4
    rw [h2]
    linarith

end OneLink

/-! ### One cut of a system of sites -/

section Cut

variable {V D Y : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [DecidableEq Y]

omit [DecidableEq Y] in
/-- `LGT.FluxPotential.exists_potential` for a system of sites and the cut between a set of sites
`S` and its complement. -/
theorem exists_potential_of_cut {S : Finset V} {ML MR b : Matrix (V → D) (V → D) ℂ}
    (hML : IsSupportedOn (X := fun _ ↦ D) ML S) (hMR : IsSupportedOn (X := fun _ ↦ D) MR Sᶜ)
    {p r : (V → D) → Y} (hp : ∀ c c' : V → D, (∀ v ∈ S, c v = c' v) → p c = p c')
    (hr : ∀ c c' : V → D, (∀ v ∉ S, c v = c' v) → r c = r c')
    (hL : ∀ c c', ML c c' ≠ 0 → p c = p c') (hR : ∀ c c', MR c c' ≠ 0 → r c = r c')
    (hb : ∀ c c', b c c' ≠ 0 → p c = r c ∧ p c' = r c' ∧ p c ≠ p c') {C : (V → D) → Prop}
    (hC : ∀ c c' : V → D, (∀ v ∉ S, c v = c' v) → C c → C c') {E : ℝ}
    (h : ∀ ψ : (V → D) → ℂ, (∀ c, ψ c ≠ 0 → C c ∧ p c = r c) →
      E * ∑ c, ‖ψ c‖ ^ 2 ≤ form (ML + MR + b) ψ) :
    ∃ f : Y → ℝ, ∀ ψ : (V → D) → ℂ, (∀ c, ψ c ≠ 0 → C c) → E * ∑ c, ‖ψ c‖ ^ 2 ≤
      form (ML + MR + b + diagonal fun c ↦ ((f (p c) - f (r c) : ℝ) : ℂ)) ψ := by
  rcases isEmpty_or_nonempty (V → D) with hemp | ⟨⟨c₀⟩⟩
  · exact ⟨fun _ ↦ 0, fun ψ _ ↦ by simp [form]⟩
  set e := cutEquiv (fun _ : V ↦ D) S with he
  have hin (z) (v : V) (hv : v ∈ S) : e.symm z v = z.1 ⟨v, hv⟩ := cutEquiv_symm_apply_mem _ _ hv
  have hout (z) (v : V) (hv : v ∉ S) : e.symm z v = z.2 ⟨v, hv⟩ :=
    cutEquiv_symm_apply_not_mem _ _ hv
  -- representatives of the two parts
  set lc : _ → V → D := fun a ↦ e.symm (a, (e c₀).2) with hlc
  set rc : _ → V → D := fun y ↦ e.symm ((e c₀).1, y) with hrc
  have hl (z) (v : V) (hv : v ∈ S) : e.symm z v = lc z.1 v :=
    (hin z v hv).trans (hin (z.1, (e c₀).2) v hv).symm
  have hr' (z) (v : V) (hv : v ∉ S) : e.symm z v = rc z.2 v :=
    (hout z v hv).trans (hout ((e c₀).1, z.2) v hv).symm
  have hlo (a a') (v : V) (hv : v ∉ S) : lc a v = lc a' v :=
    (hout (a, (e c₀).2) v hv).trans (hout (a', (e c₀).2) v hv).symm
  have hro (y y') (v : V) (hv : v ∈ S) : rc y v = rc y' v :=
    (hin ((e c₀).1, y) v hv).trans (hin ((e c₀).1, y') v hv).symm
  have hKL : ML.submatrix e.symm e.symm = onLeft fun a a' ↦ ML (lc a) (lc a') := by
    ext z z'
    change ML (e.symm z) (e.symm z') = if z.2 = z'.2 then ML (lc z.1) (lc z'.1) else 0
    split_ifs with hz
    · exact hML.2 _ _ _ _ (hl z) (hl z') (fun v hv ↦ by rw [hout z v hv, hout z' v hv, hz])
        (hlo _ _)
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hz
      exact hML.1 _ _ ⟨v, v.2, by rwa [hout z v v.2, hout z' v v.2]⟩
  have hKR : MR.submatrix e.symm e.symm = onRight fun y y' ↦ MR (rc y) (rc y') := by
    ext z z'
    change MR (e.symm z) (e.symm z') = if z.1 = z'.1 then MR (rc z.2) (rc z'.2) else 0
    split_ifs with hz
    · exact hMR.2 _ _ _ _ (fun v hv ↦ hr' z v (Finset.mem_compl.1 hv))
        (fun v hv ↦ hr' z' v (Finset.mem_compl.1 hv))
        (fun v hv ↦ by
          have hv' : v ∈ S := by simpa using hv
          rw [hin z v hv', hin z' v hv', hz])
        fun v hv ↦ hro _ _ v (by simpa using hv)
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hz
      exact hMR.1 _ _ ⟨v, by simp [v.2], by rwa [hin z v v.2, hin z' v v.2]⟩
  have hpz (z) : p (e.symm z) = p (lc z.1) := hp _ _ (hl z)
  have hrz (z) : r (e.symm z) = r (rc z.2) := hr _ _ (hr' z)
  have hsum (ψ : (V → D) → ℂ) : ∑ z, ‖ψ (e.symm z)‖ ^ 2 = ∑ c, ‖ψ c‖ ^ 2 :=
    e.symm.sum_comp fun c ↦ ‖ψ c‖ ^ 2
  obtain ⟨f, hf⟩ := exists_potential (KA := fun a a' ↦ ML (lc a) (lc a'))
    (KB := fun y y' ↦ MR (rc y) (rc y')) (b := b.submatrix e.symm e.symm) (p := fun a ↦ p (lc a))
    (r := fun y ↦ r (rc y)) (C := fun y ↦ C (rc y)) (E := E) (fun a a' ↦ hL _ _)
    (fun y y' ↦ hR _ _) (fun z z' hz ↦ by
      obtain ⟨h1, h2, h3⟩ := hb _ _ hz
      rw [hpz, hrz] at h1 h2
      rw [hpz z, hpz z'] at h3
      exact ⟨h1, h2, h3⟩) fun ψ hψ ↦ by
        have h1 := h (fun c ↦ ψ (e c)) fun c hc ↦ by
          obtain ⟨h2, h3⟩ := hψ _ hc
          have h4 := hpz (e c)
          have h5 := hrz (e c)
          rw [e.symm_apply_apply] at h4 h5
          exact ⟨hC _ _ (fun v hv ↦ by rw [← hr' (e c) v hv, e.symm_apply_apply]) h2,
            h4.trans (h3.trans h5.symm)⟩
        rw [← hsum, ← form_submatrix e.symm] at h1
        simp only [Equiv.apply_symm_apply] at h1
        rw [← hKL, ← hKR]
        exact h1
  refine ⟨f, fun ψ hψ ↦ ?_⟩
  have h1 := hf (fun z ↦ ψ (e.symm z)) fun z hz ↦ hC _ _ (hr' z) (hψ _ hz)
  rw [hsum, ← hKL, ← hKR] at h1
  rw [← form_submatrix e.symm]
  refine h1.trans_eq (congrArg (fun M ↦ form M _) ?_)
  ext z z'
  simp only [Matrix.add_apply, submatrix_apply, diagonal_apply, e.symm.injective.eq_iff, hpz, hrz]

end Cut

/-! ### All links of a chain -/

section Chain

variable {L : ℕ} {D Y : Type*} [Fintype D] [DecidableEq D] [DecidableEq Y]

/-- **The constraint of a link**: the label `x_l` read at its left end equals the label `y_{l+1}`
read at its right end. -/
def Matched (x y : Fin (L + 1) → D → Y) (l : Fin L) (c : Fin (L + 1) → D) : Prop :=
  x l.castSucc (c l.castSucc) = y l.succ (c l.succ)

omit [Fintype D] [DecidableEq D] in
instance (x y : Fin (L + 1) → D → Y) (l : Fin L) (c : Fin (L + 1) → D) :
    Decidable (Matched x y l c) :=
  inferInstanceAs (Decidable (_ = _))

/-- **A term on a link of a constrained chain**: it acts on the two ends of the link, connects only
configurations that satisfy the constraint of the link, changes the label of the link, and keeps the
labels of the two neighbouring links. -/
structure IsLinkTerm (x y : Fin (L + 1) → D → Y) (l : Fin L)
    (b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ) : Prop where
  supported : IsSupportedOn (X := fun _ ↦ D) b {l.castSucc, l.succ}
  matched : ∀ c c', b c c' ≠ 0 → Matched x y l c ∧ Matched x y l c'
  left : ∀ c c', b c c' ≠ 0 → y l.castSucc (c l.castSucc) = y l.castSucc (c' l.castSucc)
  right : ∀ c c', b c c' ≠ 0 → x l.succ (c l.succ) = x l.succ (c' l.succ)
  ne : ∀ c c', b c c' ≠ 0 → x l.castSucc (c l.castSucc) ≠ x l.castSucc (c' l.castSucc)

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
/-- A term on a link leaves the digit of every other site unchanged. -/
theorem IsLinkTerm.apply_eq {x y : Fin (L + 1) → D → Y} {l : Fin L}
    {b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ} (hb : IsLinkTerm x y l b)
    {c c' : Fin (L + 1) → D} (h : b c c' ≠ 0) {v : Fin (L + 1)} (h1 : v ≠ l.castSucc)
    (h2 : v ≠ l.succ) : c v = c' v := by
  by_contra hne
  exact h (hb.supported.1 c c' ⟨v, by simp [h1, h2], hne⟩)

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
/-- A term on a link keeps the label `x` of every other link. -/
theorem IsLinkTerm.label_left_eq {x y : Fin (L + 1) → D → Y} {l : Fin L}
    {b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ} (hb : IsLinkTerm x y l b)
    {c c' : Fin (L + 1) → D} (h : b c c' ≠ 0) {v : Fin (L + 1)} (hv : v ≠ l.castSucc) :
    x v (c v) = x v (c' v) := by
  by_cases hv' : v = l.succ
  · rw [hv']
    exact hb.right c c' h
  · rw [hb.apply_eq h hv hv']

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
/-- A term on a link keeps the label `y` of every other link. -/
theorem IsLinkTerm.label_right_eq {x y : Fin (L + 1) → D → Y} {l : Fin L}
    {b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ} (hb : IsLinkTerm x y l b)
    {c c' : Fin (L + 1) → D} (h : b c c' ≠ 0) {v : Fin (L + 1)} (hv : v ≠ l.succ) :
    y v (c v) = y v (c' v) := by
  by_cases hv' : v = l.castSucc
  · rw [hv']
    exact hb.left c c' h
  · rw [hb.apply_eq h hv' hv]

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
/-- **A term on a link keeps all constraints.** -/
theorem IsLinkTerm.matched_iff {x y : Fin (L + 1) → D → Y} {l : Fin L}
    {b : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ} (hb : IsLinkTerm x y l b)
    {c c' : Fin (L + 1) → D} (h : b c c' ≠ 0) (l' : Fin L) :
    Matched x y l' c ↔ Matched x y l' c' := by
  by_cases hl : l' = l
  · rw [hl]
    exact iff_of_true (hb.matched c c' h).1 (hb.matched c c' h).2
  · rw [Matched, Matched, hb.label_left_eq h fun h' ↦ hl (Fin.castSucc_injective _ h'),
      hb.label_right_eq h fun h' ↦ hl (Fin.succ_injective _ h')]

/-- The potential of a link: `f` of the label read at the left end minus `f` of the label read at
the right end. It vanishes if the constraint of the link holds. -/
def linkPotential (x y : Fin (L + 1) → D → Y) (f : Y → ℝ) (l : Fin L) (c : Fin (L + 1) → D) : ℝ :=
  f (x l.castSucc (c l.castSucc)) - f (y l.succ (c l.succ))

omit [Fintype D] [DecidableEq D] [DecidableEq Y] in
theorem linkPotential_eq_zero {x y : Fin (L + 1) → D → Y} (f : Y → ℝ) {l : Fin L}
    {c : Fin (L + 1) → D} (h : Matched x y l c) : linkPotential x y f l c = 0 := by
  rw [linkPotential, h, sub_self]

omit [DecidableEq Y] in
/-- **Flux potentials.** Let `H = Σ_v ε_v + Σ_l b_l` be a Hamiltonian on an open chain, with real
functions `ε_v` of the digits and terms `b_l` on the links that keep the constraints
`x_l = y_{l+1}`. If `H` has energy at least `E` on the functions supported on the configurations
that satisfy all constraints, then there are functions `f_l` of the labels such that
`H + Σ_l (f_l(x_l) - f_l(y_{l+1}))` has energy at least `E` on all functions. The added terms act on
single sites and vanish if the constraints hold. -/
theorem exists_potentials {x y : Fin (L + 1) → D → Y} (ε : Fin (L + 1) → D → ℝ)
    {b : Fin L → Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ}
    (hb : ∀ l, IsLinkTerm x y l (b l)) {E : ℝ}
    (h : ∀ ψ : (Fin (L + 1) → D) → ℂ, (∀ c, ψ c ≠ 0 → ∀ l, Matched x y l c) →
      E * ∑ c, ‖ψ c‖ ^ 2 ≤
        form (diagonal (fun c ↦ ((∑ v, ε v (c v) : ℝ) : ℂ)) + ∑ l, b l) ψ) :
    ∃ f : Fin L → Y → ℝ, ∀ ψ : (Fin (L + 1) → D) → ℂ, E * ∑ c, ‖ψ c‖ ^ 2 ≤
      form (diagonal (fun c ↦ ((∑ v, ε v (c v) + ∑ l, linkPotential x y (f l) l c : ℝ) : ℂ)) +
        ∑ l, b l) ψ := by
  classical
  -- the constraints of the first `j` links are given up one after the other
  have key (j : ℕ) (hj : j ≤ L) : ∃ f : Fin L → Y → ℝ, ∀ ψ : (Fin (L + 1) → D) → ℂ,
      (∀ c, ψ c ≠ 0 → ∀ l : Fin L, j ≤ l.val → Matched x y l c) → E * ∑ c, ‖ψ c‖ ^ 2 ≤
        form (diagonal (fun c ↦ ((∑ v, ε v (c v) +
          ∑ l, (if l.val < j then linkPotential x y (f l) l c else 0) : ℝ) : ℂ)) + ∑ l, b l) ψ := by
    induction j with
    | zero =>
      refine ⟨fun _ _ ↦ 0, fun ψ hψ ↦ ?_⟩
      simpa using h ψ fun c hc l ↦ hψ c hc l (Nat.zero_le _)
    | succ j ih =>
      obtain ⟨f, hf⟩ := ih (by omega)
      set k : Fin L := ⟨j, hj⟩ with hk
      set S : Finset (Fin (L + 1)) := Finset.univ.filter fun v ↦ v.val ≤ j with hS
      have hmem (v : Fin (L + 1)) : v ∈ S ↔ v.val ≤ j := by simp [hS]
      set ML : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
        diagonal (fun c ↦ ((∑ v, (if v.val ≤ j then ε v (c v) else 0) +
          ∑ l, (if l.val < j then linkPotential x y (f l) l c else 0) : ℝ) : ℂ)) +
          ∑ l, if l.val < j then b l else 0 with hML
      set MR : Matrix (Fin (L + 1) → D) (Fin (L + 1) → D) ℂ :=
        diagonal (fun c ↦ ((∑ v, (if v.val ≤ j then 0 else ε v (c v)) : ℝ) : ℂ)) +
          ∑ l, if j < l.val then b l else 0 with hMR
      have hsplit : diagonal (fun c ↦ ((∑ v, ε v (c v) +
          ∑ l, (if l.val < j then linkPotential x y (f l) l c else 0) : ℝ) : ℂ)) + ∑ l, b l =
            ML + MR + b k := by
        have h1 : ∑ l, b l = (∑ l, if l.val < j then b l else 0) +
            (∑ l, if j < l.val then b l else 0) + b k := by
          have h2 : b k = ∑ l, if l = k then b l else 0 := by simp
          rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hlk : l = k ↔ l.val = j := Fin.ext_iff
          rcases lt_trichotomy l.val j with h3 | h3 | h3
          · simp [h3, h3.ne, hlk, h3.not_gt]
          · simp [h3, hlk]
          · simp [h3, h3.ne', hlk, h3.not_gt]
        rw [h1, hML, hMR]
        have h2 : (diagonal (fun c : Fin (L + 1) → D ↦ ((∑ v, ε v (c v) +
            ∑ l, (if l.val < j then linkPotential x y (f l) l c else 0) : ℝ) : ℂ))) =
              diagonal (fun c ↦ ((∑ v, (if v.val ≤ j then ε v (c v) else 0) +
                ∑ l, (if l.val < j then linkPotential x y (f l) l c else 0) : ℝ) : ℂ)) +
                diagonal fun c ↦ ((∑ v, (if v.val ≤ j then 0 else ε v (c v)) : ℝ) : ℂ) := by
          rw [diagonal_add]
          refine congrArg diagonal (funext fun c ↦ ?_)
          rw [← Complex.ofReal_add]
          congr 1
          rw [add_right_comm, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
        rw [h2]
        abel
      have hLsupp : IsSupportedOn (X := fun _ ↦ D) ML S := by
        refine (supportedOperators (fun _ : Fin (L + 1) ↦ D) S).add_mem
          (diagonal_mem_supportedOperators (X := fun _ ↦ D) fun c c' hcc ↦ ?_)
          (Subalgebra.sum_mem _ fun l _ ↦ ?_)
        · congr 2
          · refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs with hv
            · rw [hcc v ((hmem v).2 hv)]
            · rfl
          · refine Finset.sum_congr rfl fun l _ ↦ ?_
            split_ifs with hl
            · rw [linkPotential, linkPotential, hcc _ ((hmem _).2 (by simpa using hl.le)),
                hcc _ ((hmem _).2 (by simpa using hl))]
            · rfl
        · split_ifs with hl
          · refine (hb l).supported.mono fun v hv ↦ (hmem v).2 ?_
            rcases Finset.mem_insert.1 hv with rfl | hv
            · simpa using hl.le
            · rw [Finset.mem_singleton.1 hv]
              simpa using hl
          · exact Subalgebra.zero_mem _
      have hRsupp : IsSupportedOn (X := fun _ ↦ D) MR Sᶜ := by
        refine (supportedOperators (fun _ : Fin (L + 1) ↦ D) Sᶜ).add_mem
          (diagonal_mem_supportedOperators (X := fun _ ↦ D) fun c c' hcc ↦ ?_)
          (Subalgebra.sum_mem _ fun l _ ↦ ?_)
        · congr 1
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with hv
          · rfl
          · rw [hcc v (Finset.mem_compl.2 (mt (hmem v).1 hv))]
        · split_ifs with hl
          · refine (hb l).supported.mono fun v hv ↦ Finset.mem_compl.2 (mt (hmem v).1 ?_)
            rcases Finset.mem_insert.1 hv with rfl | hv
            · simpa using hl
            · rw [Finset.mem_singleton.1 hv, Fin.val_succ]
              omega
          · exact Subalgebra.zero_mem _
      have hkS : k.castSucc ∈ S := (hmem _).2 (by simp [hk])
      have hkS' : k.succ ∉ S := mt (hmem _).1 (by simp [hk])
      -- a nonzero entry of a sum of terms on links
      have hentry {P : Fin L → Prop} [DecidablePred P] {d : (Fin (L + 1) → D) → ℂ}
          {c c' : Fin (L + 1) → D} (hcc : (diagonal d + ∑ l, if P l then b l else 0) c c' ≠ 0) :
          c = c' ∨ ∃ l, P l ∧ b l c c' ≠ 0 := by
        by_contra hne
        push Not at hne
        refine hcc ?_
        rw [Matrix.add_apply, diagonal_apply_ne _ hne.1, zero_add, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        split_ifs with hl
        · exact hne.2 l hl
        · rfl
      obtain ⟨f₀, hf₀⟩ := exists_potential_of_cut (S := S) (b := b k) (E := E)
        (p := fun c ↦ x k.castSucc (c k.castSucc)) (r := fun c ↦ y k.succ (c k.succ))
        (C := fun c ↦ ∀ l : Fin L, j < l.val → Matched x y l c) hLsupp hRsupp
        (fun c c' hcc ↦ by simp only [hcc _ hkS]) (fun c c' hcc ↦ by simp only [hcc _ hkS'])
        (fun c c' hcc ↦ by
          rcases hentry hcc with rfl | ⟨l, hl, hbl⟩
          · rfl
          · exact (hb l).label_left_eq hbl fun h' ↦ hl.ne (congrArg Fin.val h').symm)
        (fun c c' hcc ↦ by
          rcases hentry hcc with rfl | ⟨l, hl, hbl⟩
          · rfl
          · exact (hb l).label_right_eq hbl fun h' ↦
              hl.ne (by simpa [hk] using congrArg Fin.val h'))
        (fun c c' hcc ↦ ⟨((hb k).matched c c' hcc).1, ((hb k).matched c c' hcc).2,
          (hb k).ne c c' hcc⟩)
        (fun c c' hcc hc l hl ↦ by
          have h1 : l.castSucc ∉ S := mt (hmem _).1 (by simpa using hl)
          have h2 : l.succ ∉ S := mt (hmem _).1 (by rw [Fin.val_succ]; omega)
          have h3 := hc l hl
          rwa [Matched, hcc _ h1, hcc _ h2] at h3)
        (fun ψ hψ ↦ by
          rw [← hsplit]
          refine hf ψ fun c hc l hl ↦ ?_
          rcases hl.eq_or_lt with h1 | h1
          · rw [show l = k from Fin.ext h1.symm]
            exact (hψ c hc).2
          · exact (hψ c hc).1 l h1)
      refine ⟨Function.update f k f₀, fun ψ hψ ↦ ?_⟩
      refine (hf₀ ψ fun c hc l hl ↦ hψ c hc l hl).trans_eq (congrArg (fun M ↦ form M ψ) ?_)
      rw [← hsplit, add_right_comm, diagonal_add]
      congr 1
      refine congrArg diagonal (funext fun c ↦ ?_)
      rw [← Complex.ofReal_add]
      congr 1
      rw [add_assoc]
      congr 1
      have h2 : f₀ (x k.castSucc (c k.castSucc)) - f₀ (y k.succ (c k.succ)) =
          ∑ l, if l = k then linkPotential x y f₀ l c else 0 := by simp [linkPotential]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlk : l = k ↔ l.val = j := Fin.ext_iff
      rcases lt_trichotomy l.val j with h3 | h3 | h3
      · have h4 : l ≠ k := fun h' ↦ h3.ne (hlk.1 h')
        simp [h3, h4, h3.trans (Nat.lt_succ_self j)]
      · rw [hlk.2 h3]
        simp [hk]
      · have h4 : l ≠ k := fun h' ↦ h3.ne' (hlk.1 h')
        simp [h4, h3.not_gt, Nat.not_lt.2 h3]
  obtain ⟨f, hf⟩ := key L le_rfl
  refine ⟨f, fun ψ ↦ ?_⟩
  simpa using hf ψ fun c _ l hl ↦ absurd l.isLt (not_lt.2 hl)

end Chain

end FluxPotential

end LGT
