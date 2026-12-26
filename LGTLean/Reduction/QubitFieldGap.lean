/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ClusterMatrixGap

/-!
# Qubits in a field of any direction

Qubits at the sites of a finite set `E`, in the basis of the configurations `g : E → {±1}`, with the
flips `X_e` and the signs `Z_e`, and the Hamiltonian

`H = -a Σ_e X_e - h Σ_e Z_e - b Σ_p ∏_{e ∈ P p} Z_e - J Σ_v ∏_{e ∈ Q v} X_e`.

* `LGT.QubitField.tens` — products of one-site operators, with `LGT.QubitField.tens_mul_tens`.
* `LGT.QubitField.exists_gap` — **let every set `P p`, `Q v` have at most four sites, and every site
  be in at most `n` of them. If `24 e n (|b| + |J|) < √(a² + h²)`, then `H` has one ground state,
  and all other energies are higher by at least `√(a² + h²)`.** The real numbers `a` and `h` have
  any signs, and the bound does not depend on the number of the sites.

*Proof.* The same rotation at every site turns `-a X - h Z` into `√(a² + h²) diag(-1, 1)`; the
products of `Z_e` and of `X_e` remain products of one-site operators on the same sites, and the sums
of the absolute values in their columns are at most four. The theorem on weakly coupled systems
`LGT.ClusterAlgebra.IsClusterSystem.exists_isGapped` applies.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

noncomputable section

namespace LGT.QubitField

variable {E α β γ : Type*} [Fintype E] [DecidableEq E]

/-! ### Products of one-site operators -/

/-- The product of the one-site operators `A e`. -/
def tens (A : E → Matrix α β ℝ) : Matrix (E → α) (E → β) ℝ := .of fun x y ↦ ∏ e, A e (x e) (y e)

omit [DecidableEq E] in
theorem tens_apply (A : E → Matrix α β ℝ) (x : E → α) (y : E → β) :
    tens A x y = ∏ e, A e (x e) (y e) := rfl

theorem tens_mul_tens [Fintype β] (A : E → Matrix α β ℝ) (B : E → Matrix β γ ℝ) :
    tens A * tens B = tens fun e ↦ A e * B e := by
  ext x y
  simp only [Matrix.mul_apply, tens_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun e b ↦ A e (x e) b * B e b (y e)).symm

omit [DecidableEq E] in
theorem tens_transpose (A : E → Matrix α β ℝ) : (tens A)ᵀ = tens fun e ↦ (A e)ᵀ := rfl

omit [DecidableEq E] in
theorem tens_one [DecidableEq α] : tens (fun _ : E ↦ (1 : Matrix α α ℝ)) = 1 := by
  ext x y
  rw [tens_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ e) (Matrix.one_apply_ne he)

/-- The operator `M` at the sites of `S`. -/
def onSites [DecidableEq α] (S : Finset E) (M : Matrix α α ℝ) (e : E) : Matrix α α ℝ :=
  if e ∈ S then M else 1

/-- **A product over the sites of `S` acts on these sites**, with columns bounded by `k ^ |S|`. -/
theorem isLocalKernel_tens [Fintype α] [DecidableEq α] (S : Finset E) {M : Matrix α α ℝ} {k : ℝ}
    (hM : ∀ y, ∑ x, |M x y| ≤ k) (c : ℝ) :
    ClusterAlgebra.IsLocalKernel (fun l l' ↦ ((c * tens (onSites S M) l l' : ℝ) : ℂ)) S
      (|c| * k ^ S.card) where
  eq_of_ne_zero l l' h e he := by
    by_contra h1
    refine h ?_
    rw [tens_apply, prod_eq_zero (mem_univ e), mul_zero, Complex.ofReal_zero]
    rw [onSites, ite_eq_right he, Matrix.one_apply_ne h1]
  update l l' e he hl z := by
    simp only [tens_apply]
    congr 2
    refine prod_congr rfl fun e' _ ↦ ?_
    by_cases h : e' = e
    · subst h
      rw [Function.update_self, Function.update_self, onSites, ite_eq_right he, hl,
        Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  sum_le l' := by
    have h1 : ∀ e, ∑ x, |onSites S M e x (l' e)| ≤ if e ∈ S then k else 1 := fun e ↦ by
      unfold onSites
      split_ifs
      · exact hM _
      · refine le_of_eq ?_
        rw [sum_eq_single (l' e) (fun x _ hx ↦ by rw [Matrix.one_apply_ne hx, abs_zero])
          fun h ↦ absurd (mem_univ _) h, Matrix.one_apply_eq, abs_one]
    calc ∑ l, ‖((c * tens (onSites S M) l l' : ℝ) : ℂ)‖ =
          |c| * ∑ l : E → α, ∏ e, |onSites S M e (l e) (l' e)| := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, tens_apply, abs_prod]
      _ = |c| * ∏ e, ∑ x, |onSites S M e x (l' e)| := by
          rw [Fintype.prod_sum fun e x ↦ |onSites S M e x (l' e)|]
      _ ≤ |c| * ∏ e, if e ∈ S then k else 1 := mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun e _ ↦ sum_nonneg fun x _ ↦ abs_nonneg _) fun e _ ↦ h1 e)
            (abs_nonneg c)
      _ = _ := by rw [prod_ite_mem, univ_inter, prod_const]

/-! ### One qubit -/

/-- The flip. -/
def flipX : Matrix ℤˣ ℤˣ ℝ := .of fun x y ↦ if y = -x then 1 else 0

/-- The sign. -/
def signZ : Matrix ℤˣ ℤˣ ℝ := diagonal fun x ↦ ((x : ℤ) : ℝ)

/-- The rotation with the columns `(c, s)` and `(-s, c)`. -/
def rot (c s : ℝ) : Matrix ℤˣ (ZMod 2) ℝ :=
  .of fun x k ↦ if k = 0 then (if x = 1 then c else s) else if x = 1 then -s else c

/-- A symmetric matrix `(p, q; q, -p)`. -/
def refl (p q : ℝ) : Matrix (ZMod 2) (ZMod 2) ℝ :=
  .of fun k k' ↦ if k = k' then (if k = 0 then p else -p) else q

theorem sum_units (f : ℤˣ → ℝ) : ∑ x, f x = f 1 + f (-1) := by
  rw [show (univ : Finset ℤˣ) = {1, -1} from rfl, sum_pair (by decide)]

theorem sum_two (f : ZMod 2 → ℝ) : ∑ k, f k = f 0 + f 1 := Fin.sum_univ_two f

theorem two_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by revert k; decide

theorem rot_transpose_mul {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : (rot c s)ᵀ * rot c s = 1 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (-1 : ℤˣ) ≠ 1 := by decide
  ext k k'
  rw [Matrix.mul_apply, sum_units]
  rcases two_cases k with rfl | rfl <;> rcases two_cases k' with rfl | rfl <;>
    simp [rot, h01, h01.symm, h11] <;> nlinarith

theorem rot_mul_transpose {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : rot c s * (rot c s)ᵀ = 1 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (-1 : ℤˣ) ≠ 1 := by decide
  ext x x'
  rw [Matrix.mul_apply, sum_two]
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or x' with rfl | rfl <;>
    simp [rot, h01, h11, h11.symm] <;> nlinarith

theorem rot_signZ (c s : ℝ) :
    (rot c s)ᵀ * signZ * rot c s = refl (c ^ 2 - s ^ 2) (-(2 * c * s)) := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (-1 : ℤˣ) ≠ 1 := by decide
  ext k k'
  rw [Matrix.mul_apply, sum_units]
  simp only [signZ, Matrix.mul_diagonal]
  rcases two_cases k with rfl | rfl <;> rcases two_cases k' with rfl | rfl <;>
    simp [rot, refl, h01, h01.symm, h11] <;> ring

theorem rot_flipX (c s : ℝ) :
    (rot c s)ᵀ * flipX * rot c s = refl (2 * c * s) (c ^ 2 - s ^ 2) := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (-1 : ℤˣ) ≠ 1 := by decide
  ext k k'
  rw [Matrix.mul_apply, sum_units, Matrix.mul_apply, Matrix.mul_apply, sum_units, sum_units]
  rcases two_cases k with rfl | rfl <;> rcases two_cases k' with rfl | rfl <;>
    simp [rot, refl, flipX, h01, h01.symm, h11, h11.symm] <;> ring

theorem sum_refl_le {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) (k' : ZMod 2) :
    ∑ k, |refl p q k k'| ≤ √2 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h1 : |p| + |q| ≤ √2 := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_abs p, sq_abs q, sq_nonneg (|p| - |q|)]
  rw [sum_two]
  rcases two_cases k' with rfl | rfl <;> simp [refl, h01, h01.symm] <;> linarith

/-- The angle: half of the direction of the field. -/
theorem exists_rotation (a h : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    h = √(a ^ 2 + h ^ 2) * (c ^ 2 - s ^ 2) ∧ a = √(a ^ 2 + h ^ 2) * (2 * c * s) := by
  set z : ℂ := ⟨h, a⟩ with hz
  have hn : ‖z‖ = √(a ^ 2 + h ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  refine ⟨Real.cos (z.arg / 2), Real.sin (z.arg / 2), Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [← hn, ← Real.cos_two_mul', mul_div_cancel₀ _ two_ne_zero, Complex.norm_mul_cos_arg]
  · have h1 : 2 * Real.cos (z.arg / 2) * Real.sin (z.arg / 2) = Real.sin z.arg := by
      rw [mul_right_comm, ← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [← hn, h1, Complex.norm_mul_sin_arg]

/-! ### The Hamiltonian -/

section Hamiltonian

variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]

/-- **Qubits in a field**, `-a Σ X_e - h Σ Z_e - b Σ_p ∏_{P p} Z_e - J Σ_v ∏_{Q v} X_e`. -/
def fieldMatrix (P : I₁ → Finset E) (Q : I₂ → Finset E) (a h b J : ℝ) :
    Matrix (E → ℤˣ) (E → ℤˣ) ℝ :=
  -(a • ∑ e, tens (onSites {e} flipX) + h • ∑ e, tens (onSites {e} signZ) +
    b • ∑ p, tens (onSites (P p) signZ) + J • ∑ v, tens (onSites (Q v) flipX))

variable (E) in
/-- The rotation of all sites. -/
def rotAll (c s : ℝ) : Matrix (E → ℤˣ) (E → ZMod 2) ℝ := tens fun _ ↦ rot c s

theorem rotAll_transpose_mul {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (rotAll E c s)ᵀ * rotAll E c s = 1 := by
  rw [rotAll, tens_transpose, tens_mul_tens, ← tens_one]
  exact congrArg tens (funext fun _ ↦ rot_transpose_mul h)

theorem rotAll_mul_transpose {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    rotAll E c s * (rotAll E c s)ᵀ = 1 := by
  rw [rotAll, tens_transpose, tens_mul_tens, ← tens_one]
  exact congrArg tens (funext fun _ ↦ rot_mul_transpose h)

/-- The rotation of a product over the sites of `S`. -/
theorem rotAll_onSites {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (S : Finset E) (M : Matrix ℤˣ ℤˣ ℝ) :
    (rotAll E c s)ᵀ * tens (onSites S M) * rotAll E c s =
      tens (onSites S ((rot c s)ᵀ * M * rot c s)) := by
  rw [rotAll, tens_transpose, tens_mul_tens, tens_mul_tens]
  refine congrArg tens (funext fun e ↦ ?_)
  unfold onSites
  split_ifs
  · rfl
  · rw [Matrix.mul_one, rot_transpose_mul h]

omit [Fintype E] in
theorem onSites_apply_diag (e e' : E) (M : Matrix (ZMod 2) (ZMod 2) ℝ) (k : ZMod 2) :
    onSites {e} M e' k k = if e' = e then M k k else 1 := by
  unfold onSites
  by_cases h : e' = e <;> simp [h]

/-- The sum of the diagonal terms: `-ρ` for every site and `2 ρ` for every excited one. -/
theorem sum_tens_refl (ρ : ℝ) (l l' : E → ZMod 2) :
    -(ρ * ∑ e, tens (onSites {e} (refl 1 0)) l l') =
      if l = l' then 2 * ρ * ClusterAlgebra.size l - ρ * Fintype.card E else 0 := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  split_ifs with h
  · subst h
    have h1 : ∀ e, tens (onSites {e} (refl 1 0)) l l = 1 - 2 * if l e ≠ 0 then 1 else 0 :=
      fun e ↦ by
        rw [tens_apply, prod_eq_single e (fun e' _ he ↦ by
          rw [onSites_apply_diag, ite_eq_right he]) fun h ↦ absurd (mem_univ e) h,
          onSites_apply_diag, ite_eq_left rfl]
        rcases two_cases (l e) with h2 | h2 <;> rw [h2] <;> simp [refl, h01]
        norm_num
    simp only [h1]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, ClusterAlgebra.size, excited, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
    ring
  · rw [sum_eq_zero fun e _ ↦ ?_, mul_zero, neg_zero]
    obtain ⟨e', he'⟩ := Function.ne_iff.1 h
    refine prod_eq_zero (mem_univ e') ?_
    unfold onSites
    split_ifs
    · simp [refl, he']
    · exact Matrix.one_apply_ne he'

/-- One factor taken out of the product. -/
theorem tens_onSites_singleton {κ : Type*} [DecidableEq κ] (e : E) (M : Matrix κ κ ℝ)
    (l l' : E → κ) : tens (onSites {e} M) l l' =
      M (l e) (l' e) * ∏ e' ∈ univ.erase e, (1 : Matrix κ κ ℝ) (l e') (l' e') := by
  rw [tens_apply, ← mul_prod_erase _ _ (mem_univ e)]
  congr 1
  · simp [onSites]
  · exact prod_congr rfl fun e' he ↦ by simp [onSites, ne_of_mem_erase he]

/-- **The rotated Hamiltonian**, up to a constant: a multiple of the number of excited sites, and
products of rotated operators on the same sites. -/
theorem conj_fieldMatrix_apply (P : I₁ → Finset E) (Q : I₂ → Finset E) {a h b J c s ρ : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hh : h = ρ * (c ^ 2 - s ^ 2)) (ha : a = ρ * (2 * c * s))
    (l l' : E → ZMod 2) :
    ((rotAll E c s)ᵀ * fieldMatrix P Q a h b J * rotAll E c s) l l' +
        (if l = l' then ρ * Fintype.card E else 0) =
      (if l = l' then 2 * ρ * ClusterAlgebra.size l else 0) +
        (∑ p, -b * tens (onSites (P p) (refl (c ^ 2 - s ^ 2) (-(2 * c * s)))) l l' +
          ∑ v, -J * tens (onSites (Q v) (refl (2 * c * s) (c ^ 2 - s ^ 2))) l l') := by
  have h1 : (rotAll E c s)ᵀ * fieldMatrix P Q a h b J * rotAll E c s =
      -(a • ∑ e, tens (onSites {e} (refl (2 * c * s) (c ^ 2 - s ^ 2))) +
        h • ∑ e, tens (onSites {e} (refl (c ^ 2 - s ^ 2) (-(2 * c * s)))) +
        b • ∑ p, tens (onSites (P p) (refl (c ^ 2 - s ^ 2) (-(2 * c * s)))) +
        J • ∑ v, tens (onSites (Q v) (refl (2 * c * s) (c ^ 2 - s ^ 2)))) := by
    simp only [fieldMatrix, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, rotAll_onSites hcs,
      rot_signZ, rot_flipX]
  have h2 : a * ∑ e, tens (onSites {e} (refl (2 * c * s) (c ^ 2 - s ^ 2))) l l' +
      h * ∑ e, tens (onSites {e} (refl (c ^ 2 - s ^ 2) (-(2 * c * s)))) l l' =
        ρ * ∑ e, tens (onSites {e} (refl 1 0)) l l' := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [tens_onSites_singleton]
    have h3 : a * refl (2 * c * s) (c ^ 2 - s ^ 2) (l e) (l' e) +
        h * refl (c ^ 2 - s ^ 2) (-(2 * c * s)) (l e) (l' e) = ρ * refl 1 0 (l e) (l' e) := by
      have h4 : (2 * c * s) ^ 2 + (c ^ 2 - s ^ 2) ^ 2 = 1 := by
        have : (2 * c * s) ^ 2 + (c ^ 2 - s ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
        rw [this, hcs, one_pow]
      simp only [refl, of_apply]
      rw [ha, hh]
      split_ifs
      · linear_combination ρ * h4
      · linear_combination -ρ * h4
      · ring
    linear_combination (∏ e' ∈ univ.erase e, (1 : Matrix (ZMod 2) (ZMod 2) ℝ) (l e') (l' e')) * h3
  have h3 := sum_tens_refl ρ l l'
  rw [h1]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [h2, neg_add, neg_add, h3, ← mul_sum, ← mul_sum]
  split_ifs <;> ring

/-- The rotated products of `Z_e` and of `X_e`. -/
def rotatedKernel (P : I₁ → Finset E) (Q : I₂ → Finset E) (b J c s : ℝ) :
    I₁ ⊕ I₂ → (E → ZMod 2) → (E → ZMod 2) → ℂ
  | .inl p => fun l l' ↦
      ((-b * tens (onSites (P p) (refl (c ^ 2 - s ^ 2) (-(2 * c * s)))) l l' : ℝ) : ℂ)
  | .inr v => fun l l' ↦
      ((-J * tens (onSites (Q v) (refl (2 * c * s) (c ^ 2 - s ^ 2))) l l' : ℝ) : ℂ)

open ClusterAlgebra in
/-- **The rotated system is weakly coupled.** -/
theorem isClusterSystem_rotated {P : I₁ → Finset E} {Q : I₂ → Finset E} {b J c s ρ : ℝ} {n : ℕ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hP : ∀ p, (P p).card ≤ 4) (hQ : ∀ v, (Q v).card ≤ 4)
    (hn : ∀ e, (univ.filter fun p ↦ e ∈ P p).card + (univ.filter fun v ↦ e ∈ Q v).card ≤ n)
    (hρ : 24 * Real.exp 1 * n * (|b| + |J|) < ρ) :
    IsClusterSystem (fun l : E → ZMod 2 ↦ 2 * ρ * size l)
      (fun i ↦ ofKernel (rotatedKernel P Q b J c s i)) (Sum.elim P Q) (fun _ ↦ True)
      (4 * (|b| + |J|)) (2 * ρ) n 4 := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  have h4 : (2 * c * s) ^ 2 + (c ^ 2 - s ^ 2) ^ 2 = 1 := by
    have : (2 * c * s) ^ 2 + (c ^ 2 - s ^ 2) ^ 2 = (c ^ 2 + s ^ 2) ^ 2 := by ring
    rw [this, hcs, one_pow]
  have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hpow : ∀ k ≤ 4, √2 ^ k ≤ 4 := fun k hk ↦ by
    refine (pow_le_pow_right₀ h2 hk).trans (le_of_eq ?_)
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb0 := abs_nonneg b
  have hJ0 := abs_nonneg J
  refine ⟨fun l A hA ↦ ?_, ?_, ?_, fun e ↦ ?_, trivial, fun _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ ↦ trivial, fun _ _ ↦ le_rfl, by linarith, by norm_num, by positivity, by
      push_cast; nlinarith⟩
  · have h1 : size l = size (restrict A l) + size (restrict Aᶜ l) := by
      rw [size, size, size, excited_restrict, excited_restrict, ← Nat.cast_add, inter_comm,
        inter_comm Aᶜ, ← card_union_of_disjoint (disjoint_left.2 fun e h3 h4 ↦
          mem_compl.1 (mem_inter.1 h4).2 (mem_inter.1 h3).2), ← inter_union_distrib_left,
        union_compl, inter_univ]
    rw [h1]
    ring
  · rintro (p | v)
    · have h1 := (isLocalKernel_tens (P p) (sum_refl_le (p := c ^ 2 - s ^ 2) (q := -(2 * c * s))
        (by linarith)) (-b)).isLocalTerm
      exact ⟨fun φ ↦ (h1.norm_le φ).trans (mul_le_mul_of_nonneg_right (by
        rw [abs_neg]
        nlinarith [hpow _ (hP p)]) (norm_nonneg _)), h1.mul, h1.atSite⟩
    · have h1 := (isLocalKernel_tens (Q v) (sum_refl_le (p := 2 * c * s) (q := c ^ 2 - s ^ 2)
        h4) (-J)).isLocalTerm
      exact ⟨fun φ ↦ (h1.norm_le φ).trans (mul_le_mul_of_nonneg_right (by
        rw [abs_neg]
        nlinarith [hpow _ (hQ v)]) (norm_nonneg _)), h1.mul, h1.atSite⟩
  · rintro (p | v)
    exacts [hP p, hQ v]
  · refine le_trans (le_of_eq ?_) (hn e)
    simp only [card_filter, Fintype.sum_sum_type]
    rfl

open ClusterAlgebra ManyBody in
/-- **One ground state and a gap**, uniformly in the number of sites. See the module docstring. -/
theorem exists_gap {P : I₁ → Finset E} {Q : I₂ → Finset E} {a h b J : ℝ} {n : ℕ}
    (hP : ∀ p, (P p).card ≤ 4) (hQ : ∀ v, (Q v).card ≤ 4)
    (hn : ∀ e, (univ.filter fun p ↦ e ∈ P p).card + (univ.filter fun v ↦ e ∈ Q v).card ≤ n)
    (hsmall : 24 * Real.exp 1 * n * (|b| + |J|) < √(a ^ 2 + h ^ 2)) :
    ∃ (E₀ : ℝ) (Ω : (E → ℤˣ) → ℂ), Ω ≠ 0 ∧
      (fieldMatrix P Q a h b J).map ((↑) : ℝ → ℂ) *ᵥ Ω = (E₀ : ℂ) • Ω ∧
      ∀ φ, φ ≠ 0 → ∀ μ : ℂ, (fieldMatrix P Q a h b J).map ((↑) : ℝ → ℂ) *ᵥ φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + √(a ^ 2 + h ^ 2) ≤ x) := by
  obtain ⟨c, s, hcs, hh, ha⟩ := exists_rotation a h
  set ρ := √(a ^ 2 + h ^ 2) with hρ
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hsmall
  have hsys := isClusterSystem_rotated (P := P) (Q := Q) (b := b) (J := J) hcs hP hQ hn hsmall
  set H := (fieldMatrix P Q a h b J).map ((↑) : ℝ → ℂ) with hH
  set R : Matrix (E → ℤˣ) (E → ZMod 2) ℂ := (rotAll E c s).map ((↑) : ℝ → ℂ) with hR
  have hmap : ∀ {X Y Z : Type _} [Fintype Y] (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ),
      A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = (A * B).map ((↑) : ℝ → ℂ) :=
    fun A B ↦ (Matrix.map_mul (f := Complex.ofRealHom)).symm
  have hone : ∀ {X : Type _} [DecidableEq X], (1 : Matrix X X ℝ).map ((↑) : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have hRR : Rᵀ * R = 1 := by
    rw [hR, ← Matrix.transpose_map, hmap, rotAll_transpose_mul hcs, hone]
  have hRR' : R * Rᵀ = 1 := by
    rw [hR, ← Matrix.transpose_map, hmap, rotAll_mul_transpose hcs, hone]
  -- the rotated matrix, shifted by a constant
  set k : ℝ := ρ * Fintype.card E with hk
  set M : Matrix (E → ZMod 2) (E → ZMod 2) ℂ := Rᵀ * H * R + (k : ℂ) • 1 with hM
  have hMapp : ∀ l l', M l l' = ((if l = l' then 2 * ρ * size l else 0 : ℝ) : ℂ) +
      ∑ i, rotatedKernel P Q b J c s i l l' := fun l l' ↦ by
    have h1 := congrArg ((↑) : ℝ → ℂ)
      (conj_fieldMatrix_apply P Q (b := b) (J := J) hcs hh ha l l')
    have h2 : (Rᵀ * H * R) l l' =
        (((rotAll E c s)ᵀ * fieldMatrix P Q a h b J * rotAll E c s) l l' : ℝ) := by
      rw [hR, hH, ← Matrix.transpose_map, hmap, hmap, Matrix.map_apply]
    rw [hM, Matrix.add_apply, h2, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_sum_type]
    simp only [rotatedKernel]
    push_cast at h1 ⊢
    rw [← h1, hk]
    congr 1
    split_ifs <;> simp
  have hsymm : (fieldMatrix P Q a h b J)ᵀ = fieldMatrix P Q a h b J := by
    have hX : flipXᵀ = flipX := by
      ext x y
      simp only [flipX, transpose_apply, of_apply]
      exact if_congr ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩ rfl rfl
    have hZ : signZᵀ = signZ := diagonal_transpose _
    have hon : ∀ (S : Finset E) {M : Matrix ℤˣ ℤˣ ℝ}, Mᵀ = M →
        (tens (onSites S M))ᵀ = tens (onSites S M) := fun S M hM ↦ by
      rw [tens_transpose]
      refine congrArg tens (funext fun e ↦ ?_)
      unfold onSites
      split_ifs
      exacts [hM, Matrix.transpose_one]
    simp only [fieldMatrix, transpose_neg, transpose_add, transpose_smul, transpose_sum,
      hon _ hX, hon _ hZ]
  have hMh : M.IsHermitian := by
    have hreal : ∀ {X Y : Type _} (A : Matrix X Y ℝ),
        (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map ((↑) : ℝ → ℂ) := fun A ↦ by
      ext x y
      simp
    have h1 : Rᵀᴴ = R := by
      rw [hR, ← Matrix.transpose_map, hreal, transpose_transpose]
    have h2 : Rᴴ = Rᵀ := by rw [hR, hreal, Matrix.transpose_map]
    have h3 : Hᴴ = H := by rw [hH, hreal, hsymm]
    rw [Matrix.IsHermitian, hM, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, h1, h2,
      h3, conjTranspose_smul, conjTranspose_one, Matrix.mul_assoc]
    simp
  have hsize : ∀ l : E → ZMod 2, l ≠ 0 → ρ ≤ 2 * ρ * size l -
      2 * Real.exp 1 * n * (4 * (|b| + |J|)) * size l := fun l hl ↦ by
    have h1 : (1 : ℝ) ≤ size l := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hl
      exact Nat.one_le_cast.2 (card_pos.2 ⟨e, mem_excited.2 he⟩)
    have h2 : 2 * Real.exp 1 * n * (4 * (|b| + |J|)) ≤ ρ := by
      have h3 : 0 ≤ Real.exp 1 * n * (|b| + |J|) := by positivity
      nlinarith
    nlinarith
  obtain ⟨E₁, Ω₁, hΩ₁, -, ⟨-, hgap⟩, hground⟩ := hsys.exists_isGapped hMh (fun f ↦ by
    funext l
    have h1 : (M *ᵥ f) l = ∑ l', M l l' * f l' := rfl
    have h2 : (weight (fun l ↦ 2 * ρ * size l) (f : ClusterAlgebra E (ZMod 2)) +
        ∑ i, ofKernel (rotatedKernel P Q b J c s i) f : ClusterAlgebra E (ZMod 2)) l =
          ((2 * ρ * size l : ℝ) : ℂ) * f l +
            ∑ i, ∑ l', rotatedKernel P Q b J c s i l l' * f l' := by
      rw [ClusterAlgebra.add_apply, ClusterAlgebra.sum_apply]
      rfl
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [hMapp, add_mul, sum_add_distrib, sum_mul]
    congr 1
    · simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_eq,
        mem_univ, ite_true]
    · exact sum_comm) hρ0 hsize
  -- back to the original matrix
  have hback : ∀ (φ : (E → ℤˣ) → ℂ) (μ : ℂ), H *ᵥ φ = μ • φ ↔
      M *ᵥ (Rᵀ *ᵥ φ) = (μ + k) • (Rᵀ *ᵥ φ) := fun φ μ ↦ by
    have h1 : M *ᵥ (Rᵀ *ᵥ φ) = Rᵀ *ᵥ (H *ᵥ φ) + (k : ℂ) • (Rᵀ *ᵥ φ) := by
      rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hRR', Matrix.mul_one, Matrix.mulVec_mulVec]
    rw [h1, add_smul, add_left_inj]
    constructor
    · intro h2
      rw [h2, Matrix.mulVec_smul]
    · intro h2
      have h3 := congrArg (R *ᵥ ·) h2
      simpa only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRR',
        Matrix.one_mul, Matrix.one_mulVec] using h3
  have hRinj : ∀ φ : (E → ℤˣ) → ℂ, R *ᵥ (Rᵀ *ᵥ φ) = φ := fun φ ↦ by
    rw [Matrix.mulVec_mulVec, hRR', Matrix.one_mulVec]
  have hRinj' : ∀ f : (E → ZMod 2) → ℂ, Rᵀ *ᵥ (R *ᵥ f) = f := fun f ↦ by
    rw [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
  have hΩmem : Ω₁ ∈ groundSpace M E₁ := by
    rw [hground]
    exact Submodule.mem_span_singleton_self _
  refine ⟨E₁ - k, R *ᵥ Ω₁.ofLp, fun h0 ↦ ?_, ?_, fun φ hφ μ hμ ↦ ?_⟩
  · have h1 := hRinj' Ω₁.ofLp
    rw [h0, Matrix.mulVec_zero] at h1
    have h2 : Ω₁ = 0 := by
      ext l
      exact (congrFun h1 l).symm
    rw [h2, norm_zero] at hΩ₁
    exact zero_ne_one hΩ₁
  · rw [hback, hRinj']
    have h1 := mem_groundSpace_iff_mulVec.1 hΩmem
    rw [h1]
    congr 1
    push_cast
    ring
  · set φ' := Rᵀ *ᵥ φ with hφ'
    have h1 := (hback φ μ).1 hμ
    have h2 : φ' ≠ 0 := fun h ↦ hφ (by rw [← hRinj φ, ← hφ', h, Matrix.mulVec_zero])
    have h3 : Module.End.HasEigenvalue (toEuclideanLin M) (μ + k) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 φ')
        ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ h2 (congrArg WithLp.ofLp h)⟩
      ext l
      exact congrFun h1 l
    rcases hgap _ h3 with h4 | h4
    · refine ⟨E₁ - k, by push_cast; linear_combination h4, .inl ?_⟩
      have h5 : WithLp.toLp 2 φ' ∈ groundSpace M E₁ := by
        rw [mem_groundSpace_iff_mulVec, ← h4]
        exact h1
      rw [hground] at h5
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h5
      refine Submodule.mem_span_singleton.2 ⟨t, ?_⟩
      rw [← Matrix.mulVec_smul, ← hRinj φ]
      exact congrArg (R *ᵥ ·) (congrArg WithLp.ofLp ht)
    · rw [Complex.le_def] at h4
      obtain ⟨h5, h6⟩ := h4
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        add_zero] at h5 h6
      exact ⟨μ.re, Complex.ext rfl (by simpa using h6.symm), .inr (by linarith)⟩

end Hamiltonian

end LGT.QubitField

end
