/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Taste
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Twisted group algebras of elementary abelian `2`-groups

For a biadditive `κ : P → P → ℤ/2` on a group `P` of exponent `2`, `Twisted κ` is the star algebra
with basis `W p`, `p ∈ P`, and `W p W q = (-1)^{κ(p,q)} W (p + q)`, `W p` unitary. The algebra of
Pauli operators on a chain of qubits is of this form.

A state is a linear functional `ψ` with `ψ 1 = 1` and `ψ (A* A) ≥ 0`. If `ψ K = 1` for a
self-adjoint unitary `K`, then `ψ (A K) = ψ A = ψ (K A)` (`IsState.map_mul_of_eq_one`).

The statements mention no gauge theory; they belong in QICLean once their interface is settled.
-/

open Finsupp LGT.StaggeredOnsager

namespace LGT.ClusterDuality

variable {P : Type*} [AddCommGroup P]

/-- The twisted group algebra: finitely supported functions on `P`. -/
def Twisted (_κ : P →+ P →+ ZMod 2) : Type _ := P →₀ ℂ

variable {κ : P →+ P →+ ZMod 2}

namespace Twisted

noncomputable instance : AddCommGroup (Twisted κ) := inferInstanceAs (AddCommGroup (P →₀ ℂ))

noncomputable instance : Module ℂ (Twisted κ) := inferInstanceAs (Module ℂ (P →₀ ℂ))

/-- The basis element `z W p`. -/
noncomputable def W (κ : P →+ P →+ ZMod 2) (p : P) : Twisted κ := single p (1 : ℂ)

/-- Linear maps out of the algebra are determined by the `W p`. -/
lemma hom_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : Twisted κ →ₗ[ℂ] M}
    (h : ∀ p, f (W κ p) = g (W κ p)) : f = g :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (h p)

/-- The linear map with given values on the `W p`. -/
noncomputable def lift {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : P → M) :
    Twisted κ →ₗ[ℂ] M := Finsupp.lsum ℂ fun p ↦ LinearMap.toSpanSingleton ℂ M (f p)

@[simp] lemma lift_W {M : Type*} [AddCommMonoid M] [Module ℂ M] (f : P → M) (p : P) :
    lift f (W κ p) = f p := by
  change Finsupp.lsum ℂ _ (single p (1 : ℂ)) = _
  simp

/-- The product. -/
noncomputable def mulMap (κ : P →+ P →+ ZMod 2) : Twisted κ →ₗ[ℂ] Twisted κ →ₗ[ℂ] Twisted κ :=
  lift fun p ↦ lift fun q ↦ sgn ℂ (κ p q) • W κ (p + q)

lemma mulMap_W (p q : P) : mulMap κ (W κ p) (W κ q) = sgn ℂ (κ p q) • W κ (p + q) := by
  simp [mulMap]

noncomputable instance : Mul (Twisted κ) := ⟨fun x y ↦ mulMap κ x y⟩

noncomputable instance : One (Twisted κ) := ⟨W κ 0⟩

lemma mul_def (x y : Twisted κ) : x * y = mulMap κ x y := rfl

lemma one_def : (1 : Twisted κ) = W κ 0 := rfl

lemma W_mul_W (p q : P) : W κ p * W κ q = sgn ℂ (κ p q) • W κ (p + q) := mulMap_W p q

/-- Induction over sums of multiples of the `W p`. -/
lemma induction {C : Twisted κ → Prop} (x : Twisted κ) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y)) (hW : ∀ (c : ℂ) p, C (c • W κ p)) : C x := by
  refine Finsupp.induction_linear (motive := C) x h0 hadd fun p c ↦ ?_
  have h : c • W κ p = (single p c : P →₀ ℂ) := by
    change c • (single p (1 : ℂ)) = _
    rw [smul_single, smul_eq_mul, mul_one]
  exact h ▸ hW c p

lemma mulMap_assoc (x y z : Twisted κ) :
    mulMap κ (mulMap κ x y) z = mulMap κ x (mulMap κ y z) := by
  induction x using induction with
  | h0 => simp
  | hadd x x' h h' => simp [h, h']
  | hW a p =>
    induction y using induction with
    | h0 => simp
    | hadd y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | hW b q =>
      induction z using induction with
      | h0 => simp
      | hadd z z' h h' => simp only [map_add, h, h']
      | hW c r =>
        simp only [map_smul, LinearMap.smul_apply, mulMap_W, smul_smul, add_assoc, map_add,
          AddMonoidHom.add_apply, sgn_add]
        congr 1; ring

noncomputable instance : Ring (Twisted κ) :=
  { (inferInstance : AddCommGroup (Twisted κ)) with
    mul := (· * ·)
    one := 1
    left_distrib := fun x y z ↦ map_add (mulMap κ x) y z
    right_distrib := fun x y z ↦ by simp [mul_def]
    zero_mul := fun x ↦ by simp [mul_def]
    mul_zero := fun x ↦ map_zero (mulMap κ x)
    mul_assoc := mulMap_assoc
    one_mul := fun x ↦ by
      have : mulMap κ (W κ 0) = LinearMap.id := hom_ext fun p ↦ by simp [mulMap_W]
      exact congrArg (· x) this
    mul_one := fun x ↦ by
      have : (mulMap κ).flip (W κ 0) = LinearMap.id := hom_ext fun p ↦ by simp [mulMap_W]
      exact congrArg (· x) this }

noncomputable instance : Algebra ℂ (Twisted κ) :=
  Algebra.ofModule (fun c x y ↦ by simp [mul_def]) fun c x y ↦ by simp [mul_def]

/-- The coefficients of an element. -/
def coeff (x : Twisted κ) (p : P) : ℂ := (show P →₀ ℂ from x) p

lemma ext_coeff {x y : Twisted κ} (h : ∀ p, coeff x p = coeff y p) : x = y := Finsupp.ext h

lemma coeff_add (x y : Twisted κ) (p : P) : coeff (x + y) p = coeff x p + coeff y p := rfl

lemma coeff_smul (c : ℂ) (x : Twisted κ) (p : P) : coeff (c • x) p = c * coeff x p := rfl

lemma coeff_W [DecidableEq P] (q p : P) : coeff (W κ q) p = if q = p then 1 else 0 :=
  by
    change (single q (1 : ℂ)) p = _
    simp [single_apply, eq_comm]

lemma sgn_ne_zero (a : ZMod 2) : sgn ℂ a ≠ 0 := by
  rcases sgn_eq_or (𝕜 := ℂ) a with h | h <;> simp [h]

lemma star_sgn (a : ZMod 2) : star (sgn ℂ a) = sgn ℂ a := by
  rcases sgn_eq_or (𝕜 := ℂ) a with h | h <;> simp [h]

noncomputable instance : Star (Twisted κ) :=
  ⟨fun x ↦ (Finsupp.onFinset (show P →₀ ℂ from x).support
    (fun p ↦ sgn ℂ (κ p p) * star (coeff x p)) fun p hp ↦ by
      rw [mem_support_iff]; rintro h; exact hp (by rw [coeff, h]; simp) : P →₀ ℂ)⟩

lemma coeff_star (x : Twisted κ) (p : P) :
    coeff (star x) p = sgn ℂ (κ p p) * star (coeff x p) := rfl

lemma star_add' (x y : Twisted κ) : star (x + y) = star x + star y :=
  ext_coeff fun p ↦ by simp only [coeff_star, coeff_add, StarAddMonoid.star_add, mul_add]

lemma star_smul' (c : ℂ) (x : Twisted κ) : star (c • x) = star c • star x :=
  ext_coeff fun p ↦ by simp only [coeff_star, coeff_smul, StarMul.star_mul]; ring

lemma star_W (p : P) : star (W κ p) = sgn ℂ (κ p p) • W κ p := by
  classical
  refine ext_coeff fun q ↦ ?_
  rw [coeff_star, coeff_smul, coeff_W]
  split_ifs with h <;> simp [h]

lemma star_zero' : star (0 : Twisted κ) = 0 := ext_coeff fun p ↦ by
  rw [coeff_star]; change _ * star (0 : ℂ) = 0; simp

lemma star_mul' (x y : Twisted κ) : star (x * y) = star y * star x := by
  induction x using induction with
  | h0 => simp [star_zero']
  | hadd x x' h h' => rw [add_mul, star_add', h, h', star_add', mul_add]
  | hW a p =>
    induction y using induction with
    | h0 => simp [star_zero']
    | hadd y y' h h' => rw [mul_add, star_add', h, h', star_add', add_mul]
    | hW b q =>
      simp only [smul_mul_assoc, mul_smul_comm, W_mul_W, star_smul', star_W, star_sgn, smul_smul,
        map_add, AddMonoidHom.add_apply, sgn_add, add_comm q p, StarMul.star_mul]
      congr 1
      have := sgn_mul_self (𝕜 := ℂ) (κ p q)
      linear_combination (star a * star b * sgn ℂ (κ p p) * sgn ℂ (κ q q) * sgn ℂ (κ q p)) * this

lemma star_star' (x : Twisted κ) : star (star x) = x := ext_coeff fun p ↦ by
  rw [coeff_star, coeff_star, StarMul.star_mul, star_star, star_sgn, mul_left_comm, sgn_mul_self,
    mul_one]

end Twisted

open Twisted

/-- A state: a normalized positive linear functional. -/
structure IsState (ψ : Twisted κ →ₗ[ℂ] ℂ) : Prop where
  map_one : ψ 1 = 1
  nonneg : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ ψ (star x * x) = r

lemma eq_zero_of_affine {r : ℝ} {w : ℂ} (h : ∀ s : ℝ, ∃ t : ℝ, 0 ≤ t ∧ (r : ℂ) + s * w = t) :
    w = 0 := by
  have him : w.im = 0 := by
    obtain ⟨t, -, ht⟩ := h 1
    simpa using congrArg Complex.im ht
  have hre (s : ℝ) : 0 ≤ r + s * w.re := by
    obtain ⟨t, h0, ht⟩ := h s
    have := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero] at this
    linarith
  refine Complex.ext ?_ him
  by_contra hne
  have h1 := hre (-(r + 1) / w.re)
  rw [div_mul_cancel₀ _ hne] at h1
  linarith

/-- A state with value `1` on a self-adjoint unitary `K` absorbs `K` on both sides. -/
theorem IsState.absorb {ψ : Twisted κ →ₗ[ℂ] ℂ} (hψ : IsState ψ) {K : Twisted κ}
    (hK : star K = K) (hKK : K * K = 1) (h1 : ψ K = 1) (x : Twisted κ) :
    ψ (x * K) = ψ x ∧ ψ (K * x) = ψ x := by
  have hs1 : star (1 : Twisted κ) = 1 := by rw [one_def, star_W]; simp
  set y : Twisted κ := 1 - K with hy
  have hsy : star y = y := by
    rw [hy, sub_eq_add_neg, ← neg_one_smul ℂ K, star_add', star_smul', hK, hs1]; simp
  have hyy : ψ (y * y) = 0 := by
    have : y * y = (2 : ℂ) • y := by
      rw [hy, two_smul]; noncomm_ring; rw [hKK]; abel
    rw [this, map_smul, hy, map_sub, hψ.map_one, h1, sub_self, smul_zero]
  have key (x : Twisted κ) : ψ (star x * y) = 0 ∧ ψ (y * x) = 0 := by
    obtain ⟨r, -, hr⟩ := hψ.nonneg x
    have ht (t : ℂ) : t * ψ (star x * y) + star t * ψ (y * x) = 0 := by
      refine eq_zero_of_affine (r := r) fun s ↦ ?_
      obtain ⟨r', h0, hr'⟩ := hψ.nonneg (x + ((s : ℂ) * t) • y)
      refine ⟨r', h0, ?_⟩
      rw [← hr', ← hr, star_add', star_smul', hsy, add_mul, mul_add, mul_add]
      simp only [mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, hyy, smul_eq_mul,
        mul_zero, add_zero, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have e1 := ht 1
    have e2 := ht Complex.I
    simp only [one_mul, star_one, Complex.star_def, Complex.conj_I] at e1 e2
    have e3 : ψ (star x * y) = ψ (y * x) := by
      have : Complex.I * (ψ (star x * y) - ψ (y * x)) = 0 := by linear_combination e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left Complex.I_ne_zero)
    rw [e3] at e1 ⊢
    have : ψ (y * x) = 0 := by linear_combination e1 / 2
    exact ⟨this, this⟩
  constructor
  · have h := (key (star x)).1
    rw [star_star', hy, mul_sub, mul_one, map_sub] at h
    exact (sub_eq_zero.1 h).symm
  · have h := (key x).2
    rw [hy, sub_mul, one_mul, map_sub] at h
    exact (sub_eq_zero.1 h).symm

lemma eq_sum (x : Twisted κ) :
    x = ∑ p ∈ (show P →₀ ℂ from x).support, coeff x p • W κ p := by
  conv_lhs => rw [show x = (show P →₀ ℂ from x).sum single from (Finsupp.sum_single _).symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change _ = coeff x p • single p (1 : ℂ)
  rw [smul_single, smul_eq_mul, mul_one]; rfl

/-- A functional on the `W p` which factorizes over the cosets of a subgroup is a state. -/
theorem isState_lift {I : Type*} [DecidableEq I] {ω₀ : P → ℂ} (h1 : ω₀ 0 = 1) (ρ : P → I)
    (g : P → ℂ) (h : ∀ p q, sgn ℂ (κ p p) * sgn ℂ (κ p q) * ω₀ (p + q) =
      if ρ p = ρ q then star (g p) * g q else 0) : IsState (lift (κ := κ) ω₀) := by
  refine ⟨by rw [one_def, lift_W, h1], fun x ↦ ?_⟩
  set S := (show P →₀ ℂ from x).support
  refine ⟨∑ i ∈ S.image ρ, ‖∑ p ∈ S with ρ p = i, coeff x p * g p‖ ^ 2,
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  have hs : star x = ∑ p ∈ S, (star (coeff x p) * sgn ℂ (κ p p)) • W κ p := by
    conv_lhs => rw [eq_sum x]
    have : ∀ (T : Finset P) (f : P → Twisted κ), star (∑ p ∈ T, f p) = ∑ p ∈ T, star (f p) := by
      classical
      intro T f
      induction T using Finset.induction_on with
      | empty => simpa using star_zero' (κ := κ)
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add', ih]
    rw [this]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [star_smul', star_W, smul_smul]
  have e : lift ω₀ (star x * x) = ∑ p ∈ S, ∑ q ∈ S,
      if ρ p = ρ q then star (coeff x p * g p) * (coeff x q * g q) else 0 := by
    rw [show star x * x = (∑ p ∈ S, (star (coeff x p) * sgn ℂ (κ p p)) • W κ p) *
      ∑ q ∈ S, coeff x q • W κ q from congrArg₂ (· * ·) hs (eq_sum x)]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [smul_mul_assoc, mul_smul_comm, W_mul_W, map_smul, lift_W, smul_eq_mul]
    have := h p q
    split_ifs at this ⊢ with hρ
    · rw [StarMul.star_mul]; linear_combination (star (coeff x p) * coeff x q) * this
    · linear_combination (star (coeff x p) * coeff x q) * this
  rw [e]
  push_cast
  rw [← Finset.sum_fiberwise_of_maps_to (t := S.image ρ) (g := ρ)
    fun p hp ↦ Finset.mem_image_of_mem ρ hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [(Finset.mem_filter.1 hp).2]; simp [eq_comm]

end LGT.ClusterDuality
