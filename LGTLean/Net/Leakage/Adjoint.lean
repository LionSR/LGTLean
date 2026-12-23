/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Monomial
import Mathlib.Algebra.Order.Chebyshev

/-!
# Unitary matrices of operators, canonical fermions, and the heights they raise

Let `M` be a complex vector space with a basis `b`, orthonormal for `ManyBody.basisInner b`. This
file bounds, on the completion `ℓ²`, the operators that occur as the terms of a lattice Hamiltonian
when the basis vectors are not permuted among each other.

* Let `W` be an `n × n` matrix of operators, `W'` the matrix of the adjoints,
  `W'_{ji} = (W_{ij})†`, and `W' W = 1`. Then `W` is an isometry on `n`-tuples of vectors
  (`ManyBody.sum_norm_sq_mulVec`), its trace has norm at most `n`
  (`ManyBody.isL2Bounded_trace`), and `∑_{ab} c†_a W_{ab} c_b` has norm at most `n` for contractions
  `c†_a`, `c_b` (`ManyBody.isL2Bounded_dotProduct_mulVec`).
* If `c_a` anticommutes with `ψ†_a` then `‖∑_a (ψ†_a c_a + c†_a ψ_a)‖` is half the bound of the two
  sums separately (`ManyBody.isL2Bounded_sum_add_of_anticomm`).
* If `A† = B` and `A B + B A = 1`, then `A` and `B` are contractions
  (`ManyBody.IsAdjoint.isL2Bounded_of_car`).
* The amount by which an operator raises a function of the basis vectors is subadditive under
  products (`ManyBody.RaisesBy.mul`).

An operator acting on one tensor factor of a tensor product, described by
`ManyBody.IsFactorAction`, inherits adjoints and heights from its factor.

These statements mention no gauge theory and belong in QICLean, next to
`LGTLean.Net.Leakage.Configurations`.

*Source.* The bounds are those behind the constants `χ` of Tong, Albert, McClean, Preskill and Su,
arXiv:2110.06942, `main_quantum.tex`, lines 648–672.
-/

open scoped lp

noncomputable section

namespace ManyBody

open LGT

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### Adjoint operators -/

variable (b) in
/-- The operator `B` is **adjoint** to `A` for the inner product in which `b` is orthonormal. -/
def IsAdjoint (A B : Module.End ℂ M) : Prop :=
  ∀ x y, basisInner b (A x) y = basisInner b x (B y)

theorem star_basisInner (x y : M) : star (basisInner b x y) = basisInner b y x := by
  rw [← inner_toL2, ← inner_toL2]
  exact inner_conj_symm _ _

theorem basisInner_basis_left (k : κ) (y : M) : basisInner b (b k) y = b.repr y k := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul]

theorem ofReal_norm_toL2_sq (x : M) : ((‖toL2 b x‖ ^ 2 : ℝ) : ℂ) = basisInner b x x := by
  rw [← inner_toL2, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

namespace IsAdjoint

variable {A B A' B' : Module.End ℂ M}

theorem symm (h : IsAdjoint b A B) : IsAdjoint b B A := fun x y ↦ by
  rw [← star_basisInner, ← h, star_basisInner]

theorem one : IsAdjoint b (1 : Module.End ℂ M) 1 := fun _ _ ↦ rfl

theorem zero : IsAdjoint b (0 : Module.End ℂ M) 0 := fun x y ↦ by simp

theorem add (h : IsAdjoint b A B) (h' : IsAdjoint b A' B') : IsAdjoint b (A + A') (B + B') :=
  fun x y ↦ by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h, h']

theorem smul (h : IsAdjoint b A B) (c : ℂ) : IsAdjoint b (c • A) (star c • B) := fun x y ↦ by
  simp only [LinearMap.smul_apply, map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, h x y]

theorem mul (h : IsAdjoint b A B) (h' : IsAdjoint b A' B') : IsAdjoint b (A * A') (B' * B) :=
  fun x y ↦ by
    rw [mul_apply_eq_comp, h, h', ← mul_apply_eq_comp]

theorem sum {ι : Type*} (s : Finset ι) {A B : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, IsAdjoint b (A i) (B i)) : IsAdjoint b (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- An operator plus its adjoint is symmetric. -/
theorem add_self (h : IsAdjoint b A B) (x y : M) :
    basisInner b ((A + B) x) y = basisInner b x ((A + B) y) := by
  have := h.add h.symm x y
  rwa [add_comm B A] at this

theorem norm_sq_eq (h : IsAdjoint b A B) (x : M) :
    ((‖toL2 b (A x)‖ ^ 2 : ℝ) : ℂ) = basisInner b x ((B * A) x) := by
  rw [ofReal_norm_toL2_sq, h]; rfl

/-- **Canonical fermions are contractions**: if `B = A†` and `A B + B A = 1` then `‖A‖ ≤ 1`. -/
theorem isL2Bounded_of_car (h : IsAdjoint b A B) (hc : A * B + B * A = 1) :
    IsL2Bounded b A 1 := fun x ↦ by
  have h1 : ‖toL2 b (A x)‖ ^ 2 + ‖toL2 b (B x)‖ ^ 2 = ‖toL2 b x‖ ^ 2 := by
    have : ((‖toL2 b (A x)‖ ^ 2 + ‖toL2 b (B x)‖ ^ 2 : ℝ) : ℂ) = ((‖toL2 b x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, h.norm_sq_eq, h.symm.norm_sq_eq, ← map_add, ← LinearMap.add_apply,
        add_comm (B * A), hc, ofReal_norm_toL2_sq]
      rfl
    exact_mod_cast this
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖toL2 b (B x)‖])

/-- The entries of a product of matrices of operators have as adjoints the entries of the product
of the matrices of adjoints in the opposite order. -/
theorem matrix_mul {m : Type*} [Fintype m] {W W' X X' : Matrix m m (Module.End ℂ M)}
    (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h' : ∀ i j, IsAdjoint b (X i j) (X' j i))
    (i j : m) : IsAdjoint b ((W * X) i j) ((X' * W') j i) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum _ fun k _ ↦ (h i k).mul (h' k j)

end IsAdjoint

/-! ### Unitary matrices of operators -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {W W' : Matrix n n (Module.End ℂ M)}

/-- **A matrix of operators with `W† W = 1` is an isometry on tuples of vectors.** -/
theorem sum_norm_sq_mulVec (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1)
    (x : n → M) :
    ∑ i, ‖toL2 b (∑ j, W i j (x j))‖ ^ 2 = ∑ j, ‖toL2 b (x j)‖ ^ 2 := by
  have key : ((∑ i, ‖toL2 b (∑ j, W i j (x j))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j, ‖toL2 b (x j)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, ofReal_norm_toL2_sq]
    calc ∑ i, basisInner b (∑ j, W i j (x j)) (∑ k, W i k (x k))
        = ∑ i, ∑ j, ∑ k, basisInner b (x j) (W' j i (W i k (x k))) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have h2 : basisInner b (∑ j, W i j (x j)) = ∑ j, basisInner b (W i j (x j)) :=
              map_sum _ _ _
            rw [h2, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun j _ ↦ (map_sum _ _ _).trans
              (Finset.sum_congr rfl fun k _ ↦ h i j _ _)
      _ = ∑ j, ∑ k, basisInner b (x j) ((W' * W) j k (x k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, LinearMap.sum_apply, map_sum]
          rfl
      _ = ∑ j, basisInner b (x j) (x j) := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single j (fun k _ hk ↦ by
            rw [h1, Matrix.one_apply_ne hk.symm]; simp) (by simp), h1, Matrix.one_apply_eq]
          rfl
  exact_mod_cast key

/-- The entries of a unitary matrix of operators are contractions. -/
theorem isL2Bounded_entry (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1) (i j : n) :
    IsL2Bounded b (W i j) 1 := fun x ↦ by
  have h2 := sum_norm_sq_mulVec h h1 (Pi.single j x)
  have h3 : ∀ i, ∑ k, W i k ((Pi.single j x : n → M) k) = W i j x := fun i ↦ by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
  have h4 : ∑ k, ‖toL2 b ((Pi.single j x : n → M) k)‖ ^ 2 = ‖toL2 b x‖ ^ 2 := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk]; simp) (by simp),
      Pi.single_eq_same]
  simp only [h3, h4] at h2
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h2 ▸ ?_)
  exact Finset.single_le_sum (f := fun i ↦ ‖toL2 b (W i j x)‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- **The trace of a unitary `n × n` matrix of operators has norm at most `n`.** -/
theorem isL2Bounded_trace (h : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1) :
    IsL2Bounded b W.trace (Fintype.card n) := by
  have := IsL2Bounded.sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ isL2Bounded_entry h h1 i i
  simpa [Matrix.trace] using this

/-- **A sum of products of anticommuting operators with its adjoint.** Let `A' i`, `B' i` be the
adjoints of `A i`, `B i`, let `A' i` anticommute with `B i`, and let
`∑_i (A A' + A' A + B B' + B' B) = 2c`. Then `‖∑_i (A' i B i + B' i A i)‖ ≤ c`, half the bound that
one gets for `∑_i A' i B i` and its adjoint separately. -/
theorem isL2Bounded_sum_add_of_anticomm {ι : Type*} [Fintype ι] {A A' B B' : ι → Module.End ℂ M}
    (hA : ∀ i, IsAdjoint b (A i) (A' i)) (hB : ∀ i, IsAdjoint b (B i) (B' i))
    (hAB : ∀ i, A' i * B i = -(B i * A' i)) (hBA : ∀ i, B' i * A i = -(A i * B' i)) {c : ℝ}
    (hc : ∑ i, (A i * A' i + A' i * A i + B i * B' i + B' i * B i) = ((2 * c : ℝ) : ℂ) • 1) :
    IsL2Bounded b (∑ i, (A' i * B i + B' i * A i)) c := fun x ↦ by
  set Z := ∑ i, (A' i * B i + B' i * A i) with hZ
  have hN : ∀ z, ∑ i, (‖toL2 b (A' i z)‖ ^ 2 + ‖toL2 b (A i z)‖ ^ 2 + ‖toL2 b (B' i z)‖ ^ 2 +
      ‖toL2 b (B i z)‖ ^ 2) = 2 * c * ‖toL2 b z‖ ^ 2 := fun z ↦ by
    have h1 : ((∑ i, (‖toL2 b (A' i z)‖ ^ 2 + ‖toL2 b (A i z)‖ ^ 2 + ‖toL2 b (B' i z)‖ ^ 2 +
        ‖toL2 b (B i z)‖ ^ 2) : ℝ) : ℂ) = ((2 * c * ‖toL2 b z‖ ^ 2 : ℝ) : ℂ) := by
      have h2 := congr_arg (fun T : Module.End ℂ M ↦ basisInner b z (T z)) hc
      simp only [LinearMap.sum_apply, map_sum, LinearMap.add_apply, map_add, LinearMap.smul_apply,
        one_apply_eq_self, map_smul, smul_eq_mul, ← ofReal_norm_toL2_sq] at h2
      rw [Complex.ofReal_mul, ← h2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add, (hA i).symm.norm_sq_eq,
        (hA i).norm_sq_eq, (hB i).symm.norm_sq_eq, (hB i).norm_sq_eq]
    exact_mod_cast h1
  set y := Z x with hy
  -- twice the matrix element, as a sum of four products for every index
  have h3 : ((2 * ‖toL2 b y‖ ^ 2 : ℝ) : ℂ) = ∑ i, (basisInner b (A i y) (B i x) +
      basisInner b (B i y) (A i x) - basisInner b (B' i y) (A' i x) -
        basisInner b (A' i y) (B' i x)) := by
    have e : (2 : ℂ) • Z = ∑ i, (A' i * B i + B' i * A i - B i * A' i - A i * B' i) := by
      rw [hZ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show A' i * B i + B' i * A i - B i * A' i - A i * B' i =
        (A' i * B i + B' i * A i) + (-(B i * A' i) + -(A i * B' i)) by abel, ← hAB, ← hBA, two_smul]
    have h2 := congr_arg (fun T : Module.End ℂ M ↦ basisInner b y (T x)) e
    simp only [LinearMap.sum_apply, map_sum, LinearMap.add_apply, map_add, LinearMap.smul_apply,
      map_smul, smul_eq_mul, LinearMap.sub_apply, map_sub, mul_apply_eq_comp] at h2
    rw [Complex.ofReal_mul, ofReal_norm_toL2_sq, Complex.ofReal_ofNat]
    refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hA i, hB i, (hB i).symm, (hA i).symm]
  have hcs : ∀ u v : M, ‖basisInner b u v‖ ≤ ‖toL2 b u‖ * ‖toL2 b v‖ := fun u v ↦ by
    rw [← inner_toL2]; exact norm_inner_le_norm _ _
  have h4 : 2 * ‖toL2 b y‖ ^ 2 ≤ ∑ i, (‖toL2 b (A i y)‖ * ‖toL2 b (B i x)‖ +
      ‖toL2 b (B i y)‖ * ‖toL2 b (A i x)‖ + ‖toL2 b (B' i y)‖ * ‖toL2 b (A' i x)‖ +
        ‖toL2 b (A' i y)‖ * ‖toL2 b (B' i x)‖) := by
    have h5 := congr_arg norm h3
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h5
    rw [h5]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (hcs _ _) (hcs _ _))) (hcs _ _))) (hcs _ _))
  set r := ‖toL2 b x‖ with hr
  set s := ‖toL2 b y‖ with hs
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  rcases hr0.eq_or_lt with h0 | h0
  · have hx : x = 0 := (toL2 b).map_eq_zero_iff (toL2_injective b) |>.1 (norm_eq_zero.1 h0.symm)
    rw [hs, hy, hx, map_zero, map_zero, norm_zero, ← h0, mul_zero]
  have h6 : 2 * (r * s) * (2 * s ^ 2) ≤ r ^ 2 * (2 * c * s ^ 2) + s ^ 2 * (2 * c * r ^ 2) := by
    rw [← hN x, ← hN y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (r * ‖toL2 b (A i y)‖ - s * ‖toL2 b (B i x)‖),
      sq_nonneg (r * ‖toL2 b (B i y)‖ - s * ‖toL2 b (A i x)‖),
      sq_nonneg (r * ‖toL2 b (B' i y)‖ - s * ‖toL2 b (A' i x)‖),
      sq_nonneg (r * ‖toL2 b (A' i y)‖ - s * ‖toL2 b (B' i x)‖)]
  have hc0 : 0 ≤ c := by
    have h7 : 0 ≤ 2 * c * r ^ 2 := by rw [← hN x]; positivity
    by_contra h8
    nlinarith [mul_pos (neg_pos.2 (not_le.1 h8)) (pow_pos h0 2)]
  rcases hs0.eq_or_lt with h1 | h1
  · rw [← h1]; positivity
  · have h7 : 0 < 4 * r * s ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith

/-- **A bilinear in contractions through a unitary matrix of operators has norm at most `n`**:
`‖∑_{ab} c†_a W_{ab} c_b‖ ≤ n`. -/
theorem isL2Bounded_dotProduct_mulVec (h : ∀ i j, IsAdjoint b (W i j) (W' j i))
    (h1 : W' * W = 1) {cd c : n → Module.End ℂ M} (hcd : ∀ a, IsL2Bounded b (cd a) 1)
    (hc : ∀ a, IsL2Bounded b (c a) 1) :
    IsL2Bounded b (cd ⬝ᵥ (W.mulVec c)) (Fintype.card n) := fun x ↦ by
  set y : n → M := fun a ↦ ∑ j, W a j (c j x) with hy
  have hx : (cd ⬝ᵥ (W.mulVec c)) x = ∑ a, cd a (y a) := by
    simp only [dotProduct, Matrix.mulVec, LinearMap.sum_apply, mul_apply_eq_comp, hy]
  have h2 : ∑ a, ‖toL2 b (y a)‖ ^ 2 ≤ Fintype.card n * ‖toL2 b x‖ ^ 2 := by
    rw [sum_norm_sq_mulVec h h1 fun j ↦ c j x]
    refine (Finset.sum_le_card_nsmul _ _ (‖toL2 b x‖ ^ 2) fun a _ ↦ ?_).trans
      (by rw [nsmul_eq_mul]; rfl)
    have := hc a x
    rw [one_mul] at this
    gcongr
  have h3 : (∑ a, ‖toL2 b (y a)‖) ^ 2 ≤ Fintype.card n * ∑ a, ‖toL2 b (y a)‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a ↦ ‖toL2 b (y a)‖)
  have h4 : ∑ a, ‖toL2 b (y a)‖ ≤ Fintype.card n * ‖toL2 b x‖ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    calc _ ≤ Fintype.card n * ∑ a, ‖toL2 b (y a)‖ ^ 2 := h3
      _ ≤ Fintype.card n * (Fintype.card n * ‖toL2 b x‖ ^ 2) := by gcongr
      _ = _ := by ring
  rw [hx, map_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)).trans h4
  simpa using hcd a (y a)

end Matrix

/-! ### The amount by which an operator raises a height -/

variable (b) in
/-- The operator `A` **raises** the function `f` of the basis vectors by at most `n`. -/
def RaisesBy (f : κ → ℕ) (n : ℕ) (A : Module.End ℂ M) : Prop :=
  ∀ k j, b.repr (A (b k)) j ≠ 0 → f j ≤ f k + n

namespace RaisesBy

variable {f : κ → ℕ} {n n' : ℕ} {A B : Module.End ℂ M}

theorem mono (h : RaisesBy b f n A) (hn : n ≤ n') : RaisesBy b f n' A := fun k j hj ↦
  (h k j hj).trans (by omega)

theorem one : RaisesBy b f 0 (1 : Module.End ℂ M) := fun k j hj ↦ by
  classical
  rw [one_apply_eq_self, b.repr_self, Finsupp.single_apply] at hj
  by_cases h : k = j
  · rw [h, add_zero]
  · simp [h] at hj

theorem zero : RaisesBy b f n (0 : Module.End ℂ M) := fun k j hj ↦ by simp at hj

theorem add (h : RaisesBy b f n A) (h' : RaisesBy b f n B) : RaisesBy b f n (A + B) :=
  fun k j hj ↦ by
    rw [LinearMap.add_apply, map_add, Finsupp.add_apply] at hj
    by_cases h1 : b.repr (A (b k)) j = 0
    · exact h' k j fun h2 ↦ hj (by rw [h1, h2, add_zero])
    · exact h k j h1

theorem smul (h : RaisesBy b f n A) (c : ℂ) : RaisesBy b f n (c • A) := fun k j hj ↦
  h k j fun h1 ↦ hj (by rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, h1, smul_zero])

theorem neg (h : RaisesBy b f n A) : RaisesBy b f n (-A) := by
  simpa using h.smul (-1)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, RaisesBy b f n (A i)) : RaisesBy b f n (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Raising is subadditive under products.** -/
theorem mul (h : RaisesBy b f n A) (h' : RaisesBy b f n' B) : RaisesBy b f (n + n') (A * B) :=
  fun k j hj ↦ by
    have hB : A (B (b k)) = ∑ l ∈ (b.repr (B (b k))).support, b.repr (B (b k)) l • A (b l) := by
      conv_lhs => rw [← b.linearCombination_repr (B (b k)), Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ map_smul _ _ _
    rw [mul_apply_eq_comp, hB, map_sum, Finsupp.finsetSum_apply] at hj
    obtain ⟨l, hl, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    rw [map_smul, Finsupp.smul_apply] at hl'
    have h1 := h l j (right_ne_zero_of_smul hl')
    have h2 := h' k l (Finsupp.mem_support_iff.1 hl)
    omega

theorem mul_zero_left (h : RaisesBy b f 0 A) (h' : RaisesBy b f n B) : RaisesBy b f n (A * B) :=
  (h.mul h').mono (by omega)

/-- The entries of a product of matrices of operators. -/
theorem matrix_mul {m : Type*} [Fintype m] {W W' : Matrix m m (Module.End ℂ M)}
    (h : ∀ i j, RaisesBy b f n (W i j)) (h' : ∀ i j, RaisesBy b f n' (W' i j)) (i j : m) :
    RaisesBy b f (n + n') ((W * W') i j) := by
  rw [Matrix.mul_apply]
  exact sum _ fun k _ ↦ (h i k).mul (h' k j)

/-- If neither an operator nor its adjoint raises `f`, the operator preserves `f`. -/
theorem eq_of_isAdjoint (hAB : IsAdjoint b A B) (h : RaisesBy b f 0 A) (h' : RaisesBy b f 0 B)
    {k j : κ} (hj : b.repr (A (b k)) j ≠ 0) : f j = f k := by
  refine le_antisymm (h k j hj) (h' j k fun h0 ↦ hj ?_)
  have h1 := hAB (b k) (b j)
  rw [basisInner_basis_left, h0, ← star_basisInner, basisInner_basis_left] at h1
  exact star_eq_zero.1 h1

end RaisesBy

/-- An operator that preserves the condition `p` on the basis vectors commutes with the projection
onto the basis vectors satisfying `p`. -/
theorem commute_cutoffEnd_of_iff {A : Module.End ℂ M} {p : κ → Prop} [DecidablePred p]
    (h : ∀ k j, b.repr (A (b k)) j ≠ 0 → (p j ↔ p k)) : Commute (cutoffEnd b p) A := by
  refine b.ext fun k ↦ b.repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_map_apply_of_basis b (cutoffEnd_basis p),
    cutoffEnd_basis]
  by_cases h0 : b.repr (A (b k)) j = 0
  · by_cases hk : p k <;> simp [h0, hk]
  · by_cases hk : p k <;> simp [h k j h0, hk]

/-- An operator that, like its adjoint, raises none of the functions `f i`, `i ∈ l`, commutes with
the projection onto the basis vectors with `f i ≤ N` for these `i`. -/
theorem commute_cutoffEnd_of_raisesBy {ι : Type*} {f : ι → κ → ℕ} {A B : Module.End ℂ M}
    (hAB : IsAdjoint b A B) {l : List ι} (hA : ∀ i ∈ l, RaisesBy b (f i) 0 A)
    (hB : ∀ i ∈ l, RaisesBy b (f i) 0 B) (N : ℕ) :
    Commute (cutoffEnd b fun q ↦ ∀ i ∈ l, f i q ≤ N) A :=
  commute_cutoffEnd_of_iff fun _ _ hq ↦ forall₂_congr fun i hi ↦ by
    rw [RaisesBy.eq_of_isAdjoint hAB (hA i hi) (hB i hi) hq]

/-! ### Operators on one tensor factor -/

variable {η N : Type*} [AddCommGroup N] [Module ℂ N] {c : Module.Basis η ℂ N}

variable (b c) in
/-- **An action on one factor.** The basis `b` is indexed by configurations with a coordinate `p`
in the index set of the basis `c` of the factor, `upd k m` is the configuration `k` with that
coordinate replaced by `m`, and `ρ A` acts as `A` on the coordinate `p` and trivially on the
rest. -/
structure IsFactorAction (p : κ → η) (upd : κ → η → κ)
    (ρ : Module.End ℂ N → Module.End ℂ M) : Prop where
  /-- The new coordinate. -/
  coord_upd : ∀ k m, p (upd k m) = m
  /-- Replacing the coordinate by itself. -/
  upd_coord : ∀ k, upd k (p k) = k
  /-- The second replacement counts. -/
  upd_upd : ∀ k m m', upd (upd k m) m' = upd k m'
  /-- The action on the basis. -/
  apply_basis : ∀ A k, ρ A (b k) = (c.repr (A (c (p k)))).sum fun m z ↦ z • b (upd k m)

namespace IsFactorAction

variable {p : κ → η} {upd : κ → η → κ} {ρ : Module.End ℂ N → Module.End ℂ M}

theorem repr_apply [DecidableEq κ] (h : IsFactorAction b c p upd ρ) (A : Module.End ℂ N)
    (k j : κ) :
    b.repr (ρ A (b k)) j = if j = upd k (p j) then c.repr (A (c (p k))) (p j) else 0 := by
  rw [h.apply_basis, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs with hj
  · rw [Finset.sum_eq_single (p j) (fun m _ hm ↦ ?_) fun hm ↦ ?_]
    · rw [ite_eq_left hj.symm, mul_one]
    · rw [ite_eq_right (fun e ↦ hm (by rw [← e, h.coord_upd])), mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, zero_mul]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [ite_eq_right (fun e ↦ hj (by rw [← e, h.coord_upd])), mul_zero]

/-- **Adjoints on the factor are adjoints on the product.** -/
theorem isAdjoint (h : IsFactorAction b c p upd ρ) {A B : Module.End ℂ N}
    (hAB : IsAdjoint c A B) : IsAdjoint b (ρ A) (ρ B) := by
  classical
  refine basisInner_apply_of_basis (fun k j ↦ ?_)
  rw [← star_basisInner, basisInner_basis_left, basisInner_basis_left, h.repr_apply, h.repr_apply]
  have hiff : j = upd k (p j) ↔ k = upd j (p k) := by
    constructor <;> intro e
    · conv_rhs => rw [e]
      rw [h.upd_upd, h.upd_coord]
    · conv_rhs => rw [e]
      rw [h.upd_upd, h.upd_coord]
  simp only [← hiff]
  split_ifs
  · rw [← basisInner_basis_left, star_basisInner, hAB, basisInner_basis_left]
  · exact star_zero ℂ

/-- A height of the factor is raised by an operator of the factor as on the factor. -/
theorem raisesBy (h : IsFactorAction b c p upd ρ) {f : η → ℕ} {n : ℕ} {A : Module.End ℂ N}
    (hA : RaisesBy c f n A) : RaisesBy b (fun k ↦ f (p k)) n (ρ A) := fun k j hj ↦ by
  classical
  rw [h.repr_apply] at hj
  split_ifs at hj with h1
  · exact hA _ _ hj
  · exact (hj rfl).elim

/-- A function that does not depend on the coordinate of the factor is not raised. -/
theorem raisesBy_zero (h : IsFactorAction b c p upd ρ) {f : κ → ℕ}
    (hf : ∀ k m, f (upd k m) = f k) (A : Module.End ℂ N) : RaisesBy b f 0 (ρ A) :=
  fun k j hj ↦ by
    classical
    rw [h.repr_apply] at hj
    split_ifs at hj with h1
    · rw [h1, hf, add_zero]
    · exact (hj rfl).elim

/-- An operator diagonal on the factor is diagonal on the product. -/
theorem apply_of_eigen (h : IsFactorAction b c p upd ρ) {A : Module.End ℂ N} {a : η → ℂ}
    (hA : ∀ m, A (c m) = a m • c m) (k : κ) : ρ A (b k) = a (p k) • b k := by
  rw [h.apply_basis, hA, map_smul, c.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.sum_single_index (by rw [zero_smul]), h.upd_coord]

end IsFactorAction

end ManyBody

end
