/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChain

/-!
# The charges of a chain of fermions of spin one half

The operators of a chain with spin-1/2 fermions at the vertices `v` are `p v`, `q v` (creation of
the two spin components) and `P v`, `Q v` (annihilation), together with two bosons `x`, `y` and
their derivatives `dx`, `dy`, which carry the spin of the links; `Relations` collects their
commutation relations (`LGTLean/Reduction/SpinHalfChain.lean`). A word `s : ℕ → Site` chooses at
each vertex no fermion, one fermion that raises or lowers the spin, or two fermions.
`state x y dx dy p q e Ω s n` is the vector obtained from the vacuum `Ω` by adding the distinct
vertices `e 0, …, e (n - 1)` with these choices, and `spin s n / 2` is the spin after them.

This file proves that these vectors are eigenvectors of the number of fermions at each of these
vertices, and of the squares of the charges of all initial parts of the chain, with the eigenvalues
`j (j + 1)`, `j = spin s m / 2`. For this one shows that on `state … n` the charge of the first `n`
vertices is minus the charge of the bosons.

## Main definitions

* `LGT.SpinHalfChain.IsSymmetry`: a charge of the vertices and of the bosons that commutes with the
  operators adding a vertex.
* `LGT.SpinHalfChain.partialSum`, `LGT.SpinHalfChain.casimir`: the charge of the first `n` vertices
  and its square.

## Main results

* `LGT.SpinHalfChain.number_state`, `LGT.SpinHalfChain.casimir_state`.
-/

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {V M : Type*} [AddCommGroup M] [Module ℂ M] {x y dx dy : Module.End ℂ M}
  {p q P Q : V → Module.End ℂ M} {e : ℕ → V} {Ω : M}

/-- Operators `r v` of the vertices and an operator `β` of the bosons such that `r v` commutes with
the operators `add … w` that add another vertex `w`, `r v + β` commutes with those that add `v`,
`r v` vanishes where no fermion is at `v`, `β Ω = 0`, and `r v` commutes with `β`. -/
structure IsSymmetry (x y dx dy : Module.End ℂ M) (p q P Q : V → Module.End ℂ M) (Ω : M)
    (r : V → Module.End ℂ M) (β : Module.End ℂ M) : Prop where
  /-- `r v` commutes with the operators that add another vertex. -/
  ne : ∀ v w d a, v ≠ w → r v * add x y dx dy p q d w a = add x y dx dy p q d w a * r v
  /-- `r v + β` commutes with the operators that add the vertex `v`. -/
  self : ∀ v d a, (r v + β) * add x y dx dy p q d v a = add x y dx dy p q d v a * (r v + β)
  /-- `r v` vanishes on the vectors without fermions at `v`. -/
  zero : ∀ v ψ, P v ψ = 0 → Q v ψ = 0 → r v ψ = 0
  /-- The charge of the bosons vanishes on the vacuum. -/
  vacuum : β Ω = 0
  /-- The charges of the vertices commute with that of the bosons. -/
  comm : ∀ v, r v * β = β * r v

/-- The charge of the first `n` vertices. -/
def partialSum (e : ℕ → V) (r : V → Module.End ℂ M) (n : ℕ) : Module.End ℂ M :=
  ∑ k ∈ Finset.range n, r (e k)

/-- The vector with the vertices `e 0, …, e (n - 1)` has no fermion at the later vertices `e v`,
`n ≤ v`. -/
theorem annihilator_state (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n v : ℕ} (hn : n ≤ v) (hv : v < N) :
    P (e v) (state x y dx dy p q e Ω s n) = 0 ∧ Q (e v) (state x y dx dy p q e Ω s n) = 0 := by
  induction n with
  | zero => exact ⟨hΩ.P_eq _, hΩ.Q_eq _⟩
  | succ n ih =>
    have hne : e v ≠ e n := fun h' ↦ by
      have := he hv (show n < N by omega) h'
      omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [state]
    generalize state x y dx dy p q e Ω s n = ψ at h1 h2 ⊢
    have key : ∀ f : Module.End ℂ M, f ψ = 0 → f * p (e n) = -(p (e n) * f) →
        f * q (e n) = -(q (e n) * f) →
        (∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), f * b = b * f) →
        f (add x y dx dy p q (spin s n) (e n) (s n) ψ) = 0 := fun f h0 hp hq hb ↦ by
      have hp' := fun φ ↦ LinearMap.congr_fun hp φ
      have hq' := fun φ ↦ LinearMap.congr_fun hq φ
      have hx := fun φ ↦ LinearMap.congr_fun (hb x (by simp)) φ
      have hy := fun φ ↦ LinearMap.congr_fun (hb y (by simp)) φ
      have hdx := fun φ ↦ LinearMap.congr_fun (hb dx (by simp)) φ
      have hdy := fun φ ↦ LinearMap.congr_fun (hb dy (by simp)) φ
      simp only [mul_apply_eq_comp, LinearMap.neg_apply] at hp' hq' hx hy hdx hdy
      cases s n <;> simp [add, up, down, pair, h0, hp', hq', hx, hy, hdx, hdy]
    exact ⟨key _ h1 (h.P_p_ne _ _ hne) (h.P_q _ _) fun b hb ↦ h.P_b hb _,
      key _ h2 (h.Q_p _ _) (h.Q_q_ne _ _ hne) fun b hb ↦ h.Q_b hb _⟩

namespace IsSymmetry

variable {r r' : V → Module.End ℂ M} {β β' : Module.End ℂ M}

/-- The charge of the first `n` vertices commutes with the operators that add a later vertex. -/
theorem partialSum_mul_add (hr : IsSymmetry x y dx dy p q P Q Ω r β) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) {n k : ℕ} (hn : n ≤ k) (hk : k < N) (d : ℤ) (a : Site) :
    partialSum e r n * add x y dx dy p q d (e k) a =
      add x y dx dy p q d (e k) a * partialSum e r n := by
  rw [partialSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ hr.ne _ _ _ _ fun h' ↦ ?_
  have hi := Finset.mem_range.1 hi
  have := he (show i < N by omega) hk h'
  omega

/-- **The charge of the vertices of a path** is opposite to the charge of the bosons. -/
theorem partialSum_state (hr : IsSymmetry x y dx dy p q P Q Ω r β)
    (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n : ℕ} (hn : n ≤ N) :
    partialSum e r n (state x y dx dy p q e Ω s n) = -β (state x y dx dy p q e Ω s n) := by
  induction n with
  | zero => simp [partialSum, state, hr.vacuum]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hr.partialSum_mul_add he le_rfl hn (spin s n) (s n)
    have h3 := hr.self (e n) (spin s n) (s n)
    have h4 := annihilator_state h hΩ he s le_rfl hn
    have h5 := hr.zero _ _ h4.1 h4.2
    rw [state]
    generalize state x y dx dy p q e Ω s n = ψ at h1 h5 ⊢
    have h2 := LinearMap.congr_fun h2 ψ
    have h3 := LinearMap.congr_fun h3 ψ
    simp only [mul_apply_eq_comp, LinearMap.add_apply, h5, h1, zero_add, map_neg] at h2 h3
    rw [partialSum, Finset.sum_range_succ, LinearMap.add_apply]
    rw [partialSum] at h2
    rw [h2, ← h3]
    abel

theorem mul_partialSum
    (hr' : ∀ v, r v * β' = β' * r v) (n : ℕ) :
    partialSum e r n * β' = β' * partialSum e r n := by
  rw [partialSum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hr' _

/-- Two charges act on the state of a path as the operators of the bosons in the opposite order. -/
theorem partialSum_partialSum_state (hr : IsSymmetry x y dx dy p q P Q Ω r β)
    (hr' : IsSymmetry x y dx dy p q P Q Ω r' β') (hc : ∀ v, r v * β' = β' * r v)
    (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n : ℕ} (hn : n ≤ N) :
    partialSum e r n (partialSum e r' n (state x y dx dy p q e Ω s n)) =
      β' (β (state x y dx dy p q e Ω s n)) := by
  rw [hr'.partialSum_state h hΩ he s hn, map_neg, ← mul_apply_eq_comp, mul_partialSum hc,
    mul_apply_eq_comp, hr.partialSum_state h hΩ he s hn, map_neg, neg_neg]

end IsSymmetry

/-! ### The three charges -/

section Charges

variable (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q)
include h hΩ

omit h hΩ in
/-- An operator that commutes with the bosons and with the creation operators of a vertex `w`
commutes with the operators that add `w`. -/
theorem commute_add {r : Module.End ℂ M}
    (hb : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), r * b = b * r) {w : V}
    (hp : r * p w = p w * r) (hq : r * q w = q w * r) (d : ℤ) (a : Site) :
    r * add x y dx dy p q d w a = add x y dx dy p q d w a * r := by
  have key : ∀ {b f : Module.End ℂ M}, r * b = b * r → r * f = f * r → r * (b * f) = b * f * r :=
    fun h1 h2 ↦ by rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  have hx := hb x (by simp)
  have hy := hb y (by simp)
  have hdx := hb dx (by simp)
  have hdy := hb dy (by simp)
  cases a
  · simp [add]
  · rw [add, up, mul_add, add_mul, key hx hp, key hy hq]
  · rw [add, down, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, key hdy hp, key hdx hq]
  · rw [add, pair, mul_smul_comm, smul_mul_assoc, key hp hq]

omit hΩ in
/-- If `r` acts on the creation operators of the vertex `v` by commutators as the matrix
`!![a, b; c, -a]`, and `β` on the bosons as the opposite, then `r + β` commutes with the operators
that add `v`. -/
theorem self_add {r β : Module.End ℂ M} {v : V} {a b c : ℂ}
    (hb : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), r * b = b * r)
    (hp : r * p v = p v * r + (a • p v + c • q v)) (hq : r * q v = q v * r + (b • p v - a • q v))
    (hβp : p v * β = β * p v) (hβq : q v * β = β * q v)
    (hx : β * x = x * β + (-(a • x) - b • y)) (hy : β * y = y * β + (a • y - c • x))
    (hdx : β * dx = dx * β + (a • dx + c • dy)) (hdy : β * dy = dy * β + (b • dx - a • dy))
    (d : ℤ) (s : Site) :
    (r + β) * add x y dx dy p q d v s = add x y dx dy p q d v s * (r + β) := by
  cases s
  · simp [add]
  · refine Relations.add_mul_up (hb x (by simp)) (hb y (by simp)) hp hq hβp hβq hx hy ?_
    simp only [mul_add, mul_sub, sub_mul, neg_mul, smul_mul_assoc, mul_smul_comm]
    abel
  · rw [add, mul_smul_comm, smul_mul_assoc]
    refine congrArg _ (Relations.add_mul_down (hb dx (by simp)) (hb dy (by simp)) hp hq hβp hβq
      hdx hdy ?_)
    simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  · rw [add, mul_smul_comm, smul_mul_assoc]
    refine congrArg _ (Relations.add_mul_pair hp hq hβp hβq ?_)
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, h.p_sq, h.q_sq, smul_zero]
    abel

/-- The raising operators `c†_↑ c_↓` of the vertices, with `-(y dx)` for the bosons, are a symmetry.
-/
theorem isSymmetry_raise : IsSymmetry x y dx dy p q P Q Ω (pair p Q) (-(y * dx)) where
  ne v w d a hvw := commute_add (fun b hb ↦ h.raise_b hb v)
    (Relations.pair_ne_p (h.p_p v w) (h.Q_p v w))
    (Relations.pair_ne_p (by rw [h.q_p, neg_neg]) (h.Q_q_ne v w hvw)) d a
  self v d s := by
    have hpb : ∀ f ∈ ({p v, q v} : Set (Module.End ℂ M)), f * -(y * dx) = -(y * dx) * f :=
      fun f hf ↦ by
        have hf' : f ∈ ({p v, q v, P v, Q v} : Set (Module.End ℂ M)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
          tauto
        rw [mul_neg, neg_mul, ← mul_assoc, h.boson v y (by simp) f hf', mul_assoc,
          h.boson v dx (by simp) f hf', mul_assoc]
    refine self_add h (a := 0) (b := 1) (c := 0) (fun b hb ↦ h.raise_b hb v) ?_ ?_
      (hpb _ (by simp)) (hpb _ (by simp)) ?_ ?_ ?_ ?_ d s
    · simp [h.raise_mul_p]
    · simp [h.raise_mul_q]
    · rw [neg_mul, mul_assoc, h.dx_x, mul_neg, ← mul_assoc x, h.x_y]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [neg_mul, mul_assoc, h.dx_y]
      simp only [zero_smul]
      noncomm_ring
    · rw [neg_mul, mul_neg, ← mul_assoc dx, h.dx_y]
      simp only [zero_smul]
      noncomm_ring
    · rw [neg_mul, mul_neg, ← mul_assoc dy, h.dy_y, mul_assoc, h.dx_dy]
      simp only [zero_smul, one_smul]
      noncomm_ring
  zero v ψ _ h2 := by rw [pair, mul_apply_eq_comp, h2, map_zero]
  vacuum := by simp [(hΩ.deriv_eq _ hΩ.degree_eq).1]
  comm v := by
    rw [mul_neg, neg_mul, ← mul_assoc, h.raise_b (by simp), mul_assoc, h.raise_b (by simp),
      mul_assoc]

/-- The lowering operators `c†_↓ c_↑` of the vertices, with `-(x dy)` for the bosons, are a
symmetry. -/
theorem isSymmetry_lower : IsSymmetry x y dx dy p q P Q Ω (pair q P) (-(x * dy)) where
  ne v w d a hvw := commute_add (fun b hb ↦ h.lower_b hb v)
    (Relations.pair_ne_p (h.q_p v w) (h.P_p_ne v w hvw))
    (Relations.pair_ne_p (h.q_q v w) (h.P_q v w)) d a
  self v d s := by
    have hpb : ∀ f ∈ ({p v, q v} : Set (Module.End ℂ M)), f * -(x * dy) = -(x * dy) * f :=
      fun f hf ↦ by
        have hf' : f ∈ ({p v, q v, P v, Q v} : Set (Module.End ℂ M)) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
          tauto
        rw [mul_neg, neg_mul, ← mul_assoc, h.boson v x (by simp) f hf', mul_assoc,
          h.boson v dy (by simp) f hf', mul_assoc]
    refine self_add h (a := 0) (b := 0) (c := 1) (fun b hb ↦ h.lower_b hb v) ?_ ?_
      (hpb _ (by simp)) (hpb _ (by simp)) ?_ ?_ ?_ ?_ d s
    · simp [h.lower_mul_p]
    · simp [h.lower_mul_q]
    · rw [neg_mul, mul_assoc, h.dy_x]
      simp only [zero_smul]
      noncomm_ring
    · rw [neg_mul, mul_assoc, h.dy_y, mul_neg, ← mul_assoc y, ← h.x_y]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [neg_mul, mul_neg, ← mul_assoc dx, h.dx_x, mul_assoc, ← h.dx_dy]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [neg_mul, mul_neg, ← mul_assoc dy, h.dy_x]
      simp only [zero_smul]
      noncomm_ring
  zero v ψ h1 _ := by rw [pair, mul_apply_eq_comp, h1, map_zero]
  vacuum := by simp [(hΩ.deriv_eq _ hΩ.degree_eq).2]
  comm v := by
    rw [mul_neg, neg_mul, ← mul_assoc, h.lower_b (by simp), mul_assoc, h.lower_b (by simp),
      mul_assoc]

/-- The operators `c†_↑ c_↑ - c†_↓ c_↓` of the vertices, with `y dy - x dx` for the bosons, are a
symmetry. -/
theorem isSymmetry_weight :
    IsSymmetry x y dx dy p q P Q Ω (weight p q P Q) (y * dy - x * dx) where
  ne v w d a hvw := commute_add (fun b hb ↦ h.weight_b hb v)
    (by rw [weight, sub_mul, mul_sub, Relations.pair_ne_p (h.p_p v w) (h.P_p_ne v w hvw),
      Relations.pair_ne_p (h.q_p v w) (h.Q_p v w)])
    (by rw [weight, sub_mul, mul_sub, Relations.pair_ne_p (by rw [h.q_p, neg_neg]) (h.P_q v w),
      Relations.pair_ne_p (h.q_q v w) (h.Q_q_ne v w hvw)]) d a
  self v d s := by
    have hpb : ∀ f ∈ ({p v, q v} : Set (Module.End ℂ M)),
        f * (y * dy - x * dx) = (y * dy - x * dx) * f := fun f hf ↦ by
      have hf' : f ∈ ({p v, q v, P v, Q v} : Set (Module.End ℂ M)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
        tauto
      rw [mul_sub, sub_mul, ← mul_assoc, h.boson v y (by simp) f hf', mul_assoc,
        h.boson v dy (by simp) f hf', ← mul_assoc f, h.boson v x (by simp) f hf', mul_assoc x,
        h.boson v dx (by simp) f hf']
      simp only [mul_assoc]
    refine self_add h (a := 1) (b := 0) (c := 0) (fun b hb ↦ h.weight_b hb v) ?_ ?_
      (hpb _ (by simp)) (hpb _ (by simp)) ?_ ?_ ?_ ?_ d s
    · simp [h.weight_mul_p]
    · simp [h.weight_mul_q, sub_eq_add_neg]
    · rw [sub_mul, mul_sub, mul_assoc, h.dy_x, mul_assoc x dx, h.dx_x, ← mul_assoc, ← h.x_y]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [sub_mul, mul_sub, mul_assoc, h.dy_y, mul_assoc x dx, h.dx_y, ← mul_assoc x, h.x_y]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [sub_mul, mul_sub, mul_assoc, ← h.dx_dy, ← mul_assoc dx, h.dx_y, ← mul_assoc dx, h.dx_x]
      simp only [zero_smul, one_smul]
      noncomm_ring
    · rw [sub_mul, mul_sub, mul_assoc x dx, h.dx_dy, ← mul_assoc dy, h.dy_y, ← mul_assoc dy, h.dy_x]
      simp only [zero_smul, one_smul]
      noncomm_ring
  zero v ψ h1 h2 := by
    rw [weight, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, map_zero,
      map_zero, sub_zero]
  vacuum := by simp [hΩ.deriv_eq _ hΩ.degree_eq]
  comm v := by
    rw [mul_sub, sub_mul, ← mul_assoc, h.weight_b (by simp), mul_assoc, h.weight_b (by simp),
      ← mul_assoc (weight p q P Q v), h.weight_b (by simp), mul_assoc x, h.weight_b (by simp)]
    simp only [mul_assoc]

end Charges

/-- **The square of the charge of the first `n` vertices**, `Σ_a (Σ_v Q_v(T_a))²` with the
generators `T_a = σ_a / 2`. -/
def casimir (p q P Q : V → Module.End ℂ M) (e : ℕ → V) (n : ℕ) : Module.End ℂ M :=
  (1 / 2 : ℂ) • (partialSum e (pair p Q) n * partialSum e (pair q P) n +
    partialSum e (pair q P) n * partialSum e (pair p Q) n) +
    (1 / 4 : ℂ) • (partialSum e (weight p q P Q) n * partialSum e (weight p q P Q) n)

section Charges

variable (h : Relations x y dx dy p q P Q) (hΩ : IsVacuum x y dx dy Ω P Q)
include h hΩ

/-- **The electric energy of a path**: the state of a path is an eigenvector of the square of the
charge of the first `m ≤ n` vertices, with the eigenvalue `j (j + 1)`, `j = spin s m / 2`. -/
theorem casimir_state {N : ℕ} (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n m : ℕ} (hm : m ≤ n)
    (hn : n ≤ N) :
    casimir p q P Q e m (state x y dx dy p q e Ω s n) =
      ((spin s m : ℂ) / 2 * (spin s m / 2 + 1)) • state x y dx dy p q e Ω s n := by
  have hR := isSymmetry_raise h hΩ
  have hL := isSymmetry_lower h hΩ
  have hW := isSymmetry_weight h hΩ
  induction n, hm using Nat.le_induction with
  | base =>
    have hb : ∀ v, ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)),
        pair p Q v * b = b * pair p Q v ∧ pair q P v * b = b * pair q P v :=
      fun v b hb ↦ ⟨h.raise_b hb v, h.lower_b hb v⟩
    rw [casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      hR.partialSum_partialSum_state hL (fun v ↦ ?_) h hΩ he s hn,
      hL.partialSum_partialSum_state hR (fun v ↦ ?_) h hΩ he s hn,
      hW.partialSum_partialSum_state hW hW.comm h hΩ he s hn]
    · have h1 := degree_state h hΩ (e := e) s m
      generalize state x y dx dy p q e Ω s m = ψ at h1 ⊢
      have h2 : (1 / 2 : ℂ) • (-(x * dy) * -(y * dx) + -(y * dx) * -(x * dy)) +
          (1 / 4 : ℂ) • ((y * dy - x * dx) * (y * dy - x * dx)) =
          (1 / 4 : ℂ) • (degree x y dx dy * degree x y dx dy) + (1 / 2 : ℂ) • degree x y dx dy := by
        have e1 : x * dy * (y * dx) = y * dy * (x * dx) + x * dx := by
          calc _ = x * (dy * y) * dx := by noncomm_ring
            _ = x * y * dy * dx + x * dx := by rw [h.dy_y]; noncomm_ring
            _ = y * (x * dy) * dx + x * dx := by rw [h.x_y]; noncomm_ring
            _ = _ := by rw [← h.dy_x]; noncomm_ring
        have e2 : y * dx * (x * dy) = y * dy * (x * dx) + y * dy := by
          calc _ = y * (dx * x) * dy := by noncomm_ring
            _ = y * x * (dx * dy) + y * dy := by rw [h.dx_x]; noncomm_ring
            _ = y * (x * dy) * dx + y * dy := by rw [h.dx_dy]; noncomm_ring
            _ = _ := by rw [← h.dy_x]; noncomm_ring
        have e3 : x * dx * (y * dy) = y * dy * (x * dx) := by
          calc _ = x * (dx * y) * dy := by noncomm_ring
            _ = x * y * (dx * dy) := by rw [h.dx_y]; noncomm_ring
            _ = y * (x * dy) * dx := by rw [h.dx_dy, h.x_y]; noncomm_ring
            _ = _ := by rw [← h.dy_x]; noncomm_ring
        rw [neg_mul_neg, neg_mul_neg, e1, e2, degree, mul_sub, sub_mul, sub_mul, mul_add, add_mul,
          add_mul, e3]
        module
      have h3 := LinearMap.congr_fun h2 ψ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, h1, map_smul] at h3
      rw [h3]
      module
    · rw [mul_neg, neg_mul, ← mul_assoc, (hb v y (by simp)).2, mul_assoc, (hb v dx (by simp)).2,
        mul_assoc]
    · rw [mul_neg, neg_mul, ← mul_assoc, (hb v x (by simp)).1, mul_assoc, (hb v dy (by simp)).1,
        mul_assoc]
  | succ n hmn ih =>
    have h1 : ∀ d a, casimir p q P Q e m * add x y dx dy p q d (e n) a =
        add x y dx dy p q d (e n) a * casimir p q P Q e m := fun d a ↦ by
      have c1 := hR.partialSum_mul_add he hmn hn d a
      have c2 := hL.partialSum_mul_add he hmn hn d a
      have c3 := hW.partialSum_mul_add he hmn hn d a
      have key : ∀ {f g a : Module.End ℂ M}, f * a = a * f → g * a = a * g →
          f * g * a = a * (f * g) := fun h1 h2 ↦ Relations.mul_b h1 h2
      rw [casimir, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        add_mul, mul_add, key c1 c2, key c2 c1, key c3 c3]
    rw [state, ← mul_apply_eq_comp, h1, mul_apply_eq_comp, ih (by omega), map_smul]

/-- **The number of fermions of a vertex of a path**: for `k < n` the state is an eigenvector of the
number of fermions at the vertex `e k`, with the number chosen by `s k` as eigenvalue. -/
theorem number_state {N : ℕ} (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n k : ℕ} (hk : k < n)
    (hn : n ≤ N) :
    number p q P Q (e k) (state x y dx dy p q e Ω s n) =
      ((s k).number : ℂ) • state x y dx dy p q e Ω s n := by
  have hself : ∀ d a, number p q P Q (e k) * add x y dx dy p q d (e k) a =
      add x y dx dy p q d (e k) a * number p q P Q (e k) +
        (a.number : ℂ) • add x y dx dy p q d (e k) a := fun d a ↦ by
    have hx : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), ∀ f : Module.End ℂ M,
        number p q P Q (e k) * f = f * number p q P Q (e k) + f →
        number p q P Q (e k) * (b * f) = b * f * number p q P Q (e k) + b * f := fun b hb f hf ↦ by
      rw [← mul_assoc, h.number_b hb, mul_assoc, hf, mul_add, mul_assoc]
    cases a
    · simp [add, Site.number]
    · rw [add, up, mul_add, hx x (by simp) _ (h.number_mul_p _),
        hx y (by simp) _ (h.number_mul_q _)]
      simp only [Site.number, Nat.cast_one, one_smul]
      noncomm_ring
    · rw [add, down, mul_smul_comm, smul_mul_assoc, mul_sub, hx dy (by simp) _ (h.number_mul_p _),
        hx dx (by simp) _ (h.number_mul_q _), sub_mul]
      simp only [Site.number, Nat.cast_one, one_smul]
      module
    · rw [add, pair, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h.number_mul_p, add_mul, mul_assoc,
        h.number_mul_q, mul_add, ← mul_assoc]
      simp only [Site.number, Nat.cast_ofNat]
      module
  induction n, hk using Nat.le_induction with
  | base =>
    have h1 := annihilator_state h hΩ he s (le_refl k) hn
    rw [state, ← mul_apply_eq_comp, hself, LinearMap.add_apply, mul_apply_eq_comp, number,
      LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h1.1, h1.2]
    simp
  | succ n hkn ih =>
    have hne : e k ≠ e n := fun h' ↦ by
      have := he (show k < N by omega) (show n < N by omega) h'
      omega
    rw [state, ← mul_apply_eq_comp, commute_add (fun b hb ↦ h.number_b hb _) ?_ ?_,
      mul_apply_eq_comp,
      ih (by omega), map_smul]
    · rw [number, add_mul, mul_add, Relations.pair_ne_p (h.p_p _ _) (h.P_p_ne _ _ hne),
        Relations.pair_ne_p (h.q_p _ _) (h.Q_p _ _)]
    · rw [number, add_mul, mul_add, Relations.pair_ne_p (by rw [h.q_p, neg_neg]) (h.P_q _ _),
        Relations.pair_ne_p (h.q_q _ _) (h.Q_q_ne _ _ hne)]

end Charges

end

end SpinHalfChain

end LGT
