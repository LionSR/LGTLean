/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Expansion

/-!
# The lowest eigenvalue of the seventh Casimir operator is zero

For a trivalent vertex of `SU(3)` lattice gauge theory the operator `C_T = (T_A T_B)† T_A T_B` acts
on the span of the naive loop-string-hadron kets with labels `(p₁, q₁, p₂, q₂, p₃, q₃)`. Kadam,
Naskar, Raychowdhury and Stryker (arXiv:2407.19181v2, lines 883–885) state that in every sector the
lowest eigenvalue of `C_T` is zero and the spectrum is nondegenerate, which they confirmed in
low-dimensional sectors, without a proof. This file proves the first
statement in every sector, and that the eigenvalue zero is nondegenerate.
`SeventhSpectrum.lean` proves nondegeneracy at every eigenvalue.
See `docs/conjectures/seventh_casimir.md` for the full argument.

The proof. Evaluate polynomials at a point where all `a(I)·b(I)` vanish, the determinant of one
species vanishes, and the determinant of the other species and all `a(I)·b(J)`, `I ≠ J`, do not.
This functional vanishes on the range of the creation operator `T_B†` (or `T_A†`) but on no naive
ket, so `T_B† T_B` is not surjective on the finite-dimensional sector, hence not injective. For the
uniqueness, `T_A T_B` annihilates `v` only if `v` is orthogonal to `L†₁₂ L†₂₃ L†₃₁ + L†₁₃ L†₂₁ L†₃₂`
times anything, and this links the overlaps of `v` with all kets of the sector.

## Main results

* `LGT.SU3Vertex.nonneg_of_seventhCasimir_eq_smul` — the eigenvalues of `C_T` are nonnegative.
* `LGT.SU3Vertex.isLeast_eigenvalue` — **the lowest eigenvalue of `C_T` in a sector is zero.**
* `LGT.SU3Vertex.finrank_sector_inf_ker` — **the eigenvalue zero is nondegenerate.**
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### Positivity -/

theorem inner_seventhCasimir (p : Fock) {v : Fock} (hv : v ∈ harmonic) :
    ⟪seventhCasimir p, v⟫_ℂ = ⟪tripleAnnihilate false (tripleAnnihilate true p),
      tripleAnnihilate false (tripleAnnihilate true v)⟫_ℂ := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  rw [inner_tripleCreate true hv, inner_tripleCreate false (tripleAnnihilate_mem_harmonic true hv)]

/-- `C_T v = 0` if and only if `T_A T_B v = 0`. -/
theorem seventhCasimir_eq_zero_iff {v : Fock} (hv : v ∈ harmonic) :
    seventhCasimir v = 0 ↔ tripleAnnihilate false (tripleAnnihilate true v) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := inner_seventhCasimir v hv
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  · simp only [seventhCasimir, mul_apply_eq_comp, h, map_zero]

/-- The eigenvalues of `C_T` on harmonic polynomials are nonnegative reals. -/
theorem nonneg_of_seventhCasimir_eq_smul {v : Fock} (hv : v ∈ harmonic) (h0 : v ≠ 0) {μ : ℂ}
    (h : seventhCasimir v = μ • v) : ∃ r : ℝ, 0 ≤ r ∧ μ = r := by
  have h1 := inner_seventhCasimir v hv
  rw [h, inner_smul_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have hn : (‖v‖ : ℂ) ≠ 0 := by simpa using h0
  refine ⟨‖tripleAnnihilate false (tripleAnnihilate true v)‖ ^ 2 / ‖v‖ ^ 2, by positivity, ?_⟩
  have h2 : conj μ = ((‖tripleAnnihilate false (tripleAnnihilate true v)‖ ^ 2 /
      ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff (pow_ne_zero 2 hn)]
    exact h1
  rw [← Complex.conj_conj μ, h2, Complex.conj_ofReal]

/-- `T_A` and `T_B` commute on harmonic polynomials. -/
theorem tripleAnnihilate_comm (s : Bool) {v : Fock} (hv : v ∈ harmonic) :
    tripleAnnihilate s (tripleAnnihilate (!s) v) =
      tripleAnnihilate (!s) (tripleAnnihilate s v) := by
  refine ext_inner_left ℂ fun p ↦ ?_
  have h : ∀ r, ⟪p, tripleAnnihilate r (tripleAnnihilate (!r) v)⟫_ℂ =
      ⟪triple false * triple true * p, v⟫_ℂ := fun r ↦ by
    rw [tripleAnnihilate_eq r (tripleAnnihilate_mem_harmonic _ hv), ← inner_triple_mul,
      tripleAnnihilate_eq _ hv, ← inner_triple_mul, ← mul_assoc]
    cases r
    · rw [Bool.not_false, mul_comm (triple true)]
    · rfl
  have h' := h (!s)
  rw [Bool.not_not] at h'
  rw [h s, h']

/-! ### The product of the two determinants -/

/-- `det a det b = det N`. -/
theorem triple_mul_triple (s : Bool) : triple s * triple (!s) =
    pairEval s (Matrix.of fun I J ↦ (X (I, J) : MvPolynomial (Fin 3 × Fin 3) ℂ)).det := by
  have h1 : ∀ r, triple r = (Matrix.of fun I c : Fin 3 ↦ (X (r, I, c) : Fock)).det := fun r ↦ by
    rw [triple_eq, Matrix.det_fin_three]
    rfl
  rw [h1, h1, ← Matrix.det_transpose (Matrix.of fun I c : Fin 3 ↦ (X (!s, I, c) : Fock)),
    ← Matrix.det_mul, AlgHom.map_det]
  congr 1
  ext I J : 2
  simp [Matrix.mul_apply, pairEval, pair]

theorem triple_mul_mem_pairFunctions {s : Bool} {k : ℕ} {p : Fock}
    (hp : p ∈ pairFunctions s (k + 1)) : triple (!s) * p ∈ pairFunctions s k := by
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hp
  refine mem_pairFunctions.mpr
    ⟨(Matrix.of fun I J ↦ (X (I, J) : MvPolynomial (Fin 3 × Fin 3) ℂ)).det * F, ?_⟩
  rw [map_mul, ← triple_mul_triple s]
  ring

/-- Modulo the ideal of the traces, `T_A† T_B† = L†₁₂ L†₂₃ L†₃₁ + L†₁₃ L†₂₁ L†₃₂`. -/
theorem triple_mul_triple_sub_mem : triple false * triple true -
    (pair false 0 1 * pair false 1 2 * pair false 2 0 +
      pair false 0 2 * pair false 1 0 * pair false 2 1) ∈ traceIdeal := by
  have h := triple_mul_triple false
  rw [Bool.not_false, Matrix.det_fin_three] at h
  have hX : ∀ I J, pairEval false (X (I, J)) = pair false I J := fun I J ↦ by simp [pairEval]
  simp only [Matrix.of_apply, map_sub, map_add, map_mul, hX] at h
  rw [h]
  have := add_mem (add_mem (pair_mul_mem 0 (pair false 1 1 * pair false 2 2 -
    pair false 1 2 * pair false 2 1)) (pair_mul_mem 1 (-(pair false 0 2 * pair false 2 0))))
    (pair_mul_mem 2 (-(pair false 0 1 * pair false 1 0)))
  convert this using 1
  ring

/-! ### The evaluation -/

/-- The entries of a singular matrix with zero diagonal and no other zero entry. -/
def singularEntry : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 1, 0, 1; 1, -1, 0]

/-- Evaluation at the point where the species `s` is the identity matrix and the other species is
`singularEntry`. -/
def evalPoint (s : Bool) : Fock →ₐ[ℂ] ℂ :=
  aeval fun m ↦ if m.1 = s then (if m.2.1 = m.2.2 then 1 else 0) else singularEntry m.2.1 m.2.2

theorem evalPoint_pair (s : Bool) (I J : Fin 3) :
    evalPoint s (pair s I J) = singularEntry J I := by
  cases s <;> simp [evalPoint, pair]

theorem evalPoint_eq_zero_of_mem (s : Bool) {p : Fock} (hp : p ∈ traceIdeal) :
    evalPoint s p = 0 := by
  have h : traceIdeal ≤ RingHom.ker (evalPoint s) := Ideal.span_le.mpr <| by
    rintro _ ⟨I, rfl⟩
    have h1 : pair false I I = pair s I I := by
      cases s
      · rfl
      · exact pair_comm _ _ _
    change evalPoint s (pair false I I) = 0
    rw [h1, evalPoint_pair]
    fin_cases I <;> simp [singularEntry]
  exact h hp

theorem evalPoint_triple_not (s : Bool) : evalPoint s (triple (!s)) = 0 := by
  rw [triple_eq]
  cases s <;> simp [evalPoint, singularEntry]

theorem evalPoint_triple (s : Bool) : evalPoint s (triple s) = 1 := by
  rw [triple_eq]
  cases s <;> simp [evalPoint]

theorem evalPoint_ket_ne_zero (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    evalPoint s (ket n s t) ≠ 0 := by
  have h := evalPoint_eq_zero_of_mem s (ket_sub_mem n s t)
  rw [map_sub, sub_eq_zero] at h
  have h1 : ∀ I J, I ≠ J → evalPoint s (pair false I J) ≠ 0 := by
    intro I J hIJ
    cases s
    · rw [evalPoint_pair]
      fin_cases I <;> fin_cases J <;> simp_all [singularEntry]
    · rw [pair_comm, Bool.not_false, evalPoint_pair]
      fin_cases I <;> fin_cases J <;> simp_all [singularEntry]
  rw [h, ketProduct]
  simp only [map_mul, map_pow, evalPoint_triple, map_one]
  simp [h1]

/-! ### The kernel is not trivial -/

theorem ketProduct_mem_pairFunctions (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    ketProduct n s t ∈ pairFunctions s t := by
  have hX : ∀ I J, pairEval s (X (I, J)) = pair s I J := fun I J ↦ by simp [pairEval]
  refine mem_pairFunctions.mpr ?_
  cases s
  · refine ⟨X (0, 1) ^ n 0 1 * X (1, 2) ^ n 1 2 * X (2, 0) ^ n 2 0 * X (1, 0) ^ n 1 0 *
      X (2, 1) ^ n 2 1 * X (0, 2) ^ n 0 2, ?_⟩
    simp only [map_mul, map_pow, hX, ketProduct]
    ring
  · refine ⟨X (1, 0) ^ n 0 1 * X (2, 1) ^ n 1 2 * X (0, 2) ^ n 2 0 * X (0, 1) ^ n 1 0 *
      X (1, 2) ^ n 2 1 * X (2, 0) ^ n 0 2, ?_⟩
    simp only [map_mul, map_pow, hX, ketProduct, pair_comm true, Bool.not_true]
    ring

/-- Two harmonic polynomials that agree modulo the ideal of the traces are equal. -/
theorem eq_of_sub_mem {p q : Fock} (hp : p ∈ harmonic) (hq : q ∈ harmonic)
    (h : p - q ∈ traceIdeal) : p = q :=
  sub_eq_zero.mp (eq_zero_of_mem_of_mem h (sub_mem hp hq))

/-- An endomorphism of a finite-dimensional subspace whose range is annihilated by a functional
that does not vanish on the subspace has a nonzero kernel there. -/
theorem exists_apply_eq_zero_of_functional {V : Type*} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (E : V →ₗ[ℂ] V) (hE : ∀ u ∈ U, E u ∈ U)
    (φ : V → ℂ) (hφ : ∀ u ∈ U, φ (E u) = 0) {x : V} (hx : x ∈ U) (hx' : φ x ≠ 0) :
    ∃ u ∈ U, u ≠ 0 ∧ E u = 0 := by
  have hsurj : ¬ Function.Surjective (E.restrict hE) := fun h ↦ by
    obtain ⟨u, hu⟩ := h ⟨_, hx⟩
    have h1 : E u.val = x := congrArg Subtype.val hu
    exact hx' (h1 ▸ hφ _ u.property)
  have hinj : ¬ Function.Injective (E.restrict hE) := fun h ↦
    hsurj (LinearMap.injective_iff_surjective.mp h)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hinj
  push Not at hinj
  obtain ⟨u, hu, hu0⟩ := hinj
  exact ⟨u.val, u.property, fun h ↦ hu0 (Subtype.ext h),
    congrArg Subtype.val (LinearMap.mem_ker.mp hu)⟩

/-- The harmonic functions `T_s^t F(N)` of a given weight. -/
def harmonicFunctions (s : Bool) (t : ℕ) (w : Bool × Fin 3 → ℕ) : Submodule ℂ Fock :=
  weightedHomogeneousSubmodule ℂ wt w ⊓ (pairFunctions s t ⊓ harmonic)

instance finiteDimensional_harmonicFunctions (s : Bool) (t : ℕ) (w : Bool × Fin 3 → ℕ) :
    FiniteDimensional ℂ (harmonicFunctions s t w) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem mem_harmonicFunctions_of_sub_mem {s : Bool} {t : ℕ} {w : Bool × Fin 3 → ℕ} {p z : Fock}
    (hp : p ∈ harmonic) (hz : z ∈ pairFunctions s t) (hzw : IsWeightedHomogeneous wt z w)
    (h : p - z ∈ traceIdeal) : p ∈ harmonicFunctions s t w := by
  obtain ⟨h', hh1, hh2, hh3, hh4⟩ := exists_harmonic_sub_mem hz hzw
  have : p = h' := eq_of_sub_mem hp hh3 (by simpa using add_mem h hh4)
  exact this ▸ ⟨hh2, hh1, hh3⟩

theorem harmonicFunctions_le_sector (s : Bool) (t : ℕ) (w : Bool × Fin 3 → ℕ) :
    harmonicFunctions s t w ≤ sector w := by
  intro u hu
  obtain ⟨v, hv, hv'⟩ := exists_sector_sub_mem hu.2.1 hu.1
  exact eq_of_sub_mem hu.2.2 (sector_le_harmonic _ hv) hv' ▸ hv

theorem ket_mem_harmonicFunctions (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    ket n s t ∈ harmonicFunctions s t (label n s t) :=
  mem_harmonicFunctions_of_sub_mem (ket_mem_harmonic n s t) (ketProduct_mem_pairFunctions n s t)
    (isWeightedHomogeneous_ketProduct n s t) (ket_sub_mem n s t)

theorem tripleCreate_sub_mem (s : Bool) (p : Fock) : tripleCreate s p - triple s * p ∈ traceIdeal :=
  tripleCreate_sub_mem_of_sub_mem s (by rw [sub_self]; exact zero_mem _)

theorem tripleCreate_tripleAnnihilate_mem {s : Bool} {t : ℕ} {w : Bool × Fin 3 → ℕ} {u : Fock}
    (hu : u ∈ harmonicFunctions s t w) :
    tripleCreate (!s) (tripleAnnihilate (!s) u) ∈ harmonicFunctions s t w := by
  refine mem_harmonicFunctions_of_sub_mem
    (tripleCreate_mem_harmonic _ (tripleAnnihilate_mem_harmonic _ hu.2.2)) ?_ ?_
    (tripleCreate_sub_mem _ _)
  · rw [tripleAnnihilate_eq _ hu.2.2]
    exact triple_mul_mem_pairFunctions (tripleDeriv_mem_pairFunctions hu.2.1)
  · rw [tripleAnnihilate_eq _ hu.2.2]
    exact isWeightedHomogeneous_triple_mul_tripleDeriv _ hu.1

/-- In the sector of a ket with quanta of the species `s`, the annihilation operator `T` of the
other species has a nonzero kernel. -/
theorem exists_tripleAnnihilate_eq_zero (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    ∃ v ∈ sector (label n s t), v ≠ 0 ∧ tripleAnnihilate (!s) v = 0 := by
  obtain ⟨u, hu, hu0, hEu⟩ := exists_apply_eq_zero_of_functional
    (harmonicFunctions s t (label n s t)) (tripleCreate (!s) ∘ₗ tripleAnnihilate (!s))
    (fun _ ↦ tripleCreate_tripleAnnihilate_mem) (evalPoint s) (fun u _ ↦ by
      have h := evalPoint_eq_zero_of_mem s (tripleCreate_sub_mem (!s) (tripleAnnihilate (!s) u))
      rwa [map_sub, map_mul, evalPoint_triple_not, zero_mul, sub_zero] at h)
    (ket_mem_harmonicFunctions n s t) (evalPoint_ket_ne_zero n s t)
  refine ⟨u, harmonicFunctions_le_sector _ _ _ hu, hu0, ?_⟩
  have h1 := inner_tripleCreate (!s) (p := tripleAnnihilate (!s) u) hu.2.2
  rw [LinearMap.comp_apply] at hEu
  rw [hEu, inner_zero_left] at h1
  exact inner_self_eq_zero.mp h1.symm

theorem exists_label_of_sector_ne_bot {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    ∃ n s t, label n s t = w := by
  by_contra h
  push Not at h
  refine hw (Submodule.span_eq_bot.mpr ?_)
  rintro _ ⟨n, s, t, h', -⟩
  exact absurd h' (h n s t)

/-- `C_T` has a nonzero kernel in every sector. -/
theorem exists_seventhCasimir_eq_zero {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    ∃ v ∈ sector w, v ≠ 0 ∧ seventhCasimir v = 0 := by
  obtain ⟨n, s, t, rfl⟩ := exists_label_of_sector_ne_bot hw
  obtain ⟨v, hv, h0, h⟩ := exists_tripleAnnihilate_eq_zero n s t
  have hh := sector_le_harmonic _ hv
  refine ⟨v, hv, h0, (seventhCasimir_eq_zero_iff hh).mpr ?_⟩
  cases s
  · rw [Bool.not_false] at h
    rw [h, map_zero]
  · rw [Bool.not_true] at h
    have := tripleAnnihilate_comm false hh
    rw [Bool.not_false] at this
    rw [this, h, map_zero]

/-- **The lowest eigenvalue of the seventh Casimir operator is zero, in every sector.** -/
theorem isLeast_eigenvalue {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    IsLeast {r : ℝ | ∃ v ∈ sector w, v ≠ 0 ∧ seventhCasimir v = (r : ℂ) • v} 0 := by
  constructor
  · obtain ⟨v, hv, h0, h⟩ := exists_seventhCasimir_eq_zero hw
    exact ⟨v, hv, h0, by rw [h, Complex.ofReal_zero, zero_smul]⟩
  · rintro r ⟨v, hv, h0, h⟩
    obtain ⟨r', hr', h'⟩ := nonneg_of_seventhCasimir_eq_smul (sector_le_harmonic _ hv) h0 h
    rw [Complex.ofReal_inj.mp h']
    exact hr'

/-! ### The kernel is one-dimensional -/

/-- The quanta `ℓ₁₂, ℓ₂₃, ℓ₃₁; ℓ₂₁, ℓ₃₂, ℓ₁₃` as a function of two legs. -/
def quanta (a b c d e f : ℕ) : Fin 3 → Fin 3 → ℕ := !![0, a, f; d, 0, b; c, e, 0]

theorem ket_eq_quanta (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    ket n s t = ket (quanta (n 0 1) (n 1 2) (n 2 0) (n 1 0) (n 2 1) (n 0 2)) s t := rfl

/-- Overlaps of a vector of the kernel with two neighbouring kets are opposite. -/
theorem inner_ket_add {v : Fock} (hv : v ∈ harmonic)
    (h : tripleAnnihilate false (tripleAnnihilate true v) = 0) (a b c d e f : ℕ) (s : Bool)
    (t : ℕ) :
    ⟪ket (quanta (a + 1) (b + 1) (c + 1) d e f) s t, v⟫_ℂ +
      ⟪ket (quanta a b c (d + 1) (e + 1) (f + 1)) s t, v⟫_ℂ = 0 := by
  have h1 : ket (quanta (a + 1) (b + 1) (c + 1) d e f) s t +
      ket (quanta a b c (d + 1) (e + 1) (f + 1)) s t -
      triple true * (triple false * ketProduct (quanta a b c d e f) s t) ∈ traceIdeal := by
    have := sub_mem (add_mem (ket_sub_mem (quanta (a + 1) (b + 1) (c + 1) d e f) s t)
      (ket_sub_mem (quanta a b c (d + 1) (e + 1) (f + 1)) s t))
      (Ideal.mul_mem_left _ (ketProduct (quanta a b c d e f) s t) triple_mul_triple_sub_mem)
    convert this using 1
    simp only [ketProduct, quanta, Matrix.of_apply, Matrix.cons_val]
    ring
  have h2 := inner_eq_zero_of_mem h1 hv
  rw [inner_sub_left, inner_add_left, inner_triple_mul, inner_triple_mul,
    ← tripleAnnihilate_eq _ hv, ← tripleAnnihilate_eq _ (tripleAnnihilate_mem_harmonic _ hv), h,
    inner_zero_right, sub_zero] at h2
  exact h2

theorem inner_ket_shift {v : Fock} (hv : v ∈ harmonic)
    (h : tripleAnnihilate false (tripleAnnihilate true v) = 0) (s : Bool) (t j : ℕ) :
    ∀ a b c d e f : ℕ, ⟪ket (quanta (a + j) (b + j) (c + j) d e f) s t, v⟫_ℂ = 0 ↔
      ⟪ket (quanta a b c (d + j) (e + j) (f + j)) s t, v⟫_ℂ = 0 := by
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro a b c d e f
    have h1 := inner_ket_add hv h (a + j) (b + j) (c + j) d e f s t
    have h2 := ih a b c (d + 1) (e + 1) (f + 1)
    rw [show d + 1 + j = d + (j + 1) by ring, show e + 1 + j = e + (j + 1) by ring,
      show f + 1 + j = f + (j + 1) by ring] at h2
    rw [← h2, ← add_assoc, ← add_assoc, ← add_assoc]
    constructor
    · intro h3
      rwa [h3, zero_add] at h1
    · intro h3
      rwa [h3, add_zero] at h1

/-- A vector of the kernel in a sector that is orthogonal to one ket of the sector is orthogonal
to all of them. -/
theorem inner_ket_eq_zero {v : Fock} (hv : v ∈ harmonic)
    (h : tripleAnnihilate false (tripleAnnihilate true v) = 0) {n n' : Fin 3 → Fin 3 → ℕ}
    {s s' : Bool} {t t' : ℕ} (hl : label n s t = label n' s' t')
    (h0 : ⟪ket n s t, v⟫_ℂ = 0) : ⟪ket n' s' t', v⟫_ℂ = 0 := by
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  have l1 := congrFun hl (false, 0)
  have l2 := congrFun hl (false, 1)
  have l3 := congrFun hl (false, 2)
  have l4 := congrFun hl (true, 0)
  have l5 := congrFun hl (true, 1)
  have l6 := congrFun hl (true, 2)
  have hs : t = t' ∧ (s = s' ∨ t = 0) := by
    cases s <;> cases s' <;> simp [label, he] at l1 l2 l3 l4 l5 l6 ⊢ <;> omega
  obtain ⟨rfl, hs⟩ := hs
  have hk : ket n' s' t = ket n' s t := by
    rcases hs with rfl | rfl
    · rfl
    · simp [ket]
  have hd : (n 1 2 + n' 0 1 = n' 1 2 + n 0 1) ∧
      (n 2 0 + n' 0 1 = n' 2 0 + n 0 1) ∧ (n 2 1 + n 0 1 = n' 2 1 + n' 0 1) ∧
      (n 0 2 + n 0 1 = n' 0 2 + n' 0 1) ∧ (n 1 0 + n 0 1 = n' 1 0 + n' 0 1) := by
    rcases hs with rfl | rfl
    · cases s <;> simp [label, he] at l1 l2 l3 l4 l5 l6 <;> omega
    · cases s <;> cases s' <;> simp [label, he] at l1 l2 l3 l4 l5 l6 <;> omega
  obtain ⟨d2, d3, d4, d5, d6⟩ := hd
  rw [hk, ket_eq_quanta]
  rw [ket_eq_quanta] at h0
  rcases le_total (n' 0 1) (n 0 1) with hle | hle
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have := (inner_ket_shift hv h s t j (n' 0 1) (n' 1 2) (n' 2 0) (n 1 0) (n 2 1) (n 0 2)).mp
      (by convert h0 using 4 <;> omega)
    convert this using 4 <;> omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have := (inner_ket_shift hv h s t j (n 0 1) (n 1 2) (n 2 0) (n' 1 0) (n' 2 1) (n' 0 2)).mpr
      (by convert h0 using 4 <;> omega)
    convert this using 4 <;> omega

/-- **The eigenvalue zero of the seventh Casimir operator is nondegenerate, in every sector.** -/
theorem finrank_sector_inf_ker {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    Module.finrank ℂ ↥(sector w ⊓ LinearMap.ker seventhCasimir) = 1 := by
  obtain ⟨v, hv, h0, h⟩ := exists_seventhCasimir_eq_zero hw
  obtain ⟨n, s, t, hl⟩ := exists_label_of_sector_ne_bot hw
  have key : ∀ u ∈ sector w, seventhCasimir u = 0 → ⟪ket n s t, u⟫_ℂ = 0 → u = 0 := by
    intro u hu hCu hk
    have hh := sector_le_harmonic _ hu
    have hT := (seventhCasimir_eq_zero_iff hh).mp hCu
    have hall : ∀ x ∈ sector w, ⟪x, u⟫_ℂ = 0 := fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n', s', t', hl', rfl⟩ := hx
        exact inner_ket_eq_zero hh hT (hl.trans hl'.symm) hk
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (hall u hu)
  have hk : ⟪ket n s t, v⟫_ℂ ≠ 0 := fun h' ↦ h0 (key v hv h h')
  have hspan : ∀ u ∈ sector w, seventhCasimir u = 0 → ∃ c : ℂ, c • v = u := by
    intro u hu hCu
    refine ⟨⟪ket n s t, u⟫_ℂ / ⟪ket n s t, v⟫_ℂ, sub_eq_zero.mp ?_⟩
    refine key _ (sub_mem (Submodule.smul_mem _ _ hv) hu) ?_ ?_
    · rw [map_sub, map_smul, h, hCu, smul_zero, sub_zero]
    · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hk, sub_self]
  refine finrank_eq_one_iff'.mpr ⟨⟨v, hv, LinearMap.mem_ker.mpr h⟩, fun h' ↦
    h0 (congrArg Subtype.val h'), fun u ↦ ?_⟩
  obtain ⟨c, hc⟩ := hspan u.val u.property.1 (LinearMap.mem_ker.mp u.property.2)
  exact ⟨c, Subtype.ext hc⟩

end SU3Vertex

end LGT
