/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingGap
import LGTLean.Net.DistantChange

/-!
# Quantum Ising models with real couplings: distant couplings do not matter

`H_x = b Σ_p (1 - F_p) - Σ_e x_e σ_{src e} σ_{dst e}` on a finite graph, `b > 0`, with *real*
couplings `x_e` of any sign and `|x_e| ≤ K_e` (`LGT.Ising.isingEnergy`). `Ω_x` is the ground state
(`LGT.Ising.groundVector`). Let the ferromagnet with the couplings `K_e` have a gap `g > 0`.

* All `H_x` have a unique ground state and a gap of at least `g` (`LGT.Ising.isGapped_isingEnergy`).
* **Distant couplings do not matter** (`LGT.Ising.exists_update_le`): if one coupling is changed,
  the mean of an operator `A` on the sites `Z` changes by at most `C (|Z| + 1) ‖A‖ e^{-κ r}`, `r`
  the distance. `C` and `κ > 0` depend on `g` and on bounds for the couplings only.
* The same for any set of couplings, with the sum over them (`LGT.Ising.exists_change_le`).

*Proof.* The gap is that of `LGTLean/Examples/SignedIsingGap.lean`, for all couplings on the way
from `x` to `x'`; the rest is `ManyBody.exists_distant_change_le`, where the method and the origin
of the exponential rate are explained and credited. For weaker couplings of any sign
the ferromagnet with the couplings `K` has the smallest gap; for this comparison see the references
given there.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}

/-! ### The Hamiltonian -/

/-- The configuration with the spin at `p` flipped. -/
def flipVertex (p : V) (U : V → ℤ₂) : V → ℤ₂ := Function.update U p (Multiplicative.ofAdd 1 * U p)

/-- The matrix of the flip of the spin at `p`. -/
def flipVertexMatrix (p : V) : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ :=
  .of fun U U' ↦ if U' = flipVertex p U then 1 else 0

/-- The matrix of the product of the spins at `u` and `v`. -/
def pairMatrix (u v : V) : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ :=
  diagonal fun U ↦ ((signR (U u) * signR (U v) : ℝ) : ℂ)

/-- **The Hamiltonian** `b Σ_p (1 - F_p) - Σ_e x_e σ_{src e} σ_{dst e}` with real couplings. -/
def isingEnergy (src dst : E → V) (x : E → ℝ) (b : ℝ) :
    Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ :=
  ∑ p, (b : ℂ) • (1 - flipVertexMatrix p) + ∑ e, ((-x e : ℝ) : ℂ) • pairMatrix (src e) (dst e)

theorem flipVertexMatrix_mem (p : V) :
    flipVertexMatrix p ∈ supportedOperators (fun _ : V ↦ ℤ₂) {p} := by
  have h1 : ∀ x y : V → ℤ₂, (∀ a ∉ ({p} : Finset V), x a = y a) →
      (y = flipVertex p x ↔ y p = Multiplicative.ofAdd 1 * x p) := fun x y h ↦ by
    constructor
    · rintro rfl
      exact Function.update_self _ _ _
    · intro h2
      funext a
      by_cases ha : a = p
      · subst ha
        rw [h2, flipVertex, Function.update_self]
      · rw [flipVertex, Function.update_of_ne ha, h a (by simpa using ha)]
  refine mem_supportedOperators_iff.2 ⟨fun x y ⟨a, ha, hne⟩ ↦ ite_eq_right fun h ↦ hne ?_,
    fun x y x' y' hx hy hxy hxy' ↦ if_congr ?_ rfl rfl⟩
  · rw [h, flipVertex, Function.update_of_ne (by simpa using ha)]
  · rw [h1 x y hxy, h1 x' y' hxy', hx p (mem_singleton_self p), hy p (mem_singleton_self p)]

theorem pairMatrix_mem (u v : V) :
    pairMatrix u v ∈ supportedOperators (fun _ : V ↦ ℤ₂) {u, v} := by
  rw [mem_supportedOperators_iff]
  refine ⟨fun x y hxy ↦ diagonal_apply_ne _ fun h ↦ hxy.elim fun e' he ↦ he.2 (by rw [h]),
    fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
  have key : ∀ x y x' y' : V → ℤ₂, (∀ a ∈ ({u, v} : Finset V), x a = x' a) →
      (∀ a ∈ ({u, v} : Finset V), y a = y' a) → (∀ a ∉ ({u, v} : Finset V), x' a = y' a) →
        x = y → x' = y' := fun x y x' y' h1 h2 h4 hxy ↦ funext fun a ↦ by
    by_cases ha : a ∈ ({u, v} : Finset V)
    · rw [← h1 a ha, ← h2 a ha, hxy]
    · exact h4 a ha
  by_cases hxy : x = y
  · have hxy' : x' = y' := key x y x' y' h1 h2 h4 hxy
    have e1 := h1 u (by simp)
    have e2 := h1 v (by simp)
    rw [← hxy, ← hxy', pairMatrix, diagonal_apply_eq, diagonal_apply_eq, e1, e2]
  · have hxy' : x' ≠ y' := fun h ↦ hxy (key x' y' x y (fun a ha ↦ (h1 a ha).symm)
      (fun a ha ↦ (h2 a ha).symm) h3 h)
    rw [pairMatrix, diagonal_apply_ne _ hxy, diagonal_apply_ne _ hxy']

theorem isHermitian_flipVertexMatrix (p : V) : (flipVertexMatrix p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun U U' ↦ ?_
  have h0 : ∀ g : ℤ₂, Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * g) = g := by decide
  have h1 : ∀ U U' : V → ℤ₂, U = flipVertex p U' → U' = flipVertex p U := fun U U' h ↦ by
    rw [h]
    funext a
    by_cases ha : a = p
    · subst ha
      simp [flipVertex, h0]
    · simp [flipVertex, ha]
  change star (if U = flipVertex p U' then (1 : ℂ) else 0) = if U' = flipVertex p U then 1 else 0
  by_cases h : U = flipVertex p U'
  · rw [ite_eq_left h, ite_eq_left (h1 _ _ h), star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (h1 _ _ h'), star_zero]

theorem isHermitian_real_smul {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]

theorem isHermitian_pairMatrix (u v : V) : (pairMatrix u v).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

theorem norm_pairMatrix_le (u v : V) : ‖pairMatrix u v‖ ≤ 1 := by
  rw [pairMatrix, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun U ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rcases signR_eq (U u) with h | h <;> rcases signR_eq (U v) with h' | h' <;> rw [h, h'] <;>
    norm_num

/-! ### The gap -/

/-- The sign of a real coupling. -/
def couplingSign (x : E → ℝ) (e : E) : ℤˣ := if 0 ≤ x e then 1 else -1

theorem laplace_two (g : ℤ₂) :
    ClassHeat.laplace (cyclicWeight 2) g = if g = 1 then 1 else -1 := by
  have huniv : (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} := by decide
  have hne : (1 : ℤ₂) ≠ Multiplicative.ofAdd 1 := by decide
  have w0 : cyclicWeight 2 1 = 0 := by
    unfold cyclicWeight
    exact ite_eq_right (by decide)
  have w1 : cyclicWeight 2 (Multiplicative.ofAdd 1) = 1 := by
    unfold cyclicWeight
    exact ite_eq_left (by decide)
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rw [ClassHeat.laplace, huniv, sum_pair hne, w0, w1]
  rcases hg with rfl | rfl
  · simp [w0]
  · rw [ite_eq_right hne.symm, ite_eq_right hne.symm, w1]
    norm_num

/-- The two forms of the Hamiltonian. -/
theorem isingEnergy_eq (x : E → ℝ) (b : ℝ) : isingEnergy src dst x b =
    -(graphMatrix src dst (couplingSign x) (fun e ↦ |x e|) b).map ((↑) : ℝ → ℂ) -
      ((∑ e, |x e| : ℝ) : ℂ) • 1 := by
  ext U U'
  have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℂ) else 0) - (if P ∧ ¬Q then 1 else 0) =
        ((if P then if Q then 1 else -1 else 0 : ℝ) : ℂ) := fun P Q _ _ ↦ by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have h1 : ∀ p, (1 - flipVertexMatrix p : Matrix (Config fun _ : V ↦ ℤ₂) _ ℂ) U U' =
      ((if ∀ q ≠ p, U q = U' q then
        ClassHeat.laplace (cyclicWeight 2) (U p * (U' p)⁻¹) else 0 : ℝ) : ℂ) := fun p ↦ by
    have h0 : ∀ g g' : ℤ₂, (g * g'⁻¹ = 1 ↔ g' = g) ∧
        (¬ g' = g ↔ g' = Multiplicative.ofAdd 1 * g) := by decide
    have hflip : U' = flipVertex p U ↔ (∀ q ≠ p, U q = U' q) ∧ ¬ U' p = U p := by
      rw [(h0 (U p) (U' p)).2]
      constructor
      · rintro rfl
        exact ⟨fun q hq ↦ (Function.update_of_ne hq _ _).symm, Function.update_self _ _ _⟩
      · rintro ⟨h2, h3⟩
        funext q
        by_cases hq : q = p
        · subst hq; rw [h3, flipVertex, Function.update_self]
        · rw [flipVertex, Function.update_of_ne hq, h2 q hq]
    have heq : U = U' ↔ (∀ q ≠ p, U q = U' q) ∧ U' p = U p := by
      constructor
      · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
      · rintro ⟨h2, h3⟩
        funext q
        by_cases hq : q = p
        · rw [hq, h3]
        · exact h2 q hq
    rw [Matrix.sub_apply, Matrix.one_apply, flipVertexMatrix, of_apply, laplace_two,
      (if_congr heq rfl rfl : (if U = U' then (1 : ℂ) else 0) = _),
      (if_congr hflip rfl rfl : (if U' = flipVertex p U then (1 : ℂ) else 0) = _),
      if_congr (h0 (U p) (U' p)).1 rfl rfl]
    exact key _ _
  have h2 : ∀ e, |x e| * sgnR (couplingSign x e) = x e := fun e ↦ by
    unfold couplingSign
    split_ifs with h
    · simp [sgnR, abs_of_nonneg h]
    · simp [sgnR, abs_of_neg (not_le.1 h)]
  simp only [isingEnergy, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, h1, pairMatrix,
    diagonal_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.one_apply,
    graphMatrix, GroupFold.realEnergy, of_apply, graphPotential, smul_eq_mul]
  by_cases h : U = U'
  · subst h
    simp only [ite_true, mul_one]
    have h3 : ∑ e, |x e| * (1 - sgnR (couplingSign x e) *
        (signR (U (src e)) * signR (U (dst e)))) =
          ∑ e, |x e| - ∑ e, x e * (signR (U (src e)) * signR (U (dst e))) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ ↦ by rw [mul_sub, mul_one, ← mul_assoc, h2]
    rw [h3]
    push_cast
    simp only [neg_mul, sum_neg_distrib, mul_sum]
    ring
  · simp only [h, ite_false, mul_zero, sum_const_zero, add_zero]
    push_cast
    simp only [mul_sum]
    ring

/-- **A gap of the matrix `-H`** in the form for Hermitian complex matrices. -/
theorem isGapped_neg_map {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}
    (hM : M.IsHermitian) {i₀ : X} {g : ℝ} (hg : 0 < g)
    (h : ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ hM.eigenvalues i₀ - g) (c : ℝ) :
    IsGapped (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1) (-hM.eigenvalues i₀ - c) g ∧
      groundSpace (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1) (-hM.eigenvalues i₀ - c) =
        Submodule.span ℂ {WithLp.toLp 2 fun U ↦ (hM.eigenfunction i₀ U : ℂ)} ∧
      ‖WithLp.toLp 2 fun U ↦ (hM.eigenfunction i₀ U : ℂ)‖ = 1 := by
  set v : EuclideanSpace ℂ X := WithLp.toLp 2 fun U ↦ (hM.eigenfunction i₀ U : ℂ) with hv
  have hact : ∀ f : X → ℂ, (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1) *ᵥ f =
      -(M.map ((↑) : ℝ → ℂ) *ᵥ f) - (c : ℂ) • f := fun f ↦ by
    rw [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec]
  have hv1 : ‖v‖ = 1 := by
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, ← h1]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [hv, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  have hvM : M.map ((↑) : ℝ → ℂ) *ᵥ (fun U ↦ (hM.eigenfunction i₀ U : ℂ)) =
      (hM.eigenvalues i₀ : ℂ) • fun U ↦ (hM.eigenfunction i₀ U : ℂ) := funext fun U ↦ by
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (hM.mulVec_eigenfunction i₀) U)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h2 ⊢
    push_cast at h2
    exact h2
  have hvmem : v ∈ groundSpace (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1)
      (-hM.eigenvalues i₀ - c) := by
    rw [mem_groundSpace_iff_mulVec, hact, hv, hvM]
    push_cast
    module
  -- eigenvectors
  have heig : ∀ (f : X → ℂ) (μ : ℂ), f ≠ 0 →
      (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1) *ᵥ f = μ • f →
        (μ = ((-hM.eigenvalues i₀ - c : ℝ) : ℂ) ∧
          f = hM.coefficient f i₀ • fun U ↦ (hM.eigenfunction i₀ U : ℂ)) ∨
        ((-hM.eigenvalues i₀ - c + g : ℝ) : ℂ) ≤ μ := fun f μ hf hμ ↦ by
    rw [hact] at hμ
    have h1 : M.map ((↑) : ℝ → ℂ) *ᵥ f = (-μ - c) • f := by
      rw [sub_smul, neg_smul, ← hμ]
      abel
    obtain ⟨i, hi, h2⟩ := hM.eq_eigenvalue_of_complex hf h1
    have hμ' : μ = ((-hM.eigenvalues i - c : ℝ) : ℂ) := by
      push_cast
      linear_combination -hi
    by_cases hii : i = i₀
    · left
      rw [hii] at hμ'
      refine ⟨hμ', (h2 i₀ fun k hk ↦ ?_).2⟩
      rw [hi, Complex.ofReal_re, hii]
      linarith [h k hk]
    · right
      rw [hμ', Complex.real_le_real]
      linarith [h i hii]
  refine ⟨⟨fun hbot ↦ ?_, fun μ hμ ↦ ?_⟩, le_antisymm (fun ψ hψ ↦ ?_) ?_, hv1⟩
  · rw [hbot, Submodule.mem_bot] at hvmem
    rw [hvmem, norm_zero] at hv1
    exact zero_ne_one hv1
  · obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    have h1 := hψ.apply_eq_smul
    have h2 : (-M.map ((↑) : ℝ → ℂ) - (c : ℂ) • 1) *ᵥ WithLp.ofLp ψ = μ • WithLp.ofLp ψ :=
      congrArg WithLp.ofLp h1
    rcases heig _ μ (fun h0 ↦ hψ.2 (WithLp.ofLp_injective 2 h0)) h2 with h3 | h3
    · exact .inl h3.1
    · exact .inr h3
  · by_cases h0 : ψ = 0
    · rw [h0]; exact Submodule.zero_mem _
    rw [mem_groundSpace_iff_mulVec] at hψ
    rcases heig _ _ (fun h' ↦ h0 (WithLp.ofLp_injective 2 h')) hψ with h3 | h3
    · refine Submodule.mem_span_singleton.2 ⟨hM.coefficient (WithLp.ofLp ψ) i₀, ?_⟩
      exact WithLp.ofLp_injective 2 h3.2.symm
    · rw [Complex.real_le_real] at h3
      linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hvmem

variable (src dst) in
/-- **The ground state** of the model with the couplings `x`, a unit vector. -/
def groundVector (x : E → ℝ) (b : ℝ) : EuclideanSpace ℂ (Config fun _ : V ↦ ℤ₂) :=
  WithLp.toLp 2 fun U ↦ ((isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x)
    (fun e ↦ |x e|) b).eigenfunction (Finite.exists_max (isHermitian_graphMatrix (src := src)
      (dst := dst) (couplingSign x) (fun e ↦ |x e|) b).eigenvalues).choose U : ℂ)

variable (src dst) in
/-- The lowest energy. -/
def groundLevel (x : E → ℝ) (b : ℝ) : ℝ :=
  -(isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x)
    (fun e ↦ |x e|) b).eigenvalues (Finite.exists_max (isHermitian_graphMatrix (src := src)
      (dst := dst) (couplingSign x) (fun e ↦ |x e|) b).eigenvalues).choose - ∑ e, |x e|

variable (src dst) in
/-- The ferromagnet with the couplings `K` has a gap of at least `g`. -/
def HasFerroGap (K : E → ℝ) (b g : ℝ) : Prop :=
  ∃ i₁, ∀ i, i ≠ i₁ →
    (isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K b).eigenvalues i₁ - g

/-- **The gap for all real couplings `|x_e| ≤ K_e`.** -/
theorem isGapped_isingEnergy {K x : E → ℝ} {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (h : HasFerroGap src dst K b g) (hx : ∀ e, |x e| ≤ K e) :
    IsGapped (isingEnergy src dst x b) (groundLevel src dst x b) g ∧
      groundSpace (isingEnergy src dst x b) (groundLevel src dst x b) =
        Submodule.span ℂ {groundVector src dst x b} ∧ ‖groundVector src dst x b‖ = 1 := by
  obtain ⟨i₁, h₁⟩ := h
  rw [isingEnergy_eq]
  exact isGapped_neg_map _ hg (graphMatrix_gap_of_gap (fun e ↦ abs_nonneg (x e)) hb hx h₁ hg.le _
    (Finite.exists_max (isHermitian_graphMatrix (src := src) (dst := dst) (couplingSign x)
      (fun e ↦ |x e|) b).eigenvalues).choose_spec) _

/-! ### Distant couplings -/

variable (src dst) in
/-- The mean of an operator in the ground state. -/
def groundMean (x : E → ℝ) (b : ℝ) (A : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ) :
    ℂ := ⟪groundVector src dst x b, toEuclideanLin A (groundVector src dst x b)⟫_ℂ

/-- **A change of one distant coupling.** -/
theorem exists_update_le {g v β : ℝ} (hg : 0 < g) (hv : 0 < v) (hβ : 0 ≤ β) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] {src dst : E → V} {K : E → ℝ} {b : ℝ}, 0 < b → HasFerroGap src dst K b g →
      (∀ e, K e ≤ β) → (∀ j, ∑ e ∈ near (fun e ↦ {src e, dst e}) j, K e ≤ v) →
      ∀ {x : E → ℝ}, (∀ e, |x e| ≤ K e) → ∀ (e₀ : E) {y : ℝ}, |y| ≤ K e₀ →
      ∀ {d : V → ℕ}, (∀ e, d (src e) ≤ d (dst e) + 1 ∧ d (dst e) ≤ d (src e) + 1) →
        d (src e₀) = 0 → d (dst e₀) = 0 → ∀ {Z : Finset V} {r : ℕ}, (∀ z ∈ Z, r ≤ d z) →
      ∀ {A : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ},
        A ∈ supportedOperators (fun _ : V ↦ ℤ₂) Z →
        ‖groundMean src dst (Function.update x e₀ y) b A - groundMean src dst x b A‖ ≤
          C * (Z.card + 1) * ‖A‖ * Real.exp (-(κ * r)) := by
  obtain ⟨C, κ, hC, hκ, H⟩ := exists_distant_change_le hg hv (mul_nonneg zero_le_two hβ)
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro V E _ _ _ _ src dst K b hb hgap hKβ hKv x hx e₀ y hy d hd hd1 hd2 Z r hZ A hA
  set z : ℝ → E → ℝ := fun s ↦ Function.update x e₀ (x e₀ + s * (y - x e₀)) with hz
  have hzu : ∀ s, z s e₀ = x e₀ + s * (y - x e₀) := fun s ↦ Function.update_self _ _ _
  have hzn : ∀ s e, e ≠ e₀ → z s e = x e := fun s e he ↦ Function.update_of_ne he _ _
  have hzK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, |z s e| ≤ K e := fun s hs e ↦ by
    by_cases he : e = e₀
    · subst he
      rw [hzu, show x e + s * (y - x e) = (1 - s) * x e + s * y by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
      nlinarith [mul_le_mul_of_nonneg_left (hx e) (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left hy hs.1]
    · rw [hzn s e he]
      exact hx e
  have h0 : z 0 = x := by simp [hz]
  have h1 : z 1 = Function.update x e₀ y := by simp [hz]
  have hnorm : ∀ (r : ℝ) (e : E), ‖((r : ℝ) : ℂ) • pairMatrix (src e) (dst e)‖ ≤ |r| := fun r e ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (norm_pairMatrix_le _ _)
  have main := H (𝔄 := matrixNet fun _ : V ↦ ℤ₂) (S := fun e ↦ {src e, dst e})
    (D := fun p ↦ (b : ℂ) • (1 - flipVertexMatrix p))
    (h := fun s e ↦ ((-z s e : ℝ) : ℂ) • pairMatrix (src e) (dst e))
    (B := ((-(y - x e₀) : ℝ) : ℂ) • pairMatrix (src e₀) (dst e₀)) (k₀ := e₀)
    (fun p ↦ Subalgebra.smul_mem _ (sub_mem (one_mem _)
      (mem_matrixNet_region.2 (flipVertexMatrix_mem p))) _)
    (fun p ↦ isHermitian_real_smul (isHermitian_one.sub (isHermitian_flipVertexMatrix p)) b)
    (fun s _ e ↦ Subalgebra.smul_mem _ (mem_matrixNet_region.2 (pairMatrix_mem _ _)) _)
    (fun s _ e ↦ isHermitian_real_smul (isHermitian_pairMatrix _ _) _)
    (fun s hs j ↦ (sum_le_sum fun e _ ↦ (hnorm _ e).trans
      ((abs_neg _).trans_le (hzK s hs e))).trans (hKv j))
    (Subalgebra.smul_mem _ (mem_matrixNet_region.2 (pairMatrix_mem _ _)) _)
    ((hnorm _ e₀).trans (by
      rw [abs_neg]
      refine (abs_sub _ _).trans ?_
      linarith [hx e₀, hKβ e₀]))
    (fun s s' ↦ by
      rw [← sum_sub_distrib, sum_eq_single e₀]
      · rw [← sub_smul, smul_smul]
        congr 1
        rw [hzu, hzu]
        push_cast
        ring
      · intro e _ he
        rw [hzn s e he, hzn s' e he, sub_self]
      · exact fun h ↦ (h (mem_univ _)).elim)
    (E := fun s ↦ groundLevel src dst (z s) b) (Ω := fun s ↦ groundVector src dst (z s) b)
    (fun s hs ↦ (isGapped_isingEnergy hb hg hgap (hzK s hs)).1)
    (fun s hs ↦ (isGapped_isingEnergy hb hg hgap (hzK s hs)).2.1)
    (fun s hs ↦ (isGapped_isingEnergy hb hg hgap (hzK s hs)).2.2) (d := d)
    (fun e u hu v hv ↦ by
      have h3 := hd e
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega)
    (fun u hu ↦ by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [hd1, hd2]) hZ (mem_matrixNet_region.2 hA)
  rw [h0, h1] at main
  exact main

/-- **Changes of many distant couplings.** -/
theorem exists_change_le {g v β : ℝ} (hg : 0 < g) (hv : 0 < v) (hβ : 0 ≤ β) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] {src dst : E → V} {K : E → ℝ} {b : ℝ}, 0 < b → HasFerroGap src dst K b g →
      (∀ e, K e ≤ β) → (∀ j, ∑ e ∈ near (fun e ↦ {src e, dst e}) j, K e ≤ v) →
      ∀ {x x' : E → ℝ}, (∀ e, |x e| ≤ K e) → (∀ e, |x' e| ≤ K e) →
      ∀ {d : E → V → ℕ}, (∀ e₀ e, d e₀ (src e) ≤ d e₀ (dst e) + 1 ∧
        d e₀ (dst e) ≤ d e₀ (src e) + 1) → (∀ e₀, d e₀ (src e₀) = 0) → (∀ e₀, d e₀ (dst e₀) = 0) →
      ∀ {Z : Finset V} {r : E → ℕ}, (∀ e, ∀ z ∈ Z, r e ≤ d e z) →
      ∀ {A : Matrix (Config fun _ : V ↦ ℤ₂) (Config fun _ : V ↦ ℤ₂) ℂ},
        A ∈ supportedOperators (fun _ : V ↦ ℤ₂) Z →
        ‖groundMean src dst x' b A - groundMean src dst x b A‖ ≤
          C * (Z.card + 1) * ‖A‖ * ∑ e with x e ≠ x' e, Real.exp (-(κ * r e)) := by
  classical
  obtain ⟨C, κ, hC, hκ, H⟩ := exists_update_le hg hv hβ
  refine ⟨C, κ, hC, hκ, ?_⟩
  intro V E _ _ _ _ src dst K b hb hgap hKβ hKv x x' hx hx' d hd hd1 hd2 Z r hZ A hA
  have key : ∀ F : Finset E,
      ‖groundMean src dst (F.piecewise x' x) b A - groundMean src dst x b A‖ ≤
        C * (Z.card + 1) * ‖A‖ * ∑ e ∈ F, Real.exp (-(κ * r e)) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | insert e F he ih =>
      have h1 := H hb hgap hKβ hKv (x := F.piecewise x' x) (fun e' ↦ by
        by_cases h : e' ∈ F
        · rw [piecewise_eq_of_mem _ _ _ h]; exact hx' e'
        · rw [piecewise_eq_of_notMem _ _ _ h]; exact hx e') e (hx' e) (hd e) (hd1 e) (hd2 e)
        (hZ e) hA
      rw [← piecewise_insert] at h1
      rw [sum_insert he, mul_add]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (groundMean src dst (F.piecewise x' x) b A)
        _).trans (add_le_add h1 ih)
  have h1 := key {e | x e ≠ x' e}
  have h2 : ({e | x e ≠ x' e} : Finset E).piecewise x' x = x' := funext fun e ↦ by
    by_cases h : x e = x' e
    · rw [piecewise_eq_of_notMem _ _ _ (by simp [h]), h]
    · rw [piecewise_eq_of_mem _ _ _ (by simp [h])]
  rwa [h2] at h1

end LGT.Ising
