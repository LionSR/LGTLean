/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Analytic

/-!
# The dressing of a conjugated interaction

Let `m(x) = ∏_e μ_e(x_e)` be a product of functions of the sites without zeros, equal to one on the
vacuum states. Conjugation of the interaction by the diagonal matrix `m`, `V ↦ m V m⁻¹`, multiplies
the dressing of the vacuum by `m` (`LGT.ProductVacuum.dressing_conjDiag`). Two cases are used:

* `m(x) = e^{α |x|}`, with `|x|` the number of excited sites. If the conjugated interaction is weak,
  the dressing decays exponentially in the number of excited sites.
* `|m(x)| = 1`. If `m` commutes with the terms whose couplings are not zero, the dressing vanishes
  on the configurations with `m(x) ≠ 1` (`LGT.ProductVacuum.dressing_eq_zero_of_commute`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X}

private theorem exp_unit_conj {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : Aˣ) (a : A) : NormedSpace.exp (u * a * ((u⁻¹ : Aˣ) : A)) =
      u * NormedSpace.exp a * ((u⁻¹ : Aˣ) : A) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  exact NormedSpace.exp_units_conj u a

private theorem conjExp_unit_conj {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : Aˣ) (a V : A) : conjExp (u * a * ((u⁻¹ : Aˣ) : A)) (u * V * ((u⁻¹ : Aˣ) : A)) =
      u * conjExp a V * ((u⁻¹ : Aˣ) : A) := by
  have h1 : -(u * a * ((u⁻¹ : Aˣ) : A)) = u * -a * ((u⁻¹ : Aˣ) : A) := by
    rw [mul_neg, neg_mul]
  rw [conjExp, conjExp, h1, exp_unit_conj, exp_unit_conj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The product of functions of the sites. -/
def siteProd (μ : ∀ e, X e → ℂ) (x : Config X) : ℂ := ∏ e, μ e (x e)

variable (o) in
/-- Functions of the sites without zeros, equal to one on the vacuum states. -/
structure IsSiteFactor (μ : ∀ e, X e → ℂ) : Prop where
  vacuum : ∀ e, μ e (o e) = 1
  ne_zero : ∀ e a, μ e a ≠ 0

variable {μ : ∀ e, X e → ℂ}

namespace IsSiteFactor

omit [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem siteProd_ne_zero (h : IsSiteFactor o μ) (x : Config X) : siteProd μ x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun e _ ↦ h.ne_zero e (x e)

omit [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem siteProd_vacuum (h : IsSiteFactor o μ) : siteProd μ o = 1 :=
  Finset.prod_eq_one fun e _ ↦ h.vacuum e

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem siteProd_join (h : IsSiteFactor o μ) {x y : Config X} (hxy : Apart o x y) :
    siteProd μ (join o x y) = siteProd μ x * siteProd μ y := by
  rw [siteProd, siteProd, siteProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases h1 : x e = o e
  · simp [join, h1, h.vacuum]
  · simp [join, h1, (hxy e).resolve_left h1, h.vacuum]

/-- Multiplication by the product, as an invertible operator. -/
def unit (h : IsSiteFactor o μ) : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ where
  val := diag (siteProd μ)
  inv := diag fun x ↦ (siteProd μ x)⁻¹
  val_inv := ext_ket fun x ↦ by
    rw [mul_apply_eq_comp, diag_ket, map_smul, diag_ket, smul_smul,
      inv_mul_cancel₀ (h.siteProd_ne_zero x), one_smul, one_apply_eq_self]
  inv_val := ext_ket fun x ↦ by
    rw [mul_apply_eq_comp, diag_ket, map_smul, diag_ket, smul_smul,
      mul_inv_cancel₀ (h.siteProd_ne_zero x), one_smul, one_apply_eq_self]

theorem unit_apply (h : IsSiteFactor o μ) (f : L1 (Config X)) (x : Config X) :
    (h.unit : L1 (Config X) →L[ℂ] L1 (Config X)) f x = siteProd μ x * f x :=
  diag_apply _ f x

theorem unit_inv_vacuum (h : IsSiteFactor o μ) :
    ((h.unit⁻¹ : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ) : L1 (Config X) →L[ℂ] L1 (Config X))
      (ket o) = ket o := by
  change diag (fun x ↦ (siteProd μ x)⁻¹) (ket o) = ket o
  rw [diag_ket, h.siteProd_vacuum, inv_one, one_smul]

/-- The conjugate of a creation operator. -/
theorem unit_mul_creation (h : IsSiteFactor o μ) (T : Config X → ℂ) :
    (h.unit : L1 (Config X) →L[ℂ] L1 (Config X)) * creation (.trivial o) T *
        ((h.unit⁻¹ : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ) : L1 (Config X) →L[ℂ] L1 (Config X)) =
      creation (.trivial o) fun x ↦ siteProd μ x * T x := by
  rw [Units.mul_inv_eq_iff_eq_mul]
  change diag (siteProd μ) * _ = _ * diag (siteProd μ)
  refine ext_ket fun y ↦ ?_
  simp only [mul_apply_eq_comp, creation_ket, diag_ket, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [create_trivial_ket]
  split_ifs with hxy
  · rw [diag_ket, h.siteProd_join hxy, smul_smul, smul_smul]
    congr 1
    ring
  · simp

/-- The conjugate of an exponential. -/
theorem unit_mul_exp (h : IsSiteFactor o μ) (T : Config X → ℂ) :
    (h.unit : L1 (Config X) →L[ℂ] L1 (Config X)) * NormedSpace.exp (creation (.trivial o) T) *
        ((h.unit⁻¹ : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ) : L1 (Config X) →L[ℂ] L1 (Config X)) =
      NormedSpace.exp (creation (.trivial o) fun x ↦ siteProd μ x * T x) := by
  rw [← h.unit_mul_creation, exp_unit_conj]

/-- **The dressed vacuum of `m T`** is `m` times that of `T`. -/
theorem dressed_siteProd_mul (h : IsSiteFactor o μ) (T : Config X → ℂ) (z : Config X) :
    NormedSpace.exp (creation (.trivial o) fun x ↦ siteProd μ x * T x) (ket o) z =
      siteProd μ z * NormedSpace.exp (creation (.trivial o) T) (ket o) z := by
  rw [← h.unit_mul_exp, mul_apply_eq_comp, h.unit_inv_vacuum, mul_apply_eq_comp, h.unit_apply]

end IsSiteFactor

/-! ### The conjugated interaction -/

variable {ι : Type*} {S : ι → Finset E}

omit [DecidableEq E] [∀ e, DecidableEq (X e)] [∀ e, Fintype (X e)] in
/-- The quotient of the products depends on the sites where the configurations differ. -/
private theorem siteProd_div (hμ : IsSiteFactor o μ) {D : Finset E} {x y : Config X}
    (hxy : ∀ e ∉ D, x e = y e) :
    siteProd μ x / siteProd μ y = ∏ e ∈ D, μ e (x e) / μ e (y e) := by
  classical
  rw [siteProd, siteProd, ← Finset.prod_div_distrib]
  refine (Finset.prod_subset (Finset.subset_univ D) fun e _ he ↦ ?_).symm
  rw [hxy e he, div_self (hμ.ne_zero e _)]

/-- **The interaction conjugated by a product of functions of the sites**, `m V m⁻¹`. -/
def conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) : Interaction X S where
  term i := .of fun x y ↦ siteProd μ x / siteProd μ y * Φ.term i x y
  mem i := by
    obtain ⟨h0, h1⟩ := mem_supportedOperators_iff.1 (Φ.mem i)
    refine mem_supportedOperators_iff.2 ⟨fun x y h ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
    · rw [Matrix.of_apply, h0 x y h, mul_zero]
    · rw [Matrix.of_apply, Matrix.of_apply, h1 x y x' y' hx hy hxy hxy', siteProd_div hμ hxy,
        siteProd_div hμ hxy']
      congr 1
      exact Finset.prod_congr rfl fun e he ↦ by rw [hx e he, hy e he]

@[simp]
theorem conjDiag_term (hμ : IsSiteFactor o μ) (Φ : Interaction X S) (i : ι) (x y : Config X) :
    (conjDiag hμ Φ).term i x y = siteProd μ x / siteProd μ y * Φ.term i x y :=
  rfl

theorem coupled_conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) (c : ι → ℂ) (i : ι) :
    (coupled (conjDiag hμ Φ) c).term i = (conjDiag hμ (coupled Φ c)).term i := by
  ext x y
  rw [coupled_term, Matrix.smul_apply, conjDiag_term, conjDiag_term, coupled_term,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- A term that acts on no site does not change. -/
theorem nonempty_of_conjDiag_term_ne {hμ : IsSiteFactor o μ} {Φ : Interaction X S} {i : ι}
    (h : (conjDiag hμ Φ).term i ≠ Φ.term i) : (S i).Nonempty := by
  by_contra h1
  rw [Finset.not_nonempty_iff_eq_empty] at h1
  refine h (Matrix.ext fun x y ↦ ?_)
  rw [conjDiag_term]
  by_cases h2 : x = y
  · rw [h2, div_self (hμ.siteProd_ne_zero y), one_mul]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h2
    rw [(mem_supportedOperators_iff.1 (Φ.mem i)).1 x y ⟨e, by simp [h1], he⟩, mul_zero]

variable [Fintype ι] {ε : ∀ e, X e → ℝ}

theorem ofMatrix_sum_conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) :
    ofMatrix (∑ i, (conjDiag hμ Φ).term i) =
      (hμ.unit : L1 (Config X) →L[ℂ] L1 (Config X)) * ofMatrix (∑ i, Φ.term i) *
        ((hμ.unit⁻¹ : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ) :
          L1 (Config X) →L[ℂ] L1 (Config X)) := by
  rw [Units.eq_mul_inv_iff_mul_eq]
  change _ * diag (siteProd μ) = _
  refine ext_ket fun y ↦ ?_
  ext x
  rw [mul_apply_eq_comp, diag_ket, map_smul, PiLp.smul_apply, ofMatrix_ket_apply,
    mul_apply_eq_comp, hμ.unit_apply, ofMatrix_ket_apply, Matrix.sum_apply, Matrix.sum_apply,
    Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hμ.siteProd_ne_zero y
  rw [conjDiag_term, smul_eq_mul]
  field_simp

/-- The cluster map of the conjugated interaction. -/
theorem clusterStep_conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) (T : Config X → ℂ) :
    clusterStep ε (.trivial o) (conjDiag hμ Φ).term (fun x ↦ siteProd μ x * T x) =
      fun x ↦ siteProd μ x * clusterStep ε (.trivial o) Φ.term T x := by
  funext x
  have h1 : conjExp (creation (.trivial o) fun x ↦ siteProd μ x * T x)
      (ofMatrix (∑ i, (conjDiag hμ Φ).term i)) =
      (hμ.unit : L1 (Config X) →L[ℂ] L1 (Config X)) *
        conjExp (creation (.trivial o) T) (ofMatrix (∑ i, Φ.term i)) *
        ((hμ.unit⁻¹ : (L1 (Config X) →L[ℂ] L1 (Config X))ˣ) :
          L1 (Config X) →L[ℂ] L1 (Config X)) := by
    rw [ofMatrix_sum_conjDiag, ← hμ.unit_mul_creation, conjExp_unit_conj]
  rw [clusterStep, h1, mul_apply_eq_comp, hμ.unit_inv_vacuum, mul_apply_eq_comp, hμ.unit_apply,
    clusterStep]
  ring

theorem clusterIterate_conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) (c : ι → ℂ) (n : ℕ) :
    clusterIterate o ε (conjDiag hμ Φ) n c = fun x ↦ siteProd μ x * clusterIterate o ε Φ n c x := by
  induction n with
  | zero => funext x; exact (mul_zero _).symm
  | succ n ih =>
    rw [clusterIterate_succ, clusterIterate_succ, ih, ← clusterStep_conjDiag hμ]
    congr 1
    exact funext (coupled_conjDiag hμ Φ c)

/-- **The dressing of the conjugated interaction** is `m` times the dressing. -/
theorem dressing_conjDiag (hμ : IsSiteFactor o μ) (Φ : Interaction X S) (c : ι → ℂ)
    (hs : Summable fun n ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) :
    dressing o ε (conjDiag hμ Φ) c = fun x ↦ siteProd μ x * dressing o ε Φ c x := by
  have h1 : ∀ n, clusterIterate o ε (conjDiag hμ Φ) (n + 1) c -
      clusterIterate o ε (conjDiag hμ Φ) n c =
      siteProd μ * (clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) := fun n ↦ by
    rw [clusterIterate_conjDiag, clusterIterate_conjDiag, mul_sub]
    rfl
  rw [dressing_eq_tsum, dressing_eq_tsum, funext h1, hs.tsum_mul_left]
  rfl

/-- The series of the dressing converges. -/
theorem IsWeakPerturbationIn.summable_clusterIterate_sub {p : ENNReal} [Fact (1 ≤ p)]
    {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ < 1) :
    Summable fun n ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c :=
  Summable.of_norm_bounded (g := fun n ↦ 1 / k * ‖c‖ ^ (n + 1))
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg c) hc)).mul_left _)
    (h.norm_clusterIterate_succ_sub_le hc)

/-- **The dressing vanishes on the configurations with `m(x) ≠ 1`**, if `m` commutes with all terms
whose couplings are not zero. -/
theorem dressing_eq_zero_of_commute {p : ENNReal} [Fact (1 ≤ p)] {Φ : Interaction X S} {Δ v : ℝ}
    {k d : ℕ} (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) (hμ : IsSiteFactor o μ)
    (hcomm : ∀ i, c i ≠ 0 → (conjDiag hμ Φ).term i = Φ.term i) {x : Config X}
    (hx : siteProd μ x ≠ 1) : dressing o ε Φ c x = 0 := by
  have h1 : coupled (conjDiag hμ Φ) c = coupled Φ c := by
    have h2 : (coupled (conjDiag hμ Φ) c).term = (coupled Φ c).term := funext fun i ↦ by
      rw [coupled_term, coupled_term]
      by_cases h3 : c i = 0
      · rw [h3, zero_smul, zero_smul]
      · rw [hcomm i h3]
    rw [LocalInteraction.mk.injEq]
    exact h2
  have h2 : dressing o ε (conjDiag hμ Φ) c = dressing o ε Φ c := by
    have h4 : ∀ n, clusterIterate o ε (conjDiag hμ Φ) n c = clusterIterate o ε Φ n c := fun n ↦ by
      induction n with
      | zero => rw [clusterIterate_zero, clusterIterate_zero]
      | succ n ih => rw [clusterIterate_succ, clusterIterate_succ, ih, h1]
    rw [dressing_eq_tsum, dressing_eq_tsum]
    simp only [h4]
  have h3 := congrFun (h2.symm.trans (dressing_conjDiag hμ Φ c (h.summable_clusterIterate_sub hc)))
    x
  have h4 : (siteProd μ x - 1) * dressing o ε Φ c x = 0 := by
    rw [sub_mul, one_mul, ← h3, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hx)

end ProductVacuum

end LGT

end
