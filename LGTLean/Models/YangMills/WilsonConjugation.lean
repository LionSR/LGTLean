/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.YangMills.Defs

/-!
# The electric energy conjugated by a Wilson line

Let `W(p)` be the matrix of operators of the Wilson line of a path `p` that follows no link twice,
and `W(p̄)` the Wilson line of the reversed path, its inverse and its adjoint. For an operator `X`
the sum `Σ_{ij} W(p̄)_{ji} X W(p)_{ij}`, the trace of the matrix product `W(p̄) (X ⊗ 1) W(p)`, is

* `N X` if `X` commutes with the link variables of `p`
  (`LGT.GaugeSystem.trace_reverse_mul_diagonal_mul_of_commute`), in particular for every Wilson loop
  (`LGT.YangMills.trace_reverse_mul_wilsonLoop_mul`);
* `N (E_e² + C) ± 2 E_{tr,e}` if `X = E_e²` is the electric energy of a link of `p` and
  `Σ_a T_a T_a = C` (`LGT.YangMills.exists_trace_reverse_mul_casimir_mul`), where
  `E_{tr} = Σ_a tr(T_a) E_a` (`LGT.RepFunctions.traceField`) vanishes for traceless generators.

For one link this is the Leibniz rule
`E² (U ψ) = U E² ψ + 2 Σ_a (E_a U) (E_a ψ) + (E² U) ψ`. The last term is `C U ψ`, and the
cross term is `-2 Σ_a tr(U⁻¹ T_a U) E_a ψ = -2 Σ_a tr(T_a) E_a ψ`. It vanishes for `SU(N)`;
for `U(N)` it is the electric field of the centre `U(1)`.

These are identities of operators; nothing is assumed on the coupling. They give the energy of the
string `W(p)_{ij} ψ` on any background `ψ`, and an upper bound on the string tension at every
coupling (`LGTLean/Models/YangMills/StringTensionUpper.lean`).

Source of the operators: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 590–631 and `eq:KS_Ham`,
line 699.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

/-! ### Traces of conjugated matrices of operators -/

section Trace

variable {n : Type*} [Fintype n] {A : Type*} [Ring A]

/-- If the entries of `P` commute with those of `M` and `Q`, and `Q P = 1`, then
`tr(P M Q) = tr M`. -/
theorem trace_mul_mul_of_commute [DecidableEq n] {P M Q : Matrix n n A}
    (hPM : ∀ i j k l, Commute (P i j) (M k l)) (hPQ : ∀ i j k l, Commute (P i j) (Q k l))
    (h : Q * P = 1) : (P * M * Q).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  have h1 : ∀ i b a, P i a * M a b * Q b i = M a b * (Q b i * P i a) := fun i b a ↦ by
    rw [(hPM i a a b).eq, mul_assoc, (hPQ i a b i).eq]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ b, ∑ i, ∑ a, M a b * (Q b i * P i a) = M b b := fun b ↦ by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Matrix.mul_apply, h, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun b _ ↦ h2 b

/-- A scalar matrix of operators commutes with a matrix whose entries commute with the operator. -/
theorem diagonal_mul_of_commute [DecidableEq n] {X : A} {M : Matrix n n A}
    (h : ∀ i j, Commute X (M i j)) :
    (Matrix.diagonal fun _ ↦ X) * M = M * Matrix.diagonal fun _ ↦ X := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, (h i j).eq]

/-- An operator that commutes with an invertible matrix of operators passes through it. -/
theorem trace_mul_diagonal_mul_of_commute [DecidableEq n] {X : A} {W' U' U W : Matrix n n A}
    (h : U' * U = 1) (hX : ∀ i j, Commute X (U i j)) :
    (W' * U' * (Matrix.diagonal fun _ ↦ X) * (U * W)).trace =
      (W' * (Matrix.diagonal fun _ ↦ X) * W).trace := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (W' * U'), diagonal_mul_of_commute hX,
    ← Matrix.mul_assoc, Matrix.mul_assoc W', h, Matrix.mul_one]

end Trace

namespace GaugeSystem

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- An operator that commutes with the link variables of a path commutes with its Wilson line. -/
theorem commute_wilsonLine_of_links {X : 𝒜} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, ∀ a b, Commute X (S.U e a b) ∧ Commute X (S.Urev e a b)) →
    ∀ i j, Commute X (S.wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · exact Commute.one_right X
    · exact Commute.zero_right X
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (h e (Finset.mem_insert_self _ _) i k).1.mul_right
        (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (Finset.mem_insert_of_mem he')) k j)
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun k _ ↦
      (h e (Finset.mem_insert_self _ _) i k).2.mul_right
        (commute_wilsonLine_of_links p (fun e' he' ↦ h e' (Finset.mem_insert_of_mem he')) k j)

/-- If `X` commutes with the link variables of `p`, then `tr(W(p̄) (X ⊗ 1) W(p)) = N X`. -/
theorem trace_reverse_mul_diagonal_mul_of_commute (hS : ∀ e, (S.link e).IsInvertible) {X : 𝒜}
    {x y : V} (p : Λ.Path x y)
    (h : ∀ e ∈ p.links, ∀ a b, Commute X (S.U e a b) ∧ Commute X (S.Urev e a b)) :
    (S.wilsonLine p.reverse * (Matrix.diagonal fun _ ↦ X) * S.wilsonLine p).trace =
      Fintype.card n • X := by
  rw [Matrix.mul_assoc, diagonal_mul_of_commute (S.commute_wilsonLine_of_links p h),
    ← Matrix.mul_assoc, S.wilsonLine_reverse_mul hS p, Matrix.one_mul, Matrix.trace_diagonal,
    Finset.sum_const, Finset.card_univ]

end GaugeSystem

/-! ### One link -/

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

/-- **The Leibniz rule for the electric energy**:
`E² (u f) = u E² f + 2 Σ_a (E_a u) (E_a f) + (E² u) f`. -/
theorem casimir_mul_apply (T : ι → lieAlgebra D) (u f : Space D) :
    casimir T (u * f) = u * casimir T f + 2 * ∑ a, leftGen D (T a) u * leftGen D (T a) f +
      casimir T u * f := by
  simp only [casimir_apply, leftGen_mul, map_add, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The electric field of the trace**, `E_{tr} = Σ_a tr(T_a) E_a`: the component of the electric
field along the centre `u(1)` of the Lie algebra. It vanishes for traceless generators. -/
def traceField (T : ι → lieAlgebra D) : Module.End 𝕜 (Space D) :=
  ∑ a, (T a).val.trace • leftGen D (T a)

theorem traceField_apply (T : ι → lieAlgebra D) (f : Space D) :
    traceField T f = ∑ a, (T a).val.trace • leftGen D (T a) f := by
  simp [traceField, LinearMap.sum_apply]

theorem traceField_eq_zero (htr : ∀ a, (T a).val.trace = 0) : traceField T = 0 := by
  simp [traceField, htr]

/-- **One link**: `Σ_{ai} (U⁻¹)_{ai} E² U_{ia} = N (E² + C) - 2 E_{tr}` for generators with
`Σ_a T_a T_a = C`. -/
theorem trace_linkUrev_mul_casimir_mul_linkU {C : 𝕜} (hC : ∑ a, (T a).val * (T a).val = C • 1) :
    (linkUrev D * (Matrix.diagonal fun _ ↦ casimir T) * linkU D).trace =
      Fintype.card n • (casimir T + C • 1) + (-2 : ℤ) • traceField T := by
  refine LinearMap.ext fun f ↦ ?_
  have h1 : ∑ a, ∑ i, coeffInv D a i * coeff D i a = algebraMap 𝕜 (Space D) (Fintype.card n) := by
    refine ext fun g ↦ ?_
    simp only [sum_apply, mul_apply, coeffInv_apply, coeff_apply, ← Matrix.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply_eq]
    simp
  have h2 : ∀ c, ∑ a, ∑ i, coeffInv D a i * leftGen D (T c) (coeff D i a) =
      algebraMap 𝕜 (Space D) (-(T c).val.trace) := fun c ↦ by
    refine ext fun g ↦ ?_
    simp only [sum_apply, mul_apply, coeffInv_apply, leftGen_coeff_apply, mul_neg,
      Finset.sum_neg_distrib, ← Matrix.mul_apply]
    change -(D g⁻¹ * ((T c).val * D g)).trace = -(T c).val.trace
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := linkUrev D * _),
    Matrix.mul_diagonal, LinearMap.sum_apply, mul_apply_eq_comp, linkU_apply, linkUrev_apply,
    casimir_mul_apply, casimir_coeff_of_eq_smul hC, mul_add, Finset.sum_add_distrib]
  have h3 : ∑ a, ∑ i, coeffInv D a i * (coeff D i a * casimir T f) =
      Fintype.card n • casimir T f := by
    simp only [← mul_assoc, ← Finset.sum_mul, h1]
    rw [← Algebra.smul_def, Nat.cast_smul_eq_nsmul]
  have h4 : ∑ a, ∑ i, coeffInv D a i *
      (2 * ∑ c, leftGen D (T c) (coeff D i a) * leftGen D (T c) f) = (-2 : ℤ) • traceField T f := by
    have h5 : ∀ a i, coeffInv D a i *
        (2 * ∑ c, leftGen D (T c) (coeff D i a) * leftGen D (T c) f) =
        ∑ c, (coeffInv D a i * leftGen D (T c) (coeff D i a)) * (2 * leftGen D (T c) f) :=
      fun a i ↦ by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [h5]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp only [← Finset.sum_mul, h2, traceField_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Algebra.smul_def, zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_neg]
    push_cast
    ring
  have h6 : ∑ a, ∑ i, coeffInv D a i * (C • coeff D i a * f) = Fintype.card n • C • f := by
    have h7 : ∀ a i, coeffInv D a i * (C • coeff D i a * f) =
        (coeffInv D a i * coeff D i a) * (C • f) := fun a i ↦ by
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_assoc]
    simp only [h7, ← Finset.sum_mul, h1]
    rw [← Algebra.smul_def, Nat.cast_smul_eq_nsmul]
  rw [h3, h4, h6, add_right_comm, ← nsmul_add]
  rfl

/-- **One link, backwards**: `Σ_{ai} U_{ai} E² (U⁻¹)_{ia} = N (E² + C) + 2 E_{tr}` for generators
with `Σ_a T_a T_a = C`. -/
theorem trace_linkU_mul_casimir_mul_linkUrev {C : 𝕜} (hC : ∑ a, (T a).val * (T a).val = C • 1) :
    (linkU D * (Matrix.diagonal fun _ ↦ casimir T) * linkUrev D).trace =
      Fintype.card n • (casimir T + C • 1) + (2 : ℤ) • traceField T := by
  refine LinearMap.ext fun f ↦ ?_
  have h1 : ∑ a, ∑ i, coeff D a i * coeffInv D i a = algebraMap 𝕜 (Space D) (Fintype.card n) := by
    refine ext fun g ↦ ?_
    simp only [sum_apply, mul_apply, coeffInv_apply, coeff_apply, ← Matrix.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
    simp
  have h2 : ∀ c, ∑ a, ∑ i, coeff D a i * leftGen D (T c) (coeffInv D i a) =
      algebraMap 𝕜 (Space D) (T c).val.trace := fun c ↦ by
    refine ext fun g ↦ ?_
    simp only [sum_apply, mul_apply, coeff_apply, leftGen_coeffInv_apply,
      ← Matrix.mul_apply]
    change (D g * (D g⁻¹ * (T c).val)).trace = (T c).val.trace
    rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := linkU D * _),
    Matrix.mul_diagonal, LinearMap.sum_apply, mul_apply_eq_comp, linkU_apply, linkUrev_apply,
    casimir_mul_apply, casimir_coeffInv_of_eq_smul hC, mul_add, Finset.sum_add_distrib]
  have h3 : ∑ a, ∑ i, coeff D a i * (coeffInv D i a * casimir T f) =
      Fintype.card n • casimir T f := by
    simp only [← mul_assoc, ← Finset.sum_mul, h1]
    rw [← Algebra.smul_def, Nat.cast_smul_eq_nsmul]
  have h4 : ∑ a, ∑ i, coeff D a i *
      (2 * ∑ c, leftGen D (T c) (coeffInv D i a) * leftGen D (T c) f) =
        (2 : ℤ) • traceField T f := by
    have h5 : ∀ a i, coeff D a i *
        (2 * ∑ c, leftGen D (T c) (coeffInv D i a) * leftGen D (T c) f) =
        ∑ c, (coeff D a i * leftGen D (T c) (coeffInv D i a)) * (2 * leftGen D (T c) f) :=
      fun a i ↦ by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    simp only [h5]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp only [← Finset.sum_mul, h2, traceField_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Algebra.smul_def, zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def]
    push_cast
    ring
  have h6 : ∑ a, ∑ i, coeff D a i * (C • coeffInv D i a * f) = Fintype.card n • C • f := by
    have h7 : ∀ a i, coeff D a i * (C • coeffInv D i a * f) =
        (coeff D a i * coeffInv D i a) * (C • f) := fun a i ↦ by
      rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_assoc]
    simp only [h7, ← Finset.sum_mul, h1]
    rw [← Algebra.smul_def, Nat.cast_smul_eq_nsmul]
  rw [h3, h4, h6, add_right_comm, ← nsmul_add]
  rfl

theorem commute_linkU_linkU (a b c d : n) : Commute (linkU D a b) (linkU D c d) :=
  LinearMap.ext fun f ↦ by simp [mul_apply_eq_comp, mul_left_comm]

theorem commute_linkU_linkUrev (a b c d : n) : Commute (linkU D a b) (linkUrev D c d) :=
  LinearMap.ext fun f ↦ by simp [mul_apply_eq_comp, mul_left_comm]

theorem commute_linkUrev_linkUrev (a b c d : n) : Commute (linkUrev D a b) (linkUrev D c d) :=
  LinearMap.ext fun f ↦ by simp [mul_apply_eq_comp, mul_left_comm]

end RepFunctions

/-! ### The lattice -/

namespace YangMills

open RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- The link variables of any two links commute. -/
theorem commute_U (e e' : E) (a b c d : n) :
    (Commute ((system Λ matter).U e a b) ((system Λ matter).U e' c d) ∧
      Commute ((system Λ matter).U e a b) ((system Λ matter).Urev e' c d)) ∧
    (Commute ((system Λ matter).Urev e a b) ((system Λ matter).U e' c d) ∧
      Commute ((system Λ matter).Urev e a b) ((system Λ matter).Urev e' c d)) := by
  by_cases h : e = e'
  · subst h
    exact ⟨⟨(commute_linkU_linkU a b c d).map ((system Λ matter).linkEmb e),
      (commute_linkU_linkUrev a b c d).map ((system Λ matter).linkEmb e)⟩,
      (commute_linkU_linkUrev c d a b).symm.map ((system Λ matter).linkEmb e),
      (commute_linkUrev_linkUrev a b c d).map ((system Λ matter).linkEmb e)⟩
  · exact ⟨⟨(system Λ matter).link_commute h _ _, (system Λ matter).link_commute h _ _⟩,
      (system Λ matter).link_commute h _ _, (system Λ matter).link_commute h _ _⟩

/-- **The Wilson lines commute with one another.** -/
theorem commute_wilsonLine_wilsonLine {x y z w : V} (p : Λ.Path x y) (q : Λ.Path z w)
    (i j k l : n) :
    Commute ((system Λ matter).wilsonLine p i j) ((system Λ matter).wilsonLine q k l) :=
  (system Λ matter).commute_wilsonLine_of_links q (fun e _ a b ↦
    ⟨((system Λ matter).commute_wilsonLine_of_links p (fun e' _ c d ↦
        (commute_U Λ matter e e' a b c d).1) i j).symm,
      ((system Λ matter).commute_wilsonLine_of_links p (fun e' _ c d ↦
        (commute_U Λ matter e e' a b c d).2) i j).symm⟩) k l

/-- **The Wilson loops pass through the string**: `Σ_{ij} W(p̄)_{ji} W(q) W(p)_{ij} = N W(q)`. -/
theorem trace_reverse_mul_wilsonLoop_mul {x y z : V} (p : Λ.Path x y) (q : Λ.Path z z) :
    ((system Λ matter).wilsonLine p.reverse *
      (Matrix.diagonal fun _ ↦ (system Λ matter).wilsonLoop q) *
      (system Λ matter).wilsonLine p).trace = Fintype.card n • (system Λ matter).wilsonLoop q :=
  (system Λ matter).trace_reverse_mul_diagonal_mul_of_commute
    (fun _ ↦ gaugeLink_isInvertible D) p fun e _ a b ↦
      ⟨Commute.sum_left _ _ _ fun i _ ↦ ((system Λ matter).commute_wilsonLine_of_links q
          (fun e' _ c d ↦ (commute_U Λ matter e e' a b c d).1) i i).symm,
        Commute.sum_left _ _ _ fun i _ ↦ ((system Λ matter).commute_wilsonLine_of_links q
          (fun e' _ c d ↦ (commute_U Λ matter e e' a b c d).2) i i).symm⟩

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

/-- An operator of a link outside of the path passes through the string. -/
theorem trace_reverse_mul_linkEmb_mul_of_notMem {x y : V} (p : Λ.Path x y) {e : E}
    (he : e ∉ p.links) (K : Module.End 𝕜 (Space D)) :
    ((system Λ matter).wilsonLine p.reverse *
      (Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e K) *
      (system Λ matter).wilsonLine p).trace = Fintype.card n • (system Λ matter).linkEmb e K :=
  (system Λ matter).trace_reverse_mul_diagonal_mul_of_commute
    (fun _ ↦ gaugeLink_isInvertible D) p fun e' he' _ _ ↦
      ⟨(system Λ matter).link_commute (fun h : e = e' ↦ he (h ▸ he')) _ _,
        (system Λ matter).link_commute (fun h : e = e' ↦ he (h ▸ he')) _ _⟩

/-- The step of the induction at the link itself: `u` is the link variable or its inverse. -/
theorem trace_reverse_mul_link_mul {e : E} {y z : V} (q : Λ.Path y z) (he : e ∉ q.links)
    {u' u : Matrix n n (Module.End 𝕜 (Space D))} {K K' : Module.End 𝕜 (Space D)}
    (h : (u' * (Matrix.diagonal fun _ ↦ K) * u).trace = K') :
    ((system Λ matter).wilsonLine q.reverse * u'.map ((system Λ matter).linkEmb e) *
      (Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e K) *
      (u.map ((system Λ matter).linkEmb e) * (system Λ matter).wilsonLine q)).trace =
      (system Λ matter).linkEmb e K' := by
  have hM : u'.map ((system Λ matter).linkEmb e) *
      (Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e K) *
      u.map ((system Λ matter).linkEmb e) =
      (u' * (Matrix.diagonal fun _ ↦ K) * u).map ((system Λ matter).linkEmb e) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
  have hP : ∀ i j k l, Commute ((system Λ matter).wilsonLine q.reverse i j)
      ((u' * (Matrix.diagonal fun _ ↦ K) * u).map ((system Λ matter).linkEmb e) k l) :=
    fun i j k l ↦ by
      refine (GaugeSystem.commute_wilsonLine_of_links (system Λ matter) q.reverse
        (fun e'' h'' a b ↦ ?_) i j).symm
      rw [Lattice.Path.links_reverse] at h''
      have hne : e ≠ e'' := fun h ↦ he (h ▸ h'')
      exact ⟨(system Λ matter).link_commute hne _ _, (system Λ matter).link_commute hne _ _⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc ((system Λ matter).wilsonLine q.reverse),
    Matrix.mul_assoc ((system Λ matter).wilsonLine q.reverse), hM,
    trace_mul_mul_of_commute hP
      (fun i j k l ↦ commute_wilsonLine_wilsonLine Λ matter _ _ i j k l)
      ((system Λ matter).wilsonLine_mul_wilsonLine_reverse (fun _ ↦ gaugeLink_isInvertible D) q),
    ← AddMonoidHom.map_trace, h]

/-- **The electric energy of a link of the string**:
`Σ_{ij} W(p̄)_{ji} E_e² W(p)_{ij} = N (E_e² + C) + s E_{tr,e}` for a link `e` of a path `p` that
follows no link twice and generators with `Σ_a T_a T_a = C`. The number `s` is `-2` or `2`, for a
link followed forwards or backwards. -/
theorem exists_trace_reverse_mul_casimir_mul {C : 𝕜}
    (hC : ∑ a, (T a).val * (T a).val = C • 1) {e : E} :
    ∀ {x y : V} (p : Λ.Path x y), p.links.card = p.length → e ∈ p.links →
      ∃ s : ℤ, ((system Λ matter).wilsonLine p.reverse *
        (Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e (casimir T)) *
        (system Λ matter).wilsonLine p).trace =
        (system Λ matter).linkEmb e
          (Fintype.card n • (casimir T + C • 1) + s • traceField T)
  | _, _, .nil _, _, he => absurd he (Finset.notMem_empty e)
  | _, _, .forward e' q, hp, he => by
    obtain ⟨he', hq⟩ := q.notMem_links_of_card e' hp
    rw [GaugeSystem.wilsonLine_reverse_forward, GaugeSystem.wilsonLine_forward]
    by_cases hee : e = e'
    · subst hee
      exact ⟨-2, trace_reverse_mul_link_mul Λ matter q he'
        (trace_linkUrev_mul_casimir_mul_linkU hC)⟩
    · rw [trace_mul_diagonal_mul_of_commute
        ((system Λ matter).Urev_mul_U e' (gaugeLink_isInvertible D))
        fun i j ↦ (system Λ matter).link_commute hee _ _]
      exact exists_trace_reverse_mul_casimir_mul hC q hq ((Finset.mem_insert.1 he).resolve_left hee)
  | _, _, .backward e' q, hp, he => by
    obtain ⟨he', hq⟩ := q.notMem_links_of_card e' hp
    rw [GaugeSystem.wilsonLine_reverse_backward, GaugeSystem.wilsonLine_backward]
    by_cases hee : e = e'
    · subst hee
      exact ⟨2, trace_reverse_mul_link_mul Λ matter q he'
        (trace_linkU_mul_casimir_mul_linkUrev hC)⟩
    · rw [trace_mul_diagonal_mul_of_commute
        ((system Λ matter).U_mul_Urev e' (gaugeLink_isInvertible D))
        fun i j ↦ (system Λ matter).link_commute hee _ _]
      exact exists_trace_reverse_mul_casimir_mul hC q hq ((Finset.mem_insert.1 he).resolve_left hee)

/-- The electric energy of any link, on the path or not, conjugated by a string. -/
theorem exists_trace_reverse_mul_smul_casimir_mul {C : 𝕜} (hC : ∑ a, (T a).val * (T a).val = C • 1)
    {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) (e : E) : ∃ s : ℤ, ∀ k : 𝕜,
    ((system Λ matter).wilsonLine p.reverse *
      (k • Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e (casimir T)) *
      (system Λ matter).wilsonLine p).trace = Fintype.card n •
        ((system Λ matter).linkEmb e (k • casimir T) +
          if e ∈ p.links then (k * C) • 1 else 0) +
        (k * s) • (system Λ matter).linkEmb e (traceField T) := by
  by_cases he : e ∈ p.links
  · obtain ⟨s, hs⟩ := exists_trace_reverse_mul_casimir_mul Λ matter hC p hp he
    refine ⟨s, fun k ↦ ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, map_smul, ite_eq_left he, hs, map_add,
      map_nsmul, map_zsmul, map_add, map_smul, map_one, smul_add k, smul_comm k (Fintype.card n),
      smul_add k, smul_smul k C, mul_smul k (s : 𝕜), Int.cast_smul_eq_zsmul]
  · refine ⟨0, fun k ↦ ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, map_smul, ite_eq_right he,
      trace_reverse_mul_linkEmb_mul_of_notMem Λ matter p he, add_zero, smul_comm, Int.cast_zero,
      mul_zero, zero_smul, add_zero]

/-- **The electric energy conjugated by a string**: for a path `p` that follows no link twice and
generators with `Σ_a T_a T_a = C`,
`Σ_{ij} W(p̄)_{ji} H_E W(p)_{ij} = N (H_E + k C |p|) + k Σ_e s_e E_{tr,e}` with `H_E = k Σ_e E_e²`
and integers `s_e`. The last sum vanishes for traceless generators. -/
theorem exists_trace_reverse_mul_electric_mul [Fintype E] {C : 𝕜}
    (hC : ∑ a, (T a).val * (T a).val = C • 1) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) : ∃ s : E → ℤ, ∀ k : 𝕜,
    ((system Λ matter).wilsonLine p.reverse *
      (Matrix.diagonal fun _ ↦ (system Λ matter).electric fun _ ↦ k • casimir T) *
      (system Λ matter).wilsonLine p).trace =
      Fintype.card n • ((system Λ matter).electric (fun _ ↦ k • casimir T) +
        (k * C * p.length) • 1) +
      ∑ e, (k * s e) • (system Λ matter).linkEmb e (traceField T) := by
  choose s hs using exists_trace_reverse_mul_smul_casimir_mul Λ matter hC p hp
  refine ⟨s, fun k ↦ ?_⟩
  have h1 : (Matrix.diagonal fun _ : n ↦ (system Λ matter).electric fun _ ↦ k • casimir T) =
      ∑ e, k • Matrix.diagonal fun _ ↦ (system Λ matter).linkEmb e (casimir T) := by
    ext1 i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, GaugeSystem.electric, map_smul]
    · simp [Matrix.diagonal_apply_ne _ h]
  have h3 : (system Λ matter).electric (fun _ ↦ k • casimir T) =
      ∑ e, (system Λ matter).linkEmb e (k • casimir T) := rfl
  rw [h1, h3, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Finset.sum_congr rfl fun e _ ↦ hs e k,
    Finset.sum_add_distrib, Finset.sum_nsmul, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, hp, ← Nat.cast_smul_eq_nsmul 𝕜 p.length, smul_smul,
    mul_comm (p.length : 𝕜)]

end YangMills

end LGT

end
