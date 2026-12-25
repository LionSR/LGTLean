/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.AngularMomentum
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The link algebra of the `SU(2)` quantum link model

The `SU(2)` quantum link model replaces the entries of the link matrix by operators:
`U = U⁰ 1 + i U^a τ^a`, which together with the left and right electric operators `L_a`, `R_a`
generate the Lie algebra of `SO(5)` (`LGT.QuantumLinkSU2.IsLinkAlgebra`; Maibach, Klein and Urbach,
arXiv:2602.23213v3, `main.tex`, lines 244–268, together with `eq:ULR`). The relations of the source
with the tensor `ε` are written here with cyclic indices in `Fin 3`: `ε_{a,a+1,a+2} = 1`.

## Main results

* `LGT.QuantumLinkSU2.IsLinkAlgebra.le_inner_electric`: if no state other than zero is annihilated
  by all electric operators, then `L² + R² ≥ 3/4`.
* `LGT.QuantumLinkSU2.IsLinkAlgebra.eq_zero_of_singlet`: **in an irreducible representation in which
  `L²` and `R²` are different, no state other than zero is annihilated by the electric operators**.
  On the kernel of `L² - R²` and its commutators with the link operators, all generators act; a
  state without electric flux belongs to it.
* `LGT.QuantumLinkSU2.IsLinkAlgebra.le_inner_electric_of_ne`: hence `L² + R² ≥ 3/4` in every such
  representation, whatever its dimension. In the link space of the lattice gauge theory, `L² = R²`
  and the state of zero flux has `L² + R² = 0`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumLinkSU2

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The link algebra of the `SU(2)` quantum link model**: the operators `L_a`, `R_a`, `U⁰`, `U^a`
of one link, symmetric, with the commutation relations of the Lie algebra of `SO(5)`;
arXiv:2602.23213v3, `main.tex`, `eq:ULR` and lines 244–266. The relations of `L` and `R` with
`U⁰ 1 + i U^a τ^a` are written for the components. -/
structure IsLinkAlgebra (L R U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) : Prop where
  left : IsAngularMomentum L
  right : IsAngularMomentum R
  symm_zero : U0.IsSymmetric
  symm : ∀ a, (U a).IsSymmetric
  left_right : ∀ a b, L a * R b = R b * L a
  left_zero : ∀ a, L a * U0 - U0 * L a = -(Complex.I / 2) • U a
  right_zero : ∀ a, R a * U0 - U0 * R a = (Complex.I / 2) • U a
  left_same : ∀ a, L a * U a - U a * L a = (Complex.I / 2) • U0
  left_next : ∀ a, L a * U (a + 1) - U (a + 1) * L a = (Complex.I / 2) • U (a + 2)
  left_prev : ∀ a, L a * U (a + 2) - U (a + 2) * L a = -(Complex.I / 2) • U (a + 1)
  right_same : ∀ a, R a * U a - U a * R a = -(Complex.I / 2) • U0
  right_next : ∀ a, R a * U (a + 1) - U (a + 1) * R a = (Complex.I / 2) • U (a + 2)
  right_prev : ∀ a, R a * U (a + 2) - U (a + 2) * R a = -(Complex.I / 2) • U (a + 1)
  zero_same : ∀ a, U0 * U a - U a * U0 = Complex.I • (R a - L a)
  same_next : ∀ a, U a * U (a + 1) - U (a + 1) * U a = Complex.I • (R (a + 2) + L (a + 2))

/-- The electric energy of a link, `L² + R²`. -/
def electric (L R : Fin 3 → Module.End ℂ W) : Module.End ℂ W := casimir L + casimir R

/-- The generators of the link algebra in one family. -/
def generator (L R U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) :
    Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit → Module.End ℂ W :=
  Sum.elim L (Sum.elim R (Sum.elim U fun _ ↦ U0))

/-- A representation of the link algebra is irreducible: every subspace invariant under the
generators is zero or everything. -/
def IsIrreducible (L R U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) : Prop :=
  ∀ K : Submodule ℂ W, (∀ i, ∀ v ∈ K, generator L R U U0 i v ∈ K) → K = ⊥ ∨ K = ⊤

namespace IsLinkAlgebra

variable {L R U : Fin 3 → Module.End ℂ W} {U0 : Module.End ℂ W} (h : IsLinkAlgebra L R U U0)

section Bound

variable [FiniteDimensional ℂ W]
include h

omit [FiniteDimensional ℂ W] in
theorem commute_casimir : casimir L * casimir R = casimir R * casimir L := by
  have e : ∀ a b, Commute (L a) (R b) := h.left_right
  have e1 : ∀ a, Commute (L a) (casimir R) := fun a ↦
    (((e a 0).mul_right (e a 0)).add_right ((e a 1).mul_right (e a 1))).add_right
      ((e a 2).mul_right (e a 2))
  exact (((e1 0).mul_left (e1 0)).add_left ((e1 1).mul_left (e1 1))).add_left
      ((e1 2).mul_left (e1 2))

omit [FiniteDimensional ℂ W] in
theorem electric_isSymmetric : (electric L R).IsSymmetric :=
  h.left.casimir_isSymmetric.add h.right.casimir_isSymmetric

/-- **Without a state of zero flux the electric energy of a link is at least `3/4`.** -/
theorem le_inner_electric (h0 : ∀ v, (∀ a, L a v = 0) → (∀ a, R a v = 0) → v = 0) (v : W) :
    3 / 4 * ‖v‖ ^ 2 ≤ (⟪v, electric L R v⟫_ℂ).re := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have : Nontrivial W := ⟨⟨v, 0, hv⟩⟩
  have hs := h.electric_isSymmetric
  -- the smallest eigenvalue
  have he := hs.hasEigenvalue_iInf_of_finiteDimensional
  set l : ℝ := ⨅ x : { x : W // x ≠ 0 }, RCLike.re ⟪electric L R x, (x : W)⟫_ℂ / ‖(x : W)‖ ^ 2
    with hl
  let F := Module.End.eigenspace (electric L R) (l : ℂ)
  have hF : ∀ x ∈ F, casimir L x ∈ F := fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have e : electric L R * casimir L = casimir L * electric L R := by
      rw [electric, add_mul, mul_add, h.commute_casimir]
    rw [← mul_apply_eq_comp, e, mul_apply_eq_comp, hx, map_smul]
  obtain ⟨w, hw⟩ := he.exists_hasEigenvector
  have : Nontrivial F := ⟨⟨⟨w, hw.1⟩, 0, fun h0 ↦ hw.2 (congrArg Subtype.val h0)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((casimir L).restrict hF)
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have hu0 : (u : W) ≠ 0 := fun h0 ↦ hu.2 (Subtype.ext h0)
  have hu1 : casimir L u = c • (u : W) := congrArg Subtype.val hu.apply_eq_smul
  have hreal : (starRingEnd ℂ) c = c :=
    h.left.casimir_isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hu1, hu0⟩))
  obtain ⟨m, rfl⟩ := Complex.conj_eq_iff_real.1 hreal
  have hu2 : electric L R u = (l : ℂ) • (u : W) := Module.End.mem_eigenspace_iff.1 u.property
  have hu3 : casimir R u = ((l - m : ℝ) : ℂ) • (u : W) := by
    have e : casimir R u = electric L R u - casimir L u := by
      rw [electric, LinearMap.add_apply]; abel
    rw [e, hu1, hu2]; push_cast; module
  have hbound : 3 / 4 ≤ l := by
    rcases h.left.casimir_eq_zero_or_le hu0 hu1 with h1 | h1 <;>
    rcases h.right.casimir_eq_zero_or_le hu0 hu3 with h2 | h2
    · refine absurd (h0 u (h.left.apply_eq_zero_of_casimir ?_)
        (h.right.apply_eq_zero_of_casimir ?_)) hu0
      · rw [hu1, h1]; simp
      · rw [hu3, h2]; simp
    all_goals linarith
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hle : l ≤ RCLike.re ⟪electric L R v, v⟫_ℂ / ‖v‖ ^ 2 := by
    refine ciInf_le ⟨0, ?_⟩ (⟨v, hv⟩ : { x : W // x ≠ 0 })
    rintro _ ⟨x, rfl⟩
    refine div_nonneg ?_ (by positivity)
    rw [hs, electric, LinearMap.add_apply, inner_add_right, h.left.inner_casimir,
      h.right.inner_casimir, ← Complex.ofReal_add]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    positivity
  rw [le_div_iff₀ hv2, hs] at hle
  exact (mul_le_mul_of_nonneg_right hbound hv2.le).trans hle

end Bound

section Asymmetry

/-- The symmetrized product. -/
private def J (x y : Module.End ℂ W) : Module.End ℂ W := x * y + y * x

/-- The commutator. -/
private def C (x y : Module.End ℂ W) : Module.End ℂ W := x * y - y * x

private theorem J_comm (x y : Module.End ℂ W) : J x y = J y x := add_comm _ _
private theorem J_add (x y z : Module.End ℂ W) : J x (y + z) = J x y + J x z := by
  simp only [J]; noncomm_ring
private theorem J_sub (x y z : Module.End ℂ W) : J x (y - z) = J x y - J x z := by
  simp only [J]; noncomm_ring
private theorem add_J (x y z : Module.End ℂ W) : J (x + y) z = J x z + J y z := by
  simp only [J]; noncomm_ring
private theorem sub_J (x y z : Module.End ℂ W) : J (x - y) z = J x z - J y z := by
  simp only [J]; noncomm_ring
private theorem J_smul (c : ℂ) (x y : Module.End ℂ W) : J x (c • y) = c • J x y := by
  simp only [J, mul_smul_comm, smul_mul_assoc, smul_add]
private theorem smul_J (c : ℂ) (x y : Module.End ℂ W) : J (c • x) y = c • J x y := by
  simp only [J, mul_smul_comm, smul_mul_assoc, smul_add]
private theorem J_self (x : Module.End ℂ W) : J x x = (2 : ℂ) • (x * x) := by
  simp only [J]; module
private theorem C_J (x y z : Module.End ℂ W) : C (J x y) z = J (C x z) y + J x (C y z) := by
  simp only [J, C]; noncomm_ring
private theorem C_sq (x z : Module.End ℂ W) : C (x * x) z = J x (C x z) := by
  simp only [J, C]; noncomm_ring
private theorem add_C (x y z : Module.End ℂ W) : C (x + y) z = C x z + C y z := by
  simp only [C]; noncomm_ring
private theorem sub_C (x y z : Module.End ℂ W) : C (x - y) z = C x z - C y z := by
  simp only [C]; noncomm_ring
private theorem smul_C (c : ℂ) (x y : Module.End ℂ W) : C (c • x) y = c • C x y := by
  simp only [C, mul_smul_comm, smul_mul_assoc, smul_sub]
private theorem C_self (x : Module.End ℂ W) : C x x = 0 := sub_self _
private theorem C_swap (x y : Module.End ℂ W) : C x y = -C y x := (neg_sub _ _).symm

/-- The square of an angular momentum with the summation started at the index `d`. -/
theorem casimir_eq (L : Fin 3 → Module.End ℂ W) (d : Fin 3) :
    casimir L = L d * L d + L (d + 1) * L (d + 1) + L (d + 2) * L (d + 2) := by
  fin_cases d
  · rfl
  · change _ = L 1 * L 1 + L 2 * L 2 + L 0 * L 0
    rw [casimir]; abel
  · change _ = L 2 * L 2 + L 0 * L 0 + L 1 * L 1
    rw [casimir]; abel

/-- The difference of the electric energies of the two ends of a link. -/
def asymmetry (L R : Fin 3 → Module.End ℂ W) : Module.End ℂ W := casimir L - casimir R

/-- The commutator of the asymmetry with `U⁰`. -/
private def w0 (L R U : Fin 3 → Module.End ℂ W) (d : Fin 3) : Module.End ℂ W :=
  -(Complex.I / 2) • (J (L d + R d) (U d) + J (L (d + 1) + R (d + 1)) (U (d + 1)) +
    J (L (d + 2) + R (d + 2)) (U (d + 2)))

/-- The commutator of the asymmetry with `U^d`. -/
private def w (L R U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) (d : Fin 3) :
    Module.End ℂ W :=
  (Complex.I / 2) • (J (L d + R d) U0 - J (L (d + 1) - R (d + 1)) (U (d + 2)) +
    J (L (d + 2) - R (d + 2)) (U (d + 1)))

private theorem shifts (d : Fin 3) : d + 1 + 1 = d + 2 ∧ d + 1 + 2 = d ∧ d + 2 + 1 = d ∧
    d + 2 + 2 = d + 1 := by decide +revert

include h

/-- All commutators with the link operators, with the indices counted from `d`. -/
private theorem table (d : Fin 3) :
    C (L d) (U d) = (Complex.I / 2) • U0 ∧ C (R d) (U d) = -(Complex.I / 2) • U0 ∧
    C (L d) (U (d + 1)) = (Complex.I / 2) • U (d + 2) ∧
    C (R d) (U (d + 1)) = (Complex.I / 2) • U (d + 2) ∧
    C (L d) (U (d + 2)) = -(Complex.I / 2) • U (d + 1) ∧
    C (R d) (U (d + 2)) = -(Complex.I / 2) • U (d + 1) ∧
    C (L (d + 1)) (U d) = -(Complex.I / 2) • U (d + 2) ∧
    C (R (d + 1)) (U d) = -(Complex.I / 2) • U (d + 2) ∧
    C (L (d + 2)) (U d) = (Complex.I / 2) • U (d + 1) ∧
    C (R (d + 2)) (U d) = (Complex.I / 2) • U (d + 1) ∧
    C (U d) (U (d + 1)) = Complex.I • (R (d + 2) + L (d + 2)) ∧
    C (U (d + 1)) (U d) = -(Complex.I • (R (d + 2) + L (d + 2))) ∧
    C (U (d + 2)) (U d) = Complex.I • (R (d + 1) + L (d + 1)) ∧
    C (U d) (U (d + 2)) = -(Complex.I • (R (d + 1) + L (d + 1))) := by
  obtain ⟨s1, s2, s3, s4⟩ := shifts d
  have a1 := h.left_prev (d + 1); have a2 := h.right_prev (d + 1)
  have a3 := h.left_next (d + 2); have a4 := h.right_next (d + 2)
  have a5 := h.same_next (d + 2)
  rw [s1, s2] at a1 a2; rw [s3, s4] at a3 a4 a5
  refine ⟨h.left_same d, h.right_same d, h.left_next d, h.right_next d, h.left_prev d,
    h.right_prev d, a1, a2, a3, a4, h.same_next d, ?_, a5, ?_⟩
  · rw [C_swap]; exact congrArg _ (h.same_next d)
  · rw [C_swap]; exact congrArg _ a5

private theorem table0 (d : Fin 3) :
    C (L d) U0 = -(Complex.I / 2) • U d ∧ C (R d) U0 = (Complex.I / 2) • U d ∧
    C (U d) U0 = -(Complex.I • (R d - L d)) ∧ C U0 (U d) = Complex.I • (R d - L d) :=
  ⟨h.left_zero d, h.right_zero d, by rw [C_swap]; exact congrArg _ (h.zero_same d), h.zero_same d⟩

private theorem asymmetry_zero (d : Fin 3) : C (asymmetry L R) U0 = w0 L R U d := by
  obtain ⟨a1, a2, -⟩ := h.table0 d
  obtain ⟨b1, b2, -⟩ := h.table0 (d + 1)
  obtain ⟨c1, c2, -⟩ := h.table0 (d + 2)
  rw [asymmetry, casimir_eq L d, casimir_eq R d, w0]
  simp only [sub_C, add_C, C_sq, a1, a2, b1, b2, c1, c2, J_smul, add_J]
  module

private theorem asymmetry_link (d : Fin 3) : C (asymmetry L R) (U d) = w L R U U0 d := by
  obtain ⟨a1, a2, -, -, -, -, a3, a4, a5, a6, -⟩ := h.table d
  rw [asymmetry, casimir_eq L d, casimir_eq R d, w]
  simp only [sub_C, add_C, C_sq, a1, a2, a3, a4, a5, a6, J_smul, add_J, sub_J]
  module

private theorem w0_zero (d : Fin 3) : C (w0 L R U d) U0 = asymmetry L R := by
  obtain ⟨a1, a2, a3, -⟩ := h.table0 d
  obtain ⟨b1, b2, b3, -⟩ := h.table0 (d + 1)
  obtain ⟨c1, c2, c3, -⟩ := h.table0 (d + 2)
  rw [asymmetry, casimir_eq L d, casimir_eq R d, w0]
  simp only [smul_C, add_C, C_J, a1, a2, a3, b1, b2, b3, c1, c2, c3]
  simp only [J]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
  simp only [h.left_right]
  match_scalars <;> ring_nf <;> simp

private theorem w0_link (d : Fin 3) : C (w0 L R U d) (U d) = 0 := by
  obtain ⟨a1, a2, -, -, -, -, a3, a4, a5, a6, -, a7, a8, -⟩ := h.table d
  rw [w0]
  simp only [smul_C, add_C, C_J, a1, a2, a3, a4, a5, a6, a7, a8, C_self]
  simp only [J]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, mul_zero, zero_mul]
  module

private theorem w_zero (d : Fin 3) : C (w L R U U0 d) U0 = 0 := by
  obtain ⟨a1, a2, a3, -⟩ := h.table0 d
  obtain ⟨b1, b2, b3, -⟩ := h.table0 (d + 1)
  obtain ⟨c1, c2, c3, -⟩ := h.table0 (d + 2)
  rw [w]
  simp only [smul_C, add_C, sub_C, C_J, a1, a2, b1, b2, b3, c1, c2, c3, C_self]
  simp only [J]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul,
    mul_zero, zero_mul]
  module

private theorem w_same (d : Fin 3) : C (w L R U U0 d) (U d) = asymmetry L R := by
  obtain ⟨a1, a2, -, -, -, -, a3, a4, a5, a6, -, a7, a8, -⟩ := h.table d
  obtain ⟨-, -, -, a9⟩ := h.table0 d
  rw [asymmetry, casimir_eq L d, casimir_eq R d, w]
  simp only [smul_C, add_C, sub_C, C_J, a1, a2, a3, a4, a5, a6, a7, a8, a9]
  simp only [J]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
  simp only [h.left_right]
  match_scalars <;> ring_nf <;> simp

private theorem w_next (d : Fin 3) : C (w L R U U0 d) (U (d + 1)) = 0 := by
  obtain ⟨-, -, b1, b2, -⟩ := h.table d
  obtain ⟨a1, a2, -, -, -, -, a3, a4, a5, a6, -, a7, a8, -⟩ := h.table (d + 1)
  obtain ⟨-, -, -, a9⟩ := h.table0 (d + 1)
  obtain ⟨s1, s2, s3, s4⟩ := shifts d
  rw [s1] at a3 a4 a7; rw [s2] at a5 a6 a8; rw [s1] at a5 a6 a8; rw [s2] at a3 a4 a7
  rw [w]
  simp only [smul_C, add_C, sub_C, C_J, a1, a2, a3, a4, a7, a9, b1, b2, C_self]
  simp only [J]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul,
    mul_zero, zero_mul]
  module

private theorem w_prev (d : Fin 3) : C (w L R U U0 d) (U (d + 2)) = 0 := by
  obtain ⟨-, -, -, -, b1, b2, -⟩ := h.table d
  obtain ⟨a1, a2, -, -, -, -, a3, a4, a5, a6, -, a7, a8, -⟩ := h.table (d + 2)
  obtain ⟨-, -, -, a9⟩ := h.table0 (d + 2)
  obtain ⟨s1, s2, s3, s4⟩ := shifts d
  rw [s3, s4] at a3 a4 a7; rw [s4, s3] at a5 a6 a8
  rw [w]
  simp only [smul_C, add_C, sub_C, C_J, a1, a2, a5, a6, a8, a9, b1, b2, C_self]
  simp only [J]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_zero,
    zero_mul]
  module

omit h in
/-- The four link operators, `U⁰` at `none` and `U^a` at `some a`. -/
def link (U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) : Option (Fin 3) → Module.End ℂ W
  | none => U0
  | some a => U a

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] h in
private theorem index_cases (a d : Fin 3) : a = d ∨ a = d + 1 ∨ a = d + 2 := by decide +revert

/-- The commutators of the asymmetry with the link operators span, together with the asymmetry, a
space which commutation with the link operators preserves. -/
private theorem comm_comm (r s : Option (Fin 3)) :
    C (C (asymmetry L R) (link U U0 r)) (link U U0 s) = if r = s then asymmetry L R else 0 := by
  rcases r with _ | d <;> rcases s with _ | a
  · rw [ite_eq_left rfl]; change C (C _ U0) U0 = _
    rw [h.asymmetry_zero 0, h.w0_zero]
  · rw [ite_eq_right (by simp)]; change C (C _ U0) (U a) = _
    rw [h.asymmetry_zero a, h.w0_link]
  · rw [ite_eq_right (by simp)]; change C (C _ (U d)) U0 = _
    rw [h.asymmetry_link, h.w_zero]
  · change C (C _ (U d)) (U a) = _
    rw [h.asymmetry_link]
    rcases index_cases a d with rfl | rfl | rfl
    · rw [ite_eq_left rfl, h.w_same]
    · rw [ite_eq_right (by simp), h.w_next]
    · rw [ite_eq_right (by simp), h.w_prev]

private theorem left_comm (a : Fin 3) (r : Option (Fin 3)) :
    ∃ (c : ℂ) (s : Option (Fin 3)), C (L a) (link U U0 r) = c • link U U0 s := by
  rcases r with _ | d
  · exact ⟨_, some a, h.left_zero a⟩
  · obtain ⟨a1, -, -, -, -, -, a3, -, a5, -⟩ := h.table d
    rcases index_cases a d with rfl | rfl | rfl
    · exact ⟨_, none, a1⟩
    · exact ⟨_, some (d + 2), a3⟩
    · exact ⟨_, some (d + 1), a5⟩

private theorem right_comm (a : Fin 3) (r : Option (Fin 3)) :
    ∃ (c : ℂ) (s : Option (Fin 3)), C (R a) (link U U0 r) = c • link U U0 s := by
  rcases r with _ | d
  · exact ⟨_, some a, h.right_zero a⟩
  · obtain ⟨-, a1, -, -, -, -, -, a3, -, a5, -⟩ := h.table d
    rcases index_cases a d with rfl | rfl | rfl
    · exact ⟨_, none, a1⟩
    · exact ⟨_, some (d + 2), a3⟩
    · exact ⟨_, some (d + 1), a5⟩

private theorem asymmetry_mul_left (a : Fin 3) : asymmetry L R * L a = L a * asymmetry L R := by
  have e : casimir R * L a = L a * casimir R := by
    have e1 : ∀ b, Commute (R b) (L a) := fun b ↦ (h.left_right a b).symm
    exact (((e1 0).mul_left (e1 0)).add_left ((e1 1).mul_left (e1 1))).add_left
      ((e1 2).mul_left (e1 2))
  rw [asymmetry, sub_mul, mul_sub, h.left.casimir_mul, e]

private theorem asymmetry_mul_right (a : Fin 3) : asymmetry L R * R a = R a * asymmetry L R := by
  have e : casimir L * R a = R a * casimir L := by
    have e1 : ∀ b, Commute (L b) (R a) := fun b ↦ h.left_right b a
    exact (((e1 0).mul_left (e1 0)).add_left ((e1 1).mul_left (e1 1))).add_left
      ((e1 2).mul_left (e1 2))
  rw [asymmetry, sub_mul, mul_sub, h.right.casimir_mul, e]

omit h in
/-- The vectors on which the asymmetry and its commutators with the link operators vanish. -/
def symmetricPart (L R U : Fin 3 → Module.End ℂ W) (U0 : Module.End ℂ W) : Submodule ℂ W :=
  LinearMap.ker (asymmetry L R) ⊓ ⨅ r, LinearMap.ker (asymmetry L R * link U U0 r)

omit h in
theorem mem_symmetricPart {v : W} : v ∈ symmetricPart L R U U0 ↔
    asymmetry L R v = 0 ∧ ∀ r, asymmetry L R (link U U0 r v) = 0 := by
  simp [symmetricPart, Submodule.mem_iInf, mul_apply_eq_comp]

/-- **All generators of the link algebra act on the symmetric part.** -/
theorem generator_mem_symmetricPart (i) {v : W} (hv : v ∈ symmetricPart L R U U0) :
    generator L R U U0 i v ∈ symmetricPart L R U U0 := by
  rw [mem_symmetricPart] at hv
  obtain ⟨h1, h2⟩ := hv
  have key : ∀ T : Module.End ℂ W, asymmetry L R * T = T * asymmetry L R →
      (∀ r, ∃ (c : ℂ) (s : Option (Fin 3)), C T (link U U0 r) = c • link U U0 s) →
      T v ∈ symmetricPart L R U U0 := fun T e1 e2 ↦ by
    refine mem_symmetricPart.2 ⟨?_, fun r ↦ ?_⟩
    · rw [← mul_apply_eq_comp, e1, mul_apply_eq_comp, h1, map_zero]
    · obtain ⟨c, s, hc⟩ := e2 r
      have e3 : link U U0 r (T v) = T (link U U0 r v) - c • link U U0 s v := by
        rw [← LinearMap.smul_apply, ← hc]
        simp only [C, LinearMap.sub_apply, mul_apply_eq_comp]; abel
      rw [e3, map_sub, map_smul, h2, smul_zero, sub_zero, ← mul_apply_eq_comp, e1,
        mul_apply_eq_comp, h2, map_zero]
  have klink : ∀ s, link U U0 s v ∈ symmetricPart L R U U0 := fun s ↦ by
    refine mem_symmetricPart.2 ⟨h2 s, fun r ↦ ?_⟩
    have e : asymmetry L R * link U U0 r * link U U0 s =
        C (C (asymmetry L R) (link U U0 r)) (link U U0 s)
          + link U U0 r * (asymmetry L R * link U U0 s)
          + link U U0 s * (asymmetry L R * link U U0 r)
          - link U U0 s * (link U U0 r * asymmetry L R) := by
      simp only [C]; noncomm_ring
    have e' := LinearMap.congr_fun e v
    rw [h.comm_comm] at e'
    simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, h1, h2, map_zero,
      add_zero, sub_zero] at e'
    rw [e']
    split_ifs
    · exact h1
    · rfl
  rcases i with a | a | a | a
  · exact key (L a) (h.asymmetry_mul_left a) (h.left_comm a)
  · exact key (R a) (h.asymmetry_mul_right a) (h.right_comm a)
  · exact klink (some a)
  · exact klink none

omit h in
/-- On `U_ρ v`, with `v` annihilated by an angular momentum `T`, the square acts as `3/4`. -/
private theorem casimir_link_apply {T : Fin 3 → Module.End ℂ W} {v : W}
    {x : Module.End ℂ W} {y : Fin 3 → Module.End ℂ W}
    (h1 : ∀ a, T a (x v) = y a v) (h2 : ∀ a, T a (y a v) = (1 / 4 : ℂ) • x v) :
    casimir T (x v) = (3 / 4 : ℂ) • x v := by
  simp only [casimir, LinearMap.add_apply, mul_apply_eq_comp, h1, h2]
  module

/-- **A state without electric flux belongs to the symmetric part.** -/
theorem mem_symmetricPart_of_singlet {v : W} (hL : ∀ a, L a v = 0) (hR : ∀ a, R a v = 0) :
    v ∈ symmetricPart L R U U0 := by
  have hv : asymmetry L R v = 0 := by
    simp [asymmetry, casimir, LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, hL, hR]
  refine mem_symmetricPart.2 ⟨hv, fun r ↦ ?_⟩
  -- the commutator applied to `v`
  have key : ∀ (T : Fin 3 → Module.End ℂ W) (x y : Module.End ℂ W) (a : Fin 3), T a v = 0 →
      C (T a) x = y → T a (x v) = y v := fun T x y a h0 h1 ↦ by
    rw [← h1]; simp only [C, LinearMap.sub_apply, mul_apply_eq_comp, h0, map_zero, sub_zero]
  have hI : ∀ x : W, (Complex.I / 2) • (Complex.I / 2) • x = -(1 / 4 : ℂ) • x := fun x ↦ by
    rw [smul_smul]; congr 1; linear_combination (1 / 4 : ℂ) * Complex.I_mul_I
  rcases r with _ | d
  · change asymmetry L R (U0 v) = 0
    have e1 : casimir L (U0 v) = (3 / 4 : ℂ) • U0 v :=
      casimir_link_apply (y := fun a ↦ -(Complex.I / 2) • U a)
        (fun a ↦ key L _ _ a (hL a) (h.left_zero a)) (fun a ↦ by
          rw [LinearMap.smul_apply, map_smul, key L _ _ a (hL a) (h.left_same a),
            LinearMap.smul_apply, neg_smul, hI]; module)
    have e2 : casimir R (U0 v) = (3 / 4 : ℂ) • U0 v :=
      casimir_link_apply (y := fun a ↦ (Complex.I / 2) • U a)
        (fun a ↦ key R _ _ a (hR a) (h.right_zero a)) (fun a ↦ by
          rw [LinearMap.smul_apply, map_smul, key R _ _ a (hR a) (h.right_same a),
            LinearMap.smul_apply, neg_smul, smul_neg, hI]; module)
    rw [asymmetry, LinearMap.sub_apply, e1, e2, sub_self]
  · change asymmetry L R (U d v) = 0
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, -⟩ := h.table d
    have b1 := h.table (d + 1); have b2 := h.table (d + 2)
    obtain ⟨s1, s2, s3, s4⟩ := shifts d
    simp only [s1, s2, s3, s4] at b1 b2
    obtain ⟨-, -, c1, c2, -⟩ := b1
    obtain ⟨-, -, -, -, c3, c4, -⟩ := b2
    have e : ∀ T : Fin 3 → Module.End ℂ W, casimir T (U d v) = T d (T d (U d v)) +
        T (d + 1) (T (d + 1) (U d v)) + T (d + 2) (T (d + 2) (U d v)) := fun T ↦ by
      rw [casimir_eq T d]; rfl
    rw [asymmetry, LinearMap.sub_apply, e, e, key L _ _ _ (hL _) a1, key L _ _ _ (hL _) a7,
      key L _ _ _ (hL _) a9, key R _ _ _ (hR _) a2, key R _ _ _ (hR _) a8,
      key R _ _ _ (hR _) a10]
    simp only [LinearMap.smul_apply, map_smul]
    rw [key L _ _ _ (hL _) (h.left_zero d), key R _ _ _ (hR _) (h.right_zero d),
      key L _ _ _ (hL _) c1, key L _ _ _ (hL _) c3, key R _ _ _ (hR _) c2,
      key R _ _ _ (hR _) c4]
    simp only [LinearMap.smul_apply]
    module

/-- **In an irreducible representation of the link algebra in which the electric energies of the
two ends differ, no state other than zero is without electric flux.** -/
theorem eq_zero_of_singlet (hirr : IsIrreducible L R U U0) (hne : casimir L ≠ casimir R) {v : W}
    (hL : ∀ a, L a v = 0) (hR : ∀ a, R a v = 0) : v = 0 := by
  have hv := h.mem_symmetricPart_of_singlet hL hR
  rcases hirr _ fun i x hx ↦ h.generator_mem_symmetricPart i hx with h0 | h0
  · rwa [h0, Submodule.mem_bot] at hv
  · refine absurd (LinearMap.ext fun x ↦ ?_) hne
    have hx : x ∈ symmetricPart L R U U0 := h0 ▸ Submodule.mem_top
    exact sub_eq_zero.1 (mem_symmetricPart.1 hx).1

/-- **In an irreducible representation in which `L²` and `R²` differ, `L² + R² ≥ 3/4`.** -/
theorem le_inner_electric_of_ne [FiniteDimensional ℂ W] (hirr : IsIrreducible L R U U0)
    (hne : casimir L ≠ casimir R) (v : W) :
    3 / 4 * ‖v‖ ^ 2 ≤ (⟪v, electric L R v⟫_ℂ).re :=
  h.le_inner_electric (fun _ ↦ h.eq_zero_of_singlet hirr hne) v

end Asymmetry

end IsLinkAlgebra

end LGT.QuantumLinkSU2
