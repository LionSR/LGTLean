/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsLie
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic Casimir: the electric energy of the untruncated link

For generators `T_a` of the matrix group, normalized by `tr(T_a T_b) = δ_{ab}/2` and spanning its
(complexified) Lie algebra, the electric energy of a link is `E² = Σ_a (E^L_{T_a})²`, an operator
on the representative functions of the group. This file proves what the Kogut–Susskind Hamiltonian
needs of it, for every matrix group with such generators, over a field of characteristic zero:

* `Σ_a (E^L_a)² = Σ_a (E^R_a)²` (`LGT.RepFunctions.sum_rightGen_mul_self`; arXiv:1503.02312v2,
  lines 618–631);
* it does not depend on the choice of the `T_a` (`LGT.RepFunctions.casimir_eq_casimir`);
* it commutes with all left and right translations, hence is an admissible electric term
  (`LGT.RepFunctions.casimir_mem_invariants`; arXiv:1409.3085v2, line 407), and with all
  components of the electric field;
* it annihilates the state `|0⟩` without flux, and `E² U_{ab} |0⟩ = C U_{ab} |0⟩` when
  `Σ_a T_a T_a = C` (`LGT.RepFunctions.casimir_coeff_of_eq_smul`; arXiv:1503.02312v2,
  lines 1106–1127);
* the constant is `C_F = (N² - 1)/(2N)` when the Lie algebra is that of `SU(N)`, the traceless
  matrices, and `N/2` when it is that of `U(N)`, all matrices
  (`LGT.RepFunctions.IsColourBasis.sum_mul_self_of_trace`,
  `LGT.RepFunctions.IsColourBasis.sum_mul_self_of_top`), from the completeness relation
  `2 Σ_a (T_a)_{ij} (T_a)_{kl} = δ_{il} δ_{jk} - δ_{ij} δ_{kl}/N`
  (`LGT.RepFunctions.IsColourBasis.fierz_of_trace`).

## Main definitions

* `LGT.RepFunctions.IsColourBasis` — generators with `tr(T_a T_b) = δ_{ab}/2` spanning the Lie
  algebra.
* `LGT.RepFunctions.casimir` — the operator `Σ_a (E^L_{T_a})²`.
-/

open Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- **Generators of the matrix group in the normalization of the sources**: matrices `T_a` in its
Lie algebra with `tr(T_a T_b) = δ_{ab}/2`, spanning it. For `SU(2)` they are half the Pauli
matrices (arXiv:1503.02312v2, lines 909–912), for `SU(3)` half the Gell-Mann matrices. -/
structure IsColourBasis (T : ι → lieAlgebra D) : Prop where
  trace_mul : ∀ a b, ((T a).val * (T b).val).trace = if a = b then 1 / 2 else 0
  span_eq : Submodule.span 𝕜 (Set.range T) = ⊤

namespace IsColourBasis

variable {T : ι → lieAlgebra D} {T' : κ → lieAlgebra D}

/-- **Completeness of the generators**: `X = 2 Σ_a tr(X T_a) T_a` in the Lie algebra. -/
theorem eq_sum (hT : IsColourBasis T) (X : lieAlgebra D) :
    X = ∑ a, (2 * (X.val * (T a).val).trace) • T a := by
  have hX : X ∈ Submodule.span 𝕜 (Set.range T) := hT.span_eq ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hX
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have h : (∑ b, c b • T b : lieAlgebra D).val = ∑ b, c b • (T b).val :=
    map_sum (lieAlgebra D).toSubmodule.subtype _ _
  simp only [h, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    hT.trace_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

omit [DecidableEq κ] in
/-- **A quadratic expression in the generators does not depend on their choice**: for bilinear
`B`, the sum `Σ_a B(T_a, T_a)` is the same for all normalized generators. -/
theorem sum_bilin_eq [DecidableEq κ] {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    (hT : IsColourBasis T) (hT' : IsColourBasis T')
    (B : lieAlgebra D →ₗ[𝕜] lieAlgebra D →ₗ[𝕜] M) :
    ∑ b, B (T' b) (T' b) = ∑ a, B (T a) (T a) := by
  calc ∑ b, B (T' b) (T' b)
      = ∑ b, ∑ a, (2 * ((T' b).val * (T a).val).trace) • B (T a) (T' b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have h := congrArg (fun X ↦ B X (T' b)) (hT.eq_sum (T' b))
        simpa only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply] using h
    _ = ∑ a, ∑ b, (2 * ((T a).val * (T' b).val).trace) • B (T a) (T' b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [Matrix.trace_mul_comm]
    _ = ∑ a, B (T a) (T a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have h := congrArg (B (T a)) (hT'.eq_sum (T a))
        simpa only [map_sum, map_smul] using h.symm

omit [Fintype ι] in
/-- Conjugating the generators by a group element gives normalized generators. -/
theorem Ad [Finite ι] (hT : IsColourBasis T) (g : G) :
    IsColourBasis fun a ↦ RepFunctions.Ad D g (T a) where
  trace_mul a b := by
    have h : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have : D g * (T a).val * D g⁻¹ * (D g * (T b).val * D g⁻¹) =
        D g * ((T a).val * (T b).val) * D g⁻¹ := by
      calc _ = D g * (T a).val * (D g⁻¹ * D g) * (T b).val * D g⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [coe_Ad, coe_Ad, this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul,
      hT.trace_mul]
  span_eq := by
    have := Fintype.ofFinite ι
    refine eq_top_iff.2 fun X _ ↦ ?_
    have hX : X = RepFunctions.Ad D g (RepFunctions.Ad D g⁻¹ X) := Subtype.ext <| by
      have h : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [coe_Ad, coe_Ad, inv_inv]
      calc X.val = (D g * D g⁻¹) * X.val * (D g * D g⁻¹) := by rw [h]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hX, hT.eq_sum (RepFunctions.Ad D g⁻¹ X), map_sum]
    refine sum_mem fun a _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-! ### Completeness for `SU(N)` and `U(N)` -/

/-- `2 Σ_a tr(X T_a) T_a = X` as matrices, for `X` in the Lie algebra. -/
theorem sum_trace_smul (hT : IsColourBasis T) {X : Matrix n n 𝕜} (hX : X ∈ lieAlgebra D) :
    ∑ a, (2 * (X * (T a).val).trace) • (T a).val = X := by
  have h := congrArg Subtype.val (hT.eq_sum ⟨X, hX⟩)
  exact ((map_sum (lieAlgebra D).toSubmodule.subtype _ _).symm.trans h.symm)

/-- **The completeness relation of `U(N)`**: `2 Σ_a (T_a)_{ij} (T_a)_{kl} = δ_{il} δ_{jk}`, when
every matrix lies in the Lie algebra. -/
theorem fierz_of_top (hT : IsColourBasis T) (hD : ∀ X, X ∈ lieAlgebra D) (i j k l : n) :
    2 * ∑ a, (T a).val i j * (T a).val k l = if i = l ∧ j = k then 1 else 0 := by
  have h := congrFun (congrFun (hT.sum_trace_smul (hD (Matrix.single j i 1))) k) l
  simp only [Matrix.trace_single_mul, one_mul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
  rw [h, Matrix.single_apply]
  simp only [and_comm]

/-- **The completeness relation of `SU(N)`** (Fierz identity):
`2 Σ_a (T_a)_{ij} (T_a)_{kl} = δ_{il} δ_{jk} - δ_{ij} δ_{kl}/N`, when the Lie algebra is that of
the traceless matrices. -/
theorem fierz_of_trace [Nonempty n] (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (i j k l : n) :
    2 * ∑ a, (T a).val i j * (T a).val k l =
      (if i = l ∧ j = k then 1 else 0) -
        (if i = j then 1 else 0) * (if k = l then 1 else 0) / Fintype.card n := by
  have hN : (Fintype.card n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hX : Matrix.single j i (1 : 𝕜) -
      ((if i = j then 1 else 0) / (Fintype.card n : 𝕜)) • (1 : Matrix n n 𝕜) ∈
        lieAlgebra D := by
    rw [hD, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hN]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h)]
  have h := congrFun (congrFun (hT.sum_trace_smul hX) k) l
  have hT0 : ∀ a, (T a).val.trace = 0 := fun a ↦ (hD _).1 (T a).property
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, hT0, sub_zero, mul_zero, Matrix.trace_single_mul, one_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
  rw [h, Matrix.sub_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [and_comm]
  ring

/-- **The quadratic Casimir of the defining representation of `U(N)`**: `Σ_a T_a T_a = N/2`. -/
theorem sum_mul_self_of_top (hT : IsColourBasis T) (hD : ∀ X, X ∈ lieAlgebra D) :
    ∑ a, (T a).val * (T a).val = ((Fintype.card n : 𝕜) / 2) • (1 : Matrix n n 𝕜) := by
  ext i l
  have h : ∀ j, ∑ a, (T a).val i j * (T a).val j l = (if i = l then 1 else 0) / 2 := fun j ↦ by
    have := hT.fierz_of_top hD i j j l
    simp only [and_true] at this
    rw [← this]
    ring
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- **The quadratic Casimir of the defining representation of `SU(N)`**:
`Σ_a T_a T_a = C_F = (N² - 1)/(2N)`. For `N = 2` it is `3/4` (arXiv:1503.02312v2,
lines 1120–1124). -/
theorem sum_mul_self_of_trace [Nonempty n] (hT : IsColourBasis T)
    (hD : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) :
    ∑ a, (T a).val * (T a).val =
      (((Fintype.card n : 𝕜) ^ 2 - 1) / (2 * Fintype.card n)) • (1 : Matrix n n 𝕜) := by
  have hN : (Fintype.card n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i l
  have h : ∀ j, ∑ a, (T a).val i j * (T a).val j l = (if i = l then 1 else 0) / 2 -
      (if i = j then (if j = l then 1 else 0) else 0) / (2 * Fintype.card n) := fun j ↦ by
    have := hT.fierz_of_trace hD i j j l
    simp only [and_true, ite_mul, one_mul, zero_mul] at this
    linear_combination this / 2
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [h, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

end IsColourBasis

/-! ### The Casimir operator -/

/-- **The electric energy of the link**, `E² = Σ_a (E^L_{T_a})²`, the operator `L²` of the
Kogut–Susskind Hamiltonian. Source: arXiv:1503.02312v2, lines 625–631 and `eq:KS_Ham`,
line 699. -/
def casimir (T : ι → lieAlgebra D) : Module.End 𝕜 (Space D) :=
  ∑ a, leftGen D (T a) * leftGen D (T a)

omit [CharZero 𝕜] [DecidableEq ι] in
theorem casimir_apply (T : ι → lieAlgebra D) (f : Space D) :
    casimir T f = ∑ a, leftGen D (T a) (leftGen D (T a) f) := by
  simp [casimir, LinearMap.sum_apply]

/-- **The electric energy does not depend on the choice of the normalized generators.** -/
theorem casimir_eq_casimir {T : ι → lieAlgebra D} {T' : κ → lieAlgebra D} (hT : IsColourBasis T)
    (hT' : IsColourBasis T') : casimir T' = casimir T :=
  hT.sum_bilin_eq hT' ((LinearMap.mul 𝕜 (Module.End 𝕜 (Space D))).compl₁₂ (leftGenₗ D)
    (leftGenₗ D))

/-- **The left and right electric energies agree**: `Σ_a (E^R_{T_a})² = Σ_a (E^L_{T_a})²`. At the
group element `g` the right field is the left field in the generators `g T_a g⁻¹`, and the sum of
squares does not depend on the generators. Source: arXiv:1503.02312v2, lines 618–631. -/
theorem sum_rightGen_mul_self {T : ι → lieAlgebra D} (hT : IsColourBasis T) :
    ∑ a, rightGen D (T a) * rightGen D (T a) = casimir T := by
  refine LinearMap.ext fun f ↦ ext fun g ↦ ?_
  rw [← casimir_eq_casimir hT (hT.Ad g), casimir_apply]
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := LinearMap.congr_fun
    (commute_leftGen_rightGen (Ad D g (T a)) (T a)).eq f
  simp only [mul_apply_eq_comp] at h
  rw [rightGen_apply_apply, h, rightGen_apply_apply, neg_neg]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- The electric energy commutes with the right translations. -/
theorem commute_casimir_rightHom (T : ι → lieAlgebra D) (g : G) :
    Commute (casimir T) (rightHom D g) :=
  Commute.sum_left _ _ _ fun a _ ↦
    (commute_leftGen_rightHom (T a) g).mul_left (commute_leftGen_rightHom (T a) g)

omit [CharZero 𝕜] [DecidableEq ι] in
/-- The electric energy commutes with the right electric field. -/
theorem commute_casimir_rightGen (T : ι → lieAlgebra D) (X : lieAlgebra D) :
    Commute (casimir T) (rightGen D X) :=
  Commute.sum_left _ _ _ fun a _ ↦
    (commute_leftGen_rightGen (T a) X).mul_left (commute_leftGen_rightGen (T a) X)

variable {T : ι → lieAlgebra D}

/-- The electric energy commutes with the left translations. -/
theorem commute_casimir_leftHom (hT : IsColourBasis T) (g : G) :
    Commute (casimir T) (leftHom D g) := by
  rw [← sum_rightGen_mul_self hT]
  exact Commute.sum_left _ _ _ fun a _ ↦
    (commute_rightGen_leftHom (T a) g).mul_left (commute_rightGen_leftHom (T a) g)

/-- The electric energy commutes with the left electric field. -/
theorem commute_casimir_leftGen (hT : IsColourBasis T) (X : lieAlgebra D) :
    Commute (casimir T) (leftGen D X) := by
  rw [← sum_rightGen_mul_self hT]
  exact Commute.sum_left _ _ _ fun a _ ↦
    (commute_leftGen_rightGen X (T a)).symm.mul_left (commute_leftGen_rightGen X (T a)).symm

/-- **The electric energy is an admissible electric term**: it commutes with all left and right
translations of the link. Source: arXiv:1409.3085v2, `electricp`, lines 403–407. -/
theorem casimir_mem_invariants (hT : IsColourBasis T) :
    casimir T ∈ (gaugeLink D).invariants :=
  (GaugeLink.mem_invariants_iff _).mpr
    ⟨fun g ↦ (commute_casimir_leftHom hT g).symm, fun g ↦ (commute_casimir_rightHom T g).symm⟩

omit [CharZero 𝕜] [DecidableEq ι] in
/-- **The state without flux has no electric energy**, `E² |0⟩ = 0`.
Source: arXiv:1503.02312v2, lines 1095–1104. -/
@[simp]
theorem casimir_algebraMap (T : ι → lieAlgebra D) (r : 𝕜) :
    casimir T (algebraMap 𝕜 (Space D) r) = 0 := by
  simp [casimir_apply]

omit [CharZero 𝕜] [DecidableEq ι] in
theorem casimir_mul_vacuumProj (T : ι → lieAlgebra D) : casimir T * vacuumProj D = 0 :=
  LinearMap.ext fun _ ↦ casimir_algebraMap T _

omit [CharZero 𝕜] [DecidableEq ι] in
/-- **The electric energy of a power**: if every generator multiplies `u` by a number `c_a`, then
`E² u^k = k² (Σ_a c_a²) u^k`. -/
theorem casimir_pow_of_eigen {T : ι → lieAlgebra D} {u : Space D} {c : ι → 𝕜}
    (h : ∀ a, leftGen D (T a) u = c a • u) (k : ℕ) :
    casimir T (u ^ k) = ((k : 𝕜) ^ 2 * ∑ a, c a ^ 2) • u ^ k := by
  have h1 : ∀ a, leftGen D (T a) (u ^ k) = ((k : 𝕜) * c a) • u ^ k := fun a ↦ by
    refine ((leftDer D (T a)).leibniz_pow u k).trans ?_
    rw [← leftGen_apply, h]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← pow_succ, mul_smul,
        Nat.cast_smul_eq_nsmul]
  simp only [casimir_apply, h1, map_smul, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  exact congrArg (· • _) (Finset.sum_congr rfl fun a _ ↦ by ring)

omit [CharZero 𝕜] [DecidableEq ι] in
/-- `E² D_{ab} = Σ_c (Σ_e T_e T_e)_{ac} D_{cb}`. -/
theorem casimir_coeff (T : ι → lieAlgebra D) (a b : n) :
    casimir T (coeff D a b) = ∑ c, (∑ e, (T e).val * (T e).val) a c • coeff D c b := by
  refine ext fun g ↦ ?_
  rw [casimir_apply, sum_apply, sum_smul_apply]
  have h : ∀ e, (leftGen D (T e) (leftGen D (T e) (coeff D a b))).val g =
      ((T e).val * (T e).val * D g) a b := fun e ↦ by
    rw [leftGen_coeff, map_neg, map_sum, neg_apply, sum_apply, Matrix.mul_assoc,
      Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_apply, leftGen_coeff_apply]
    ring
  simp only [h, coeff_apply]
  rw [← Matrix.mul_apply, Finset.sum_mul, Matrix.sum_apply]

/-- The matrix `Σ_a T_a T_a` is the same for all normalized bases of the Lie algebra. -/
theorem IsColourBasis.sum_mul_self_eq_sum {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι → lieAlgebra D} {T' : ι' → lieAlgebra D} (hT : IsColourBasis T)
    (hT' : IsColourBasis T') : ∑ a, (T' a).val * (T' a).val = ∑ a, (T a).val * (T a).val := by
  ext a b
  have h := congrArg (fun f : Space D ↦ f.val 1)
    (LinearMap.congr_fun (casimir_eq_casimir hT hT') (coeff D a b))
  simpa [casimir_coeff, sum_smul_apply, Matrix.one_apply] using h

omit [CharZero 𝕜] [DecidableEq ι] in
/-- `E² (D⁻¹)_{ab} = Σ_c (Σ_e T_e T_e)_{cb} (D⁻¹)_{ac}`. -/
theorem casimir_coeffInv (T : ι → lieAlgebra D) (a b : n) :
    casimir T (coeffInv D a b) = ∑ c, (∑ e, (T e).val * (T e).val) c b • coeffInv D a c := by
  refine ext fun g ↦ ?_
  rw [casimir_apply, sum_apply, sum_smul_apply]
  have h : ∀ e, (leftGen D (T e) (leftGen D (T e) (coeffInv D a b))).val g =
      (D g⁻¹ * ((T e).val * (T e).val)) a b := fun e ↦ by
    rw [leftGen_coeffInv, map_sum, sum_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_apply, leftGen_coeffInv_apply]
    ring
  simp only [h, coeffInv_apply, mul_comm]
  rw [← Matrix.mul_apply, Finset.mul_sum, Matrix.sum_apply]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- **One quantum of electric flux**: if `Σ_a T_a T_a = C`, then `E² D_{ab} = C D_{ab}`, the
statement `L² U |0⟩ = C₂ U |0⟩` of arXiv:1503.02312v2, lines 1106–1112. -/
theorem casimir_coeff_of_eq_smul {C : 𝕜} (hC : ∑ e, (T e).val * (T e).val = C • 1) (a b : n) :
    casimir T (coeff D a b) = C • coeff D a b := by
  rw [casimir_coeff, hC]
  simp [Matrix.one_apply, ite_smul]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- **One quantum of electric flux backwards**: if `Σ_a T_a T_a = C`, then
`E² (D⁻¹)_{ab} = C (D⁻¹)_{ab}`. -/
theorem casimir_coeffInv_of_eq_smul {C : 𝕜} (hC : ∑ e, (T e).val * (T e).val = C • 1) (a b : n) :
    casimir T (coeffInv D a b) = C • coeffInv D a b := by
  rw [casimir_coeffInv, hC]
  simp [Matrix.one_apply, ite_smul]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- `E² U_{ab} P₀ = C U_{ab} P₀` with the projection `P₀` onto the state without flux. -/
theorem casimir_mul_linkU_mul_vacuumProj {C : 𝕜} (hC : ∑ e, (T e).val * (T e).val = C • 1)
    (a b : n) :
    casimir T * linkU D a b * vacuumProj D = C • (linkU D a b * vacuumProj D) := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, vacuumProj_apply, linkU_apply,
    Algebra.algebraMap_eq_smul_one, mul_one, map_smul,
    casimir_coeff_of_eq_smul hC]
  rw [smul_comm]

omit [CharZero 𝕜] [DecidableEq ι] in
/-- `E² U⁻¹_{ab} P₀ = C U⁻¹_{ab} P₀` with the projection `P₀` onto the state without flux. -/
theorem casimir_mul_linkUrev_mul_vacuumProj {C : 𝕜} (hC : ∑ e, (T e).val * (T e).val = C • 1)
    (a b : n) :
    casimir T * linkUrev D a b * vacuumProj D = C • (linkUrev D a b * vacuumProj D) := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, vacuumProj_apply, linkUrev_apply,
    Algebra.algebraMap_eq_smul_one, mul_one, map_smul,
    casimir_coeffInv_of_eq_smul hC]
  rw [smul_comm]

/-- **The electric energy in terms of matrix units**: if elements `u_{ij}` of the Lie algebra have
the traces `tr(u_{ij} T_a) = (T_a)_{ji}` of the matrix units with the generators, then
`Σ_a E_a² = ½ Σ_{ij} E_{u_{ij}} E_{u_{ji}}`. For `U(N)` they are the matrix units, for `SU(N)` the
matrix units without their trace. -/
theorem IsColourBasis.casimir_eq_units (hT : IsColourBasis T) {u : n → n → lieAlgebra D}
    (hu : ∀ i j a, ((u i j).val * (T a).val).trace = (T a).val j i) (f : Space D) :
    casimir T f = (1 / 2 : 𝕜) • ∑ i, ∑ j, leftGen _ (u i j) (leftGen _ (u j i) f) := by
  have hE : ∀ (i j : n) f, leftGen D (u i j) f =
      ∑ a, (2 * (T a).val j i) • leftGen _ (T a) f := fun i j f ↦ by
    rw [hT.eq_sum (u i j), ← leftGenₗ_apply, map_sum, LinearMap.sum_apply]
    simp [hu]
  have hterm : ∀ i j : n, leftGen _ (u i j) (leftGen _ (u j i) f) =
      ∑ a, ∑ b, (4 * ((T a).val j i * (T b).val i j)) • leftGen _ (T a) (leftGen _ (T b) f) :=
    fun i j ↦ by
      rw [hE]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hE, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_smul]
      congr 1
      ring
  have hswap : ∑ i, ∑ j, leftGen _ (u i j) (leftGen _ (u j i) f) =
      ∑ a, ∑ b, (4 * ((T a).val * (T b).val).trace) • leftGen _ (T a) (leftGen _ (T b) f) := by
    simp only [hterm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset ι))]
  rw [hswap, casimir_apply]
  simp [hT.trace_mul, Finset.smul_sum, smul_smul]
  norm_num

end RepFunctions

end LGT

end
