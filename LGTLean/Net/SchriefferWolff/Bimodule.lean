/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingOrders
import LGTLean.Net.SchriefferWolff.SplittingUniqueness
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

/-!
# The Schrieffer–Wolff transformation for a perturbation in a bimodule

Let `A` be a complete normed algebra over `ℂ`, `E` a complete normed `A`-bimodule, `δ` a closed
derivation of `A` with values in `E`, and let `𝒟 : E → E` and `L : E → A` be bounded linear maps
with `δ(L X) = X - 𝒟(X)` (`ManyBody.BlockSplitting`). For a perturbation `V ∈ E` this file
constructs `S ∈ A` and `K ∈ E` in the range of `𝒟` with

`δ(e^S) = e^S V - K e^S`,

and proves that `S` is unique. If `δ = [H₀, ·]` with an element `H₀` of `E`, this is
`e^S (H₀ + V) e^{-S} = H₀ + K` in `E`. The constants are those of the case `E = A` of
`LGTLean.Net.SchriefferWolff.Splitting`.

The example is that of an unbounded operator `H₀` with domain `D` on a Banach space `H` and a
relatively bounded perturbation `V`: `E` is the space of the bounded operators from `D`, with the
graph norm, to `H`, which contains `H₀` and `V`, and `A` is the algebra of the operators that are
bounded on `H` and on `D` (`LGTLean.Net.SchriefferWolff.RelativelyBounded`). The product of two
elements of `E` does not exist, and none is needed: the equation contains only commutators
`[S, ·]` of elements of `E` with `S ∈ A`.

**Method.** The square-zero extension `A ⊕ E`, with the product
`(a, x) (b, y) = (a b, a y + x b)` and the norm `‖a‖ + ‖x‖`, is a complete normed algebra. The map
`(a, x) ↦ (0, δ a)` is a closed derivation of it, with the splitting
`(a, x) ↦ (a, 𝒟 x)`, `(a, x) ↦ (L x, 0)`, which has the same constants. The theorems for `E = A`,
applied to this algebra and to the perturbation `(0, V)`, are the theorems for `E`. The splitting
of the extension is not reduced, since `𝒟 L = L` there, and the normalization `𝒟 S = 0` has no
meaning for `S ∈ A`; it is replaced by `L (δ S) = S`, which is equivalent to it for a reduced
splitting with `E = A` (`ManyBody.BlockSplitting.IsReduced.prim_eq_self_iff`).

The file states no gauge theory and belongs in QICLean. The statement is not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`, which treat bounded operators.

## Main definitions

* `ManyBody.bimoduleLie` — the commutator `[a, x] = a x - x a` in the bimodule.
* `ManyBody.bimoduleDerivation` — the derivation `[H₀, ·]` of an element `H₀` of the bimodule.
* `ManyBody.squareZeroDerivation`, `ManyBody.BlockSplitting.squareZero` — the derivation of the
  square-zero extension and its splitting.
* `ManyBody.BlockSplitting.bimoduleCoeff` — the coefficients `Z_n`.
* `ManyBody.BlockSplitting.bimoduleGenerator`, `ManyBody.BlockSplitting.bimoduleEffective` —
  `S(ε)` and `K(ε)`.

## Main results

* `ManyBody.BlockSplitting.bimoduleCoeff_eq` — the recursion;
  `ManyBody.BlockSplitting.bimoduleCoeff_one`, `ManyBody.BlockSplitting.bimoduleCoeff_two`.
* `ManyBody.BlockSplitting.bimoduleCoeff_eq_coeff` — the case `E = A`.
* `ManyBody.BlockSplitting.exp_bimoduleGenerator_mem_graph`,
  `ManyBody.BlockSplitting.exp_bimoduleGenerator_conj` — the transformation.
* `ManyBody.BlockSplitting.norm_bimoduleGenerator_le`,
  `ManyBody.BlockSplitting.norm_bimoduleGenerator_sub_sum_le` and the same for `K` — norms and
  truncation errors.
* `ManyBody.BlockSplitting.existsUnique_bimodule`,
  `ManyBody.BlockSplitting.existsUnique_bimodule_conj` — existence and uniqueness.
* `ManyBody.BlockSplitting.bimoduleGenerator_mem`,
  `ManyBody.BlockSplitting.bimoduleEffective_mem` — preserved subspaces.
* `ManyBody.BlockSplitting.exists_transformation`,
  `ManyBody.BlockSplitting.exists_bimodule_transformation` — the transformation at `ε = 1` with a
  preserved real structure, such as the one that makes `e^S` unitary, for any closed derivation and
  for the commutator with an element of the bimodule.
-/

open Finset TrivSqZeroExt
open scoped Nat

namespace ManyBody

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Module A E] [Module Aᵐᵒᵖ E]

/-! ### The commutator in a bimodule -/

/-- **The commutator** `[a, x] = a x - x a` of an element of the algebra and one of the
bimodule. -/
def bimoduleLie (a : A) (x : E) : E := a • x - MulOpposite.op a • x

/-- The coefficient of `εᵐ` in `(ad S)^k (X)` for `S = Σ_n εⁿ S_n` with `S_n ∈ A` and
`X = Σ_n εⁿ X_n` with `X_n ∈ E`; see `ManyBody.nestedLie`. -/
def bimoduleNestedLie (S : ℕ → A) (X : ℕ → E) : ℕ → ℕ → E
  | 0, m => X m
  | k + 1, m => ∑ ij ∈ antidiagonal m, bimoduleLie (S ij.1) (bimoduleNestedLie S X k ij.2)

omit [NormedAlgebra ℂ A] in
theorem bimoduleLie_self (a x : A) : bimoduleLie a x = ⁅a, x⁆ := rfl

omit [NormedAlgebra ℂ A] in
theorem bimoduleNestedLie_self (S X : ℕ → A) (k m : ℕ) :
    bimoduleNestedLie S X k m = nestedLie S X k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => exact sum_congr rfl fun ij _ ↦ by rw [ih, bimoduleLie_self]

section Extension

omit [NormedAlgebra ℂ A] [NormedSpace ℂ E] in
theorem lie_inl_inr (a : A) (x : E) :
    ⁅(inl a : TrivSqZeroExt A E), (inr x : TrivSqZeroExt A E)⁆ = inr (bimoduleLie a x) := by
  rw [Ring.lie_def, inl_mul_inr, inr_mul_inl, ← inr_sub, bimoduleLie]

variable [SMulCommClass A Aᵐᵒᵖ E]

omit [NormedAlgebra ℂ A] [NormedSpace ℂ E] in
theorem nestedLie_inl_inr (S : ℕ → A) (X : ℕ → E) (k m : ℕ) :
    nestedLie (fun n ↦ (inl (S n) : TrivSqZeroExt A E)) (fun n ↦ inr (X n)) k m =
      inr (bimoduleNestedLie S X k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [nestedLie, bimoduleNestedLie, inr_sum]
    exact sum_congr rfl fun ij _ ↦ by rw [ih, lie_inl_inr]

end Extension

/-! ### The derivation of the square-zero extension -/

section Derivation

omit [Module A E] [Module Aᵐᵒᵖ E]

/-- The graph `{((a, x), (0, y)) | (a, y) ∈ δ}`. -/
noncomputable def squareZeroGraph (δ : A →ₗ.[ℂ] E) :
    Submodule ℂ (TrivSqZeroExt A E × TrivSqZeroExt A E) where
  carrier := {z | (z.1.fst, z.2.snd) ∈ δ.graph ∧ z.2.fst = 0}
  zero_mem' := ⟨δ.graph.zero_mem, rfl⟩
  add_mem' {z w} hz hw := ⟨δ.graph.add_mem hz.1 hw.1, by
    rw [Prod.snd_add, fst_add, hz.2, hw.2, add_zero]⟩
  smul_mem' c z hz := ⟨δ.graph.smul_mem c hz.1, by
    rw [Prod.smul_snd, fst_smul, hz.2, smul_zero]⟩

/-- **The derivation `(a, x) ↦ (0, δ a)`** of the square-zero extension. -/
noncomputable def squareZeroDerivation (δ : A →ₗ.[ℂ] E) :
    TrivSqZeroExt A E →ₗ.[ℂ] TrivSqZeroExt A E :=
  (squareZeroGraph δ).toLinearPMap

theorem mem_graph_squareZeroDerivation {δ : A →ₗ.[ℂ] E} {x y : TrivSqZeroExt A E} :
    (x, y) ∈ (squareZeroDerivation δ).graph ↔ (x.fst, y.snd) ∈ δ.graph ∧ y.fst = 0 := by
  rw [squareZeroDerivation, Submodule.toLinearPMap_graph_eq _ ?_]
  · rfl
  · rintro ⟨x, y⟩ ⟨h1, h2⟩ (rfl : x = 0)
    exact TrivSqZeroExt.ext h2 (LinearPMap.graph_fst_eq_zero_snd δ h1 rfl)

end Derivation

variable [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]
  [IsScalarTower ℂ A E] [IsScalarTower ℂ Aᵐᵒᵖ E]

theorem isClosedDerivation_squareZero {δ : A →ₗ.[ℂ] E} (hδ : IsClosedDerivation δ) :
    IsClosedDerivation (squareZeroDerivation δ) where
  isClosed := by
    have h : ((squareZeroDerivation δ).graph : Set (TrivSqZeroExt A E × TrivSqZeroExt A E)) =
        (fun z ↦ (z.1.fst, z.2.snd)) ⁻¹' (δ.graph : Set (A × E)) ∩ {z | z.2.fst = 0} := by
      ext ⟨x, y⟩
      exact mem_graph_squareZeroDerivation
    rw [LinearPMap.IsClosed, h]
    exact (hδ.isClosed.preimage ((TrivSqZeroExt.continuous_fst.comp _root_.continuous_fst).prodMk
      (TrivSqZeroExt.continuous_snd.comp _root_.continuous_snd))).inter
      (isClosed_eq (TrivSqZeroExt.continuous_fst.comp _root_.continuous_snd) continuous_const)
  one_mem := mem_graph_squareZeroDerivation.mpr ⟨hδ.one_mem, rfl⟩
  leibniz {x y x' y'} hx hy := by
    rw [mem_graph_squareZeroDerivation] at *
    change (_, (x' * y + x * y').snd) ∈ _ ∧ (x' * y + x * y').fst = 0
    rw [snd_add, snd_mul, snd_mul, fst_add, fst_mul, fst_mul, fst_mul, hx.2, hy.2]
    simp only [zero_smul, zero_add, MulOpposite.op_zero, add_zero, zero_mul, mul_zero, and_true]
    exact hδ.leibniz hx.1 hy.1

namespace BlockSplitting

variable {δ : A →ₗ.[ℂ] E}

/-! ### The coefficients -/

section Coefficients

omit [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [IsScalarTower ℂ A E] [IsScalarTower ℂ Aᵐᵒᵖ E]
omit [SMulCommClass A Aᵐᵒᵖ E]

/-- **The coefficients `Z_n`** of `Z = K + δ S`, elements of the bimodule:
`Z_n = Σ_k (ad S)^k (V)_n / k! - Σ_{k ≥ 1} (ad S)^k (δ S)_n / (k + 1)!` with `S_i = L Z_i` and
`(δ S)_i = Z_i - 𝒟 Z_i` for `i < n`. The coefficients of the generator are `L Z_n`, those of the
block-diagonal perturbation `𝒟 Z_n`. See `ManyBody.BlockSplitting.bimoduleCoeff_eq`, and
`ManyBody.BlockSplitting.bimoduleCoeff_eq_coeff` for the case `E = A`. -/
noncomputable def bimoduleCoeff (P : BlockSplitting δ) (V : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
      bimoduleNestedLie (fun i ↦ if _h : i < n then P.prim (bimoduleCoeff P V i) else 0) V k n -
    ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) •
      bimoduleNestedLie (fun i ↦ if _h : i < n then P.prim (bimoduleCoeff P V i) else 0)
        (fun i ↦ if _h : i < n then bimoduleCoeff P V i - P.diag (bimoduleCoeff P V i) else 0) k n

/-- In the case `E = A` the coefficients are those of `ManyBody.BlockSplitting.coeff`. -/
theorem bimoduleCoeff_eq_coeff {δ : A →ₗ.[ℂ] A} (P : BlockSplitting δ) (V : ℕ → A) (n : ℕ) :
    P.bimoduleCoeff V n = P.coeff V n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : (fun i ↦ if _h : i < n then P.prim (P.bimoduleCoeff V i) else 0) =
        fun i ↦ if _h : i < n then P.prim (P.coeff V i) else 0 := by
      ext1 i
      split_ifs with h
      exacts [by rw [ih i h], rfl]
    have h2 : (fun i ↦ if _h : i < n then P.bimoduleCoeff V i - P.diag (P.bimoduleCoeff V i)
        else 0) = fun i ↦ if _h : i < n then P.coeff V i - P.diag (P.coeff V i) else 0 := by
      ext1 i
      split_ifs with h
      exacts [by rw [ih i h], rfl]
    rw [bimoduleCoeff, coeff, h1, h2]
    simp only [bimoduleNestedLie_self]

/-- The sum `Z(ε) = Σ_n εⁿ Z_n = K(ε) + δ(S(ε))`, in the bimodule. -/
noncomputable def bimoduleSeries (P : BlockSplitting δ) (V : ℕ → E) (ε : ℂ) : E :=
  ∑' n, ε ^ n • P.bimoduleCoeff V n

/-- **The generator** `S(ε) = L Z(ε) = Σ_n εⁿ L Z_n`, an element of the algebra. -/
noncomputable def bimoduleGenerator (P : BlockSplitting δ) (V : ℕ → E) (ε : ℂ) : A :=
  P.prim (P.bimoduleSeries V ε)

/-- **The block-diagonal perturbation** `K(ε) = 𝒟 Z(ε) = Σ_n εⁿ 𝒟 Z_n`, an element of the
bimodule. -/
noncomputable def bimoduleEffective (P : BlockSplitting δ) (V : ℕ → E) (ε : ℂ) : E :=
  P.diag (P.bimoduleSeries V ε)

end Coefficients

/-! ### The splitting of the square-zero extension -/

section SquareZero

/-- **The splitting of the square-zero extension**: `(a, x) ↦ (a, 𝒟 x)` and
`(a, x) ↦ (L x, 0)`. -/
noncomputable def squareZero (P : BlockSplitting δ) :
    BlockSplitting (squareZeroDerivation δ) where
  diag :=
    { toFun := fun x ↦ inl x.fst + inr (P.diag x.snd)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp
      cont := (TrivSqZeroExt.continuous_inl.comp TrivSqZeroExt.continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp (P.diag.continuous.comp TrivSqZeroExt.continuous_snd)) }
  prim :=
    { toFun := fun x ↦ inl (P.prim x.snd)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp
      cont := TrivSqZeroExt.continuous_inl.comp
        (P.prim.continuous.comp TrivSqZeroExt.continuous_snd) }
  mem_graph x := mem_graph_squareZeroDerivation.mpr ⟨by
    simpa using P.mem_graph x.snd, by simp⟩

variable (P : BlockSplitting δ)

theorem squareZero_diag (x : TrivSqZeroExt A E) :
    P.squareZero.diag x = inl x.fst + inr (P.diag x.snd) := rfl

theorem squareZero_prim (x : TrivSqZeroExt A E) : P.squareZero.prim x = inl (P.prim x.snd) := rfl

theorem squareZero_sub_diag (x : TrivSqZeroExt A E) :
    x - P.squareZero.diag x = inr (x.snd - P.diag x.snd) := by
  rw [squareZero_diag]
  ext <;> simp

variable {P} in
/-- The splitting of the extension has the constants of `P`. -/
theorem HasBounds.squareZero {q ℓ : ℝ} (hP : P.HasBounds q ℓ) : P.squareZero.HasBounds q ℓ where
  one_le := hP.one_le
  nonneg := hP.nonneg
  norm_sub_diag_le x := by
    rw [squareZero_sub_diag, norm_inr, norm_def]
    refine (hP.norm_sub_diag_le _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hP.one_le]))
    linarith [norm_nonneg x.fst]
  norm_prim_le x := by
    rw [squareZero_prim, norm_inl, norm_def]
    refine (hP.norm_prim_le _).trans (mul_le_mul_of_nonneg_left ?_ hP.nonneg)
    linarith [norm_nonneg x.fst]

end SquareZero

variable (P : BlockSplitting δ)

/-- The coefficients of the extension for the perturbation `(0, V)` are `(0, Z_n)`. -/
theorem squareZero_coeff (V : ℕ → E) (n : ℕ) :
    P.squareZero.coeff (fun n ↦ inr (V n)) n = inr (P.bimoduleCoeff V n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 : (fun i ↦ if _h : i < n then P.squareZero.prim (P.squareZero.coeff
        (fun n ↦ inr (V n)) i) else 0) = fun i ↦ (inl (if _h : i < n then
          P.prim (P.bimoduleCoeff V i) else 0) : TrivSqZeroExt A E) := by
      ext1 i
      split_ifs with h
      · rw [ih i h, squareZero_prim, snd_inr]
      · rw [inl_zero]
    have h2 : (fun i ↦ if _h : i < n then P.squareZero.coeff (fun n ↦ inr (V n)) i -
        P.squareZero.diag (P.squareZero.coeff (fun n ↦ inr (V n)) i) else 0) =
        fun i ↦ (inr (if _h : i < n then P.bimoduleCoeff V i - P.diag (P.bimoduleCoeff V i)
          else 0) : TrivSqZeroExt A E) := by
      ext1 i
      split_ifs with h
      · rw [ih i h, squareZero_sub_diag, snd_inr]
      · rw [inr_zero]
    rw [coeff, bimoduleCoeff, h1, h2]
    simp only [nestedLie_inl_inr, ← inr_smul, ← inr_sum, ← inr_sub]

theorem squareZero_series (V : ℕ → E) (ε : ℂ) :
    P.squareZero.series (fun n ↦ inr (V n)) ε = inr (P.bimoduleSeries V ε) := by
  rw [series, bimoduleSeries]
  simp only [squareZero_coeff, ← inr_smul]
  by_cases h : Summable fun n ↦ ε ^ n • P.bimoduleCoeff V n
  · exact (hasSum_inr E h.hasSum).tsum_eq
  · rw [tsum_eq_zero_of_not_summable h, inr_zero]
    refine tsum_eq_zero_of_not_summable fun h' ↦ h ?_
    refine (h'.hasSum.map (⟨⟨snd, snd_zero⟩, snd_add⟩ : TrivSqZeroExt A E →+ E)
      TrivSqZeroExt.continuous_snd).summable.congr fun n ↦ ?_
    exact snd_inr A _

theorem squareZero_generator (V : ℕ → E) (ε : ℂ) :
    P.squareZero.generator (fun n ↦ inr (V n)) ε = inl (P.bimoduleGenerator V ε) := by
  rw [generator, squareZero_series, squareZero_prim, snd_inr, bimoduleGenerator]

theorem squareZero_effective (V : ℕ → E) (ε : ℂ) :
    P.squareZero.effective (fun n ↦ inr (V n)) ε = inr (P.bimoduleEffective V ε) := by
  rw [effective, squareZero_series, squareZero_diag, snd_inr, fst_inr, inl_zero, zero_add,
    bimoduleEffective]

omit [NormedAlgebra ℂ A] [NormedSpace ℂ E] [Module A E] [Module Aᵐᵒᵖ E] [IsBoundedSMul A E]
  [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] [IsScalarTower ℂ A E]
  [IsScalarTower ℂ Aᵐᵒᵖ E] in
private theorem inr_single (V : E) :
    (fun n ↦ (inr ((Pi.single 1 V : ℕ → E) n) : TrivSqZeroExt A E)) =
      (Pi.single 1 (inr V) : ℕ → TrivSqZeroExt A E) := by
  ext1 n
  rcases eq_or_ne n 1 with rfl | hn
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hn, inr_zero]

/-! ### The recursion and the first orders -/

variable {V : ℕ → E}

theorem bimoduleCoeff_zero (hV : V 0 = 0) : P.bimoduleCoeff V 0 = 0 := by
  have h := P.squareZero.coeff_zero (V := fun n ↦ inr (V n)) (by rw [hV, inr_zero])
  rw [squareZero_coeff, ← inr_zero A] at h
  exact inr_injective h

/-- **The recursion**
`Z_n = Σ_k (ad S)^k (V)_n / k! - Σ_{k ≥ 1} (ad S)^k (Y)_n / (k + 1)!` in the bimodule, with
`S_i = L Z_i` and `Y_i = Z_i - 𝒟 Z_i`. -/
theorem bimoduleCoeff_eq (hV : V 0 = 0) (n : ℕ) :
    P.bimoduleCoeff V n =
      ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
          bimoduleNestedLie (fun i ↦ P.prim (P.bimoduleCoeff V i)) V k n -
        ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) •
          bimoduleNestedLie (fun i ↦ P.prim (P.bimoduleCoeff V i))
            (fun i ↦ P.bimoduleCoeff V i - P.diag (P.bimoduleCoeff V i)) k n := by
  have h := P.squareZero.coeff_eq (V := fun n ↦ inr (V n)) (by rw [hV, inr_zero]) n
  simp only [squareZero_coeff, squareZero_sub_diag, squareZero_prim, snd_inr, nestedLie_inl_inr,
    ← inr_smul, ← inr_sum, ← inr_sub] at h
  exact inr_injective h

/-- `Z_1 = V`. -/
theorem bimoduleCoeff_one (V : E) : P.bimoduleCoeff (Pi.single 1 V) 1 = V := by
  have h := P.squareZero.coeff_one (inr V)
  rw [← inr_single, squareZero_coeff] at h
  exact inr_injective h

/-- **The second order**, `Z_2 = (1 / 2) [L V, V + 𝒟 V]`. -/
theorem bimoduleCoeff_two (V : E) :
    P.bimoduleCoeff (Pi.single 1 V) 2 = (1 / 2 : ℂ) • bimoduleLie (P.prim V) (V + P.diag V) := by
  have h := P.squareZero.coeff_two (inr V)
  rw [generatorCoeff, effectiveCoeff, coeff_one, ← inr_single, squareZero_coeff, squareZero_prim,
    squareZero_diag, snd_inr, fst_inr, inl_zero, zero_add, ← inr_add, lie_inl_inr, ← inr_smul] at h
  exact inr_injective h

/-! ### The transformation -/

section Transform

variable [CompleteSpace A] [CompleteSpace E] {q ℓ ρ v : ℝ} {ε : ℂ} (hV : V 0 = 0)
  (hP : P.HasBounds q ℓ) (hv : ∀ M, ∑ n ∈ range M, ‖V n‖ * ρ ^ n ≤ v)
  (h : 5 * (1 + q) * ℓ * v ≤ 1) (hε : ‖ε‖ ≤ ρ)
include hV hP hv h hε

omit [NormedAlgebra ℂ A] [NormedSpace ℂ E] [IsScalarTower ℂ A E] [IsScalarTower ℂ Aᵐᵒᵖ E]
  [CompleteSpace A] [CompleteSpace E] hP h hε in
private theorem lift_hyp : (fun n ↦ (inr (V n) : TrivSqZeroExt A E)) 0 = 0 ∧
    ∀ M, ∑ n ∈ range M, ‖(inr (V n) : TrivSqZeroExt A E)‖ * ρ ^ n ≤ v :=
  ⟨by simp only [hV, inr_zero], by simpa only [norm_inr] using hv⟩

theorem hasSum_bimoduleSeries :
    HasSum (fun n ↦ ε ^ n • P.bimoduleCoeff V n) (P.bimoduleSeries V ε) := by
  obtain ⟨h1, h2⟩ := lift_hyp (A := A) hV hv
  have h3 := (P.squareZero.hasSum_series h1 hP.squareZero h2 h hε).map
    (⟨⟨snd, snd_zero⟩, snd_add⟩ : TrivSqZeroExt A E →+ E) TrivSqZeroExt.continuous_snd
  rw [squareZero_series] at h3
  refine h3.congr_fun fun n ↦ ?_
  change _ = snd (ε ^ n • P.squareZero.coeff _ n)
  rw [squareZero_coeff, snd_smul, snd_inr]

theorem hasSum_bimoduleGenerator :
    HasSum (fun n ↦ ε ^ n • P.prim (P.bimoduleCoeff V n)) (P.bimoduleGenerator V ε) :=
  (P.prim.hasSum (P.hasSum_bimoduleSeries hV hP hv h hε)).congr_fun fun _ ↦ (map_smul _ _ _).symm

theorem hasSum_bimoduleEffective :
    HasSum (fun n ↦ ε ^ n • P.diag (P.bimoduleCoeff V n)) (P.bimoduleEffective V ε) :=
  (P.diag.hasSum (P.hasSum_bimoduleSeries hV hP hv h hε)).congr_fun fun _ ↦ (map_smul _ _ _).symm

/-- `‖Z‖ ≤ 2 v`. -/
theorem norm_bimoduleSeries_le : ‖P.bimoduleSeries V ε‖ ≤ 2 * v := by
  obtain ⟨h1, h2⟩ := lift_hyp (A := A) hV hv
  simpa only [squareZero_series, norm_inr] using
    P.squareZero.norm_series_le h1 hP.squareZero h2 h hε

/-- `‖S‖ ≤ 2 ℓ v ≤ 2 / (5 (1 + q))`. -/
theorem norm_bimoduleGenerator_le : ‖P.bimoduleGenerator V ε‖ ≤ 2 * ℓ * v := by
  obtain ⟨h1, h2⟩ := lift_hyp (A := A) hV hv
  simpa only [squareZero_generator, norm_inl] using
    P.squareZero.norm_generator_le h1 hP.squareZero h2 h hε

/-- **The Schrieffer–Wolff transformation for a derivation with values in a bimodule.** Let
`V(ε) = Σ_{n ≥ 1} εⁿ V_n` in `E` with `Σ_n ‖V_n‖ ρⁿ ≤ v`, `|ε| ≤ ρ` and `5 (1 + q) ℓ v ≤ 1`. Then
`S = L Z(ε)` and `K = 𝒟 Z(ε)` satisfy `δ(e^S) = e^S V(ε) - K e^S`. -/
theorem exp_bimoduleGenerator_mem_graph (hδ : IsClosedDerivation δ) :
    (NormedSpace.exp (P.bimoduleGenerator V ε),
      NormedSpace.exp (P.bimoduleGenerator V ε) • (∑' n, ε ^ n • V n) -
        MulOpposite.op (NormedSpace.exp (P.bimoduleGenerator V ε)) • P.bimoduleEffective V ε) ∈
      δ.graph := by
  obtain ⟨h1, h2⟩ := lift_hyp (A := A) hV hv
  have h3 := P.squareZero.exp_generator_mem_graph h1 hP.squareZero h2 h hε
    (isClosedDerivation_squareZero hδ)
  have h4 : ∑' n, ε ^ n • (inr (V n) : TrivSqZeroExt A E) = inr (∑' n, ε ^ n • V n) := by
    have h5 : Summable fun n ↦ ε ^ n • V n :=
      (summable_norm_smul_of_partial_sums hv hε).of_norm
    have h6 : HasSum (fun n ↦ (inr (ε ^ n • V n) : TrivSqZeroExt A E)) _ := hasSum_inr E h5.hasSum
    simpa only [inr_smul] using h6.tsum_eq
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℂ E
  rw [squareZero_generator, squareZero_effective, h4, exp_inl, inl_mul_inr, inr_mul_inl,
    ← inr_sub, mem_graph_squareZeroDerivation] at h3
  exact h3.1

end Transform

/-! ### The transformation for a perturbation `ε V` -/

section Linear

omit [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] [IsScalarTower ℂ A E]
  [IsScalarTower ℂ Aᵐᵒᵖ E] in
private theorem map_sub_sum' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F)
    (V : ℕ → E) (ε : ℂ) (N : ℕ) :
    f (P.bimoduleSeries V ε) - ∑ n ∈ range N, ε ^ n • f (P.bimoduleCoeff V n) =
      f (P.bimoduleSeries V ε - ∑ n ∈ range N, ε ^ n • P.bimoduleCoeff V n) := by
  simp only [map_sub, map_sum, map_smul]

variable [CompleteSpace A] [CompleteSpace E] {q ℓ : ℝ} {ε : ℂ} {V : E} (hP : P.HasBounds q ℓ)
  (hε : 5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖ ≤ 1)
include hP hε

/-- **The Schrieffer–Wolff transformation for a derivation with values in a bimodule**, with the
perturbation `ε V`: for `5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, `δ(e^S) = e^S (ε V) - K e^S`. -/
theorem exp_bimoduleGenerator_smul_mem_graph (hδ : IsClosedDerivation δ) :
    (NormedSpace.exp (P.bimoduleGenerator (Pi.single 1 V) ε),
      NormedSpace.exp (P.bimoduleGenerator (Pi.single 1 V) ε) • ε • V -
        MulOpposite.op (NormedSpace.exp (P.bimoduleGenerator (Pi.single 1 V) ε)) •
          P.bimoduleEffective (Pi.single 1 V) ε) ∈ δ.graph := by
  have h1 := P.exp_bimoduleGenerator_mem_graph (V := Pi.single 1 V) (ε := ε)
    (Pi.single_eq_of_ne zero_ne_one _) hP (sum_norm_single_one_le V (norm_nonneg ε))
    (by linarith) le_rfl hδ
  rwa [tsum_eq_single 1 fun n hn ↦ by rw [Pi.single_eq_of_ne hn, smul_zero], Pi.single_eq_same,
    pow_one] at h1

/-- `‖S‖ ≤ 2 ℓ ‖ε V‖`. -/
theorem norm_bimoduleGenerator_smul_le :
    ‖P.bimoduleGenerator (Pi.single 1 V) ε‖ ≤ 2 * ℓ * (‖V‖ * ‖ε‖) :=
  P.norm_bimoduleGenerator_le (Pi.single_eq_of_ne zero_ne_one _) hP
    (sum_norm_single_one_le V (norm_nonneg ε)) (by linarith) le_rfl

/-- `‖K‖ ≤ 2 d ‖ε V‖`. -/
theorem norm_bimoduleEffective_smul_le {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) :
    ‖P.bimoduleEffective (Pi.single 1 V) ε‖ ≤ 2 * d * (‖V‖ * ‖ε‖) :=
  (hd _).trans ((mul_le_mul_of_nonneg_left (P.norm_bimoduleSeries_le
    (Pi.single_eq_of_ne zero_ne_one _) hP (sum_norm_single_one_le V (norm_nonneg ε))
    (by linarith) le_rfl) hd0).trans_eq (by ring))

/-- **Truncation**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of `Z` after the order `N` is at
most `2 ‖ε V‖ θ^N`. -/
theorem norm_bimoduleSeries_smul_sub_sum_le (N : ℕ) :
    ‖P.bimoduleSeries (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.bimoduleCoeff (Pi.single 1 V) n‖ ≤
      2 * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  have h := P.squareZero.norm_series_smul_sub_sum_le (V := inr V) hP.squareZero
    (by rwa [norm_inr]) N
  rw [← inr_single, squareZero_series] at h
  simpa only [squareZero_coeff, ← inr_smul, ← inr_sum, ← inr_sub, norm_inr] using h

/-- **Truncation of the generator**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of `S` after the
order `N` is at most `2 ℓ ‖ε V‖ θ^N`. -/
theorem norm_bimoduleGenerator_sub_sum_le (N : ℕ) :
    ‖P.bimoduleGenerator (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.prim (P.bimoduleCoeff (Pi.single 1 V) n)‖ ≤
      2 * ℓ * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  rw [bimoduleGenerator, P.map_sub_sum']
  refine (hP.norm_prim_le _).trans ((mul_le_mul_of_nonneg_left
    (P.norm_bimoduleSeries_smul_sub_sum_le hP hε N) hP.nonneg).trans_eq (by ring))

/-- **Truncation of the transformed operator**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of
`K` after the order `N` is at most `2 d ‖ε V‖ θ^N`. -/
theorem norm_bimoduleEffective_sub_sum_le {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) (N : ℕ) :
    ‖P.bimoduleEffective (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.diag (P.bimoduleCoeff (Pi.single 1 V) n)‖ ≤
      2 * d * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  rw [bimoduleEffective, P.map_sub_sum']
  refine (hd _).trans ((mul_le_mul_of_nonneg_left
    (P.norm_bimoduleSeries_smul_sub_sum_le hP hε N) hd0).trans_eq (by ring))

end Linear

/-! ### Uniqueness -/

section Uniqueness

variable [CompleteSpace A] [CompleteSpace E] {q ℓ : ℝ}

omit [IsScalarTower ℂ A E] [IsScalarTower ℂ Aᵐᵒᵖ E] [CompleteSpace A] [CompleteSpace E] in
private theorem mem_graph_exp_inl {S : A} {V K : E} :
    (NormedSpace.exp (inl S : TrivSqZeroExt A E),
        NormedSpace.exp (inl S : TrivSqZeroExt A E) * inr V -
          inr K * NormedSpace.exp (inl S : TrivSqZeroExt A E)) ∈ (squareZeroDerivation δ).graph ↔
      (NormedSpace.exp S, NormedSpace.exp S • V - MulOpposite.op (NormedSpace.exp S) • K) ∈
        δ.graph := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℂ E
  rw [exp_inl, inl_mul_inr, inr_mul_inl, ← inr_sub, mem_graph_squareZeroDerivation]
  simp only [fst_inl, snd_inr, fst_inr, and_true]

/-- **Existence and uniqueness of the Schrieffer–Wolff generator for a derivation with values in a
bimodule.** Let `δ` be a closed derivation of `A` with values in `E`, with a splitting such that
`L 𝒟 = 0`, `‖X - 𝒟 X‖ ≤ q ‖X‖`, `‖L X‖ ≤ ℓ ‖X‖`, and let `V ∈ E` with `5 (1 + q) ℓ ‖V‖ ≤ 1`. There
is exactly one `S ∈ A` in the domain of `δ` with `L (δ S) = S` and `‖S‖ ≤ 1 / (2 (1 + q))` such that
`δ(e^S) = e^S V - K e^S` for some `K` in the range of `𝒟`. -/
theorem existsUnique_bimodule {P : BlockSplitting δ} (hP : ∀ X, P.prim (P.diag X) = 0)
    (hδ : IsClosedDerivation δ) (hB : P.HasBounds q ℓ) {V : E}
    (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃! S : A, ((∃ Y, (S, Y) ∈ δ.graph ∧ P.prim Y = S) ∧ ‖S‖ ≤ 1 / (2 * (1 + q))) ∧
      ∃ K ∈ Set.range P.diag, (NormedSpace.exp S,
        NormedSpace.exp S • V - MulOpposite.op (NormedSpace.exp S) • K) ∈ δ.graph := by
  have hP' : ∀ x, P.squareZero.prim (P.squareZero.diag x) = 0 := fun x ↦ by
    rw [squareZero_diag, squareZero_prim, snd_add, snd_inl, snd_inr, zero_add, hP, inl_zero]
  obtain ⟨T, ⟨⟨⟨Y, hT, hT0⟩, hTn⟩, K, ⟨X, rfl⟩, hK⟩, hu⟩ := existsUnique_of_prim_diag hP'
    (isClosedDerivation_squareZero hδ) hB.squareZero (V := inr V) (by rwa [norm_inr])
  rw [squareZero_prim] at hT0
  have key : ∀ S : A, (((∃ Y, (S, Y) ∈ δ.graph ∧ P.prim Y = S) ∧ ‖S‖ ≤ 1 / (2 * (1 + q))) ∧
      ∃ K ∈ Set.range P.diag, (NormedSpace.exp S,
        NormedSpace.exp S • V - MulOpposite.op (NormedSpace.exp S) • K) ∈ δ.graph) →
      inl S = T := by
    rintro S ⟨⟨⟨Y, h1, h2⟩, h3⟩, K, ⟨X, rfl⟩, h4⟩
    refine hu _ ⟨⟨⟨inr Y, mem_graph_squareZeroDerivation.mpr ⟨h1, rfl⟩, ?_⟩, ?_⟩,
      inr (P.diag X), ⟨inr X, ?_⟩, mem_graph_exp_inl.mpr h4⟩
    · rw [squareZero_prim, snd_inr, h2]
    · rwa [norm_inl]
    · rw [squareZero_diag, fst_inr, snd_inr, inl_zero, zero_add]
  subst hT0
  rw [mem_graph_squareZeroDerivation] at hT
  refine ⟨P.prim Y.snd, ⟨⟨⟨Y.snd, hT.1, rfl⟩, by rwa [norm_inl] at hTn⟩, P.diag X.snd,
    ⟨_, rfl⟩, ?_⟩, fun S hS ↦ inl_injective (key S hS)⟩
  -- the component of `K` in the algebra vanishes
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℂ E
  rw [mem_graph_squareZeroDerivation, exp_inl, squareZero_diag] at hK
  have h5 : X.fst * NormedSpace.exp (P.prim Y.snd) = 0 := by
    have h6 := hK.2
    rwa [add_mul, inl_mul_inr, inl_mul_inl, inr_mul_inl, fst_sub, fst_inr, fst_add, fst_inl,
      fst_inr, add_zero, zero_sub, neg_eq_zero] at h6
  have h6 := hK.1
  rw [add_mul, inl_mul_inr, inl_mul_inl, inr_mul_inl, snd_sub, snd_inr, snd_add, snd_inl, snd_inr,
    zero_add, fst_inl] at h6
  exact h6

end Uniqueness

/-! ### Preserved subspaces -/

section Invariance

omit [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E] [IsScalarTower ℂ A E]
  [IsScalarTower ℂ Aᵐᵒᵖ E]

variable {P : BlockSplitting δ} {I : Submodule ℝ A} {J : Submodule ℝ E}
  (hI : ∀ a ∈ I, ∀ x ∈ J, bimoduleLie a x ∈ J) (hd : ∀ x ∈ J, P.diag x ∈ J)
  (hp : ∀ x ∈ J, P.prim x ∈ I) {V : ℕ → E} (hV : ∀ n, V n ∈ J)

include hI in
theorem _root_.ManyBody.bimoduleNestedLie_mem {S : ℕ → A} (hS : ∀ n, S n ∈ I)
    (hV : ∀ n, V n ∈ J) (k n : ℕ) : bimoduleNestedLie S V k n ∈ J := by
  induction k generalizing n with
  | zero => exact hV n
  | succ k ih => exact J.sum_mem fun _ _ ↦ hI _ (hS _) _ (ih _)

include hI hd hp hV

/-- **Preserved subspaces.** Let `I ⊂ A` and `J ⊂ E` be real subspaces with `[I, J] ⊂ J`,
`𝒟 J ⊂ J` and `L J ⊂ I`. If the perturbation has its terms in `J`, so has `Z`. Examples are the
commutant of a symmetry, and the skew-symmetric elements of `A` with the symmetric elements of
`E`. -/
theorem bimoduleCoeff_mem (n : ℕ) : P.bimoduleCoeff V n ∈ J := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hS : ∀ i, (if _h : i < n then P.prim (P.bimoduleCoeff V i) else 0) ∈ I := fun i ↦ by
      split_ifs with h
      exacts [hp _ (ih i h), I.zero_mem]
    have hY : ∀ i, (if _h : i < n then P.bimoduleCoeff V i - P.diag (P.bimoduleCoeff V i)
        else 0) ∈ J := fun i ↦ by
      split_ifs with h
      exacts [J.sub_mem (ih i h) (hd _ (ih i h)), J.zero_mem]
    rw [bimoduleCoeff]
    simp only [Complex.coe_smul]
    exact J.sub_mem (J.sum_mem fun k _ ↦ J.smul_mem _ (bimoduleNestedLie_mem hI hS hV k n))
      (J.sum_mem fun k _ ↦ J.smul_mem _ (bimoduleNestedLie_mem hI hS hY k n))

variable (hc : IsClosed (J : Set E)) {ε : ℂ} (hε : ∀ x ∈ J, ε • x ∈ J)
include hc hε

theorem bimoduleSeries_mem : P.bimoduleSeries V ε ∈ J := by
  have h (n : ℕ) : ∀ x ∈ J, ε ^ n • x ∈ J := by
    induction n with
    | zero => exact fun x hx ↦ by rwa [pow_zero, one_smul]
    | succ n ih =>
      intro x hx
      rw [pow_succ, mul_smul]
      exact ih _ (hε x hx)
  exact tsum_mem hc fun n ↦ h n _ (bimoduleCoeff_mem hI hd hp hV n)

theorem bimoduleGenerator_mem : P.bimoduleGenerator V ε ∈ I :=
  hp _ (bimoduleSeries_mem hI hd hp hV hc hε)

theorem bimoduleEffective_mem : P.bimoduleEffective V ε ∈ J :=
  hd _ (bimoduleSeries_mem hI hd hp hV hc hε)

end Invariance

/-- **The transformation with a preserved real structure.** Let `I ⊂ A` and `J ⊂ E` be real
subspaces with `[I, J] ⊂ J`, `𝒟 J ⊂ J`, `L J ⊂ I` and `J` closed. For `V ∈ J` with
`θ = 5 (1 + q) ℓ ‖V‖ ≤ 1` there is `Z ∈ E` such that `S = L Z ∈ I` and `K = 𝒟 Z ∈ J` satisfy
`δ(e^S) = e^S V - K e^S`, `‖S‖ ≤ 2 ℓ ‖V‖`, `‖K‖ ≤ 2 d ‖V‖`, `‖K - 𝒟 V‖ ≤ 2 d ‖V‖ θ` and
`‖K - 𝒟 V - (1 / 2) 𝒟 [L V, V + 𝒟 V]‖ ≤ 2 d ‖V‖ θ²`. -/
theorem exists_transformation [CompleteSpace A] [CompleteSpace E] {q ℓ : ℝ} (P : BlockSplitting δ)
    (hδ : IsClosedDerivation δ) (hP : P.HasBounds q ℓ) {V : E} (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1)
    {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) {I : Submodule ℝ A} {J : Submodule ℝ E}
    (hI : ∀ a ∈ I, ∀ x ∈ J, bimoduleLie a x ∈ J) (hJd : ∀ x ∈ J, P.diag x ∈ J)
    (hJp : ∀ x ∈ J, P.prim x ∈ I) (hJ : IsClosed (J : Set E)) (hVJ : V ∈ J) :
    ∃ Z : E, P.prim Z ∈ I ∧ P.diag Z ∈ J ∧ ‖P.prim Z‖ ≤ 2 * ℓ * ‖V‖ ∧
      ‖P.diag Z‖ ≤ 2 * d * ‖V‖ ∧
      ‖P.diag Z - P.diag V‖ ≤ 2 * d * ‖V‖ * (5 * (1 + q) * ℓ * ‖V‖) ∧
      ‖P.diag Z - (P.diag V + (1 / 2 : ℂ) • P.diag (bimoduleLie (P.prim V) (V + P.diag V)))‖ ≤
        2 * d * ‖V‖ * (5 * (1 + q) * ℓ * ‖V‖) ^ 2 ∧
      (NormedSpace.exp (P.prim Z), NormedSpace.exp (P.prim Z) • V -
        MulOpposite.op (NormedSpace.exp (P.prim Z)) • P.diag Z) ∈ δ.graph := by
  have hε : 5 * (1 + q) * ℓ * ‖V‖ * ‖(1 : ℂ)‖ ≤ 1 := by rwa [norm_one, mul_one]
  have hV' : ∀ n, (Pi.single 1 V : ℕ → E) n ∈ J := fun n ↦ by
    rcases eq_or_ne n 1 with rfl | hn
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hn]
      exact J.zero_mem
  have h1 : ∀ x ∈ J, (1 : ℂ) • x ∈ J := fun x hx ↦ by rwa [one_smul]
  refine ⟨P.bimoduleSeries (Pi.single 1 V) 1, bimoduleGenerator_mem hI hJd hJp hV' hJ h1,
    bimoduleEffective_mem hI hJd hJp hV' hJ h1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [bimoduleGenerator] using P.norm_bimoduleGenerator_smul_le hP hε
  · simpa [bimoduleEffective] using P.norm_bimoduleEffective_smul_le hP hε hd0 hd
  · have h2 := P.norm_bimoduleEffective_sub_sum_le hP hε hd0 hd 1
    rw [sum_range_succ, sum_range_one, P.bimoduleCoeff_zero (Pi.single_eq_of_ne zero_ne_one _),
      P.bimoduleCoeff_one] at h2
    simpa [bimoduleEffective] using h2
  · have h2 := P.norm_bimoduleEffective_sub_sum_le hP hε hd0 hd 2
    rw [sum_range_succ, sum_range_succ, sum_range_one,
      P.bimoduleCoeff_zero (Pi.single_eq_of_ne zero_ne_one _), P.bimoduleCoeff_one,
      P.bimoduleCoeff_two] at h2
    simpa [bimoduleEffective] using h2
  · simpa [bimoduleGenerator, bimoduleEffective] using
      P.exp_bimoduleGenerator_smul_mem_graph hP hε hδ

end BlockSplitting

/-! ### The commutator with an element of the bimodule -/

section Inner

omit [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]

/-- **The derivation `a ↦ [H₀, a] = H₀ a - a H₀`** of an element `H₀` of the bimodule, defined
everywhere. For `E = A` it is `ManyBody.innerDerivation`. -/
noncomputable def bimoduleDerivation (H₀ : E) : A →ₗ.[ℂ] E :=
  LinearMap.toPMap
    { toFun := fun a ↦ MulOpposite.op a • H₀ - a • H₀
      map_add' := fun a b ↦ by rw [MulOpposite.op_add, add_smul, add_smul]; abel
      map_smul' := fun c a ↦ by
        rw [MulOpposite.op_smul, smul_assoc, smul_assoc, RingHom.id_apply, smul_sub] } ⊤

theorem mem_graph_bimoduleDerivation {H₀ : E} {a : A} {x : E} :
    (a, x) ∈ (bimoduleDerivation (A := A) H₀).graph ↔ MulOpposite.op a • H₀ - a • H₀ = x := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, h⟩
    exact h
  · intro h
    exact ⟨⟨a, trivial⟩, rfl, h⟩

/-- `(T, T V - K T)` is in the graph of `[H₀, ·]` if and only if `T (H₀ + V) = (H₀ + K) T`. -/
theorem mem_graph_bimoduleDerivation_iff {H₀ V K : E} {T : A} :
    (T, T • V - MulOpposite.op T • K) ∈ (bimoduleDerivation (A := A) H₀).graph ↔
      T • (H₀ + V) = MulOpposite.op T • (H₀ + K) := by
  rw [mem_graph_bimoduleDerivation, smul_add, smul_add, sub_eq_sub_iff_add_eq_add,
    add_comm (T • V), eq_comm]

variable [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [SMulCommClass A Aᵐᵒᵖ E]

theorem isClosedDerivation_bimoduleDerivation (H₀ : E) :
    IsClosedDerivation (bimoduleDerivation (A := A) H₀) where
  isClosed := by
    have h : ((bimoduleDerivation (A := A) H₀).graph : Set (A × E)) =
        {z | MulOpposite.op z.1 • H₀ - z.1 • H₀ = z.2} := by
      ext ⟨a, x⟩
      exact mem_graph_bimoduleDerivation
    rw [LinearPMap.IsClosed, h]
    exact isClosed_eq (((MulOpposite.continuous_op.comp _root_.continuous_fst).smul
      continuous_const).sub (_root_.continuous_fst.smul continuous_const)) _root_.continuous_snd
  one_mem := mem_graph_bimoduleDerivation.mpr (by
    rw [MulOpposite.op_one, one_smul, one_smul, sub_self])
  leibniz {a b x y} ha hb := by
    rw [mem_graph_bimoduleDerivation] at *
    rw [← ha, ← hb, MulOpposite.op_mul, mul_smul, mul_smul, smul_sub, smul_sub,
      ← smul_comm a (MulOpposite.op b), sub_add_sub_cancel]

namespace BlockSplitting

variable [CompleteSpace A] [CompleteSpace E] {q ℓ : ℝ} {H₀ : E}

/-- **The Schrieffer–Wolff transformation in a bimodule**: for `H₀, V ∈ E` and
`5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, `e^S (H₀ + ε V) = (H₀ + K) e^S` with `S ∈ A` and `K` in the range of
`𝒟`. -/
theorem exp_bimoduleGenerator_conj (P : BlockSplitting (bimoduleDerivation (A := A) H₀))
    (hP : P.HasBounds q ℓ) {ε : ℂ} {V : E} (hε : 5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖ ≤ 1) :
    NormedSpace.exp (P.bimoduleGenerator (Pi.single 1 V) ε) • (H₀ + ε • V) =
      MulOpposite.op (NormedSpace.exp (P.bimoduleGenerator (Pi.single 1 V) ε)) •
        (H₀ + P.bimoduleEffective (Pi.single 1 V) ε) :=
  mem_graph_bimoduleDerivation_iff.mp
    (P.exp_bimoduleGenerator_smul_mem_graph hP hε (isClosedDerivation_bimoduleDerivation H₀))

omit [NormedSpace ℂ E] [IsBoundedSMul A E] [IsBoundedSMul Aᵐᵒᵖ E] [IsScalarTower ℂ A E]
  [IsScalarTower ℂ Aᵐᵒᵖ E] [CompleteSpace E] in
/-- The inverse transformation: `e^S X = Y e^S` gives `e^{-S} Y = X e^{-S}`. -/
theorem _root_.ManyBody.exp_neg_smul_eq {S : A} {X Y : E}
    (h : NormedSpace.exp S • X = MulOpposite.op (NormedSpace.exp S) • Y) :
    NormedSpace.exp (-S) • Y = MulOpposite.op (NormedSpace.exp (-S)) • X := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl S)), neg_add_cancel,
      NormedSpace.exp_zero]
  have h2 : NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl S)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h3 := congrArg (fun Z ↦ MulOpposite.op (NormedSpace.exp (-S)) • NormedSpace.exp (-S) • Z) h
  rw [smul_smul _ (NormedSpace.exp S), h1, one_smul,
    smul_comm (NormedSpace.exp (-S)) (MulOpposite.op (NormedSpace.exp S)), smul_smul,
    ← MulOpposite.op_mul, h2, MulOpposite.op_one, one_smul] at h3
  exact h3.symm

/-- **The transformation with a preserved real structure**, `exists_transformation` for the
commutator with `H₀ ∈ E`: `e^S (H₀ + V) = (H₀ + K) e^S`. With the skew-symmetric elements as `I` and
the symmetric ones as `J`, `e^S` is unitary. -/
theorem exists_bimodule_transformation (P : BlockSplitting (bimoduleDerivation (A := A) H₀))
    (hP : P.HasBounds q ℓ) {V : E} (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) {I : Submodule ℝ A} {J : Submodule ℝ E}
    (hI : ∀ a ∈ I, ∀ x ∈ J, bimoduleLie a x ∈ J) (hJd : ∀ x ∈ J, P.diag x ∈ J)
    (hJp : ∀ x ∈ J, P.prim x ∈ I) (hJ : IsClosed (J : Set E)) (hVJ : V ∈ J) :
    ∃ Z : E, P.prim Z ∈ I ∧ P.diag Z ∈ J ∧ ‖P.prim Z‖ ≤ 2 * ℓ * ‖V‖ ∧
      ‖P.diag Z‖ ≤ 2 * d * ‖V‖ ∧
      ‖P.diag Z - P.diag V‖ ≤ 2 * d * ‖V‖ * (5 * (1 + q) * ℓ * ‖V‖) ∧
      ‖P.diag Z - (P.diag V + (1 / 2 : ℂ) • P.diag (bimoduleLie (P.prim V) (V + P.diag V)))‖ ≤
        2 * d * ‖V‖ * (5 * (1 + q) * ℓ * ‖V‖) ^ 2 ∧
      NormedSpace.exp (P.prim Z) • (H₀ + V) =
        MulOpposite.op (NormedSpace.exp (P.prim Z)) • (H₀ + P.diag Z) := by
  obtain ⟨Z, h1, h2, h3, h4, h5, h7, h6⟩ := P.exists_transformation
    (isClosedDerivation_bimoduleDerivation H₀) hP hV hd0 hd hI hJd hJp hJ hVJ
  exact ⟨Z, h1, h2, h3, h4, h5, h7, mem_graph_bimoduleDerivation_iff.mp h6⟩

/-- **Existence and uniqueness of the Schrieffer–Wolff generator in a bimodule**: for `H₀, V ∈ E`
and `5 (1 + q) ℓ ‖V‖ ≤ 1` there is exactly one `S ∈ A` with `L [H₀, S] = S` and
`‖S‖ ≤ 1 / (2 (1 + q))` such that `e^S (H₀ + V) = (H₀ + K) e^S` for some `K` in the range of
`𝒟`. -/
theorem existsUnique_bimodule_conj {P : BlockSplitting (bimoduleDerivation (A := A) H₀)}
    (hP : ∀ X, P.prim (P.diag X) = 0) (hB : P.HasBounds q ℓ) {V : E}
    (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃! S : A, (P.prim (MulOpposite.op S • H₀ - S • H₀) = S ∧ ‖S‖ ≤ 1 / (2 * (1 + q))) ∧
      ∃ K ∈ Set.range P.diag,
        NormedSpace.exp S • (H₀ + V) = MulOpposite.op (NormedSpace.exp S) • (H₀ + K) := by
  refine (existsUnique_congr fun S ↦ ?_).mp
    (existsUnique_bimodule hP (isClosedDerivation_bimoduleDerivation H₀) hB hV)
  simp only [mem_graph_bimoduleDerivation_iff]
  simp only [mem_graph_bimoduleDerivation, exists_eq_left']

end BlockSplitting

end Inner

end ManyBody
