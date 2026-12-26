/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.InsertedTrace
import LGTLean.Examples.Z2Square.LocalOrder

/-!
# The toric code in two fields: local operators between the four low states

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` as in
`LGTLean/Examples/Z2Square/LocalOrder.lean`, on the space of all states of the links of the `L × L`
torus. The operators are the linear combinations of the products `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`
(`LGT.Z2.localProduct`), `G, F` sets of links in a square of side `r` (`LGT.Z2.squareOperator`).
These are all operators on the links of the square, since the products are a basis of the matrices;
this remark is not proved here.

* `LGT.Z2.HasCellCovariance`: in the classical model with small time steps the covariance of the
  insertions of such a product at two times at the distance `L` is exponentially small. This is a
  hypothesis of the next statement.
* `LGT.Z2.exists_element_local_le`: then the matrix of the product between the four low states is a
  multiple of the identity up to `C e^{-c L}`, uniformly in the fields `κ ∈ [0, κ₀]`, `h ∈ [0, h₀]`
  and in the place of the square.
* `LGT.Z2.exists_lowStates_local_of_covariance`: the same for all linear combinations and for both
  signs of `h`.
-/

open Finset Matrix Filter
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising ManyBody LGT.CubicCells LGT.SpinClusters

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-! ### The operators -/

variable (L) in
/-- The operator `X_e`: the flip of the link `e`. -/
def linkX (e : (ZMod L × ZMod L) × Bool) : Module.End ℂ 𝓗 :=
  (latticeSystem (squareTorus L)).linkEmb e flip

/-- **The product** `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`. -/
def localProduct (G F : Finset ((ZMod L × ZMod L) × Bool)) : Module.End ℂ 𝓗 :=
  (G.toList.map (linkZ L)).prod * (F.toList.map (linkX L)).prod

theorem linkFun_linkZ_prod (l : List ((ZMod L × ZMod L) × Bool)) (φ : 𝓗) (g : 𝒞) :
    linkFun ((l.map (linkZ L)).prod φ) g =
      (l.map fun e ↦ ((g e : ℤ) : ℂ)).prod * linkFun φ g := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, linkFun_linkZ, ih, List.map_cons,
      List.prod_cons, mul_assoc]

theorem linkFun_linkX_prod (l : List ((ZMod L × ZMod L) × Bool)) (φ : 𝓗) (g : 𝒞) :
    linkFun ((l.map (linkX L)).prod φ) g =
      linkFun φ (g * (l.map fun e ↦ Pi.mulSingle e (-1)).prod) := by
  induction l generalizing g with
  | nil => simp
  | cons e l ih =>
    have h1 : (ProductVacuum.flipSign {e} : 𝒞) = Pi.mulSingle e (-1) := funext fun e' ↦ by
      by_cases h : e' = e
      · subst h
        simp [ProductVacuum.flipSign]
      · simp [ProductVacuum.flipSign, h]
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, linkX, linkFun_flip, ih, List.map_cons,
      List.prod_cons, h1, mul_assoc]

theorem prod_mulSingle_eq_flipOn (F : Finset ((ZMod L × ZMod L) × Bool)) :
    ∏ e ∈ F, (Pi.mulSingle e (-1) : 𝒞) = flipOn F := funext fun e' ↦ by
  rw [Finset.prod_apply, flipOn]
  by_cases h : e' ∈ F
  · rw [ite_eq_left h, prod_eq_single e' (fun e _ he ↦ Pi.mulSingle_eq_of_ne he.symm _)
      fun h' ↦ (h' h).elim, Pi.mulSingle_eq_same]
  · rw [ite_eq_right h]
    exact prod_eq_one fun e he ↦ Pi.mulSingle_eq_of_ne (fun h' ↦ h (by rwa [h'])) _

theorem linkFun_localProduct (G F : Finset ((ZMod L × ZMod L) × Bool)) (φ : 𝓗) (g : 𝒞) :
    linkFun (localProduct G F φ) g = (signProduct G g : ℂ) * linkFun φ (g * flipOn F) := by
  rw [localProduct, mul_apply_eq_comp, linkFun_linkZ_prod, linkFun_linkX_prod, prod_map_toList,
    prod_map_toList, prod_mulSingle_eq_flipOn, signProduct]
  push_cast
  rfl

theorem stateInner_localProduct_eigenstates {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i)
    (G F : Finset ((ZMod L × ZMod L) × Bool)) (i j : 𝒞) :
    stateInner L (Ψ i) (localProduct G F (Ψ j)) =
      ((isHermitian_fieldMatrix κ b J h).element (localMatrix G F) i j : ℂ) := by
  rw [stateInner_eq_sum, IsHermitian.element]
  push_cast
  refine sum_congr rfl fun g _ ↦ ?_
  have h1 : (localMatrix G F *ᵥ (isHermitian_fieldMatrix (L := L) κ b J h).eigenfunction j) g =
      signProduct G g * (isHermitian_fieldMatrix (L := L) κ b J h).eigenfunction j
        (g * flipOn F) := by
    rw [localMatrix, ← mulVec_mulVec, mulVec_diagonal, mulVec, dotProduct,
      sum_eq_single (g * flipOn F) (fun g' _ hg' ↦ by
        rw [flipMatrix_apply, ite_eq_right hg', zero_mul]) fun h' ↦ (h' (mem_univ _)).elim,
      flipMatrix_apply, ite_eq_left rfl, one_mul]
  rw [linkFun_localProduct, hΨ, hΨ, IsHermitian.complexEigenfunction,
    IsHermitian.complexEigenfunction, ← starRingEnd_apply, Complex.conj_ofReal, h1]
  push_cast
  rfl

/-! ### The variance for all fields -/

/-- The links in the square with the corner `v` and the side `r`. -/
def InSquare (v : ZMod L × ZMod L) (r : ℕ) (e : (ZMod L × ZMod L) × Bool) : Prop :=
  ∃ i j : ℕ, i < r ∧ j < r ∧ e.1 = (v.1 + i, v.2 + j)

/-- **The covariance of local insertions at two times is small**, for infinitely many time steps
and all `0 < κ ≤ κ₀`, `0 < h ≤ h₀` with the same constants. This is a hypothesis of the theorems
below. -/
def HasCellCovariance (κ₀ b J h₀ : ℝ) : Prop :=
  ∀ r : ℕ, ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ κ ∈ Set.Ioc 0 κ₀, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ s ∈ Set.Ioc 0 h₀, ∃ᶠ m : ℕ in atTop, ∀ (v : ZMod L × ZMod L)
      (G F : Finset ((ZMod L × ZMod L) × Bool)), (∀ e ∈ G ∪ F, InSquare v r e) →
      ∀ (n : ℕ) (hn : n + 1 = 2 * (L * (m + 1))) (_ : 0 < L * (m + 1)),
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
          (fun O ↦ localInsertion (gridCoupling L n κ b J s m) G F 0 0 O *
            localInsertion (gridCoupling L n κ b J s m) G F ⟨L * (m + 1), by omega⟩
              ⟨L * (m + 1) - 1, by omega⟩ O) -
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
            (localInsertion (gridCoupling L n κ b J s m) G F 0 0) *
          SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (gridCoupling L n κ b J s m))
            (localInsertion (gridCoupling L n κ b J s m) G F ⟨L * (m + 1), by omega⟩
              ⟨L * (m + 1) - 1, by omega⟩) ≤ C * Real.exp (-(c * L))

/-- The mean of a matrix in the state of the field `s` at the time `2 u`. -/
def twoTimeMean (κ b J u s : ℝ) (O : Matrix 𝒞 𝒞 ℝ) : ℝ :=
  (O * (NormedSpace.exp (u • fieldMatrix L κ b J s) *
      NormedSpace.exp (u • fieldMatrix L κ b J s))).trace /
    (NormedSpace.exp (u • fieldMatrix L κ b J s) *
      NormedSpace.exp (u • fieldMatrix L κ b J s)).trace

/-- The variance of a matrix at two times in the state of the field `s`. -/
def twoTimeVariance (κ b J u s : ℝ) (O : Matrix 𝒞 𝒞 ℝ) : ℝ :=
  (O * NormedSpace.exp (u • fieldMatrix L κ b J s) * Oᵀ *
      NormedSpace.exp (u • fieldMatrix L κ b J s)).trace /
    (NormedSpace.exp (u • fieldMatrix L κ b J s) *
      NormedSpace.exp (u • fieldMatrix L κ b J s)).trace -
  twoTimeMean κ b J u s O ^ 2

theorem continuous_twoTimeVariance_comp {b J u : ℝ} {κ s : ℝ → ℝ} (hκ : Continuous κ)
    (hs : Continuous s) (O : Matrix 𝒞 𝒞 ℝ) :
    Continuous fun t ↦ twoTimeVariance (κ t) b J u (s t) O := by
  have h1 : Continuous fun t : ℝ ↦ NormedSpace.exp (u • fieldMatrix L (κ t) b J (s t)) := by
    have h0 : Continuous fun t : ℝ ↦ configMatrix (L := L) (κ t) b := by
      refine continuous_matrix fun g g' ↦ ?_
      simp only [configMatrix, of_apply]
      refine .add (continuous_finsetSum _ fun e _ ↦ ?_) ?_ <;> split_ifs <;> fun_prop
    refine (NormedSpace.exp_continuous (𝔸 := Matrix 𝒞 𝒞 ℝ)).comp ?_
    unfold fieldMatrix chargedMatrix
    fun_prop
  have h2 : ∀ t, (NormedSpace.exp (u • fieldMatrix L (κ t) b J (s t)) *
      NormedSpace.exp (u • fieldMatrix L (κ t) b J (s t))).trace ≠ 0 := fun t ↦ by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    exact ((isHermitian_fieldMatrix (κ t) b J (s t)).smul
      (IsSelfAdjoint.all (u + u))).trace_exp_pos.ne'
  have h3 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ M.trace := continuous_id.matrix_trace
  unfold twoTimeVariance twoTimeMean
  exact ((h3.comp (((continuous_const.mul h1).mul continuous_const).mul h1)).div
    (h3.comp (h1.mul h1)) h2).sub
      (((h3.comp (continuous_const.mul (h1.mul h1))).div (h3.comp (h1.mul h1)) h2).pow 2)

/-- A bound for a continuous function on `(0, a]` holds at `0`. -/
theorem le_on_Icc {f : ℝ → ℝ} {a B : ℝ} (ha : 0 < a) (hf : Continuous f)
    (H : ∀ x ∈ Set.Ioc 0 a, f x ≤ B) : ∀ x ∈ Set.Icc 0 a, f x ≤ B := fun x hx ↦ by
  have h1 : closure (Set.Ioc 0 a) ⊆ {x | f x ≤ B} :=
    closure_minimal H (isClosed_le hf continuous_const)
  rw [closure_Ioc ha.ne] at h1
  exact h1 hx

/-- **The variance of a local operator at two times is small**, for all fields `κ ∈ [0, κ₀]` and
`h ∈ [0, h₀]`. The values `κ = 0` and `h = 0` are limits. -/
theorem twoTimeVariance_le {κ₀ b J h₀ : ℝ} (hκ₀ : 0 < κ₀) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh₀ : 0 < h₀)
    (H : HasCellCovariance κ₀ b J h₀) (r : ℕ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 h₀, ∀ (v : ZMod L × ZMod L)
        (G F : Finset ((ZMod L × ZMod L) × Bool)), (∀ e ∈ G ∪ F, InSquare v r e) →
          twoTimeVariance κ b J L s (localMatrix G F) ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨C, c, hC, hc, L₀, H⟩ := H r
  refine ⟨C, c, hC, hc, max 2 L₀, fun L _ hL κ hκ s hs v G F hGF ↦ ?_⟩
  obtain ⟨hL2, hL0⟩ := max_le_iff.1 hL
  have key : ∀ κ ∈ Set.Ioc 0 κ₀, ∀ s ∈ Set.Ioc 0 h₀,
      twoTimeVariance κ b J L s (localMatrix G F) ≤ C * Real.exp (-(c * L)) := fun κ hκ s hs ↦
    variance_le (by omega) hκ.1 hb hJ hs.1 G F (T := L) (by omega)
      ((H κ hκ L hL0 s hs).mono fun m hm n hn hN ↦ hm v G F hGF n hn hN)
  have hc1 : ∀ κ : ℝ, Continuous fun s ↦ twoTimeVariance κ b J L s (localMatrix G F) := fun κ ↦
    continuous_twoTimeVariance_comp (κ := fun _ ↦ κ) (s := fun s ↦ s) continuous_const
      continuous_id' _
  have hc2 : Continuous fun κ ↦ twoTimeVariance κ b J L s (localMatrix G F) :=
    continuous_twoTimeVariance_comp (κ := fun κ ↦ κ) (s := fun _ ↦ s) continuous_id'
      continuous_const _
  exact le_on_Icc hκ₀ hc2 (fun κ hκ ↦ le_on_Icc hh₀ (hc1 κ) (key κ hκ) s hs) κ hκ

/-- **The matrix elements of a local operator between the four levels**, for the matrix of the
Hamiltonian. -/
theorem exists_element_local_le {κ₀ b J h₀ : ℝ} (hκ₀ : 0 < κ₀) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh₀ : 0 < h₀) (H : HasCellCovariance κ₀ b J h₀) (r : ℕ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ ∈ Set.Icc 0 κ₀, ∀ h ∈ Set.Icc 0 h₀, ∀ Λ : ℝ,
        ∑ i, Real.exp
        (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i - Λ) ^ 2 ≤ 5 →
      ∀ (v : ZMod L × ZMod L) (G F : Finset ((ZMod L × ZMod L) × Bool)),
        (∀ e ∈ G ∪ F, InSquare v r e) → ∀ i j,
        1 / 2 ≤ Real.exp (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i - Λ) →
        1 / 2 ≤ Real.exp (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues j - Λ) →
          |(isHermitian_fieldMatrix (L := L) κ b J h).element (localMatrix G F) i j -
            if i = j then twoTimeMean κ b J L h (localMatrix G F) else 0| ≤
              C * Real.exp (-(c * L)) := by
  obtain ⟨C, c, hC, hc, L₀, H⟩ := twoTimeVariance_le hκ₀ hb hJ hh₀ H r
  refine ⟨Real.sqrt (20 * C), c / 2, Real.sqrt_nonneg _, by linarith, L₀,
    fun L _ hL κ hκ h hh Λ hΛ v G F hGF i j hi hj ↦ ?_⟩
  have h1 := (isHermitian_fieldMatrix (L := L) κ b J h).sq_element_le (localMatrix G F) (u := L)
    (Λ := Λ) (a := 1 / 2) (K := 5) (v := C * Real.exp (-(c * L))) (by norm_num) (by positivity) hΛ
      (H L hL κ hκ h hh v G F hGF) hi hj
  refine abs_le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
    show ((2 : ℕ) : ℝ) * -(c / 2 * L) = -(c * L) by push_cast; ring]
  ring

/-! ### Both signs of the field, and linear combinations -/

theorem localProduct_flipLinks (G F : Finset ((ZMod L × ZMod L) × Bool)) (φ : 𝓗) :
    localProduct G F (flipLinks φ) = (-1 : ℂ) ^ G.card • flipLinks (localProduct G F φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h1 : (signProduct G (-g) : ℂ) = (-1) ^ G.card * signProduct G g := by
    rw [signProduct, signProduct, ← prod_const]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    simp [sgnR]
  rw [linkFun_localProduct, linkFun_flipLinks, linkFun_smul, Pi.smul_apply, linkFun_flipLinks,
    linkFun_localProduct, h1, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg,
    one_mul, one_pow, one_mul, neg_mul]

theorem IsNearlyScalar.flip_localProduct {ψ : Fin 4 → 𝓗}
    {G F : Finset ((ZMod L × ZMod L) × Bool)} {ε : ℝ}
    (H : IsNearlyScalar ψ (localProduct G F) ε) :
    IsNearlyScalar (fun i ↦ flipLinks (ψ i)) (localProduct G F) ε := by
  obtain ⟨z, H⟩ := H
  refine ⟨(-1) ^ G.card * z, fun i j ↦ ?_⟩
  rw [localProduct_flipLinks, map_smul, stateInner_flipLinks, smul_eq_mul]
  refine (le_of_eq ?_).trans (H i j)
  rw [show ((-1 : ℂ) ^ G.card * stateInner L (ψ i) (localProduct G F (ψ j)) -
      if i = j then (-1) ^ G.card * z else 0) =
        (-1) ^ G.card * (stateInner L (ψ i) (localProduct G F (ψ j)) - if i = j then z else 0) by
    split_ifs <;> ring, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- **Linear combinations** of nearly scalar operators. -/
theorem IsNearlyScalar.sum {ψ : Fin 4 → 𝓗} {ι : Type*} (S : Finset ι) (x : ι → ℂ)
    {O : ι → Module.End ℂ 𝓗} {ε : ℝ} (H : ∀ a ∈ S, IsNearlyScalar ψ (O a) ε) :
    IsNearlyScalar ψ (∑ a ∈ S, x a • O a) ((∑ a ∈ S, ‖x a‖) * ε) := by
  classical
  choose! z hz using H
  refine ⟨∑ a ∈ S, x a * z a, fun i j ↦ ?_⟩
  have h1 : stateInner L (ψ i) ((∑ a ∈ S, x a • O a) (ψ j)) -
      (if i = j then ∑ a ∈ S, x a * z a else 0) =
        ∑ a ∈ S, x a * (stateInner L (ψ i) (O a (ψ j)) - if i = j then z a else 0) := by
    rw [LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_sub, sum_sub_distrib]
    congr 1
    split_ifs <;> simp
  rw [h1, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hz a ha i j) (norm_nonneg _)

/-- The linear combinations of the products of `Z_e` and `X_e` in the square with the corner `v` and
the side `r`, with coefficients `x`. -/
def squareOperator (v : ZMod L × ZMod L) (r : ℕ)
    (x : Finset ((ZMod L × ZMod L) × Bool) × Finset ((ZMod L × ZMod L) × Bool) → ℂ) :
    Module.End ℂ 𝓗 := by
  classical
  exact ∑ a with ∀ e ∈ a.1 ∪ a.2, InSquare v r e, x a • localProduct a.1 a.2

/-- **The four low states and the values of the products**, for fields in `[0, h₀]`: the matrix of a
product on a square of side `r` between the states is `LGT.Z2.twoTimeMean` times the identity, up to
`C_r e^{-c_r L}`. -/
theorem exists_lowStates_twoTimeMean {a β J h₁ : ℝ} (ha : 0 < a) (hβ : β < 0) (hJ : 0 < J)
    (hh₁ : 0 < h₁) (hcrit : HasFiniteCriterion a β) (hcov : HasCellCovariance a (-(2 * β)) J h₁) :
    ∃ h₀ > 0, h₀ ≤ h₁ ∧ ∃ c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ),
      (∀ r, 0 ≤ C' r) ∧ (∀ r, 0 < c' r) ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h ∈ Set.Icc 0 h₀,
        ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
          IsLowStates L a (-(2 * β)) J h 1 c g ψ ∧ ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L)
            (G F : Finset ((ZMod L × ZMod L) × Bool)), (∀ e ∈ G ∪ F, InSquare v r e) → ∀ i j,
              ‖stateInner L (ψ i) (localProduct G F (ψ j)) - if i = j then
                (twoTimeMean a (-(2 * β)) J L h (localMatrix G F) : ℂ) else 0‖ ≤
                  C' r * Real.exp (-(c' r * L)) := by
  classical
  obtain ⟨h₂, hh₂, hbox⟩ := exists_hasBoxDecay_of_criterion ha.le hβ hJ hcrit
  have hb : 0 ≤ -(2 * β) := by linarith
  obtain ⟨c₁, g, hc₁, hg, L₁, H₁⟩ := exists_matrixLevels_of_timeStability ha.le hβ hJ hh₂.le hcrit
    (hasTimeStability_of_boxDecay ha.le hb hJ.le hbox)
  choose C' c' hC' hc' L' H₂ using exists_element_local_le ha hb hJ.le hh₁ hcov
  set b := -(2 * β)
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, min_le_left _ _, c₁, g, hc₁, hg, L₁, C', c', L', hC', hc',
    fun L _ hL h hh ↦ ?_⟩
  obtain ⟨Λ, S, hcard, hnear, hfar, hsum⟩ :=
    H₁ L hL h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) a b J h
  let σ : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  refine ⟨fun j ↦ Ψ (σ j), ⟨fun i j ↦ ?_, -Λ / L,
    fun j ↦ -(isHermitian_fieldMatrix (L := L) a b J h).eigenvalues (σ j),
    fun j ↦ ⟨twoFieldHamiltonian_eigenstate hΨ _, ?_⟩,
    fun φ hφ μ hμ ↦ mem_span_or_le hΨ hfar σ hφ hμ⟩, fun r hr v G F hGF i j ↦ ?_⟩
  · rw [stateInner_eigenstates hΨ]
    exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
  · rw [one_mul]
    exact (hnear _ (σ j).property).1
  · have h3 := H₂ r L hr a ⟨ha.le, le_rfl⟩ h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ Λ hsum v G F hGF
      (σ i) (σ j) (hnear _ (σ i).property).2 (hnear _ (σ j).property).2
    rw [stateInner_localProduct_eigenstates hΨ]
    have h4 : (if i = j then
        (twoTimeMean a b J L h (localMatrix G F) : ℂ) else 0) =
        ((if (σ i : (ZMod L × ZMod L) × Bool → ℤˣ) = σ j then
          twoTimeMean a b J L h (localMatrix G F) else 0 : ℝ) : ℂ) := by
      rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
      exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff).symm rfl rfl
    rw [h4, ← Complex.ofReal_sub, Complex.norm_real]
    exact h3

/-- **The four low states and all operators on a square, from the covariance of the cells.** Let the
finite criterion of the pure gauge theory and the estimate in one box `LGT.Z2.HasBoxDecay` hold at
`κ`, for the fields up to `h₂`, and the hypothesis `LGT.Z2.HasCellCovariance` for all values up to
some `κ₀ ≥ κ` and the fields up to `h₁`. Then for all `|h| ≤ min h₁ h₂` and all large `L` there are
four orthonormal low states with a gap above them, and the matrix of every `LGT.Z2.squareOperator`
on a square of side `r` between them is a multiple of the identity up to `C_r e^{-c_r L}` times the
sum of the absolute values of its coefficients. -/
theorem exists_lowStates_local_of_covariance {κ₀ a β J h₁ h₂ : ℝ} (hκ₀ : 0 < κ₀)
    (ha : a ∈ Set.Icc 0 κ₀) (hβ : β < 0) (hJ : 0 < J) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hcrit : HasFiniteCriterion a β) (hbox : HasBoxDecay a (-(2 * β)) J h₂)
    (hcov : HasCellCovariance κ₀ (-(2 * β)) J h₁) :
    ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ),
      (∀ r, 0 < c' r) ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h : ℝ, |h| ≤ min h₁ h₂ →
        ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
          IsLowStates L a (-(2 * β)) J h C c g ψ ∧
          ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L)
            (x : Finset ((ZMod L × ZMod L) × Bool) × Finset ((ZMod L × ZMod L) × Bool) → ℂ),
            IsNearlyScalar ψ (squareOperator v r x)
              ((∑ a, ‖x a‖) * (C' r * Real.exp (-(c' r * L)))) := by
  classical
  have hb : 0 ≤ -(2 * β) := by linarith
  obtain ⟨c₁, g, hc₁, hg, L₁, H₁⟩ := exists_matrixLevels_of_timeStability ha.1 hβ hJ hh₂.le hcrit
    (hasTimeStability_of_boxDecay ha.1 hb hJ.le hbox)
  choose C' c' hC' hc' L' H₂ using exists_element_local_le hκ₀ hb hJ.le hh₁ hcov
  set b := -(2 * β)
  set h₀ := min h₁ h₂ with hh₀
  -- the states for `h ≥ 0`
  have key : ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ h ∈ Set.Icc 0 h₀,
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L a b J h 1 c₁ g ψ ∧ ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L)
          (G F : Finset ((ZMod L × ZMod L) × Bool)), (∀ e ∈ G ∪ F, InSquare v r e) →
            IsNearlyScalar ψ (localProduct G F) (C' r * Real.exp (-(c' r * L))) :=
    fun L _ hL h hh ↦ by
      obtain ⟨Λ, S, hcard, hnear, hfar, hsum⟩ :=
        H₁ L hL h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
      obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) a b J h
      let σ : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
      refine ⟨fun j ↦ Ψ (σ j), ⟨fun i j ↦ ?_, -Λ / L,
        fun j ↦ -(isHermitian_fieldMatrix (L := L) a b J h).eigenvalues (σ j),
        fun j ↦ ⟨twoFieldHamiltonian_eigenstate hΨ _, ?_⟩,
        fun φ hφ μ hμ ↦ mem_span_or_le hΨ hfar σ hφ hμ⟩, fun r hr v G F hGF ↦ ?_⟩
      · rw [stateInner_eigenstates hΨ]
        exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
      · rw [one_mul]
        exact (hnear _ (σ j).property).1
      · refine ⟨twoTimeMean a b J L h (localMatrix G F), fun i j ↦ ?_⟩
        have h3 := H₂ r L hr a ha h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ Λ hsum v G F hGF
          (σ i) (σ j) (hnear _ (σ i).property).2 (hnear _ (σ j).property).2
        rw [stateInner_localProduct_eigenstates hΨ]
        have h4 : (if i = j then (twoTimeMean a b J L h (localMatrix G F) : ℂ) else 0) =
            ((if (σ i : (ZMod L × ZMod L) × Bool → ℤˣ) = σ j then
              twoTimeMean a b J L h (localMatrix G F) else 0 : ℝ) : ℂ) := by
          rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
          exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff).symm rfl rfl
        rw [h4, ← Complex.ofReal_sub, Complex.norm_real]
        exact h3
  -- linear combinations
  have hlin : ∀ (L : ℕ) [NeZero L]
      (ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)),
      (∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L)
        (G F : Finset ((ZMod L × ZMod L) × Bool)), (∀ e ∈ G ∪ F, InSquare v r e) →
          IsNearlyScalar ψ (localProduct G F) (C' r * Real.exp (-(c' r * L)))) →
      ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L)
        (x : Finset ((ZMod L × ZMod L) × Bool) × Finset ((ZMod L × ZMod L) × Bool) → ℂ),
        IsNearlyScalar ψ (squareOperator v r x)
          ((∑ a, ‖x a‖) * (C' r * Real.exp (-(c' r * L)))) := fun L _ ψ h2 r hr v x ↦ by
    have h3 := IsNearlyScalar.sum (univ.filter fun a :
      Finset ((ZMod L × ZMod L) × Bool) × Finset ((ZMod L × ZMod L) × Bool) ↦
        ∀ e ∈ a.1 ∪ a.2, InSquare v r e) x (O := fun a ↦ localProduct a.1 a.2)
          fun a ha ↦ h2 r hr v a.1 a.2 (mem_filter.1 ha).2
    have h4 := h3.mono (mul_le_mul_of_nonneg_right
      (sum_le_univ_sum_of_nonneg fun a ↦ norm_nonneg (x a))
        (mul_nonneg (hC' r) (Real.exp_pos (-(c' r * L))).le))
    rw [squareOperator]
    convert h4
  refine ⟨1, c₁, g, hc₁, hg, L₁, C', c', L', hc', fun L _ hL h hh ↦ ?_⟩
  rcases le_total 0 h with h0 | h0
  · obtain ⟨ψ, h2, h3⟩ := key L hL h ⟨h0, (le_abs_self h).trans hh⟩
    exact ⟨ψ, h2, hlin L ψ h3⟩
  · obtain ⟨ψ, h2, h3⟩ := key L hL (-h) ⟨neg_nonneg.2 h0, (neg_le_abs h).trans hh⟩
    refine ⟨fun i ↦ flipLinks (ψ i), ?_, hlin L _ fun r hr v G F hGF ↦
      (h3 r hr v G F hGF).flip_localProduct⟩
    have h4 := h2.flip
    rwa [neg_neg] at h4

end LGT.Z2

end
