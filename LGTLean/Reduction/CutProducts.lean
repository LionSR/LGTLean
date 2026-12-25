/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteAction
import LGTLean.Net.SiteProducts
import LGTLean.Reduction.BoxCompression
import LGTLean.Reduction.ProductVacuum.CutExcitationNorm

/-!
# Products of operators of single sites in the trace norm across a cut

Let `A` be a set of sites, every site with any number of states. Between finitely many states of the
sites, two kinds of terms are bounded in the norm `Σ_I ‖P_I f‖_1` of
`LGTLean/Reduction/ProductVacuum/CutExcitationNorm.lean`, whatever the number of states.

* **Sums of products with strings.** A product of contractions on single sites is `a b` with a
  contraction `a` on `A` and a contraction `b` on the complement. It may contain operators that are
  diagonal in the states of the sites, such as the Jordan–Wigner strings of fermions, at any number
  of sites; let the other factors be at the sites of `S`
  (`LGT.ProductVacuum.IsCutContraction`). A sum of `M` such products has norm at most `2^{k/2} M`
  with `k` the number of sites of `S` (`LGT.ProductVacuum.excNorm_cut_sum_le`).
* **The trace of a product of four matrices.** For four `N × N` matrices of operators at four
  different sites, with `Σ_i ‖C_{ij} f‖² ≤ ‖f‖²`, the trace of the product has norm at most
  `2^{4/2} N²` if the sites lie on both sides of the cut
  (`LGT.ProductVacuum.IsCycleFamily.excNorm_cut_le`), while the count of the products gives `N⁴`.
  If a site is missing from the cycle, the sum over the four indices of the squares of the norms of
  the products of the others, applied to `f`, is at most `N^{4-m} ‖f‖²` for `m` sites
  (`LGT.ProductVacuum.sum_norm_sq_cycle_le`), and `√(N^{4-m} N^m) = N²`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Products of matrix elements along a cycle -/

section Cycle

variable {n : Type*} [Fintype n] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [NormedSpace ℂ 𝓗]

/-- A matrix of operators whose columns are bounded by `c`: `Σ_i ‖C_{ij} f‖² ≤ c ‖f‖²`. -/
def HasColumnBound (C : n → n → 𝓗 →L[ℂ] 𝓗) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ j f, ∑ i, ‖C i j f‖ ^ 2 ≤ c * ‖f‖ ^ 2

theorem hasColumnBound_one : HasColumnBound (fun _ _ : n ↦ (1 : 𝓗 →L[ℂ] 𝓗)) (Fintype.card n) :=
  ⟨by positivity, fun _ f ↦ by simp⟩

/-- Three matrices along an open path. -/
theorem sum_norm_sq_path_le {C₀ C₁ C₂ : n → n → 𝓗 →L[ℂ] 𝓗} {c₀ c₁ c₂ : ℝ}
    (h₀ : HasColumnBound C₀ c₀) (h₁ : HasColumnBound C₁ c₁) (h₂ : HasColumnBound C₂ c₂) (f : 𝓗) :
    ∑ q : n × n × n × n, ‖C₀ q.2.2.2 q.2.2.1 (C₁ q.2.2.1 q.2.1 (C₂ q.2.1 q.1 f))‖ ^ 2 ≤
      c₀ * c₁ * c₂ * Fintype.card n * ‖f‖ ^ 2 := by
  simp only [Fintype.sum_prod_type]
  have h : ∀ l, ∑ k, ∑ j, ∑ i, ‖C₀ i j (C₁ j k (C₂ k l f))‖ ^ 2 ≤ c₀ * c₁ * c₂ * ‖f‖ ^ 2 := by
    intro l
    calc _ ≤ ∑ k, ∑ j, c₀ * ‖C₁ j k (C₂ k l f)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ h₀.2 j _
      _ ≤ ∑ k, c₀ * (c₁ * ‖C₂ k l f‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h₁.2 k _) h₀.1
      _ ≤ c₀ * (c₁ * (c₂ * ‖f‖ ^ 2)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂.2 l f) h₁.1) h₀.1
      _ = _ := by ring
  refine (Finset.sum_le_sum fun l _ ↦ h l).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Four matrices along a cycle, of which one is trivial.** If one of the four matrices has all
its entries equal to `1`, the sum over the four indices of the squares of the norms is bounded by
the product of the column bounds, `N` for the trivial one. -/
theorem sum_norm_sq_cycle_le {C : Fin 4 → n → n → 𝓗 →L[ℂ] 𝓗} {c : Fin 4 → ℝ}
    (h : ∀ a, HasColumnBound (C a) (c a))
    (hcomm : ∀ a b, a ≠ b → ∀ i j i' j', Commute (C a i j) (C b i' j')) {a : Fin 4}
    (ha : ∀ i j, C a i j = 1) (hc : c a = Fintype.card n) (f : 𝓗) :
    ∑ q : n × n × n × n, ‖(C 0 q.1 q.2.1 * C 1 q.2.1 q.2.2.1 * C 2 q.2.2.1 q.2.2.2 *
      C 3 q.2.2.2 q.1) f‖ ^ 2 ≤ (∏ a, c a) * ‖f‖ ^ 2 := by
  have hp : ∏ a, c a = c 0 * c 1 * c 2 * c 3 := by simp [Fin.prod_univ_four]
  rw [hp]
  -- the order of the four indices along the open path
  let e₀ : n × n × n × n ≃ n × n × n × n :=
    ⟨fun q ↦ (q.1, q.2.2.2, q.2.2.1, q.2.1), fun q ↦ (q.1, q.2.2.2, q.2.2.1, q.2.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₁ : n × n × n × n ≃ n × n × n × n :=
    ⟨fun q ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1), fun q ↦ (q.2.1, q.1, q.2.2.2, q.2.2.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : n × n × n × n ≃ n × n × n × n :=
    ⟨fun q ↦ (q.2.2.1, q.2.1, q.1, q.2.2.2), fun q ↦ (q.2.2.1, q.2.1, q.1, q.2.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₃ : n × n × n × n ≃ n × n × n × n :=
    ⟨fun q ↦ (q.2.2.2, q.2.2.1, q.2.1, q.1), fun q ↦ (q.2.2.2, q.2.2.1, q.2.1, q.1),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  fin_cases a
  · simp only [Fin.zero_eta] at ha hc
    have h1 := sum_norm_sq_path_le (h 1) (h 2) (h 3) f
    rw [← e₀.sum_comp] at h1
    refine (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)).trans
      (h1.trans (le_of_eq (by rw [hc]; ring)))
    rw [ha, one_mul]
    rfl
  · simp only [Fin.mk_one] at ha hc
    have h1 := sum_norm_sq_path_le (h 2) (h 3) (h 0) f
    rw [← e₁.sum_comp] at h1
    refine (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)).trans
      (h1.trans (le_of_eq (by rw [hc]; ring)))
    rw [ha, mul_one, (hcomm 0 2 (by decide) _ _ _ _).eq, mul_assoc,
      (hcomm 0 3 (by decide) _ _ _ _).eq]
    rfl
  · simp only [Fin.reduceFinMk] at ha hc
    have h1 := sum_norm_sq_path_le (h 3) (h 0) (h 1) f
    rw [← e₂.sum_comp] at h1
    refine (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)).trans
      (h1.trans (le_of_eq (by rw [hc]; ring)))
    rw [ha, mul_one, ((hcomm 0 3 (by decide) _ _ _ _).mul_left (hcomm 1 3 (by decide) _ _ _ _)).eq]
    rfl
  · simp only [Fin.reduceFinMk] at ha hc
    have h1 := sum_norm_sq_path_le (h 0) (h 1) (h 2) f
    rw [← e₃.sum_comp] at h1
    refine (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)).trans
      (h1.trans (le_of_eq (by rw [hc])))
    rw [ha, mul_one]
    rfl

end Cycle

/-! ### The matrix of a product across a cut -/

section Compress

variable {E κ : Type*} [Fintype E] [DecidableEq E] (o : κ)

/-- The configurations of the sites that satisfy `P`, with the state `o` at the other sites. -/
def sideStates (s : Finset κ) (P : E → Prop) [DecidablePred P] :
    Config (fun _ : {e // P e} ↦ s) ↪ (E → κ) :=
  ⟨fun x e ↦ if h : P e then (x ⟨e, h⟩ : κ) else o, fun x y h ↦ funext fun e ↦ Subtype.ext (by
    have := congrFun h e
    simpa [e.property] using this)⟩

omit [Fintype E] [DecidableEq E] in
theorem sideStates_of_pos {s : Finset κ} {P : E → Prop} [DecidablePred P]
    (x : Config (fun _ : {e // P e} ↦ s)) {e : E} (h : P e) :
    sideStates o s P x e = (x ⟨e, h⟩ : κ) := dite_eq_left h

omit [Fintype E] [DecidableEq E] in
theorem sideStates_of_neg {s : Finset κ} {P : E → Prop} [DecidablePred P]
    (x : Config (fun _ : {e // P e} ↦ s)) {e : E} (h : ¬ P e) :
    sideStates o s P x e = o := dite_eq_right h

/-- The matrix of an operator between finitely many states is bounded by the operator. -/
theorem norm_compressMatrix_mulVec_le {A B : Type*} [Fintype A] (j : A ↪ B)
    (O : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) (g : A → ℂ) :
    ‖WithLp.toLp 2 (compressMatrix j O *ᵥ g)‖ ≤ ‖O (finiteL2 j g)‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.norm_sq_eq, ← FluxTail.tsum_norm_sq]
  have h2 : ∀ x, ‖(compressMatrix j O *ᵥ g) x‖ ^ 2 = ‖O (finiteL2 j g) (j x)‖ ^ 2 := fun x ↦ by
    rw [apply_finiteL2]
  change ∑ x, ‖(compressMatrix j O *ᵥ g) x‖ ^ 2 ≤ _
  rw [Finset.sum_congr rfl fun x _ ↦ h2 x,
    ← Finset.sum_map Finset.univ j fun k ↦ ‖O (finiteL2 j g) k‖ ^ 2]
  exact (FluxTail.summable_norm_sq _).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

theorem compressMatrix_add_smul {A B : Type*} (j : A ↪ B) (z w : ℂ)
    (O O' : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)) : compressMatrix j (z • O + w • O') =
      z • compressMatrix j O + w • compressMatrix j O' := by
  ext x y
  rfl

/-- **The matrix of a product of an operator on `A` and an operator on the complement.** -/
theorem compressMatrix_mul_of_mem {A : Finset E} {O O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (hO : O ∈ (configNet E κ).region A) (hO' : O' ∈ (configNet E κ).region Aᶜ) (s : Finset κ)
    (x y : Config fun _ : E ↦ s) : compressMatrix (boxConfig fun _ : E ↦ s) (O * O') x y =
      compressMatrix (sideStates o s (· ∈ A)) O (fun e ↦ x e) (fun e ↦ y e) *
        compressMatrix (sideStates o s (· ∉ A)) O' (fun e ↦ x e) (fun e ↦ y e) := by
  rw [compressMatrix_apply, configNet_mul_apply disjoint_compl_right hO hO', compressMatrix_apply,
    compressMatrix_apply]
  congr 1
  · refine (mem_configNet_region_iff.1 hO).2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_)
      (fun e he ↦ ?_) fun e he ↦ ?_
    · rw [sideStates_of_pos o _ he]; rfl
    · rw [sideStates_of_pos o _ he, Finset.piecewise_eq_of_mem _ _ _ he]; rfl
    · rw [Finset.piecewise_eq_of_notMem _ _ _ he]
    · rw [sideStates_of_neg o _ he, sideStates_of_neg o _ he]
  · refine (mem_configNet_region_iff.1 hO').2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_)
      (fun e he ↦ ?_) fun e he ↦ ?_
    · have h := Finset.mem_compl.1 he
      rw [sideStates_of_pos (P := (· ∉ A)) o _ h, Finset.piecewise_eq_of_notMem _ _ _ h]; rfl
    · have h := Finset.mem_compl.1 he
      rw [sideStates_of_pos (P := (· ∉ A)) o _ h]; rfl
    · have h : e ∈ A := by simpa using he
      rw [Finset.piecewise_eq_of_mem _ _ _ h]
    · have h : ¬ e ∉ A := by simpa using he
      rw [sideStates_of_neg (P := (· ∉ A)) o _ h, sideStates_of_neg (P := (· ∉ A)) o _ h]

/-- The matrix of a sum of such products. -/
theorem compressMatrix_sum_mul_of_mem {I : Type*} [Fintype I] {A : Finset E}
    {O O' : I → ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (s : Finset κ)
    (hO : ∀ q, O q ∈ (configNet E κ).region A) (hO' : ∀ q, O' q ∈ (configNet E κ).region Aᶜ)
    (x y : Config fun _ : E ↦ s) : compressMatrix (boxConfig fun _ : E ↦ s) (∑ q, O q * O' q) x y =
      ∑ q, compressMatrix (sideStates o s (· ∈ A)) (O q) (fun e ↦ x e) (fun e ↦ y e) *
        compressMatrix (sideStates o s (· ∉ A)) (O' q) (fun e ↦ x e) fun e ↦ y e := by
  have h2 : compressMatrix (boxConfig fun _ : E ↦ s) (∑ q, O q * O' q) x y =
      ∑ q, compressMatrix (boxConfig fun _ : E ↦ s) (O q * O' q) x y := by
    simp only [compressMatrix_apply, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [h2]
  exact Finset.sum_congr rfl fun q _ ↦ compressMatrix_mul_of_mem o (hO q) (hO' q) s x y

/-- `LGT.ProductVacuum.excNorm_cut_mulVec_le` for sites with the same finite set of states. -/
theorem excNorm_cut_of_products [DecidableEq κ] {s : Finset κ}
    {o' : Config fun _ : E ↦ s} {A : Finset E}
    {W : Matrix (Config fun _ : E ↦ s) (Config fun _ : E ↦ s) ℂ} {I : Type*} [Fintype I]
    {M : I → Matrix (Config fun _ : {e // e ∈ A} ↦ s) (Config fun _ : {e // e ∈ A} ↦ s) ℂ}
    {M' : I → Matrix (Config fun _ : {e // e ∉ A} ↦ s) (Config fun _ : {e // e ∉ A} ↦ s) ℂ}
    (hW : ∀ x y, W x y =
      ∑ q, M q (fun e ↦ x e) (fun e ↦ y e) * M' q (fun e ↦ x e) fun e ↦ y e) {S : Finset E}
    (hM : ∀ q x y, M q x y ≠ 0 → ∀ e : {e // e ∈ A}, e.val ∉ S → x e = y e)
    (hM' : ∀ q x y, M' q x y ≠ 0 → ∀ e : {e // e ∉ A}, e.val ∉ S → x e = y e) {k : ℕ}
    (hS : S.card ≤ k) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hMα : ∀ g, ∑ q, ‖WithLp.toLp 2 (M q *ᵥ g)‖ ^ 2 ≤ (α * ‖WithLp.toLp 2 g‖) ^ 2)
    (hMβ : ∀ g, ∑ q, ‖WithLp.toLp 2 (M' q *ᵥ g)‖ ^ 2 ≤ (β * ‖WithLp.toLp 2 g‖) ^ 2)
    (f : Config (fun _ : E ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : E ↦ s) A) o' (W *ᵥ f) ≤
      √2 ^ k * (α * β) * excNorm (cutSeminorm (fun _ : E ↦ s) A) o' f :=
  excNorm_cut_mulVec_le hW (fun q x y hxy e he ↦ by rw [hM q x y hxy e he])
    (fun q x y hxy e he ↦ by rw [hM' q x y hxy e he]) hS hα hβ hMα hMβ f

end Compress

/-! ### Four matrices at four sites -/

section CycleFamily

variable {n : Type*} [Fintype n] {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {st : Fin 4 → 𝔼}
  {U : Fin 4 → n → n → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

variable (st U) in
/-- **Four matrices of operators at four different sites**, with `Σ_i ‖U_{ij} f‖² ≤ ‖f‖²`. -/
structure IsCycleFamily : Prop where
  /-- The sites are different. -/
  injective : Function.Injective st
  /-- The entries are operators of the sites. -/
  mem : ∀ a i j, U a i j ∈ (configNet 𝔼 κ).region {st a}
  /-- The columns are contractions. -/
  column : ∀ a, HasColumnBound (U a) 1

variable (st U) in
/-- The entry of the matrix `a` if its site satisfies `P`, and `1` otherwise. -/
def sideOperator (P : 𝔼 → Prop) [DecidablePred P] (a : Fin 4) (i j : n) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  if P (st a) then U a i j else 1

variable (h : IsCycleFamily st U)

include h

theorem IsCycleFamily.sideOperator_mem {P : 𝔼 → Prop} [DecidablePred P] {B : Finset 𝔼}
    (a : Fin 4) (hB : P (st a) → st a ∈ B) (i j : n) :
    sideOperator st U P a i j ∈ (configNet 𝔼 κ).region B := by
  rw [sideOperator]
  split_ifs with hP
  · exact (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 (hB hP)) (h.mem a i j)
  · exact one_mem _

theorem IsCycleFamily.commute_sideOperator (P Q : 𝔼 → Prop) [DecidablePred P] [DecidablePred Q]
    {a a' : Fin 4} (ha : a ≠ a') (i j i' j' : n) :
    Commute (sideOperator st U P a i j) (sideOperator st U Q a' i' j') := by
  rw [sideOperator, sideOperator]
  split_ifs
  · exact (configNet 𝔼 κ).commute_of_disjoint (Finset.disjoint_singleton.2 fun h' ↦
      ha (h.injective h')) (h.mem a i j) (h.mem a' i' j')
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

omit h [Fintype n] [Fintype 𝔼] [DecidableEq 𝔼] in
/-- An entry is the product of its parts on the two sides of a cut. -/
theorem sideOperator_mul (P : 𝔼 → Prop) [DecidablePred P] (a : Fin 4) (i j : n) :
    sideOperator st U P a i j * sideOperator st U (fun e ↦ ¬ P e) a i j = U a i j := by
  rw [sideOperator, sideOperator]
  by_cases h : P (st a) <;> simp [h]

theorem IsCycleFamily.hasColumnBound_sideOperator (P : 𝔼 → Prop) [DecidablePred P] (a : Fin 4) :
    HasColumnBound (sideOperator st U P a) (if P (st a) then 1 else Fintype.card n) := by
  by_cases hP : P (st a)
  · have h1 : sideOperator st U P a = U a := by
      funext i j
      rw [sideOperator, ite_eq_left hP]
    rw [h1, ite_eq_left hP]
    exact h.column a
  · have h1 : sideOperator st U P a = fun _ _ ↦ 1 := by
      funext i j
      rw [sideOperator, ite_eq_right hP]
    rw [h1, ite_eq_right hP]
    exact hasColumnBound_one

omit h in
variable (st U) in
/-- The product of the entries at the sites that satisfy `P`, along the cycle with the indices
`q`. -/
def cycleOperator (P : 𝔼 → Prop) [DecidablePred P] (q : n × n × n × n) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  sideOperator st U P 0 q.1 q.2.1 * sideOperator st U P 1 q.2.1 q.2.2.1 *
    sideOperator st U P 2 q.2.2.1 q.2.2.2 * sideOperator st U P 3 q.2.2.2 q.1

/-- The trace of the product of the four matrices as a sum of products over the two sides. -/
theorem IsCycleFamily.sum_eq (P : 𝔼 → Prop) [DecidablePred P] :
    ∑ i, ∑ j, ∑ k, ∑ l, U 0 i j * U 1 j k * U 2 k l * U 3 l i =
      ∑ q, cycleOperator st U P q * cycleOperator st U (fun e ↦ ¬ P e) q := by
  have h2 : ∀ (a a' : Fin 4), a ≠ a' → ∀ i j i' j', Commute (sideOperator st U P a i j)
      (sideOperator st U (fun e ↦ ¬ P e) a' i' j') := fun a a' ha i j i' j' ↦
    h.commute_sideOperator _ _ ha i j i' j'
  simp only [Fintype.sum_prod_type, cycleOperator]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← sideOperator_mul (st := st) (U := U) P]
  rw [((h2 1 0 (by decide) j k i j).symm).mul_mul_mul_comm,
    (((h2 2 0 (by decide) k l i j).mul_right (h2 2 1 (by decide) k l j k)).symm).mul_mul_mul_comm,
    ((((h2 3 0 (by decide) l i i j).mul_right (h2 3 1 (by decide) l i j k)).mul_right
      (h2 3 2 (by decide) l i k l)).symm).mul_mul_mul_comm]

theorem IsCycleFamily.cycleOperator_mem (P : 𝔼 → Prop) [DecidablePred P]
    {B : Finset 𝔼} (hB : ∀ a, P (st a) → st a ∈ B) (q : n × n × n × n) :
    cycleOperator st U P q ∈ (configNet 𝔼 κ).region B :=
  mul_mem (mul_mem (mul_mem (h.sideOperator_mem _ (hB 0) _ _) (h.sideOperator_mem _ (hB 1) _ _))
    (h.sideOperator_mem _ (hB 2) _ _)) (h.sideOperator_mem _ (hB 3) _ _)

omit h [Fintype 𝔼] [DecidableEq 𝔼] in
variable (n st) in
/-- The number of values of the four indices that the sites outside `P` leave free. -/
def cycleWeight (P : 𝔼 → Prop) [DecidablePred P] : ℝ :=
  ∏ a, if P (st a) then 1 else (Fintype.card n : ℝ)

omit h [Fintype 𝔼] [DecidableEq 𝔼] in
theorem cycleWeight_nonneg (P : 𝔼 → Prop) [DecidablePred P] : 0 ≤ cycleWeight n st P :=
  Finset.prod_nonneg fun a _ ↦ by split_ifs <;> positivity

omit h [Fintype 𝔼] [DecidableEq 𝔼] in
theorem cycleWeight_mul (P : 𝔼 → Prop) [DecidablePred P] :
    cycleWeight n st P * cycleWeight n st (fun e ↦ ¬ P e) = (Fintype.card n : ℝ) ^ 4 := by
  rw [cycleWeight, cycleWeight, ← Finset.prod_mul_distrib]
  have h1 : ∀ a, (if P (st a) then 1 else (Fintype.card n : ℝ)) *
      (if ¬ P (st a) then 1 else (Fintype.card n : ℝ)) = Fintype.card n := fun a ↦ by
    by_cases ha : P (st a) <;> simp [ha]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The products on one side, between finitely many states. -/
theorem IsCycleFamily.sum_norm_sq_cycleOperator_le (o : κ) (s : Finset κ) (P : 𝔼 → Prop)
    [DecidablePred P] [Fintype (Config fun _ : {e // P e} ↦ s)] (hP : ∃ a, ¬ P (st a))
    (g : Config (fun _ : {e // P e} ↦ s) → ℂ) :
    ∑ q, ‖WithLp.toLp 2 (compressMatrix (sideStates o s P) (cycleOperator st U P q) *ᵥ g)‖ ^ 2 ≤
      (√(cycleWeight n st P) * ‖WithLp.toLp 2 g‖) ^ 2 := by
  obtain ⟨a, ha⟩ := hP
  rw [mul_pow, Real.sq_sqrt (cycleWeight_nonneg P), ← norm_finiteL2 (sideStates o s P) g]
  refine (Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_compressMatrix_mulVec_le (sideStates o s P) (cycleOperator st U P q) g) 2).trans ?_
  exact sum_norm_sq_cycle_le (C := fun a ↦ sideOperator st U P a)
    (fun a ↦ h.hasColumnBound_sideOperator P a) (fun a a' ha i j i' j' ↦
      h.commute_sideOperator P P ha i j i' j') (a := a)
      (fun i j ↦ by rw [sideOperator, ite_eq_right ha]) (ite_eq_right ha) _

/-- The products on one side act on the sites of the cycle only. -/
theorem IsCycleFamily.eq_of_cycleOperator_ne_zero (o : κ) (P : 𝔼 → Prop) [DecidablePred P]
    (q : n × n × n × n) {s : Finset κ} {x y : Config fun _ : {e // P e} ↦ s}
    (hxy : compressMatrix (sideStates o s P) (cycleOperator st U P q) x y ≠ 0) (e : {e // P e})
    (he : e.val ∉ Finset.univ.image st) : x e = y e := by
  by_contra hne
  refine hxy ((mem_configNet_region_iff.1 (h.cycleOperator_mem P
    (fun a _ ↦ Finset.mem_image_of_mem st (Finset.mem_univ a)) q)).1 _ _ ⟨e, he, ?_⟩)
  rw [sideStates_of_pos o _ e.property, sideStates_of_pos o _ e.property]
  exact fun h ↦ hne (Subtype.ext h)

/-- **The trace of the product of four matrices at four different sites that lie on both sides of
the cut**, between finitely many states, in the trace norm of the blocks: the bound is `4 N²`. -/
theorem IsCycleFamily.excNorm_cut_le [DecidableEq κ] {A : Finset 𝔼} (h₁ : ∃ a, st a ∈ A)
    (h₂ : ∃ a, st a ∉ A) {s : Finset κ} {o : κ} (ho : o ∈ s)
    (f : Config (fun _ : 𝔼 ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s))
        (compressMatrix (boxConfig fun _ : 𝔼 ↦ s)
          (∑ i, ∑ j, ∑ k, ∑ l, U 0 i j * U 1 j k * U 2 k l * U 3 l i) *ᵥ f) ≤
      √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 *
        excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s)) f := by
  have h3 : √(cycleWeight n st (· ∈ A)) * √(cycleWeight n st (· ∉ A)) =
      (Fintype.card n : ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (cycleWeight_nonneg _), cycleWeight_mul (· ∈ A),
      show (Fintype.card n : ℝ) ^ 4 = ((Fintype.card n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have ha := h.sum_norm_sq_cycleOperator_le o s (· ∈ A) h₂
  have hb := h.sum_norm_sq_cycleOperator_le o s (· ∉ A) (by simpa using h₁)
  have hla := fun q (x y : Config fun _ : {e // e ∈ A} ↦ s) hxy e he ↦
    h.eq_of_cycleOperator_ne_zero o (· ∈ A) q (x := x) (y := y) hxy e he
  have hlb := fun q (x y : Config fun _ : {e // e ∉ A} ↦ s) hxy e he ↦
    h.eq_of_cycleOperator_ne_zero o (· ∉ A) q (x := x) (y := y) hxy e he
  have hS : (Finset.univ.image st).card ≤ 4 := Finset.card_image_le
  have hα := Real.sqrt_nonneg (cycleWeight n st (· ∈ A))
  have hβ := Real.sqrt_nonneg (cycleWeight n st (· ∉ A))
  rw [← h3, h.sum_eq (· ∈ A)]
  exact excNorm_cut_of_products (o' := fun _ : 𝔼 ↦ (⟨o, ho⟩ : s))
    (M := fun q ↦ compressMatrix (sideStates o s (· ∈ A)) (cycleOperator st U (· ∈ A) q))
    (M' := fun q ↦ compressMatrix (sideStates o s (· ∉ A)) (cycleOperator st U (· ∉ A) q))
    (compressMatrix_sum_mul_of_mem o s (fun q ↦ h.cycleOperator_mem (· ∈ A) (fun _ h ↦ h) q)
      fun q ↦ h.cycleOperator_mem (· ∉ A) (fun _ h ↦ Finset.mem_compl.2 h) q)
    hla hlb hS hα hβ ha hb f

end CycleFamily

/-! ### Products of contractions with strings -/

section Products

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {A S S' : Finset 𝔼}
  {X Y : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}

/-- **A product of contractions on the two sides of a cut**: `X` is bounded, and its extension is
`a b` with contractions `a` on `A` and `b` on the complement, which do not change the states of the
sites outside `S`. They may depend on these states, as a string does. -/
def IsCutContraction (A S : Finset 𝔼) (X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) : Prop :=
  (∃ C, 0 ≤ C ∧ IsL2Bounded (configBasisL2 𝔼 κ) X C) ∧
    ∃ a ∈ (configNet 𝔼 κ).region A, ∃ b ∈ (configNet 𝔼 κ).region Aᶜ,
      extendL2 (configBasisL2 𝔼 κ) X = a * b ∧ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧
      ∀ e ∉ S, ∀ k, Commute a (siteProjection e k) ∧ Commute b (siteProjection e k)

theorem IsCutContraction.mul (h : IsCutContraction A S X) (h' : IsCutContraction A S Y) :
    IsCutContraction A S (X * Y) := by
  obtain ⟨⟨C, hC, h1⟩, a, ha, b, hb, h2, h3, h4, h5⟩ := h
  obtain ⟨⟨C', hC', h1'⟩, a', ha', b', hb', h2', h3', h4', h5'⟩ := h'
  refine ⟨⟨C * C', by positivity, h1.mul hC h1'⟩, a * a', mul_mem ha ha', b * b',
    mul_mem hb hb', ?_, (norm_mul_le _ _).trans (mul_le_one₀ h3 (norm_nonneg _) h3'),
    (norm_mul_le _ _).trans (mul_le_one₀ h4 (norm_nonneg _) h4'), fun e he k ↦
      ⟨(h5 e he k).1.mul_left (h5' e he k).1, (h5 e he k).2.mul_left (h5' e he k).2⟩⟩
  rw [extendL2_mul hC h1 h1', h2, h2']
  exact ((configNet 𝔼 κ).commute_of_disjoint disjoint_compl_right ha' hb).symm.mul_mul_mul_comm
    a b'

theorem IsCutContraction.mono (h : IsCutContraction A S X) (hS : S ⊆ S') :
    IsCutContraction A S' X := by
  obtain ⟨h1, a, ha, b, hb, h2, h3, h4, h5⟩ := h
  exact ⟨h1, a, ha, b, hb, h2, h3, h4, fun e he ↦ h5 e fun h ↦ he (hS h)⟩

theorem isCutContraction_one : IsCutContraction A S (1 : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :=
  ⟨⟨1, zero_le_one, .one⟩, 1, one_mem _, 1, one_mem _,
    by rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl, mul_one],
    ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le,
    fun _ _ _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩⟩

/-- A contraction at a site `x` that is in `S`, or that does not change the state of the site. -/
theorem isCutContraction_of_mem {x : 𝔼} (h1 : IsL2Bounded (configBasisL2 𝔼 κ) X 1)
    (hX : extendL2 (configBasisL2 𝔼 κ) X ∈ (configNet 𝔼 κ).region {x})
    (hS : x ∉ S → ∀ k, Commute (extendL2 (configBasisL2 𝔼 κ) X) (siteProjection x k)) :
    IsCutContraction A S X := by
  have hc : ∀ e ∉ S, ∀ k, Commute (extendL2 (configBasisL2 𝔼 κ) X) (siteProjection e k) :=
    fun e he k ↦ by
      by_cases hex : e = x
      · subst hex
        exact hS he k
      · exact (Subalgebra.mem_centralizer_iff ℂ |>.1 hX _
          (.inr ⟨e, by simpa using hex, k, rfl⟩)).symm
  have hn := norm_extendL2_le zero_le_one h1
  by_cases hxA : x ∈ A
  · exact ⟨⟨1, zero_le_one, h1⟩, _, (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 hxA) hX, 1,
      one_mem _, (mul_one _).symm, hn, ContinuousLinearMap.norm_id_le,
      fun e he k ↦ ⟨hc e he k, Commute.one_left _⟩⟩
  · exact ⟨⟨1, zero_le_one, h1⟩, 1, one_mem _, _, (configNet 𝔼 κ).mono
      (Finset.singleton_subset_iff.2 (Finset.mem_compl.2 hxA)) hX, (one_mul _).symm,
      ContinuousLinearMap.norm_id_le, hn, fun e he k ↦ ⟨Commute.one_left _, hc e he k⟩⟩

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- An operator that commutes with the projections onto the states of a site does not change
them. -/
theorem eq_of_commute_siteProjection {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {e : 𝔼}
    (h : ∀ k, Commute O (siteProjection e k)) {x y : 𝔼 → κ} (hxy : O (ketL2 y) x ≠ 0) :
    x e = y e := by
  classical
  by_contra hne
  have h1 : siteProjection e (y e) (ketL2 y) = ketL2 y := by
    ext z
    rw [siteProjection_apply, ketL2_apply]
    by_cases hz : z = y
    · simp [hz]
    · simp [hz]
  have h2 := congrArg (fun f : ConfigL2 𝔼 κ ↦ f x) (DFunLike.congr_fun (h (y e)).eq (ketL2 y))
  simp only [mul_apply_eq_comp, h1, siteProjection_apply, ite_eq_right hne] at h2
  exact hxy h2

/-- **A sum of `M` products of contractions on the two sides of a cut**, between finitely many
states, that change the states of at most `k` sites only: its norm in the trace norm of the blocks
is at most `2^{k/2} M`. -/
theorem excNorm_cut_sum_le [DecidableEq κ] {I : Type*} [Fintype I]
    {X : I → Module.End ℂ ((𝔼 → κ) →₀ ℂ)} (h : ∀ q, IsCutContraction A S (X q)) {k : ℕ}
    (hS : S.card ≤ k) {s : Finset κ} {o : κ} (ho : o ∈ s) (f : Config (fun _ : 𝔼 ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s))
        (compressMatrix (boxConfig fun _ : 𝔼 ↦ s) (extendL2 (configBasisL2 𝔼 κ) (∑ q, X q)) *ᵥ f) ≤
      √2 ^ k * Fintype.card I *
        excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s)) f := by
  choose hC a ha b hb h2 h3 h4 h5 using h
  choose C hC0 h1 using hC
  rw [extendL2_sum _ fun q _ ↦ h1 q]
  simp only [h2]
  have hside : ∀ (P : 𝔼 → Prop) [DecidablePred P] {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ},
      (∀ e ∉ S, ∀ k, Commute O (siteProjection e k)) →
      ∀ x y : Config fun _ : {e // P e} ↦ s, compressMatrix (sideStates o s P) O x y ≠ 0 →
        ∀ e : {e // P e}, e.val ∉ S → x e = y e := fun P _ O hO x y hxy e he ↦ by
    have h6 := eq_of_commute_siteProjection (hO e he) hxy
    rw [sideStates_of_pos o _ e.property, sideStates_of_pos o _ e.property] at h6
    exact Subtype.ext h6
  have hnorm : ∀ (P : 𝔼 → Prop) [DecidablePred P] [Fintype (Config fun _ : {e // P e} ↦ s)]
      {O : I → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, (∀ q, ‖O q‖ ≤ 1) →
      ∀ g : Config (fun _ : {e // P e} ↦ s) → ℂ,
        ∑ q, ‖WithLp.toLp 2 (compressMatrix (sideStates o s P) (O q) *ᵥ g)‖ ^ 2 ≤
          (√(Fintype.card I) * ‖WithLp.toLp 2 g‖) ^ 2 := fun P _ _ O hO g ↦ by
    have h6 : ∀ q, ‖WithLp.toLp 2 (compressMatrix (sideStates o s P) (O q) *ᵥ g)‖ ^ 2 ≤
        ‖WithLp.toLp 2 g‖ ^ 2 := fun q ↦ by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_compressMatrix_mulVec_le _ _ g).trans ?_) 2
      refine ((O q).le_opNorm _).trans ?_
      rw [norm_finiteL2]
      exact mul_le_of_le_one_left (norm_nonneg _) (hO q)
    refine (Finset.sum_le_sum fun q _ ↦ h6 q).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have h6 := excNorm_cut_of_products (o' := fun _ : 𝔼 ↦ (⟨o, ho⟩ : s))
    (M := fun q ↦ compressMatrix (sideStates o s (· ∈ A)) (a q))
    (M' := fun q ↦ compressMatrix (sideStates o s (· ∉ A)) (b q))
    (compressMatrix_sum_mul_of_mem o s ha hb)
    (fun q ↦ hside (· ∈ A) fun e he k ↦ (h5 q e he k).1)
    (fun q ↦ hside (· ∉ A) fun e he k ↦ (h5 q e he k).2) hS (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (hnorm (· ∈ A) h3) (hnorm (· ∉ A) h4) f
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h6

end Products

/-! ### Bounded operators in the trace norm across a cut -/

section Bounded

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] {A : Finset 𝔼} {o : κ}
  {T T' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {C C' : ℝ}

/-- **An operator of norm at most `C` in the trace norm of the blocks** for the cut along `A`,
between any finitely many states of the sites, among them `o`. -/
def IsCutBounded (A : Finset 𝔼) (o : κ) (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (C : ℝ) : Prop :=
  ∀ (s : Finset κ) (ho : o ∈ s) (f : Config (fun _ : 𝔼 ↦ s) → ℂ),
    excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s))
        (compressMatrix (boxConfig fun _ : 𝔼 ↦ s) T *ᵥ f) ≤
      C * excNorm (cutSeminorm (fun _ : 𝔼 ↦ s) A) (fun _ : 𝔼 ↦ (⟨o, ho⟩ : s)) f

theorem IsCutBounded.mono (h : IsCutBounded A o T C) (hC : C ≤ C') : IsCutBounded A o T C' :=
  fun s ho f ↦ (h s ho f).trans (mul_le_mul_of_nonneg_right hC (excNorm_nonneg _ _ _))

theorem IsCutBounded.smul (h : IsCutBounded A o T C) (z : ℂ) :
    IsCutBounded A o (z • T) (‖z‖ * C) := fun s ho f ↦ by
  have h1 : compressMatrix (boxConfig fun _ : 𝔼 ↦ s) (z • T) =
      z • compressMatrix (boxConfig fun _ : 𝔼 ↦ s) T := rfl
  rw [h1, Matrix.smul_mulVec, excNorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s ho f) (norm_nonneg z)

theorem IsCutBounded.add (h : IsCutBounded A o T C) (h' : IsCutBounded A o T' C') :
    IsCutBounded A o (T + T') (C + C') := fun s ho f ↦ by
  have h1 : compressMatrix (boxConfig fun _ : 𝔼 ↦ s) (T + T') =
      compressMatrix (boxConfig fun _ : 𝔼 ↦ s) T +
        compressMatrix (boxConfig fun _ : 𝔼 ↦ s) T' := rfl
  rw [h1, Matrix.add_mulVec, add_mul]
  exact (excNorm_add_le _ _ _ _).trans (add_le_add (h s ho f) (h' s ho f))

/-- A sum of `M` products of contractions, with strings. -/
theorem isCutBounded_sum {I : Type*} [Fintype I] {S : Finset 𝔼}
    {X : I → Module.End ℂ ((𝔼 → κ) →₀ ℂ)} (h : ∀ q, IsCutContraction A S (X q)) {k : ℕ}
    (hS : S.card ≤ k) : IsCutBounded A o (extendL2 (configBasisL2 𝔼 κ) (∑ q, X q))
      (√2 ^ k * Fintype.card I) :=
  fun _ ho f ↦ excNorm_cut_sum_le h hS ho f

/-- The trace of the product of four matrices at four sites on both sides of the cut. -/
theorem IsCycleFamily.isCutBounded {n : Type*} [Fintype n] {st : Fin 4 → 𝔼}
    {U : Fin 4 → n → n → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (h : IsCycleFamily st U)
    (h₁ : ∃ a, st a ∈ A) (h₂ : ∃ a, st a ∉ A) :
    IsCutBounded A o (∑ i, ∑ j, ∑ k, ∑ l, U 0 i j * U 1 j k * U 2 k l * U 3 l i)
      (√2 ^ 4 * (Fintype.card n : ℝ) ^ 2) :=
  fun _ ho f ↦ h.excNorm_cut_le h₁ h₂ ho f

/-- An operator on at most `k` sites on one side of the cut. -/
theorem isCutBounded_of_mem {S : Finset 𝔼} (hT : T ∈ (configNet 𝔼 κ).region S)
    (hS : S ⊆ A ∨ S ⊆ Aᶜ) {k : ℕ} (hk : S.card ≤ k) (hC : ‖T‖ ≤ C) :
    IsCutBounded A o T (√2 ^ k * C) := fun s _ f ↦
  excNorm_cut_mulVec_le_of_subset (compressMatrix_boxConfig_mem hT fun _ ↦ s) hS hk
    ((norm_compressMatrix_le _ _).trans hC) f

end Bounded

end ProductVacuum

end LGT

end
