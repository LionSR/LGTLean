/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FillingCoupling
import LGTLean.Models.YangMills.PlaquetteProducts
import LGTLean.Reduction.ProductVacuum.CutExcitationNorm

/-!
# A plaquette in the trace norm across a cut of the links

Let `β tr W + β̄ tr W†` be the magnetic energy of a plaquette with four different links, for a
representation of dimension `N` of a compact group, between finitely many states of the links. Let
`A` be a set of links. In the norm `Σ_I ‖P_I f‖_1` of the functions of the configurations, with the
trace norm across the cut along `A` and `P_I f` the part with the set `I` of excited links, this
operator has norm at most `8 N² |β|`
(`LGT.YangMills.IsLinkBasis.excNorm_cut_cutoffInteraction_le`). **The number of states of a link
does not enter.**

*Proof.* The trace of the product of the four link matrices is the sum over four indices of products
of matrix elements, one for each link. The matrix elements `C_{ij}` of a link satisfy
`Σ_i ‖C_{ij} f‖² = ‖f‖²`. If a link is missing from the cycle, the sum over the four indices of the
square of the norm of the product of the others, applied to `f`, is at most `N^{4-m} ‖f‖²` for `m`
links (`LGT.YangMills.sum_norm_sq_cycle_le`). So by the Schwarz inequality a plaquette with links on
both sides has the constant `√(N^{4-m} N^m) = N²`, times `2^{4/2} = 4` for the blocks. A plaquette
on one side has operator norm at most `2 N |β|`.

The count of the products alone gives `N⁴` in place of `N²`.
-/

open Matrix ManyBody MeasureTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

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
    (x y : Config fun _ : E ↦ s) : compressMatrix (linkStates E s) (O * O') x y =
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

/-! ### The plaquette -/

section Plaquette

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) {E : Type*} [Fintype E] [DecidableEq E]

/-- The link variable of a step if its link satisfies `P`, and `1` otherwise. -/
def IsLinkBasis.sideOperator (P : E → Prop) [DecidablePred P] (t : E × Bool) (i j : n) :
    ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  if P t.1 then hb.linkOperator t i j else 1

theorem IsLinkBasis.linkOperator_mem (t : E × Bool) (i j : n) :
    hb.linkOperator t i j ∈ (configNet E κ).region {t.1} :=
  siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i j

theorem IsLinkBasis.sideOperator_mem {P : E → Prop} [DecidablePred P] {B : Finset E}
    (t : E × Bool) (h : P t.1 → t.1 ∈ B) (i j : n) :
    hb.sideOperator P t i j ∈ (configNet E κ).region B := by
  rw [sideOperator]
  split_ifs with hP
  · exact (configNet E κ).mono (Finset.singleton_subset_iff.2 (h hP)) (hb.linkOperator_mem t i j)
  · exact one_mem _

theorem IsLinkBasis.commute_sideOperator (P Q : E → Prop) [DecidablePred P] [DecidablePred Q]
    {t t' : E × Bool} (h : t.1 ≠ t'.1) (i j i' j' : n) :
    Commute (hb.sideOperator P t i j) (hb.sideOperator Q t' i' j') := by
  rw [sideOperator, sideOperator]
  split_ifs
  · exact (configNet E κ).commute_of_disjoint (Finset.disjoint_singleton.2 h)
      (hb.linkOperator_mem t i j) (hb.linkOperator_mem t' i' j')
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- A link variable is the product of its parts on the two sides of a cut. -/
theorem IsLinkBasis.sideOperator_mul (P : E → Prop) [DecidablePred P] (t : E × Bool) (i j : n) :
    hb.sideOperator P t i j * hb.sideOperator (fun e ↦ ¬ P e) t i j = hb.linkOperator t i j := by
  rw [sideOperator, sideOperator]
  by_cases h : P t.1 <;> simp [h]

theorem IsLinkBasis.hasColumnBound_sideOperator (P : E → Prop) [DecidablePred P] (t : E × Bool) :
    HasColumnBound (hb.sideOperator P t) (if P t.1 then 1 else Fintype.card n) := by
  by_cases h : P t.1
  · have h1 : hb.sideOperator P t = hb.linkOperator t := by
      funext i j
      rw [sideOperator, ite_eq_left h]
    rw [h1, ite_eq_left h]
    refine ⟨zero_le_one, fun j f ↦ ?_⟩
    have h2 := hb.sum_norm_sq_lineOperator [t] j f
    rw [lineOperator, List.map_singleton, List.prod_singleton] at h2
    rw [h2, one_mul]
  · have h1 : hb.sideOperator P t = fun _ _ ↦ 1 := by
      funext i j
      rw [sideOperator, ite_eq_right h]
    rw [h1, ite_eq_right h]
    exact hasColumnBound_one

/-- The Wilson loop of four different links as a sum of products over the two sides of a cut. -/
theorem IsLinkBasis.loopOperator_eq_sum (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool)
    (ht : Function.Injective fun a ↦ (t a).1) :
    hb.loopOperator [t 0, t 1, t 2, t 3] = ∑ q : n × n × n × n,
      (hb.sideOperator P (t 0) q.1 q.2.1 * hb.sideOperator P (t 1) q.2.1 q.2.2.1 *
        hb.sideOperator P (t 2) q.2.2.1 q.2.2.2 * hb.sideOperator P (t 3) q.2.2.2 q.1) *
      (hb.sideOperator (fun e ↦ ¬ P e) (t 0) q.1 q.2.1 *
        hb.sideOperator (fun e ↦ ¬ P e) (t 1) q.2.1 q.2.2.1 *
        hb.sideOperator (fun e ↦ ¬ P e) (t 2) q.2.2.1 q.2.2.2 *
        hb.sideOperator (fun e ↦ ¬ P e) (t 3) q.2.2.2 q.1) := by
  have hne : ∀ a a' : Fin 4, a ≠ a' → (t a).1 ≠ (t a').1 := fun a a' h h' ↦ h (ht h')
  have hc : ∀ (a a' : Fin 4), a ≠ a' → ∀ i j i' j', Commute (hb.sideOperator P (t a) i j)
      (hb.sideOperator (fun e ↦ ¬ P e) (t a') i' j') := fun a a' h i j i' j' ↦
    hb.commute_sideOperator _ _ (hne a a' h) i j i' j'
  have h1 : hb.loopOperator [t 0, t 1, t 2, t 3] = ∑ i, ∑ j, ∑ k, ∑ l,
      hb.linkOperator (t 0) i j * hb.linkOperator (t 1) j k * hb.linkOperator (t 2) k l *
        hb.linkOperator (t 3) l i := by
    simp only [loopOperator, lineOperator, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum,
      mul_assoc]
  rw [h1]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [← hb.sideOperator_mul P]
  have h2 := fun a a' h ↦ hc a a' h
  rw [((h2 1 0 (by decide) j k i j).symm).mul_mul_mul_comm,
    (((h2 2 0 (by decide) k l i j).mul_right (h2 2 1 (by decide) k l j k)).symm).mul_mul_mul_comm,
    ((((h2 3 0 (by decide) l i i j).mul_right (h2 3 1 (by decide) l i j k)).mul_right
      (h2 3 2 (by decide) l i k l)).symm).mul_mul_mul_comm]

/-- The product of the matrix elements of the links that satisfy `P`, along a cycle of four links
with the indices `q`. -/
def IsLinkBasis.cycleOperator (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool)
    (q : n × n × n × n) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  hb.sideOperator P (t 0) q.1 q.2.1 * hb.sideOperator P (t 1) q.2.1 q.2.2.1 *
    hb.sideOperator P (t 2) q.2.2.1 q.2.2.2 * hb.sideOperator P (t 3) q.2.2.2 q.1

theorem IsLinkBasis.cycleOperator_mem (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool)
    {B : Finset E} (h : ∀ a, P (t a).1 → (t a).1 ∈ B) (q : n × n × n × n) :
    hb.cycleOperator P t q ∈ (configNet E κ).region B :=
  mul_mem (mul_mem (mul_mem (hb.sideOperator_mem _ (h 0) _ _) (hb.sideOperator_mem _ (h 1) _ _))
    (hb.sideOperator_mem _ (h 2) _ _)) (hb.sideOperator_mem _ (h 3) _ _)

/-- The number of values of the four indices that the links outside `P` leave free. -/
def cycleWeight (n : Type*) [Fintype n] (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool) :
    ℝ := ∏ a, if P (t a).1 then 1 else (Fintype.card n : ℝ)

omit [Fintype E] [DecidableEq E] in
theorem cycleWeight_nonneg (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool) :
    0 ≤ cycleWeight n P t :=
  Finset.prod_nonneg fun a _ ↦ by split_ifs <;> positivity

omit [Fintype E] [DecidableEq E] in
theorem cycleWeight_mul (P : E → Prop) [DecidablePred P] (t : Fin 4 → E × Bool) :
    cycleWeight n P t * cycleWeight n (fun e ↦ ¬ P e) t = (Fintype.card n : ℝ) ^ 4 := by
  rw [cycleWeight, cycleWeight, ← Finset.prod_mul_distrib]
  have h1 : ∀ a, (if P (t a).1 then 1 else (Fintype.card n : ℝ)) *
      (if ¬ P (t a).1 then 1 else (Fintype.card n : ℝ)) = Fintype.card n := fun a ↦ by
    by_cases ha : P (t a).1 <;> simp [ha]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The products on one side, between finitely many states. -/
theorem IsLinkBasis.sum_norm_sq_cycleOperator_le (s : Finset κ) (P : E → Prop) [DecidablePred P]
    [Fintype (Config fun _ : {e // P e} ↦ s)]
    (t : Fin 4 → E × Bool) (ht : Function.Injective fun a ↦ (t a).1) (h : ∃ a, ¬ P (t a).1)
    (g : Config (fun _ : {e // P e} ↦ s) → ℂ) :
    ∑ q, ‖WithLp.toLp 2 (compressMatrix (sideStates o s P) (hb.cycleOperator P t q) *ᵥ g)‖ ^ 2 ≤
      (√(cycleWeight n P t) * ‖WithLp.toLp 2 g‖) ^ 2 := by
  obtain ⟨a, ha⟩ := h
  rw [mul_pow, Real.sq_sqrt (cycleWeight_nonneg P t), ← norm_finiteL2 (sideStates o s P) g]
  refine (Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_compressMatrix_mulVec_le (sideStates o s P) (hb.cycleOperator P t q) g) 2).trans ?_
  exact sum_norm_sq_cycle_le (C := fun a ↦ hb.sideOperator P (t a))
    (fun a ↦ hb.hasColumnBound_sideOperator P (t a)) (fun a a' h i j i' j' ↦
      hb.commute_sideOperator P P (fun h' ↦ h (ht h')) i j i' j') (a := a)
      (fun i j ↦ by rw [sideOperator, ite_eq_right ha]) (ite_eq_right ha) _

/-- The products on one side act on the links of the cycle only. -/
theorem IsLinkBasis.eq_of_cycleOperator_ne_zero (P : E → Prop) [DecidablePred P]
    (t : Fin 4 → E × Bool) (q : n × n × n × n) {s : Finset κ}
    {x y : Config fun _ : {e // P e} ↦ s}
    (hxy : compressMatrix (sideStates o s P) (hb.cycleOperator P t q) x y ≠ 0) (e : {e // P e})
    (he : e.val ∉ Finset.univ.image fun a ↦ (t a).1) : x e = y e := by
  by_contra hne
  refine hxy ((mem_configNet_region_iff.1 (hb.cycleOperator_mem P t
    (fun a _ ↦ Finset.mem_image_of_mem (fun a ↦ (t a).1) (Finset.mem_univ a)) q)).1 _ _
      ⟨e, he, ?_⟩)
  rw [sideStates_of_pos o _ e.property, sideStates_of_pos o _ e.property]
  exact fun h ↦ hne (Subtype.ext h)

/-- The matrix of the Wilson loop of four different links as a sum of products across a cut. -/
theorem IsLinkBasis.compressMatrix_loopOperator_eq_sum (t : Fin 4 → E × Bool)
    (ht : Function.Injective fun a ↦ (t a).1) (A : Finset E) (s : Finset κ)
    (x y : Config fun _ : E ↦ s) :
    compressMatrix (linkStates E s) (hb.loopOperator [t 0, t 1, t 2, t 3]) x y =
      ∑ q, compressMatrix (sideStates o s (· ∈ A)) (hb.cycleOperator (· ∈ A) t q) (fun e ↦ x e)
          (fun e ↦ y e) *
        compressMatrix (sideStates o s (· ∉ A)) (hb.cycleOperator (· ∉ A) t q) (fun e ↦ x e)
          fun e ↦ y e := by
  have h1 : hb.loopOperator [t 0, t 1, t 2, t 3] =
      ∑ q, hb.cycleOperator (· ∈ A) t q * hb.cycleOperator (· ∉ A) t q :=
    hb.loopOperator_eq_sum (· ∈ A) t ht
  have h2 : compressMatrix (linkStates E s) (hb.loopOperator [t 0, t 1, t 2, t 3]) x y =
      ∑ q, compressMatrix (linkStates E s)
        (hb.cycleOperator (· ∈ A) t q * hb.cycleOperator (· ∉ A) t q) x y := by
    rw [h1]
    simp only [compressMatrix_apply, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rw [h2]
  exact Finset.sum_congr rfl fun q _ ↦ compressMatrix_mul_of_mem o
    (hb.cycleOperator_mem (· ∈ A) t (fun _ h ↦ h) q)
      (hb.cycleOperator_mem (· ∉ A) t (fun _ h ↦ Finset.mem_compl.2 h) q) s x y

/-- **A Wilson loop of four different links that lie on both sides of the cut**, between finitely
many states, in the trace norm of the blocks: the bound is `4 N²`. -/
theorem IsLinkBasis.excNorm_cut_loop_le (t : Fin 4 → E × Bool)
    (ht : Function.Injective fun a ↦ (t a).1) {A : Finset E} (h₁ : ∃ a, (t a).1 ∈ A)
    (h₂ : ∃ a, (t a).1 ∉ A) [DecidableEq κ] (s : Finset κ) (ho : o ∈ s)
    (f : Config (fun _ : E ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
        (compressMatrix (linkStates E s) (hb.loopOperator [t 0, t 1, t 2, t 3]) *ᵥ f) ≤
      √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 *
        excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
  have h3 : √(cycleWeight n (· ∈ A) t) * √(cycleWeight n (· ∉ A) t) =
      (Fintype.card n : ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (cycleWeight_nonneg _ t), cycleWeight_mul (· ∈ A) t,
      show (Fintype.card n : ℝ) ^ 4 = ((Fintype.card n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have ha := hb.sum_norm_sq_cycleOperator_le s (· ∈ A) t ht h₂
  have hb' := hb.sum_norm_sq_cycleOperator_le s (· ∉ A) t ht (by simpa using h₁)
  have hla := fun q (x y : Config fun _ : {e // e ∈ A} ↦ s) hxy e he ↦
    hb.eq_of_cycleOperator_ne_zero (· ∈ A) t q (x := x) (y := y) hxy e he
  have hlb := fun q (x y : Config fun _ : {e // e ∉ A} ↦ s) hxy e he ↦
    hb.eq_of_cycleOperator_ne_zero (· ∉ A) t q (x := x) (y := y) hxy e he
  have hV := hb.compressMatrix_loopOperator_eq_sum t ht A s
  have hS : (Finset.univ.image fun a ↦ (t a).1).card ≤ 4 := Finset.card_image_le
  have hα := Real.sqrt_nonneg (cycleWeight n (· ∈ A) t)
  have hβ := Real.sqrt_nonneg (cycleWeight n (· ∉ A) t)
  rw [← h3]
  exact excNorm_cut_of_products (o' := fun _ : E ↦ (⟨o, ho⟩ : s))
    (M := fun q ↦ compressMatrix (sideStates o s (· ∈ A)) (hb.cycleOperator (· ∈ A) t q))
    (M' := fun q ↦ compressMatrix (sideStates o s (· ∉ A)) (hb.cycleOperator (· ∉ A) t q))
    hV hla hlb hS hα hβ ha hb' f

variable {V P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

/-- A list of four steps along different links as a function. -/
private theorem exists_steps {l : List (E × Bool)} (hl : (l.map Prod.fst).Nodup)
    (h4 : (l.map Prod.fst).toFinset.card = 4) : ∃ t : Fin 4 → E × Bool,
      l = [t 0, t 1, t 2, t 3] ∧ Function.Injective fun a ↦ (t a).1 := by
  rw [List.toFinset_card_of_nodup hl, List.length_map] at h4
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 h4
  refine ⟨![a, b, c, d], rfl, ?_⟩
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hl
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

include hb in
/-- **The magnetic energy of a plaquette with four different links in the trace norm across a cut**,
between finitely many states of the links: the bound is `4 · 2 N² B` for `|β_p| ≤ B`, whatever the
cut and the number of the states. -/
theorem IsLinkBasis.excNorm_cut_cutoffInteraction_le [Finite V] [DecidableEq κ] [Nonempty n]
    {p : P} (hp : (plaq p).2.linkList.Nodup) (h4 : (plaq p).2.links.card = 4) {B : ℝ}
    (hβ : ‖β p‖ ≤ B) (s : Finset κ) (ho : o ∈ s) (A : Finset E)
    (f : Config (fun _ : E ↦ s) → ℂ) :
    excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
        ((cutoffInteraction Λ b s plaq β).term p *ᵥ f) ≤
      √2 ^ 4 * (2 * (Fintype.card n : ℝ) ^ 2 * B) *
        excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hβ
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  by_cases hs : (plaq p).2.links ⊆ A ∨ (plaq p).2.links ⊆ Aᶜ
  · refine excNorm_cut_mulVec_le_of_subset ((cutoffInteraction Λ b s plaq β).mem p) hs h4.le
      ((norm_cutoffInteraction_le Λ s μ hD hU hb.haarInner_eq plaq β p).trans ?_) f
    calc 2 * ‖β p‖ * Fintype.card n ≤ 2 * B * (Fintype.card n : ℝ) ^ 2 := by
          gcongr
          exact le_self_pow₀ hN1 two_ne_zero
      _ = 2 * (Fintype.card n : ℝ) ^ 2 * B := by ring
  have hmem : ∀ e, e ∈ (plaq p).2.links ↔ e ∈ (plaq p).2.steps.map Prod.fst := fun e ↦
    Lattice.Path.mem_links_iff _
  have hlinks : ((plaq p).2.steps.map Prod.fst).toFinset = (plaq p).2.links := by
    ext e
    rw [List.mem_toFinset, hmem]
  push Not at hs
  obtain ⟨e₁, he₁, he₁A⟩ := Finset.not_subset.1 hs.2
  obtain ⟨e₂, he₂, he₂A⟩ := Finset.not_subset.1 hs.1
  have he₁A' : e₁ ∈ A := by simpa using he₁A
  -- a list of four steps along the links of the plaquette
  have key : ∀ l : List (E × Bool), (l.map Prod.fst).Nodup →
      (l.map Prod.fst).toFinset = (plaq p).2.links →
      excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s))
          (compressMatrix (linkStates E s) (hb.loopOperator l) *ᵥ f) ≤
        √2 ^ 4 * (Fintype.card n : ℝ) ^ 2 *
          excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f := by
    intro l hl hl'
    obtain ⟨t, rfl, ht⟩ := exists_steps hl (by rw [hl', h4])
    have h5 : ∀ e ∈ (plaq p).2.links, ∃ a, (t a).1 = e := fun e he ↦ by
      rw [← hl', List.mem_toFinset] at he
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h | h
      exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
    obtain ⟨a₁, ha₁⟩ := h5 e₁ he₁
    obtain ⟨a₂, ha₂⟩ := h5 e₂ he₂
    exact hb.excNorm_cut_loop_le t ht ⟨a₁, ha₁ ▸ he₁A'⟩ ⟨a₂, ha₂ ▸ he₂A⟩ s ho f
  have hrev : (reverseSteps (plaq p).2.steps).map Prod.fst =
      ((plaq p).2.steps.map Prod.fst).reverse := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    rfl
  have h1 := key _ hp hlinks
  have h2 := key (reverseSteps (plaq p).2.steps) (by rw [hrev]; exact List.nodup_reverse.2 hp)
    (by rw [hrev, List.toFinset_reverse, hlinks])
  set K := excNorm (cutSeminorm (fun _ : E ↦ s) A) (fun _ : E ↦ (⟨o, ho⟩ : s)) f
  have hK : 0 ≤ K := excNorm_nonneg _ _ _
  have h3 : (cutoffInteraction Λ b s plaq β).term p *ᵥ f =
      β p • (compressMatrix (linkStates E s) (hb.loopOperator (plaq p).2.steps) *ᵥ f) +
        star (β p) • (compressMatrix (linkStates E s)
          (hb.loopOperator (reverseSteps (plaq p).2.steps)) *ᵥ f) := by
    rw [hb.cutoffInteraction_term, IsLinkBasis.magneticOperator, compressMatrix_add_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [h3]
  refine (excNorm_add_le _ _ _ _).trans ?_
  rw [excNorm_smul, excNorm_smul, norm_star]
  have h5 := mul_le_mul hβ h1 (excNorm_nonneg _ _ _) hB
  have h6 := mul_le_mul hβ h2 (excNorm_nonneg _ _ _) hB
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  ring

end Plaquette

end YangMills

end LGT

end
