/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Reduction.ProductVacuum.ParityParts

/-!
# The even operators of fermions in another order of the vertices

The net of the even operators of fermions depends on the order of the vertices, through the
Jordan–Wigner strings. The sign of the change of the order is quadratic in the parities of the
vertices, up to signs of single vertices (`LGT.YangMills.MatterSites.exists_orderValue_eq_sign`),
and it maps the even operators of a set of links and vertices in one order to those of the same set
in the other order (`LGT.YangMills.MatterSites.exists_reorderL2_conj`,
`LGT.ProductVacuum.signOp_conj_mem_fermionRegion`). -/

open ManyBody LGT.ProductVacuum LGT.LocalCutoff
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r r' : 𝔼 → 𝔼 → Prop}
  [DecidableRel r] [DecidableRel r']

/-- The number modulo two of pairs of odd sites that two orders have in a different order. -/
def reorderExponent (p : 𝔼 → κ → ZMod 2) (r r' : 𝔼 → 𝔼 → Prop) [DecidableRel r]
    [DecidableRel r'] (x : 𝔼 → κ) : ZMod 2 :=
  ∑ e, ∑ e', if r e' e ∧ r' e e' then p e (x e) * p e' (x e') else 0

/-- **The sign of the change of the order** maps the regions of the net of one order to those of
the other, also if it is multiplied by signs of single sites. -/
theorem signOp_conj_mem_fermionRegion (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hr' : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r') {S : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ fermionRegion p r S)
    (g : 𝔼 → κ → ZMod 2) :
    signOp (fun x ↦ reorderExponent p r r' x + ∑ e, g e (x e)) * O *
        signOp (fun x ↦ reorderExponent p r r' x + ∑ e, g e (x e)) ∈ fermionRegion p r' S := by
  classical
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fermionRegion_iff.1 hO
  -- the exponent splits into pairs inside, across and outside
  let t (e e' : 𝔼) (x : 𝔼 → κ) : ZMod 2 :=
    if r e' e ∧ r' e e' then p e (x e) * p e' (x e') else 0
  have hsplit (x : 𝔼 → κ) : reorderExponent p r r' x =
      (∑ e ∈ S, ∑ e' ∈ S, t e e' x) + (∑ e ∈ Sᶜ, ∑ e' ∈ Sᶜ, t e e' x) +
        (cutExponent p r S x + cutExponent p r' S x) := by
    have h4 : cutExponent p r S x + cutExponent p r' S x =
        (∑ e ∈ Sᶜ, ∑ e' ∈ S, t e e' x) + ∑ e ∈ S, ∑ e' ∈ Sᶜ, t e e' x := by
      rw [Finset.sum_comm (s := S), cutExponent, cutExponent, pairExponent, pairExponent,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hne : e ≠ e' := fun h ↦ Finset.mem_compl.1 he (h ▸ he')
      have h5 := hr.ite_add_ite hne (x e) (x e')
      have h6 := hr'.ite_add_ite hne (x e) (x e')
      simp only [t]
      have hz : ∀ u : ZMod 2, u + u = 0 := by decide
      by_cases h7 : r e' e <;> by_cases h8 : r e e' <;> by_cases h9 : r' e' e <;>
        by_cases h10 : r' e e' <;> simp [h7, h8, h9, h10, mul_comm (p e' (x e')), hz] at h5 h6 ⊢ <;>
        simp_all
    rw [h4, reorderExponent, ← Finset.sum_add_sum_compl S]
    simp only [← Finset.sum_add_sum_compl S (fun e' ↦ if r e' _ ∧ r' _ e' then _ else _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [t]
    ring
  rw [mem_fermionRegion_iff]
  simp only [signOp_mul_mul_apply]
  refine ⟨⟨fun x y hxy ↦ by rw [h1 x y hxy, mul_zero], fun x y x' y' hx hy hxy hxy' ↦ ?_⟩,
    fun x y hxy ↦ h3 x y (right_ne_zero_of_mul hxy)⟩
  have hin {x x' : 𝔼 → κ} (h : ∀ e ∈ S, x e = x' e) :
      ∑ e ∈ S, ∑ e' ∈ S, t e e' x = ∑ e ∈ S, ∑ e' ∈ S, t e e' x' :=
    Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ by
      simp only [t, h e he, h e' he']
  have hout {x x' : 𝔼 → κ} (h : ∀ e ∉ S, x e = x' e) :
      ∑ e ∈ Sᶜ, ∑ e' ∈ Sᶜ, t e e' x = ∑ e ∈ Sᶜ, ∑ e' ∈ Sᶜ, t e e' x' :=
    Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun e' he' ↦ by
      simp only [t, h e (Finset.mem_compl.1 he), h e' (Finset.mem_compl.1 he')]
  have hg {A : Finset 𝔼} {x x' : 𝔼 → κ} (h : ∀ e ∈ A, x e = x' e) :
      ∑ e ∈ A, g e (x e) = ∑ e ∈ A, g e (x' e) := Finset.sum_congr rfl fun e he ↦ by rw [h e he]
  have key {x y : 𝔼 → κ} (h : ∀ e ∉ S, x e = y e) :
      cutExponent p r' S x + cutExponent p r' S y +
        (reorderExponent p r r' x + ∑ e, g e (x e) + (reorderExponent p r r' y + ∑ e, g e (y e))) =
          (∑ e ∈ S, ∑ e' ∈ S, t e e' x + ∑ e ∈ S, g e (x e)) +
            (∑ e ∈ S, ∑ e' ∈ S, t e e' y + ∑ e ∈ S, g e (y e)) +
            (cutExponent p r S x + cutExponent p r S y) := by
    rw [hsplit x, hsplit y, hout h, ← Finset.sum_add_sum_compl S fun e ↦ g e (x e),
      ← Finset.sum_add_sum_compl S fun e ↦ g e (y e),
      hg (A := Sᶜ) fun e he ↦ h e (Finset.mem_compl.1 he)]
    linear_combination CharTwo.add_self_eq_zero (∑ e ∈ Sᶜ, ∑ e' ∈ Sᶜ, t e e' y) +
      CharTwo.add_self_eq_zero (cutExponent p r' S x) +
      CharTwo.add_self_eq_zero (cutExponent p r' S y) +
      CharTwo.add_self_eq_zero (∑ e ∈ Sᶜ, g e (y e))
  rw [← mul_assoc, ← mul_assoc, ← paritySign_add, ← paritySign_add, key hxy, key hxy',
      paritySign_add,
    paritySign_add _ (cutExponent p r S x' + _), mul_assoc, mul_assoc, h2 x y x' y' hx hy hxy hxy',
    hin hx, hin hy, hg hx, hg hy]

end ProductVacuum

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Value

variable {κ m V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {q : V → m → ℂ}

/-- The order of the vertices by their ranks, on the links and vertices. -/
abbrev rankRel (E : Type*) (r : V ↪ ℕ) : E ⊕ V → E ⊕ V → Prop :=
  letI := rankOrder r
  vertexRel

instance (r : V ↪ ℕ) : DecidableRel (rankRel E r) :=
  letI := rankOrder r
  inferInstance

omit [Fintype E] in
/-- **The sign of the change of the order**, if the values of the strings are the signs of the
numbers `P v` modulo two. -/
theorem orderValue_eq_paritySign (r r' : V ↪ ℕ) {k : E ⊕ V → κ × m} {P : V → ZMod 2}
    (hP : ∀ v, q v (k (.inr v)).2 = paritySign (P v)) : orderValue q r r' k =
      paritySign (∑ v, ∑ w, if r v < r w ∧ r' w < r' v then P v * P w else 0) := by
  have h1 : ∀ v w : V, controlledValue (fun v ↦ q v (k (.inr v)).2) s(v, w) =
      paritySign (P v * P w) := fun v w ↦ by
    rw [controlledValue_mk, hP, hP]
    generalize P v = x
    generalize P w = y
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz x with rfl | rfl <;> rcases hz y with rfl | rfl <;>
      norm_num [paritySign_one, paritySign_zero]
  rw [orderValue, pairSignValue, invertedPairs, Finset.prod_image]
  · simp only [h1]
    rw [← paritySign_sum, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  · rintro ⟨v, w⟩ h2 ⟨v', w'⟩ h3 h4
    have h2 := (Finset.mem_filter.1 h2).2
    have h3 := (Finset.mem_filter.1 h3).2
    rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Prod.ext h5 h6
    · simp only at h2 h3 h5 h6
      subst h5 h6
      omega

/-- **The sign of the change of the order is quadratic in the parities**, up to signs of single
vertices. -/
theorem exists_orderValue_eq_sign (hq : ∀ v ν, q v ν * q v ν = 1) (μ₀ : m) (r r' : V ↪ ℕ) :
    ∃ (c : ℂ) (g : E ⊕ V → κ × m → ZMod 2), c * c = 1 ∧ ∀ k : E ⊕ V → κ × m,
      orderValue q r r' k = c * paritySign (reorderExponent (vertexParity (E := E) (κ := κ) q μ₀)
        (rankRel E r) (rankRel E r') k + ∑ s, g s (k s)) := by
  classical
  let α : V → ZMod 2 := fun v ↦ if q v μ₀ = 1 then 0 else 1
  let P : V → (E ⊕ V → κ × m) → ZMod 2 := fun v k ↦
    vertexParity (E := E) (κ := κ) q μ₀ (.inr v) (k (.inr v))
  have hval : ∀ v (k : E ⊕ V → κ × m), q v (k (.inr v)).2 = paritySign (α v + P v k) := fun v k ↦ by
    have h1 : ∀ ν, q v ν = 1 ∨ q v ν = -1 := fun ν ↦ mul_self_eq_one_iff.1 (hq v ν)
    have h2 : (1 : ℂ) ≠ -1 := by norm_num
    have h3 : paritySign (1 + 1 : ZMod 2) = 1 := by
      rw [CharTwo.add_self_eq_zero, paritySign_zero]
    simp only [α, P, vertexParity]
    rcases h1 μ₀ with h | h <;> rcases h1 (k (.inr v)).2 with h' | h' <;>
      simp [h, h', h2, h2.symm, paritySign_one, paritySign_zero, h3]
  let I : V → V → ZMod 2 := fun v w ↦ if r v < r w ∧ r' w < r' v then 1 else 0
  have h0 : ∀ k : E ⊕ V → κ × m, orderValue q r r' k =
      paritySign (∑ v, ∑ w, I v w * ((α v + P v k) * (α w + P w k))) := fun k ↦ by
    rw [orderValue_eq_paritySign r r' fun v ↦ hval v k]
    simp only [I, ite_mul, one_mul, zero_mul]
  refine ⟨paritySign (∑ v, ∑ w, I v w * (α v * α w)), Sum.elim (fun _ _ ↦ 0) fun v a ↦
    (∑ w, (I v w + I w v) * α w) * vertexParity (E := E) (κ := κ) q μ₀ (.inr v) a, ?_, fun k ↦ ?_⟩
  · rw [← paritySign_add, CharTwo.add_self_eq_zero, paritySign_zero]
  · rw [h0, ← paritySign_add]
    congr 1
    have h1 : reorderExponent (vertexParity (E := E) (κ := κ) q μ₀) (rankRel E r) (rankRel E r') k =
        ∑ v, ∑ w, I v w * (P v k * P w k) := by
      rw [reorderExponent, Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type]
      have h3 : ∀ e : E, vertexParity (E := E) (κ := κ) q μ₀ (.inl e) (k (.inl e)) = 0 :=
        fun _ ↦ rfl
      simp only [h3, zero_mul, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h4 : r v < r w ∧ r' w < r' v
      · have h5 : rankRel E r (.inr v) (.inr w) ∧ rankRel E r' (.inr w) (.inr v) := h4
        simp only [I, ite_eq_left h4, ite_eq_left h5, one_mul]
        exact mul_comm _ _
      · have h5 : ¬(rankRel E r (.inr v) (.inr w) ∧ rankRel E r' (.inr w) (.inr v)) := h4
        simp only [I, ite_eq_right h4, ite_eq_right h5, zero_mul]
    rw [h1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
    have h2 : ∑ v, (∑ w, (I v w + I w v) * α w) * P v k =
        ∑ v, ∑ w, I v w * (α v * P w k + P v k * α w) := by
      have h3 : ∑ v, ∑ w, I w v * α w * P v k = ∑ v, ∑ w, I v w * α v * P w k :=
        Finset.sum_comm
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      rw [h3, add_comm]
      simp only [mul_assoc, mul_comm (α _) (P _ k)]
    change _ = _ + (_ + ∑ v, (∑ w, (I v w + I w v) * α w) * P v k)
    rw [h2]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring

end Value

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}

/-- **The change of the order as a sign**, on the operators. -/
theorem exists_reorderL2_conj (hF : IsFermionMatter bm matter τ q) (μ₀ : m) (r r' : V ↪ ℕ) :
    ∃ g : E ⊕ V → κ × m → ZMod 2,
      ∀ O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m),
        reorderL2 b bm Λ matter τ r r' * O * reorderL2 b bm Λ matter τ r r' =
          signOp (fun k ↦ reorderExponent (vertexParity (E := E) (κ := κ) q μ₀) (rankRel E r)
            (rankRel E r') k + ∑ s, g s (k s)) * O *
          signOp (fun k ↦ reorderExponent (vertexParity (E := E) (κ := κ) q μ₀) (rankRel E r)
            (rankRel E r') k + ∑ s, g s (k s)) := by
  obtain ⟨c, g, hc, hg⟩ := exists_orderValue_eq_sign (E := E) (κ := κ)
    (string_value_mul_self hF.string_apply hF.mul_self) μ₀ r r'
  have h1 : reorderL2 b bm Λ matter τ r r' = c • signOp (fun k : E ⊕ V → κ × m ↦ reorderExponent
      (vertexParity (E := E) (κ := κ) q μ₀) (rankRel E r) (rankRel E r') k + ∑ s, g s (k s)) := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun k ↦ ?_)
    rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, hg, mul_assoc]
    change _ = c * signOp _ ψ k
    rw [signOp_apply]
  refine ⟨g, fun O ↦ ?_⟩
  rw [h1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]

/-- **The change of the order maps the even operators of a set of links and vertices in one order to
those in the other order.** -/
theorem reorderL2_conj_mem_evenNet (hF : IsFermionMatter bm matter τ q) (μ₀ : m) (r r' : V ↪ ℕ)
    {S : Finset (E ⊕ V)} {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hO : O ∈ (evenNet (E := E) κ q μ₀ r).region S) :
    reorderL2 b bm Λ matter τ r r' * O * reorderL2 b bm Λ matter τ r r' ∈
      (evenNet (E := E) κ q μ₀ r').region S := by
  obtain ⟨g, hg⟩ := exists_reorderL2_conj (b := b) (Λ := Λ) (E := E) hF μ₀ r r'
  rw [hg]
  have h1 : IsOddOrder (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀) (rankRel E r) :=
    letI := rankOrder r
    isOddOrder_vertexParity q μ₀
  have h2 : IsOddOrder (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀) (rankRel E r') :=
    letI := rankOrder r'
    isOddOrder_vertexParity q μ₀
  exact signOp_conj_mem_fermionRegion h1 h2 hO g

end MatterSites

end YangMills

end LGT

end
