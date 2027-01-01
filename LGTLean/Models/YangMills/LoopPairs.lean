/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Models.YangMills.LoopStates
import LGTLean.Realization.AdjointFlux

/-!
# Two Wilson loops on the state without flux

Let two Wilson loops `W_l`, `W_{l'}` along different links each act on the state without flux `1`,
for a gauge group whose generators span the traceless matrices, such as `SU(N)`.

* On a link that lies in one of them the state `W_l W_{l'} 1` has the electric energy of the
  defining representation; on a link that lies in neither of them there is no flux
  (`LGT.YangMills.IsLinkBasis.loopOperator_support_mem`,
  `LGT.YangMills.IsLinkBasis.loopOperator_support_notMem`).
* On a link that they follow in opposite directions there is no flux, or that of the adjoint
  representation, with the electric energy `N`
  (`LGT.YangMills.IsLinkBasis.loopOperator_mul_support_both`). The part without flux on this link is
  `1 / N` times the state of the loop around both
  (`LGT.YangMills.IsLinkBasis.cut_loopOperator_mul`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-! ### One link in a given function -/

open Classical in
/-- The state with the function `f` on the link `e` and the basis functions `y` on the others. -/
def linkKet (b : Module.Basis κ ℂ (Space D)) (y : 𝔼 → κ) (e : 𝔼) :
    Space D →ₗ[ℂ] ConfigL2 𝔼 κ :=
  b.constr ℂ fun k ↦ ketL2 (Function.update y e k)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem linkKet_basis (y : 𝔼 → κ) (e : 𝔼) : linkKet b y e (b (y e)) = ketL2 y := by
  classical
  rw [linkKet, b.constr_basis]
  convert rfl
  exact (Function.update_eq_self e y).symm

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem linkKet_apply_ne_zero {y : 𝔼 → κ} {e : 𝔼} {f : Space D} {x : 𝔼 → κ}
    (hx : linkKet b y e f x ≠ 0) : b.repr f (x e) ≠ 0 ∧ ∀ s ≠ e, x s = y s := by
  classical
  rw [linkKet, b.constr_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at hx
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply] at hk
  have h1 : x = Function.update y e k := by
    by_contra h
    rw [ite_eq_right (by convert h)] at hk
    exact hk (smul_zero _)
  refine ⟨?_, fun s hs ↦ by rw [h1, Function.update_of_ne hs]⟩
  rw [h1, Function.update_self]
  exact fun h ↦ hk (by rw [h, zero_smul])

variable (hb : IsLinkBasis μ hD hU T b ev o c)

include hb

theorem IsLinkBasis.linkOperator_linkKet (t : 𝔼 × Bool) (i j : n) (y : 𝔼 → κ) (f : Space D) :
    hb.linkOperator t i j (linkKet b y t.1 f) = linkKet b y t.1 (stepMatrix D t.2 i j f) := by
  classical
  have h1 : (hb.linkOperator t i j).toLinearMap ∘ₗ linkKet b y t.1 =
      linkKet b y t.1 ∘ₗ stepMatrix D t.2 i j := b.ext fun k ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, linkKet, b.constr_basis, b.constr_apply]
    refine (siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) t.1 i j _).trans ?_
    rw [Function.update_self]
    exact Finsupp.sum_congr fun m _ ↦ by rw [Function.update_idem]
  exact LinearMap.congr_fun h1 f

/-- The link variables commute. -/
theorem IsLinkBasis.commute_linkOperator (t t' : 𝔼 × Bool) (i j k m : n) :
    Commute (hb.linkOperator t i j) (hb.linkOperator t' k m) := by
  classical
  by_cases h : t.1 = t'.1
  · refine ext_ketL2 fun y ↦ ?_
    change hb.linkOperator t i j (hb.linkOperator t' k m (ketL2 y)) =
      hb.linkOperator t' k m (hb.linkOperator t i j (ketL2 y))
    have h1 := hb.linkOperator_linkKet t' k m y (b (y t'.1))
    have h2 := hb.linkOperator_linkKet t i j y (b (y t.1))
    rw [linkKet_basis] at h1 h2
    have h3 := hb.linkOperator_linkKet t i j y (stepMatrix D t'.2 k m (b (y t'.1)))
    have h4 := hb.linkOperator_linkKet t' k m y (stepMatrix D t.2 i j (b (y t.1)))
    rw [h1, h2]
    rw [h] at h3 ⊢
    rw [h] at h4
    rw [h3, h4]
    congr 1
    have h5 : ∀ (r : Bool) (i j : n), ∃ f : Space D, ∀ f', stepMatrix D r i j f' = f * f' := by
      rintro (_ | _) i j
      · exact ⟨coeff D i j, fun f' ↦ rfl⟩
      · exact ⟨coeffInv D i j, fun f' ↦ rfl⟩
    obtain ⟨f, hf⟩ := h5 t.2 i j
    obtain ⟨f', hf'⟩ := h5 t'.2 k m
    rw [hf, hf', hf, hf']
    exact mul_left_comm _ _ _
  · exact (configNet 𝔼 κ).commute_of_disjoint (Finset.disjoint_singleton.2 h)
      (siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i j)
      (siteOperator_mem (hb.isIsometricMatrix t'.2) t'.1 k m)

theorem IsLinkBasis.commute_linkOperator_lineOperator (t : 𝔼 × Bool) (l : List (𝔼 × Bool))
    (i j k m : n) : Commute (hb.linkOperator t i j) (hb.lineOperator l k m) := by
  induction l generalizing k with
  | nil =>
    rw [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [Commute.one_right _, Commute.zero_right _]
  | cons s l ih =>
    rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun p _ ↦ (hb.commute_linkOperator t s i j k p).mul_right (ih p)

theorem IsLinkBasis.commute_lineOperator (l l' : List (𝔼 × Bool)) (i j k m : n) :
    Commute (hb.lineOperator l i j) (hb.lineOperator l' k m) := by
  induction l generalizing i with
  | nil =>
    rw [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [Commute.one_left _, Commute.zero_left _]
  | cons s l ih =>
    rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Commute.sum_left _ _ _ fun p _ ↦
      (hb.commute_linkOperator_lineOperator s l' i p k m).mul_left (ih p)

/-- **The Wilson loops commute.** -/
theorem IsLinkBasis.commute_loopOperator (l l' : List (𝔼 × Bool)) :
    Commute (hb.loopOperator l) (hb.loopOperator l') :=
  Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    hb.commute_lineOperator l l' i i j j

/-! ### The flux of the product of two loops -/

omit hb in
/-- An operator on other links does not change the flux of a link. -/
theorem support_of_region {S : Finset 𝔼} {e : 𝔼} (he : e ∉ S)
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hA : A ∈ (configNet 𝔼 κ).region S) {P : κ → Prop}
    {ψ : ConfigL2 𝔼 κ} (hψ : ∀ x, ψ x ≠ 0 → P (x e)) {x : 𝔼 → κ} (hx : A ψ x ≠ 0) : P (x e) := by
  classical
  obtain ⟨y, h1, h2⟩ := exists_ne_zero_of_apply_ne_zero hx
  obtain ⟨h3, -⟩ := mem_configNet_region_iff.1 hA
  have h4 : x e = y e := by
    by_contra h
    exact h1 (h3 x y ⟨e, he, h⟩)
  rw [h4]
  exact hψ y h2

omit hb in
theorem notMem_toFinset_of {e : 𝔼} [DecidableEq 𝔼] {l : List (𝔼 × Bool)}
    (he : e ∉ l.map Prod.fst) : e ∉ (l.map Prod.fst).toFinset :=
  fun h ↦ he (List.mem_toFinset.1 h)

theorem IsLinkBasis.lineOperator_mem_toFinset [DecidableEq 𝔼] (l : List (𝔼 × Bool)) (i j : n) :
    hb.lineOperator l i j ∈ (configNet 𝔼 κ).region (l.map Prod.fst).toFinset :=
  hb.lineOperator_mem (fun _ hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) i j

/-- **A loop creates one quantum of flux on each of its links without flux.** -/
theorem IsLinkBasis.loopOperator_support_mem {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) {ψ : ConfigL2 𝔼 κ}
    (hψ : ∀ x, ψ x ≠ 0 → x e = o) {x : 𝔼 → κ} (hx : hb.loopOperator l ψ x ≠ 0) :
    ev (x e) = C := by
  classical
  obtain ⟨t, l', rfl, ht, h⟩ := hb.exists_loopOperator_eq_cons hl he
  rw [h, hb.loopOperator_cons, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply] at hx
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨y, h1, h2⟩ := exists_ne_zero_of_apply_ne_zero (A := hb.linkOperator t p.1 p.2)
    (φ := hb.lineOperator l' p.2 p.1 ψ) hp
  have h3 : y t.1 = o := support_of_region (P := fun k ↦ k = o) (notMem_toFinset_of ht)
    (hb.lineOperator_mem_toFinset l' p.2 p.1) hψ h2
  have h4 := hb.linkOperator_linkKet t p.1 p.2 y (b (y t.1))
  rw [linkKet_basis] at h4
  rw [h4] at h1
  have h5 := (linkKet_apply_ne_zero h1).1
  rw [h3] at h5
  exact hb.ev_eq_of_repr_stepMatrix_vacuum hC h5

theorem IsLinkBasis.loopOperator_support_notMem {l : List (𝔼 × Bool)} {e : 𝔼}
    (he : e ∉ l.map Prod.fst) {P : κ → Prop} {ψ : ConfigL2 𝔼 κ} (hψ : ∀ x, ψ x ≠ 0 → P (x e))
    {x : 𝔼 → κ} (hx : hb.loopOperator l ψ x ≠ 0) : P (x e) := by
  classical
  exact support_of_region (notMem_toFinset_of he)
    (hb.loopOperator_mem fun _ hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) hψ hx

variable [Nonempty n] [DecidableEq ι']

/-- **Two opposite steps on a link without flux**: the constant part, and a part with the electric
energy `N` of the adjoint representation. -/
theorem IsLinkBasis.exists_stepMatrix_pair (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (s : Bool) (i j k m : n) :
    ∃ f : Space D, casimir T f = (Fintype.card n : ℂ) • f ∧
      stepMatrix D s i j (stepMatrix D (!s) k m (b o)) =
        ((if i = m ∧ j = k then (1 : ℂ) else 0) / Fintype.card n) • b o + f := by
  obtain ⟨r, hr⟩ := hb.vacuum
  rw [Algebra.algebraMap_eq_smul_one] at hr
  cases s with
  | false =>
    refine ⟨r • (coeff D i j * coeffInv D k m -
      ((if i = m ∧ j = k then (1 : ℂ) else 0) / Fintype.card n) • 1), ?_, ?_⟩
    · rw [map_smul, casimir_coeff_mul_coeffInv_sub hT hD0, smul_comm]
    · change linkU D i j (linkUrev D k m (b o)) = _
      rw [linkUrev_apply, linkU_apply, hr, mul_smul_comm, mul_one, mul_smul_comm, smul_sub,
        smul_smul, smul_smul, mul_comm r]
      abel
  | true =>
    refine ⟨r • (coeff D k m * coeffInv D i j -
      ((if k = j ∧ m = i then (1 : ℂ) else 0) / Fintype.card n) • 1), ?_, ?_⟩
    · rw [map_smul, casimir_coeff_mul_coeffInv_sub hT hD0, smul_comm]
    · change linkUrev D i j (linkU D k m (b o)) = _
      have h1 : (if i = m ∧ j = k then (1 : ℂ) else 0) = if k = j ∧ m = i then 1 else 0 :=
        if_congr ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩ rfl rfl
      rw [linkU_apply, linkUrev_apply, hr, mul_smul_comm, mul_one, mul_smul_comm, smul_sub,
        smul_smul, smul_smul, mul_comm r, h1, mul_comm (coeffInv D i j)]
      abel

omit [Nonempty n] [DecidableEq ι'] in
/-- Moving two steps on a link past the entries on the two remaining paths. -/
theorem IsLinkBasis.two_steps_linkKet {e : 𝔼} {s t : Bool} {l l' : List (𝔼 × Bool)}
    (y : 𝔼 → κ) (i j k u v m : n) :
    (hb.linkOperator (e, s) i j * hb.lineOperator l j k *
      (hb.linkOperator (e, t) u v * hb.lineOperator l' v m)) (ketL2 y) =
      hb.lineOperator l j k (hb.lineOperator l' v m
        (linkKet b y e (stepMatrix D s i j (stepMatrix D t u v (b (y e)))))) := by
  have h1 : hb.linkOperator (e, s) i j * hb.lineOperator l j k *
      (hb.linkOperator (e, t) u v * hb.lineOperator l' v m) =
      hb.lineOperator l j k * hb.lineOperator l' v m *
        (hb.linkOperator (e, s) i j * hb.linkOperator (e, t) u v) := by
    have h2 := hb.commute_linkOperator_lineOperator (e, s) l i j j k
    have h3 := hb.commute_linkOperator_lineOperator (e, t) l' u v v m
    have h4 := hb.commute_linkOperator_lineOperator (e, s) l' i j v m
    rw [h2.eq, h3.eq, mul_assoc, ← mul_assoc (hb.linkOperator (e, s) i j), h4.eq]
    simp only [mul_assoc]
  have h5 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y)) h1
  refine h5.trans ?_
  change hb.lineOperator l j k (hb.lineOperator l' v m
    (hb.linkOperator (e, s) i j (hb.linkOperator (e, t) u v (ketL2 y)))) = _
  have h6 := hb.linkOperator_linkKet (e, t) u v y (b (y e))
  rw [linkKet_basis] at h6
  rw [h6]
  exact congrArg _ (congrArg _ (hb.linkOperator_linkKet (e, s) i j y _))

omit [Nonempty n] [DecidableEq ι'] in
/-- The product of two loops through a common link, by the entries on it. -/
theorem IsLinkBasis.loopOperator_cons_mul_cons {e : 𝔼} {s t : Bool} {l l' : List (𝔼 × Bool)}
    (y : 𝔼 → κ) :
    hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, t) :: l') (ketL2 y)) =
      ∑ p : n × n, ∑ q : n × n, hb.lineOperator l p.2 p.1 (hb.lineOperator l' q.2 q.1
        (linkKet b y e (stepMatrix D s p.1 p.2 (stepMatrix D t q.1 q.2 (b (y e)))))) := by
  rw [hb.loopOperator_cons, hb.loopOperator_cons, _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [_root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact hb.two_steps_linkKet (e := e) (s := s) (t := t) (l := l) (l' := l')
    y p.1 p.2 p.1 q.1 q.2 q.1

/-- **Two loops in opposite directions on a link**: without flux on this link, or with that of the
adjoint representation. -/
theorem IsLinkBasis.loopOperator_mul_support_both (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : 𝔼} {s : Bool} {l l' : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hl' : e ∉ l'.map Prod.fst) {x : 𝔼 → κ}
    (hx : hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, !s) :: l') (ketL2 fun _ ↦ o)) x ≠
      0) : x e = o ∨ ev (x e) = Fintype.card n := by
  classical
  rw [hb.loopOperator_cons_mul_cons, lp.coeFn_sum, Finset.sum_apply] at hx
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  rw [lp.coeFn_sum, Finset.sum_apply] at hp
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  refine support_of_region (P := fun k ↦ k = o ∨ ev k = Fintype.card n) (notMem_toFinset_of hl)
    (hb.lineOperator_mem_toFinset l _ _) (fun y hy ↦ support_of_region
      (P := fun k ↦ k = o ∨ ev k = Fintype.card n) (notMem_toFinset_of hl')
      (hb.lineOperator_mem_toFinset l' _ _) (fun z hz ↦ ?_) hy) hq
  have h1 := (linkKet_apply_ne_zero hz).1
  obtain ⟨f, hf, h2⟩ := hb.exists_stepMatrix_pair hT hD0 s p.1 p.2 q.1 q.2
  rw [h2, map_add, map_smul, b.repr_self, Finsupp.add_apply, Finsupp.smul_apply] at h1
  by_cases hzo : z e = o
  · exact .inl hzo
  · rw [Finsupp.single_eq_of_ne hzo, smul_zero, zero_add] at h1
    exact .inr (eq_of_repr_ne_zero_of_eigen b hb.casimir_eq (C := Fintype.card n)
      (by exact_mod_cast hf) h1)

/-- **The part without flux on a common link** of two loops in opposite directions is `1 / N` times
the state of the loop around both. -/
theorem IsLinkBasis.cut_loopOperator_mul (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : 𝔼} {s : Bool} {l l' : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hl' : e ∉ l'.map Prod.fst) :
    cut {x : 𝔼 → κ | x e = o}
        (hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, !s) :: l') (ketL2 fun _ ↦ o))) =
      (Fintype.card n : ℂ)⁻¹ • hb.loopOperator (l ++ l') (ketL2 fun _ ↦ o) := by
  classical
  set U : Set (𝔼 → κ) := {x | x e = o} with hU'
  have hU : ∀ {S : Finset 𝔼}, e ∉ S → ∀ {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ},
      A ∈ (configNet 𝔼 κ).region S → ∀ ψ, cut U (A ψ) = A (cut U ψ) := fun hS A hA ψ ↦
    LocalCutoff.cut_apply_comm hA (fun x y h ↦ by
      change x e = o ↔ y e = o
      rw [h e hS]) ψ
  have hv : cut U (ketL2 fun _ ↦ o : ConfigL2 𝔼 κ) = ketL2 fun _ ↦ o :=
    lp.ext (funext fun x ↦ by
      by_cases hx : x ∈ U
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx, ketL2_apply, ite_eq_right fun h ↦ hx (by rw [h]; rfl)])
  -- the link
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ p q : n × n, cut U (linkKet b (fun _ ↦ o) e (stepMatrix D s p.1 p.2
      (stepMatrix D (!s) q.1 q.2 (b o)))) = ((if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0) /
        Fintype.card n) • ketL2 fun _ ↦ o := fun p q ↦ by
    obtain ⟨f, hf, h2⟩ := hb.exists_stepMatrix_pair hT hD0 s p.1 p.2 q.1 q.2
    have h3 : cut U (linkKet b (fun _ ↦ o) e f) = 0 := lp.ext (funext fun x ↦ by
      by_cases hx : x ∈ U
      · rw [cut_apply_of_mem hx]
        by_contra h4
        have h5 := eq_of_repr_ne_zero_of_eigen b hb.casimir_eq (C := Fintype.card n)
          (by exact_mod_cast hf) (linkKet_apply_ne_zero h4).1
        rw [show x e = o from hx, hb.ev_vacuum] at h5
        exact hN h5.symm
      · rw [cut_apply_of_notMem hx]; rfl)
    have h4 : linkKet b (fun _ : 𝔼 ↦ o) e (b o) = ketL2 fun _ ↦ o := linkKet_basis _ _
    rw [h2, map_add, map_smul, h4, map_add, map_smul, hv, h3, add_zero]
  rw [hb.loopOperator_cons_mul_cons, map_sum]
  simp only [map_sum]
  have h5 : ∀ p q : n × n, cut U (hb.lineOperator l p.2 p.1 (hb.lineOperator l' q.2 q.1
      (linkKet b (fun _ ↦ o) e (stepMatrix D s p.1 p.2 (stepMatrix D (!s) q.1 q.2 (b o)))))) =
      if q = (p.2, p.1) then (Fintype.card n : ℂ)⁻¹ • hb.lineOperator l p.2 p.1
        (hb.lineOperator l' p.1 p.2 (ketL2 fun _ ↦ o)) else 0 := fun p q ↦ by
    rw [hU (notMem_toFinset_of hl) (hb.lineOperator_mem_toFinset l _ _),
      hU (notMem_toFinset_of hl') (hb.lineOperator_mem_toFinset l' _ _), h1, map_smul, map_smul]
    by_cases hq : q = (p.2, p.1)
    · rw [ite_eq_left hq, hq, ite_eq_left ⟨rfl, rfl⟩, one_div]
    · rw [ite_eq_right hq, ite_eq_right fun h ↦ hq (Prod.ext h.2.symm h.1.symm), zero_div,
        zero_smul]
  simp only [h5, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.smul_sum]
  congr 1
  have h6 : hb.lineOperator (l ++ l') = hb.lineOperator l * hb.lineOperator l' := by
    rw [lineOperator, List.map_append, List.prod_append, lineOperator, lineOperator]
  rw [loopOperator, h6, Matrix.trace, _root_.sum_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, _root_.sum_apply]
  rfl

end YangMills

end LGT

end
