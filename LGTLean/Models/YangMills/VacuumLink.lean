/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteVariance
import LGTLean.Reduction.LocalCutoff

/-!
# A Wilson loop on states in which one of its links has no electric flux

Let `D` be a continuous unitary representation of a compact group, of dimension `N`, with scalar
commutant and without invariant vectors, such as the defining representation of `SU(N)`, `N ≥ 2`.
Let `W = tr D(U_{e₁}^{±1} U_{e₂}^{±1} ⋯)` be the Wilson loop of a list of different links, and let
`x` be a vector in which one of these links is in the state `o` without flux. Then

* `‖W x‖ = ‖x‖` (`LGT.YangMills.IsLinkBasis.norm_loopOperator_of_vacuum`), in place of the general
  bound `N ‖x‖`: `x` does not depend on the variable `U_e`, and `∫ |tr (U_e A)|² dU_e = 1` for a
  unitary matrix `A` that does not depend on `U_e`;
* the link carries flux in `W x`
  (`LGT.YangMills.IsLinkBasis.loopOperator_apply_eq_zero_of_vacuum`), because `∫ D(U_e) dU_e = 0`.

So the magnetic term `β W + β̄ W†` of a plaquette has norm `2 |β|` instead of `2 N |β|` as soon as
one of its links is in the vacuum. This is used for the gap at strong coupling in
`LGTLean/Models/YangMills/FillingCoupling.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped InnerProductSpace Matrix lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {𝔼 : Type*}

/-- An operator on one site between states in which this site is in the state `o` is a number. -/
theorem cut_mul_cut_of_mem {e : 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region {e}) (ψ : ConfigL2 𝔼 κ) :
    cut {y : 𝔼 → κ | y e = o} (O (cut {y | y e = o} ψ)) =
      O (ketL2 fun _ ↦ o) (fun _ ↦ o) • cut {y | y e = o} ψ := by
  classical
  set U : Set (𝔼 → κ) := {y | y e = o}
  obtain ⟨h1, h2⟩ := mem_configNet_region_iff.1 hO
  have key : cut U ∘L O ∘L cut U = O (ketL2 fun _ ↦ o) (fun _ ↦ o) • cut U :=
    ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
      change cut U (O (cut U (ketL2 y))) x = _ * cut U (ketL2 y) x
      have hy : cut U (ketL2 y) = if y ∈ U then ketL2 y else 0 := lp.ext (funext fun z ↦ by
        by_cases hz : z ∈ U
        · rw [cut_apply_of_mem hz]
          split_ifs with h
          · rfl
          · rw [ketL2_apply, ite_eq_right (by rintro rfl; exact h hz)]
            rfl
        · rw [cut_apply_of_notMem hz]
          split_ifs with h
          · rw [ketL2_apply, ite_eq_right (by rintro rfl; exact hz h)]
          · rfl)
      by_cases hx : x ∈ U
      · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, hy]
        by_cases hyU : y ∈ U
        · rw [ite_eq_left hyU, ketL2_apply]
          by_cases hxy : x = y
          · subst hxy
            rw [ite_eq_left rfl, mul_one]
            exact h2 _ _ _ _ (fun e' he' ↦ by rw [Finset.mem_singleton.1 he']; exact hx)
              (fun e' he' ↦ by rw [Finset.mem_singleton.1 he']; exact hx) (fun _ _ ↦ rfl)
              fun _ _ ↦ rfl
          · rw [ite_eq_right hxy, mul_zero]
            obtain ⟨e', he'⟩ := Function.ne_iff.1 hxy
            refine h1 x y ⟨e', fun h ↦ he' ?_, he'⟩
            rw [Finset.mem_singleton.1 h]
            exact hx.trans hyU.symm
        · rw [ite_eq_right hyU, map_zero, lp.coeFn_zero, Pi.zero_apply, ketL2_apply,
            ite_eq_right (by rintro rfl; exact hyU hx), mul_zero]
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, mul_zero])
  exact congrArg (fun X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ X ψ) key

variable (hb : IsLinkBasis μ hD hU T b ev o c)

/-- **The Wilson loop does not depend on the first link**, for different links. -/
theorem IsLinkBasis.loopOperator_append_comm {l l' : List (𝔼 × Bool)}
    (h : ∀ t ∈ l, ∀ t' ∈ l', t.1 ≠ t'.1) :
    hb.loopOperator (l ++ l') = hb.loopOperator (l' ++ l) := by
  classical
  have hdis : Disjoint (l.map Prod.fst).toFinset (l'.map Prod.fst).toFinset :=
    Finset.disjoint_left.2 fun e he he' ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      obtain ⟨t', ht', h1⟩ := List.mem_map.1 (List.mem_toFinset.1 he')
      exact h t ht t' ht' h1.symm
  have hc : ∀ i j k m, Commute (hb.lineOperator l i j) (hb.lineOperator l' k m) := fun i j k m ↦
    (configNet 𝔼 κ).commute_of_disjoint hdis
      (hb.lineOperator_mem (fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) i j)
      (hb.lineOperator_mem (fun t ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht)) k m)
  have h1 : ∀ l₁ l₂ : List (𝔼 × Bool),
      hb.lineOperator (l₁ ++ l₂) = hb.lineOperator l₁ * hb.lineOperator l₂ := fun l₁ l₂ ↦ by
    rw [lineOperator, List.map_append, List.prod_append, lineOperator, lineOperator]
  rw [loopOperator, loopOperator, h1, h1, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hc _ _ _ _).eq

/-- The list of a loop can be rotated to begin with any of its links. -/
theorem IsLinkBasis.exists_loopOperator_eq_cons {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) :
    ∃ (t : 𝔼 × Bool) (l' : List (𝔼 × Bool)), t.1 = e ∧ t.1 ∉ l'.map Prod.fst ∧
      hb.loopOperator l = hb.loopOperator (t :: l') := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ht
  rw [List.map_append, List.map_cons, List.nodup_append] at hl
  obtain ⟨-, h2, h3⟩ := hl
  rw [List.nodup_cons] at h2
  refine ⟨t, l₂ ++ l₁, rfl, fun h ↦ ?_, ?_⟩
  · rw [List.map_append, List.mem_append] at h
    exact h.elim h2.1 fun h ↦ h3 _ h _ List.mem_cons_self rfl
  · refine hb.loopOperator_append_comm fun s hs s' hs' ↦ ?_
    exact h3 _ (List.mem_map_of_mem hs) _ (by
      rw [← List.map_cons]
      exact List.mem_map_of_mem hs')

variable [μ.IsMulLeftInvariant]

/-- The case of `LGT.YangMills.IsLinkBasis.norm_loopOperator_of_vacuum` in which the first link is
in the vacuum. -/
private theorem IsLinkBasis.norm_loopOperator_cons [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {t : 𝔼 × Bool} {l : List (𝔼 × Bool)} (ht : t.1 ∉ l.map Prod.fst) {x : ConfigL2 𝔼 κ}
    (hx : cut {y : 𝔼 → κ | y t.1 = o} x = x) : ‖hb.loopOperator (t :: l) x‖ = ‖x‖ := by
  classical
  set U : Set (𝔼 → κ) := {y | y t.1 = o} with hUdef
  have hS : ∀ i j, hb.linkOperator t i j ∈ (configNet 𝔼 κ).region {t.1} := fun i j ↦
    siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i j
  -- the other links do not change the state of the first link
  have hR : ∀ i j, cut U (hb.lineOperator l i j x) = hb.lineOperator l i j x := fun i j ↦ by
    have h1 := cut_apply_comm (S := (l.map Prod.fst).toFinset) (U := U)
      (hb.lineOperator_mem (fun s hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) i j)
      (fun y y' h ↦ by
        change y t.1 = o ↔ y' t.1 = o
        rw [h t.1 fun h' ↦ ht (List.mem_toFinset.1 h')]) x
    rw [h1, hx]
  have hterm : ∀ p q : n × n,
      ⟪(hb.linkOperator t p.1 p.2 * hb.lineOperator l p.2 p.1) x,
        (hb.linkOperator t q.1 q.2 * hb.lineOperator l q.2 q.1) x⟫_ℂ =
      if p = q then (Fintype.card n : ℂ)⁻¹ * (‖hb.lineOperator l p.2 p.1 x‖ ^ 2 : ℝ) else 0 :=
    fun p q ↦ by
    have h1 : ⟪(hb.linkOperator t p.1 p.2 * hb.lineOperator l p.2 p.1) x,
        (hb.linkOperator t q.1 q.2 * hb.lineOperator l q.2 q.1) x⟫_ℂ =
        ⟪hb.lineOperator l p.2 p.1 x, (star (hb.linkOperator t p.1 p.2) *
          hb.linkOperator t q.1 q.2) (hb.lineOperator l q.2 q.1 x)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (hb.linkOperator t p.1 p.2) _ _).symm
    have hsa : ∀ u v : ConfigL2 𝔼 κ, ⟪cut U u, v⟫_ℂ = ⟪u, cut U v⟫_ℂ := fun u v ↦ by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ U
      · rw [cut_apply_of_mem hy, cut_apply_of_mem hy]
      · rw [cut_apply_of_notMem hy, cut_apply_of_notMem hy, inner_zero_left, inner_zero_right]
    have h2 := cut_mul_cut_of_mem (o := o)
      (mul_mem (star_mem_configNet_region (hS p.1 p.2)) (hS q.1 q.2)) (hb.lineOperator l q.2 q.1 x)
    have h3 : (star (hb.linkOperator t p.1 p.2) * hb.linkOperator t q.1 q.2)
        (ketL2 fun _ ↦ o) (fun _ ↦ o) = if p = q then (Fintype.card n : ℂ)⁻¹ else 0 := by
      rw [star_mul_apply_ketL2, hb.inner_linkOperator_ketL2, ite_eq_left fun _ _ ↦ rfl,
        hb.basisInner_stepMatrix_stepMatrix hcomm t.2]
      exact if_congr Prod.ext_iff.symm rfl rfl
    rw [← hUdef, hR, h3] at h2
    rw [h1, ← hR p.2 p.1, hsa, h2, inner_smul_right]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, ite_eq_left rfl, hR, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    · rw [ite_eq_right hpq, ite_eq_right hpq, zero_mul]
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : ⟪hb.loopOperator (t :: l) x, hb.loopOperator (t :: l) x⟫_ℂ = (‖x‖ ^ 2 : ℝ) := by
    rw [hb.loopOperator_cons, _root_.sum_apply, sum_inner]
    simp only [inner_sum, hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [← Complex.ofReal_sum, hb.sum_norm_sq_lineOperator]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    push_cast
    rw [inv_mul_cancel_left₀ hN]
  have h3 : ‖hb.loopOperator (t :: l) x‖ ^ 2 = ‖x‖ ^ 2 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (congrArg Complex.re h2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- **A Wilson loop is an isometry on the states in which one of its links has no flux**, if the
links are different and the commutant of the representation is the scalars. -/
theorem IsLinkBasis.norm_loopOperator_of_vacuum [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst)
    {x : ConfigL2 𝔼 κ} (hx : ∀ y, x y ≠ 0 → y e = o) : ‖hb.loopOperator l x‖ = ‖x‖ := by
  obtain ⟨t, l', rfl, ht, h⟩ := hb.exists_loopOperator_eq_cons hl he
  rw [h]
  refine hb.norm_loopOperator_cons hcomm ht (lp.ext (funext fun y ↦ ?_))
  by_cases hy : y t.1 = o
  · exact cut_apply_of_mem hy x
  · rw [cut_apply_of_notMem hy]
    exact (not_not.1 fun h0 ↦ hy (hx y h0)).symm

/-- **A Wilson loop excites every link of its path that has no flux**, if the links are different
and the representation has no invariant vectors. -/
theorem IsLinkBasis.loopOperator_apply_eq_zero_of_vacuum
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) {x y : 𝔼 → κ} (hx : x e = o)
    (hy : y e = o) : hb.loopOperator l (ketL2 y) x = 0 := by
  classical
  obtain ⟨t, l', rfl, ht, h⟩ := hb.exists_loopOperator_eq_cons hl he
  set U : Set (𝔼 → κ) := {y | y t.1 = o} with hUdef
  have hyU : cut U (ketL2 y) = ketL2 y := lp.ext (funext fun z ↦ by
    by_cases hz : z ∈ U
    · exact cut_apply_of_mem hz _
    · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right (by rintro rfl; exact hz hy)])
  rw [h, hb.loopOperator_cons, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h1 := cut_apply_comm (S := (l'.map Prod.fst).toFinset) (U := U)
    (hb.lineOperator_mem (fun s hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) p.2 p.1)
    (fun y y' h ↦ by
      change y t.1 = o ↔ y' t.1 = o
      rw [h t.1 fun h' ↦ ht (List.mem_toFinset.1 h')]) (ketL2 y)
  rw [hyU] at h1
  have h2 := cut_mul_cut_of_mem (o := o)
    (siteOperator_mem (hb.isIsometricMatrix t.2) t.1 p.1 p.2) (hb.lineOperator l' p.2 p.1 (ketL2 y))
  have h3 : siteOperator (hb.isIsometricMatrix t.2) t.1 p.1 p.2 (ketL2 fun _ : 𝔼 ↦ o)
      (fun _ ↦ o) = 0 := by
    refine (siteOperator_apply (hb.isIsometricMatrix t.2) t.1 p.1 p.2 fun _ _ ↦ rfl).trans ?_
    have h2 := hb.basisInner_stepMatrix_vacuum hinv t.2 p.1 p.2
    rwa [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul]
      at h2
  rw [h3, zero_smul, ← hUdef, h1] at h2
  have h4 := congrArg (fun f : ConfigL2 𝔼 κ ↦ f x) h2
  exact (cut_apply_of_mem (show x ∈ U from hx) _).symm.trans h4

/-- **The magnetic term on states in which one of its links has no flux**: its norm is at most
`2 |β|`. -/
theorem IsLinkBasis.norm_magneticOperator_of_vacuum_le [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (β : ℂ) {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup) {e : 𝔼}
    (he : e ∈ l.map Prod.fst) {x : ConfigL2 𝔼 κ} (hx : ∀ y, x y ≠ 0 → y e = o) :
    ‖hb.magneticOperator β l x‖ ≤ 2 * ‖β‖ * ‖x‖ := by
  have h1 : (reverseSteps l).map Prod.fst = (l.map Prod.fst).reverse := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    rfl
  have h2 := hb.norm_loopOperator_of_vacuum hcomm hl he hx
  have h3 := hb.norm_loopOperator_of_vacuum hcomm (l := reverseSteps l)
    (by rw [h1]; exact List.nodup_reverse.2 hl) (by rw [h1]; exact List.mem_reverse.2 he) hx
  rw [magneticOperator, _root_.add_apply, _root_.smul_apply, _root_.smul_apply]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, norm_star, h2, h3]
  ring

/-- The magnetic term excites every link of its plaquette that has no flux. -/
theorem IsLinkBasis.magneticOperator_apply_eq_zero_of_vacuum
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (β : ℂ) {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) {x y : 𝔼 → κ} (hx : x e = o)
    (hy : y e = o) : hb.magneticOperator β l (ketL2 y) x = 0 := by
  have h1 : (reverseSteps l).map Prod.fst = (l.map Prod.fst).reverse := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    rfl
  have h2 := hb.loopOperator_apply_eq_zero_of_vacuum hinv hl he hx hy
  have h3 := hb.loopOperator_apply_eq_zero_of_vacuum hinv (l := reverseSteps l)
    (by rw [h1]; exact List.nodup_reverse.2 hl) (by rw [h1]; exact List.mem_reverse.2 he) hx hy
  change β * hb.loopOperator l (ketL2 y) x + star β * hb.loopOperator (reverseSteps l) (ketL2 y) x =
    0
  rw [h2, h3, mul_zero, mul_zero, add_zero]

end YangMills

end LGT

end
