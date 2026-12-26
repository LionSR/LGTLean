/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringEnergy

/-!
# The bare string of flux between two static charges

The sum of the configurations `LGT.YangMills.MatterSites.stringConfig` over the colours of the
vertices between `x` and `y`, with fixed colours `a` at `x` and `c` at `y`, is a state of the sector
of the two static charges, and so is every combination of them for given vectors of colours at the
ends (`LGT.YangMills.MatterSites.isStringState_endsVector`). It is the matrix
element `(a, c)` of the product of the link variables between `x` and `y`, up to a factor and the
complex conjugation of the representation basis. So a unit vector of the sector with the energies of
the reference exists (`LGT.YangMills.MatterSites.exists_unit_stringState`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Fin (L + 1) → Matter D (Module.End ℂ Mm)}
  {A : ι} {x y : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : Fin (L + 1) → m} {a c : d A}

variable (L o μ₀ μ x y a c) in
/-- **The bare string**, not normalized. -/
def stringVector : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) :=
  ∑ k : {v // v ∈ Finset.Ioo x y} → d A, ketL2 (stringConfig L o μ₀ μ x y a c k)

theorem stringVector_ne_zero : stringVector L x y o μ₀ μ a c ≠ 0 := by
  classical
  intro h
  let k₀ : {v // v ∈ Finset.Ioo x y} → d A := fun _ ↦ a
  let z := stringConfig L o μ₀ μ x y a c k₀
  have h1 : (stringVector L x y o μ₀ μ a c z).re = 0 := by rw [h]; rfl
  rw [stringVector, lp.coeFn_sum, Finset.sum_apply, Complex.re_sum] at h1
  have h2 : ∀ k, 0 ≤ (ketL2 (stringConfig L o μ₀ μ x y a c k) z : ℂ).re := fun k ↦ by
    rw [ketL2_apply]
    split_ifs <;> simp
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h2 k).1 h1 k₀ (Finset.mem_univ _)
  rw [ketL2_apply, ite_eq_left rfl] at h3
  exact one_ne_zero h3

theorem exists_eq_of_stringVector_ne_zero {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
    (h : stringVector L x y o μ₀ μ a c z ≠ 0) : ∃ k, z = stringConfig L o μ₀ μ x y a c k := by
  classical
  rw [stringVector, lp.coeFn_sum, Finset.sum_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨k, by_contra fun h1 ↦ hk ?_⟩
  rw [ketL2_apply, ite_eq_right h1]

/-- The bare string has the representations and the matter of the reference. -/
theorem isStringReference_stringConfig {δ : Fin (L + 1) → m → ℝ} (hδ : ∀ v, δ v (μ v) = 0)
    (k : {v // v ∈ Finset.Ioo x y} → d A) :
    IsStringReference δ o μ₀ A x y (stringConfig L o μ₀ μ x y a c k) where
  link e := by
    rw [stringConfig, refLabel]
    split_ifs <;> rfl
  idle e := by
    rw [stringConfig]
    split_ifs <;> rfl
  site v := rfl
  matter v := hδ v

/-- The energies are the same in all references. -/
theorem IsStringReference.stringEnergy_eq {C ℓ : ι → ℝ} {δ : Fin (L + 1) → m → ℝ} {a M J W : ℝ}
    {q q' : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m} (hq : IsStringReference δ o μ₀ A x y q)
    (hq' : IsStringReference δ o μ₀ A x y q') (s : StringPart L) :
    stringEnergy C ℓ δ o μ₀ A x y a M J W s q = stringEnergy C ℓ δ o μ₀ A x y a M J W s q' :=
  stringEnergy_congr s (fun e _ _ ↦ (hq.link e).trans (hq'.link e).symm)
    (fun v _ ↦ (hq.matter v).trans (hq'.matter v).symm)
    (fun e _ ↦ (hq.idle e).trans (hq'.idle e).symm) fun v _ ↦ (hq.site v).trans (hq'.site v).symm

/-- The sum over all values of one variable, and over all functions, counts every function as many
times as there are values. -/
private theorem sum_sum_update {S C M : Type*} [Fintype S] [DecidableEq S] [Fintype C]
    [AddCommMonoid M] (s : S) (F : (S → C) → M) :
    ∑ t : C, ∑ k, F (Function.update k s t) = Fintype.card C • ∑ k, F k := by
  let e := Equiv.funSplitAt s C
  have h1 : ∀ t t' r, Function.update (e.symm (t', r)) s t = e.symm (t, r) := fun t t' r ↦ by
    funext v
    by_cases hv : v = s
    · subst hv; simp [e]
    · simp [e, hv]
  have h2 : ∀ F : (S → C) → M, ∑ k, F k = ∑ t, ∑ r, F (e.symm (t, r)) := fun F ↦ by
    rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
  simp only [h2, h1, Finset.sum_const, Finset.card_univ]
  rw [Finset.smul_sum]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

include hl hr hM in
/-- **The rotations at a vertex inside the string** fix the sum over the colour there. -/
theorem gaugeL2_stringVector_inner (hb : IsIrrepBasis R b)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hyL : y ≤ L) {v : Fin (L + 1)}
    (hxv : x < v) (hvy : (v : ℕ) < y) (h : G) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (stringVector L x y o μ₀ μ a c) =
      stringVector L x y o μ₀ μ a c := by
  let e : Fin L := ⟨v - 1, by omega⟩
  let f : Fin L := ⟨v, by omega⟩
  have he : (e : ℕ) + 1 = v := by simp only [e]; omega
  let s : {v // v ∈ Finset.Ioo x y} := ⟨v, Finset.mem_Ioo.2 ⟨hxv, hvy⟩⟩
  have hef : (.inl e : Fin L ⊕ Fin (L + 1)) ≠ .inl f := fun h ↦ by
    have := congrArg Fin.val (Sum.inl_injective h)
    simp only [e, f] at this
    omega
  -- the configuration with the colours `α` and `γ` beside `v`
  let H : ({v // v ∈ Finset.Ioo x y} → d A) → d A → d A →
      Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m := fun k α γ ↦
    Function.update (Function.update (stringConfig L o μ₀ μ x y a c k) (.inl f)
      (⟨A, α, stringColour x y a c k (v + 1)⟩, μ₀)) (.inl e)
        (⟨A, stringColour x y a c k e, γ⟩, μ₀)
  have hcol : ∀ k t u, u ≠ (v : ℕ) → stringColour x y a c (Function.update k s t) u =
      stringColour x y a c k u := fun k t u hu ↦ by
    rw [stringColour, stringColour]
    split_ifs with h3
    · exact Function.update_of_ne (fun h4 ↦ hu (congrArg Subtype.val h4)) _ _
    · rfl
    · rfl
  have hcol' : ∀ k t, stringColour x y a c (Function.update k s t) v = t := fun k t ↦ by
    rw [stringColour_of_mem s.property]
    exact Function.update_self _ _ _
  have hH : ∀ k α, H k α α = stringConfig L o μ₀ μ x y a c (Function.update k s α) := fun k α ↦ by
    funext s'
    by_cases h3 : s' = .inl e
    · rw [h3]
      simp only [H, Function.update_self]
      rw [stringConfig, ite_eq_left ⟨by omega, by omega⟩, he, hcol', hcol _ _ _ (by omega)]
    simp only [H]
    rw [Function.update_of_ne h3]
    by_cases h4 : s' = .inl f
    · rw [h4, Function.update_self, stringConfig, ite_eq_left ⟨hxv.le, hvy⟩]
      rw [show ((f : Fin L) : ℕ) = v from rfl, hcol', hcol _ _ _ (by omega)]
    rw [Function.update_of_ne h4]
    rcases s' with e' | w
    · have h6 : (e' : ℕ) ≠ v := fun h ↦ h4 (congrArg _ (Fin.ext h))
      have h7 : (e' : ℕ) ≠ e := fun h ↦ h3 (congrArg _ (Fin.ext h))
      rw [stringConfig, stringConfig, hcol _ _ _ h6, hcol _ _ _ (by omega)]
    · rfl
  have hHu : ∀ k t α γ, H (Function.update k s t) α γ = H k α γ := fun k t α γ ↦ by
    have h1 : ∀ s', s' ≠ .inl e → s' ≠ .inl f →
        stringConfig L o μ₀ μ x y a c (Function.update k s t) s' =
          stringConfig L o μ₀ μ x y a c k s' := fun s' h3 h4 ↦ by
      rcases s' with e' | w
      · have h6 : (e' : ℕ) ≠ v := fun h ↦ h4 (congrArg _ (Fin.ext h))
        have h7 : (e' : ℕ) ≠ e := fun h ↦ h3 (congrArg _ (Fin.ext h))
        rw [stringConfig, stringConfig, hcol _ _ _ h6, hcol _ _ _ (by omega)]
      · rfl
    funext s'
    simp only [H, hcol k t (v + 1) (by omega), hcol k t e (by omega)]
    by_cases h3 : s' = .inl e
    · rw [h3, Function.update_self, Function.update_self]
    rw [Function.update_of_ne h3, Function.update_of_ne h3]
    by_cases h4 : s' = .inl f
    · rw [h4, Function.update_self, Function.update_self]
    rw [Function.update_of_ne h4, Function.update_of_ne h4, h1 s' h3 h4]
  have h1 : ∀ k, gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)
      (ketL2 (stringConfig L o μ₀ μ x y a c k)) =
      ∑ α, ∑ γ, (R.rep A h α (k s) * star (R.rep A h γ (k s))) • ketL2 (H k α γ) := fun k ↦ by
    have h2 : stringColour x y a c k v = k s := stringColour_of_mem s.property
    rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _),
      gauge_mulSingle_basis hb (isInnerVertex_chain (v := v) (e := e) (f := f) he rfl) h
        (J := A) (K := A) (p := stringColour x y a c k e) (c := k s) (μ := μ₀) (a := k s)
        (q := stringColour x y a c k (v + 1)) (ν := μ₀)
        (by rw [stringConfig, ite_eq_left ⟨by omega, by omega⟩, he, h2])
        (by
          rw [stringConfig, ite_eq_left ⟨hxv.le, hvy⟩]
          rw [show ((f : Fin L) : ℕ) = v from rfl, h2]) (hμ v h)]
    simp only [map_sum, map_smul, toL2_configBasisL2]
    rfl
  -- the sum over the colour at `v` is a row of a unitary matrix
  have hrow : ∀ α γ, ∑ t, R.rep A h α t * star (R.rep A h γ t) = if α = γ then 1 else 0 :=
    fun α γ ↦ by
      have h3 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (R.unitary A h)) α) γ
      rwa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h3
  have hsplit := fun F ↦ sum_sum_update (C := d A)
    (M := ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)) s F
  have : Nonempty (d A) := ⟨a⟩
  have hN : (Fintype.card (d A) : ℕ) ≠ 0 := Fintype.card_ne_zero
  have h2 : Fintype.card (d A) • gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)
      (stringVector L x y o μ₀ μ a c) =
      Fintype.card (d A) • stringVector L x y o μ₀ μ a c := by
    rw [stringVector, map_sum]
    simp only [h1]
    rw [← hsplit, ← hsplit fun k ↦ ketL2 (stringConfig L o μ₀ μ x y a c k)]
    simp only [hHu, Function.update_self]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun t k ↦
      (ketL2 (stringConfig L o μ₀ μ x y a c (Function.update k s t)) :
        ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hrow]
    rw [Finset.sum_eq_single α (fun γ _ hγ ↦ by rw [ite_eq_right hγ.symm, zero_smul])
      fun h ↦ (h (Finset.mem_univ α)).elim, ite_eq_left rfl, one_smul, hH]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h2
  exact smul_right_injective _ (Nat.cast_ne_zero.2 hN) h2

include hl hr hM in
/-- **The rotations at a vertex without charge and without flux on both sides** fix the
configurations. -/
theorem gaugeL2_stringConfig_outer (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hL : 0 < L) {v : Fin (L + 1)}
    (hv : (v : ℕ) < x ∨ y < v) (h : G) (k : {v // v ∈ Finset.Ioo x y} → d A) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 (stringConfig L o μ₀ μ x y a c k)) =
      ketL2 (stringConfig L o μ₀ μ x y a c k) := by
  set z := stringConfig L o μ₀ μ x y a c k with hz
  have hvL := v.isLt
  have := hO.subsingleton
  have hlab : ∀ e : Fin L, (e : ℕ) = v ∨ (e : ℕ) + 1 = v → z (.inl e) = (o, μ₀) := fun e he ↦ by
    rw [hz, stringConfig, ite_eq_right (by omega)]
  by_cases h1 : (v : ℕ) < L
  · let f : Fin L := ⟨v, h1⟩
    have h2 : RotatesOut R b bm (chain L) matter v f z := by
      rcases Nat.eq_zero_or_pos (v : ℕ) with h3 | h3
      · refine rotatesOut_of_forall_dst_ne hl hr hM hb (fun e' h4 ↦ ?_) (fun e' ↦ ?_) (hμ v)
        · have := congrArg Fin.val h4
          rw [Fin.val_succ] at this
          omega
        · change Fin.castSucc e' = v ↔ _
          rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]
      · have h4 : ((⟨v - 1, by omega⟩ : Fin L) : ℕ) + 1 = v := by simp only; omega
        refine rotatesOut_of_isTrivial (e := ⟨v - 1, by omega⟩) hl hr hM hb
          (isInnerVertex_chain h4 rfl) ?_ (hμ v)
        rw [hlab _ (.inr h4)]
        exact hO
    have h3 := h2 h o.1 o.2.1 o.2.2 μ₀
    have h4 : Function.update z (.inl f) ((⟨o.1, o.2.1, o.2.2⟩, μ₀) : (Σ J, d J × d J) × m) = z :=
      Function.update_eq_self_iff.2 (hlab f (.inl rfl)).symm
    rw [Fintype.sum_eq_single o.2.1 fun a' ha' ↦ (ha' (Subsingleton.elim _ _)).elim, hO.rep_eq,
      Matrix.one_apply_eq, one_smul, h4] at h3
    exact h3
  · let e : Fin L := ⟨v - 1, by omega⟩
    have he : (e : ℕ) + 1 = v := by simp only [e]; omega
    have h2 : RotatesIn R b bm (chain L) matter v e z := by
      refine rotatesIn_of_forall_src_ne hl hr hM hb (fun e' ↦ ?_) (fun e' h4 ↦ ?_) (hμ v)
      · change Fin.succ e' = v ↔ _
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]
        omega
      · have := congrArg Fin.val h4
        rw [Fin.val_castSucc] at this
        omega
    have h3 := h2 h o.1 o.2.1 o.2.2 μ₀
    have h4 : Function.update z (.inl e) ((⟨o.1, o.2.1, o.2.2⟩, μ₀) : (Σ J, d J × d J) × m) = z :=
      Function.update_eq_self_iff.2 (hlab e (.inr he)).symm
    rw [Fintype.sum_eq_single o.2.2 fun a' ha' ↦ (ha' (Subsingleton.elim _ _)).elim, hO.rep_eq,
      Matrix.one_apply_eq, star_one, one_smul, h4] at h3
    exact h3

include hl hr hM in
/-- The rotations at the left end of the string. -/
theorem gaugeL2_stringVector_left (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hxy : x < y) (hyL : y ≤ L)
    {v : Fin (L + 1)} (hv : (v : ℕ) = x) (g : G) (a : d A) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v g) (stringVector L x y o μ₀ μ a c) =
      ∑ a', R.rep A g a' a • stringVector L x y o μ₀ μ a' c := by
  rw [stringVector, map_sum]
  simp only [gaugeL2_stringConfig_left hl hr hM hb hO hμ hxy hyL hv]
  rw [Finset.sum_comm]
  simp only [stringVector, Finset.smul_sum]

include hl hr hM in
/-- The rotations at the right end of the string. -/
theorem gaugeL2_stringVector_right (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hxy : x < y) (hyL : y ≤ L)
    {v : Fin (L + 1)} (hv : (v : ℕ) = y) (g : G) (c : d A) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v g) (stringVector L x y o μ₀ μ a c) =
      ∑ c', conjRep (R.rep A) g c' c • stringVector L x y o μ₀ μ a c' := by
  rw [stringVector, map_sum]
  simp only [gaugeL2_stringConfig_right hl hr hM hb hO hμ hxy hyL hv]
  rw [Finset.sum_comm]
  simp only [stringVector, Finset.smul_sum]
  rfl

variable (L o μ₀ μ x y) in
/-- **The bare string with the colour vectors `u` and `u'`** at its ends, not normalized. -/
def endsVector (u u' : d A → ℂ) : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) :=
  ∑ a, u a • ∑ c, u' c • stringVector L x y o μ₀ μ a c

include hl hr hM in
/-- **The bare string is in the sector of the static charges.** -/
theorem isStringState_endsVector (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hxy : x < y) (hyL : y ≤ L)
    (u u' : d A → ℂ) :
    IsStringState R b bm matter A x y u u' (endsVector L x y o μ₀ μ u u') where
  fixed v h1 h2 h := by
    have h4 : ∀ a c : d A, gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)
        (stringVector L x y o μ₀ μ a c) = stringVector L x y o μ₀ μ a c := fun a c ↦ by
      by_cases h3 : x < (v : ℕ) ∧ (v : ℕ) < y
      · exact gaugeL2_stringVector_inner hl hr hM hb hμ hyL h3.1 h3.2 h
      · rw [stringVector, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦
          gaugeL2_stringConfig_outer hl hr hM hb hO hμ (by omega) (by omega) h k
    simp only [endsVector, map_sum, map_smul, h4]
  left v hv := by
    refine sum_smul_mem_transformsLike (ψ := fun a ↦ ∑ c, u' c • stringVector L x y o μ₀ μ a c)
      (fun g a ↦ ?_) u
    simp only [map_sum, map_smul, gaugeL2_stringVector_left hl hr hM hb hO hμ hxy hyL hv,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c _ ↦ smul_comm _ _ _
  right v hv := by
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (sum_smul_mem_transformsLike
      (ψ := fun c ↦ stringVector L x y o μ₀ μ a c) (fun g c ↦ ?_) u')
    exact gaugeL2_stringVector_right hl hr hM hb hO hμ hxy hyL hv g c

theorem exists_eq_of_endsVector_ne_zero {u u' : d A → ℂ}
    {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
    (h : endsVector L x y o μ₀ μ u u' z ≠ 0) :
    ∃ (a c : d A) (k : _), z = stringConfig L o μ₀ μ x y a c k := by
  rw [endsVector, lp.coeFn_sum, Finset.sum_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply] at ha
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ha)
  rw [lp.coeFn_smul, Pi.smul_apply] at hc
  obtain ⟨k, hk⟩ := exists_eq_of_stringVector_ne_zero (right_ne_zero_of_mul hc)
  exact ⟨a, c, k, hk⟩

/-- The colours at the ends can be read off from the configuration. -/
theorem stringVector_apply_of_ne (hxy : x < y) (hyL : y ≤ L) {a c a' c' : d A}
    (h : a' ≠ a ∨ c' ≠ c) (k : {v // v ∈ Finset.Ioo x y} → d A) :
    stringVector L x y o μ₀ μ a' c' (stringConfig L o μ₀ μ x y a c k) = 0 := by
  by_contra h0
  obtain ⟨k', hk'⟩ := exists_eq_of_stringVector_ne_zero h0
  have h1 : ∀ e : Fin L, x ≤ e → (e : ℕ) < y →
      stringColour x y a c k e = stringColour x y a' c' k' e ∧
        stringColour x y a c k (e + 1) = stringColour x y a' c' k' (e + 1) := fun e h2 h3 ↦ by
    have h4 := congrFun hk' (.inl e)
    rw [stringConfig, stringConfig, ite_eq_left ⟨h2, h3⟩, ite_eq_left ⟨h2, h3⟩] at h4
    exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h4)).2)
  rcases h with h | h
  · have h2 := (h1 ⟨x, by omega⟩ le_rfl hxy).1
    simp only at h2
    rw [stringColour_of_le le_rfl, stringColour_of_le le_rfl] at h2
    exact h h2.symm
  · have h2 := (h1 ⟨y - 1, by omega⟩ (by simp only; omega) (by simp only; omega)).2
    simp only at h2
    rw [stringColour_of_ge hxy (by omega), stringColour_of_ge hxy (by omega)] at h2
    exact h h2.symm

theorem endsVector_ne_zero (hxy : x < y) (hyL : y ≤ L) {u u' : d A → ℂ} (hu : u ≠ 0)
    (hu' : u' ≠ 0) : endsVector L x y o μ₀ μ u u' ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hu'
  intro h
  obtain ⟨z, hz⟩ : ∃ z, stringVector L x y o μ₀ μ a c z ≠ 0 := by
    by_contra! h0
    exact stringVector_ne_zero (lp.ext (funext h0))
  obtain ⟨k, rfl⟩ := exists_eq_of_stringVector_ne_zero hz
  have h1 : endsVector L x y o μ₀ μ u u' (stringConfig L o μ₀ μ x y a c k) = 0 := by rw [h]; rfl
  rw [endsVector, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single a (fun a' _ ha' ↦ ?_)
    fun h ↦ (h (Finset.mem_univ a)).elim] at h1
  · rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single c (fun c' _ hc' ↦ ?_) fun h ↦ (h (Finset.mem_univ c)).elim,
      lp.coeFn_smul, Pi.smul_apply] at h1
    · exact mul_ne_zero ha (mul_ne_zero hc hz) h1
    · rw [lp.coeFn_smul, Pi.smul_apply, stringVector_apply_of_ne hxy hyL (.inr hc') k, smul_zero]
  · rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, stringVector_apply_of_ne hxy hyL (.inl ha') k,
      smul_zero, Finset.sum_const_zero]

include hl hr hM in
/-- **A unit vector of the sector with the energies of the reference exists.** -/
theorem exists_unit_stringState (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hxy : x < y) (hyL : y ≤ L)
    {δ : Fin (L + 1) → m → ℝ} (hδ : ∀ v, δ v (μ v) = 0) {u u' : d A → ℂ} (hu : u ≠ 0)
    (hu' : u' ≠ 0) :
    ∃ Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m), ‖Ω‖ = 1 ∧
      IsStringState R b bm matter A x y u u' Ω ∧
      ∀ z, Ω z ≠ 0 → IsStringReference δ o μ₀ A x y z := by
  set Φ := endsVector L x y o μ₀ μ u u' with hΦ
  have h0 : ‖Φ‖ ≠ 0 := norm_ne_zero_iff.2 (endsVector_ne_zero hxy hyL hu hu')
  refine ⟨((‖Φ‖⁻¹ : ℝ) : ℂ) • Φ, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · have h1 := isStringState_endsVector (R := R) (μ₀ := μ₀) hl hr hM hb hO hμ hxy hyL u u'
    exact
      { fixed := fun v h2 h3 h ↦ by rw [map_smul, h1.fixed v h2 h3 h]
        left := fun v hv ↦ Submodule.smul_mem _ _ (h1.left v hv)
        right := fun v hv ↦ Submodule.smul_mem _ _ (h1.right v hv) }
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hz
    obtain ⟨a, c, k, rfl⟩ := exists_eq_of_endsVector_ne_zero (right_ne_zero_of_mul hz)
    exact isStringReference_stringConfig hδ k

end MatterSites

end YangMills

end LGT

end
