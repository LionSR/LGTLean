/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Models.YangMills.ChargedVertex
import LGTLean.Reduction.ReferenceColours

/-!
# The colours of a string of flux on an open chain

On the links `p, …, q - 1` of an open chain there is a string of flux in the irreducible
representation `A`, and no flux elsewhere. In a state that is gauge invariant at the vertices
between `p` and `q`, the second colour index of a link and the first one of the next link form a
singlet. So the configurations are given by colours of the vertices
(`LGT.YangMills.MatterSites.stringConfig`): `a` at `p`, `c` at `q`, and `k` in between.

* `LGT.YangMills.MatterSites.gaugeL2_stringConfig_left`,
  `LGT.YangMills.MatterSites.gaugeL2_stringConfig_right`: the gauge rotations at the two ends rotate
  `a` by the representation `A`, and `c` by its complex conjugate.
* `LGT.YangMills.MatterSites.isColourState_stringConfig`: the states that are gauge invariant at the
  vertices inside the string have the property `LGT.PatternGap.IsColourState`, so that a
  gauge-invariant local operator is a constant on them
  (`LGT.PatternGap.exists_vacCut_mul_apply`).
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

section Config

variable {ι : Type*} {d : ι → Type*} {m : Type*} {L : ℕ} {A : ι} {p q : ℕ}

/-- The colours of the vertices: `a` at `p`, `c` at `q` and `k` in between. -/
def stringColour {C : Type*} (p q : ℕ) (a c : C) (k : {v // v ∈ Finset.Ioo p q} → C) (v : ℕ) : C :=
  if h : v ∈ Finset.Ioo p q then k ⟨v, h⟩ else if v ≤ p then a else c

/-- **The string on the links `p, …, q - 1`** with given colours of the vertices, no flux elsewhere,
and the matter in the state `μ`. The state `o` of a link is that without flux, and `μ₀` and `o` are
the states of the idle factors. -/
def stringConfig (L : ℕ) (o : Σ J, d J × d J) (μ₀ : m) (μ : Fin (L + 1) → m) (p q : ℕ) (a c : d A)
    (k : {v // v ∈ Finset.Ioo p q} → d A) :
    Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m
  | .inl e => if p ≤ e ∧ (e : ℕ) < q then
      (⟨A, stringColour p q a c k e, stringColour p q a c k (e + 1)⟩, μ₀) else (o, μ₀)
  | .inr v => (o, μ v)

variable {C : Type*} {o : Σ J, d J × d J} {μ₀ : m} {μ : Fin (L + 1) → m} {a c a' c' : C}
  {k k' : {v // v ∈ Finset.Ioo p q} → C} {v : ℕ}

theorem stringColour_of_le (h : v ≤ p) : stringColour p q a c k v = a := by
  rw [stringColour, dite_eq_right fun h' ↦ (Finset.mem_Ioo.1 h').1.not_ge h, ite_eq_left h]

theorem stringColour_of_ge (hpq : p < q) (h : q ≤ v) : stringColour p q a c k v = c := by
  rw [stringColour, dite_eq_right fun h' ↦ (Finset.mem_Ioo.1 h').2.not_ge h,
    ite_eq_right (hpq.trans_le h).not_ge]

theorem stringColour_of_mem (h : v ∈ Finset.Ioo p q) : stringColour p q a c k v = k ⟨v, h⟩ :=
  dite_eq_left h

theorem stringColour_congr_left (h : p < v) :
    stringColour p q a c k v = stringColour p q a' c k v := by
  rw [stringColour, stringColour, ite_eq_right h.not_ge, ite_eq_right h.not_ge]

theorem stringColour_congr_right (h : v < q) :
    stringColour p q a c k v = stringColour p q a c' k v := by
  rcases le_or_gt v p with h1 | h1
  · rw [stringColour_of_le h1, stringColour_of_le h1]
  · rw [stringColour_of_mem (Finset.mem_Ioo.2 ⟨h1, h⟩),
      stringColour_of_mem (Finset.mem_Ioo.2 ⟨h1, h⟩)]

end Config

section Rotations

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Fin (L + 1) → Matter D (Module.End ℂ Mm)}
  {A : ι} {p q : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : Fin (L + 1) → m} {a c : d A}
  {k : {v // v ∈ Finset.Ioo p q} → d A}

/-- An inner vertex of the open chain. -/
theorem isInnerVertex_chain {v : Fin (L + 1)} {e f : Fin L} (he : (e : ℕ) + 1 = v)
    (hf : (f : ℕ) = v) : IsInnerVertex (chain L) v e f where
  dst_iff e' := by
    change Fin.succ e' = v ↔ _
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]
    omega
  src_iff e' := by
    change Fin.castSucc e' = v ↔ _
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]
    omega
  ne h := by
    rw [h] at he
    omega

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

include hl hr hM in
/-- **The rotations at the left end of the string.** -/
theorem gaugeL2_stringConfig_left (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hpq : p < q) (hq : q ≤ L)
    {v : Fin (L + 1)} (hv : (v : ℕ) = p) (h : G) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 (stringConfig L o μ₀ μ p q a c k)) =
      ∑ a', R.rep A h a' a • ketL2 (stringConfig L o μ₀ μ p q a' c k) := by
  let f : Fin L := ⟨p, by omega⟩
  have h1 : RotatesOut R b bm (chain L) matter v f (stringConfig L o μ₀ μ p q a c k) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · refine rotatesOut_of_forall_dst_ne hl hr hM hb (fun e' h1 ↦ ?_) (fun e' ↦ ?_) (hμ v)
      · have := congrArg Fin.val h1
        rw [Fin.val_succ] at this
        omega
      · change Fin.castSucc e' = v ↔ _
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc, hv]
    · refine rotatesOut_of_isTrivial (e := ⟨p - 1, by omega⟩) hl hr hM hb
        (isInnerVertex_chain (by simp only; omega) hv.symm) ?_ (hμ v)
      rw [stringConfig, ite_eq_right (by simp only; omega)]
      exact hO
  have h2 : ∀ a', Function.update (stringConfig L o μ₀ μ p q a c k) (.inl f)
      (⟨A, a', stringColour p q a c k (p + 1)⟩, μ₀) = stringConfig L o μ₀ μ p q a' c k :=
    fun a' ↦ by
      funext s
      by_cases hs : s = .inl f
      · rw [hs, Function.update_self, stringConfig, ite_eq_left ⟨le_rfl, hpq⟩,
          stringColour_of_le le_rfl, stringColour_congr_left (Nat.lt_succ_self p)]
      · rw [Function.update_of_ne hs]
        rcases s with e | w
        · have he : (e : ℕ) ≠ p := fun h ↦ hs (congrArg _ (Fin.ext h))
          rw [stringConfig, stringConfig]
          split_ifs with h3
          · have h4 : p < e := lt_of_le_of_ne h3.1 he.symm
            rw [stringColour_congr_left h4, stringColour_congr_left (h4.trans (Nat.lt_succ_self _))]
          · rfl
        · rfl
  have h3 := h1 h A a (stringColour p q a c k (p + 1)) μ₀
  simpa only [h2] using h3

include hl hr hM in
/-- **The rotations at the right end of the string.** -/
theorem gaugeL2_stringConfig_right (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hpq : p < q) (hq : q ≤ L)
    {v : Fin (L + 1)} (hv : (v : ℕ) = q) (h : G) :
    gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 (stringConfig L o μ₀ μ p q a c k)) =
      ∑ c', star (R.rep A h c' c) • ketL2 (stringConfig L o μ₀ μ p q a c' k) := by
  let e : Fin L := ⟨q - 1, by omega⟩
  have he : (e : ℕ) + 1 = q := by simp only [e]; omega
  have h1 : RotatesIn R b bm (chain L) matter v e (stringConfig L o μ₀ μ p q a c k) := by
    rcases hq.eq_or_lt with h0 | h0
    · refine rotatesIn_of_forall_src_ne hl hr hM hb (fun e' ↦ ?_) (fun e' h1 ↦ ?_) (hμ v)
      · change Fin.succ e' = v ↔ _
        rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ, hv]
        omega
      · have := congrArg Fin.val h1
        rw [Fin.val_castSucc] at this
        omega
    · refine rotatesIn_of_isTrivial (f := ⟨q, h0⟩) hl hr hM hb
        (isInnerVertex_chain (he.trans hv.symm) hv.symm) ?_ (hμ v)
      rw [stringConfig, ite_eq_right (by simp only; omega)]
      exact hO
  have h2 : ∀ c', Function.update (stringConfig L o μ₀ μ p q a c k) (.inl e)
      (⟨A, stringColour p q a c k e, c'⟩, μ₀) = stringConfig L o μ₀ μ p q a c' k := fun c' ↦ by
    funext s
    by_cases hs : s = .inl e
    · rw [hs, Function.update_self, stringConfig, ite_eq_left ⟨by omega, by omega⟩, he,
        stringColour_of_ge hpq le_rfl, stringColour_congr_right (v := e) (by omega)]
    · rw [Function.update_of_ne hs]
      rcases s with e' | w
      · have he' : (e' : ℕ) ≠ e := fun h ↦ hs (congrArg _ (Fin.ext h))
        rw [stringConfig, stringConfig]
        split_ifs with h3
        · rw [stringColour_congr_right (v := e') h3.2,
            stringColour_congr_right (v := e' + 1) (by omega)]
        · rfl
      · rfl
  have h3 := h1 h A (stringColour p q a c k e) c μ₀
  simpa only [h2] using h3

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- A function of finitely many colours that does not change with any one of them is constant. -/
private theorem eq_of_forall_update {S C Y : Type*} [Fintype S] [DecidableEq S]
    {F : (S → C) → Y} (h : ∀ k s t, F (Function.update k s t) = F k) (k k' : S → C) :
    F k = F k' := by
  have h1 : ∀ T : Finset S, F (T.piecewise k k') = F k' := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert s T _ ih => rw [Finset.piecewise_insert, h, ih]
  rw [← h1 Finset.univ, Finset.piecewise_univ]

include hl hr hM in
/-- **The states that are gauge invariant at the vertices inside the string depend only on the
colours at its ends.** The set `X` contains the string, and the reference energies in `X` fix the
representations of the links, the matter and the idle factors in `X`. -/
theorem isColourState_stringConfig {B : Type*}
    {h : B → (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m) → ℝ}
    {I : B → Finset (Fin L ⊕ Fin (L + 1))} {q₀ : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
    {X : Finset (Fin L ⊕ Fin (L + 1))} (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hpq : p < q) (hq : q ≤ L)
    (hXl : ∀ e : Fin L, p ≤ e → (e : ℕ) < q → .inl e ∈ X)
    (hXv : ∀ v : Fin (L + 1), p < v → (v : ℕ) < q → .inr v ∈ X)
    (hlink : ∀ x, energyLabel h I X x = energyLabel h I X q₀ → ∀ e, .inl e ∈ X →
      (x (.inl e)).2 = μ₀ ∧ (x (.inl e)).1.1 = if p ≤ e ∧ (e : ℕ) < q then A else o.1)
    (hsite : ∀ x, energyLabel h I X x = energyLabel h I X q₀ → ∀ v, .inr v ∈ X →
      x (.inr v) = (o, μ v))
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
    (hψ : ∀ v : Fin (L + 1), p < v → (v : ℕ) < q →
      ∀ h, gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) ψ = ψ) :
    IsColourState h I q₀ X (stringConfig L o μ₀ μ p q (A := A)) ψ where
  matched x hx h0 := by
    have h1 : ∀ e : ℕ, ∃ αβ : d A × d A, ∀ he : p ≤ e ∧ e < q,
        x (.inl ⟨e, he.2.trans_le hq⟩) = (⟨A, αβ⟩, μ₀) := fun e ↦ by
      by_cases he : p ≤ e ∧ e < q
      · obtain ⟨h2, h3⟩ := hlink x hx _ (hXl ⟨e, he.2.trans_le hq⟩ he.1 he.2)
        rw [ite_eq_left he] at h3
        obtain ⟨⟨⟨J, αβ⟩, ν⟩, hJ⟩ : ∃ y, y = x (.inl ⟨e, he.2.trans_le hq⟩) := ⟨_, rfl⟩
        rw [← hJ] at h2 h3
        obtain rfl : J = A := h3
        obtain rfl : ν = μ₀ := h2
        exact ⟨αβ, fun _ ↦ hJ.symm⟩
      · obtain ⟨-, h3⟩ := hlink x hx _ (hXl ⟨p, hpq.trans_le hq⟩ le_rfl hpq)
        rw [ite_eq_left ⟨le_rfl, hpq⟩] at h3
        exact ⟨h3 ▸ (x (.inl ⟨p, hpq.trans_le hq⟩)).1.2, fun h ↦ (he h).elim⟩
    choose αβ hαβ using h1
    -- the singlet at the vertex `e + 1`
    have h2 : ∀ e, p ≤ e → e + 1 < q → (αβ (e + 1)).1 = (αβ e).2 := fun e h3 h4 ↦ by
      let v : Fin (L + 1) := ⟨e + 1, by omega⟩
      obtain ⟨z, hz⟩ := exists_vertexMatrix_eq (x := x) hl hr hM hb
        (isInnerVertex_chain (v := v) (e := ⟨e, by omega⟩) (f := ⟨e + 1, by omega⟩) rfl rfl)
        (hψ v (Nat.lt_succ_of_le h3) h4)
        (fun h ↦ by rw [hsite x hx v (hXv v (Nat.lt_succ_of_le h3) h4)]; exact hμ v h)
        (αβ e).1 (αβ (e + 1)).2 μ₀ μ₀
      by_contra hne
      have h5 := congrFun (congrFun hz (αβ (e + 1)).1) (αβ e).2
      rw [scalar_apply, diagonal_apply_ne _ hne, vertexMatrix, Matrix.of_apply] at h5
      refine h0 ?_
      have h6 := hαβ (e + 1) ⟨h3.trans (Nat.le_succ e), h4⟩
      have h7 := hαβ e ⟨h3, by omega⟩
      rwa [show ((⟨A, (αβ (e + 1)).1, (αβ (e + 1)).2⟩, μ₀) : (Σ J, d J × d J) × m) = _
        from h6.symm, Function.update_eq_self,
        show ((⟨A, (αβ e).1, (αβ e).2⟩, μ₀) : (Σ J, d J × d J) × m) = _ from h7.symm,
        Function.update_eq_self] at h5
    refine ⟨(αβ p).1, (αβ (q - 1)).2, fun v ↦ (αβ v).1, fun s hs ↦ ?_⟩
    rcases s with e | v
    · rw [stringConfig]
      split_ifs with he
      · rw [show e = ⟨(e : ℕ), he.2.trans_le hq⟩ from rfl, hαβ e he]
        have h3 : stringColour p q (αβ p).1 (αβ (q - 1)).2 (fun v ↦ (αβ v).1) e = (αβ e).1 := by
          rcases he.1.eq_or_lt with h4 | h4
          · rw [stringColour_of_le h4.ge, h4]
          · rw [stringColour_of_mem (Finset.mem_Ioo.2 ⟨h4, he.2⟩)]
        have h4 : stringColour p q (αβ p).1 (αβ (q - 1)).2 (fun v ↦ (αβ v).1) (e + 1) =
            (αβ e).2 := by
          rcases (Nat.succ_le_of_lt he.2).eq_or_lt with h5 | h5
          · rw [stringColour_of_ge hpq h5.ge, ← h5]
            rfl
          · rw [stringColour_of_mem (Finset.mem_Ioo.2 ⟨Nat.lt_succ_of_le he.1, h5⟩)]
            exact h2 e he.1 h5
        rw [h3, h4]
      · obtain ⟨h2, h3⟩ := hlink x hx e hs
        rw [ite_eq_right he] at h3
        have := hO.subsingleton
        refine Prod.ext ?_ h2
        obtain ⟨⟨⟨J, αβ⟩, ν⟩, hJ⟩ : ∃ y, y = x (.inl e) := ⟨_, rfl⟩
        rw [← hJ] at h3 ⊢
        obtain rfl : J = o.1 := h3
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    · exact hsite x hx v hs
  interior a c k k' y := by
    refine eq_of_forall_update (F := fun k ↦
      ψ (X.piecewise (stringConfig L o μ₀ μ p q a c k) y)) (fun k s t ↦ ?_) k k'
    have hs := Finset.mem_Ioo.1 s.property
    let v : Fin (L + 1) := ⟨s.val, by omega⟩
    let e : Fin L := ⟨s.val - 1, by omega⟩
    let f : Fin L := ⟨s.val, by omega⟩
    have he : (e : ℕ) + 1 = s.val := by simp only [e]; omega
    set z := X.piecewise (stringConfig L o μ₀ μ p q a c k) y with hz
    obtain ⟨r, hr'⟩ := exists_vertexMatrix_eq (x := z) hl hr hM hb
      (isInnerVertex_chain (v := v) (e := e) (f := f) he rfl) (hψ v hs.1 hs.2)
      (fun h ↦ by
        rw [hz, Finset.piecewise_eq_of_mem _ _ _ (hXv v hs.1 hs.2)]
        exact hμ v h)
      (stringColour p q a c k e) (stringColour p q a c k (s.val + 1)) μ₀ μ₀
    -- the values for equal colours at `s`
    have h1 : ∀ t, ψ (X.piecewise (stringConfig L o μ₀ μ p q a c (Function.update k s t)) y) =
        r := fun t ↦ by
      have h2 := congrFun (congrFun hr' t) t
      rw [scalar_apply, diagonal_apply_eq, vertexMatrix, Matrix.of_apply] at h2
      rw [← h2]
      refine congrArg (fun x ↦ ψ x) (funext fun s' ↦ ?_)
      have hcol : ∀ u, u ≠ s.val → stringColour p q a c (Function.update k s t) u =
          stringColour p q a c k u := fun u hu ↦ by
        rw [stringColour, stringColour]
        split_ifs with h3
        · exact Function.update_of_ne (fun h4 ↦ hu (congrArg Subtype.val h4)) _ _
        · rfl
        · rfl
      have hcol' : stringColour p q a c (Function.update k s t) s.val = t := by
        rw [stringColour_of_mem s.property]
        exact Function.update_self _ _ _
      have hef : (.inl e : Fin L ⊕ Fin (L + 1)) ≠ .inl f := fun h ↦ by
        have := congrArg Fin.val (Sum.inl_injective h)
        simp only [e, f] at this
        omega
      by_cases h3 : s' = .inl e
      · rw [h3, Function.update_self, Finset.piecewise_eq_of_mem _ _ _
          (hXl e (by omega) (by omega)), stringConfig, ite_eq_left ⟨by omega, by omega⟩, he, hcol',
          hcol _ (by omega)]
      rw [Function.update_of_ne h3]
      by_cases h4 : s' = .inl f
      · rw [h4, Function.update_self, Finset.piecewise_eq_of_mem _ _ _
          (hXl f hs.1.le hs.2), stringConfig, ite_eq_left ⟨hs.1.le, hs.2⟩]
        rw [show ((f : Fin L) : ℕ) = s.val from rfl, hcol', hcol _ (by omega)]
      rw [Function.update_of_ne h4, hz]
      by_cases h5 : s' ∈ X
      swap
      · rw [Finset.piecewise_eq_of_notMem _ _ _ h5, Finset.piecewise_eq_of_notMem _ _ _ h5]
      rw [Finset.piecewise_eq_of_mem _ _ _ h5, Finset.piecewise_eq_of_mem _ _ _ h5]
      rcases s' with e' | w
      · have h6 : (e' : ℕ) ≠ s.val := fun h ↦ h4 (congrArg _ (Fin.ext h))
        have h7 : (e' : ℕ) ≠ e := fun h ↦ h3 (congrArg _ (Fin.ext h))
        rw [stringConfig, stringConfig, hcol _ h6, hcol _ (by omega)]
      · rfl
    have h2 := h1 (k s)
    rw [Function.update_eq_self] at h2
    exact (h1 t).trans h2.symm

end Rotations

end MatterSites

end YangMills

end LGT

end
