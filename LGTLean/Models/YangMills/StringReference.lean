/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeEnergies
import LGTLean.Models.YangMills.StringEnergy
import LGTLean.Reduction.ReferenceSector

/-!
# The string between two static charges on a chain as a reference state

On an open chain with static charges at `x < y` the string of flux in the irreducible representation
`A` between them satisfies the conditions `LGT.PatternGap.IsReference` for a block-diagonalization
on small sets (`LGT.YangMills.MatterSites.isReference_string`), although for a large distance it
does not have the least energy.

The supports are the intervals of links with all their ends, with the condition that an end of the
interval is not at a static charge, unless it is an end of the chain
(`LGT.YangMills.MatterSites.stringSupports`). So an interval that contains a static charge contains
both links at its vertex. Without this condition the statement fails: a link outside the interval
could carry another representation, and a link of the string could then change its representation
without a quark.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

/-! ### The supports -/

/-- The links `i, …, j - 1` and the vertices `i, …, j` of the chain. -/
def intervalSites (L i j : ℕ) : Finset (Fin L ⊕ Fin (L + 1)) :=
  (Finset.univ.filter fun e : Fin L ↦ i ≤ (e : ℕ) ∧ (e : ℕ) < j).disjSum
    (Finset.univ.filter fun v : Fin (L + 1) ↦ i ≤ (v : ℕ) ∧ (v : ℕ) ≤ j)

theorem inl_mem_intervalSites {L i j : ℕ} {e : Fin L} :
    .inl e ∈ intervalSites L i j ↔ i ≤ (e : ℕ) ∧ (e : ℕ) < j := by
  simp [intervalSites]

theorem inr_mem_intervalSites {L i j : ℕ} {v : Fin (L + 1)} :
    .inr v ∈ intervalSites L i j ↔ i ≤ (v : ℕ) ∧ (v : ℕ) ≤ j := by
  simp [intervalSites]

/-- **The supports**: the intervals with all ends that contain both links at a static charge. -/
def stringSupports (L x y : ℕ) : Set (Finset (Fin L ⊕ Fin (L + 1))) :=
  {X | ∃ i j, i < j ∧ j ≤ L ∧ (i = 0 ∨ i ≠ x ∧ i ≠ y) ∧ (j = L ∨ j ≠ x ∧ j ≠ y) ∧
    X = intervalSites L i j}

theorem union_mem_stringSupports {L x y : ℕ} {X Y : Finset (Fin L ⊕ Fin (L + 1))}
    (hX : X ∈ stringSupports L x y) (hY : Y ∈ stringSupports L x y) (h : (X ∩ Y).Nonempty) :
    X ∪ Y ∈ stringSupports L x y := by
  obtain ⟨i, j, hij, hj, hi1, hj1, rfl⟩ := hX
  obtain ⟨i', j', hij', hj', hi1', hj1', rfl⟩ := hY
  have h1 : i ≤ j' ∧ i' ≤ j := by
    obtain ⟨s, hs⟩ := h
    rw [Finset.mem_inter] at hs
    rcases s with e | v
    · rw [inl_mem_intervalSites, inl_mem_intervalSites] at hs
      omega
    · rw [inr_mem_intervalSites, inr_mem_intervalSites] at hs
      omega
  refine ⟨min i i', max j j', by omega, by omega, ?_, ?_, ?_⟩
  · rcases min_choice i i' with h2 | h2 <;> rw [h2] <;> assumption
  · rcases max_choice j j' with h2 | h2 <;> rw [h2] <;> assumption
  · ext s
    rcases s with e | v
    · simp only [Finset.mem_union, inl_mem_intervalSites]
      omega
    · simp only [Finset.mem_union, inr_mem_intervalSites]
      omega

/-! ### The sector -/

section Sector

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}
  (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
  (matter : Fin (L + 1) → Matter D (Module.End ℂ Mm))
  {A : ι} (x y : ℕ) (u u' : d A → ℂ)

/-- **The sector of the static charges**, as a subspace. -/
def stringSector : Submodule ℂ (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)) where
  carrier := {ψ | IsStringState R b bm matter A x y u u' ψ}
  zero_mem' := ⟨fun _ _ _ _ ↦ map_zero _, fun _ _ ↦ zero_mem _, fun _ _ ↦ zero_mem _⟩
  add_mem' := fun {ψ φ} hψ hφ ↦
    ⟨fun v h1 h2 h ↦ by rw [map_add, hψ.fixed v h1 h2 h, hφ.fixed v h1 h2 h],
      fun v hv ↦ add_mem (hψ.left v hv) (hφ.left v hv),
      fun v hv ↦ add_mem (hψ.right v hv) (hφ.right v hv)⟩
  smul_mem' := fun c ψ hψ ↦
    ⟨fun v h1 h2 h ↦ by rw [map_smul, hψ.fixed v h1 h2 h],
      fun v hv ↦ Submodule.smul_mem _ c (hψ.left v hv),
      fun v hv ↦ Submodule.smul_mem _ c (hψ.right v hv)⟩

variable {R b bm matter x y u u'}

theorem mem_stringSector {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)} :
    ψ ∈ stringSector R b bm matter x y u u' ↔ IsStringState R b bm matter A x y u u' ψ := Iff.rfl

theorem isClosed_stringSector : IsClosed (stringSector R b bm matter x y u u' :
    Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m))) := by
  have h1 : (stringSector R b bm matter x y u u' :
      Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m))) =
      (⋂ v : Fin (L + 1), ⋂ _ : (v : ℕ) ≠ x, ⋂ _ : (v : ℕ) ≠ y, ⋂ h : G,
        {ψ | gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) ψ = ψ}) ∩
      ((⋂ v : Fin (L + 1), ⋂ _ : (v : ℕ) = x, (TransformsLike
        (fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle v g)) (R.rep A) u : Set _)) ∩
      ⋂ v : Fin (L + 1), ⋂ _ : (v : ℕ) = y, (TransformsLike
        (fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle v g)) (conjRep (R.rep A)) u' :
          Set _)) := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe, mem_stringSector,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.fixed, h.left, h.right⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [h1]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun h ↦ isClosed_eq (ContinuousLinearMap.continuous _) continuous_id
  · exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_transformsLike _ _ _
  · exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_transformsLike _ _ _

/-- The operators that commute with the rotations at the vertices preserve the sector. -/
theorem apply_mem_stringSector
    {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
    (hT : ∀ v h, Commute (gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)) T)
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ stringSector R b bm matter x y u u') :
    T ψ ∈ stringSector R b bm matter x y u u' where
  fixed v h1 h2 h := by
    have h3 := DFunLike.congr_fun (hT v h).eq ψ
    change gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (T ψ) = T _ at h3
    exact h3.trans (congrArg T (hψ.fixed v h1 h2 h))
  left v hv := apply_mem_transformsLike (hT v) (hψ.left v hv)
  right v hv := apply_mem_transformsLike (hT v) (hψ.right v hv)

instance : CompleteSpace (stringSector R b bm matter x y u u') :=
  isClosed_stringSector.completeSpace_coe

variable (R b bm matter x y u u') in
/-- **The orthogonal projection on the sector.** -/
def sectorProjection : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) :=
  (stringSector R b bm matter x y u u').starProjection

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM in
theorem commute_sectorProjection
    {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
    (hT : ∀ v h, Commute (gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)) T) :
    Commute (sectorProjection R b bm matter x y u u') T := by
  refine commute_starProjection _ (fun ψ hψ ↦ apply_mem_stringSector hT hψ)
    fun ψ hψ ↦ apply_mem_stringSector (fun v h ↦ ?_) hψ
  have h1 := congrArg star (hT v h⁻¹).eq
  rw [star_mul, star_mul, ContinuousLinearMap.star_eq_adjoint (gaugeL2 _ _ _ _ _),
    adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv, inv_inv] at h1
  exact h1.symm

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

include hl hr hM in
/-- **The projection on the sector preserves the energies of the string.** -/
theorem stringEnergy_eq_of_sectorProjection_ne_zero (hb : IsIrrepBasis R b)
    {C ℓ : ι → ℝ} {δ : Fin (L + 1) → m → ℝ} {o : Σ J, d J × d J} {μ₀ : m} {a M J W : ℝ}
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    (c : StringPart L) {z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
    (hzw : sectorProjection R b bm matter x y u u' (ketL2 w) z ≠ 0) :
    stringEnergy C ℓ δ o μ₀ A x y a M J W c z = stringEnergy C ℓ δ o μ₀ A x y a M J W c w := by
  classical
  have h1 : ∀ v h z w, gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 w) z ≠ 0 →
      stringEnergy C ℓ δ o μ₀ A x y a M J W c z = stringEnergy C ℓ δ o μ₀ A x y a M J W c w :=
    fun v h z w hzw ↦ by
      have h2 := sameSector_of_gaugeL2_ne_zero hl hr hM hb hδ (Pi.mulSingle v h) hzw
      exact stringEnergy_congr c (fun e _ _ ↦ h2.link e) (fun v _ ↦ h2.matter v)
        (fun e _ ↦ h2.idle e) fun v _ ↦ h2.site v
  -- the projection commutes with the projection on a value of the energy
  let ℓ := stringEnergy C ℓ δ o μ₀ A x y a M J W c
  have h2 : ∀ l, Commute (sectorProjection R b bm matter x y u u') (labelCut ℓ l) := fun l ↦ by
    refine commute_sectorProjection hl hr hM fun v h ↦ ext_ketL2_apply fun z w ↦ ?_
    change gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (labelCut ℓ l (ketL2 w)) z =
      labelCut ℓ l (gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 w)) z
    rw [labelCut_ketL2, labelCut_apply]
    by_cases h0 : gaugeL2 b bm (chain L) matter (Pi.mulSingle v h) (ketL2 w) z = 0
    · rw [h0, ite_self]
      split_ifs
      exacts [h0, by rw [map_zero]; rfl]
    · rw [show ℓ z = ℓ w from h1 v h z w h0]
      split_ifs
      exacts [rfl, by rw [map_zero]; rfl]
  by_contra hne
  refine hzw ?_
  have h3 := congrArg (fun φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) ↦ φ z)
    (DFunLike.congr_fun (h2 (ℓ w)).eq (ketL2 w))
  change sectorProjection R b bm matter x y u u' (labelCut ℓ (ℓ w) (ketL2 w)) z =
    labelCut ℓ (ℓ w) (sectorProjection R b bm matter x y u u' (ketL2 w)) z at h3
  rwa [labelCut_ketL2, ite_eq_left rfl, labelCut_apply, ite_eq_right hne] at h3

/-! ### The conditions on the local operators -/

/-- The energies of the sites in `X` are the same for configurations that agree on `X`. -/
theorem energyLabel_stringEnergy_congr {C ℓ : ι → ℝ} {δ : Fin (L + 1) → m → ℝ} {o : Σ J, d J × d J}
    {μ₀ : m} {a M J W : ℝ} {X : Finset (Fin L ⊕ Fin (L + 1))}
    {z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m} (h : ∀ e ∈ X, z e = w e) :
    energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z =
      energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X w := by
  funext c
  rw [energyLabel, energyLabel]
  split_ifs with hc
  · have h1 : ∀ s, stringSupport c = {s} → z s = w s := fun s hs ↦
      h s (Finset.singleton_subset_iff.1 (hs ▸ hc))
    refine stringEnergy_congr c (fun e t he ↦ ?_) (fun v hv ↦ ?_) (fun e he ↦ ?_) fun v hv ↦ ?_
    · rw [h1 (.inl e) (by rw [he]; rfl)]
    · rw [h1 (.inr v) (by rw [hv]; rfl)]
    · rw [h1 (.inl e) (by rw [he]; rfl)]
    · rw [h1 (.inr v) (by rw [hv]; rfl)]
  · rfl

variable {C ℓ : ι → ℝ} {δ : Fin (L + 1) → m → ℝ} {o : Σ J, d J × d J} {μ₀ : m} {a M J W : ℝ}
  {μ : Fin (L + 1) → m} {q : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m}
  {p : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m → ZMod 2}
  {r : Fin L ⊕ Fin (L + 1) → Fin L ⊕ Fin (L + 1) → Prop} [DecidableRel r]
  {X : Finset (Fin L ⊕ Fin (L + 1))}
  {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}

include hl hr hM in
/-- **A gauge-invariant local operator is a constant on the string.** -/
theorem exists_const_string (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hyL : y ≤ L)
    (hℓo : ∀ K, ℓ K = 0 → K = o.1) (hℓ0 : ℓ o.1 = 0) (hCA : 0 < a * C A) (ha : 0 < a) (hM0 : 0 < M)
    (hJ : 0 < J) (hW : 0 < W) (hδμ : ∀ v ν, δ v ν = 0 → ν = μ v)
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    (hq : IsStringReference δ o μ₀ A x y q) (hp : ∀ e k k', p (.inl e) k = p (.inl e) k')
    (hX : X ∈ stringSupports L x y) (hT : T ∈ fermionRegion p r X)
    (hTU : ∀ v h, Commute (gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)) T) :
    ∃ c : ℂ, ∀ ψ, IsStringState R b bm matter A x y u u' ψ →
      vacCut (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X
        (T (vacCut (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X ψ)) =
      c • vacCut (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X ψ := by
  obtain ⟨i, j, hij, hjL, hi, hj, rfl⟩ := hX
  set h := stringEnergy C ℓ δ o μ₀ A x y a M J W with hh
  have href : ∀ z, energyLabel h stringSupport (intervalSites L i j) z =
      energyLabel h stringSupport (intervalSites L i j) q →
      (∀ e, .inl e ∈ intervalSites L i j →
        (z (.inl e)).2 = μ₀ ∧ (z (.inl e)).1.1 = refLabel A o.1 x y e) ∧
      ∀ v, .inr v ∈ intervalSites L i j → z (.inr v) = (o, μ v) := fun z hz ↦
    eq_reference_of_energyLabel hℓo hCA ha hM0 hJ hW hδμ hℓ0 hq hz
  have hqμ : ∀ v, q (.inr v) = (o, μ v) := fun v ↦ Prod.ext (hq.site v) (hδμ v _ (hq.matter v))
  by_cases hpq : max i x < min j y
  swap
  · -- no link of the string in `X`
    refine ⟨_, fun ψ _ ↦ vacCut_mul_apply_of_unique hT (fun z hz s hs ↦ ?_) ψ⟩
    rcases s with e | v
    · obtain ⟨h1, h2⟩ := (href z hz).1 e hs
      rw [inl_mem_intervalSites] at hs
      have h3 : ¬(x ≤ (e : ℕ) ∧ (e : ℕ) < y) := by omega
      rw [refLabel_of_notMem h3] at h2
      have h4 := (hq.link e).trans (refLabel_of_notMem h3)
      have := hO.subsingleton
      refine Prod.ext ?_ (h1.trans (hq.idle e).symm)
      obtain ⟨⟨K, αβ⟩, hK⟩ : ∃ k, k = (z (.inl e)).1 := ⟨_, rfl⟩
      obtain ⟨⟨K', αβ'⟩, hK'⟩ : ∃ k, k = (q (.inl e)).1 := ⟨_, rfl⟩
      rw [← hK] at h2 ⊢
      rw [← hK'] at h4 ⊢
      obtain rfl : K = o.1 := h2
      obtain rfl : K' = o.1 := h4
      exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    · rw [(href z hz).2 v hs, hqμ]
  -- the string in `X` has the ends `P` and `P'`
  set P := max i x with hP
  set P' := min j y with hP'
  have hPL : P' ≤ L := by omega
  have hsub : ∀ e : ℕ, P ≤ e ∧ e < P' ↔ (i ≤ e ∧ e < j) ∧ (x ≤ e ∧ e < y) := fun e ↦ by omega
  have := R.irreducible A
  -- the states of the sector have the colours of the string
  have hcol : ∀ ψ, IsStringState R b bm matter A x y u u' ψ →
      IsColourState h stringSupport q (intervalSites L i j)
        (stringConfig L o μ₀ μ P P' (A := A)) ψ := fun ψ hψ ↦ by
    refine isColourState_stringConfig hl hr hM hb hO hμ hpq hPL
      (fun e h1 h2 ↦ inl_mem_intervalSites.2 ((hsub e).1 ⟨h1, h2⟩).1)
      (fun v h1 h2 ↦ inr_mem_intervalSites.2 (by omega)) (fun z hz e he ↦ ?_)
      (fun z hz ↦ (href z hz).2) fun v h1 h2 ↦ hψ.fixed v (by omega) (by omega)
    obtain ⟨h1, h2⟩ := (href z hz).1 e he
    refine ⟨h1, h2.trans ?_⟩
    rw [inl_mem_intervalSites] at he
    rw [refLabel]
    exact if_congr (by rw [hsub]; tauto) rfl rfl
  have hlabW : ∀ α γ k, energyLabel h stringSupport (intervalSites L i j)
      (stringConfig L o μ₀ μ P P' (A := A) α γ k) =
      energyLabel h stringSupport (intervalSites L i j) q := fun α γ k ↦ by
    funext c
    rw [energyLabel, energyLabel]
    split_ifs with hc
    swap
    · rfl
    have hlk : ∀ e, .inl e ∈ intervalSites L i j →
        (stringConfig L o μ₀ μ P P' (A := A) α γ k (.inl e)).1.1 = refLabel A o.1 x y e ∧
        (stringConfig L o μ₀ μ P P' (A := A) α γ k (.inl e)).2 = μ₀ := fun e he ↦ by
      rw [inl_mem_intervalSites] at he
      rw [stringConfig, refLabel]
      by_cases h1 : x ≤ (e : ℕ) ∧ (e : ℕ) < y
      · rw [ite_eq_left ((hsub e).2 ⟨he, h1⟩), ite_eq_left h1]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right fun h2 ↦ h1 ((hsub e).1 h2).2, ite_eq_right h1]
        exact ⟨rfl, rfl⟩
    have hc' : ∀ s, stringSupport c = {s} → s ∈ intervalSites L i j := fun s hs ↦
      Finset.singleton_subset_iff.1 (hs ▸ hc)
    refine stringEnergy_congr c (fun e t he ↦ ?_) (fun v _ ↦ ?_) (fun e he ↦ ?_) fun v _ ↦ ?_
    · exact (hlk e (hc' _ (by rw [he]; rfl))).1.trans (hq.link e).symm
    · rw [hqμ]; rfl
    · exact (hlk e (hc' _ (by rw [he]; rfl))).2.trans (hq.idle e).symm
    · rw [hqμ]; rfl
  obtain ⟨t⟩ := nonempty_of_isIrreducible _ (R.irreducible A)
  let vP : Fin (L + 1) := ⟨P, by omega⟩
  let vP' : Fin (L + 1) := ⟨P', by omega⟩
  -- the colours can be read off
  have hinj : ∀ α γ k α' γ' k', (∀ s ∈ intervalSites L i j,
      stringConfig L o μ₀ μ P P' (A := A) α γ k s =
        stringConfig L o μ₀ μ P P' (A := A) α' γ' k' s) →
      α = α' ∧ γ = γ' ∧ k = k' := fun α γ k α' γ' k' heq ↦ by
    have hl1 : ∀ e : Fin L, P ≤ e → (e : ℕ) < P' →
        stringColour P P' α γ k e = stringColour P P' α' γ' k' e ∧
        stringColour P P' α γ k (e + 1) = stringColour P P' α' γ' k' (e + 1) := fun e h1 h2 ↦ by
      have h3 := heq (.inl e) (inl_mem_intervalSites.2 ((hsub e).1 ⟨h1, h2⟩).1)
      rw [stringConfig, stringConfig, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩] at h3
      have h4 := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h3)).2
      exact Prod.mk.inj h4
    refine ⟨?_, ?_, funext fun v ↦ ?_⟩
    · have h1 := (hl1 ⟨P, by omega⟩ le_rfl hpq).1
      simp only at h1
      rwa [stringColour_of_le le_rfl, stringColour_of_le le_rfl] at h1
    · have h1 := (hl1 ⟨P' - 1, by omega⟩ (by simp only; omega) (by simp only; omega)).2
      simp only at h1
      rwa [stringColour_of_ge hpq (by omega), stringColour_of_ge hpq (by omega)] at h1
    · have h2 := Finset.mem_Ioo.1 v.property
      have h1 := (hl1 ⟨v.val, by omega⟩ h2.1.le h2.2).1
      simp only at h1
      rwa [stringColour_of_mem v.property, stringColour_of_mem v.property] at h1
  have hout : ∀ α γ k α' γ' k', ∀ s ∉ intervalSites L i j,
      stringConfig L o μ₀ μ P P' (A := A) α γ k s =
        stringConfig L o μ₀ μ P P' (A := A) α' γ' k' s :=
    fun α γ k α' γ' k' s hs ↦ by
    rcases s with e | v
    · rw [inl_mem_intervalSites] at hs
      rw [stringConfig, stringConfig, ite_eq_right fun h1 ↦ hs ((hsub e).1 h1).1,
        ite_eq_right fun h1 ↦ hs ((hsub e).1 h1).1]
    · rfl
  have hpar : ∀ α γ k α' γ' k', ∀ s ∈ intervalSites L i j,
      p s (stringConfig L o μ₀ μ P P' (A := A) α γ k s) =
        p s (stringConfig L o μ₀ μ P P' (A := A) α' γ' k' s) := fun α γ k α' γ' k' s _ ↦ by
    rcases s with e | v
    · exact hp _ _ _
    · rfl
  obtain ⟨c, hc⟩ := exists_vacCut_mul_apply (h := h) (I := stringSupport) (q := q) (R := R.rep A)
    (U := fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle vP g))
    (V := fun g ↦ gaugeL2 b bm (chain L) matter (Pi.mulSingle vP' g))
    (w := stringConfig L o μ₀ μ P P' (A := A)) hT (R.unitary A)
    (fun g α γ k ↦ gaugeL2_stringConfig_left hl hr hM hb hO hμ hpq hPL rfl g)
    (fun g α γ k ↦ gaugeL2_stringConfig_right hl hr hM hb hO hμ hpq hPL rfl g)
    (fun g ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv])
    (fun g ↦ by
      rw [ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv])
    (hTU vP) (hTU vP') (fun _ ↦ t) hinj hout hpar (fun z w ↦ energyLabel_stringEnergy_congr) hlabW
  refine ⟨c, fun ψ hψ ↦ hc ψ (hcol ψ hψ) (hcol _ ?_)⟩
  refine apply_mem_stringSector hTU ?_
  have h1 : Commute (sectorProjection R b bm matter x y u u')
      (vacCut h stringSupport q (intervalSites L i j)) :=
    commute_labelCut (fun c z w hzw ↦
      stringEnergy_eq_of_sectorProjection_ne_zero hl hr hM hb hδ c hzw) _ _
  have h2 := DFunLike.congr_fun h1.eq ψ
  have h3 : sectorProjection R b bm matter x y u u' ψ = ψ :=
    Submodule.starProjection_eq_self_iff.2 hψ
  change sectorProjection R b bm matter x y u u' _ =
    vacCut h stringSupport q (intervalSites L i j) (sectorProjection R b bm matter x y u u' ψ)
    at h2
  rw [h3] at h2
  exact Submodule.starProjection_eq_self_iff.1 h2

include hl hr hM in
/-- **A local change of the string costs energy**: at least half of the sum of all changes. -/
theorem excess_le_of_apply_ne_zero (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hxy : x < y)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hyL : y ≤ L)
    (hℓ : ∀ K, 0 ≤ ℓ K) (hℓC : ∀ K, ℓ K ≤ C K) (hC0 : C o.1 = 0)
    (hℓo : ∀ K, ℓ K = 0 → K = o.1) (hℓ0 : ℓ o.1 = 0) (hCA : 0 < a * C A)
    (ha : 0 < a) (hM0 : 0 < M) (hJ : 0 < J) (hW : 1 ≤ W) (hδμ : ∀ v ν, δ v ν = 0 → ν = μ v)
    (hδ0 : ∀ v ν, 0 ≤ δ v ν)
    (hδi : ∀ v ν, (∀ h, ((matter v).charge h).val (bm ν) = bm ν) ∨ 1 ≤ δ v ν)
    (hq : IsStringReference δ o μ₀ A x y q) (hX : X ∈ stringSupports L x y)
    (hcard : 3 * (a * C A) * X.card ≤ 2 * M) (hT : T ∈ fermionRegion p r X)
    (hTU : ∀ v h, Commute (gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)) T)
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)}
    (hψ : IsStringState R b bm matter A x y u u' ψ)
    (hPψ : vacCut (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X ψ = ψ)
    {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × m} (hz : T ψ z ≠ 0) :
    excess (stringWeight W) (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport q X
        (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z) ≤
      2 * (weightedEnergy (stringWeight W)
          (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X z) -
        weightedEnergy (stringWeight W)
          (energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q)) := by
  classical
  have hTψ : IsStringState R b bm matter A x y u u' (T ψ) := apply_mem_stringSector hTU hψ
  obtain ⟨w, hw, hψw⟩ := exists_ne_zero_of_apply_ne_zero hz
  have hzw : ∀ s ∉ X, z s = w s := fun s hs ↦ by
    by_contra h1
    exact hw (apply_eq_zero_of_mem_fermionRegion hT ⟨s, hs, h1⟩)
  have hwl : energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X w =
      energyLabel (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport X q := by
    by_contra h1
    refine hψw ?_
    rw [← hPψ, vacCut, labelCut_apply, ite_eq_right h1]
  obtain ⟨hwl1, hwl2⟩ := eq_reference_of_energyLabel hℓo hCA ha hM0 hJ (one_pos.trans_le hW) hδμ
    hℓ0 hq hwl
  obtain ⟨i, j, hij, hjL, hi, hj, rfl⟩ := hX
  -- the representations just outside the interval are those of the reference
  obtain ⟨h1, h2⟩ := hψ.fst_eq_outer (O := o.1) hl hr hM hb hψw hij hjL hi hj
    (fun e h1 h2 ↦ (hwl1 e (inl_mem_intervalSites.2 ⟨h1, h2⟩)).2)
    (fun v h1 h2 h ↦ by rw [hwl2 v (inr_mem_intervalSites.2 ⟨h1, h2⟩)]; exact hμ v h)
  have hcard' : (Finset.univ.filter fun e : Fin L ↦ .inl e ∈ intervalSites L i j).card ≤
      (intervalSites L i j).card :=
    Finset.card_le_card_of_injOn Sum.inl (fun e he ↦ (Finset.mem_filter.1 he).2)
      Sum.inl_injective.injOn
  have hquark : ∀ v, ¬IsInvariantAt bm matter z v → 1 ≤ δ v (z (.inr v)).2 := fun v hv ↦
    (hδi v _).resolve_left hv
  refine excess_stringEnergy_le hℓ hℓC hC0 hδ0 ha.le hM0.le hJ.le hW hq
    (le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard') (by positivity)) hcard)
    fun e he hxe hey hne ↦ ?_
  rw [inl_mem_intervalSites] at he
  obtain ⟨⟨v, hv1, hv2, hv⟩, w', hw1, hw2, hw'⟩ := hTψ.exists_quarks (O := o.1) hl hr hM hb hO hu
    hu' hxy hyL hz hjL
    (fun e he ↦ by
      rw [hzw _ fun h3 ↦ by rw [inl_mem_intervalSites] at h3; omega]; exact h1 e he)
    (fun e he ↦ by
      rw [hzw _ fun h3 ↦ by rw [inl_mem_intervalSites] at h3; omega]; exact h2 e he)
    e he.1 he.2 hxe hey hne
  refine ⟨v, w', fun h3 ↦ ?_, inr_mem_intervalSites.2 ⟨hv1, by omega⟩,
    inr_mem_intervalSites.2 ⟨by omega, hw2⟩, hquark v hv, hquark w' hw'⟩
  rw [h3] at hv2
  omega

variable (b bm matter) in
/-- The gauge rotations at the vertices. -/
def vertexRotations : Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)) :=
  {U | ∃ v h, U = gaugeL2 b bm (chain L) matter (Pi.mulSingle v h)}

include hl hr hM in
/-- **The string is a reference state.** The local operators are the even operators on the supports
that commute with a set `𝒲` of symmetries of the energies, which contains the gauge rotations, on
the sector of the static charges. A set is small if `3 a C(A) |X| ≤ 2 M` and `a C(A) |X| ≤ J W`.
There is no condition on the distance of the charges or on the length of the chain. -/
theorem isReference_string (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hu : u ≠ 0)
    (hu' : u' ≠ 0) (hxy : x < y) (hyL : y ≤ L) (hAO : A ≠ o.1)
    (hμ : ∀ v h, ((matter v).charge h).val (bm (μ v)) = bm (μ v)) (hC0 : C o.1 = 0)
    (hℓ0 : ℓ o.1 = 0) (hℓC : ∀ K, ℓ K ≤ C K)
    (hℓJ : ∀ K ≠ o.1, J ≤ a * ℓ K) (ha : 0 < a) (hJ : 0 < J) (hJM : J ≤ M) (hW : 1 ≤ W)
    (hδμ : ∀ v ν, δ v ν = 0 → ν = μ v) (hδ0 : ∀ v ν, 0 ≤ δ v ν)
    (hδ1 : ∀ v ν, δ v ν ≠ 0 → 1 ≤ δ v ν)
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    (hq : IsStringReference δ o μ₀ A x y q) (hp : ∀ e k k', p (.inl e) k = p (.inl e) k')
    (hpr : IsOddOrder (X := fun _ : Fin L ⊕ Fin (L + 1) ↦ (Σ J, d J × d J) × m) p r)
    {Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)} (hΩ : ‖Ω‖ = 1)
    (hΩs : IsStringState R b bm matter A x y u u' Ω)
    (hΩh : ∀ z, Ω z ≠ 0 → ∀ c, stringEnergy C ℓ δ o μ₀ A x y a M J W c z =
      stringEnergy C ℓ δ o μ₀ A x y a M J W c q)
    {𝒲 : Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m))}
    (h𝒲 : vertexRotations b bm matter ⊆ 𝒲)
    (hU : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × m)))
    (hUh : ∀ U ∈ 𝒲, ∀ c z w, U (ketL2 w) z ≠ 0 → stringEnergy C ℓ δ o μ₀ A x y a M J W c z =
      stringEnergy C ℓ δ o μ₀ A x y a M J W c w) :
    IsReference (stringWeight W) (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport J q
      (fun X ↦ 3 * (a * C A) * X.card ≤ 2 * M ∧ a * C A * X.card ≤ J * W)
      (sectorSpace (symmetricSpace (stringEnergy C ℓ δ o μ₀ A x y a M J W) stringSupport p r
        (stringSupports L x y) 𝒲)
        (sectorProjection R b bm matter x y u u'))
      (sectorProjection R b bm matter x y u u') Ω := by
  classical
  have hM0 : 0 < M := hJ.trans_le hJM
  have hW0 : 0 < W := one_pos.trans_le hW
  have hCA : 0 < a * C A :=
    (hJ.trans_le (hℓJ A hAO)).trans_le (mul_le_mul_of_nonneg_left (hℓC A) ha.le)
  have hℓpos : ∀ K ≠ o.1, 0 < ℓ K := fun K hK ↦ pos_of_mul_pos_right (hJ.trans_le (hℓJ K hK)) ha.le
  have hℓ : ∀ K, 0 ≤ ℓ K := fun K ↦ by
    by_cases hK : K = o.1
    exacts [by rw [hK, hℓ0], (hℓpos K hK).le]
  have hℓo : ∀ K, ℓ K = 0 → K = o.1 := fun K hK ↦ by
    by_contra h1
    exact (hℓpos K h1).ne' hK
  have hδi : ∀ v ν, (∀ h, ((matter v).charge h).val (bm ν) = bm ν) ∨ 1 ≤ δ v ν := fun v ν ↦ by
    by_cases h1 : δ v ν = 0
    · exact .inl fun h ↦ by rw [hδμ v ν h1]; exact hμ v h
    · exact .inr (hδ1 v ν h1)
  set h := stringEnergy C ℓ δ o μ₀ A x y a M J W with hh
  set 𝒮 := stringSupports L x y
  have hQh : ∀ c z w, sectorProjection R b bm matter x y u u' (ketL2 w) z ≠ 0 → h c z = h c w :=
    fun c z w ↦ stringEnergy_eq_of_sectorProjection_ne_zero hl hr hM hb hδ c
  have hloc : IsLocalSpace h stringSupport (symmetricSpace h stringSupport p r 𝒮 𝒲) :=
    isLocalSpace_symmetricSpace hpr (fun X hX Y hY ↦ union_mem_stringSupports hX hY) hU
      fun X hX T hT ↦ ((mem_symmetricSpace hX).1 hT).2.1
  have hcomm : ∀ X ∈ 𝒮, ∀ T ∈ symmetricSpace h stringSupport p r 𝒮 𝒲 X, ∀ v g,
      Commute (gaugeL2 b bm (chain L) matter (Pi.mulSingle v g)) T := fun X hX T hT v g ↦
    ((mem_symmetricSpace hX).1 hT).2.2 _ (h𝒲 ⟨v, g, rfl⟩)
  have hF : ∀ ψ, sectorProjection R b bm matter x y u u' ψ = ψ →
      IsStringState R b bm matter A x y u u' ψ := fun ψ hψ ↦
    Submodule.starProjection_eq_self_iff.1 hψ
  have hidem : ∀ ψ, sectorProjection R b bm matter x y u u'
      (sectorProjection R b bm matter x y u u' ψ) = sectorProjection R b bm matter x y u u' ψ :=
    fun ψ ↦ Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ ψ)
  refine isReference_sectorSpace hloc (isSelfAdjoint_starProjection _)
    (ContinuousLinearMap.ext hidem) (Submodule.starProjection_norm_le _) hQh (fun X T hT ↦ ?_)
    (one_le_stringWeight hW)
    (fun c z ↦ stringEnergy_nonneg hℓ hℓC hδ0 ha.le hM0.le hJ.le hW0.le c z) (fun X Z hXZ hZ ↦ ?_)
    (fun X z _ hz ↦ le_excess_stringEnergy hℓJ hℓC hC0 hℓ0 ha.le hAO hδ1 hJ.le hJM hW0 hq hz)
    (fun X hX ↦ ?_)
    (fun X T hT D g hD ↦ diagonal_mul_mem_symmetricSpace (fun c z w hzw ↦ ?_) hUh hT hD)
    (fun X ↦ ?_) (fun X hX T hT ↦ ?_) (fun X hX T hT ψ hψ hPψ z hz _ ↦ ?_) hΩ
    (Submodule.starProjection_eq_self_iff.2 hΩs) hΩh
  · by_cases hX : X ∈ 𝒮
    · exact commute_sectorProjection hl hr hM (hcomm X hX T hT)
    · rw [eq_zero_of_mem_symmetricSpace hX hT]
      exact Commute.zero_right _
  · have h1 : (X.card : ℝ) ≤ Z.card := by exact_mod_cast Finset.card_le_card hXZ
    exact ⟨(mul_le_mul_of_nonneg_left h1 (by positivity)).trans hZ.1,
      (mul_le_mul_of_nonneg_left h1 hCA.le).trans hZ.2⟩
  · refine labelEnergy_reference_le hC0 hℓ0 hCA.le hW0 hq (le_trans ?_ hX.2)
    refine mul_le_mul_of_nonneg_left ?_ hCA.le
    exact_mod_cast Finset.card_le_card_of_injOn Sum.inl (fun e he ↦ (Finset.mem_filter.1 he).2)
      Sum.inl_injective.injOn
  · have h1 : ∀ s, stringSupport c = {s} → z s = w s := fun s hs ↦
      hzw s (by rw [hs]; exact Finset.mem_singleton_self s)
    refine stringEnergy_congr c (fun e t he ↦ ?_) (fun v hv ↦ ?_) (fun e he ↦ ?_) fun v hv ↦ ?_
    · rw [h1 (.inl e) (by rw [he]; rfl)]
    · rw [h1 (.inr v) (by rw [hv]; rfl)]
    · rw [h1 (.inl e) (by rw [he]; rfl)]
    · rw [h1 (.inr v) (by rw [hv]; rfl)]
  · by_cases hX : X ∈ 𝒮
    swap
    · exact .inl fun T hT ↦ eq_zero_of_mem_symmetricSpace hX hT
    refine .inr ((mem_symmetricSpace hX).2 ⟨one_mem _, fun c _ z w hzw ↦ ?_,
      fun U _ ↦ Commute.one_right U⟩)
    by_contra h0
    refine hzw ?_
    change ketL2 w z = 0
    rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (by rw [h1])]
  · by_cases hX' : X ∈ 𝒮
    swap
    · refine ⟨0, fun ψ _ ↦ ?_⟩
      rw [eq_zero_of_mem_symmetricSpace hX' hT, zero_smul]
      exact map_zero _
    obtain ⟨c, hc⟩ := exists_const_string (u := u) (u' := u') hl hr hM hb hO hμ hyL hℓo hℓ0 hCA ha
      hM0 hJ hW0 hδμ hδ hq hp hX' ((mem_symmetricSpace hX').1 hT).1 (hcomm X hX' T hT)
    exact ⟨c, fun ψ hψ ↦ hc ψ (hF ψ hψ)⟩
  · by_cases hX' : X ∈ 𝒮
    swap
    · exact absurd (by rw [eq_zero_of_mem_symmetricSpace hX' hT]; rfl) hz
    exact excess_le_of_apply_ne_zero hl hr hM hb hO hu hu' hxy hμ hyL hℓ hℓC hC0 hℓo hℓ0 hCA ha hM0
      hJ hW hδμ hδ0 hδi hq hX' hX.1 ((mem_symmetricSpace hX').1 hT).1 (hcomm X hX' T hT)
      (hF ψ hψ) hPψ hz

end Sector

end MatterSites

end YangMills

end LGT

end
