/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertices
import LGTLean.Examples.MesonVector
import LGTLean.Examples.StringLifetimeTorus

/-!
# The meson as a reference state

`LGT.YangMills.MatterSites.numberNet` is the net of the gauge-invariant even operators that conserve
the number of the fermions. On an open chain with staggered fermions of a mass `M` the bare meson is
a reference state in the sense of `LGT.IsGappedReference` for the intervals `X` that do not contain
both ends of the meson and with `a C(A) (ℓ + 1) ≤ M`, `ℓ` the number of the links in `X`:
`LGT.YangMills.MatterSites.isGappedReference_meson`. The projections are those on the labels of the
meson in `X` and on the singlets at the vertices with both colour indices in `X`.

The change of the energy can be negative: a quark that moves inwards shortens the string. In
comparison with the string between static charges
(`LGT.YangMills.MatterSites.isGappedReference_string`) only intervals are allowed. For the
union of two small sets near the two ends there are changes without a change of the energy, since
both quarks can move in the same direction.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail LGT.UniformTrotter
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

/-! ### Operators that conserve the number of the fermions -/

section Net

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {rk : V ↪ ℕ} {X : Finset (E ⊕ V)}
  {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)}

variable (b o Λ) in
/-- **The gauge-invariant even operators that conserve the number of the fermions.** -/
def numberNet (rk : V ↪ ℕ) : LocalNet ℂ (E ⊕ V)
    (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)) :=
  (quarkNet b o Λ rk).commutant (Set.range fun N : ℕ ↦ cut {x | fermionCount x = N})

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem mem_numberNet : T ∈ (numberNet b o Λ rk).region X ↔ T ∈ (quarkNet b o Λ rk).region X ∧
    ∀ x y, T (ketL2 y) x ≠ 0 → fermionCount x = fermionCount y := by
  rw [numberNet, LocalNet.mem_commutant_region]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) ↦ φ x)
      (DFunLike.congr_fun (h _ ⟨fermionCount y, rfl⟩) (ketL2 y))
    change cut {x | fermionCount x = fermionCount y} (T (ketL2 y)) x =
      T (cut {x | fermionCount x = fermionCount y} (ketL2 y)) x at h1
    by_contra hne
    rw [cut_apply_of_notMem hne, LocalCutoff.cut_ketL2_of_mem
      (by rfl : y ∈ {x | fermionCount x = fermionCount y})] at h1
    exact hxy h1.symm
  · rintro _ ⟨N, rfl⟩
    exact (commute_cut_of_apply_ne_zero fun x y hxy ↦ by
      change fermionCount x = N ↔ fermionCount y = N
      rw [h x y hxy]).eq

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isClosed_numberNet : IsClosed ((numberNet b o Λ rk).region X :
    Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n))) := by
  have h1 : ((numberNet b o Λ rk).region X :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n) →L[ℂ]
        ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n))) =
      ((quarkNet b o Λ rk).region X : Set _) ∩
        ⋂ g ∈ Set.range fun N : ℕ ↦ cut {x : E ⊕ V → (Σ J, d J × d J) × Finset n |
          fermionCount x = N}, {T | g * T = T * g} := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact LocalNet.mem_commutant_region
  rw [h1]
  exact isClosed_gaugeEvenNet.inter (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦ isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
include hU hl hr

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem star_mem_numberNet (hT : T ∈ (numberNet b o Λ rk).region X) :
    star T ∈ (numberNet b o Λ rk).region X := by
  obtain ⟨h1, h2⟩ := mem_numberNet.1 hT
  refine mem_numberNet.2 ⟨star_mem_gaugeEvenNet hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary h1, fun x y hxy ↦ ?_⟩
  rw [star_ketL2_apply] at hxy
  exact (h2 y x fun h ↦ hxy (by rw [h, star_zero])).symm

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The terms of the Hamiltonian conserve the number of the fermions. -/
theorem quarkTerm_mem_numberNet {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
    {h : (Σ J, d J × d J) → ℕ} (hUl : IsUnitaryLink b h (linkU D) (linkUrev D)) (i : P ⊕ E) :
    quarkTerm b Λ plaq β t rk i ∈ (numberNet b o Λ rk).region (fermionSites plaq i) :=
  mem_numberNet.2 ⟨quarkTerm_mem_quarkNet hU hl hr hUl i, fun _ _ hxy ↦
    fermionCount_of_quarkTerm_ne_zero hU rk hUl i hxy⟩

/-- The functions of the sectors on `X` are in the net. -/
theorem mulOp_mem_numberNet [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (hb : IsIrrepBasis R b) {f : V → Bool}
    {g : (E ⊕ V → (Σ J, d J × d J) × Finset n) → ℝ} {c : ℝ} (hg : ∀ z, |g z| ≤ c)
    (hgS : ∀ z w, SameSector (quarkCount f) z w → g z = g w)
    (hgX : ∀ z w : E ⊕ V → (Σ J, d J × d J) × Finset n, (∀ s ∈ X, z s = w s) → g z = g w) :
    mulOp g c hg ∈ (numberNet b o Λ rk).region X := by
  refine mem_numberNet.2 ⟨mulOp_mem_quarkNet hU hl hr hb hg hgS hgX, fun x y hxy ↦ ?_⟩
  rw [mulOp_apply, ketL2_apply] at hxy
  rw [show x = y from by_contra fun h0 ↦ hxy (by rw [ite_eq_right h0, mul_zero])]

/-- The energy without the hopping is on-site for these operators. -/
theorem isOnSite_numberNet [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (hb : IsIrrepBasis R b) {f : V → Bool} {C : ι → ℝ} {a M : ℝ} :
    IsOnSite (numberNet (n := n) b o Λ rk) (MatterLattice.latticeEnergy (fun k ↦ C k.1)
      (fun _ ↦ a) fun v ν ↦ M * quarkCount f v ν) := by
  refine (isOnSite_quarkNet hU hl hr hb).commutant ?_
  rintro _ ⟨N, rfl⟩ s
  refine commute_cut_of_apply_ne_zero fun x y hxy ↦ ?_
  rw [phase_apply, ketL2_apply] at hxy
  rw [show x = y from by_contra fun h0 ↦ hxy (by rw [ite_eq_right h0, mul_zero])]

end Net

/-! ### The meson -/

section Meson

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J} {A : ι}
  {L y₁ y₂ : ℕ} {f : Fin (L + 1) → Bool} {rk : Fin (L + 1) ↪ ℕ}
  {x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n} {C : ι → ℝ} {a M : ℝ}
  {X : Finset (Fin L ⊕ Fin (L + 1))}

omit [LinearOrder n] in
/-- The number of the fermions is a function of the number of the quarks. -/
theorem card_eq_of_quarkDefect_eq {v : Fin (L + 1)} {ν ν' : Finset n}
    (h : quarkDefect f v ν = quarkDefect f v ν') : ν.card = ν'.card :=
  card_eq_of_quarkCount_eq f v h

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [LinearOrder n] in
theorem IsMesonOn.congr (h : ∀ u ∈ X, x u = y u) (hy : IsMesonOn o A y₁ y₂ f X y) :
    IsMesonOn o A y₁ y₂ f X x where
  link e he := by rw [h _ he]; exact hy.link e he
  idle e he := by rw [h _ he]; exact hy.idle e he
  site v hv := by rw [h _ hv]; exact hy.site v hv
  matter v hv := by rw [h _ hv]; exact hy.matter v hv

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [LinearOrder n] in
theorem IsMesonOn.mono {X' : Finset (Fin L ⊕ Fin (L + 1))} (hX : X' ⊆ X)
    (hy : IsMesonOn o A y₁ y₂ f X y) : IsMesonOn o A y₁ y₂ f X' y where
  link e he := hy.link e (hX he)
  idle e he := hy.idle e (hX he)
  site v hv := hy.site v (hX hv)
  matter v hv := hy.matter v (hX hv)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [LinearOrder n] in
/-- The energy of the meson in `X`. -/
theorem IsMesonOn.partEnergy_eq (hx : IsMesonOn o A y₁ y₂ f X x) (hy : IsMesonOn o A y₁ y₂ f X y) :
    partEnergy C (quarkDefect f) a M X x = partEnergy C (quarkDefect f) a M X y := by
  rw [partEnergy, partEnergy]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he ↦ ?_)
    (Finset.sum_congr rfl fun v hv ↦ ?_)
  · rw [hx.link e (Finset.mem_filter.1 he).2, hy.link e (Finset.mem_filter.1 he).2]
  · rw [hx.matter v (Finset.mem_filter.1 hv).2, hy.matter v (Finset.mem_filter.1 hv).2]

variable (b o A y₁ y₂ f) in
/-- **The projection on the bare meson in `X`.** -/
abbrev mesonProj (X : Finset (Fin L ⊕ Fin (L + 1))) :
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) :=
  refProj b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D)
    (IsMesonOn o A y₁ y₂ f X) (closedVertices y₁ y₂ X) X

variable (y₁ y₂) in
/-- The small sets: intervals without one of the ends of the meson, in which the electric energy of
the string is less than the mass of a quark. -/
structure IsMesonSmall (g M : ℝ) (X : Finset (Fin L ⊕ Fin (L + 1))) : Prop where
  interval : IsChainInterval X
  ends : ∀ v v' : Fin (L + 1), (v : ℕ) = y₁ → (v' : ℕ) = y₂ → .inr v ∈ X → .inr v' ∉ X
  energy : g * ((Finset.univ.filter fun e ↦ (.inl e : Fin L ⊕ Fin (L + 1)) ∈ X).card + 1) ≤ M

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  (hD : (mulVecRepresentation D).IsIrreducible)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1) (hy : y₁ < y₂) (hyL : y₂ ≤ L)
  (hA₁ : ∀ v : Fin (L + 1), (v : ℕ) = y₁ →
    Nonempty ((mulVecRepresentation (conjRep (quarkRep D (f v)))).Equiv
      (mulVecRepresentation (R.rep A))))
  (hA₂ : ∀ v : Fin (L + 1), (v : ℕ) = y₂ →
    Nonempty ((mulVecRepresentation (R.rep A)).Equiv (mulVecRepresentation (quarkRep D (f v)))))
  {Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
  (hΩ : ‖Ω‖ = 1) (hΩg : ∀ v h, chainRotation b L v h Ω = Ω)
  (hΩm : ∀ x, Ω x ≠ 0 → IsMesonOn o A y₁ y₂ f Finset.univ x)

include hl hr hU hb

/-- The projection commutes with the rotations restricted to `X`. -/
theorem commute_mesonProj_partialL2 (g : Fin (L + 1) → G) :
    Commute (mesonProj b o A y₁ y₂ f X)
      (partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) X g) :=
  commute_refProj_partialL2 (δ := quarkDefect f) hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary hb
    (fun v g ν ν' h ↦ quarkDefect_eq_of_charge f v g ν ν' h)
    (fun _ _ h hy ↦ hy.of_sameSector h) g

/-- **The projection is a gauge-invariant even operator on `X` that conserves the number of the
fermions.** -/
theorem mesonProj_mem_numberNet :
    mesonProj b o A y₁ y₂ f X ∈ (numberNet b o (chain L) rk).region X := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have hPX : ∀ x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
      (∀ u ∈ X, x u = y u) → IsMesonOn o A y₁ y₂ f X y → IsMesonOn o A y₁ y₂ f X x :=
    fun _ _ h hy ↦ hy.congr h
  have hcard : ∀ {x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n},
      IsMesonOn o A y₁ y₂ f X x → IsMesonOn o A y₁ y₂ f X y → ∀ v, .inr v ∈ X →
        (x (.inr v)).2.card = (y (.inr v)).2.card := fun hx hy v hv ↦
    card_eq_of_quarkDefect_eq (f := f) ((hx.matter v hv).trans (hy.matter v hv).symm)
  have hout : ∀ x y, mesonProj b o A y₁ y₂ f X (ketL2 y) x ≠ 0 → ∀ u ∉ X, x u = y u :=
    fun x y hxy u hu ↦ by_contra fun hne ↦ hxy ((mem_configNet_region_iff.1
      (refProj_mem_configNet hl hr hM hPX)).1 x y ⟨u, hu, hne⟩)
  refine mem_numberNet.2 ⟨mem_gaugeEvenNet.2 ⟨refProj_mem_evenNet hl hr hM hPX
    fun x y hx hy v hv ↦ ?_, commute_refProj_gaugeL2 (δ := quarkDefect f) hl hr hM hb
      (fun v g ν ν' h ↦ quarkDefect_eq_of_charge f v g ν ν' h)
      (fun _ _ h hy ↦ hy.of_sameSector h) hPX, fun x y hxy u ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · simp only [fockSign, hcard hx hy v hv]
  · by_cases hu : u ∈ X
    · obtain ⟨h1, h2⟩ := of_refProj_ne_zero hxy
      rcases u with e | v
      · exact iff_of_true (h1.idle e hu) (h2.idle e hu)
      · exact iff_of_true (h1.site v hu) (h2.site v hu)
    · have h1 := hout x y hxy u hu
      rcases u with e | v
      · change (x _).2 = _ ↔ (y _).2 = _
        rw [h1]
      · change (x _).1 = _ ↔ (y _).1 = _
        rw [h1]
  · obtain ⟨h1, h2⟩ := of_refProj_ne_zero hxy
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : .inr v ∈ X
    · exact hcard h1 h2 v hv
    · rw [hout x y hxy _ hv]

include hdet hO hy hyL hΩg hΩm in
/-- The projections fix the bare meson. -/
theorem mesonProj_apply_state : mesonProj b o A y₁ y₂ f X Ω = Ω := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  -- the rotations of a set without the indices of the meson at `v`
  have key : ∀ (Z : Finset (Fin L ⊕ Fin (L + 1))) (v : Fin (L + 1)) (h : G),
      (∀ e : Fin L, .inl e ∈ Z → (e : ℕ) = v ∨ (e : ℕ) + 1 = v → ¬(y₁ ≤ e ∧ (e : ℕ) < y₂)) →
      (.inr v ∈ Z → (v : ℕ) ≠ y₁ ∧ (v : ℕ) ≠ y₂) →
      partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) Z
        (Pi.mulSingle v h) Ω = Ω := fun Z v h h1 h2 ↦ by
    have h3 := (hasSum_smul_ketL2 Ω).mapL (partialL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) Z (Pi.mulSingle v h))
    refine h3.unique ((hasSum_smul_ketL2 Ω).congr_fun fun x ↦ ?_)
    rw [map_smul]
    by_cases hx : Ω x = 0
    · rw [hx, zero_smul, zero_smul]
    · obtain ⟨α, ρ, i, j, rfl⟩ := exists_mesonConfig hO hy hyL (hΩm x hx)
      rw [partialL2_ketL2_neutral hl hr hM hb (isNeutralAt_mesonConfig hdet hO α ρ i j
        (fun e he h4 ↦ h1 e he (h4.imp (congrArg (Fin.val (n := L + 1)))
          (congrArg (Fin.val (n := L + 1))))) h2)]
  refine refProj_eq_self ⟨fun x hx ↦ (hΩm x hx).mono (Finset.subset_univ X), fun v hv h ↦ ?_⟩
  -- the indices at `v` are in `X`
  have hin : (∀ e : Fin L, .inl e ∈ Xᶜ → (e : ℕ) = v ∨ (e : ℕ) + 1 = v →
      ¬(y₁ ≤ e ∧ (e : ℕ) < y₂)) → (.inr v ∈ Xᶜ → (v : ℕ) ≠ y₁ ∧ (v : ℕ) ≠ y₂) →
      partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) X
        (Pi.mulSingle v h) Ω = Ω := fun h1 h2 ↦ by
    have h3 := hΩg v h
    rwa [chainRotation, ← Finset.union_compl X, partialL2_union hl hr hM disjoint_compl_right,
      mul_apply_eq_comp, key Xᶜ v h h1 h2] at h3
  have hlink : ∀ {k : ℕ} {e : Fin L}, (e : ℕ) = k → LinkIn X k → .inl e ∈ X :=
    fun {k e} h1 ⟨e', h2, h3⟩ ↦ by rwa [show e = e' from Fin.ext (h1.trans h2.symm)]
  obtain ⟨h1, h2, h3⟩ := hv
  by_cases hv1 : (v : ℕ) = y₁
  · by_cases hX : .inr v ∈ X
    · refine hin (fun e he h4 h5 ↦ ?_) fun h4 ↦ (Finset.mem_compl.1 h4 hX).elim
      exact Finset.mem_compl.1 he (hlink (by omega) ((h1 hv1).1 hX))
    · refine key X v h (fun e he h4 h5 ↦ hX ((h1 hv1).2 ⟨e, by omega, he⟩)) fun h4 ↦ (hX h4).elim
  by_cases hv2 : (v : ℕ) = y₂
  · by_cases hX : .inr v ∈ X
    · refine hin (fun e he h4 h5 ↦ ?_) fun h4 ↦ (Finset.mem_compl.1 h4 hX).elim
      exact Finset.mem_compl.1 he (hlink (by omega) ((h2 hv2).1 hX))
    · refine key X v h (fun e he h4 h5 ↦ hX ((h2 hv2).2 ⟨e, by omega, he⟩)) fun h4 ↦ (hX h4).elim
  by_cases hv3 : y₁ < v ∧ (v : ℕ) < y₂
  · have h4 := h3 hv3.1 hv3.2
    by_cases hX : LinkIn X v
    · refine hin (fun e he h5 h6 ↦ Finset.mem_compl.1 he ?_) fun _ ↦ ⟨hv1, hv2⟩
      rcases h5 with h5 | h5
      exacts [hlink h5 hX, hlink (by omega) (h4.2 hX)]
    · refine key X v h (fun e he h5 h6 ↦ hX ?_) fun _ ↦ ⟨hv1, hv2⟩
      rcases h5 with h5 | h5
      exacts [⟨e, h5, he⟩, h4.1 ⟨e, by omega, he⟩]
  · exact key X v h (fun e he h5 h6 ↦ by omega) fun _ ↦ ⟨hv1, hv2⟩

include hdet hD hO hy hyL hA₁ hA₂ hΩ hΩg hΩm

/-- **The bare meson is a reference state**: every change by a local operator on a small interval
changes the energy by at least `a C(A)`. -/
theorem isGappedReference_meson (hCo : C o.1 = 0) (hCA : 0 < C A) (hC : ∀ J, 0 ≤ C J) (ha : 0 < a) :
    ∃ (E : Finset (Fin L ⊕ Fin (L + 1)) → ℝ) (E₀ : ℝ),
      IsGappedReference (numberNet b o (chain L) rk) (bareEnergy (n := n) C f a M)
        (IsMesonSmall y₁ y₂ (a * C A) M) (a * C A) (partEnergy C (quarkDefect f) a M) E
        (mesonProj b o A y₁ y₂ f) E₀ Ω := by
  classical
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have hA : A ≠ o.1 := fun h ↦ by rw [h, hCo] at hCA; exact lt_irrefl _ hCA
  obtain ⟨z, hz⟩ : ∃ z, Ω z ≠ 0 := by
    by_contra! h
    rw [show Ω = 0 from lp.ext (funext h), norm_zero] at hΩ
    exact zero_ne_one hΩ
  have hzm := hΩm z hz
  have hδ : ∀ (v : Fin (L + 1)) (g : G) (ν ν' : Finset n), (FermionFock.basis n).repr
      (((FermionFock.matter D).charge g).val (FermionFock.basis n ν)) ν' ≠ 0 →
        quarkDefect f v ν' = quarkDefect f v ν :=
    fun v g ν ν' h ↦ quarkDefect_eq_of_charge f v g ν ν' h
  -- the operators commute with the restricted rotations
  have hcomm : ∀ {X T}, T ∈ (numberNet b o (chain L) rk).region X → ∀ v h, Commute T
      (partialL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) X
        (Pi.mulSingle v h)) := fun {X T} hT v h ↦ by
    obtain ⟨h1, h2, -⟩ := mem_gaugeEvenNet.1 (mem_numberNet.1 hT).1
    exact commute_partialL2 (δ := quarkDefect f) hl hr hM hb hδ
      (fun v ν ν' h ↦ by simp only [fockSign, card_eq_of_quarkDefect_eq h]) _ h1 (h2 _)
  have hout : ∀ {X T}, T ∈ (numberNet b o (chain L) rk).region X → ∀ x y, T (ketL2 y) x ≠ 0 →
      ∀ u ∉ X, x u = y u := fun {X T} hT x y hxy u hu ↦ by_contra fun hne ↦
    let _ := rankOrder rk
    hxy (apply_eq_zero_of_mem_fermionRegion
      (mem_gaugeEvenNet.1 (mem_numberNet.1 hT).1).1 ⟨u, hu, hne⟩)
  refine ⟨fun X ↦ partEnergy C (quarkDefect f) a M X z, bareEnergy C f a M z,
    { gap_pos := mul_pos ha hCA
      isClosed := fun X ↦ isClosed_numberNet
      star_mem := fun X T hT ↦ star_mem_numberNet hU hl hr hT
      proj_mem := fun X _ ↦ mesonProj_mem_numberNet hl hr hU hb
      star_proj := fun _ _ ↦ star_refProj
      proj_mul_self := fun _ _ ↦ refProj_mul_self
      cutoff_mem := fun X _ θ c hθ ↦ mulOp_mem_numberNet hU hl hr hb (f := f) _ (fun z w h ↦ ?_)
        fun z w h ↦ by rw [partEnergy_congr h]
      energy := fun X _ T hT x y hxy ↦ latticeEnergy_sub_eq (hout hT x y hxy)
      low := fun X _ ψ x hx ↦ ((refProj_mem_space ψ).1 x hx).partEnergy_eq
        (hzm.mono (Finset.subset_univ X))
      gap := fun X hX T hT ψ x hx ↦ ?_
      scalar := fun X _ T hT ↦ ?_
      norm_state := hΩ
      proj_state := fun X _ ↦ mesonProj_apply_state hl hr hU hdet hb hO hy hyL hΩg hΩm
      energy_state := fun x hx ↦ ?_ }⟩
  · have h1 : partEnergy C (quarkDefect f) a M X z = partEnergy C (quarkDefect f) a M X w := by
      rw [partEnergy, partEnergy]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ by rw [h.link e])
        (Finset.sum_congr rfl fun v _ ↦ congrArg (M * ·) (h.matter v))
    rw [h1]
  · -- the gap
    obtain ⟨h1, ⟨y, hyP, hxy⟩, h2, h3⟩ := exists_of_one_sub_refProj hl hr hM hb hδ
      (P := IsMesonOn o A y₁ y₂ f X) (fun _ _ h hy ↦ hy.of_sameSector h) (hcomm hT) hx
    have h4 := (mem_gaugeEvenNet.1 (mem_numberNet.1 hT).1).2.2 x y hxy
    have h5 := (mem_numberNet.1 hT).2 x y hxy
    have h6 := hyP.partEnergy_eq (C := C) (a := a) (M := M) (hzm.mono (Finset.subset_univ X))
    rw [← h6]
    refine meson_gap hl hr hU hdet hb hO h3 h2 hy hyL (hcomm hT) hxy hyP hD hA hX.interval hX.ends
      hA₁ hA₂ hCo hCA.le hC ha.le hX.energy ?_ (fun e he ↦ (h4 (.inl e)).2 (hyP.idle e he))
      (fun v hv ↦ (h4 (.inr v)).2 (hyP.site v hv)) h1
    -- the fermions in `X`
    have h7 : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, fermionCount z =
        ∑ v with .inr v ∈ X, (z (.inr v)).2.card + ∑ v with ¬.inr v ∈ X, (z (.inr v)).2.card :=
      fun z ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [h7, h7, Finset.sum_congr rfl fun v (hv : v ∈ Finset.univ.filter fun v ↦ ¬.inr v ∈ X) ↦ by
      rw [hout hT x y hxy _ (Finset.mem_filter.1 hv).2]] at h5
    exact Nat.add_right_cancel h5
  · -- the reference is the only invariant state with its labels
    have hPT : mesonProj b o A y₁ y₂ f X * T ∈ (numberNet b o (chain L) rk).region X :=
      mul_mem (mesonProj_mem_numberNet hl hr hU hb) hT
    refine meson_unique hl hr hU hdet hD hb hO hy hyL (fun v h ↦ ?_) hΩg (fun x hx ↦ ?_) hΩm
      fun h0 ↦ by rw [h0, norm_zero] at hΩ; exact zero_ne_one hΩ
    · have h1 := (mem_gaugeEvenNet.1 (mem_numberNet.1 hPT).1).2.1 (Pi.mulSingle v h)
      rw [gaugeL2_eq_partialL2] at h1
      have h2 := DFunLike.congr_fun h1.eq Ω
      change (mesonProj b o A y₁ y₂ f X * T) (chainRotation b L v h Ω) =
        chainRotation b L v h (mesonProj b o A y₁ y₂ f X (T Ω)) at h2
      rw [hΩg] at h2
      exact h2.symm
    · have h1 := (refProj_mem_space (T Ω)).1 x hx
      obtain ⟨y, hy0, hxy⟩ := exists_ne_zero_of_apply_ne_zero
        (T := mesonProj b o A y₁ y₂ f X * T) hx
      have h2 := hout hPT x y hxy
      have h3 := hΩm y hy0
      refine ⟨fun e _ ↦ ?_, fun e _ ↦ ?_, fun v _ ↦ ?_, fun v _ ↦ ?_⟩
      · by_cases he : .inl e ∈ X
        exacts [h1.link e he, by rw [h2 _ he]; exact h3.link e (Finset.mem_univ _)]
      · by_cases he : .inl e ∈ X
        exacts [h1.idle e he, by rw [h2 _ he]; exact h3.idle e (Finset.mem_univ _)]
      · by_cases he : .inr v ∈ X
        exacts [h1.site v he, by rw [h2 _ he]; exact h3.site v (Finset.mem_univ _)]
      · by_cases he : .inr v ∈ X
        exacts [h1.matter v he, by rw [h2 _ he]; exact h3.matter v (Finset.mem_univ _)]
  · have h1 := latticeEnergy_sub_eq (C := C) (a := a) (M := M) (δ := quarkDefect f)
      (X := Finset.univ) (x := x) (y := z) fun u hu ↦ (hu (Finset.mem_univ u)).elim
    rw [(hΩm x hx).partEnergy_eq hzm, sub_self] at h1
    exact sub_eq_zero.1 h1

end Meson

end MatterSites

end YangMills

end LGT

end
