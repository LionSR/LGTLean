/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexEnergy
import LGTLean.Models.YangMills.FermionTranslation

/-!
# The energy of a filling: phases of the hopping amplitudes, and symmetries of the lattice

The energy `Φ(ν)` of a filling of the free sublattice in the orders two to four
(`LGTLean/Examples/FreeVertexEnergy.lean`)

* depends on the hopping amplitudes only through their moduli
  (`LGT.YangMills.MatterSites.fillingEnergy_congr_norm`), since only single couplings and pairs of
  couplings contribute, and the phases of one or two links can be removed by phases of the fermions
  at their ends;
* is invariant under the symmetries of the lattice that preserve the sublattices, if all plaquettes
  have the same coupling and all hopping amplitudes the same modulus
  (`LGT.YangMills.MatterSites.fillingEnergy_comp_symm`).

So the staggering signs of the hopping amplitudes play no role in this order, and every vertex of
the free sublattice has the same energy if translations act transitively on it.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t t' : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {x y : E ⊕ V → κ × Finset n} {ν : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

include hb hUl htr

/-! ### The phases of the hopping amplitudes -/

/-- **Phases of the fermions at the vertices** do not change the energy of a state without flux. -/
theorem couplingEnergy_eq_of_phases {S : Finset (P ⊕ E)} (hy : IsFreeVacuum o s y) {ζ : V → ℂˣ}
    (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1)
    (ht : ∀ e, .inr e ∈ S → t' e = ((ζ (Λ.src e) * (ζ (Λ.dst e))⁻¹ : ℂˣ) : ℂ) * t e) :
    couplingEnergy b Λ plaq β t' hm r S y = couplingEnergy b Λ plaq β t hm r S y := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hz : ∀ e : E, D (((1 : E → G) e)⁻¹) = (((1 : E → ℂˣ) e : ℂˣ) : ℂ) • (1 : Matrix n n ℂ) :=
    fun e ↦ by simp
  have hW := isEnergySymmetry_fockTwist (Λ := Λ) (o := o) (s := s) (m₀ := m₀) (Ji := Ji) hl
    (fun g e x ↦ (htr g e x).1) (z := 1) hζ
  have hhol : ∀ {v w : V} (p : Λ.Path v w), p.holonomy (1 : E → ℂˣ) = 1 := fun p ↦ by
    have h1 := p.holonomy_zpow (1 : ℂˣ) (fun _ : E ↦ 0)
    simp only [zpow_zero, one_zpow] at h1
    exact h1
  have hT : ∑ i ∈ S, couplingFamily b Λ plaq β t' r i =
      conjFamily 1 (fockTwist b Λ 1 ζ) (∑ i ∈ S, couplingFamily b Λ plaq β t r i) := by
    funext X
    have hX : X.map (Equiv.toEmbedding (Equiv.symm 1)) = X := by ext; simp
    change _ = fockTwist b Λ 1 ζ * (∑ i ∈ S, couplingFamily b Λ plaq β t r i)
      (X.map (Equiv.toEmbedding (Equiv.symm 1))) * star (fockTwist b Λ 1 ζ)
    rw [hX, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [couplingFamily, couplingFamily]
    split_ifs
    · refine (fockTwist_conj_quarkTerm hl hU hUl r hz hζ ?_ ?_).symm
      · rcases i with p | e
        · change ‖(((plaq p).2.holonomy (1 : E → ℂˣ) : ℂˣ) : ℂ)‖ = 1
          rw [hhol]; simp
        · change ‖((ζ _ * (ζ _)⁻¹ * 1 : ℂˣ) : ℂ)‖ = 1
          rw [mul_one, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hζ, hζ]
          norm_num
      · rcases i with p | e
        · change β p = (((plaq p).2.holonomy (1 : E → ℂˣ) : ℂˣ) : ℂ) * β p
          rw [hhol]; simp
        · change t' e = ((ζ _ * (ζ _)⁻¹ * 1 : ℂˣ) : ℂ) * t e
          rw [mul_one, ht e hi]
    · rw [mul_zero, zero_mul]
  rw [couplingEnergy, couplingEnergy, hT, hW.effectiveTerms_conjFamily hm.pos hm.eq_zero_or_le]
  exact expectation_conjFamily hl hU hUl hb.vacuum hζ hy.link _

/-- **The energy with one or two couplings depends on the moduli of the amplitudes only.** -/
theorem couplingEnergy_congr_norm {S : Finset (P ⊕ E)} (hS : S.card ≤ 2)
    (hy : IsFreeVacuum o s y)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (ht : ∀ e, ‖t' e‖ = ‖t e‖) :
    couplingEnergy b Λ plaq β t' hm r S y = couplingEnergy b Λ plaq β t hm r S y := by
  classical
  have hbi := hm.bipartite
  -- the phases of the amplitudes
  have hw : ∀ e, ∃ w : ℂˣ, ‖(w : ℂ)‖ = 1 ∧ t' e = w * t e := fun e ↦ by
    by_cases h0 : t e = 0
    · refine ⟨1, by simp, ?_⟩
      have h1 := ht e
      rw [h0, norm_zero, norm_eq_zero] at h1
      rw [h1, h0, mul_zero]
    · have h1 : t' e ≠ 0 := norm_ne_zero_iff.1 (by rw [ht]; exact norm_ne_zero_iff.2 h0)
      refine ⟨Units.mk0 (t' e / t e) (div_ne_zero h1 h0), ?_, ?_⟩
      · rw [Units.val_mk0, norm_div, ht, div_self (norm_ne_zero_iff.2 h0)]
      · rw [Units.val_mk0, div_mul_cancel₀ _ h0]
  choose w hw1 hwt using hw
  -- one end of every link in `S`, with different ends for different links
  obtain ⟨en, ot, hends, hinj, hot⟩ : ∃ en ot : E → V,
      (∀ e, (en e = Λ.src e ∧ ot e = Λ.dst e) ∨ (en e = Λ.dst e ∧ ot e = Λ.src e)) ∧
      (∀ e e', .inr e ∈ S → .inr e' ∈ S → en e = en e' → e = e') ∧
      ∀ e e', ot e ≠ en e' := by
    by_cases h : ∀ e e', .inr e ∈ S → .inr e' ∈ S → freeEnd Λ s e = freeEnd Λ s e' → e = e'
    · refine ⟨freeEnd Λ s, fullEnd Λ s, fun e ↦ ?_, h, fun e e' ↦ fullEnd_ne_freeEnd hbi e e'⟩
      rcases ends_cases (Λ := Λ) (s := s) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [.inr ⟨h2, h1⟩, .inl ⟨h2, h1⟩]
    · push Not at h
      obtain ⟨e₁, e₂, h1, h2, h3, h4⟩ := h
      have hSe : S = {.inr e₁, .inr e₂} := by
        refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          exacts [h1, h2]
        · rw [Finset.card_pair fun h ↦ h4 (Sum.inr.inj h)]; exact hS
      refine ⟨fullEnd Λ s, freeEnd Λ s, fun e ↦ ends_cases e, fun e e' he he' h5 ↦ ?_,
        fun e e' ↦ Ne.symm (fullEnd_ne_freeEnd hbi e' e)⟩
      rw [hSe] at he he'
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl
      exacts [rfl, hΛ _ _ h5 h3, hΛ _ _ h5 h3.symm, rfl]
  -- the phases of the vertices
  let g : E → ℂˣ := fun e ↦ if en e = Λ.src e then w e else (w e)⁻¹
  let ζ : V → ℂˣ := fun v ↦ if h : ∃ e, .inr e ∈ S ∧ en e = v then g h.choose else 1
  have hg : ∀ e, ‖(g e : ℂ)‖ = 1 := fun e ↦ by
    simp only [g]
    split_ifs
    · exact hw1 e
    · rw [Units.val_inv_eq_inv_val, norm_inv, hw1, inv_one]
  have hζ1 : ∀ e, .inr e ∈ S → ζ (en e) = g e := fun e he ↦ by
    have h : ∃ e', .inr e' ∈ S ∧ en e' = en e := ⟨e, he, rfl⟩
    simp only [ζ, dite_eq_left h]
    rw [hinj _ _ h.choose_spec.1 he h.choose_spec.2]
  have hζ2 : ∀ e, ζ (ot e) = 1 := fun e ↦
    dite_eq_right fun ⟨e', _, h⟩ ↦ hot e e' h.symm
  refine couplingEnergy_eq_of_phases r hm hU hUl hb htr hy (ζ := ζ) (fun v ↦ ?_) fun e he ↦ ?_
  · simp only [ζ]
    split_ifs
    · exact hg _
    · simp
  · have hne : Λ.src e ≠ Λ.dst e := fun h ↦ by
      have := hbi e
      rw [← h] at this
      simp at this
    rw [hwt e]
    congr 2
    rcases hends e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hζ1 e he, hζ2]
      simp only [g, ite_eq_left h1, inv_one, mul_one]
    · rw [← h1, ← h2, hζ1 e he, hζ2]
      have h3 : en e ≠ Λ.src e := fun h ↦ hne (h.symm.trans h1)
      simp only [g, ite_eq_right h3, inv_inv, one_mul]

/-- **The energy of a filling depends on the moduli of the hopping amplitudes only.** -/
theorem fillingEnergy_congr_norm [Fintype P] (hsp : HasSimplePlaquettes plaq)
    {z₀ : G} {ω : ℂˣ} (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hω : ω ^ N₀ = 1) (hω1 : ω ≠ 1)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (ht : ∀ e, ‖t' e‖ = ‖t e‖) (ν : V → Bool) :
    fillingEnergy b plaq β t' r hm ν = fillingEnergy b plaq β t r hm ν := by
  classical
  have e1 := fillingEnergy_eq_sum_pairs r hm hU hUl hb htr (β := β) (t := t') hsp hz₀ hN₀ hω hω1 ν
  have e2 := fillingEnergy_eq_sum_pairs r hm hU hUl hb htr (β := β) (t := t) hsp hz₀ hN₀ hω hω1 ν
  have h1 : ∀ S : Finset (P ⊕ E), S.card ≤ 2 →
      couplingEnergy b Λ plaq β t' hm r S (fillingState n E o s ν) =
        couplingEnergy b Λ plaq β t hm r S (fillingState n E o s ν) := fun S hS ↦
    couplingEnergy_congr_norm r hm hU hUl hb htr hS (isFreeVacuum_fillingState ν) hΛ ht
  have h2 : ∀ i : P ⊕ E, ({i} : Finset (P ⊕ E)).card ≤ 2 := fun i ↦ by simp
  have h3 : ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (P ⊕ E)), v.card ≤ 2 := fun v hv ↦
    (Finset.mem_powersetCard.1 hv).2.le
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ h1 _ (h2 i))
    (Finset.sum_congr rfl fun v hv ↦ congrArg₂ (· - ·) (h1 v (h3 v hv))
      (Finset.sum_congr rfl fun i _ ↦ h1 _ (h2 i)))

/-! ### The symmetries of the lattice -/

section Lattice

variable {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}

variable (b Λ) in
/-- The symmetry of the lattice on the states. -/
abbrev fockSymmetry (r : V ↪ ℕ) (σV : Equiv.Perm V) (σE : Equiv.Perm E) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  MatterLattice.fermionSymmetry b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
    (fun _ ↦ FermionFock.parity) r σV σE

omit hb hUl htr [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
include hU in
/-- The symmetry permutes the sites, up to a sign. -/
theorem fockSymmetry_apply (x : E ⊕ V → κ × Finset n) :
    ∃ z : ℂ, z * z = 1 ∧ (∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n),
      fockSymmetry b Λ r σV σE φ x = z * φ (x ∘ MatterLattice.siteEquiv σV σE)) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ⟨_, orderValue_mul_self (E := E) (κ := κ)
    (string_value_mul_self hF.string_apply hF.mul_self) (movedRank r σV) r x, fun φ ↦ ?_⟩
  change reorderL2 b _ Λ _ _ (movedRank r σV) r (relabelL2 (MatterLattice.siteEquiv σV σE) φ) x = _
  rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, relabelL2_apply]

omit hb hUl htr [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
include hU in
theorem fockSymmetry_mem_unitary : fockSymmetry b Λ r σV σE ∈
    unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  set W := fockSymmetry (n := n) b Λ r σV σE with hW
  have h1 : ∀ ψ φ, ⟪W ψ, W φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := fun ψ φ ↦
    (reorderL2_isometry (b := b) (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D)
      hF.string_apply hF.mul_self hF.isAdjoint_string (movedRank r σV) r _ _).trans
        (inner_relabelL2 _ ψ φ)
  have h2 : star W * W = 1 := ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
    change ⟪ψ, star W (W φ)⟫_ℂ = ⟪ψ, φ⟫_ℂ
    rw [← inner_star_left, h1]
  have h3 : ∀ χ, ∃ φ, W φ = χ := fun χ ↦ by
    refine ⟨relabelL2 (MatterLattice.siteEquiv σV σE).symm (reorderL2 b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) (movedRank r σV) r χ), ?_⟩
    change reorderL2 _ _ _ _ _ _ _ (relabelL2 _ (relabelL2 _ _)) = _
    have h4 : ∀ φ : ConfigL2 (E ⊕ V) (κ × Finset n), relabelL2 (MatterLattice.siteEquiv σV σE)
        (relabelL2 (MatterLattice.siteEquiv σV σE).symm φ) = φ := fun φ ↦
      lp.ext (funext fun k ↦ by
        rw [relabelL2_apply, relabelL2_apply]
        refine congrArg φ (funext fun c ↦ ?_)
        simp)
    rw [h4]
    exact reorderL2_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string _ _ χ
  refine Unitary.mem_iff.2 ⟨h2, ContinuousLinearMap.ext fun χ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := h3 χ
  change W ((star W * W) φ) = W φ
  rw [h2]
  rfl

/-- The permutation of the energies. -/
def energyPerm (σV : Equiv.Perm V) (σE : Equiv.Perm E) : Equiv.Perm (E × Bool ⊕ (V ⊕ (E ⊕ V))) :=
  Equiv.sumCongr (Equiv.prodCongr σE (Equiv.refl _))
    (Equiv.sumCongr σV (MatterLattice.siteEquiv σV σE))

omit hb hUl htr [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
include hU in
/-- **The symmetry of the lattice is a symmetry of the energies**, if it preserves the
sublattices. -/
theorem isEnergySymmetry_fockSymmetry (hs : ∀ v, s (σV v) = s v)
    (hu : ∀ g e k, u g (σE e) k = u g e k) :
    PatternGap.IsEnergySymmetry (freeEnergy (n := n) o u s m₀ Ji) freeSupport
      (MatterLattice.siteEquiv σV σE) (energyPerm σV σE) (fockSymmetry b Λ r σV σE) where
  mem_unitary := fockSymmetry_mem_unitary r hU
  support i := by
    have h1 : freeSite (energyPerm σV σE i) = MatterLattice.siteEquiv σV σE (freeSite i) := by
      rcases i with ⟨e, g⟩ | v | c <;> rfl
    rw [freeSupport, freeSupport, h1, Finset.map_singleton]
    rfl
  energy i x y hxy := by
    obtain ⟨z, hz, h1⟩ := fockSymmetry_apply (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU x
    rw [h1, ketL2_apply] at hxy
    have h2 : x ∘ MatterLattice.siteEquiv σV σE = y := by
      by_contra h
      exact hxy (by rw [ite_eq_right h, mul_zero])
    have h3 : ∀ c, x (MatterLattice.siteEquiv σV σE c) = y c := fun c ↦ congrFun h2 c
    rcases i with ⟨e, g⟩ | v | c
    · change u g (σE e) (x (.inl (σE e))).1 = u g e (y (.inl e)).1
      rw [hu, ← h3 (.inl e)]; rfl
    · change (if s (σV v) then m₀ * (Fintype.card n - ((x (.inr (σV v))).2.card : ℝ)) else 0) =
        if s v then m₀ * (Fintype.card n - ((y (.inr v)).2.card : ℝ)) else 0
      rw [hs, ← h3 (.inr v)]; rfl
    · change (if idleValue o ∅ (MatterLattice.siteEquiv σV σE c) x = 1 then 0 else Ji) =
        if idleValue o ∅ c y = 1 then 0 else Ji
      have h4 : idleValue o ∅ (MatterLattice.siteEquiv σV σE c) x = idleValue o ∅ c y := by
        rcases c with e | v
        · change @ite ℂ ((x (.inl (σE e))).2 = ∅) (Classical.propDecidable _) 1 (-1) =
            @ite ℂ ((y (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1)
          rw [← h3 (.inl e)]; rfl
        · change @ite ℂ ((x (.inr (σV v))).1 = o) (Classical.propDecidable _) 1 (-1) =
            @ite ℂ ((y (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
          rw [← h3 (.inr v)]; rfl
      rw [h4]

omit hb hUl htr [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
include hU in
/-- The expectation of a transformed family in the transformed configuration. -/
theorem expectation_fockSymmetry (T : OpFamily (E ⊕ V) (κ × Finset n))
    (y : E ⊕ V → κ × Finset n) :
    expectation (y ∘ (MatterLattice.siteEquiv σV σE).symm)
      (conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) T) =
        expectation y T := by
  classical
  set W := fockSymmetry (n := n) b Λ r σV σE with hW
  set y' := y ∘ (MatterLattice.siteEquiv σV σE).symm with hy'
  have hU1 := (Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := Λ) (σV := σV) (σE := σE)
    r hU)).1
  obtain ⟨z, hz, h1⟩ := fockSymmetry_apply (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU y'
  have h2 : W (ketL2 y) = z • ketL2 y' := lp.ext (funext fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hx : x = y'
    · rw [hx, ite_eq_left rfl]
      refine (h1 (ketL2 y)).trans ?_
      have h3 : y' ∘ MatterLattice.siteEquiv σV σE = y := by funext c; simp [hy']
      rw [h3, ketL2_apply, ite_eq_left rfl]
    · obtain ⟨z', -, h4⟩ := fockSymmetry_apply (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU x
      rw [ite_eq_right hx, mul_zero]
      refine (h4 (ketL2 y)).trans ?_
      rw [ketL2_apply, ite_eq_right fun h ↦ hx ?_, mul_zero]
      rw [hy', ← h]
      funext c
      simp)
  have h3 : star W (ketL2 y') = z • ketL2 y := by
    have h4 : star W (W (ketL2 y)) = ketL2 y := DFunLike.congr_fun hU1 _
    rw [h2, map_smul] at h4
    rw [← h4, smul_smul, hz, one_smul]
  have hzn : ‖z‖ = 1 := by
    have h4 := congrArg norm hz
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg z]
  rw [expectation_eq_inner, expectation_eq_inner, sum_conjFamily]
  change (⟪ketL2 y', W ((∑ X, T X) (star W (ketL2 y')))⟫_ℂ).re = _
  have h5 : ⟪ketL2 y', W ((∑ X, T X) (star W (ketL2 y')))⟫_ℂ =
      ⟪star W (ketL2 y'), (∑ X, T X) (star W (ketL2 y'))⟫_ℂ := by
    rw [inner_star_left, star_star]
  rw [h5, h3, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hzn]
  simp

omit hU hb hUl htr [Fintype V] [Fintype E] [Fintype n] [LinearOrder n] [Nonempty n]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The sites of a transformed coupling. -/
theorem fermionSites_symm (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (i : P ⊕ E) :
    fermionSites (Λ := Λ) plaq (Equiv.sumCongr σP σE i) =
      (fermionSites plaq i).map (MatterLattice.siteEquiv σV σE).toEmbedding := by
  rcases i with p | e
  · ext c
    change c ∈ (plaq (σP p)).2.links.map _ ↔ c ∈ ((plaq p).2.links.map _).map _
    simp only [Finset.mem_map, Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset,
      Lattice.Path.linkList, h.steps, List.mem_map]
    constructor
    · rintro ⟨e, ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩
      exact ⟨.inl s₀.1, ⟨s₀.1, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨e, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩
      exact ⟨σE s₀.1, ⟨_, ⟨s₀, hs₀, rfl⟩, rfl⟩, rfl⟩
  · change hopSites Λ (σE e) = (hopSites Λ e).map _
    rw [hopSites, hopSites, h.src, h.dst, Finset.map_insert, Finset.map_insert,
      Finset.map_singleton]
    rfl

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] hb htr in
include hU hUl in
/-- **The family of the couplings is invariant** under the symmetries of the lattice that preserve
the couplings. -/
theorem conjFamily_couplingFamily [Fintype P]
    (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP)
    (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e) :
    conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE)
      (∑ i, couplingFamily b Λ plaq β t r i) = ∑ i, couplingFamily b Λ plaq β t r i := by
  symm
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hW := (Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := Λ) (σV := σV)
    (σE := σE) (n := n) r hU)).2
  have hconj : ∀ i, fockSymmetry b Λ r σV σE * quarkTerm b Λ plaq β t r i *
      star (fockSymmetry b Λ r σV σE) = quarkTerm b Λ plaq β t r (Equiv.sumCongr σP σE i) :=
    fun i ↦ by
      have h1 : fockSymmetry b Λ r σV σE * quarkTerm b Λ plaq β t r i =
          quarkTerm b Λ plaq β t r (Equiv.sumCongr σP σE i) * fockSymmetry b Λ r σV σE :=
        ContinuousLinearMap.ext fun ψ ↦ h.fermionSymmetry_fermionCoupling (fun _ ↦ rfl)
          (fun _ ↦ rfl) r hF hUl hβ ht i ψ
      rw [h1, mul_assoc, hW, mul_one]
  funext X
  change _ = fockSymmetry b Λ r σV σE * (∑ i, couplingFamily b Λ plaq β t r i)
    (X.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding) * star (fockSymmetry b Λ r σV σE)
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.sumCongr σP σE)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : fermionSites (Λ := Λ) plaq (Equiv.sumCongr σP σE i) = X ↔
      fermionSites plaq i = X.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding := by
    rw [fermionSites_symm h]
    constructor
    · rintro rfl; rw [map_symm_perm]
    · intro h2; rw [h2, map_perm_symm]
  rw [couplingFamily, couplingFamily]
  simp only [h1]
  split_ifs
  · exact (hconj i).symm
  · rw [mul_zero, zero_mul]

/-- **The energy of a filling is invariant under the symmetries of the lattice** that preserve the
sublattices and the couplings. -/
theorem fillingEnergy_comp_symm_of_eq [Fintype P]
    (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v)
    (hu : ∀ g e k, u g (σE e) k = u g e k) (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e)
    (ν : V → Bool) :
    fillingEnergy b plaq β t r hm (ν ∘ σV.symm) = fillingEnergy b plaq β t r hm ν := by
  have hW := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
    hs hu
  have hy : fillingState n E o s (ν ∘ σV.symm) =
      fillingState n E o s ν ∘ (MatterLattice.siteEquiv σV σE).symm := by
    funext c
    rcases c with e | v
    · rfl
    · change (o, fill n (s v || ν (σV.symm v))) = (o, fill n (s (σV.symm v) || ν (σV.symm v)))
      rw [← hs (σV.symm v), Equiv.apply_symm_apply]
  rw [fillingEnergy, couplingEnergy, hy,
    ← conjFamily_couplingFamily (b := b) (t := t) r hU hUl h hβ ht,
    hW.effectiveTerms_conjFamily hm.pos hm.eq_zero_or_le]
  exact expectation_fockSymmetry r hU _ _

/-- **The energy of a filling is invariant under the symmetries of the lattice** that preserve the
sublattices, if the plaquettes have equal couplings and the hopping amplitudes equal moduli. -/
theorem fillingEnergy_comp_symm [Fintype P] (hsp : HasSimplePlaquettes plaq)
    {z₀ : G} {ω : ℂˣ} (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hω : ω ^ N₀ = 1) (hω1 : ω ≠ 1)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP) (hs : ∀ v, s (σV v) = s v)
    (hu : ∀ g e k, u g (σE e) k = u g e k) (hβ : ∀ p, β (σP p) = β p) {θ : ℝ}
    (hθ : ∀ e, ‖t e‖ = θ) (ν : V → Bool) :
    fillingEnergy b plaq β t r hm (ν ∘ σV.symm) = fillingEnergy b plaq β t r hm ν := by
  have h1 := fun ν ↦ fillingEnergy_congr_norm r hm hU hUl hb htr (β := β) (t := t)
    (t' := fun e ↦ ((‖t e‖ : ℝ) : ℂ)) hsp hz₀ hN₀ hω hω1 hΛ (fun e ↦ by simp) ν
  rw [← h1, ← h1]
  exact fillingEnergy_comp_symm_of_eq r hm hU hUl hb htr h hs hu hβ (fun e ↦ by rw [hθ, hθ]) ν

end Lattice

end MatterSites

end YangMills

end LGT

end
