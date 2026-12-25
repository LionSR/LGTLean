/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OpenSquareLightFermions
import LGTLean.Examples.OpenSquarePlane
import LGTLean.Examples.PlacedFermionAreaLaw
import LGTLean.Examples.SpecialUnitaryLightFermionAreaLaw
import LGTLean.Examples.TorusFermionEnergy
import LGTLean.Examples.TorusPlaced

/-!
# The area law with fermions on the torus for every compact matrix group, from the gap alone

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with canonical fermions of any
mass on the `L × L` torus, `L ≥ 2`, on the untruncated link spaces and at any coupling. The
couplings, the masses and the fermions have a period `ℓ` that divides `L`, as for staggered fermions
with `ℓ = 2`. **There is no condition on the group.**

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter`: if `Ψ` is a
  gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, then the
  entropy of the fermions and the links of every `a' × b'` rectangle is at most `C (a' + b')`, and
  `C` does not depend on `L`. **The gap is a hypothesis, the only one on `Ψ`.**
* `LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary`: `SU(N)` for every `N ≥ 2`, `SU(3)`
  included, with masses and hopping amplitudes of a period `ℓ`.

*Proof.* The torus is folded to a lattice that is placed in a square of the plane, and the area law
for such lattices (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`) applies.
The electric energy of the links is bounded by the translations and the uniqueness of the ground
state (`LGT.YangMills.IsLinkBasis.norm_cut_electric_fermions_torus_sq_le`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
  LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- **The area law with fermions on the torus for every compact matrix group**, from a gap on the
gauge-invariant states and a bound of the electric energy of every link. This is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric` without a parity element of
the group. **Both properties of `Ψ` are hypotheses.** -/
theorem
    _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric_of_isFermionMatter
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {q : ZMod L × ZMod L → m → ℂ}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p)
        Ψ E₀ Δ →
      (∀ e, ‖cut {k : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × m |
        ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_isPlaneGraph (M₁ := M₁) hT hTh bm μ₀ 12 4 2
    ha₀ ha₁ hB hΔ ε
  refine ⟨C, hC, ?_⟩
  intro L _ hL matter a β t M τ q Ψ E₀ h hF r hΨ hε v a' b' ha haL hb' hbL
  obtain ⟨pos, A, hΛ, -, hA, hk⟩ := exists_isPlacedLattice_rectangle hL v ha haL hb' hbL
  have h1 := H (preconnected_rectangularDomain L) hΛ (isPlaneGraph_hypercubicOpen hL) h hF r hΨ hε A
  rw [hA] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hC))

/-- **The area law with fermions on the torus for every compact matrix group, from a gap on the
gauge-invariant states.** Let `b` be an orthonormal basis of eigenvectors of the electric energy of
a link. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every period `ℓ` there is
`C ≥ 0` with the following property. Let `L ≥ 2` be a multiple of `ℓ`, let the couplings and the
matter have the period `ℓ` (`LGT.YangMills.MatterLattice.IsPeriodic`) and satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions whose
parity is diagonal in the basis `bm` with the eigenvalues `q`
(`LGT.YangMills.MatterSites.IsFermionMatter`), and let every vertex have a gauge-invariant vector
`χ_v ≠ 0`, for example the empty state. Let `Ψ` be a normalized eigenvector, in the space of the
physical states, of the Hamiltonian with the strings of any order `r` of the vertices, with a gap
`Δ` on the physical states. Then for every `a' × b'` rectangle of the torus, `1 ≤ a', b' ≤ L`, the
entropy of the fermions at its vertices and of the links that begin there is at most `C (a' + b')`.

**There is no condition on the group. The gap is a hypothesis**, the only one on `Ψ`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_isFermionMatter
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {q : ZMod L × ZMod L → m → ℂ}
      {χ : ZMod L × ZMod L → Mm}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsPeriodic ℓ matter a β t M →
      IsFermionMatter bm matter τ q → (∀ w v, τ (v + ℓ • w) = τ v) →
      (∀ v, χ v ≠ 0) → (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p)
        Ψ E₀ Δ →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_torus_of_electric_of_isFermionMatter (M₁ := M₁)
    hT hTh bm μ₀ ha₀ ha₁ hB hΔ
      (4 * (2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ + 1))
  refine ⟨C, hC, ?_⟩
  intro L _ hL hℓ matter a β t M τ q χ Ψ E₀ h hper hF hτ hχ0 hχ r hΨ
  exact H hL h hF r hΨ (hb.norm_cut_electric_fermions_torus_sq_le hT hTh ha₀ hB hΔ hL hℓ h hper
    hF hτ r hχ0 hχ hΨ)

/-- The fermions with the colours `n` are canonical fermions, on every lattice. -/
theorem isFermionMatter_fock_lattice {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {V : Type*} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    IsFermionMatter (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) fun _ (s : Finset n) ↦ (-1) ^ s.card := by
  have h := isFermionMatter_fock (L := 0) hU
  exact ⟨fun _ ↦ h.string 0, fun _ ↦ h.car 0, fun _ ↦ h.isAdjoint_string 0,
    fun _ ↦ h.string_apply 0, fun _ ↦ h.unitary 0⟩

end MatterLattice

open RepFunctions CompactQED GaugeSystem MatterLattice MatterSites

/-- **The area law for `SU(N)` with fermions on the torus, for every `N ≥ 2`, from the gap alone.**
Let `n` be the set of colours, `g ≠ 0`, let `t₀` and `m₁` be bounds of the hopping amplitudes and of
the masses, `Δ > 0`, and let `ℓ` be a period. There are an orthonormal basis `b` of the states of a
link, of eigenvectors of the electric energy, and `C ≥ 0` with the following property, for every
multiple `L ≥ 2` of `ℓ`, all `|t_e| ≤ t₀` and `|m_v| ≤ m₁` with the period `ℓ`, zero masses
included, and every order `r` of the vertices of the `L × L` torus. Let `Ψ` be a normalized
eigenvector of

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

in the space of the gauge-invariant states, with a gap `Δ` **on the gauge-invariant states**. Then
the entropy of the fermions and the links of every `a' × b'` rectangle is at most `C (a' + b')`.

For `ℓ = 2` the masses `m (-1)^{x + y}` of staggered fermions and their hopping signs are allowed.
**The gap is a hypothesis**, the only one on `Ψ`. Nothing is said about whether there is a gap.
There is no condition on `N` or on the size of `g`, `t₀` or `m₁`. -/
theorem exists_fermionEntropy_le_torus_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) (ℓ : ℕ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {m : ZMod L × ZMod L → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        (∀ w v i, t (v + ℓ • w, i) = t (v, i)) → (∀ w v, m (v + ℓ • w) = m v) →
        ∀ (r : ZMod L × ZMod L ↪ ℕ)
          {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : ZMod L × ZMod L ↦ FermionFock.matter (specialUnitaryHom n)
        let parity := fun _ : ZMod L × ZMod L ↦ FermionFock.parity (n := n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (squareTorus L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis n) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fermionTermAdjoint b (FermionFock.basis n) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (torusRectangle v a' b') ≤ ENNReal.ofReal (C * (a' + b')) := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_torus_of_isFermionMatter hT hTh
    (FermionFock.basis n) ∅ (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ℓ
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L _} hL hℓ {t m} ht hm htp hmp r Ψ E₀ hΨ v a' b' ↦ ?_⟩
  exact H hL hℓ (χ := fun _ ↦ FermionFock.basis n ∅)
    (isBoundedLatticeMatter_fock specialUnitaryHom_mem_unitaryGroup (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
      (fun e ↦ (ht e).trans (le_max_right _ _)) hm)
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, htp, fun w v ↦ by simp only [hmp]⟩
    (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) (fun _ _ ↦ rfl)
    (fun _ ↦ (FermionFock.basis n).ne_zero _) (fun _ g ↦ by
      rw [FermionFock.basis_empty]
      exact FermionFock.secondQ_vacuum _) r hΨ v a' b'

end YangMills

end LGT

end
