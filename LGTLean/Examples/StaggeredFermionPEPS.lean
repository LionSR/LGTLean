/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionPEPS
import LGTLean.Examples.StaggeredFermionAreaLaw
import LGTLean.States.PEPS.Fermionic.YangMillsModes
import LGTLean.Realization.FermionFockSign

/-!
# Fermionic projected entangled pair states for heavy fermions at strong coupling

The ground states of `LGTLean/Examples/StaggeredFermionAreaLaw.lean`, for heavy fermions with masses
of either sign, are near gauge-invariant fermionic projected entangled pair states:

* `LGT.YangMills.exists_hasFermionicPEPS`: for a compact matrix group with a central element `z`
  such that `z² = 1` and `D(z) = -1`;
* `LGT.YangMills.exists_hasFermionicPEPS_specialUnitary`: for `SU(N)` with `N` even;
* `LGT.YangMills.exists_hasFermionicPEPS_unitary`: for `U(N)` with `N ≥ 1`, among them compact
  quantum electrodynamics, `N = 1`.

**The fermion modes of the network are the particles at the vertices with `m_v ≥ 0` and the holes at
those with `m_v < 0`**, so that the lowest state of a vertex is empty. The element `z` acts on a
vertex as `(-1)` to the number of these modes (`LGT.YangMills.MatterSites.holeParity_eq`), for every
`N` and either sign of the mass. In the order of the vertices the Jordan–Wigner string of the
Hamiltonian, with the parity `(-1)^{ψ†ψ}`, and that of these modes differ by a constant sign for
each vertex.

For `SU(N)` with `N` odd, in particular `SU(3)`, there is no element `z`, and nothing is claimed.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup unitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem

namespace MatterSites

/-- **The central element acts as the parity of the number of particles or holes**: the fermion
parity is the constant `c_v` of `LGT.YangMills.MatterSites.isFermionic_hole` times `(-1)^{|S|}`. -/
theorem holeParity_eq {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} (m : ℝ) {z : G} (hz2 : z * z = 1) (hD : D z = -1) (S : Finset n) :
    holeParity n m (FermionFock.basis n S) =
      ((D z⁻¹).det ^ (if m < 0 then 1 else 0) * (-1) ^ S.card) • FermionFock.basis n S := by
  rw [holeParity_basis]
  congr 1
  have h1 : (D z⁻¹).det = (-1) ^ Fintype.card n := by
    rw [inv_eq_of_mul_eq_one_left hz2, hD, Matrix.det_neg, Matrix.det_one, mul_one]
  unfold holePerm
  split_ifs with h
  · have h2 : (compl_involutive.toPerm : Equiv.Perm (Finset n)).symm S = Sᶜ := rfl
    rw [h1, pow_one, h2, ← pow_add, Finset.card_compl]
    have h3 := Finset.card_le_univ S
    refine neg_one_pow_congr ?_
    rw [Nat.even_sub h3, Nat.even_add]
  · rw [pow_zero, one_mul]
    rfl

/-- The sign of the operator of a hole of colour `a` at a vertex. -/
def holeSign {n : Type*} [Fintype n] [LinearOrder n] (m : ℝ) (a : n) : ℂ :=
  if m < 0 then paritySign (Finset.univ.filter (· < a)).card else 1

/-- **The modes at a vertex** are the particles for `m ≥ 0` and the holes for `m < 0`. -/
theorem isModeSite_hole {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    (D : G →* Matrix n n ℂ) (m : ℝ) :
    IsModeSite (FermionFock.basis n) (holeMatter D m) (decide (m < 0)) (holeSign m) := by
  have hsign : ∀ {a : n} {t : Finset n}, a ∉ t →
      FermionFock.insertSign a t = paritySign (t.filter (· < a)).card := fun {a t} ha ↦ by
    rw [FermionFock.insertSign_eq ha, FermionFock.paritySign_natCast]
  have hfe : ∀ (a : n) (S : Finset n), (S.erase a).filter (· < a) = S.filter (· < a) :=
    fun a S ↦ by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩⟩
  by_cases hm : m < 0
  · have hperm : ∀ S : Finset n, holePerm m S = Sᶜ := fun S ↦ by
      rw [holePerm, ite_eq_left hm]; rfl
    have hlab : ∀ (A : Module.End ℂ (FermionFock.Fock n)) (S : Finset n),
        relabel (FermionFock.basis n) (holePerm m) A (FermionFock.basis n S) =
          (FermionFock.basis n).equiv (FermionFock.basis n) (holePerm m)
            (A (FermionFock.basis n Sᶜ)) := fun A S ↦ by
      rw [← relabel_apply_basis, hperm, compl_compl]
    have hc : ∀ (a : n) (S : Finset n), paritySign ((Sᶜ.filter (· < a)).card : ZMod 2) =
        holeSign m a * paritySign ((S.filter (· < a)).card : ZMod 2) := fun a S ↦ by
      have h1 : (Finset.univ.filter (· < a)).card =
          (S.filter (· < a)).card + (Sᶜ.filter (· < a)).card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
        exact Finset.disjoint_filter_filter disjoint_compl_right
      rw [holeSign, ite_eq_left hm, h1, Nat.cast_add, paritySign_add]
      linear_combination -(paritySign ((Sᶜ.filter (· < a)).card : ZMod 2)) *
        paritySign_mul_self ((S.filter (· < a)).card : ZMod 2)
    rw [decide_eq_true hm]
    refine ⟨fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_⟩ <;>
      simp only [ite_true]
    · rw [holeMatter_ψdag, hlab]
      change (FermionFock.basis n).equiv _ _ (FermionFock.cdag a _) = _
      rw [FermionFock.cdag_basis_of_notMem (by simpa using ha), map_smul,
        Module.Basis.equiv_apply, hperm, hsign (by simpa using ha), hc, Finset.compl_insert,
        compl_compl]
    · rw [holeMatter_ψdag, hlab]
      change (FermionFock.basis n).equiv _ _ (FermionFock.cdag a _) = _
      rw [FermionFock.cdag_basis_of_mem (by simpa using ha), map_zero]
    · rw [holeMatter_ψ, hlab]
      change (FermionFock.basis n).equiv _ _ (FermionFock.c a _) = _
      rw [FermionFock.c_basis_of_mem (by simpa using ha), map_smul, Module.Basis.equiv_apply,
        hperm, hsign (Finset.notMem_erase _ _), hfe, hc, Finset.compl_erase, compl_compl]
    · rw [holeMatter_ψ, hlab]
      change (FermionFock.basis n).equiv _ _ (FermionFock.c a _) = _
      rw [FermionFock.c_basis_of_notMem (by simpa using ha), map_zero]
  · have hlab : ∀ A : Module.End ℂ (FermionFock.Fock n),
        relabel (FermionFock.basis n) (holePerm m) A = A := fun A ↦ by
      refine (FermionFock.basis n).ext fun S ↦ ?_
      have h1 : holePerm m = Equiv.refl (Finset n) := ite_eq_right hm
      rw [h1]
      have h2 := relabel_apply_basis (FermionFock.basis n) (Equiv.refl _) A S
      rw [Equiv.refl_apply] at h2
      rw [h2, Module.Basis.equiv_refl]
      rfl
    have h1 : ∀ a : n, holeSign m a = 1 := fun a ↦ ite_eq_right hm
    rw [decide_eq_false hm]
    refine ⟨fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_, fun {a S} ha ↦ ?_⟩ <;>
      simp only [Bool.false_eq_true, ite_false]
    · rw [holeMatter_ψ, hlab, h1, one_mul]
      change FermionFock.c a _ = _
      rw [FermionFock.c_basis_of_mem ha, hsign (Finset.notMem_erase _ _), hfe]
    · rw [holeMatter_ψ, hlab]
      exact FermionFock.c_basis_of_notMem ha
    · rw [holeMatter_ψdag, hlab, h1, one_mul]
      change FermionFock.cdag a _ = _
      rw [FermionFock.cdag_basis_of_notMem ha, hsign ha]
    · rw [holeMatter_ψdag, hlab]
      exact FermionFock.cdag_basis_of_mem ha

/-- **The hopping terms of the Hamiltonian in the modes of the network.** On the Fock space with the
particles at the vertices with `m_v ≥ 0` and the holes at those with `m_v < 0` as modes, the hopping
term `ψ†_x W(p) ψ_y` of the Hamiltonian, with its Jordan–Wigner strings in the order of the
vertices, is `Σ_{ij} W(p)_{ij} ⊗ Ψ†_{x,i} Ψ_{y,j}`. Here `Ψ_{v,a}` annihilates a particle or creates
a hole of colour `a` at `v`, up to the constant sign `LGT.YangMills.MatterSites.modeSign` of the
mode (`LGT.YangMills.MatterSites.modeAnnihilation`). -/
theorem modeMap_fermionHopping_hole {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E E' M : Type*} [LinearOrder V] [Fintype V] [DecidableEq E]
    [LinearOrder E'] [LinearOrder M] (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (m : V → ℝ)
    {z : G} (hz2 : z * z = 1) (hD : D z = -1) {x y : V} (p : Λ.Path x y)
    (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    let S := siteSystem b (FermionFock.basis n) Λ fun v ↦ holeMatter D (m v)
    let c : V → ℂ := fun v ↦ (D z⁻¹).det ^ (if m v < 0 then 1 else 0)
    let hole : V → Bool := fun v ↦ decide (m v < 0)
    let η : V → n → ℂ := fun v ↦ holeSign (m v)
    modeMap E' M (S.fermionHopping (fun v ↦ holeParity n (m v)) p ψ) =
      ∑ i, ∑ j, TensorProduct.map (S.wilsonLine p i j)
        (modeCreation E' M c hole η x i * modeAnnihilation E' M c hole η y j)
          (modeMap E' M ψ) := by
  intro S c hole η
  exact modeMap_fermionHopping (c := c) (hole := hole) (η := η)
    (fun v S ↦ by rw [FermionFock.paritySign_natCast]; exact holeParity_eq (m v) hz2 hD S)
    (fun v ↦ isModeSite_hole D (m v)) p ψ

/-- **A gapped ground state on the gauge-invariant states near a gauge-invariant fermionic projected
entangled pair state**, for the Hamiltonian of
`LGT.YangMills.MatterSites.HasFermionAreaLaw`. There are a normalized gauge-invariant vector `Ψ` and
a number `E₀` such that `H Ψ = E₀ Ψ`, the energy of the gauge-invariant states orthogonal to `Ψ`
is at least `E₀ + δ`, every gauge-invariant vector with `H Φ = E₀ Φ` is a multiple of `Ψ`, and `Ψ`
is within `η` of a vector as in `LGT.YangMills.MatterSites.HasFermionicPEPS`, with states of the
sites in `st` and with bond spaces of dimension at most `Dmax`. -/
def HasFermionNetwork {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
    {L : ℕ} (a : Link L → ℝ) (β : Corner L → ℂ) (t : Link L → ℂ) (m : Vertex L → ℝ)
    (r : Vertex L ↪ ℕ) (a₀ ε δ : ℝ) (st : Finset (κ × Finset n)) (Dmax η : ℝ) : Prop :=
  ∃ (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) (E₀ : ℝ),
    let matter := fun v ↦ holeMatter D (m v)
    let energy := fun k : Link L ⊕ Vertex L → κ × Finset n ↦
      ∑ s, siteWeight ev a a₀ ε ∅ (fun v s ↦ |m v| * s.card) s (k s)
    let coupling := ∑ p, couplingTerm
      (fermionEnd b (FermionFock.basis n) matter (fun v ↦ holeParity n (m v)) r)
      (fermionEndAdjoint b (FermionFock.basis n) matter (fun v ↦ holeParity n (m v)) r) β t p
    IsGappedGroundStateOn (gaugeInvariantL2 b (FermionFock.basis n) (squareLinks L) matter)
      energy coupling Ψ E₀ δ ∧
    (∀ Φ ∈ gaugeInvariantL2 b (FermionFock.basis n) (squareLinks L) matter,
      (∀ k, (energy k : ℂ) * Φ k + coupling Φ k = E₀ * Φ k) → ∃ y : ℂ, Φ = y • Ψ) ∧
    HasFermionicPEPS b (FermionFock.basis n) matter o ∅ st r Dmax η Ψ

end MatterSites

open MatterSites

/-- **Heavy fermions at strong coupling have a ground state near a gauge-invariant fermionic
projected entangled pair state**, for a compact matrix group with a gap `c` of the electric energy
of a link and a central element `z` with `z² = 1` and `D(z) = -1`. The masses have either sign and
`M₀ ≤ |m_v| ≤ M₁`, and the condition is `43264 e N B < min (M₀, a₀ c)`. For `L ≥ 1` the error is
`3/(2 (L + 1))`, the dimension of a bond space at most `A (L + 1)^w`, and the states of the links
have `E² ≤ C ⌈log (L + 1 + h₀)⌉²`. The numbers `C`, `h₀`, `A` and `w` do not depend on the size of
the lattice, on the couplings within the bounds or on the order. -/
theorem exists_hasFermionicPEPS {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {c : ℝ}
    (hc : HasLinkGap T c) {z : G} (hz : z ∈ Subgroup.center G) (hz2 : z * z = 1) (hDz : D z = -1)
    {a₀ a₁ B M₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < min M₀ (a₀ * c)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ hD hU T b ev o c) (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ} {m : Vertex L → ℝ}, 1 ≤ L →
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → (∀ e, ‖t e‖ ≤ B) →
        (∀ v, M₀ ≤ |m v|) → (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionNetwork b ev o a β t m r a₀ (min M₀ (a₀ * c)) (12 / 13 * min M₀ (a₀ * c))
            (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))
            (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) := by
  have hΔ₀ : 0 < min M₀ (a₀ * c) := lt_min hM₀ (mul_pos ha₀ hc.pos)
  have hcard : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ hD hU hT hTh hc hz2
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ := hb.exists_groundState_hasFermionicPEPS hT hTh
    (FermionFock.basis n) ∅ hs ha₀ ha₁ hB hΔ₀ (min_le_right _ _) (M₁ := M₁ * Fintype.card n)
    (((min_le_left _ _).trans hM₁).trans (le_mul_of_one_le_right (hM₀.le.trans hM₁) hcard)) hstrong
  refine ⟨κ, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, fun {L a β t m} hL h0 h1 hβ ht hm hm' r ↦ ?_⟩
  exact H hL (isMassive_hole hU h0 h1 hβ ht hΔ₀.le (fun v ↦ (min_le_left _ _).trans (hm v)) hm')
    (isFermionic_hole m hz hz2 hDz) (fun v S ↦ holeParity_eq (m v) hz2 hDz S) r

/-- **`SU(N)` with `N` even and heavy fermions at strong coupling, with the Kogut–Susskind
couplings**, for example `SU(2)`: under the condition of
`LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary`,
`43264 e N max (1/(2 g²), t₀) < min (M₀, (g²/2) C_F)`, the ground state is within `3/(2 (L + 1))` of
a gauge-invariant fermionic projected entangled pair state with bond spaces of dimension at most
`A (L + 1)^w`. -/
theorem exists_hasFermionicPEPS_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (hn : Even (Fintype.card n)) (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g t₀ M₀ M₁ : ℝ} (hg : g ≠ 0) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀ <
      min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, 1 ≤ L → (∀ e, ‖t e‖ ≤ t₀) →
        (∀ v, M₀ ≤ |m v|) → (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionNetwork b ev o (fun _ ↦ g ^ 2 / 2) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t m r
            (g ^ 2 / 2) (min M₀ (g ^ 2 / 2 * fundamentalCasimir n))
            (12 / 13 * min M₀ (g ^ 2 / 2 * fundamentalCasimir n))
            (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))
            (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨z, hz, hz2, hDz⟩ := exists_parity_specialUnitary hn
  obtain ⟨κ, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, H⟩ := exists_hasFermionicPEPS μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT hTh
    (hasLinkGap_specialUnitary hT) hz hz2 hDz hg2 le_rfl (le_max_of_le_left (by positivity)) hM₀ hM₁
    hstrong
  exact ⟨κ, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, fun {L t m} hL ht hm hm' r ↦ H hL
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm hm' r⟩

/-- **`U(N)`, `N ≥ 1`, with heavy fermions at strong coupling and the Kogut–Susskind couplings**:
the same as `LGT.YangMills.exists_hasFermionicPEPS_specialUnitary` with the gap `N/2` of the
electric energy `E²` of a link in place of `C_F`, for every `N`. For `N = 1` this is compact QED
with one species of fermions of charge one. -/
theorem exists_hasFermionicPEPS_unitary {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (unitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g t₀ M₀ M₁ : ℝ} (hg : g ≠ 0) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀ <
      min M₀ (g ^ 2 / 2 * (Fintype.card n / 2))) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (unitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_unitaryHom unitaryHom_mem T b ev o (Fintype.card n / 2))
      (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, 1 ≤ L → (∀ e, ‖t e‖ ≤ t₀) →
        (∀ v, M₀ ≤ |m v|) → (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionNetwork b ev o (fun _ ↦ g ^ 2 / 2) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t m r
            (g ^ 2 / 2) (min M₀ (g ^ 2 / 2 * (Fintype.card n / 2)))
            (12 / 13 * min M₀ (g ^ 2 / 2 * (Fintype.card n / 2)))
            (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))
            (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  let z : unitaryGroup n ℂ :=
    ⟨-1, Matrix.mem_unitaryGroup_iff.2 (by rw [star_neg, star_one, neg_mul_neg, one_mul])⟩
  have hz2 : z * z = 1 := Subtype.ext (by
    change (-1 : Matrix n n ℂ) * -1 = 1
    rw [neg_mul_neg, one_mul])
  have hz : z ∈ Subgroup.center (unitaryGroup n ℂ) :=
    Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (by
      change g.val * -1 = -1 * g.val
      rw [mul_neg, neg_mul, one_mul, mul_one])
  obtain ⟨κ, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, H⟩ := exists_hasFermionicPEPS μ
    continuous_unitaryHom unitaryHom_mem hT hTh (hasLinkGap_unitary hT) hz hz2 rfl hg2 le_rfl
    (le_max_of_le_left (by positivity)) hM₀ hM₁ hstrong
  exact ⟨κ, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, fun {L t m} hL ht hm hm' r ↦ H hL
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm hm' r⟩

end YangMills

end LGT

end
