/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpecialUnitaryFermions
import LGTLean.Realization.UnitaryGap
import LGTLean.Realization.UnitaryLinkHaar

/-!
# Fermions with masses of either sign, and the Kogut–Susskind couplings

`LGT.YangMills.IsLinkBasis.exists_groundState_fermions` asks for the same lowest state at all
vertices. With a staggered mass the lowest state is the empty vertex on one sublattice and the full
one on the other. This file covers masses `m_v` of either sign: at a vertex with `m_v < 0` the
states are labelled by the **holes**, the complement of the occupied set. The site of a vertex is
`LGT.FermionFock.massiveMatter`, the Fock space with the gauge action for which the lowest state is
invariant, written with these labels (`LGT.YangMills.MatterSites.holeMatter`).

* `LGT.YangMills.MatterSites.isFermionic_hole`, `LGT.YangMills.MatterSites.isMassive_hole`: it
  satisfies the conditions of the theorem if `|m_v| ≥ Δ₀`.
* `LGT.YangMills.exists_hasFermionAreaLaw`: **the gap on the gauge-invariant states and the area
  law** for every compact matrix group with a gap of the electric energy of a link and a parity
  element, with masses of either sign.
* `LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary`,
  `LGT.YangMills.exists_hasFermionAreaLaw_unitary`: `SU(N)` with `N` even, for example `SU(2)`, and
  `U(N)` with any `N ≥ 1`, with the Kogut–Susskind couplings `a = g²/2`, `β = -1/(2 g²)`, in terms
  of `g`, the masses and a bound of the hopping amplitudes. The gap of the electric energy `E²` of a
  link is `C_F = (N² - 1)/(2N)` for `SU(N)` and `N/2` for `U(N)`; for `U(1)` it is `1/2`, since the
  generator has `tr T² = 1/2`.

The phases of staggered fermions are phases of the amplitudes `t_e`, which are arbitrary here.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup unitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem

namespace MatterSites

/-! ### A relabelling of the states of a vertex -/

section Relabel

variable {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- The operator in the basis with the labels permuted by `σ`: it is `U A U⁻¹` with the unitary
`U b_μ = b_{σ μ}`. -/
def relabel (bm : Module.Basis m ℂ Mm) (σ : Equiv.Perm m) :
    Module.End ℂ Mm ≃ₐ[ℂ] Module.End ℂ Mm :=
  (bm.equiv bm σ).conjAlgEquiv ℂ

theorem relabel_apply_basis (bm : Module.Basis m ℂ Mm) (σ : Equiv.Perm m) (A : Module.End ℂ Mm)
    (μ : m) : relabel bm σ A (bm (σ μ)) = bm.equiv bm σ (A (bm μ)) := by
  change bm.equiv bm σ (A ((bm.equiv bm σ).symm (bm (σ μ)))) = _
  rw [← Module.Basis.equiv_apply bm μ bm σ, LinearEquiv.symm_apply_apply]

theorem repr_relabel (bm : Module.Basis m ℂ Mm) (σ : Equiv.Perm m) (A : Module.End ℂ Mm)
    (μ ν : m) : bm.repr (relabel bm σ A (bm (σ μ))) (σ ν) = bm.repr (A (bm μ)) ν := by
  rw [relabel_apply_basis]
  generalize A (bm μ) = x
  have h : Finsupp.lapply (σ ν) ∘ₗ bm.repr.toLinearMap ∘ₗ (bm.equiv bm σ).toLinearMap =
      (Finsupp.lapply ν ∘ₗ bm.repr.toLinearMap : Mm →ₗ[ℂ] ℂ) := by
    classical
    refine bm.ext fun j ↦ ?_
    change bm.repr (bm.equiv bm σ (bm j)) (σ ν) = bm.repr (bm j) ν
    rw [Module.Basis.equiv_apply, bm.repr_self, bm.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [σ.injective.eq_iff]
  exact LinearMap.congr_fun h x

theorem isAdjoint_relabel {bm : Module.Basis m ℂ Mm} (σ : Equiv.Perm m) {A B : Module.End ℂ Mm}
    (h : IsAdjoint bm A B) : IsAdjoint bm (relabel bm σ A) (relabel bm σ B) := by
  refine isAdjoint_iff.2 fun k l ↦ ?_
  obtain ⟨k, rfl⟩ := σ.surjective k
  obtain ⟨l, rfl⟩ := σ.surjective l
  rw [repr_relabel, repr_relabel]
  exact isAdjoint_iff.1 h k l

end Relabel

/-! ### The site of a fermion with a mass of either sign -/

section Hole

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}

/-- The label of an occupied set at a vertex with the mass `m`: the set itself for `m ≥ 0`, and its
complement, the set of the holes, for `m < 0`. -/
def holePerm (m : ℝ) : Equiv.Perm (Finset n) :=
  if m < 0 then compl_involutive.toPerm else Equiv.refl _

theorem holePerm_vacuum (m : ℝ) : holePerm m (FermionFock.massiveVacuum n m) = ∅ := by
  unfold holePerm FermionFock.massiveVacuum
  split_ifs
  · exact Finset.compl_univ
  · rfl

variable (D) in
/-- **The site of fermions with a mass `m` of either sign**, `LGT.FermionFock.massiveMatter`, with
the states labelled by the occupied set for `m ≥ 0` and by the holes for `m < 0`. The lowest state
has the label `∅`. -/
def holeMatter (m : ℝ) : Matter D (Module.End ℂ (FermionFock.Fock n)) :=
  (FermionFock.massiveMatter D m).map (relabel (FermionFock.basis n) (holePerm m)).toAlgHom

variable (n) in
/-- The fermion parity `(-1)^{ψ†ψ}` of this site. -/
def holeParity (m : ℝ) : Module.End ℂ (FermionFock.Fock n) :=
  relabel (FermionFock.basis n) (holePerm m) FermionFock.parity

theorem holeMatter_ψ (m : ℝ) (a : n) : (holeMatter D m).ψ a =
    relabel (FermionFock.basis n) (holePerm m) ((FermionFock.massiveMatter D m).ψ a) :=
  rfl

theorem holeMatter_ψdag (m : ℝ) (a : n) : (holeMatter D m).ψdag a =
    relabel (FermionFock.basis n) (holePerm m) ((FermionFock.massiveMatter D m).ψdag a) :=
  rfl

theorem holeMatter_charge (m : ℝ) (g : G) : ((holeMatter D m).charge g).val =
    relabel (FermionFock.basis n) (holePerm m) ((FermionFock.massiveMatter D m).charge g).val :=
  rfl

theorem massiveMatter_charge (m : ℝ) (g : G) :
    ((FermionFock.massiveMatter D m).charge g).val =
      (D g⁻¹).det ^ (if m < 0 then 1 else 0) • FermionFock.secondQ (D g) :=
  FermionFock.staggeredMatter_charge D _ g

/-- The parity is diagonal: it is `(-1)` to the number of the fermions. -/
theorem holeParity_basis (m : ℝ) (s : Finset n) :
    holeParity n m (FermionFock.basis n s) =
      (-1 : ℂ) ^ ((holePerm m).symm s).card • FermionFock.basis n s := by
  obtain ⟨s, rfl⟩ := (holePerm m).surjective s
  rw [holeParity, relabel_apply_basis, Equiv.symm_apply_apply]
  have h : FermionFock.parity (FermionFock.basis n s) =
      (-1 : ℂ) ^ s.card • FermionFock.basis n s := FermionFock.involute_basis s
  rw [h, map_smul, Module.Basis.equiv_apply]

/-- **The fermions with masses of either sign have a parity element** if the group has one. -/
theorem isFermionic_hole {V : Type*} (m : V → ℝ) {z : G} (hz : z ∈ Subgroup.center G)
    (hz2 : z * z = 1) (hD : D z = -1) :
    IsFermionic (FermionFock.basis n) (fun v ↦ holeMatter D (m v)) (fun v ↦ holeParity n (m v)) z
      fun v ↦ (D z⁻¹).det ^ (if m v < 0 then 1 else 0) where
  mem_center := hz
  mul_self := hz2
  neg_one := hD
  charge v := by
    rw [holeMatter_charge, massiveMatter_charge, hD, FermionFock.secondQ_neg_one, map_smul]
    rfl
  sign_mul_self v := by
    rw [← mul_pow, ← Matrix.det_mul, ← map_mul, ← mul_inv_rev, hz2, inv_one, map_one,
      Matrix.det_one, one_pow]
  string v := by
    have h := (FermionFock.isFermionSite_massiveMatter D (m v)).string
    exact
      { mul_self := by rw [holeParity, ← map_mul, h.mul_self, map_one]
        mem_invariants := Matter.map_mem_invariants _ _ h.mem_invariants
        anticomm_ψ := fun a ↦ by
          rw [holeMatter_ψ, holeParity, ← map_mul, h.anticomm_ψ, map_neg, map_mul]
        anticomm_ψdag := fun a ↦ by
          rw [holeMatter_ψdag, holeParity, ← map_mul, h.anticomm_ψdag, map_neg, map_mul] }
  car v := by
    have h := (FermionFock.isFermionSite_massiveMatter D (m v)).car
    exact
      { ψ_ψ := fun a b ↦ by
          rw [holeMatter_ψ, holeMatter_ψ, ← map_mul, ← map_mul, ← map_add, h.ψ_ψ, map_zero]
        ψdag_ψdag := fun a b ↦ by
          rw [holeMatter_ψdag, holeMatter_ψdag, ← map_mul, ← map_mul, ← map_add,
            h.ψdag_ψdag, map_zero]
        ψ_ψdag := fun a b ↦ by
          rw [holeMatter_ψ, holeMatter_ψdag, ← map_mul, ← map_mul, ← map_add, h.ψ_ψdag]
          split_ifs
          exacts [map_one _, map_zero _] }
  isAdjoint v a :=
    isAdjoint_relabel _ ((FermionFock.isFermionSite_massiveMatter D (m v)).isAdjoint a)
  isAdjoint_string v :=
    isAdjoint_relabel _ (FermionFock.isFermionSite_massiveMatter D (m v)).isAdjoint_string

/-- The energy of the states: `|m|` times the number of the fermions for `m ≥ 0`, and of the holes
for `m < 0`. It is `m ψ†ψ` up to a constant. -/
theorem diagonalEnd_hole (m : ℝ) :
    diagonalEnd (FermionFock.basis n) (fun s ↦ ((|m| * s.card : ℝ) : ℂ)) =
      relabel (FermionFock.basis n) (holePerm m) ((m : ℂ) • FermionFock.totalNumber n) +
        ((if m < 0 then -m * Fintype.card n else 0 : ℝ) : ℂ) • 1 := by
  refine (FermionFock.basis n).ext fun s ↦ ?_
  obtain ⟨s, rfl⟩ := (holePerm m).surjective s
  rw [diagonalEnd_basis, LinearMap.add_apply, relabel_apply_basis, LinearMap.smul_apply,
    FermionFock.totalNumber_basis, map_smul, map_smul, Module.Basis.equiv_apply,
    LinearMap.smul_apply, one_apply_eq_self, smul_smul, ← add_smul]
  congr 1
  rcases lt_or_ge m 0 with h | h
  · have h1 : ((holePerm m s).card : ℝ) = Fintype.card n - s.card := by
      rw [holePerm, ite_eq_left h]
      change ((sᶜ).card : ℝ) = _
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ s)]
    rw [h1, ite_eq_left h, abs_of_neg h]
    push_cast
    ring
  · have h1 : holePerm m s = s := by rw [holePerm, ite_eq_right h.not_gt]; rfl
    rw [h1, ite_eq_right h.not_gt, abs_of_nonneg h]
    push_cast
    ring

/-- The fermions with a mass of either sign are unitary matter. -/
theorem isUnitaryMatter_hole (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (m : ℝ) :
    IsUnitaryMatter (FermionFock.basis n) (holeMatter D m) := by
  have hsite := FermionFock.isFermionSite_massiveMatter D m
  have h2 : ∀ a, (holeMatter D m).ψ a * (holeMatter D m).ψdag a +
      (holeMatter D m).ψdag a * (holeMatter D m).ψ a = 1 := fun a ↦ by
    rw [holeMatter_ψ, holeMatter_ψdag, ← map_mul, ← map_mul, ← map_add, hsite.car.ψ_ψdag,
      ite_eq_left rfl, map_one]
  have hadj : ∀ a, IsAdjoint (FermionFock.basis n) ((holeMatter D m).ψ a)
      ((holeMatter D m).ψdag a) := fun a ↦ by
    rw [holeMatter_ψ, holeMatter_ψdag]
    exact isAdjoint_relabel _ (hsite.isAdjoint a)
  have hdef : ∀ a, HasDefect (FermionFock.basis n) ((holeMatter D m).ψdag a)
      ((holeMatter D m).ψ a) := fun a ↦ HasDefect.of_car (IsAdjoint.symm (hadj a))
    (by rw [← h2 a])
  have hdef' : ∀ a, HasDefect (FermionFock.basis n) ((holeMatter D m).ψ a)
      ((holeMatter D m).ψdag a) := fun a ↦ HasDefect.of_car (hadj a)
    (by rw [← h2 a, add_comm])
  refine ⟨fun g ↦ ?_, hdef', hdef⟩
  rw [holeMatter_charge, holeMatter_charge]
  refine isAdjoint_relabel _ ?_
  have h3 : ∀ g, D g⁻¹ = (D g).conjTranspose := fun g ↦ by
    have h4 : (D g).conjTranspose * D g = 1 := (Matrix.mem_unitaryGroup_iff'.1 (hU g))
    calc D g⁻¹ = (D g).conjTranspose * D g * D g⁻¹ := by rw [h4, one_mul]
      _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [massiveMatter_charge, massiveMatter_charge, inv_inv]
  have h5 := (FermionFock.isAdjoint_secondQ (D g)).smul
    ((D g⁻¹).det ^ (if m < 0 then 1 else 0))
  rwa [star_pow, ← Matrix.det_conjTranspose, h3, Matrix.conjTranspose_conjTranspose, ← h3] at h5

/-- **Heavy fermions with masses of either sign satisfy the conditions on the matter**, if
`Δ₀ ≤ |m_v| ≤ M`. -/
theorem isMassive_hole {L : ℕ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : Link L → ℝ}
    {β : Corner L → ℂ} {t : Link L → ℂ} {m : Vertex L → ℝ} {M a₀ a₁ B Δ₀ : ℝ}
    (h0 : ∀ e, a₀ ≤ a e) (h1 : ∀ e, a e ≤ a₁) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B)
    (hΔ₀ : 0 ≤ Δ₀) (hm : ∀ v, Δ₀ ≤ |m v|) (hM : ∀ v, |m v| ≤ M) :
    IsMassive (FermionFock.basis n) (fun v ↦ holeMatter D (m v)) a β t
      (fun v s ↦ |m v| * s.card) ∅ a₀ a₁ B Δ₀ (M * Fintype.card n) where
  le_electric := h0
  electric_le := h1
  plaquette_le := hβ
  hopping_le := ht
  mass_vacuum _ := by rw [Finset.card_empty, Nat.cast_zero, mul_zero]
  le_mass v s hs := by
    have h2 : (1 : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
    nlinarith [hm v]
  mass_le v s := mul_le_mul (hM v) (by exact_mod_cast Finset.card_le_univ s) (Nat.cast_nonneg _)
    ((abs_nonneg _).trans (hM v))
  unitary v := isUnitaryMatter_hole hU (m v)
  charge_vacuum v g := by
    rw [holeMatter_charge, ← holePerm_vacuum (m v), relabel_apply_basis,
      FermionFock.massiveMatter_charge_vacuum D (m v) g, Module.Basis.equiv_apply]
  mass_invariant v g := by
    rw [diagonalEnd_hole]
    refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
    have h2 : Commute ((FermionFock.massiveMatter D (m v)).charge g).val
        ((m v : ℂ) • FermionFock.totalNumber n) := by
      rw [massiveMatter_charge]
      exact ((FermionFock.commute_totalNumber_secondQ (D g)).symm.smul_left _).smul_right _
    exact h2.map (relabel (FermionFock.basis n) (holePerm (m v)))

end Hole

/-! ### The statement -/

/-- **A gapped ground state on the gauge-invariant states, with an area law**, of the Hamiltonian

`Σ_e a_e E_e² + Σ_v m_v ψ†_v ψ_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

with canonical fermions in the representation `D` on the square lattice, up to a constant. There are
a normalized gauge-invariant vector `Ψ` and a number `E₀` such that `H Ψ = E₀ Ψ`, the energy of the
gauge-invariant states orthogonal to `Ψ` is at least `E₀ + δ`, every gauge-invariant vector with
`H Φ = E₀ Φ` is a multiple of `Ψ`, and the entropy of the fermions at the vertices in `A` and of the
links that begin there is at most `C |∂A|`, for every set `A` of vertices.

The Jordan–Wigner strings are those of the order `r` of the vertices. The idle factors of the sites
(`LGTLean/Models/YangMills/MatterSites.lean`) have an energy of their own, `ε` or `a₀ E²`, and `Ψ`
vanishes unless they are idle. -/
def HasFermionAreaLaw {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
    {L : ℕ} (a : Link L → ℝ) (β : Corner L → ℂ) (t : Link L → ℂ) (m : Vertex L → ℝ)
    (r : Vertex L ↪ ℕ) (a₀ ε δ C : ℝ) : Prop :=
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
    (∀ k s, idleValue o ∅ s k ≠ 1 → Ψ k = 0) ∧
    ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
      fermionEntropy (squareLinks L)
        (fun v (s : Finset n) ↦ (-1) ^ ((holePerm (m v)).symm s).card) r Ψ (vertexSet A) ≤
        ENNReal.ofReal (C *
          (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card)

end MatterSites

open MatterSites

/-- **The gap on the gauge-invariant states and the area law for heavy fermions at strong
coupling**, for a compact matrix group with a gap `c` of the electric energy of a link and a
central element `z` with `z² = 1` and `D(z) = -1`. The masses have either sign and
`M₀ ≤ |m_v| ≤ M₁`, and the condition is `43264 e N B < min (M₀, a₀ c)`. The gap is at least `(12/13) min (M₀, a₀ c)`. The constant `C`
does not depend on the size of the lattice, on the couplings within the bounds, on the order or on
the region. -/
theorem exists_hasFermionAreaLaw {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {c : ℝ}
    (hc : HasLinkGap T c) {z : G} (hz : z ∈ Subgroup.center G) (hz2 : z * z = 1) (hDz : D z = -1)
    {a₀ a₁ B M₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < min M₀ (a₀ * c)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ hD hU T b ev o c) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ} {m : Vertex L → ℝ},
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → (∀ e, ‖t e‖ ≤ B) →
        (∀ v, M₀ ≤ |m v|) → (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionAreaLaw b ev o a β t m r a₀ (min M₀ (a₀ * c))
            (12 / 13 * min M₀ (a₀ * c)) C := by
  have hΔ₀ : 0 < min M₀ (a₀ * c) := lt_min hM₀ (mul_pos ha₀ hc.pos)
  have hcard : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ hD hU hT hTh hc hz2
  obtain ⟨C, hC, H⟩ := hb.exists_groundState_fermions hT hTh (FermionFock.basis n) ∅ hs ha₀ ha₁ hB
    hΔ₀ (min_le_right _ _) (M₁ := M₁ * Fintype.card n)
    (((min_le_left _ _).trans hM₁).trans (le_mul_of_one_le_right (hM₀.le.trans hM₁) hcard)) hstrong
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L a β t m} h0 h1 hβ ht hm hm' r ↦ ?_⟩
  exact H (isMassive_hole hU h0 h1 hβ ht hΔ₀.le (fun v ↦ (min_le_left _ _).trans (hm v)) hm')
    (isFermionic_hole m hz hz2 hDz) (fun v s ↦ holeParity_basis (m v) s) r

/-- The Kogut–Susskind coupling of a plaquette has modulus `1/(2 g²)`. -/
theorem norm_magnetic_coupling (g : ℝ) : ‖(-(1 / (2 * (g : ℂ) ^ 2)) : ℂ)‖ = 1 / (2 * g ^ 2) := by
  rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_two,
    Real.norm_eq_abs, sq_abs]

/-- **`SU(N)` with `N` even and heavy fermions at strong coupling, with the Kogut–Susskind
couplings**, for example `SU(2)`. Let `C_F = (N² - 1)/(2N)`, let `M₀ ≤ |m_v| ≤ M₁` be the masses, of
either sign, let `t₀` be a bound of the hopping amplitudes, and let

`43264 e N max (1/(2 g²), t₀) < min (M₀, (g²/2) C_F)`.

Then `H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.) +
Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` has a gapped ground state on the gauge-invariant states, with a gap
of at least `(12/13) min (M₀, (g²/2) C_F)`, and the area law holds
(`LGT.YangMills.MatterSites.HasFermionAreaLaw`), for every size `L` of the lattice with one constant
`C`. The condition is sufficient and far from sharp. -/
theorem exists_hasFermionAreaLaw_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (hn : Even (Fintype.card n)) (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g t₀ M₀ M₁ : ℝ} (hg : g ≠ 0) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀ <
      min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v, M₀ ≤ |m v|) →
        (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionAreaLaw b ev o (fun _ ↦ g ^ 2 / 2) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t m r
            (g ^ 2 / 2) (min M₀ (g ^ 2 / 2 * fundamentalCasimir n))
              (12 / 13 * min M₀ (g ^ 2 / 2 * fundamentalCasimir n)) C := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨z, hz, hz2, hDz⟩ := exists_parity_specialUnitary hn
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ := exists_hasFermionAreaLaw μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hTh (hasLinkGap_specialUnitary hT) hz hz2 hDz hg2 le_rfl
    (le_max_of_le_left (by positivity)) hM₀ hM₁ hstrong
  exact ⟨κ, b, ev, o, hb, C, hC, fun {L t m} ht hm hm' r ↦ H (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm hm' r⟩

/-- **`U(N)`, `N ≥ 1`, with heavy fermions at strong coupling and the Kogut–Susskind couplings**:
the same as `LGT.YangMills.exists_hasFermionAreaLaw_specialUnitary` with the gap `N/2` of the
electric energy `E²` of a link in place of `C_F`, for every `N`. For `N = 1` this is compact QED
with one species of fermions of charge one. -/
theorem exists_hasFermionAreaLaw_unitary {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
    (μ : Measure (unitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (unitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g t₀ M₀ M₁ : ℝ} (hg : g ≠ 0) (hM₀ : 0 < M₀)
    (hM₁ : M₀ ≤ M₁) (hstrong : 43264 * Real.exp 1 * Fintype.card n * max (1 / (2 * g ^ 2)) t₀ <
      min M₀ (g ^ 2 / 2 * (Fintype.card n / 2))) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (unitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_unitaryHom unitaryHom_mem T b ev o (Fintype.card n / 2))
      (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v, M₀ ≤ |m v|) →
        (∀ v, |m v| ≤ M₁) → ∀ r : Vertex L ↪ ℕ,
          HasFermionAreaLaw b ev o (fun _ ↦ g ^ 2 / 2) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t m r
            (g ^ 2 / 2) (min M₀ (g ^ 2 / 2 * (Fintype.card n / 2)))
              (12 / 13 * min M₀ (g ^ 2 / 2 * (Fintype.card n / 2))) C := by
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
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ := exists_hasFermionAreaLaw μ continuous_unitaryHom
    unitaryHom_mem hT hTh (hasLinkGap_unitary hT) hz hz2 rfl hg2 le_rfl
    (le_max_of_le_left (by positivity)) hM₀ hM₁ hstrong
  exact ⟨κ, b, ev, o, hb, C, hC, fun {L t m} ht hm hm' r ↦ H (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm hm' r⟩

end YangMills

end LGT

end
