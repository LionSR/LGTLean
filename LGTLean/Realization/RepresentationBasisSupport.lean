/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy
import LGTLean.Gauge.TensorFunctional
import LGTLean.Realization.RepresentationBasisGenerators
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Rep.VertexSupport

/-!
# The electric spectrum of a pure gauge theory in the representation basis

On the pure gauge theory `LGT.RepBasis.pureSystem` the electric Hamiltonian
`H_E = Σ_e f(J_e)`, for any function `f` of the representation on a link, is diagonal in the
labellings `j : E → ι` of the links, with the energy `Σ_e f(j_e)` on the sector of `j`. This file
determines its spectrum on the gauge-invariant states and bounds the first excitation from below.

* `μ` is an eigenvalue of `H_E` on the gauge-invariant states exactly when `μ = Σ_e f(j_e)` for a
  labelling `j` with nonzero intertwiners at every vertex
  (`LGT.RepBasis.exists_physical_eigenvector_iff`).
* Let `o` label the trivial representation (`LGT.IsTrivialLabel`). In every sector with a nonzero
  component of a gauge-invariant state, no vertex has exactly one end of an excited link
  (`LGT.RepBasis.isLeafless_excitedLinks_of_coeff_ne_zero`).
* If `f` vanishes on `o` and is positive elsewhere, the states without electric energy are the
  multiples of the vacuum `|Ω⟩`, the state without flux
  (`LGT.RepBasis.electric_eq_zero_iff`).
* If moreover `f ≥ c` on every other label, **every other eigenvalue on the gauge-invariant
  states is at least `c` times the girth of the lattice**
  (`LGT.RepBasis.exists_eigenvalue_eq_and_girth_le`): the excited links contain a cycle.

The gauge group is arbitrary, the link spaces are not truncated, and the lattice is any finite
lattice. This is a statement at strong coupling, for `H_E` alone, on a lattice of fixed spacing.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1135: the strong-coupling
Hamiltonian `H_0 = H_E`, its vacuum without flux, the excitation of a link at the cost of the
Casimir, `N` excited links with the energy `N (g²/2) C₂(r)`, and the Gauss law restricting them.
The source does not state the gap as a theorem.

## Main definitions

* `LGT.RepBasis.vacuum` — the state without flux, the constant wave function on every link.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepBasis

open SectorBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (C : Coupling D Dj) (Λ : Lattice V E)

/-! ### The electric Hamiltonian on the sectors -/

/-- **The electric Hamiltonian on the state `|j, a⟩`** is the energy `Σ_e f(j_e)`. Source:
arXiv:1503.02312v2, lines 1126–1132. -/
theorem electric_labelBasis (f : ι → ℂ) (j : E → ι) (a : ∀ e, d (j e) × d (j e)) :
    (pureSystem C Λ).electric (fun _ ↦ electric f) (labelBasis d V E ⟨j, a⟩) =
      (∑ e, f (j e)) • labelBasis d V E ⟨j, a⟩ := by
  rw [GaugeSystem.electric, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [labelBasis_apply, matterLabelBasis_apply]
  refine GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ _ _ e _ _ _ ?_
  rw [unitBasis_apply, electric_single, DFinsupp.single_smul]

/-- The electric Hamiltonian multiplies the coefficients in the sector `j` by `Σ_e f(j_e)`. -/
theorem coeff_electric (f : ι → ℂ) (j : E → ι) (Ψ : PureSpace d V E) :
    coeff (labelBasis d V E) j ((pureSystem C Λ).electric (fun _ ↦ electric f) Ψ) =
      (∑ e, f (j e)) • coeff (labelBasis d V E) j Ψ := by
  have h : coeff (labelBasis d V E) j ∘ₗ (pureSystem C Λ).electric (fun _ ↦ electric f) =
      (∑ e, f (j e)) • coeff (labelBasis d V E) j := by
    refine (labelBasis d V E).ext fun ⟨j', a⟩ ↦ ?_
    rw [LinearMap.comp_apply, electric_labelBasis, map_smul, LinearMap.smul_apply]
    by_cases hj : j' = j
    · subst hj; rfl
    · rw [coeff_basis_of_ne _ hj, smul_zero, smul_zero]
  exact LinearMap.congr_fun h Ψ

omit [DecidableEq ι] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
/-- A nonzero state has nonzero coefficients in some sector. -/
theorem exists_coeff_ne_zero {Ψ : PureSpace d V E} (hΨ : Ψ ≠ 0) :
    ∃ j, coeff (labelBasis d V E) j Ψ ≠ 0 := by
  by_contra! h
  exact hΨ (ext_coeff _ fun j ↦ by rw [h j, map_zero])

/-- An eigenvalue of the electric Hamiltonian is the energy of every sector in which the
eigenvector has nonzero coefficients. -/
theorem eq_sum_of_coeff_ne_zero {f : ι → ℂ} {μ : ℂ} {Ψ : PureSpace d V E}
    (h : (pureSystem C Λ).electric (fun _ ↦ electric f) Ψ = μ • Ψ) {j : E → ι}
    (hj : coeff (labelBasis d V E) j Ψ ≠ 0) : μ = ∑ e, f (j e) := by
  have h' := coeff_electric C Λ f j Ψ
  rw [h, map_smul] at h'
  exact smul_left_injective ℂ hj h'

/-- **The spectrum of the electric Hamiltonian on the gauge-invariant states**: `μ` is an
eigenvalue of `H_E = Σ_e f(J_e)` with a gauge-invariant eigenvector exactly when
`μ = Σ_e f(j_e)` for a labelling `j` of the links with nonzero intertwiners at every vertex.
Source: arXiv:1503.02312v2, lines 1095–1132. -/
theorem exists_physical_eigenvector_iff (f : ι → ℂ) (μ : ℂ) :
    (∃ Ψ ∈ (pureSystem C Λ).physical, Ψ ≠ 0 ∧
        (pureSystem C Λ).electric (fun _ ↦ electric f) Ψ = μ • Ψ) ↔
      ∃ j : E → ι, (∀ v, intertwiners Λ D j v ≠ ⊥) ∧ μ = ∑ e, f (j e) := by
  constructor
  · rintro ⟨Ψ, hΨ, hne, h⟩
    obtain ⟨j, hj⟩ := exists_coeff_ne_zero hne
    refine ⟨j, (invariants_sectorGauge_ne_bot_iff Λ).mp fun h0 ↦ hj ?_,
      eq_sum_of_coeff_ne_zero C Λ h hj⟩
    have := (mem_physical_iff C Λ Ψ).mp hΨ j
    rwa [h0, Submodule.mem_bot] at this
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((invariants_sectorGauge_ne_bot_iff Λ).mpr hj)
    refine ⟨sectorEmb (labelBasis d V E) j c, ?_,
      fun h ↦ hc0 (sectorEmb_injective _ j (h.trans (map_zero _).symm)), ?_⟩
    · rw [GaugeSystem.mem_physical_iff]
      exact apply_sectorEmb_eq_self (gauge_labelBasis C Λ) hc
    · simp only [sectorEmb_apply, map_sum, map_smul, electric_labelBasis, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _

/-! ### Excited links -/

variable {o : ι}

/-- **The excited links of a gauge-invariant state have no loose end**: in every sector `j` in
which a gauge-invariant state has nonzero coefficients, no vertex has exactly one end of a link
with `j_e ≠ o`. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem isLeafless_excitedLinks_of_coeff_ne_zero (hD : IsTrivialLabel D o)
    {Ψ : PureSpace d V E} (hΨ : Ψ ∈ (pureSystem C Λ).physical) {j : E → ι}
    (hj : coeff (labelBasis d V E) j Ψ ≠ 0) : Λ.IsLeafless (· ∈ excitedLinks o j) := by
  refine isLeafless_excitedLinks Λ hD fun h0 ↦ hj ?_
  have := (mem_physical_iff C Λ Ψ).mp hΨ j
  rwa [h0, Submodule.mem_bot] at this

omit [Fintype V] [DecidableEq V] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq E] in
/-- The electric energy of a labelling is at least `c` for every excited link. -/
theorem mul_card_excitedLinks_le {f : ι → ℝ} {c : ℝ} (hf0 : f o = 0)
    (hfc : ∀ J, J ≠ o → c ≤ f J) (j : E → ι) :
    c * (excitedLinks o j).card ≤ ∑ e, f (j e) := by
  have h : ∑ e ∈ excitedLinks o j, f (j e) = ∑ e, f (j e) :=
    Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      rw [mem_excitedLinks, not_not] at he
      rw [he, hf0]
  rw [← h, mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun e he ↦ hfc _ (mem_excitedLinks.mp he)

/-- **The gap of the electric Hamiltonian on the gauge-invariant states**, for a lattice on which
every nonempty set of links without a loose end has at least `N` links. If the energy `f` vanishes
on the trivial representation and is at least `c ≥ 0` on every other one, every eigenvalue is real,
and is zero or at least `c N`. Source: arXiv:1503.02312v2, lines 1095–1135. -/
theorem exists_eigenvalue_eq_and_le_of_isLeafless (hD : IsTrivialLabel D o) {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf0 : f o = 0) (hfc : ∀ J, J ≠ o → c ≤ f J) {N : ℕ}
    (hN : ∀ S : Finset E, Λ.IsLeafless (· ∈ S) → S.Nonempty → N ≤ S.card)
    {Ψ : PureSpace d V E} (hΨ : Ψ ∈ (pureSystem C Λ).physical) (hne : Ψ ≠ 0) {μ : ℂ}
    (h : (pureSystem C Λ).electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ = μ • Ψ) :
    ∃ t : ℝ, μ = t ∧ (t = 0 ∨ c * N ≤ t) := by
  obtain ⟨j, hj⟩ := exists_coeff_ne_zero hne
  refine ⟨∑ e, f (j e), by rw [eq_sum_of_coeff_ne_zero C Λ h hj]; push_cast; rfl, ?_⟩
  rcases (excitedLinks o j).eq_empty_or_nonempty with h0 | h0
  · left
    rw [excitedLinks_eq_empty_iff.mp h0]
    simp [hf0]
  · right
    refine le_trans ?_ (mul_card_excitedLinks_le hf0 hfc j)
    have h' := hN _ (isLeafless_excitedLinks_of_coeff_ne_zero C Λ hD hΨ hj) h0
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h') hc

omit [DecidableEq V] [Fintype V] in
/-- **The gap of the electric Hamiltonian is at least the energy of a shortest cycle**: every
eigenvalue on the gauge-invariant states is zero or at least `c · girth`, for the energy `f` zero
on the trivial representation and at least `c ≥ 0` on every other one. Source:
arXiv:1503.02312v2, lines 1095–1135. -/
theorem exists_eigenvalue_eq_and_girth_le [DecidableEq V] [Fintype V] (hD : IsTrivialLabel D o)
    {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf0 : f o = 0) (hfc : ∀ J, J ≠ o → c ≤ f J)
    {Ψ : PureSpace d V E} (hΨ : Ψ ∈ (pureSystem C Λ).physical) (hne : Ψ ≠ 0) {μ : ℂ}
    (h : (pureSystem C Λ).electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ = μ • Ψ) :
    ∃ t : ℝ, μ = t ∧ (t = 0 ∨ c * Λ.girth ≤ t) :=
  exists_eigenvalue_eq_and_le_of_isLeafless C Λ hD hc hf0 hfc
    (fun _ hS hne ↦ hS.girth_le_card hne) hΨ hne h

/-! ### The vacuum -/

variable (d V E) in
/-- **The strong-coupling vacuum**: no flux on any link, the matrix `1` in the block of the
trivial representation. Source: arXiv:1503.02312v2, lines 1095–1104. -/
def vacuum (o : ι) : PureSpace d V E :=
  basisVec ℂ (fun _ : V ↦ ()) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦
    (DFinsupp.single o 1 : Space d)

/-- **The vacuum is gauge invariant.** -/
theorem vacuum_mem_physical (ho : ∀ g, D o g = 1) :
    vacuum d V E o ∈ (pureSystem C Λ).physical := by
  rw [GaugeSystem.mem_physical_iff]
  intro k
  rw [vacuum, basisVec, pureSystem, matterSystem, GaugeSystem.tensor_gauge_tprod]
  congr 2
  funext e
  rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
  change leftHom D _ (rightHom D _ _) = _
  rw [rightHom_single, leftHom_single, ho, ho]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- For a one-dimensional trivial representation the vacuum is the basis state without flux. -/
theorem vacuum_eq_labelBasis [Unique (d o)] :
    vacuum d V E o = labelBasis d V E ⟨fun _ ↦ o, fun _ ↦ default⟩ := by
  rw [labelBasis_apply, matterLabelBasis_apply, vacuum]
  congr 2
  funext e
  rw [unitBasis_apply]
  congr 1
  ext a b
  rw [Subsingleton.elim a default, Subsingleton.elim b default, Matrix.one_apply_eq]
  exact (Matrix.single_apply_same _ _ _).symm

omit [∀ J, Fintype (d J)] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem vacuum_ne_zero [Finite V] [Finite E] [Nonempty (d o)] : vacuum d V E o ≠ 0 := by
  refine tprod_tmul_tprod_ne_zero (fun v h ↦ ?_) fun e h ↦ ?_
  · exact one_ne_zero (Finsupp.single_eq_zero.mp h)
  · obtain ⟨a⟩ := ‹Nonempty (d o)›
    have h' := congrFun (congrFun (DFinsupp.single_eq_zero.mp h) a) a
    rw [Matrix.one_apply_eq] at h'
    exact one_ne_zero h'

omit [Fintype V] in
/-- **The vacuum has no electric energy.** -/
theorem electric_vacuum {f : ι → ℂ} (hf0 : f o = 0) :
    (pureSystem C Λ).electric (fun _ ↦ electric f) (vacuum d V E o) = 0 := by
  rw [GaugeSystem.electric, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have h := GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ C.gaugeLink)
    (fun _ ↦ Matter.trivial Dj _) e (electric f) (fun _ : V ↦ Finsupp.single () (1 : ℂ))
    (fun _ : E ↦ (DFinsupp.single o 1 : Space d)) (c := 0)
    (by rw [electric_single, hf0, zero_smul, zero_smul, DFinsupp.single_zero])
  rwa [zero_smul] at h

omit [Fintype V] in
/-- **The vacuum is the unique state without electric energy**, when the trivial representation
is one-dimensional and the energy `f` vanishes on it and is positive on every other one. The
statement holds on the whole state space, gauge invariant or not. Source: arXiv:1503.02312v2,
lines 1095–1104. -/
theorem electric_eq_zero_iff [Finite V] [Unique (d o)] {f : ι → ℝ} (hf0 : f o = 0)
    (hf : ∀ J, J ≠ o → 0 < f J) {Ψ : PureSpace d V E} :
    (pureSystem C Λ).electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ = 0 ↔
      ∃ a : ℂ, Ψ = a • vacuum d V E o := by
  have := Fintype.ofFinite V
  constructor
  · intro h
    refine ⟨coeff (labelBasis d V E) (fun _ ↦ o) Ψ fun _ ↦ default,
      ext_coeff (labelBasis d V E) fun j ↦ ?_⟩
    rw [map_smul, vacuum_eq_labelBasis, basis_eq_sectorEmb]
    by_cases hj : j = fun _ ↦ o
    · subst hj
      rw [coeff_sectorEmb]
      funext a
      rw [Subsingleton.elim a fun _ ↦ default]
      simp
    · rw [coeff_sectorEmb_of_ne _ (Ne.symm hj), smul_zero]
      by_contra hj0
      have h' := eq_sum_of_coeff_ne_zero C Λ (μ := 0) (by rw [h, zero_smul]) hj0
      have h'' : ∑ e, f (j e) = 0 := by exact_mod_cast h'.symm
      have hnn : ∀ J, 0 ≤ f J := fun J ↦ by
        by_cases hJ : J = o
        · rw [hJ, hf0]
        · exact (hf J hJ).le
      refine hj (funext fun e ↦ ?_)
      by_contra he
      exact (hf _ he).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ hnn (j e)).mp h'' e
        (Finset.mem_univ e))
  · rintro ⟨a, rfl⟩
    rw [map_smul, electric_vacuum C Λ (by exact_mod_cast hf0), smul_zero]

end RepBasis

end LGT

end
