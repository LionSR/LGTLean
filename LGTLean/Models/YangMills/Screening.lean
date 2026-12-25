/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StaggeredMassGap
import LGTLean.Models.YangMills.StaticQuarks
import LGTLean.Realization.FermionScreening

/-!
# Screening: the static potential with dynamical fermions is bounded

Static quarks and antiquarks in the untruncated Kogut–Susskind theory of a compact gauge group with
fermions at the vertices. With `E₀` the infimum of the spectrum on the gauge-invariant states
without static charges, and `E` the one with static charges at the vertices of a set `X`,

  `E ≤ E₀ + Σ_{x ∈ X} N |m_x| + 4 N Σ_e |ε_e|`,

the last sum over the links with an end in `X`
(`LGT.YangMills.minMaxValue_massive_withStatic_le`). On the hypercubic torus, with `|m_x| ≤ m₀` and
`|ε_e| ≤ t`, a quark at `x` and an antiquark at `y` satisfy

  `E(x, y) ≤ E₀ + 2 N (m₀ + 8 d t)`

(`LGT.YangMills.staticEnergy_specialUnitary_pair_le` for `SU(N)`). The bound does not depend on the
distance, on the size of the lattice, or on `g²`. This holds for every `g²`, large or small; no
expansion is used. The electric energy does not enter, since the fermions at the vertex of a static
charge form a state with it that is neutral, in the sense that it transforms as the vertex did
before, and the links are unchanged (`LGTLean/Rep/ChargeScreening.lean`).

`E₀` and `E` are infima, and no ground state is used. For `a_e > 0` both Hamiltonians have a compact
resolvent at every coupling (`LGT.YangMills.exists_isCompactResolvent_fermionicHamiltonian`,
`LGT.YangMills.exists_isCompactResolvent_withStatic`). At strong coupling, `E₀` is the energy of the
unique ground state (`LGTLean/Models/YangMills/StaggeredMassGap.lean`).

## The static charges

* A quark or an antiquark at a vertex is screened, if the fermions transform in a representation `D`
  with `det D = 1`, as for `SU(N)` in the defining representation
  (`LGT.YangMills.colourScreening`).
* Any number of quarks and antiquarks at one vertex, a charge `D ⊗ ⋯ ⊗ D ⊗ D* ⊗ ⋯ ⊗ D*`, is
  screened by composition (`LGT.Matter.Screening.comp`), and the constant does not depend on their
  number. The energy is the lowest one among the irreducible parts of the product.
* For one irreducible charge in a given higher representation, such as the symmetric square of the
  defining representation of `SU(N)`, the fermions of one vertex are not enough, and nothing is
  proved here. Such a charge would have to be screened by the fermions of several vertices or by
  loops of flux.
* If a central element of the gauge group acts on the fermions by a scalar and on the charge by a
  scalar `≠ 1`, as for matter of trivial `N`-ality and a quark, the charge is not screened in this
  way (`LGT.Matter.Screening.isEmpty_of_charge_eq_smul`).

## Comparison with the theory without dynamical matter

Without hopping terms, and with matter on which a central element acts trivially away from the
charges, the energy of a quark and an antiquark at strong coupling grows at least linearly with the
distance `R`, `E ≥ E₀ + δ R` (`LGT.YangMills.add_dist_le_minMaxValue_static`,
`LGT.YangMills.strongCoupling_hypercubicTorus`). With the fermions of this file such a bound fails
at every coupling for every `δ > 0` and `R > 2 N (m₀ + 8 d t) / δ`: the static potential does not
detect confinement in the presence of matter in the defining representation. That charges of trivial
`N`-ality can be screened by the gauge field alone is shown in `LGTLean/Examples/S3Screening.lean`
and `LGTLean/Examples/SU2AdjointScreening.lean`.

The numerical counterpart for `SU(2)` in one space dimension, with links truncated to the trivial
and the fundamental representation, is the breaking of the string in arXiv:1505.04441, lines
120–125: from a certain distance on, the energy of two static charges does not depend on the
distance. The source proves no bound, and the truncated links are not covered here, because the link
variable is assumed unitary.

The lattice is finite and its spacing is fixed; nothing is claimed about the continuum theory.

## Main definitions

* `LGT.YangMills.colourScreening` — a static quark or antiquark is screened by its vertex.
* `LGT.YangMills.staticEnergy` — the lowest energy with static quarks and antiquarks.

## Main results

* `LGT.YangMills.minMaxValue_withStatic_le` — arbitrary fermion sites and couplings.
* `LGT.YangMills.minMaxValue_massive_withStatic_le`, `LGT.YangMills.staticEnergy_le` — fermions
  with a mass on every vertex.
* `LGT.YangMills.staticEnergy_hypercubicTorus_le`,
  `LGT.YangMills.staticEnergy_specialUnitary_pair_le` — the hypercubic torus and `SU(N)`.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

namespace LGT

/-! ### The site of a vertex with a static charge -/

section Site

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {M W : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
  {m : Matter D (Module.End ℂ M)} {κ κW : Type*} {b : Module.Basis κ ℂ M} {τ A : Module.End ℂ M}
  {w : κ → ℝ}

/-- A vertex with a static charge is a fermion site, with the on-site energy of the fermions. -/
theorem Matter.IsFermionSite.withStatic (h : m.IsFermionSite b τ A w)
    (bW : Module.Basis κW ℂ W) (R : G →* Module.End ℂ W) :
    (m.withStatic R).IsFermionSite (b.tensorProduct bW) (τ.rTensor W) (A.rTensor W)
      fun k ↦ w k.1 where
  isAdjoint a := (h.isAdjoint a).rTensor bW
  isAdjoint_string := h.isAdjoint_string.rTensor bW
  string := h.string.withStatic R
  car := h.car.withStatic R
  energy_apply k := by
    rw [Module.Basis.tensorProduct_apply', LinearMap.rTensor_tmul, h.energy_apply,
      TensorProduct.smul_tmul']

end Site

namespace YangMills

open RepFunctions GaugeSystem FermionFock StaticColour

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM W : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {κM κW : V → Type*} [∀ v, Fintype (κM v)]
  [∀ v, Fintype (κW v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {bW : ∀ v, Module.Basis (κW v) ℂ (W v)}
  [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P H : Type*} [Fintype P]
  [Fintype H] {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {w : ∀ v, κM v → ℝ} {a : E → ℝ} {R : ∀ v, G →* Module.End ℂ (W v)}
  (S : ∀ v, (matter v).Screening (bM v) (τ v) (bW v) (R v))

omit [LinearOrder V] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace G] in
/-- Gauge-invariant states of the vertices without flux on the links are gauge invariant. -/
theorem physical_ne_bot_of_charge_apply [DecidableEq V] (x : ∀ v, MM v) (hx : ∀ v, x v ≠ 0)
    (hg : ∀ v g, ((matter v).charge g : Module.End ℂ (MM v)) (x v) = x v) :
    (system Λ matter).physical ≠ ⊥ := by
  have hone : (1 : Space D) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : Space D ↦ f.val 1) h
    simp at h1
  refine (Submodule.ne_bot_iff _).2 ⟨PiTensorProduct.tprod ℂ x ⊗ₜ PiTensorProduct.tprod ℂ
    fun _ : E ↦ (1 : Space D), (GaugeSystem.mem_physical_iff _ _).2 fun g ↦ ?_,
    tprod_tmul_tprod_ne_zero hx fun _ ↦ hone⟩
  refine (GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g _ _).trans ?_
  congr 2
  exact funext fun v ↦ hg v (g v)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] [∀ v, Fintype (κM v)] in
/-- The Hamiltonian is bounded below, on all states and for arbitrary couplings with
`a_e ≥ 0`. -/
theorem exists_mul_le_fermionicHamiltonian [∀ v, Finite (κM v)] {hD : Continuous D}
    {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 ≤ a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) :
    ∃ c : ℝ, ∀ Φ, c * (basisInner (productBasis bM fun _ : E ↦ b) Φ Φ).re ≤
      (basisInner (productBasis bM fun _ : E ↦ b) Φ (K.fermionicHamiltonian τ Φ)).re := by
  classical
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb hm
  have hbdd : IsL2Bounded (productBasis bM fun _ : E ↦ b)
      (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i)))
      (∑ i, Sum.elim (fun p ↦ ‖K.plaquetteCoupling p‖ * Fintype.card n)
        (fun h ↦ ‖K.hopCoupling h‖ * Fintype.card n) i) := IsL2Bounded.sum _ fun i _ ↦ by
    rcases i with p | h
    · exact (hS.isL2Bounded_wilsonLoop _).smul _
    · exact (hS.isL2Bounded_fermionHopping _).smul _
  have hdiag := fun p ↦ sum_linkEmb_add_sum_matterEmb_apply Λ (fun _ ↦ gaugeLink D)
    matter bM (fun _ ↦ b) (A := K.electric) (B := K.mass) (a := fun e k ↦ a e * ev k)
    (c := w)
    (fun e k ↦ by rw [hE, LinearMap.smul_apply, hev, smul_smul, Complex.ofReal_mul])
    (fun v ↦ (hm v).energy_apply) p
  obtain ⟨c, hc⟩ := (Set.finite_range fun k : ∀ v, κM v ↦ ∑ v, w v (k v)).bddBelow
  have hlow : ∀ p : (∀ v, κM v) × (E → κ),
      c ≤ ∑ e, a e * ev (p.2 e) + ∑ v, w v (p.1 v) := fun p ↦ by
    have h1 := hc ⟨p.1, rfl⟩
    have h2 : 0 ≤ ∑ e, a e * ev (p.2 e) :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev0 _)
    dsimp only at h1
    linarith
  refine ⟨c - ∑ i, Sum.elim (fun p ↦ ‖K.plaquetteCoupling p‖ * Fintype.card n)
    (fun h ↦ ‖K.hopCoupling h‖ * Fintype.card n) i, fun Φ ↦ ?_⟩
  have h1 := mul_le_re_basisInner_of_eigenbasis hdiag hlow Φ
  have h2 := (abs_le.1 (hbdd.abs_re_basisInner_le Φ)).1
  have h3 : K.fermionicHamiltonian τ = (∑ e, (system Λ matter).linkEmb e (K.electric e) +
      ∑ v, (system Λ matter).matterEmb v (K.mass v)) +
        ∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i)) := by
    rw [KogutSusskind.fermionicHamiltonian, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    rfl
  rw [h3, LinearMap.add_apply, map_add, Complex.add_re, sub_mul, sub_eq_add_neg]
  exact add_le_add h1 h2

/-- **Screened static charges have a bounded energy**, for a compact gauge group without a
truncation of the links. Let `E₀` and `E` be the infima of the spectrum on the gauge-invariant
states without and with the static charges `R_v`, which are screened by the fermions of their
vertices and are trivial outside of `X`. If the energies of the fermion site `v ∈ X` lie between
`l_v` and `h_v`, then

  `E ≤ E₀ + Σ_{v ∈ X} (h_v - l_v) + 2 N Σ_h |t_h|`,

the last sum over the hopping terms with an end in `X`. The lattice, the couplings of the electric
energies `a_e ≥ 0`, of the plaquettes and of the hopping terms are arbitrary. -/
theorem minMaxValue_withStatic_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 ≤ a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v))
    (hτ : ∀ v, Commute (τ v) (K.mass v)) {X : Finset V}
    (hX : ∀ v ∉ X, (S v).IsNeutral) {l h : V → ℝ} (hl : ∀ v ∈ X, ∀ k, l v ≤ w v k)
    (hh : ∀ v ∈ X, ∀ k, w v k ≤ h v) (hne : (system Λ matter).physical ≠ ⊥) :
    minMaxValue (fun v ↦ (bM v).tensorProduct (bW v)) μ
        ((K.withStatic R).fermionicHamiltonian fun v ↦ (τ v).rTensor (W v))
        (system Λ fun v ↦ (matter v).withStatic (R v)).physical 0 ≤
      minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 +
        (∑ v ∈ X, (h v - l v) + 2 * Fintype.card n *
          ∑ i with (K.hop i).1 ∈ X ∨ (K.hop i).2.1 ∈ X, ‖K.hopCoupling i‖) := by
  classical
  obtain ⟨κ, b, ev, hb, hev, hev0, -⟩ := exists_haar_eigenbasis_finite μ hD hU hT
  have hm' : ∀ v, ((matter v).withStatic (R v)).IsFermionSite ((bM v).tensorProduct (bW v))
      ((τ v).rTensor (W v)) ((K.withStatic R).mass v) fun k ↦ w v k.1 :=
    fun v ↦ (hm v).withStatic (bW v) (R v)
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb hm
  have hS' := isUnitary_of_isFermionSite (Λ := Λ) μ hb hm'
  rw [minMaxValue, minMaxValue, rayleighBounds_eq _ μ hD hU hb, rayleighBounds_eq _ μ hD hU hb]
  obtain ⟨c, hc⟩ := exists_mul_le_fermionicHamiltonian (K := K.withStatic R) μ hb hev hev0 hE ha hm'
  refine GaugeSystem.minMaxValueOn_withStatic_le S K hS hS' (fun v ↦ (hm v).isAdjoint_string)
    hτ hX (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun Φ _ ↦ hc Φ) ?_
  · exact mul_le_re_matterEmb Λ (fun _ ↦ gaugeLink D) matter bM (fun _ ↦ b) v (hm v).energy_apply
      (hl v hv)
  · exact re_matterEmb_le_mul Λ (fun _ ↦ gaugeLink D) (fun v ↦ (matter v).withStatic (R v))
      (fun v ↦ (bM v).tensorProduct (bW v)) (fun _ ↦ b) v (hm' v).energy_apply
      fun k ↦ hh v hv k.1
  · obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ)
      (finrank_span_singleton hΨ0)

/-- **The Hamiltonian with static charges has a compact resolvent** on the Hilbert space of the
gauge-invariant states, for every coupling with `a_e > 0`. So the infimum of its spectrum is an
eigenvalue of its closure. -/
theorem exists_isCompactResolvent_withStatic (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, 0 < a e)
    (hm : ∀ v, (matter v).IsFermionSite (bM v) (τ v) (K.mass v) (w v)) (hK : K.IsHermitian)
    (bW : ∀ v, Module.Basis (κW v) ℂ (W v)) (R : ∀ v, G →* Module.End ℂ (W v)) :
    ∃ s Q, IsCompactResolvent (toStateSpace (fun v ↦ (bM v).tensorProduct (bW v)) μ hD
        (system Λ fun v ↦ (matter v).withStatic (R v)).physical)
      (((K.withStatic R).fermionicHamiltonian fun v ↦ (τ v).rTensor (W v)).restrict
        (fermionicHamiltonian_mem_physical (K.withStatic R) fun v ↦
          ((hm v).string.withStatic (R v)).mem_invariants)) s Q := by
  have hs : ∀ v, (τ v).rTensor (W v) ∈ ((matter v).withStatic (R v)).invariants :=
    fun v ↦ ((hm v).string.withStatic (R v)).mem_invariants
  exact exists_isCompactResolvent_fermionicHamiltonian (K := K.withStatic R) μ (hU := hU) hT hE ha
    (fun v ↦ (hm v).withStatic (bW v) (R v)) ⟨hK.exists_plaquette, hK.exists_hop⟩
    (fun _ hx ↦ mem_physical_of_commute_gauge
      (commute_gauge_electric_add_mass (K.withStatic R) hs) hx)
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_couplings (K.withStatic R) hs) hx) _

end General

/-! ### Fermions with a mass on every vertex -/

section Massive

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}

private theorem basisInner_punit :
    basisInner (Pi.basisFun ℂ PUnit) (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  have h : (fun _ ↦ 1 : PUnit → ℂ) = Pi.basisFun ℂ PUnit PUnit.unit := funext fun _ ↦ by
    rw [Pi.basisFun_apply]
    exact (Pi.single_eq_same (M := fun _ ↦ ℂ) _ _).symm
  rw [h, basisInner_basis, ite_eq_left rfl]

private theorem matrixHom_noCharge (g : G) :
    Matter.matrixHom (StaticColour.none.hom D) g (fun _ ↦ 1) = fun _ ↦ 1 :=
  Matrix.one_mulVec (fun _ : PUnit ↦ (1 : ℂ))

/-- **A static charge that is absent, a quark or an antiquark is screened** by the fermions of its
vertex, for a representation with determinant one. -/
def colourScreening [Nonempty n] (hD : ∀ g, (D g).det = 1) (m : ℝ) : ∀ c : StaticColour,
    (massiveMatter D m).Screening (basis n) parity (Pi.basisFun ℂ (c.Index n))
      (Matter.matrixHom (c.hom D))
  | .none => .neutral _ _ _ basisInner_punit matrixHom_noCharge
  | .quark => quarkScreening D hD _
  | .antiquark => antiquarkScreening D hD _

theorem isNeutral_colourScreening_none [Nonempty n] (hD : ∀ g, (D g).det = 1) (m : ℝ) :
    (colourScreening hD m .none).IsNeutral :=
  Matter.Screening.isNeutral_neutral _ _ _ basisInner_punit matrixHom_noCharge

variable {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

omit [Fintype ι] [DecidableEq ι] [Fintype P] [LinearOrder V] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- There are gauge-invariant states: the lowest states of the vertices without flux. -/
theorem physical_massiveMatter_ne_bot [DecidableEq V] (m : V → ℝ) :
    (system Λ fun v ↦ massiveMatter D (m v)).physical ≠ ⊥ :=
  physical_ne_bot_of_charge_apply (fun v ↦ basis n (massiveVacuum n (m v)))
    (fun _ ↦ (basis n).ne_zero _) fun v ↦ massiveMatter_charge_vacuum D (m v)

variable {W : V → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)] {κW : V → Type*}
  [∀ v, Fintype (κW v)] {bW : ∀ v, Module.Basis (κW v) ℂ (W v)}
  {R : ∀ v, G →* Module.End ℂ (W v)}

/-- **Screening by fermions with a mass, on every lattice and for every coupling.** Let the static
charges `R_v` be screened by the fermions of their vertices and be trivial outside of `X`. With `E₀`
and `E` the infima of the spectrum on the gauge-invariant states without and with the charges,

  `E ≤ E₀ + Σ_{v ∈ X} N |m_v| + 4 N Σ_e |ε_e|`,

the last sum over the links with an end in `X`. The bound does not depend on the electric energies
`a_e ≥ 0`, on the couplings `β_p` of the plaquettes, on the positions of the charges and on the
size of the lattice. -/
theorem minMaxValue_massive_withStatic_le (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ)
    (S : ∀ v, (massiveMatter D (m v)).Screening (basis n) parity (bW v) (R v)) {X : Finset V}
    (hX : ∀ v ∉ X, (S v).IsNeutral) :
    minMaxValue (fun v ↦ (basis n).tensorProduct (bW v)) μ
        (((massiveCouplings Λ hT a β plaq m ε).withStatic R).fermionicHamiltonian
          fun _ ↦ parity.rTensor _)
        (system Λ fun v ↦ (massiveMatter D (m v)).withStatic (R v)).physical 0 ≤
      minMaxValue (fun _ ↦ basis n) μ (massiveHamiltonian hT β plaq ε a m)
          (system Λ fun v ↦ massiveMatter D (m v)).physical 0 +
        (∑ v ∈ X, Fintype.card n * |m v| +
          4 * Fintype.card n * ∑ e with Λ.src e ∈ X ∨ Λ.dst e ∈ X, ‖ε e‖) := by
  have h01 : ∀ v (s : Finset n), min 0 (Fintype.card n * m v) ≤ m v * s.card ∧
      m v * s.card ≤ max 0 (Fintype.card n * m v) := fun v s ↦ by
    have h1 : (s.card : ℝ) ≤ Fintype.card n := by exact_mod_cast s.card_le_univ
    have h2 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    rcases le_total 0 (m v) with h | h
    · exact ⟨(min_le_left _ _).trans (by positivity), le_max_of_le_right (by nlinarith)⟩
    · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩
  have h := minMaxValue_withStatic_le (K := massiveCouplings Λ hT a β plaq m ε) (X := X) μ S hD hU
    hT (fun _ ↦ rfl) ha (fun v ↦ isFermionSite_massiveMatter D (m v))
    (fun v ↦ (basis n).ext fun s ↦ by
      have h1 := (isFermionSite_massiveMatter D (m v)).energy_apply s
      have h2 : (parity : Module.End ℂ (Fock n)) (basis n s) = _ := involute_basis s
      change parity ((((m v : ℝ) : ℂ) • oneBody 1) (basis n s)) =
        (((m v : ℝ) : ℂ) • oneBody 1) (parity (basis n s))
      rw [h1, h2, map_smul, map_smul, h1, h2, smul_comm]) hX
    (l := fun v ↦ min 0 (Fintype.card n * m v)) (h := fun v ↦ max 0 (Fintype.card n * m v))
    (fun v _ s ↦ (h01 v s).1) (fun v _ s ↦ (h01 v s).2)
    (physical_massiveMatter_ne_bot m)
  refine h.trans (le_of_eq ?_)
  congr 2
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [max_sub_min_eq_abs, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_filter]
    have h1 : ∀ e, (if Λ.dst e ∈ X ∨ Λ.src e ∈ X then ‖star (ε e)‖ else 0) =
        if Λ.src e ∈ X ∨ Λ.dst e ∈ X then ‖ε e‖ else 0 := fun e ↦ by
      rw [norm_star]
      exact if_congr or_comm rfl rfl
    change 2 * (Fintype.card n : ℝ) * (∑ e, (if Λ.src e ∈ X ∨ Λ.dst e ∈ X then ‖ε e‖ else 0) +
      ∑ e, if Λ.dst e ∈ X ∨ Λ.src e ∈ X then ‖star (ε e)‖ else 0) = _
    rw [Finset.sum_congr rfl fun e _ ↦ h1 e]
    ring

/-- **The lowest energy in the presence of static quarks and antiquarks**: the infimum of the
spectrum of the Hamiltonian of fermions with the masses `m` on the gauge-invariant states with the
static charge `c v` at every vertex `v`. -/
def staticEnergy (hT : IsColourBasis T) (a : E → ℝ) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) (c : V → StaticColour) : ℝ :=
  minMaxValue (fun v ↦ (basis n).tensorProduct (Pi.basisFun ℂ ((c v).Index n))) μ
    (((massiveCouplings Λ hT a β plaq m ε).withStatic fun v ↦
      Matter.matrixHom ((c v).hom D)).fermionicHamiltonian fun _ ↦ parity.rTensor _)
    (system Λ fun v ↦ (massiveMatter D (m v)).withStatic (Matter.matrixHom ((c v).hom D))).physical
    0

/-- **The energy of static quarks and antiquarks is bounded, whatever their distances**, if the
representation of the fermions has determinant one: the case of
`LGT.YangMills.minMaxValue_massive_withStatic_le` for any arrangement `c` of quarks and
antiquarks. -/
theorem staticEnergy_le [Nonempty n] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hdet : ∀ g, (D g).det = 1) (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (β : P → ℂ)
    (plaq : P → Σ x : V, Λ.Path x x) (m : V → ℝ) (ε : E → ℂ) (c : V → StaticColour)
    {X : Finset V} (hX : ∀ v ∉ X, c v = .none) :
    staticEnergy μ hT a β plaq m ε c ≤
      minMaxValue (fun _ ↦ basis n) μ (massiveHamiltonian hT β plaq ε a m)
          (system Λ fun v ↦ massiveMatter D (m v)).physical 0 +
        (∑ v ∈ X, Fintype.card n * |m v| +
          4 * Fintype.card n * ∑ e with Λ.src e ∈ X ∨ Λ.dst e ∈ X, ‖ε e‖) :=
  minMaxValue_massive_withStatic_le μ hD hU hT ha β plaq m ε
    (fun v ↦ colourScreening hdet (m v) (c v)) fun v hv ↦ by
      rw [hX v hv]
      exact isNeutral_colourScreening_none hdet (m v)

end Massive

/-! ### The hypercubic torus -/

section Hypercubic

variable {L d : ℕ} [NeZero L] [LinearOrder (Fin d → ZMod L)] {n : Type*} [Fintype n]
  [LinearOrder n] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [LinearOrder (Fin d → ZMod L)] in
/-- The hopping amplitudes at the vertices of `X` add up to at most `2 d t |X|`. -/
theorem sum_norm_incident_hypercubicTorus_le [DecidableEq (Fin d → ZMod L)]
    {ε : (Fin d → ZMod L) × Fin d → ℂ} {t : ℝ} (hε : ∀ e, ‖ε e‖ ≤ t)
    (X : Finset (Fin d → ZMod L)) :
    ∑ e with (hypercubicTorus L d).src e ∈ X ∨ (hypercubicTorus L d).dst e ∈ X, ‖ε e‖ ≤
      X.card * (2 * d * t) := by
  classical
  have hsub : ({e | (hypercubicTorus L d).src e ∈ X ∨ (hypercubicTorus L d).dst e ∈ X} :
      Finset ((Fin d → ZMod L) × Fin d)) ⊆
        X.biUnion fun x ↦ {e | x = (hypercubicTorus L d).src e ∨ x = (hypercubicTorus L d).dst e} :=
    fun e he ↦ by
      rcases (Finset.mem_filter.1 he).2 with h | h
      · exact Finset.mem_biUnion.2 ⟨_, h, by simp⟩
      · exact Finset.mem_biUnion.2 ⟨_, h, by simp⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul X _ (2 * d)
    fun x _ ↦ by convert card_filter_incident_hypercubicTorus_le x)
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [Finset.sum_eq_zero fun e _ ↦ e.2.elim0]
    simp
  · have ht : 0 ≤ t := (norm_nonneg _).trans (hε (0, ⟨0, hd⟩))
    refine (Finset.sum_le_card_nsmul _ _ t fun e _ ↦ hε e).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ht
    exact_mod_cast hcard

/-- **Static quarks and antiquarks on the hypercubic torus**, for a compact gauge group and a
continuous unitary representation of dimension `N` and determinant one: with masses `|m_x| ≤ m₀` and
hopping amplitudes `|ε_e| ≤ t`, any arrangement `c` of quarks and antiquarks at the vertices of `X`
has an energy of at most `E₀ + |X| N (m₀ + 8 d t)`. -/
theorem staticEnergy_hypercubicTorus_le [Nonempty n] {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    {D : G →* Matrix n n ℂ} (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hdet : ∀ g, (D g).det = 1) {T : ι → lieAlgebra D} (hT : IsColourBasis T) {g2 m₀ t : ℝ}
    (hg : 0 ≤ g2) {m : (Fin d → ZMod L) → ℝ} (hm : ∀ x, |m x| ≤ m₀)
    {ε : (Fin d → ZMod L) × Fin d → ℂ} (hε : ∀ e, ‖ε e‖ ≤ t) (c : (Fin d → ZMod L) → StaticColour)
    {X : Finset (Fin d → ZMod L)} (hX : ∀ x ∉ X, c x = .none) :
    staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ g2 / 2)
        (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ)) (hypercubicSquares L d) m ε c ≤
      minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ))
            (hypercubicSquares L d) ε (fun _ ↦ g2 / 2) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter D (m x)).physical 0 +
        X.card * (Fintype.card n * (m₀ + 8 * d * t)) := by
  refine (staticEnergy_le (Λ := hypercubicTorus L d) μ hD hU hdet hT (fun _ ↦ by positivity) _
    (hypercubicSquares L d) m ε c hX).trans (add_le_add_right ?_ _)
  have h1 : ∑ v ∈ X, Fintype.card n * |m v| ≤ X.card * (Fintype.card n * m₀) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v _ ↦
      mul_le_mul_of_nonneg_left (hm v) (Nat.cast_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (sum_norm_incident_hypercubicTorus_le hε X)
    (by positivity : (0 : ℝ) ≤ 4 * Fintype.card n)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- **The static potential of `SU(N)` with dynamical fermions is bounded**: screening. On the
hypercubic torus of any dimension `d` and side `L`, let `E₀` be the lowest energy of the
Kogut–Susskind Hamiltonian with fermions in the defining representation,

  `(g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (Tr U_p + h.c.) + Σ_x m_x ψ†_x ψ_x
    + Σ_e (ε_e ψ†_x U_e ψ_y + h.c.)`, `|m_x| ≤ m₀`, `|ε_e| ≤ t`,

on the gauge-invariant states, and `E(x, y)` the lowest energy in the presence of a static quark at
`x` and a static antiquark at `y`. Then

  `E(x, y) ≤ E₀ + 2 N (m₀ + 8 d t)`

for all `x` and `y`, every `L` and every `g²`. For `SU(3)` in three dimensions the bound is
`6 m₀ + 144 t`.

Without the fermions the energy of the pair at strong coupling is at least `E₀ + δ R` at a distance
`R`, with `δ ≥ (4/5) (g²/2) C_F` (`LGT.YangMills.strongCoupling_hypercubicTorus`). The two
statements are about different Hamiltonians and do not contradict each other. -/
theorem staticEnergy_specialUnitary_pair_le [Nonempty n]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {g2 m₀ t : ℝ} (hg : 0 ≤ g2) {m : (Fin d → ZMod L) → ℝ}
    (hm : ∀ x, |m x| ≤ m₀) {ε : (Fin d → ZMod L) × Fin d → ℂ} (hε : ∀ e, ‖ε e‖ ≤ t)
    (x y : Fin d → ZMod L) :
    staticEnergy (Λ := hypercubicTorus L d) μ hT (fun _ ↦ g2 / 2)
        (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ)) (hypercubicSquares L d) m ε (pairColour x y) ≤
      minMaxValue (fun _ ↦ basis n) μ
          (massiveHamiltonian (Λ := hypercubicTorus L d) hT (fun _ ↦ -((1 / (2 * g2) : ℝ) : ℂ))
            (hypercubicSquares L d) ε (fun _ ↦ g2 / 2) m)
          (system (hypercubicTorus L d) fun x ↦ massiveMatter (specialUnitaryHom n) (m x)).physical
            0 +
        2 * (Fintype.card n * (m₀ + 8 * d * t)) := by
  refine (staticEnergy_hypercubicTorus_le μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2) hT hg
    hm hε (pairColour x y) (X := {x, y}) fun v hv ↦ ?_).trans (add_le_add_right ?_ _)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact pairColour_of_ne hv.1 hv.2
  · have h1 : (({x, y} : Finset (Fin d → ZMod L)).card : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    have h2 : 0 ≤ m₀ := (abs_nonneg _).trans (hm x)
    have h3 : 0 ≤ d * t := by
      rcases d.eq_zero_or_pos with rfl | hd
      · simp
      · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hε (0, ⟨0, hd⟩)))
    refine mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg _) ?_)
    linarith

end Hypercubic

end YangMills

end LGT

end
