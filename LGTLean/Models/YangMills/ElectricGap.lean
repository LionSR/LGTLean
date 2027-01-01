/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Girth
import LGTLean.Models.YangMills.ExcitedLinks
import LGTLean.Realization.LinkGap

/-!
# The gap of the electric energy of a pure lattice gauge theory

The strong-coupling Hamiltonian of a pure gauge theory is the electric energy
`H_E = (g²/2) Σ_e E_e²`. Let `D` be a continuous unitary representation of a compact group `G` with
the link gap `c` (`LGT.RepFunctions.HasLinkGap`): every eigenfunction of the electric energy `E²` of
a link is constant or has an eigenvalue at least `c`. On the untruncated link space of all
representative functions, for `g² > 0` and on any finite lattice:

* the state without flux is the unique state without energy (`LGT.YangMills.electric_eq_zero_iff`);
* every other energy of a gauge-invariant state is at least `(g²/2) c` times the length of a
  shortest cycle of the lattice (`LGT.YangMills.electricGap_girth`);
* if `c` is also the Casimir number `Σ_a T_a T_a = c` of `D`, the Wilson loop of a shortest cycle on
  the vacuum attains this bound (`LGT.YangMills.isLeast_electricGap_girth`), so that the gap is
  `4 (g²/2) c`, the energy of a plaquette, on the square and hypercubic tori with `L ≥ 4` and on the
  open hypercubic lattice, uniformly in the volume
  (`LGT.YangMills.isLeast_electricGap_hypercubicTorus`,
  `LGT.YangMills.isLeast_electricGap_hypercubicOpen`);
* `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) c girth(Λ) (‖Ψ‖² - |⟨Ω, Ψ⟩|²)` for all gauge-invariant `Ψ`
  (`LGT.YangMills.girth_mul_le_latticeInner_electric_of_hasLinkGap`).

Every compact connected group has a link gap (`LGT.RepFunctions.exists_hasLinkGap`). For `SU(N)`,
`c = (N² - 1)/(2N)` (`LGTLean/Models/YangMills/StrongCouplingGap.lean`), and for `U(N)`, `c = N/2`
(`LGTLean/Models/YangMills/UnitaryStrongCoupling.lean`). The bound on the number of excited links
comes from the Gauss law alone.

**Scope restriction (finite lattice, electric Hamiltonian alone):** the source works on the infinite
lattice `ℤ^d`, and the gap is that of `H_E`, the limit `g² → ∞` at a fixed lattice spacing; it is
not a statement about the continuum limit. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1137; Kogut and Susskind,
Phys. Rev. D 11 (1975) 395.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ManyBody

/-- **A gap above a normalized vector in the kernel, as an inequality of quadratic forms**: if the
operator `H` is diagonal in an orthonormal basis, `H Ω = 0`, and the component of `Ψ` orthogonal to
`Ω` involves only basis vectors with eigenvalue at least `δ`, then
`⟨Ψ, H Ψ⟩ ≥ δ (‖Ψ‖² - |⟨Ω, Ψ⟩|²)`. -/
theorem mul_sub_le_basisInner {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) {H : Module.End ℂ M} {ev : κ → ℝ}
    (hH : ∀ p, H (B p) = (ev p : ℂ) • B p) {Ω Ψ : M} (hΩ : basisInner B Ω Ω = 1) (hHΩ : H Ω = 0)
    {δ : ℝ} (h : ∀ p, B.repr (Ψ - basisInner B Ω Ψ • Ω) p ≠ 0 → δ ≤ ev p) :
    δ * ((basisInner B Ψ Ψ).re - ‖basisInner B Ω Ψ‖ ^ 2) ≤ (basisInner B Ψ (H Ψ)).re := by
  set z := basisInner B Ω Ψ with hz
  set Φ := Ψ - z • Ω with hΦ
  have hΩΦ : basisInner B Ω Φ = 0 := by
    rw [hΦ, map_sub, map_smul, hΩ, smul_eq_mul, mul_one, ← hz, sub_self]
  have hΦΩ : basisInner B Φ Ω = 0 := by rw [← star_basisInner, hΩΦ, star_zero]
  have hΨΦ : Ψ = Φ + z • Ω := by rw [hΦ, sub_add_cancel]
  have hsym : ∀ u, basisInner B Ω (H u) = 0 := fun u ↦ by
    have h1 : (basisInner B Ω).comp H = 0 := B.ext fun p ↦ by
      rw [LinearMap.comp_apply, hH, map_smul, LinearMap.zero_apply, ← star_basisInner,
        basisInner_basis_left]
      have h2 := repr_apply_of_eigenbasis B hH Ω p
      rw [hHΩ, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h2
      rcases h2 with h2 | h2
      · rw [h2, zero_smul]
      · rw [h2, star_zero, smul_zero]
    exact LinearMap.congr_fun h1 u
  have hform : basisInner B Ψ (H Ψ) = basisInner B Φ (H Φ) := by
    have h1 : H Ψ = H Φ := by rw [hΦ, map_sub, map_smul, hHΩ, smul_zero, sub_zero]
    rw [h1]
    conv_lhs => rw [hΨΦ]
    rw [map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hsym, smul_zero, add_zero]
  have hnorm : (basisInner B Ψ Ψ).re - ‖z‖ ^ 2 = (basisInner B Φ Φ).re := by
    have h2 : basisInner B Ψ Ψ = basisInner B Φ Φ + ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hΨΦ]
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smulₛₗ,
        map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hΩ, hΩΦ, hΦΩ]
      push_cast
      rw [← Complex.conj_mul']
      simp only [smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rw [mul_comm z]
    rw [h2, Complex.add_re, Complex.ofReal_re, add_sub_cancel_right]
  rw [hnorm, hform, basisInner_apply_of_eigenbasis B hH, basisInner_self_eq_sum,
    Complex.ofReal_re, Complex.ofReal_re, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦
    mul_le_mul_of_nonneg_right (h p (Finsupp.mem_support_iff.1 hp)) (by positivity)

end ManyBody

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Gauge-invariant states of the pure theory -/

section Pure

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

variable (V E D) in
/-- **The strong-coupling vacuum** `|Ω⟩` of the pure theory: the constant function on every link.
Source: arXiv:1503.02312v2, lines 1095–1104. -/
def pureVacuum : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  vacuum E D fun _ ↦ 1

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The vacuum does not vanish. -/
theorem pureVacuum_ne_zero [Finite V] [Finite E] : pureVacuum D V E ≠ 0 := fun h ↦ by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have h1 := congrArg (evalConfig (fun _ ↦ LinearMap.id) fun _ ↦ (1 : G)) h
  rw [pureVacuum, evalConfig_vacuum, map_zero] at h1
  simp at h1

/-- **The vacuum is gauge invariant.** -/
theorem pureVacuum_mem_physical : pureVacuum D V E ∈ (system Λ (noMatter V D)).physical := by
  refine ((system Λ (noMatter V D)).mem_physical_iff _).2 fun g ↦ ?_
  refine (GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) (noMatter V D) g _ _).trans ?_
  unfold pureVacuum vacuum
  congr 2

/-- **A Wilson loop maps gauge-invariant states to gauge-invariant states.** -/
theorem wilsonLoop_mem_physical {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {x : V} (p : Λ.Path x x)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ (system Λ matter).physical) :
    (system Λ matter).wilsonLoop p Ψ ∈ (system Λ matter).physical := by
  rw [GaugeSystem.mem_physical_iff] at hΨ ⊢
  intro g
  have h := (system Λ matter).conj_gauge_wilsonLoop g p
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h
  have h' := LinearMap.congr_fun h Ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨ] at h'
  exact h'

end Pure

/-! ### The energies of a gauge group with a link gap -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) {ι : Type*}
  [Fintype ι] {T : ι → lieAlgebra D} {c : ℝ}

/-- The electric energy of a product basis state is at least `c` for every excited link. -/
theorem mul_card_excitedLinks_le {E : Type*} [Fintype E] {κ : Type*} {ev : κ → ℝ} (hc : 0 ≤ c)
    (hgap : ∀ k, ev k = 0 ∨ c ≤ ev k) (y : E → κ) :
    c * (excitedLinks E ev y).card ≤ ∑ e, ev (y e) := by
  have h0 : ∀ k, 0 ≤ ev k := fun k ↦ (hgap k).elim (fun h ↦ h.ge) hc.trans
  calc _ = ∑ e ∈ excitedLinks E ev y, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ excitedLinks E ev y, ev (y e) :=
        Finset.sum_le_sum fun e he ↦ (hgap _).resolve_left (mem_excitedLinks.1 he)
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun e ↦ h0 _

/-- An eigenvalue of the electric Hamiltonian is the energy of a product basis state that occurs in
the eigenvector. -/
theorem exists_eigenvalue_eq [Finite V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {g2 : ℝ}
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ matter).electric (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ p, (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0 ∧
      lam = ((g2 / 2 * ∑ e, ev (p.2 e) : ℝ) : ℂ) := by
  obtain ⟨p, hp⟩ : ∃ p, (productBasis bM fun _ : E ↦ b).repr Ψ p ≠ 0 := by
    by_contra! h0
    exact hne ((productBasis bM fun _ : E ↦ b).repr.injective
      (by rw [map_zero]; exact Finsupp.ext h0))
  refine ⟨p, hp, ?_⟩
  have h1 := repr_apply_of_eigenbasis _ (electric_productBasis bM Λ matter hev g2) Ψ p
  rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ hp h1

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A product basis state without excited links is a multiple of the vacuum. -/
theorem exists_productBasis_eq_smul_pureVacuum [Finite V] [Finite E] {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ _ c) {p : (V → Unit) × (E → κ)}
    (hp : ∀ e, ev (p.2 e) = 0) :
    ∃ a : ℂ, productBasis (noMatterBasis V) (fun _ : E ↦ b) p =
      a • pureVacuum D V E := by
  have := Fintype.ofFinite E
  choose c hc using fun e ↦ hev0 _ (hp e)
  have h3 : (fun e ↦ b (p.2 e)) = fun e ↦ c e • (1 : Space D) := by
    funext e
    rw [hc, Algebra.algebraMap_eq_smul_one]
  have h4 : (fun v ↦ noMatterBasis V v (p.1 v)) = fun _ ↦ 1 := by
    funext v
    simp [noMatterBasis]
  refine ⟨∏ e, c e, ?_⟩
  rw [productBasis_apply, h3, h4, MultilinearMap.map_smul_univ]
  simp only [RingHom.id_apply]
  rw [TensorProduct.tmul_smul]
  rfl

section Compact

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

omit [Fintype E] in
include hD hU in
/-- **The spectral decomposition of a link with a gap**, without reference to a measure. -/
theorem exists_spectral_basis_of_hasLinkGap (hT : IsColourBasis T) (hc : HasLinkGap T c) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧
      (∀ k, ev k = 0 → ∃ r, b k = algebraMap ℂ _ r) ∧ ∀ k, ev k = 0 ∨ c ≤ ev k := by
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨κ, b, ev, -, hev, hev0, hgap⟩ :=
    hc.exists_eigenbasis (Measure.haarMeasure ⊤) hD hU hT
  exact ⟨κ, b, ev, hev, fun k ↦ (hev0 k).1, hgap⟩

include hD hU in
/-- A gauge-invariant state of the pure theory involves only product basis states without excited
links or with at least as many as a shortest cycle has. -/
theorem excitedLinks_eq_empty_or_girth_le_of_physical [Fintype V] (hT : IsColourBasis T) {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hev0 : ∀ k, ev k = 0 → ∃ c, b k = algebraMap ℂ _ c)
    {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ (noMatter V D)).physical)
    {p : (V → Unit) × (E → κ)}
    (hp : (productBasis (noMatterBasis V) fun _ : E ↦ b).repr Ψ p ≠ 0) :
    excitedLinks E ev p.2 = ∅ ∨ Λ.girth ≤ (excitedLinks E ev p.2).card := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  rw [casimir_eq_casimir hT' hT] at hev
  exact excitedLinks_eq_empty_or_girth_le_of_gauss Λ (noMatter V D) (noMatterBasis V) hT' hev hev0
    (fun v a ↦ gauss_noMatter_eq_zero_of_mem_physical Λ
      (exists_isOneParameter hD hU (T' a).property (hTh a)) hΨ v) hp

include hD hU in
/-- **The excited energies of the pure theory at strong coupling**, for a compact gauge group with
the link gap `c`: every eigenvalue of `H_E` with a gauge-invariant eigenvector is real, and is zero
or at least `(g²/2) c` times the length of a shortest cycle of the lattice.
Source: arXiv:1503.02312v2, lines 1095–1137. -/
theorem electricGap_girth [Fintype V] (hT : IsColourBasis T) (hc : HasLinkGap T c) {g2 : ℝ}
    (hg : 0 ≤ g2)
    {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ (noMatter V D)).physical) (hne : Ψ ≠ 0) {lam : ℂ}
    (h : (system Λ (noMatter V D)).electric
      (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = lam • Ψ) :
    ∃ t : ℝ, lam = t ∧ (t = 0 ∨ g2 / 2 * c * Λ.girth ≤ t) := by
  obtain ⟨κ, b, ev, hev, hev0, hgap⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
  obtain ⟨p, hp, rfl⟩ := exists_eigenvalue_eq Λ (noMatter V D)
    (noMatterBasis V) hev hne h
  refine ⟨_, rfl, ?_⟩
  rcases excitedLinks_eq_empty_or_girth_le_of_physical Λ hD hU hT hev hev0 hΨ hp with h0 | h0
  · refine Or.inl ?_
    rw [Finset.sum_eq_zero fun e _ ↦ ?_, mul_zero]
    by_contra h1
    simpa [h0] using mem_excitedLinks.2 h1
  · refine Or.inr ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_card_excitedLinks_le hc.pos.le hgap p.2))
      (by linarith)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h0) hc.pos.le

include hD hU in
/-- **The vacuum is the unique state without electric energy**, for `g² > 0`, among all states of
the pure theory. Source: arXiv:1503.02312v2, lines 1095–1104. -/
theorem electric_eq_zero_iff [Finite V] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) {g2 : ℝ} (hg : 0 < g2) {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    (system Λ (noMatter V D)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = 0 ↔
      ∃ a : ℂ, Ψ = a • pureVacuum D V E := by
  constructor
  · intro h
    obtain ⟨κ, b, ev, hev, hev0, hgap⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
    have h0 : ∀ k, 0 ≤ ev k := fun k ↦
      (hgap k).elim (fun h ↦ h.ge) hc.pos.le.trans
    set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
    have h1 : ∀ p, B.repr Ψ p ≠ 0 → ∀ e, ev (p.2 e) = 0 := fun p hp e ↦ by
      have h2 := repr_apply_of_eigenbasis _
        (electric_productBasis (noMatterBasis V) Λ (noMatter V D) hev g2) Ψ p
      rw [h, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h2
      have h3 : g2 / 2 * ∑ e, ev (p.2 e) = 0 := by exact_mod_cast h2.resolve_right hp
      have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ h0 _).1 h4 e (Finset.mem_univ e)
    have h2 : ∀ p, B.repr Ψ p ≠ 0 → B p ∈ Submodule.span ℂ {pureVacuum _ V E} := fun p hp ↦ by
      obtain ⟨a, ha⟩ := exists_productBasis_eq_smul_pureVacuum hev0 (h1 p hp)
      rw [hB, ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have h3 : Ψ ∈ Submodule.span ℂ {pureVacuum D V E} := by
      rw [← B.linearCombination_repr Ψ, Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun p hp ↦
        Submodule.smul_mem _ _ (h2 p (Finsupp.mem_support_iff.1 hp))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    rw [map_smul, pureVacuum, electric_vacuum, smul_zero]

include hD hU in
/-- **The gap of pure lattice gauge theory at strong coupling**, on any finite lattice with a cycle,
for a compact gauge group whose link gap `c` is the Casimir number `Σ_a T_a T_a = c` of the defining
representation: the least nonzero eigenvalue of `H_E` on the gauge-invariant states is `(g²/2) c`
times the length of a shortest cycle, and it is attained by the Wilson loop of such a cycle on the
vacuum. Source: arXiv:1503.02312v2, lines 1095–1137. -/
theorem isLeast_electricGap_girth [Fintype V] [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) {g2 : ℝ}
    (hg : 0 < g2) {x : V} (p : Λ.Path x x) (h0 : 0 < p.length) (hp : p.links.card = p.length)
    (hgirth : p.length = Λ.girth) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (system Λ (noMatter V D)).physical, Ψ ≠ 0 ∧
        (system Λ (noMatter V D)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (g2 / 2 * c * Λ.girth) := by
  constructor
  · have hc0 := hc.pos
    have h0' : (0 : ℝ) < p.length := by exact_mod_cast h0
    rw [← hgirth]
    refine ⟨by positivity, _, wilsonLoop_mem_physical Λ _ p (pureVacuum_mem_physical Λ),
      wilsonLoop_vacuum_ne_zero Λ (noMatter V D) p fun _ ↦ one_ne_zero, ?_⟩
    rw [pureVacuum, electric_wilsonLoop_vacuum Λ (noMatter V D)
      hC _ p hp]
    simp
  · rintro t ⟨ht, Ψ, hΨ, hne, h⟩
    obtain ⟨t', ht', h'⟩ := electricGap_girth Λ hD hU hT hc hg.le hΨ hne h
    rw [Complex.ofReal_inj] at ht'
    subst ht'
    exact h'.resolve_left ht

include hD hU in
/-- The gap on a lattice whose shortest cycles have four links. -/
theorem isLeast_electricGap_of_girth_eq_four [Fintype V] [Nonempty n]
    (hT : IsColourBasis T) (hc : HasLinkGap T c) (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1)
    {g2 : ℝ} (hg : 0 < g2) (h4 : Λ.girth = 4) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ Ψ ∈ (system Λ (noMatter V D)).physical, Ψ ≠ 0 ∧
        (system Λ (noMatter V D)).electric
          (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * c)) := by
  obtain ⟨x, p, h0, hp, hgirth⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf
    (show 0 < Λ.girth by omega))
  have h := isLeast_electricGap_girth Λ hD hU hT hc hC hg p h0 hp hgirth
  rwa [h4, Nat.cast_ofNat, mul_comm] at h

include hD hU in
/-- **The gap on the square torus** with `L ≥ 4` is the energy `4 (g²/2) c` of a
plaquette. -/
theorem isLeast_electricGap_squareTorus [Nonempty n] (hT : IsColourBasis T) (hc : HasLinkGap T c)
    (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) {L : ℕ}
    [NeZero L] (hL : 4 ≤ L) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (squareTorus L) (noMatter _ D)).physical, Ψ ≠ 0 ∧
          (system (squareTorus L) (noMatter _ D)).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * c)) :=
  isLeast_electricGap_of_girth_eq_four _ hD hU hT hc hC hg (girth_squareTorus hL)

include hD hU in
/-- **The gap on the hypercubic torus** of any dimension `d ≥ 2` with `L ≥ 4` is the energy
`4 (g²/2) c` of a plaquette, uniformly in the volume. -/
theorem isLeast_electricGap_hypercubicTorus [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) {L d : ℕ} [NeZero L]
    (hL : 4 ≤ L) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicTorus L d) (noMatter _ D)).physical, Ψ ≠ 0 ∧
          (system (hypercubicTorus L d) (noMatter _ D)).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * c)) :=
  isLeast_electricGap_of_girth_eq_four _ hD hU hT hc hC hg (girth_hypercubicTorus hL hd)

include hD hU in
/-- **The gap on the open hypercubic lattice** of any dimension `d ≥ 2` with `L ≥ 2` is the energy
`4 (g²/2) c` of a plaquette, uniformly in the volume. -/
theorem isLeast_electricGap_hypercubicOpen [Nonempty n] (hT : IsColourBasis T)
    (hc : HasLinkGap T c) (hC : ∑ a, (T a).val * (T a).val = (c : ℂ) • 1) {L d : ℕ} (hL : 2 ≤ L)
    (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {t : ℝ | t ≠ 0 ∧
        ∃ Ψ ∈ (system (hypercubicOpen L d) (noMatter _ D)).physical, Ψ ≠ 0 ∧
          (system (hypercubicOpen L d) (noMatter _ D)).electric
            (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ = (t : ℂ) • Ψ}
      (4 * (g2 / 2 * c)) :=
  isLeast_electricGap_of_girth_eq_four _ hD hU hT hc hC hg (girth_hypercubicOpen hL hd)

end Compact

/-! ### The gap as an inequality of quadratic forms -/

section Form

variable [Fintype V] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [DecidableEq E] in
/-- The vacuum is normalized. -/
theorem latticeInner_pureVacuum_self :
    latticeInner (noMatterBasis V) μ (pureVacuum D V E)
      (pureVacuum D V E) = 1 := by
  rw [latticeInner_noMatter]
  simp [pureVacuum, evalConfig_vacuum]

omit [DecidableEq E] in
/-- **Bessel's inequality for the vacuum**: `|⟨Ω, Ψ⟩|² ≤ ⟨Ψ, Ψ⟩`. -/
theorem norm_sq_latticeInner_pureVacuum_le [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖latticeInner (noMatterBasis V) μ (pureVacuum D V E) Ψ‖ ^ 2 ≤
      (latticeInner (noMatterBasis V) μ Ψ Ψ).re := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  have hI := latticeInner_eq_basisInner (E := E) (noMatterBasis V) μ hD hU hb
  have hΩ := latticeInner_pureVacuum_self (V := V) (E := E) (D := D) μ
  rw [hI] at hΩ ⊢
  rw [hI]
  have h := mul_sub_le_basisInner (productBasis (noMatterBasis V) fun _ : E ↦ b) (H := 0)
    (ev := fun _ ↦ 0) (by simp) hΩ rfl (Ψ := Ψ) (δ := -1) (by simp)
  simp only [LinearMap.zero_apply, map_zero, Complex.zero_re] at h
  linarith

/-- **The gap at strong coupling as an inequality of quadratic forms**, in the inner product of
`L²(G^E)` with the normalized Haar measure: for every gauge-invariant state `Ψ` of the pure
theory `⟨Ψ, H_E Ψ⟩ ≥ (g²/2) c girth(Λ) (‖Ψ‖² - |⟨Ω, Ψ⟩|²)`. -/
theorem girth_mul_le_latticeInner_electric_of_hasLinkGap [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [BorelSpace G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    [DecidableEq ι] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (hT : IsColourBasis T)
    (hc : HasLinkGap T c) {g2 : ℝ} (hg : 0 ≤ g2)
    {Ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ (noMatter V D)).physical) :
    g2 / 2 * c * Λ.girth *
        ((latticeInner (noMatterBasis V) μ Ψ Ψ).re -
          ‖latticeInner (noMatterBasis V) μ (pureVacuum D V E) Ψ‖ ^ 2) ≤
      (latticeInner (noMatterBasis V) μ Ψ ((system Λ (noMatter V D)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) Ψ)).re := by
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := hc.exists_eigenbasis μ hD hU hT
  set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
  have hI : ∀ ψ φ, latticeInner (noMatterBasis V) μ ψ φ = basisInner B ψ φ :=
    latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb
  set Ω := pureVacuum D V E with hΩ
  have hΩ1 : basisInner B Ω Ω = 1 := by rw [← hI, latticeInner_pureVacuum_self]
  rw [hI, hI, hI]
  refine mul_sub_le_basisInner B
    (electric_productBasis (noMatterBasis V) Λ (noMatter V D) hev g2) hΩ1
    (electric_vacuum Λ _ _ _) fun p hp ↦ ?_
  have hphys : Ψ - basisInner B Ω Ψ • Ω ∈
      (system Λ (noMatter V D)).physical :=
    sub_mem hΨ (Submodule.smul_mem _ _ (pureVacuum_mem_physical Λ))
  rcases excitedLinks_eq_empty_or_girth_le_of_physical Λ hD hU hT hev
    (fun k ↦ (hev0 k).1) hphys hp with h | h
  · refine absurd ?_ hp
    obtain ⟨a, ha⟩ := exists_productBasis_eq_smul_pureVacuum (V := V) (fun k ↦ (hev0 k).1)
      (p := p) fun e ↦ by
        by_contra h1
        simpa [h] using mem_excitedLinks.2 h1
    rw [← hB, ← hΩ] at ha
    rw [← basisInner_basis_left, ha, map_smulₛₗ, LinearMap.smul_apply, map_sub, map_smul, hΩ1,
      smul_eq_mul (_ : ℂ) (1 : ℂ), mul_one, sub_self, smul_zero]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_card_excitedLinks_le hc.pos.le hgap p.2))
      (by linarith)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hc.pos.le

end Form

end YangMills

end LGT

end
