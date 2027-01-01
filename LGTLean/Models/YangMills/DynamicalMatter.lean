/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSpectrum
import LGTLean.Models.YangMills.MassGapSpectrum
import LGTLean.Models.YangMills.PhysicalProjection
import LGTLean.Reduction.ProductVacuum.DynamicalMatter

/-!
# The mass gap at strong coupling with dynamical fermions

Let `G` be a compact group with a continuous unitary matrix representation `D` of dimension `n`
whose electric energy `E²` has a gap `c` (`LGT.RepFunctions.HasLinkGap`), and let

  `H = Σ_e a_e E_e² + Σ_v B_v + Σ_p β_p Tr U_p + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}`

be a Kogut–Susskind Hamiltonian on a finite lattice, with every loop and every path of a hopping
term listed together with its reverse and the complex conjugate coupling. The on-site energy `B_v`
of the fermions has a gauge-invariant lowest state with a gap; this state may be filled, as with a
staggered mass (`LGT.Matter.IsGappedSite`). Let `Δ ≤ a_e c` be at most the gap of every vertex, let
`n |β_p| ≤ v` and `n |t_h| ≤ v`, let every loop and hopping term involve at most `k` links and
vertices, and let at most `d` of them involve a given link or vertex. If

  `2 e 2^{k/2} v d (k + 1) ≤ Δ`

(`LGT.YangMills.IsWeaklyCoupled`), the self-adjoint Hamiltonian on `L²(G^E)` has a unique ground
state, the ground state is gauge invariant, and the gap above it is at least
`δ = Δ - 2 e 2^{k/2} v d > 0`, both on all states and on the gauge-invariant ones
(`LGT.YangMills.IsWeaklyCoupled.hasGappedVacuum`). The links are not truncated, and neither the
condition nor `δ` depends on the size of the lattice.

*Basis of the vertices.* The proof expands around the state in which every link is constant and
every vertex is in its vacuum `o_v`. The excitations and their parities are relative to this state;
at a vertex that is filled in the vacuum they are holes.

*Scope.* The lattice is finite and its spacing is fixed. The condition fails in the continuum limit,
in which `a_e → 0` and `β_p → ∞`. Nothing is claimed about the continuum theory.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace LGT

/-! ### A vertex with a gap -/

/-- **A site with a gap `Δ`**: canonical fermions whose string and on-site energy `A` are diagonal
in the orthonormal basis `b`, with the eigenvalues `t` and `w`. The state `o`, the vacuum of the
site, is gauge invariant and has the lowest energy, and the other states have energies at
least `Δ` higher. The vacuum of the site may be a filled state; the excitations are then holes. -/
structure Matter.IsGappedSite {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (m : Matter D (Module.End ℂ M)) {κ : Type*} (b : Module.Basis κ ℂ M) (τ A : Module.End ℂ M)
    (o : κ) (t : κ → ℂ) (w : κ → ℝ) (Δ : ℝ) : Prop extends m.IsFermionSite b τ A w where
  /-- The string is diagonal. -/
  string_apply : ∀ k, τ (b k) = t k • b k
  /-- The gap of the site. -/
  le_energy : ∀ k, k ≠ o → w o + Δ ≤ w k
  /-- The vacuum of the site is gauge invariant. -/
  charge_apply : ∀ g, (m.charge g : Module.End ℂ M) (b o) = b o

namespace YangMills

open RepFunctions GaugeSystem

/-! ### The states of a link with a gap -/

section Link

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {c : ℝ}

/-- **The eigenstates of a link with a gap**: an orthonormal basis of eigenfunctions of `E²`, in
any universe, with one constant function, all other eigenvalues being at least `c`. -/
theorem exists_vacuum_eigenbasis (hc : HasLinkGap T c) (hT : IsColourBasis T) :
    ∃ (κ : Type u) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧ ev o = 0 ∧
      (∃ r, b o = algebraMap ℂ (Space D) r) ∧ ∀ k, k ≠ o → c ≤ ev k := by
  obtain ⟨κ, b, ev, hb, hev, hev0, hgap⟩ := hc.exists_eigenbasis μ hD hU hT
  have hone : (1 : Space D) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : Space D ↦ f.val 1) h
    simp at h1
  obtain ⟨o, ho⟩ : ∃ o, ev o = 0 := by
    by_contra! hne
    refine hone ((LinearEquiv.map_eq_zero_iff b.repr).1 (Finsupp.ext fun k ↦ ?_))
    have h1 : casimir T (1 : Space D) = 0 := by
      have := casimir_algebraMap T (1 : ℂ)
      rwa [map_one] at this
    have h2 := repr_apply_of_eigenbasis b hev 1 k
    rw [h1, LinearEquiv.map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h2
    exact h2.resolve_left (by exact_mod_cast hne k)
  obtain ⟨r, hr⟩ := (hev0 o).1 ho
  have huniq : ∀ k, ev k = 0 → k = o := fun k hk ↦ by
    obtain ⟨s, hs⟩ := (hev0 k).1 hk
    have hr0 : r ≠ 0 := fun h ↦ b.ne_zero o (by rw [hr, h, map_zero])
    by_contra hne
    have h1 : r • b k = s • b o := by
      rw [hs, hr, Algebra.smul_def, Algebra.smul_def, mul_comm]
    have h2 := congrArg (fun f ↦ b.repr f k) h1
    simp only [LinearEquiv.map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, smul_eq_mul, mul_one, mul_zero] at h2
    exact hr0 h2
  refine ⟨ULift.{u} κ, b.reindex Equiv.ulift.symm, fun k ↦ ev k.down, ⟨o⟩, fun f f' ↦ ?_,
    fun k ↦ ?_, ho, ⟨r, ?_⟩, fun k hk ↦ ?_⟩
  · rw [hb, basisInner_reindex]
  · simpa using hev k.down
  · simpa using hr
  · exact (hgap k.down).resolve_left fun h ↦ hk (congrArg ULift.up (huniq _ h))

end Link

section Gap

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type u} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {hD : Continuous D}
  {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {P H : Type*} [Fintype P] [Fintype H]
  {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {oM : ∀ v, κM v} {t : ∀ v, κM v → ℂ} {w : ∀ v, κM v → ℝ} {a : E → ℝ}
  {c Δ v : ℝ} {k d : ℕ}

/-! ### The terms in an orthonormal basis of eigenstates of the links -/

section Basis

variable {κ : Type u} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}

omit [Fintype V] [Fintype E] [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [DecidableEq ι] [Fintype P] [Fintype H] in
/-- The links and vertices have the gap `Δ`. -/
theorem isGappedSites_of_isGappedSite
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hevo : ev o = 0)
    (hgap : ∀ k, k ≠ o → c ≤ ev k) (hΔ : 0 ≤ Δ) (hc : 0 < c)
    (hE : ∀ e, K.electric e = (a e : ℂ) • casimir T) (ha : ∀ e, Δ ≤ a e * c)
    (hm : ∀ v, (matter v).IsGappedSite (bM v) (τ v) (K.mass v) (oM v) (t v) (w v) Δ) :
    KogutSusskind.IsGappedSites (link := fun _ : E ↦ gaugeLink D) K bM (fun _ ↦ b) τ oM (fun _ ↦ o)
      t w (fun e k ↦ a e * ev k) Δ where
  electric_apply e m := by
    rw [hE, LinearMap.smul_apply, hev, smul_smul, Complex.ofReal_mul]
  mass_apply v := (hm v).energy_apply
  string_apply v := (hm v).string_apply
  le_electric e m hm := by
    rw [hevo, mul_zero, zero_add]
    exact (ha e).trans (mul_le_mul_of_nonneg_left (hgap m hm)
      (nonneg_of_mul_nonneg_left (hΔ.trans (ha e)) hc))
  le_mass v := (hm v).le_energy

omit [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace G] in
/-- The vacuum of the vertices and links is gauge invariant. -/
theorem productBasis_vacuum_mem_physical (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    {A : ∀ v, Module.End ℂ (MM v)}
    (hm : ∀ v, (matter v).IsGappedSite (bM v) (τ v) (A v) (oM v) (t v) (w v) Δ) :
    productBasis bM (fun _ : E ↦ b) (oM, fun _ ↦ o) ∈ (system Λ matter).physical := by
  refine (GaugeSystem.mem_physical_iff _ _).2 fun g ↦ ?_
  rw [productBasis_apply]
  refine (GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g _ _).trans ?_
  obtain ⟨r, hr⟩ := ho
  congr 2
  · exact funext fun v ↦ (hm v).charge_apply _
  · refine funext fun e ↦ ?_
    dsimp only
    rw [hr]
    rfl

end Basis

/-! ### The gap -/

variable (bM hD) in
/-- **A unique gauge-invariant ground state with a gap `δ`** of an operator `H` on the algebraic
states that preserves the gauge-invariant ones. With `E₀` the lowest min–max value of `H`, its
closure is self-adjoint with the ground-state energy `E₀`, one ground state and the gap `δ`, both on
the Hilbert space of all states and on that of the gauge-invariant states, and the ground state lies
in the closure of the gauge-invariant algebraic states. -/
structure HasGappedVacuum {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hH : ∀ ψ ∈ (system Λ matter).physical, H ψ ∈ (system Λ matter).physical) (δ : ℝ) : Prop where
  /-- The gap on all states. -/
  isGappedOperator : IsGappedOperator (closedOperator bM μ hD (L := ⊤) H fun _ _ ↦
    Submodule.mem_top) (minMaxValue bM μ H ⊤ 0) δ
  /-- The gap on the gauge-invariant states. -/
  isGappedOperator_physical :
    IsGappedOperator (closedOperator bM μ hD H hH) (minMaxValue bM μ H ⊤ 0) δ
  /-- The ground state is gauge invariant. -/
  exists_ground : ∃ Ω : StateSpace bM μ hD ⊤, ‖Ω‖ = 1 ∧ (Ω : L2State E κM μ) ∈
      ((system Λ matter).physical.map (stateL2 bM μ hD)).topologicalClosure ∧
    ∀ x, (x, (minMaxValue bM μ H ⊤ 0 : ℂ) • x) ∈ (closedOperator bM μ hD (L := ⊤) H fun _ _ ↦
      Submodule.mem_top).graph ↔ x ∈ Submodule.span ℂ {Ω}

/-- **Yang–Mills theory with fermions at strong coupling.** The electric energy of the link `e` is
`a e` times the Casimir operator, which has the gap `c`, with `Δ ≤ a e c`; every vertex has the gap
`Δ` above a gauge-invariant state; the loops and hopping terms are listed with their reverses; and
the couplings are small in comparison with `Δ`, by a factor that does not depend on the size of the
lattice (`LGT.GaugeSystem.KogutSusskind.IsWeak`). -/
structure IsWeaklyCoupled (K : (system Λ matter).KogutSusskind P H) (T : ι → lieAlgebra D)
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (τ : ∀ v, Module.End ℂ (MM v)) (oM : ∀ v, κM v)
    (t : ∀ v, κM v → ℂ) (w : ∀ v, κM v → ℝ) (a : E → ℝ) (c Δ v : ℝ) (k d : ℕ) : Prop where
  /-- The gap of the electric energy. -/
  link_gap : HasLinkGap T c
  /-- The electric operators. -/
  electric_eq : ∀ e, K.electric e = (a e : ℂ) • casimir T
  /-- The couplings of the links. -/
  le_link : ∀ e, Δ ≤ a e * c
  /-- The vertices. -/
  site : ∀ v, (matter v).IsGappedSite (bM v) (τ v) (K.mass v) (oM v) (t v) (w v) Δ
  /-- The loops and the hopping terms are listed with their reverses. -/
  isHermitian : K.IsHermitian
  /-- The couplings are small. -/
  isWeak : K.IsWeak Δ v k d

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hT : IsColourBasis T)
  (h : IsWeaklyCoupled K T bM τ oM t w a c Δ v k d)

variable (hD hU) in
include hD hU hT h in
/-- **The gap at strong coupling with dynamical fermions, for the algebraic states.** The lowest
min–max value on the gauge-invariant states is the one on all states, and every Rayleigh bound on a
two-dimensional space of states, gauge invariant or not, is at least `δ = Δ - 2 e 2^{k/2} v d`
higher. -/
theorem IsWeaklyCoupled.minMaxValue_gap :
    minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 =
        minMaxValue bM μ (K.fermionicHamiltonian τ) ⊤ 0 ∧
      (rayleighBounds bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0).Nonempty ∧
      ∀ e ∈ rayleighBounds bM μ (K.fermionicHamiltonian τ) ⊤ 1,
        minMaxValue bM μ (K.fermionicHamiltonian τ) ⊤ 0 + linkGap Δ v k d ≤ e := by
  obtain ⟨κ, b, ev, o, hb, hev, hevo, ho, hgap⟩ :=
    exists_vacuum_eigenbasis.{u} μ hD hU h.link_gap hT
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb fun v ↦ (h.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hev hevo hgap h.isWeak.gap_pos.le h.link_gap.pos
    h.electric_eq h.le_link h.site
  have hH := hS.isAdjoint_sum_couplings h.isHermitian
  have hvac := productBasis_vacuum_mem_physical (Λ := Λ) (b := b) ho h.site
  have hτ : ∀ v, τ v ∈ (matter v).invariants := fun v ↦ (h.site v).string.mem_invariants
  have hval : ∀ L, minMaxValue bM μ (K.fermionicHamiltonian τ) L 0 =
      minMaxValueOn (productBasis bM fun _ : E ↦ b) (K.fermionicHamiltonian τ) L 0 := fun L ↦ by
    rw [minMaxValue, rayleighBounds_eq bM μ hD hU hb]
    rfl
  refine ⟨?_, ?_, fun e he ↦ ?_⟩
  · obtain ⟨Q, hQ, hQ2, hQr, hQx, hQc⟩ := exists_projection_physical (Λ := Λ) bM μ matter hD hU hb
    rw [hval, hval, ← hQr]
    refine h.isWeak.minMaxValueOn_range_eq hS hg hH hQ hQ2 (hQc _ ?_ fun x hx ↦ ?_)
      (hQc _ hH fun x hx ↦ ?_) (hQx _ hvac)
    · exact isAdjoint_of_eigenbasis _ fun p ↦ sum_linkEmb_add_sum_matterEmb_apply Λ
        (fun _ ↦ gaugeLink D) matter bM (fun _ ↦ b) hg.electric_apply hg.mass_apply p
    · refine mem_physical_of_commute_gauge (fun g ↦ ?_) hx
      exact commute_gauge_electric_add_mass K hτ g
    · exact mem_physical_of_commute_gauge (commute_gauge_couplings K hτ) hx
  · exact rayleighBounds_nonempty bM μ hD hU _ ((Submodule.span_singleton_le_iff_mem _ _).2 hvac)
      (finrank_span_singleton ((productBasis bM fun _ : E ↦ b).ne_zero _))
  · rw [rayleighBounds_eq bM μ hD hU hb] at he
    rw [hval]
    exact h.isWeak.add_gap_le_of_mem_minMaxBoundsOn hS hg hH he

omit [Fintype V] [Fintype E] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace G] in
/-- The energy of an excitation is positive. -/
theorem _root_.LGT.GaugeSystem.KogutSusskind.IsWeak.linkGap_pos
    (hK : K.IsWeak Δ v k d) : 0 < linkGap Δ v k d := by
  have h1 : 0 ≤ 2 * Real.exp 1 * (√2 ^ k * v) * d :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hK.nonneg)) (by positivity)
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hK.one_le
  have h3 := hK.weak
  have h4 := hK.gap_pos
  rw [linkGap]
  rcases h1.eq_or_lt with h5 | h5
  · rw [← h5]; linarith
  · nlinarith

variable (hD hU) in
include hU hT h in
/-- **The mass gap at strong coupling with dynamical fermions.** Consider a compact gauge group with
a continuous unitary matrix representation whose link energy has a gap, on any finite lattice, and
fermions whose on-site energy has a gap above a gauge-invariant state of every vertex. If the loops
and hopping terms are small in comparison with the gap `Δ` of the links and vertices,
`2 e 2^{k/2} v d (k + 1) ≤ Δ` (`LGT.YangMills.IsWeaklyCoupled`), then the self-adjoint Hamiltonian,
without truncation of the links, has a unique ground state and a spectral gap
`δ = Δ - 2 e 2^{k/2} v d > 0`, on the Hilbert space of all states and on that of the gauge-invariant
states, with the same ground-state energy. The ground state is gauge invariant: it lies in the
closure of the gauge-invariant algebraic states. Neither the condition nor the gap depends on the
size of the lattice. The lattice spacing is fixed; this is not a statement about the continuum. -/
theorem IsWeaklyCoupled.hasGappedVacuum :
    HasGappedVacuum bM μ hD (fermionicHamiltonian_mem_physical K fun v ↦
      (h.site v).string.mem_invariants) (linkGap Δ v k d) := by
  have hτ : ∀ v, τ v ∈ (matter v).invariants := fun v ↦ (h.site v).string.mem_invariants
  have ha : ∀ e, 0 < a e := fun e ↦
    pos_of_mul_pos_left (h.isWeak.gap_pos.trans_le (h.le_link e)) h.link_gap.pos.le
  obtain ⟨h1, h2, h3⟩ := h.minMaxValue_gap μ hD hU hT
  obtain ⟨s, R, hR⟩ := exists_isCompactResolvent_fermionicHamiltonian (hD := hD) (hU := hU) μ hT
    h.electric_eq ha (fun v ↦ (h.site v).toIsFermionSite) h.isHermitian
    (L := ⊤) (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top)
    (fun _ _ ↦ Submodule.mem_top)
  obtain ⟨s', R', hR'⟩ := exists_isCompactResolvent_fermionicHamiltonian (hD := hD) (hU := hU) μ hT
    h.electric_eq ha (fun v ↦ (h.site v).toIsFermionSite) h.isHermitian
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_electric_add_mass K hτ) hx)
    (fun _ hx ↦ mem_physical_of_commute_gauge (commute_gauge_couplings K hτ) hx)
    (fermionicHamiltonian_mem_physical K hτ)
  have key := hR.isGappedOperator (Δ := linkGap Δ v k d) (injective_toStateSpace bM μ hU)
    (by rw [ritzBounds_toStateSpace]; exact h2.mono (rayleighBounds_mono le_top))
    h.isWeak.linkGap_pos fun e he ↦ by
      rw [ritzBounds_toStateSpace] at he
      rw [ritzValue_toStateSpace]
      exact h3 e he
  have key' := hR'.isGappedOperator (Δ := linkGap Δ v k d) (injective_toStateSpace bM μ hU)
    (by rw [ritzBounds_toStateSpace]; exact h2) h.isWeak.linkGap_pos fun e he ↦ by
      rw [ritzBounds_toStateSpace] at he
      rw [ritzValue_toStateSpace, h1]
      exact h3 e (rayleighBounds_mono le_top he)
  rw [ritzValue_toStateSpace] at key key'
  rw [h1] at key'
  refine ⟨key, key', ?_⟩
  obtain ⟨Ω, hΩ, hspan⟩ := key'.exists_ground
  obtain ⟨Ω₀, hΩ₀, hspan₀⟩ := key.exists_ground
  have hmem := inclusion_mem_graph_closedOperator μ le_top _ _ hR' hR
    ((hspan Ω).2 (Submodule.mem_span_singleton_self Ω))
  set Ω' := Submodule.inclusion (Submodule.topologicalClosure_mono
    (Submodule.map_mono (f := stateL2 (E := E) bM μ hD)
      (le_top : (system Λ matter).physical ≤ ⊤))) Ω
  have hΩ' : ‖Ω'‖ = 1 := hΩ
  refine ⟨Ω', hΩ', Ω.property, fun x ↦ (hspan₀ x).trans ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((hspan₀ Ω').1 hmem)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [← hr, zero_smul, norm_zero] at hΩ'
    exact zero_ne_one hΩ'
  rw [← hr, Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr0)]

end Gap

end YangMills

end LGT

end
