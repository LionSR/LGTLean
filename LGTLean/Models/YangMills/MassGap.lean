/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CutoffHamiltonian

/-!
# Mass gap and confinement at strong coupling for a compact gauge group

Let `G` be a compact group with a continuous unitary representation `D` by `N × N` matrices, and
consider on a finite lattice, with any finite family of plaquettes and any couplings, the
Hamiltonian

  `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`

on the finite combinations of products of representative functions, tensored with the states of
static matter in arbitrary representations at the vertices. The link spaces are not truncated.

Assume that the electric energy `E²` of a link has a gap `c > 0` above the constant functions
(`LGT.RepFunctions.HasLinkGap`), which holds for every compact connected group
(`LGT.RepFunctions.exists_hasLinkGap`), and that the coupling is strong
(`LGT.YangMills.IsStrongCoupling`): `Δ ≤ a_e c`, `2 N |β_p| ≤ v`, at most `k` links in a plaquette,
at most `d` plaquettes at a link, and `2 e 2^{k/2} v d (k + 1) ≤ Δ`. Put
`δ = Δ - 2 e 2^{k/2} v d ≥ Δ k/(k + 1) > 0`. Then, with `E₀` the infimum of the spectrum of the
pure theory:

1. `E₀` is attained on the gauge-invariant states
   (`LGT.YangMills.minMaxValue_physical_zero_eq`);
2. **the mass gap**: the second min–max value on the gauge-invariant states is at least
   `E₀ + δ·girth(Λ)` (`LGT.YangMills.add_girth_le_minMaxValue`);
3. **the energy of static charges**: if in every gauge-invariant state with the given matter at
   least `R` links carry flux, the infimum of the spectrum on these states is at least `E₀ + δ R`
   (`LGT.YangMills.add_mul_le_minMaxValue_static`). For charges on which a central element of `G`
   acts by numbers, nontrivially only at `x` and possibly at `y`, the hypothesis holds for `R` the
   distance of `x` and `y` (`LGT.YangMills.add_dist_le_minMaxValue_static`): the energy grows at
   least linearly with the distance.

No constant depends on the number of links or on the volume. The min–max values are those of the
quadratic form of `H` in the inner product of `L²(G^E)`; for the pure theory and `k = 0` the value
on the gauge-invariant states is `LGT.YangMills.groundEnergy`
(`LGT.YangMills.groundEnergy_eq_minMaxValue`). The statements are about a finite lattice of fixed
spacing at strong coupling, not about the continuum theory.

The proof compresses `H` to a gauge-invariant cutoff of the links that contains a given trial space,
where the vacuum has a gauge-invariant dressing (`LGTLean/Models/YangMills/CutoffHamiltonian.lean`)
with constants that do not depend on the cutoff.

**Scope restriction (finite lattice, min–max values):** the source works on the infinite lattice, at
order zero in the magnetic term; the spectrum of the self-adjoint operator defined by `H` is
expressed by min–max values on a dense subspace. See
`docs/paper-gaps/zcr16_sun_strong_coupling_gap.tex`.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the strong-coupling
picture: lines 1095–1157. The bounds with the magnetic term are ours.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Min–max values in the inner product of the lattice gauge theory -/

section MinMax

variable {G : Type*} [Group G] [MeasurableSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (μ : Measure G)

/-- **The Rayleigh bounds at level `k` on a space `L` of states**: the reals `e` for which some
`(k + 1)`-dimensional subspace of `L` carries `Re ⟨Ψ, H Ψ⟩ ≤ e ⟨Ψ, Ψ⟩`, in the inner product of
`L²(G^E)` and of the orthonormal bases `bM` of the matter. -/
def rayleighBounds (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (k : ℕ) : Set ℝ :=
  {e | ∃ W ≤ L, Module.finrank ℂ W = k + 1 ∧
    ∀ Ψ ∈ W, (latticeInner bM μ Ψ (H Ψ)).re ≤ e * (latticeInner bM μ Ψ Ψ).re}

/-- **The `k`-th min–max value of `H` on a space `L` of states**, counting from `k = 0`: the infimum
over the `(k + 1)`-dimensional subspaces of `L` of the largest quotient `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩`. -/
def minMaxValue (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (k : ℕ) : ℝ :=
  sInf (rayleighBounds bM μ H L k)

variable [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [IsFiniteMeasure μ] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- The Rayleigh bounds are those in the product basis of any orthonormal basis of the links. -/
theorem rayleighBounds_eq {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (k : ℕ) :
    rayleighBounds bM μ H L k = minMaxBoundsOn (productBasis bM fun _ : E ↦ b) H L k := by
  simp only [rayleighBounds, minMaxBoundsOn, latticeInner_eq_basisInner bM μ hD hU hb]

variable {bM μ} in
omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [IsFiniteMeasure μ] in
theorem rayleighBounds_mono {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    {L L' : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} (h : L ≤ L') {k : ℕ} :
    rayleighBounds bM μ H L k ⊆ rayleighBounds bM μ H L' k := by
  rintro e ⟨W, hW, hk, he⟩
  exact ⟨W, hW.trans h, hk, he⟩

include hD hU in
/-- There are Rayleigh bounds at level `k` if `L` has a `(k + 1)`-dimensional subspace. -/
theorem rayleighBounds_nonempty [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    {L W : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {k : ℕ} (hW : W ≤ L)
    (hk : Module.finrank ℂ W = k + 1) : (rayleighBounds bM μ H L k).Nonempty := by
  obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
    (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
  rw [rayleighBounds_eq bM μ hD hU hb]
  exact minMaxBoundsOn_nonempty hW hk

include hD hU in
/-- **The ground-state energy is the lowest min–max value on the gauge-invariant states.** -/
theorem groundEnergy_eq_minMaxValue [DecidableEq E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
    (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :
    groundEnergy Λ matter bM μ H = minMaxValue bM μ H (system Λ matter).physical 0 := by
  have h1 : physicalEnergies Λ matter bM μ H ⊆
      rayleighBounds bM μ H (system Λ matter).physical 0 := by
    rintro _ ⟨Ψ, hΨ, hne, rfl⟩
    obtain ⟨κ, b, -, hb, -⟩ := exists_haar_eigenbasis μ hD hU
      (T := (Empty.elim : Empty → lieAlgebra D)) fun a ↦ a.elim
    have hpos := re_latticeInner_self_pos μ hD hU bM hne
    have hI := latticeInner_eq_basisInner (E := E) bM μ hD hU hb
    refine ⟨Submodule.span ℂ {Ψ}, (Submodule.span_singleton_le_iff_mem _ _).2 hΨ,
      finrank_span_singleton hne, fun x hx ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 : ∀ u, basisInner (productBasis bM fun _ : E ↦ b) (c • Ψ) (c • u) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * basisInner (productBasis bM fun _ : E ↦ b) Ψ u := fun u ↦ by
      rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Complex.mul_conj']
      push_cast
      rfl
    rw [hI] at hpos
    rw [map_smul, hI, hI, hI, hI, h2, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine le_of_eq ?_
    field_simp
  have h2 : ∀ e ∈ rayleighBounds bM μ H (system Λ matter).physical 0,
      ∃ t ∈ physicalEnergies Λ matter bM μ H, t ≤ e := by
    rintro e ⟨W, hW, hk, he⟩
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨⟨Ψ, hΨ⟩, hne⟩ := exists_ne (0 : W)
    have hne' : Ψ ≠ 0 := fun h ↦ hne (Subtype.ext h)
    exact ⟨_, ⟨Ψ, hW hΨ, hne', rfl⟩,
      (div_le_iff₀ (re_latticeInner_self_pos μ hD hU bM hne')).2 (he Ψ hΨ)⟩
  rw [groundEnergy, minMaxValue]
  by_cases hbdd : BddBelow (physicalEnergies Λ matter bM μ H)
  · have hbdd' : BddBelow (rayleighBounds bM μ H (system Λ matter).physical 0) := by
      obtain ⟨r, hr⟩ := hbdd
      refine ⟨r, fun e he ↦ ?_⟩
      obtain ⟨t, ht, hte⟩ := h2 e he
      exact (hr ht).trans hte
    rcases (physicalEnergies Λ matter bM μ H).eq_empty_or_nonempty with h0 | h0
    · have h3 : rayleighBounds bM μ H (system Λ matter).physical 0 = ∅ :=
        Set.eq_empty_of_forall_notMem fun e he ↦ by
          obtain ⟨t, ht, -⟩ := h2 e he
          simp [h0] at ht
      rw [h0, h3]
    · refine le_antisymm (le_csInf (h0.mono h1) fun e he ↦ ?_) (csInf_le_csInf hbdd' h0 h1)
      obtain ⟨t, ht, hte⟩ := h2 e he
      exact (csInf_le hbdd ht).trans hte
  · rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow fun h ↦ hbdd (h.mono h1)]

end MinMax

/-! ### Trial spaces and cutoffs -/

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq V] [Fintype V] in
/-- **Every finite-dimensional space of states lies in a cutoff** that contains the constants. -/
theorem exists_isCutoff_le_range [Finite V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
    [∀ v, Module ℂ (MM v)] (W : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
    [Module.Finite ℂ W] : ∃ F : Submodule ℂ (Space D), IsCutoff F ∧ 1 ∈ F ∧
      ∀ {κ : Type} (b : Module.Basis κ ℂ (Space D)) (s : Finset κ),
        Submodule.span ℂ (b '' s) = F →
          W ≤ LinearMap.range ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v)) := by
  classical
  let bM := fun v ↦ Module.Free.chooseBasis ℂ (MM v)
  let b₀ := Module.Free.chooseBasis ℂ (Space D)
  obtain ⟨S, hS⟩ := exists_support_repr_subset (productBasis bM fun _ : E ↦ b₀) W
  obtain ⟨F, hF, h1, hf⟩ := exists_isCutoff (S ×ˢ (Finset.univ : Finset E)) fun p ↦ b₀ (p.1.2 p.2)
  refine ⟨F, hF, h1, fun b s hs Ψ hΨ ↦ ?_⟩
  rw [← (productBasis bM fun _ : E ↦ b₀).linearCombination_repr Ψ, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨f, hf'⟩ : PiTensorProduct.tprod ℂ (fun e ↦ b₀ (p.2 e)) ∈
      LinearMap.range (cutoffState E b s) := by
    refine tprod_mem_range_configEmb fun e ↦ ?_
    have h2 : Set.range (fun j : s ↦ b j) = b '' s := by
      ext x
      simp
    rw [h2, hs]
    exact hf (p, e) (Finset.mem_product.2 ⟨hS Ψ hΨ hp, Finset.mem_univ e⟩)
  refine ⟨PiTensorProduct.tprod ℂ (fun v ↦ bM v (p.1 v)) ⊗ₜ[ℂ] f, ?_⟩
  rw [LinearMap.lTensor_tmul, hf', productBasis_apply]

variable {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {c Δ v : ℝ} {k d : ℕ}

variable (Λ T μ hD hU a plaq β) in
/-- **A cutoff with a dressed vacuum**: an eigenbasis of the electric energy of a link adapted to a
gauge-invariant cutoff, the label `o` of the constant function, and a gauge-invariant dressing `S`
of the vacuum of the compressed Hamiltonian, with ground-state energy `E₁` and energy `δ` for every
excited link. -/
structure IsDressedCutoff (δ : ℝ) {κ : Type} [DecidableEq κ] (F : Submodule ℂ (Space D))
    (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (s : Finset κ) (o : s) (S : (CutoffMatrix E s)ˣ)
    (E₁ : ℝ) : Prop where
  isCutoff : IsCutoff F
  isAdaptedBasis : IsAdaptedBasis μ hD hU T F b ev s
  constant : ∀ k, ev k = 0 → ∃ r, b k = algebraMap ℂ (Space D) r
  vacuum : ∀ k, ev k = 0 ↔ k = o
  dressing : ProductVacuum.IsSymmetricDressing (fun _ : E ↦ o)
    (cutoffHamiltonian Λ b s ev a plaq β) δ (Matrix.piKronecker '' Set.range (cutoffGauge Λ b s)) S
    (E₁ : ℂ)
  /-- Two-sided invariance of the measure. -/
  right_invariant : μ.IsMulRightInvariant

variable [DecidableEq ι] (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

omit [DecidableEq V] in
include hT hTh in
/-- On each cutoff containing the constants, retain the cluster solution
together with the gauge-invariant dressing that it defines. -/
theorem exists_isDressedCutoff_and_cluster (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {F : Submodule ℂ (Space D)}
    (hF : IsCutoff F) (h1 : (1 : Space D) ∈ F) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (s : Finset κ)
      (o : s) (S : (CutoffMatrix E s)ˣ) (E₁ : ℝ),
      IsDressedCutoff Λ T μ hD hU a plaq β (linkGap Δ v k d) F b ev s o S E₁ ∧
      ProductVacuum.HasClusterDressing (fun _ : E ↦ o) 2 (cutoffEnergy s ev a)
        (fun p ↦ (plaq p).2.links) (cutoffInteraction Λ b s plaq β).term Δ (√2 ^ k * v) k d
        S (E₁ : ℂ) := by
  classical
  have hr : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ hD hU hTh hF
  have hev0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ (Space D) r := fun k ↦ by
    constructor
    · intro h0
      refine (hc.le_of_apply_eq _ _ (h.casimir_eq k)).resolve_right fun h2 ↦ ?_
      exact absurd hc.pos (by rw [h0] at h2; exact h2.not_gt)
    · rintro ⟨r, hr⟩
      have h2 := h.casimir_eq k
      rw [hr, casimir_algebraMap, ← hr, eq_comm, smul_eq_zero] at h2
      exact_mod_cast h2.resolve_right (b.ne_zero k)
  obtain ⟨o, ho⟩ := h.exists_vacuum h1 hev0
  obtain ⟨S, E₁, hS, he⟩ :=
    exists_isSymmetricDressing_cutoff_and_cluster Λ h hF hT hc ho hev0 hs
  exact ⟨κ, inferInstance, b, ev, s, o, S, E₁, ⟨hF, h, fun k ↦ (hev0 k).1, ho, hS, hr⟩, he⟩

omit [DecidableEq V] in
include hT hTh in
/-- **Every cutoff has a dressed vacuum at strong coupling.** -/
theorem exists_isDressedCutoff (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {F : Submodule ℂ (Space D)}
    (hF : IsCutoff F) (h1 : (1 : Space D) ∈ F) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (s : Finset κ)
      (o : s) (S : (CutoffMatrix E s)ˣ) (E₁ : ℝ),
      IsDressedCutoff Λ T μ hD hU a plaq β (linkGap Δ v k d) F b ev s o S E₁ := by
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd, _⟩ :=
    exists_isDressedCutoff_and_cluster (hD := hD) (hU := hU) (μ := μ) hT hTh hc hs hF h1
  exact ⟨κ, _, b, ev, s, o, S, E₁, hd⟩

section Matter

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq ι] [∀ v, Fintype (κM v)] [Fintype V] in
/-- **The quadratic form of the Hamiltonian on the states of a cutoff** is that of its matrix. -/
theorem basisInner_couplingHamiltonian [Finite V] {κ : Type} [DecidableEq κ]
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} (s : Finset κ)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (Φ Φ' : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)) :
    basisInner (productBasis bM fun _ : E ↦ b) ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ)
        (couplingHamiltonian Λ matter T a β plaq
          ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ')) =
      basisInner ((Basis.piTensorProduct bM).tensorProduct (Pi.basisFun ℂ _)) Φ
        ((cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ') := by
  rw [← configCoord_couplingHamiltonian Λ s matter hev]
  exact basisInner_lTensor_configEmb (fun _ : E ↦ b) (Basis.piTensorProduct bM) Φ _

omit [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
include hT in
/-- The compression of the Hamiltonian preserves the gauge-invariant states of the cutoff. -/
theorem lTensor_cutoffHamiltonian_mem_physical [IsFiniteMeasure μ] [μ.IsMulRightInvariant]
    {κ : Type} [DecidableEq κ] {F : Submodule ℂ (Space D)} {b : Module.Basis κ ℂ (Space D)}
    {ev : κ → ℝ} {s : Finset κ} (h : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F)
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ)}
    (hΦ : (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (system Λ matter).physical) :
    (cutoffState E b s).lTensor (⨂[ℂ] v, MM v)
        ((cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈
      (system Λ matter).physical := by
  have hw := leftRight_eq_sum_cutoffGauge Λ h hF
  have hinj : Function.Injective (cutoffState E b s) :=
    configEmb_injective (fun _ : E ↦ b) fun _ ↦ Subtype.val_injective
  have hA := commute_cutoffGauge_cutoffHamiltonian Λ h hF hT a plaq β
  have key := GaugeSystem.mem_physical_of_commute (fun _ : E ↦ gaugeLink D) matter hw
  exact key hinj hA hΦ

variable {matter bM}

omit [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
include hT in
/-- A trial space of states of a cutoff with Rayleigh quotients at most `e` gives eigenvectors of
the compression of the Hamiltonian with eigenvalues at most `e`. -/
theorem exists_eigenvectors_of_le_range [IsFiniteMeasure μ] [μ.IsMulRightInvariant]
    {L W : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hL : L = ⊤ ∨ L = (system Λ matter).physical) {κ : Type} [DecidableEq κ]
    {F : Submodule ℂ (Space D)} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ}
    (h : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F) (hWL : W ≤ L) {m : ℕ}
    (hW : Module.finrank ℂ W = m + 1)
    (hWF : W ≤ LinearMap.range ((cutoffState E b s).lTensor (⨂[ℂ] v, MM v))) {e : ℝ}
    (hb : ∀ Ψ ∈ W, (latticeInner bM μ Ψ (couplingHamiltonian Λ matter T a β plaq Ψ)).re ≤
      e * (latticeInner bM μ Ψ Ψ).re) :
    ∃ Φ : Fin (m + 1) → (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ),
      LinearIndependent ℂ Φ ∧ ∀ i, (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) (Φ i) ∈ L ∧
        ∃ t : ℝ, (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) (Φ i) =
          (t : ℂ) • Φ i ∧ t ≤ e := by
  simp only [latticeInner_eq_basisInner (E := E) bM μ hD hU h.haarInner_eq] at hb
  have hpres : ∀ Φ, (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) Φ ∈ L →
      (cutoffState E b s).lTensor (⨂[ℂ] v, MM v)
        ((cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈ L := by
    rcases hL with rfl | rfl
    · exact fun _ _ ↦ Submodule.mem_top
    · exact fun _ hΦ ↦ lTensor_cutoffHamiltonian_mem_physical hT matter h hF hΦ
  exact exists_eigenvectors_of_mem_minMaxBoundsOn
    (isAdjoint_lTensor_mulVecLin (Basis.piTensorProduct bM)
      (isHermitian_cutoffHamiltonian Λ s μ hD hU h.haarInner_eq ev a plaq β)) hpres
    (mem_minMaxBoundsOn_of_le_range
      (lTensor_injective_of_injective
        (configEmb_injective (fun _ : E ↦ b) fun _ ↦ Subtype.val_injective))
      (basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ b) (fun _ ↦ Subtype.val_injective)
        (Basis.piTensorProduct bM))
      (basisInner_couplingHamiltonian matter bM s h.casimir_eq) hWL hW hWF hb)

include hT hTh in
/-- **Eigenvectors on a cutoff from a Rayleigh bound**: a Rayleigh bound `e` at level `m`, on all
states or on the gauge-invariant ones, gives `m + 1` independent eigenvectors of the compression of
the Hamiltonian to some cutoff with a dressed vacuum, with real eigenvalues at most `e`. -/
theorem exists_eigenvectors_of_mem_rayleighBounds (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hL : L = ⊤ ∨ L = (system Λ matter).physical) {m : ℕ} {e : ℝ}
    (he : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L m) :
    ∃ (κ : Type) (_ : DecidableEq κ) (F : Submodule ℂ (Space D)) (b : Module.Basis κ ℂ (Space D))
      (ev : κ → ℝ) (s : Finset κ) (o : s) (S : (CutoffMatrix E s)ˣ) (E₁ : ℝ),
      IsDressedCutoff Λ T μ hD hU a plaq β (linkGap Δ v k d) F b ev s o S E₁ ∧
      ∃ Φ : Fin (m + 1) → (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ s) → ℂ),
        LinearIndependent ℂ Φ ∧ ∀ i, (cutoffState E b s).lTensor (⨂[ℂ] v, MM v) (Φ i) ∈ L ∧
          ∃ t : ℝ, (cutoffHamiltonian Λ b s ev a plaq β).mulVecLin.lTensor (⨂[ℂ] v, MM v) (Φ i) =
            (t : ℂ) • Φ i ∧ t ≤ e := by
  obtain ⟨W, hWL, hW, hb⟩ := he
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨F, hF, h1, hWF⟩ := exists_isCutoff_le_range W
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd⟩ :=
    exists_isDressedCutoff (hD := hD) (hU := hU) (μ := μ) hT hTh hc hs hF h1
  have hr := hd.right_invariant
  exact ⟨κ, _, F, b, ev, s, o, S, E₁, hd, exists_eigenvectors_of_le_range hT hL hd.isAdaptedBasis hF
    hWL hW (hWF b s hd.isAdaptedBasis.span_eq) hb⟩

include hD hU hT hTh in
/-- **The Hamiltonian is bounded below** by `-Σ_p 2 N |β_p|`, for any matter. -/
theorem neg_le_of_mem_rayleighBounds (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {m : ℕ} {e : ℝ}
    (he : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L m) :
    -(∑ p, 2 * ‖β p‖ * Fintype.card n) ≤ e := by
  obtain ⟨κ, _, F, b, ev, s, o, S, E₁, hd, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_rayleighBounds
    (hD := hD) (hU := hU) hT hTh hc hs (Or.inl rfl) (rayleighBounds_mono le_top he)
  obtain ⟨-, t, ht, hte⟩ := h 0
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Module.Free.chooseBasis ℂ _) (hΦ.ne_zero 0)
  refine (neg_le_of_cutoffHamiltonian_mulVec_eq Λ s μ hD hU hd.isAdaptedBasis.haarInner_eq
    (fun j ↦ ?_) (fun e ↦ ?_) plaq β hm (mulVec_matterComponent ht _)).trans hte
  · by_cases h0 : ev j = 0
    · exact h0.ge
    · refine hc.pos.le.trans ((hc.le_of_apply_eq _ _
        (hd.isAdaptedBasis.casimir_eq j)).resolve_left ?_)
      rintro ⟨r, hr⟩
      have h2 := hd.isAdaptedBasis.casimir_eq j
      rw [hr, casimir_algebraMap, ← hr, eq_comm, smul_eq_zero] at h2
      exact h0 (by exact_mod_cast h2.resolve_right (b.ne_zero j))
  · exact (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.pos.le).le

include hD hU hT hTh in
theorem bddBelow_rayleighBounds (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (m : ℕ) :
    BddBelow (rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq) L m) :=
  ⟨_, fun _ he ↦ neg_le_of_mem_rayleighBounds (hD := hD) (hU := hU) hT hTh hc hs he⟩

end Matter

/-! ### The pure theory -/

variable (Λ μ T a plaq β) in
/-- **The vacuum energy** `E₀`: the infimum of `⟨Ψ, H Ψ⟩` over the unit vectors among all finite
combinations of products of representative functions in the pure theory. -/
def vacuumEnergy : ℝ :=
  minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) ⊤ 0

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [DecidableEq V] [Fintype V] in
/-- The states without matter are invariant. -/
theorem map_noMatter_charge [Finite V] (g : V → G) :
    (PiTensorProduct.map fun v ↦ ((noMatter V D v).charge (g v) : Module.End ℂ ℂ))
      (Basis.piTensorProduct (noMatterBasis V) fun _ ↦ ()) =
        Basis.piTensorProduct (noMatterBasis V) fun _ ↦ () := by
  rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  rfl

namespace IsDressedCutoff

variable {δ E₁ : ℝ} {κ : Type} [DecidableEq κ] {F : Submodule ℂ (Space D)}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {s : Finset κ} {o : s} {S : (CutoffMatrix E s)ˣ}
  (hd : IsDressedCutoff Λ T μ hD hU a plaq β δ F b ev s o S E₁)

include hd hT

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The energy of the dressed vacuum of a cutoff is a Rayleigh bound on the gauge-invariant
states. -/
theorem mem_rayleighBounds_physical :
    E₁ ∈ rayleighBounds (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
      (system Λ (noMatter V D)).physical 0 := by
  have hb := hd.isAdaptedBasis
  rw [rayleighBounds_eq _ μ hD hU hb.haarInner_eq]
  have hJ := basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ b)
    (fun _ ↦ (Subtype.val_injective : Function.Injective (Subtype.val : s → κ)))
      (Basis.piTensorProduct (noMatterBasis V))
  refine mem_minMaxBoundsOn_zero (hd.dressing.dressed_mem_physical (fun _ ↦ gaugeLink D)
    (noMatter V D) (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff)
    (fixesVacuum_cutoffGauge Λ hb hT hd.constant hd.vacuum) map_noMatter_charge) (fun h ↦ ?_) ?_
  · have h2 := lTensor_injective_of_injective
      (configEmb_injective (fun _ : E ↦ b) fun _ ↦ Subtype.val_injective)
      (h.trans (map_zero _).symm)
    rw [← TensorProduct.tmul_zero (Config (fun _ : E ↦ s) → ℂ)
      (Basis.piTensorProduct (noMatterBasis V) fun _ ↦ ())] at h2
    exact hd.dressing.dressed_ne_zero
      (tmul_right_injective_of_ne_zero (Module.Basis.ne_zero _ _) h2)
  · refine (basisInner_couplingHamiltonian (noMatter V D) (noMatterBasis V) s hb.casimir_eq
      _ _).trans ?_
    rw [LinearMap.lTensor_tmul, Matrix.mulVecLin_apply, hd.dressing.mulVec_eq,
      TensorProduct.tmul_smul, map_smul, smul_eq_mul]
    exact congrArg (_ * ·) (hJ _ _).symm

include hTh

theorem vacuumEnergy_le (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) :
    vacuumEnergy Λ T μ a plaq β ≤ E₁ :=
  csInf_le (bddBelow_rayleighBounds (hD := hD) (hU := hU) hT hTh hc hs _ _)
    (rayleighBounds_mono le_top (hd.mem_rayleighBounds_physical hT))

end IsDressedCutoff

variable (hD hU)

include hD hU hT hTh

/-- **The vacuum energy is attained on the gauge-invariant states**: the infimum of the spectrum on
all states is the infimum on the gauge-invariant states. -/
theorem minMaxValue_physical_zero_eq (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
      (system Λ (noMatter V D)).physical 0 = vacuumEnergy Λ T μ a plaq β := by
  have hbdd := fun L ↦ bddBelow_rayleighBounds (matter := noMatter V D) (bM := noMatterBasis V)
    (μ := μ) (hD := hD) (hU := hU) hT hTh hc hs L 0
  obtain ⟨κ, _, b, ev, s, o, S, E₁, hd⟩ := exists_isDressedCutoff (hD := hD) (hU := hU) (μ := μ) hT
    hTh hc hs (isCutoff_span_one D) (Submodule.mem_span_singleton_self _)
  have hmem := hd.mem_rayleighBounds_physical hT
  refine le_antisymm (le_csInf ⟨_, rayleighBounds_mono le_top hmem⟩ fun e he ↦ ?_)
    (csInf_le_csInf (hbdd _) ⟨_, hmem⟩ (rayleighBounds_mono le_top))
  obtain ⟨κ, _, F, b, ev, s, o, S, E₁, hd, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_rayleighBounds
    (hD := hD) (hU := hU) hT hTh hc hs (Or.inl rfl) he
  obtain ⟨-, t, ht, hte⟩ := h 0
  refine (csInf_le (hbdd _) (hd.mem_rayleighBounds_physical hT)).trans (le_trans ?_ hte)
  rcases hd.dressing.eq_or_add_le (hΦ.ne_zero 0) ht with rfl | h'
  · exact le_rfl
  · linarith [hs.linkGap_nonneg]

/-- **The mass gap, for the Rayleigh bounds**: the largest quotient `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` on a
two-dimensional space of gauge-invariant states is at least `E₀ + δ·girth(Λ)`. -/
theorem add_girth_le_of_mem_rayleighBounds (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {e : ℝ}
    (he : e ∈ rayleighBounds (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
      (system Λ (noMatter V D)).physical 1) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * Λ.girth ≤ e := by
  obtain ⟨κ, _, F, b, ev, s, o, S, E₁, hd, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_rayleighBounds
    (hD := hD) (hU := hU) hT hTh hc hs (Or.inr rfl) he
  have hb := hd.isAdaptedBasis
  have hE := hd.vacuumEnergy_le hT hTh hc hs
  have key := add_le_of_linearIndependent_pair (E₁ := E₁) (Δ := linkGap Δ v k d * Λ.girth) hΦ
    (fun i ↦ by
      obtain ⟨hphys, t, ht, hte⟩ := h i
      refine ⟨t, ht, hte, hd.dressing.eq_or_add_mul_le (fun _ ↦ gaugeLink D) (noMatter V D)
        (fun _ ↦ Subtype.val_injective) (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff)
        (noMatterBasis V) (fun Ψ' hΨ' m y hy hyo ↦ ?_) hphys (hΦ.ne_zero i) ht⟩
      rw [excited_eq_excitedLinks hd.vacuum]
      refine (excitedLinks_eq_empty_or_girth_le_of_gauss Λ (noMatter V D) (noMatterBasis V) hT
        hb.casimir_eq hd.constant
        (fun v i ↦ gauss_noMatter_eq_zero_of_mem_physical Λ
          (exists_isOneParameter hD hU (T i).property (hTh i)) hΨ' v) hy).resolve_left
          fun h0 ↦ ?_
      rw [← excited_eq_excitedLinks hd.vacuum, ProductVacuum.excited_eq_empty_iff] at h0
      exact hyo h0)
    fun _ ↦ hd.dressing.exists_eq_smul (Basis.piTensorProduct (noMatterBasis V))
  linarith

/-- **The mass gap at strong coupling**, for a compact gauge group: the second min–max value of the
Hamiltonian on the gauge-invariant states is at least `E₀ + δ·girth(Λ)`, if there are two
independent gauge-invariant states. -/
theorem add_girth_le_minMaxValue (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d)
    {W : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hW : W ≤ (system Λ (noMatter V D)).physical) (hW2 : Module.finrank ℂ W = 2) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * Λ.girth ≤
      minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (system Λ (noMatter V D)).physical 1 :=
  le_csInf (rayleighBounds_nonempty _ μ hD hU _ hW hW2) fun _ he ↦
    add_girth_le_of_mem_rayleighBounds hD hU hT hTh hc hs he

/-! ### Static charges -/

section Static

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- **The energy of static charges, for the Rayleigh bounds**: if at least `R` links carry flux in
every gauge-invariant state, every quotient `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` is at least `E₀ + δ R`. -/
theorem add_mul_le_of_mem_rayleighBounds_static (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {R : ℕ}
    (hR : ∀ A : Finset E, IsFluxSupport Λ matter T A → R ≤ A.card) {m : ℕ} {e : ℝ}
    (he : e ∈ rayleighBounds bM μ (couplingHamiltonian Λ matter T a β plaq)
      (system Λ matter).physical m) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤ e := by
  obtain ⟨κ, _, F, b, ev, s, o, S, E₁, hd, Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_rayleighBounds
    (hD := hD) (hU := hU) hT hTh hc hs (Or.inr rfl) he
  have hb := hd.isAdaptedBasis
  have hE := hd.vacuumEnergy_le hT hTh hc hs
  obtain ⟨hphys, t, ht, hte⟩ := h 0
  have := hd.dressing.add_mul_le (fun _ ↦ gaugeLink D) matter (fun _ ↦ Subtype.val_injective)
    (leftRight_eq_sum_cutoffGauge Λ hb hd.isCutoff) (hs.linkGap_nonneg) bM (k := R)
    (fun Ψ' hΨ' m y hy ↦ by
      rw [excited_eq_excitedLinks hd.vacuum]
      exact hR _ (isFluxSupport_excitedLinks Λ matter bM hT hb.casimir_eq hd.constant hΨ' hy))
    hphys (hΦ.ne_zero 0) ht
  linarith

/-- **The energy of static charges at strong coupling**, for a compact gauge group and matter in
arbitrary representations at the vertices: if at least `R` links carry flux in every gauge-invariant
state, the infimum of the spectrum on the gauge-invariant states is at least `E₀ + δ R`, with
`E₀` the vacuum energy of the pure theory. -/
theorem add_mul_le_minMaxValue_static (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {R : ℕ}
    (hR : ∀ A : Finset E, IsFluxSupport Λ matter T A → R ≤ A.card)
    (hne : (system Λ matter).physical ≠ ⊥) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical 0 := by
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact le_csInf (rayleighBounds_nonempty bM μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ) (finrank_span_singleton hΨ0)) fun e he ↦
      add_mul_le_of_mem_rayleighBounds_static hD hU hT hTh bM hc hs hR he

/-- **Linear confinement at strong coupling**, for a compact gauge group: if a central element `z`
acts on the matter of every vertex `v` by a number `χ v`, with `χ x ≠ 1` and `χ v = 1` for
`v ≠ x, y`, and every path from `x` to `y` has at least `R` links, the infimum of the spectrum on
the gauge-invariant states is at least `E₀ + δ R`. -/
theorem add_dist_le_minMaxValue_static (hc : HasLinkGap T c)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) {z : G}
    (hz : z ∈ Subgroup.center G) {χ : V → ℂ}
    (hχ : ∀ v (m : MM v), ((matter v).charge z : Module.End ℂ (MM v)) m = χ v • m) {x y : V}
    (hx : χ x ≠ 1) (hv : ∀ v, v ≠ x → v ≠ y → χ v = 1) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length) (hne : (system Λ matter).physical ≠ ⊥) :
    vacuumEnergy Λ T μ a plaq β + linkGap Δ v k d * R ≤
      minMaxValue bM μ (couplingHamiltonian Λ matter T a β plaq) (system Λ matter).physical 0 := by
  refine add_mul_le_minMaxValue_static hD hU hT hTh bM hc hs (fun A hA ↦ ?_) hne
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ hD hU hTh (isCutoff_span_one D)
  refine hA.le_card_of_center Λ matter hT h.casimir_eq (fun j hj ↦ ?_) hz hχ hx hv hR
  refine (hc.le_of_apply_eq _ _ (h.casimir_eq j)).resolve_right fun h2 ↦ ?_
  exact absurd hc.pos (by rw [hj] at h2; exact h2.not_gt)

end Static

end YangMills

end LGT

end
