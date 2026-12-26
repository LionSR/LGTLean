/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.EvenFermionClustering
import LGTLean.Net.CutPenalty
import LGTLean.Reduction.LowStateHeights
import LGTLean.Reduction.ProductVacuum.FermionNetDynamics

/-!
# The order parameter of a broken discrete symmetry in a gauge theory with fermions

Let `H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with canonical fermions on a finite lattice of any shape and
dimension, **on the untruncated link spaces**. Let there be finitely many gauge-invariant states
`Ψ_j` with energies in `[E₀, E₀ + δ]`, and let the gauge-invariant states that are orthogonal to
them have an energy of at least `E₀ + Δ`. Let `W` be the span of the `Ψ_j`, and let `A` be a
self-adjoint, gauge-invariant and even operator on the links and vertices `Y`, for example the
chiral condensate of a cell.

* `LGT.YangMills.IsLinkBasis.exists_localOrderParameter`: **there is a self-adjoint `Ã` that maps
  `W` to `W`, and for every `R` a self-adjoint, gauge-invariant and even operator `X` on the sites
  within `R` steps of `Y` with `‖Ã - X‖ ≤ ‖A‖ C e^{-c R^α}`.** The constants do not depend on the
  lattice, the masses and the electric couplings.
* `LGT.YangMills.IsLinkBasis.exists_penalty_cutoff`: **the penalty `λ (X - m)²` with a cutoff** of
  the heights of the links on which `X` acts. It is even, gauge invariant, bounded, constant on the
  states with a height above the cutoff, and at least `(λ / 2) (X - m)²`. In a state `w` of `W` with
  `Ã w = m w` its mean is at most `2 λ ‖Ã - X‖² + 3 λ y₀² · 16 q |Z| e^{-t (M₀ - m₀)}`.

**Hypotheses.** The gap above the `Ψ_j` is a hypothesis. In the second statement so is the bound
(M) of the heights: in every normalized state of `W` the height of every link on which `X` acts
exceeds `m₀` with probability at most `1/4`. These are the first steps of an area law for nearly
degenerate vacua, `docs/conjectures/degenerate_vacua.md`; the area law itself is not proved here.
-/

open ManyBody MeasureTheory SpectralFilter LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
  LGT.UniformTrotter
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions MatterSites MatterLattice

namespace MatterSites

/-! ### The net of the even operators -/

section Net

variable {V E κ m : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem isCommutantNet_evenNet (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) :
    (evenNet (E := E) κ t μ₀ r).IsCommutantNet :=
  letI := rankOrder r
  isCommutantNet_fermionNet _

theorem isOnSite_evenNet (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) (u : E ⊕ V → κ × m → ℝ) :
    IsOnSite (evenNet (E := E) κ t μ₀ r) fun k ↦ ∑ s, u s (k s) :=
  letI := rankOrder r
  isOnSite_fermionNet _ u

theorem isOnSite_latticeEnergy (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) (ev : κ → ℝ) (a : E → ℝ)
    (M : V → m → ℝ) : IsOnSite (evenNet (E := E) κ t μ₀ r) (latticeEnergy ev a M) := by
  have h1 : latticeEnergy ev a M = fun k : E ⊕ V → κ × m ↦ ∑ s,
      (Sum.elim (fun e x ↦ a e * ev x.1) fun x y ↦ M x y.2 : E ⊕ V → κ × m → ℝ) s (k s) := by
    funext k
    rw [Fintype.sum_sum_type]
    rfl
  rw [h1]
  exact isOnSite_evenNet t μ₀ r _

/-- The restriction to a set of configurations given by the states of the sites in `Z` is an even
operator on `Z`. -/
theorem cut_mem_evenNet (t : V → m → ℂ) (μ₀ : m) (r : V ↪ ℕ) {Z : Finset (E ⊕ V)}
    {B : Set (E ⊕ V → κ × m)}
    (hB : ∀ x x' : E ⊕ V → κ × m, (∀ s ∈ Z, x s = x' s) → (x ∈ B ↔ x' ∈ B)) :
    cut B ∈ (evenNet (E := E) κ t μ₀ r).region Z := by
  let _ := rankOrder r
  refine mulOp_mem_fermionRegion _ fun x x' h ↦ ?_
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hB x x' h).1 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h' ↦ hx ((hB x x' h).2 h')]

end Net

/-! ### Diagonal operators and the gauge transformations -/

section Diagonal

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {μ₀ : m} {o : κ}

/-- The signs of the idle factors commute with the restriction to any set of configurations. -/
theorem cut_idleSign (s : E ⊕ V) (B : Set (E ⊕ V → κ × m)) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut B (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) ψ) =
      extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s) (cut B ψ) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [extendL2_idleSign_apply]
  by_cases hk : k ∈ B
  · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, extendL2_idleSign_apply]
  · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hM : ∀ v, IsUnitaryMatter bm (matter v))
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T) {ev : κ → ℝ}
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hl hr hM hT hev

/-- **The phases of the electric energy and of the mass are gauge invariant.** -/
theorem isPhysicalOperator_phase (a : E → ℝ) {M : V → m → ℝ}
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (s : ℝ) : IsPhysicalOperator b bm Λ matter o μ₀ (phase (latticeEnergy ev a M) s) where
  gauge g := by
    refine commute_phase_of_cut_comm (fun c ψ ↦ ?_) s
    have h1 : {k : E ⊕ V → κ × m | latticeEnergy ev a M k = c} = {k | ∑ s,
        ((Sum.elim a 0 : E ⊕ V → ℝ) s * ev (k s).1 +
          (Sum.elim (fun _ _ ↦ 0) M : E ⊕ V → m → ℝ) s (k s).2) = c} := by
      ext k
      simp [latticeEnergy, Fintype.sum_sum_type]
    rw [h1]
    exact cut_gaugeL2 (Λ := Λ) (matter := matter) (bm := bm) hl hr hM hT hev
      (Sum.elim a 0) (Sum.elim (fun _ _ ↦ 0) M) hmass g c ψ
  idle s' := commute_phase_of_cut_comm (fun c ψ ↦ cut_idleSign s' _ ψ) s

/-- **A cutoff of the electric energies is gauge invariant.** -/
theorem isPhysicalOperator_cut {B : Set (E ⊕ V → κ × m)}
    (hB : ∀ k k' : E ⊕ V → κ × m, (∀ s, ev (k s).1 = ev (k' s).1) → (k ∈ B ↔ k' ∈ B)) :
    IsPhysicalOperator b bm Λ matter o μ₀ (cut B) where
  gauge g := ContinuousLinearMap.ext fun ψ ↦ (cut_box_gaugeL2 hl hr hM hT hev g hB ψ).symm
  idle s := ContinuousLinearMap.ext fun ψ ↦ (cut_idleSign s B ψ).symm

/-- **A function of the electric energies times a gauge-invariant state is gauge invariant.** The
function may be unbounded, if the product is square-summable. -/
theorem mem_physicalSubspace_of_height {Y : Type*} (f : κ → Y)
    (hf : ∀ k k', ev k = ev k' → f k = f k') (F : (E ⊕ V → Y) → ℝ) {ψ y : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) (hy : ∀ k, y k = F (fun s ↦ f (k s).1) * ψ k) :
    y ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ lp.ext (funext fun k ↦ ?_), fun k s hk ↦ by rw [hy, hψ.2 k s hk, mul_zero]⟩
  set B : Set (E ⊕ V → κ × m) := {k' | ∀ s, f (k' s).1 = f (k s).1} with hBdef
  have hkB : k ∈ B := fun _ ↦ rfl
  have hB : ∀ k k' : E ⊕ V → κ × m, (∀ s, ev (k s).1 = ev (k' s).1) → (k ∈ B ↔ k' ∈ B) :=
    fun k k' h ↦ forall_congr' fun s ↦ by rw [hf _ _ (h s)]
  have h1 : cut B y = (F (fun s ↦ f (k s).1) : ℂ) • cut B ψ := lp.ext (funext fun k' ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk' : k' ∈ B
    · rw [cut_apply_of_mem hk', cut_apply_of_mem hk', hy, funext hk']
    · rw [cut_apply_of_notMem hk', cut_apply_of_notMem hk', mul_zero])
  have h2 := cut_box_gaugeL2 (Λ := Λ) (matter := matter) (bm := bm) hl hr hM hT hev g hB
  calc gaugeL2 b bm Λ matter g y k = cut B (gaugeL2 b bm Λ matter g y) k := by
        rw [cut_apply_of_mem hkB]
    _ = ((F (fun s ↦ f (k s).1) : ℂ) • cut B (gaugeL2 b bm Λ matter g ψ)) k := by
        rw [h2, h1, map_smul, ← h2]
    _ = cut B y k := by rw [hψ.1 g, ← h1]
    _ = y k := cut_apply_of_mem hkB _

end Diagonal

/-! ### The heights and the terms -/

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {μ₀ : m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

omit [Fintype V] [Fintype E] in
theorem raisesBy_jwStringOn (I : Finset V) (s : E ⊕ V) :
    RaisesBy 𝐁 (fun k ↦ f (k s).1) 0 ((𝐒).jwStringOn τ I) := by
  induction I using Finset.induction_on with
  | empty => rw [GaugeSystem.jwStringOn_empty]; exact RaisesBy.one
  | insert a I ha ih =>
    rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha),
      GaugeSystem.jwStringOn_singleton]
    exact (raisesBy_matterAlg a _ s).mul ih

variable (h : IsFermionMatter bm matter τ q) (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
  (r : V ↪ ℕ)

include h hf

/-- **A plaquette without a repeated link and a hopping term raise the height of every site by at
most one.** -/
theorem height_le (hp : ∀ p, ((plaq p).2.steps.map Prod.fst).Nodup) (i : P ⊕ E) (s : E ⊕ V)
    {x y : E ⊕ V → κ × m} (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    f (x s).1 ≤ f (y s).1 + 1 := by
  classical
  let _ := rankOrder r
  rw [fermionCoupling, hermitianTerm, extendL2_ketL2_apply (h.isL2Bounded_smul_add hf r _ i)] at hxy
  have hloop : ∀ {v : V} (p : Λ.Path v v), (p.steps.map Prod.fst).Nodup →
      RaisesBy 𝐁 (fun k ↦ f (k s).1) 1 ((𝐒).wilsonLoop p) := fun p hp ↦
    .sum _ fun i _ ↦ (raisesBy_wilsonLine hf p s i i).mono <| by
      refine List.nodup_iff_count_le_one.1 ?_ s
      have h1 := hp.map (f := (Sum.inl : E → E ⊕ V)) Sum.inl_injective
      rwa [List.map_map] at h1
  have hhop : ∀ {v w : V} (p : Λ.Path v w), p.steps.length ≤ 1 →
      RaisesBy 𝐁 (fun k ↦ f (k s).1) 1 ((𝐒).fermionHopping τ p) := fun {v w} p hp ↦ by
    simp only [GaugeSystem.fermionHopping, dotProduct, Matrix.mulVec]
    refine RaisesBy.sum _ fun i _ ↦ ((((raisesBy_jwStringOn _ s).mul
      (raisesBy_matterAlg v _ s)).mul (RaisesBy.sum _ fun j _ ↦
        (raisesBy_wilsonLine hf p s i j).mul ((raisesBy_jwStringOn _ s).mul
          (raisesBy_matterAlg w _ s))))).mono ?_
    have h1 := (List.count_le_length (a := s)
      (l := p.steps.map fun t ↦ (Sum.inl t.1 : E ⊕ V))).trans_eq (List.length_map _)
    omega
  have key : RaisesBy 𝐁 (fun k ↦ f (k s).1) 1 (fermionTerm b bm Λ matter τ r plaq i) ∧
      RaisesBy 𝐁 (fun k ↦ f (k s).1) 1 (fermionTermAdjoint b bm Λ matter τ r plaq i) := by
    rcases i with p | e
    · refine ⟨hloop _ (hp p), hloop _ ?_⟩
      have h1 : ((plaq p).2.reverse.steps.map Prod.fst) =
          ((plaq p).2.steps.map Prod.fst).reverse := by
        rw [Lattice.Path.steps_reverse, List.map_reverse, List.map_map]
        rfl
      rw [h1]
      exact List.nodup_reverse.2 (hp p)
    · exact ⟨hhop _ (by simp [Lattice.Path.steps]), hhop _ (by simp [Lattice.Path.steps])⟩
  exact ((key.1.smul _).add (key.2.smul _)) y x hxy

end IsFermionMatter

end MatterSites

section Main

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
  (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ : ℝ}
  (hβ₀ : 0 ≤ β₀)

/-! ### The order parameter -/

include hb hT hTh hβ₀ in
/-- **The order parameter of nearly degenerate vacua, for a gauge theory without a cutoff.** For all
`β₀`, `k` and every filter of width `s` there are constants `C(N)` and `c > 0` with the following
property. On a finite lattice with plaquettes let `|β_p|, |t_e| ≤ β₀`, let the matter be canonical
fermions, let every term have at most `k` links and vertices, and let at most `k` terms contain a
given one. Let `H` have a gap `Δ` on the gauge-invariant states above finitely many states `Ψ_j`
with energies in `[E₀, E₀ + δ]`, `s < Δ - δ`, and let `W` be the span of the `Ψ_j`. Let `A` be
self-adjoint, gauge invariant and even on the links and vertices `Y`. Then there is a self-adjoint
operator `Ã` with

* `Ã W ⊆ W`, exactly;
* `⟨Ψ_i, Ã Ψ_j⟩ = g(E_i - E_j) ⟨Ψ_i, A Ψ_j⟩`, where `g` is the cutoff function of the filter,
  `g(0) = 1`;
* for every `R` there is a self-adjoint, gauge-invariant and even operator `X` on the sites of `Y`
  and of the terms that are reached from `Y` in fewer than `R` steps, with
  `‖Ã - X‖ ≤ ‖A‖ C(|Y|) e^{-c R^α}`.

The constants do not depend on the lattice, the number of the `Ψ_j`, the masses, the electric
couplings and the energies. **The gap above the `Ψ_j` is a hypothesis.** -/
theorem IsLinkBasis.exists_localOrderParameter {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    ∃ (C : ℕ → ℝ) (c' : ℝ), (∀ N, 0 ≤ C N) ∧ 0 < c' ∧
      ∀ {V E Pq J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq]
      [DecidableEq Pq] [Finite J] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ Δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ i, (fermionSites pl i).card ≤ k) →
      (∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ → s < Δ - δ →
      ∀ {Y : Finset (E ⊕ V)} {A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        A ∈ (evenNet (E := E) κ q μ₀ r).region Y → IsPhysicalOperator b bm Λ matter o μ₀ A →
        IsSelfAdjoint A →
        ∃ A' : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m), IsSelfAdjoint A' ∧
          ‖A'‖ ≤ filterL1 p s * ‖A‖ ∧
          (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), A' φ ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          (∀ i j, ⟪Ψ i, A' (Ψ j)⟫_ℂ = (spectralCutoff p s (En i - En j) : ℂ) * ⟪Ψ i, A (Ψ j)⟫_ℂ) ∧
          ∀ R : ℕ, ∃ X ∈ (evenNet (E := E) κ q μ₀ r).region
              (Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)),
            IsSelfAdjoint X ∧ IsPhysicalOperator b bm Λ matter o μ₀ X ∧
            ‖X‖ ≤ filterL1 p s * ‖A‖ ∧
            ‖A' - X‖ ≤ ‖A‖ * (C Y.card * Real.exp (-(c' * (R : ℝ) ^ kernelExponent p))) := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  set v : ℝ := 2 * β₀ * Fintype.card n with hv
  have hv0 : 0 ≤ v := by positivity
  refine ⟨fun N ↦ filterLocalityConst p s (2 * (N * k)) 1,
    filterLocalityRate p s (filterSpeed k k v) 1,
    fun N ↦ filterLocalityConst_nonneg p hs (by positivity) _,
    filterLocalityRate_pos hp hs (filterSpeed_pos hv0 k k) one_pos, ?_⟩
  intro V E Pq J _ _ _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ψ En E₀ δ Δ h hF hk hk' r hΨ hsΔ
    Y A hA hAp hAs
  -- the interaction in the net of the even operators
  let Φ : (evenNet (E := E) κ q μ₀ r).Interaction (fermionSites pl) :=
    ⟨fermionCoupling b bm Λ matter τ r pl β t, hF.fermionCoupling_mem_evenNet r hf⟩
  have hnorm (i) : ‖Φ.term i‖ ≤ v := by
    refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ i)).trans ?_
    have h1 := IsFermionMatter.norm_coupling_le (β := β) (t := t) h.plaquette_le h.hopping_le i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (Nat.cast_nonneg _)
  have hΦ : Φ.IsUniform k k v :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hf r i
      bound_nonneg := hv0
      norm_term_le := hnorm
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun x ↦ by
        rw [Set.ncard_eq_toFinset_card']
        refine le_trans (le_of_eq ?_) (hk' x)
        congr 1
        ext i
        simp
      card_le := hk }
  have hΦp (i) : IsPhysicalOperator b bm Λ matter o μ₀ (Φ.term i) :=
    ⟨fun g ↦ hF.commute_gaugeL2 hf r hl hr g i, fun x ↦ hF.commute_idleSign hf r o μ₀ x i⟩
  have hd : IsOnSite (evenNet (E := E) κ q μ₀ r) (latticeEnergy ev a M) :=
    isOnSite_latticeEnergy q μ₀ r ev a M
  have hphase (x) : IsPhysicalOperator b bm Λ matter o μ₀ (phase (latticeEnergy ev a M) x) :=
    isPhysicalOperator_phase hl hr h.unitary hT hb.casimir_eq a h.mass_invariant x
  have hfk := integrable_spectralKernel hp hs
  have hHsum : Φ.hamiltonianOn Finset.univ = ∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
      (fermionTermAdjoint b bm Λ matter τ r pl) β t i := rfl
  rw [← hHsum] at hΨ
  have hTs := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term Finset.univ
  have hTp : IsPhysicalOperator b bm Λ matter o μ₀ (Φ.hamiltonianOn Finset.univ) :=
    ⟨fun g ↦ Commute.sum_right _ _ _ fun i _ ↦ (hΦp i).gauge g,
      fun x ↦ Commute.sum_right _ _ _ fun i _ ↦ (hΦp i).idle x⟩
  have hgraph (j) := (mem_graph_diagonalAddFlow (d := latticeEnergy ev a M) hTs (x := Ψ j)
    (y := (En j : ℂ) • Ψ j)).2 fun x ↦ (hΨ.eigen j x).symm
  have hphys (F : Finset (Pq ⊕ E)) : IsPhysicalOperator b bm Λ matter o μ₀
      (localFilter (latticeEnergy ev a M) hΦ.isSelfAdjoint_term hfk F A) :=
    ⟨fun g ↦ commute_localFilter _ hfk (fun x ↦ (hphase x).gauge g) (fun i _ ↦ (hΦp i).gauge g)
      (hAp.gauge g), fun x ↦ commute_localFilter _ hfk (fun y ↦ (hphase y).idle x)
      (fun i _ ↦ (hΦp i).idle x) (hAp.idle x)⟩
  refine ⟨localFilter (latticeEnergy ev a M) hΦ.isSelfAdjoint_term hfk Finset.univ A,
    isSelfAdjoint_localFilter _ hfk _ hAs, norm_localFilter_le _ hfk _, fun φ hφ ↦ ?_,
    fun i j ↦ ?_, fun R ↦ ⟨localFilter (latticeEnergy ev a M) hΦ.isSelfAdjoint_term hfk
      (ball (fermionSites pl) Y R) A, ?_, isSelfAdjoint_localFilter _ hfk _ hAs, hphys _,
      norm_localFilter_le _ hfk _, ?_⟩⟩
  · exact hΨ.filter_mem (finite_energyBox (E := E) (V := V) (m := m) hb.finite) monotone_energyBox
      (exists_mem_energyBox hev) (fun j ψ hψ ↦
        cut_energyBox_mem_physicalSubspace hl hr h.unitary hT hb.casimir_eq j hψ) hTs
      (fun ψ hψ ↦ hTp.apply_mem hψ) (fun x ψ hψ ↦ (hphase x).apply_mem hψ) hp hs hsΔ
      (fun ψ hψ ↦ hAp.apply_mem hψ) hφ
  · exact UnitaryFlow.inner_filter_of_mem_graph _ hp hs A (hgraph i) (hgraph j)
  · exact localFilter_mem_region _ hfk (isCommutantNet_evenNet q μ₀ r) hd
      (fun i hi ↦ (Finset.subset_biUnion_of_mem (fermionSites pl) hi).trans
        Finset.subset_union_right) Finset.subset_union_left hA
  · exact norm_filter_sub_localFilter_le hΦ hd hA (Finset.subset_univ _) hp hs

/-! ### The penalty with a cutoff of the heights -/

omit [Finite m] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The terms with fermions leave the other sites unchanged** and raise the heights by at most
one, with their Jordan–Wigner strings. -/
theorem MatterSites.IsFermionMatter.isHeightInteraction {V E Pq : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype Pq] [Nonempty κ] {Λ : Lattice V E}
    {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {β : Pq → ℂ}
    {t : E → ℂ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {f : κ → ℕ}
    (hF : IsFermionMatter bm matter τ q) (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hβ : ∀ p, ‖β p‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ β₀)
    (hk' : ∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k)
    (hnodup : ∀ p, ((pl p).2.steps.map Prod.fst).Nodup) (_hβ₀ : 0 ≤ β₀) (μ₀ : m) :
    IsHeightInteraction (fermionCoupling b bm Λ matter τ r pl β t) (fermionSites pl)
      (fun x : κ × m ↦ f x.1) (2 * β₀ * Fintype.card n) k where
  apply_eq_zero i {_ _} := (isSiteNet_evenNet (E := E) (κ := κ) q μ₀ r).apply_eq_zero
    (hF.fermionCoupling_mem_evenNet r hf i)
  isSelfAdjoint i := hF.isSelfAdjoint hf r i
  norm_le i := by
    refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ i)).trans ?_
    have h1 := IsFermionMatter.norm_coupling_le (β := β) (t := t) hβ ht i
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (Nat.cast_nonneg _)
  card_le := hk'
  raises i s N ψ := by
    classical
    set U : Set (E ⊕ V → κ × m) := {x | N < f (x s).1}
    set U' : Set (E ⊕ V → κ × m) := {x | f (x s).1 < N}
    have key : cut U ∘L fermionCoupling b bm Λ matter τ r pl β t i ∘L cut U' = 0 :=
      ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
        change cut U (fermionCoupling b bm Λ matter τ r pl β t i (cut U' (ketL2 y))) x = 0
        by_cases hx : x ∈ U
        · rw [cut_apply_of_mem hx]
          by_cases hy : y ∈ U'
          · have h1 : cut U' (ketL2 y) = ketL2 y := lp.ext (funext fun z ↦ by
              by_cases hz : z ∈ U'
              · rw [cut_apply_of_mem hz]
              · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right]
                rintro rfl
                exact hz hy)
            rw [h1]
            by_contra h0
            have h2 := hF.height_le hf r hnodup i s h0
            have h3 : N < f (x s).1 := hx
            have h4 : f (y s).1 < N := hy
            omega
          · have h1 : cut U' (ketL2 y) = 0 := lp.ext (funext fun z ↦ by
              by_cases hz : z ∈ U'
              · rw [cut_apply_of_mem hz, ketL2_apply, ite_eq_right]
                · rfl
                · rintro rfl
                  exact hy hz
              · rw [cut_apply_of_notMem hz]
                rfl)
            rw [h1, map_zero]
            rfl
        · exact cut_apply_of_notMem hx _)
    exact DFunLike.congr_fun key ψ

include hb hT hTh hβ₀ in
/-- **The penalty for an order parameter, with a cutoff of the electric energies.** For all `β₀`,
`k` and `Δ > 0` there are `C₀ > 0` and a rate `t₀ > 0` with the following property. Let the lattice,
the couplings and the low states `Ψ_j`, `q` in number, be as in
`LGT.YangMills.IsLinkBasis.exists_localOrderParameter`, let no plaquette contain a link twice, and
let `δ ≤ Δ / 4`. Let `X` be a self-adjoint, gauge-invariant and even operator on the sites `Z`, `m₁`
a real number, `y₀ ≥ ‖X - m₁‖` and `λ ≥ 0`. Let `Q` be the projection onto the states with
`ev(k_s) ≤ C₀ M₀²` for all `s` in `Z`. Then `h = λ (Q (X - m₁)² Q + y₀² (1 - Q))` is a self-adjoint,
gauge-invariant and even operator on `Z` with

* `‖h‖ ≤ λ y₀²`, `h` commutes with `Q`, and `h = λ y₀²` on the range of `1 - Q`;
* `⟨x, h x⟩ ≥ (λ / 2) ‖(X - m₁) x‖²`, whatever `M₀`;
* `⟨w, h w⟩ ≤ 2 λ ‖(X - m₁) w‖² + 3 λ y₀² |Z| 16 q e^{-t₀ (M₀ - m₀)}` for the normalized `w` in the
  span `W` of the `Ψ_j`, if in every normalized state of `W` the energy `ev(k_e)` of every link `e`
  in `Z` exceeds `C₀ m₀²` with probability at most `1/4`.

The constants do not depend on the lattice, the masses and the electric couplings. **The gap above
the `Ψ_j` and the bound of the electric energies are hypotheses.** -/
theorem IsLinkBasis.exists_penalty_cutoff {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧
      ∀ {V E Pq J : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq]
      [Fintype J] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ x, (Finset.univ.filter fun i ↦ x ∈ fermionSites pl i).card ≤ k) →
      (∀ p, ((pl p).2.steps.map Prod.fst).Nodup) → ∀ r : V ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ → δ ≤ Δ / 4 →
      ∀ {Z : Finset (E ⊕ V)} {X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        X ∈ (evenNet (E := E) κ q μ₀ r).region Z → IsSelfAdjoint X →
        IsPhysicalOperator b bm Λ matter o μ₀ X → ∀ {m₁ y₀ lam : ℝ}, 0 ≤ lam →
        ‖X - (m₁ : ℂ) • 1‖ ≤ y₀ → ∀ M₀ : ℕ,
        let Q := cut {x : E ⊕ V → κ × m | ∀ s ∈ Z, ev (x s).1 ≤ C₀ * M₀ ^ 2}
        let h := cutPenalty lam y₀ (X - (m₁ : ℂ) • 1) Q
        (h ∈ (evenNet (E := E) κ q μ₀ r).region Z ∧ IsSelfAdjoint h ∧
          IsPhysicalOperator b bm Λ matter o μ₀ h) ∧
        (‖h‖ ≤ lam * y₀ ^ 2 ∧ Commute Q h ∧
          h * (1 - Q) = ((lam * y₀ ^ 2 : ℝ) : ℂ) • (1 - Q)) ∧
        (∀ x, lam / 2 * ‖(X - (m₁ : ℂ) • 1) x‖ ^ 2 ≤ (⟪x, h x⟫_ℂ).re) ∧
        ∀ m₀ : ℕ, (∀ e, .inl e ∈ Z → ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
            ‖cut {x : E ⊕ V → κ × m | C₀ * m₀ ^ 2 < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4) →
          ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → (⟪w, h w⟫_ℂ).re ≤
            2 * lam * ‖(X - (m₁ : ℂ) • 1) w‖ ^ 2 + 3 * lam * y₀ ^ 2 *
              (Z.card * (16 * Fintype.card J * Real.exp (-(t₀ * (M₀ - m₀))))) := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨t₀, ht₀, H⟩ := exists_norm_cut_height_sq_le_of_isGappedGroundSpaceOn
    (τ := 2 * β₀ * Fintype.card n) (by positivity) k hΔ
  refine ⟨C₀, t₀, hC₀, ht₀, ?_⟩
  intro V E Pq J _ _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ψ En E₀ δ h hF hk' hnodup r hΨ hδ
    Z X hX hXs hXp m₁ y₀ lam hlam hy M₀ Q hp
  set B : Set (E ⊕ V → κ × m) := {x | ∀ s ∈ Z, ev (x s).1 ≤ C₀ * M₀ ^ 2} with hBdef
  have hYs : IsSelfAdjoint (X - (m₁ : ℂ) • 1) :=
    hXs.sub ((show IsSelfAdjoint (m₁ : ℂ) from Complex.conj_ofReal m₁).smul (IsSelfAdjoint.one _))
  have hQs : IsSelfAdjoint Q := isSelfAdjoint_cut B
  have hQQ : Q * Q = Q := ContinuousLinearMap.ext fun ψ ↦ by
    change cut B (cut B ψ) = cut B ψ
    rw [cut_cut, Set.inter_self]
  have hone : IsPhysicalOperator b bm Λ matter o μ₀ (X - (m₁ : ℂ) • 1) :=
    ⟨fun g ↦ (hXp.gauge g).sub_right ((Commute.one_right _).smul_right _),
      fun s ↦ (hXp.idle s).sub_right ((Commute.one_right _).smul_right _)⟩
  have hQp : IsPhysicalOperator b bm Λ matter o μ₀ Q :=
    isPhysicalOperator_cut hl hr h.unitary hT hb.casimir_eq fun x x' hx ↦
      forall₂_congr fun s _ ↦ by rw [hx s]
  have hQm : Q ∈ (evenNet (E := E) κ q μ₀ r).region Z :=
    cut_mem_evenNet q μ₀ r fun x x' hx ↦ forall₂_congr fun s hs ↦ by rw [hx s hs]
  refine ⟨⟨cutPenalty_mem (sub_mem hX (Subalgebra.smul_mem _ (one_mem _) _)) hQm,
    isSelfAdjoint_cutPenalty hYs hQs, fun g ↦ Commute.cutPenalty (hone.gauge g) (hQp.gauge g),
      fun s ↦ Commute.cutPenalty (hone.idle s) (hQp.idle s)⟩,
    ⟨norm_cutPenalty_le hYs hQs hQQ hlam hy, commute_cutPenalty hQQ, cutPenalty_mul_one_sub hQQ⟩,
    le_inner_cutPenalty hYs hQs hQQ hlam hy, fun m₀ hm₀ w hw hw1 ↦ ?_⟩
  refine (inner_cutPenalty_le hYs hQs hQQ hlam hy w).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  -- the probability of a height above the cutoff
  set f : κ → ℕ := fun x ↦ casimirHeight C₀ (ev x) with hfdef
  have hflt : ∀ (N : ℕ) (x : κ), N < f x ↔ C₀ * N ^ 2 < ev x := fun N x ↦
    not_iff_not.1 (by rw [not_lt, not_lt]; exact casimirHeight_le_iff hC₀)
  have hwK : w ∈ physicalSubspace b bm Λ matter o μ₀ := by
    have h1 : Submodule.span ℂ (Set.range Ψ) ≤ physicalSubspace b bm Λ matter o μ₀ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hΨ.mem j
    exact h1 hw
  have hfin (N : ℕ) : {x : κ × m | f x.1 ≤ N}.Finite :=
    ((finite_casimirHeight_le hD hU hT hC₀ hb.casimir_eq N).prod Set.finite_univ).subset
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  have htail : ∀ s ∈ Z, ‖cut {x : E ⊕ V → κ × m | M₀ < f (x s).1} w‖ ^ 2 ≤
      16 * Fintype.card J * Real.exp (-(t₀ * (M₀ - m₀))) := fun s hs ↦ by
    rcases s with e | y
    · refine H (f := fun x : κ × m ↦ f x.1) (hF.isHeightInteraction bm k hf r h.plaquette_le
        h.hopping_le hk' hnodup hβ₀ μ₀) hfin hΨ hδ (fun F ψ y hψ hy ↦ ?_) (.inl e) m₀
        (fun w hw hw1 ↦ ?_) M₀ w hw hw1
      · exact mem_physicalSubspace_of_height hl hr h.unitary hT hb.casimir_eq f
          (fun x x' hx ↦ by simp only [hfdef, hx]) F hψ hy
      · have h1 := hm₀ e hs w hw hw1
        simpa only [hflt] using h1
    · -- the idle factor of a vertex is in its vacuum
      have h1 : cut {x : E ⊕ V → κ × m | M₀ < f (x (.inr y)).1} w = 0 :=
        lp.ext (funext fun x ↦ by
          by_cases hx : x ∈ {x : E ⊕ V → κ × m | M₀ < f (x (.inr y)).1}
          · rw [cut_apply_of_mem hx]
            refine hwK.2 x (.inr y) fun h2 ↦ ?_
            have h3 : (x (.inr y)).1 = o := by
              by_contra h4
              have h5 : idleValue o μ₀ (.inr y) x = -1 := by
                simp [idleValue, h4]
              rw [h5] at h2
              norm_num at h2
            have h6 : M₀ < f (x (.inr y)).1 := hx
            rw [hflt, h3, hb.ev_vacuum] at h6
            exact absurd h6 (not_lt.2 (by positivity))
          · exact cut_apply_of_notMem hx _)
      rw [h1, norm_zero, zero_pow two_ne_zero]
      positivity
  have h1 : w - Q w = cut Bᶜ w := sub_cut_apply B w
  rw [h1]
  refine (norm_sq_cut_le_sum (L := {s // s ∈ Z})
    (S := fun s ↦ {x : E ⊕ V → κ × m | M₀ < f (x s.val).1}) (fun x hx ↦ ?_) w).trans ?_
  · by_contra h2
    push Not at h2
    refine hx fun s hs ↦ not_lt.1 fun h3 ↦ h2 ⟨s, hs⟩ ?_
    exact (hflt M₀ _).2 h3
  · refine (Finset.sum_le_sum fun s _ ↦ htail s.val s.property).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end Main

end YangMills

end LGT

end
