/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FillingGapTorus
import LGTLean.Examples.FillingIndexTorus
import LGTLean.Examples.MassiveVacuumTorus
import LGTLean.Examples.MasslessVacuaSquare
import LGTLean.Reduction.SubspaceGroundEnergy
import LGTLean.Reduction.TwoVacua

/-!
# The area law for quarks with a small mass on the square torus at strong coupling

The Kogut–Susskind Hamiltonian `H` of `SU(N)`, `N ≥ 3`, with one species of staggered fermions of a
mass `m > 0` on the `L × L` torus, `L` even, without a truncation of the links, at strong coupling
and fixed lattice spacing.

* `LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus`:
  `H` has one or two low states and a gap above
  them, and every normalized state in their span satisfies the area law, in particular **every
  ground state**. The gap and the constant of the area law depend neither on `L` nor on `m`, for
  `0 < m ≤ x₀ θ`.

There is no hypothesis on the low states. The two cases differ by the energy `m N L²` of the wrong
filling of the sublattices. If it is larger than a constant, the ground state is unique with a
uniform gap. If it is smaller, there are two nearly degenerate states, and the density of the
fermions at a vertex is an order parameter, as for massless quarks
(`LGTLean/Examples/MasslessVacuaSquare.lean`).
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions MatterLattice

section AreaLaw

/-- The staggered mass satisfies the conditions on the couplings. -/
theorem isBoundedLatticeMatter_staggeredEnergy {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {V E P : Type*} [DecidableEq V] [Fintype V] {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
    {a B m m₁ : ℝ} (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (hm : 0 ≤ m) (hm₁ : m ≤ m₁) :
    IsBoundedLatticeMatter (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D)
      (fun _ : E ↦ a) β t (staggeredEnergy n m s) a a B (m₁ * Fintype.card n) where
  le_electric _ := le_rfl
  electric_le _ := le_rfl
  plaquette_le := hβ
  hopping_le := ht
  mass_le v S := by
    have h1 : (S.card : ℝ) ≤ Fintype.card n := by exact_mod_cast S.card_le_univ
    have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    rw [staggeredEnergy, abs_mul, abs_of_nonneg hm]
    refine mul_le_mul hm₁ ?_ (abs_nonneg _) (hm.trans hm₁)
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg h2]; exact h1
  unitary := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  mass_invariant v g := by
    have h1 := (isNumberedMatter_fock (V := V) (D := D)).commute_charge_diagonalEnd
      (fun k ↦ m * if s v then (Fintype.card n : ℝ) - k else k) v g
    exact h1

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [Nonempty n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The bound of the electric energies of the links, in the normalized states of the span of `Ψ`. -/
def HasElectricBound {V E J : Type*} (ev : κ → ℝ) (Ψ : J → ConfigL2 (E ⊕ V) (κ × Finset n))
    (ε : ℝ) : Prop :=
  ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 → ∀ e,
    Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
      ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ ε

/-- **The area law for one low state**, with a mass. -/
theorem IsLinkBasis.exists_areaLaw_one_mass (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hb : IsLinkBasis μ hD hU T b ev o c) {a B Δ : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hΔ : 0 < Δ) (εE m₁ : ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ} {s : ZMod L × ZMod L → Bool}
        {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ)
        {Ψ : Unit → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)}
        {En : Unit → ℝ} {E₀ : ℝ},
      (∀ e, ‖t e‖ ≤ B) → (∀ p, ‖β p‖ ≤ B) → 0 ≤ m → m ≤ m₁ →
      IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
          (fun _ ↦ FermionFock.matter D) o ∅)
        (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
        (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ En E₀ 0 Δ →
      HasElectricBound ev Ψ εE →
      ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) n) r w
            (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b')) := by
  obtain ⟨S, δ₀, hS, hδ₀, HA⟩ := hb.exists_fermionEntropy_le_vacua_torus
    (M₁ := m₁ * Fintype.card n) hT hTh (FermionFock.basis n) ∅ ha le_rfl hB hΔ one_pos 0 0 εE 1
  refine ⟨S, hS, ?_⟩
  intro L _ hL t β s m r Ψ En E₀ ht hβ hm hm₁ h1 h2
  refine HA (L := L) hL (J := Unit) (isBoundedLatticeMatter_staggeredEnergy hU hβ ht hm hm₁)
    (MatterLattice.isFermionMatter_fock_lattice hU) r h1 hδ₀.le (by simp)
    (fun e w hw ↦ mean_le_mul_norm_sq (W := Submodule.span ℂ (Set.range Ψ)) (w := w)
      (g := fun x ↦ ev (x (.inl e)).1)
      (fun φ hφ hφ1 ↦ h2 φ hφ hφ1 e) hw) (Y := ∅) (A := 0) Finset.card_empty (by simp)
    (Subalgebra.zero_mem _) ⟨fun _ ↦ Commute.zero_right _, fun _ ↦ Commute.zero_right _⟩
    (IsSelfAdjoint.zero _) (by simp) (v := Ψ) (mv := fun _ ↦ 0) h1.orthonormal rfl (by simp)
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- **The area law for two low states that the density tells apart**, with a mass. -/
theorem IsLinkBasis.exists_areaLaw_two_mass (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hb : IsLinkBasis μ hD hU T b ev o c) {a B Δ : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hΔ : 0 < Δ) (εE m₁ : ℝ) :
    ∃ S δ₀ : ℝ, 0 ≤ S ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ} {s : ZMod L × ZMod L → Bool}
        {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ)
        {Ψ : Bool → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)}
        {En : Bool → ℝ} {E₀ δ : ℝ},
      (∀ e, ‖t e‖ ≤ B) → (∀ p, ‖β p‖ ≤ B) → 0 ≤ m → m ≤ m₁ →
      IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
          (fun _ ↦ FermionFock.matter D) o ∅)
        (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy n m s))
        (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ En E₀ δ Δ →
      δ ≤ δ₀ → HasElectricBound ev Ψ εE →
      (∀ f, ∃ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 ∧
        ∀ v, ∑' x, defect (fun v ↦ s v ^^ f) v x * ‖w x‖ ^ 2 ≤ 1 / 4 * Fintype.card n) →
      ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
        ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) n) r w
            (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b')) := by
  obtain ⟨S, δ₀, hS, hδ₀, HA⟩ := hb.exists_fermionEntropy_le_vacua_torus_pair
    (M₁ := m₁ * Fintype.card n) hT hTh (FermionFock.basis n) ∅ ha le_rfl hB hΔ one_half_pos 1 0 εE
  refine ⟨S, δ₀, hS, hδ₀, ?_⟩
  intro L _ hL t β s m r Ψ En E₀ δ ht hβ hm hm₁ h1 hδ h2 h3
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  let v : ZMod L × ZMod L := 0
  -- the density in a vector near a filling
  have hdens : ∀ w : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n),
      ‖w‖ = 1 → ∀ f, ∑' x, defect (fun v ↦ s v ^^ f) v x * ‖w x‖ ^ 2 ≤ 1 / 4 * Fintype.card n →
      ((s v ^^ f) = true → 3 / 4 ≤ (⟪w, densityOp n κ _ v w⟫_ℂ).re) ∧
        ((s v ^^ f) = false → (⟪w, densityOp n κ _ v w⟫_ℂ).re ≤ 1 / 4) := by
    intro w hw f hf
    have h4 := (hasSum_diagonal_inner (densityOp_apply v) w).tsum_eq
    have h5 : Summable fun x ↦ defect (fun v ↦ s v ^^ f) v x * ‖w x‖ ^ 2 :=
      summable_mul_of_bounded (fun x ↦ by
        rw [abs_of_nonneg (defect_nonneg v x)]; exact defect_le v x) w
    have h6 : (Fintype.card n : ℝ)⁻¹ *
        ∑' x, defect (fun v ↦ s v ^^ f) v x * ‖w x‖ ^ 2 ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ hN0]; linarith
    rw [← h4]
    constructor <;> intro h7
    · have h8 : ∑' x, ((x (.inr v)).2.card / Fintype.card n : ℝ) * ‖w x‖ ^ 2 =
          1 - (Fintype.card n : ℝ)⁻¹ *
            ∑' x, defect (fun v ↦ s v ^^ f) v x * ‖w x‖ ^ 2 := by
        rw [← tsum_mul_left, ← one_pow 2, ← hw, ← tsum_norm_sq,
          ← (FluxTail.summable_norm_sq w).tsum_sub (h5.mul_left _)]
        refine tsum_congr fun x ↦ ?_
        rw [defect, ite_eq_left h7]
        field_simp
        ring
      rw [h8]; linarith
    · refine (le_of_eq ?_).trans h6
      rw [← tsum_mul_left]
      refine tsum_congr fun x ↦ ?_
      rw [defect, ite_eq_right (by rw [h7]; exact Bool.false_ne_true)]
      ring
  obtain ⟨w₁, hw₁, hw₁1, h4⟩ := h3 (!s v)
  obtain ⟨w₂, hw₂, hw₂1, h5⟩ := h3 (s v)
  have h6 := (hdens w₁ hw₁1 _ (h4 v)).1 (by cases s v <;> rfl)
  have h7 := (hdens w₂ hw₂1 _ (h5 v)).2 (by cases s v <;> rfl)
  exact HA (L := L) hL (J := Bool) (isBoundedLatticeMatter_staggeredEnergy hU hβ ht hm hm₁)
    (MatterLattice.isFermionMatter_fock_lattice hU) r h1 hδ (by simp)
    (fun e w hw ↦ mean_le_mul_norm_sq (W := Submodule.span ℂ (Set.range Ψ)) (w := w)
      (g := fun x ↦ ev (x (.inl e)).1)
      (fun φ hφ hφ1 ↦ h2 φ hφ hφ1 e) hw) (Finset.card_singleton _)
    (fun s hs s' hs' ↦ by
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs']
      exact ⟨.nil _, le_rfl⟩)
    (densityOp_mem_evenNet _ r v) (isPhysicalOperator_densityOp hl hr hU v)
    (isSelfAdjoint_mulOp _ 1 (abs_density_le v)) (norm_densityOp_le v) hw₁ hw₂ hw₁1 hw₂1
    (by linarith)

end AreaLaw

/-- One gapped ground state as a space of low states. -/
theorem isGappedGroundSpaceOn_unit {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) :
    IsGappedGroundSpaceOn K d T (fun _ : Unit ↦ Ω) (fun _ ↦ E₀) E₀ 0 Δ :=
  ⟨fun _ ↦ h.mem, ⟨fun _ ↦ h.norm_eq_one, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩,
    fun _ ↦ h.eigen, fun _ ↦ le_rfl, fun _ ↦ by rw [add_zero],
    fun y hy hf h0 ↦ h.gap y hy hf (h0 ())⟩

/-- **A gauge-invariant eigenvector whose energy is not larger than those of the low states** is a
combination of them, if there is a gap above them. -/
theorem IsLinkBasis.mem_span_of_low_eigen {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    [Nontrivial (Fin N)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
      (fundamentalCasimir (Fin N))) (hT : IsColourBasis T) {L : ℕ} [NeZero L] {a : ℝ}
    {M : ZMod L × ZMod L → Finset (Fin N) → ℝ}
    {Hint : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N))}
    {J : Type} [Fintype J] [hJ : Nonempty J]
    {Ψ : J → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N))}
    {En : J → ℝ} {E₀ δ Δ : ℝ} (hΔ : 0 < Δ)
    (h : IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      (latticeEnergy ev (fun _ ↦ a) M) Hint Ψ En E₀ δ (δ + Δ)) :
    ∀ Ω ∈ physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅, ∀ E : ℝ, (∀ j, E ≤ En j) →
      (∀ x, latticeEnergy ev (fun _ ↦ a) M x * Ω x + Hint Ω x = E * Ω x) →
      Ω ∈ Submodule.span ℂ (Set.range Ψ) := by
  intro Ω hΩ E hE heig
  obtain ⟨j₀⟩ := hJ
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact (fundamentalCasimir_pos (n := Fin N)).le.trans (hb.le_ev k hk)
  exact h.mem_span_of_eigen (finite_energyBox (E := (ZMod L × ZMod L) × Bool)
    (V := ZMod L × ZMod L) (m := Finset (Fin N)) hb.finite) monotone_energyBox
    (exists_mem_energyBox hev) (fun B ψ hψ ↦ cut_energyBox_mem_physicalSubspace
      (fun g ↦ (hb.isAdjoint_translations g).1)
      (fun g ↦ (hb.isAdjoint_translations g).2) (MatterLattice.isFermionMatter_fock_lattice
        (V := ZMod L × ZMod L) (specialUnitaryHom_mem (n := Fin N))).unitary hT
      hb.casimir_eq B hψ) hΩ
    ((hE j₀).trans_lt ((h.energy_le j₀).trans_lt (by linarith))) heig

/-- **The area law for lattice gauge theory with quarks of a small mass**, on the square torus at
strong coupling. Let `N ≥ 3`, and let `b` be a basis as in `LGT.YangMills.IsQuarkLinkBasis`. For
all `K ≥ 1` there is `x₀ > 0` with the following property. For all `a > 0`
and `0 < θ ≤ x₀ a` there are `S ≥ 0`, `Δ > 0` and `L₀`, such that for every even `L ≥ L₀`, every
two-colouring `s` of the torus, **every mass `0 < m ≤ x₀ θ`**, all real hopping amplitudes with
`|t_e| = θ` and all real coefficients of the plaquettes with `|β_p| ≤ K θ`, the Hamiltonian with the
staggered mass `m` (`LGT.YangMills.staggeredEnergy`) and without truncation has

* one or two orthonormal low eigenvectors on the gauge-invariant states, and all other energies are
  at least `Δ` above theirs;
* in every normalized state of their span, for every `a' × b'` rectangle, an entropy of the fermions
  at its vertices and of the links that begin there of at most `S (a' + b')`;
* this bound in every normalized gauge-invariant eigenvector whose energy is not larger than those
  of the low states, in particular in every ground state.

`S`, `Δ` and `L₀` depend on `a` and `θ` as well, but `S` and `Δ` depend neither on `L` nor on `m`,
and `L₀` does not depend on `m`. For a mass of the other sign take the other two-colouring. -/
theorem IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) :
    ∀ {K : ℝ}, 1 ≤ K → ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
      ∃ (S Δ : ℝ) (L₀ : ℕ), 0 ≤ S ∧ 0 < Δ ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
          {s : ZMod L × ZMod L → Bool} {m : ℝ} (r : ZMod L × ZMod L ↪ ℕ),
        (∀ e, s ((squareTorus L).dst e) = !s ((squareTorus L).src e)) → 0 < m → m ≤ x₀ * θ →
        (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) →
        (∀ p, ‖β p‖ ≤ K * θ) →
        ∀ F, F = physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ →
        ∀ Hint, Hint = ∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i →
        ∃ (J : Type) (_ : Fintype J)
          (Ψ : J → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N)))
          (En : J → ℝ) (E₀ δ : ℝ),
          1 ≤ Fintype.card J ∧ Fintype.card J ≤ 2 ∧
          IsGappedGroundSpaceOn F
            (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s)) Hint Ψ En E₀ δ (δ + Δ) ∧
          (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
            ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
              fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) (Fin N)) r w
                (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b'))) ∧
          ∀ Ω ∈ F, ‖Ω‖ = 1 → ∀ E : ℝ, (∀ j, E ≤ En j) →
            (∀ x, latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s) x * Ω x + Hint Ω x =
              E * Ω x) →
            ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
              fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) (Fin N)) r Ω
                (torusRectangle s a' b') ≤ ENNReal.ofReal (S * (a' + b')) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hb := hq.isLinkBasis
  have H := hq.exists_lowStates_specialUnitary_mass hN hT
  intro K hK
  obtain ⟨x₀, n₀, hx₀, H⟩ := H (3 * (4 + 2 * 4)) ((4 + 1) * (3 * 4)) 3 (w := 4) (ε := 1 / 4)
    (by norm_num) hK (by norm_num) (by norm_num)
  refine ⟨x₀, hx₀, fun {a θ} ha hθ hθa ↦ ?_⟩
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨j, hj⟩ : ∃ j, j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) := ⟨_, rfl⟩
  have hj0 : 0 < j := by rw [hj]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * N * j := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  -- the constants of the two cases
  obtain ⟨S₂, δ₀, hS₂, hδ₀, H₂⟩ := hb.exists_areaLaw_two_mass hT hTh (Δ := (1 - 1 / 4) * W) ha
    (B := K * θ) (by positivity) (by positivity) (1 / 4) (x₀ * θ)
  obtain ⟨q, hq⟩ : ∃ q, q = min (W / 32) (δ₀ / 4) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_min (by positivity) (by positivity)
  have hqW : q ≤ W / 32 := hq.trans_le (min_le_left _ _)
  have hqδ : q ≤ δ₀ / 4 := hq.trans_le (min_le_right _ _)
  obtain ⟨S₁, hS₁, H₁⟩ := hb.exists_areaLaw_one_mass hT hTh (Δ := 3 / 4 * q) ha
    (B := K * θ) (by positivity) (by positivity) (1 / 4) (x₀ * θ)
  obtain ⟨n₁, hn₁⟩ := exists_volume 3 (w := q / (8 * j)) (by positivity)
  refine ⟨max S₁ S₂, 3 / 4 * q, max (max n₀ n₁) 2, hS₁.trans (le_max_left _ _), by positivity, ?_⟩
  intro L _ hLeven hL t β s m r hs hm hmθ ht hteq hβ hβle F hF Hint hHint
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hLn : max n₀ n₁ ≤ L ^ 2 :=
    ((le_max_left _ _).trans hL).trans (Nat.le_self_pow two_ne_zero L)
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  have hcardV : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by simp [ZMod.card, sq]
  have hcard : Fintype.card ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) =
      3 * Fintype.card (ZMod L × ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod _ Bool, Fintype.card_bool]; ring
  have hsq := isSquareLattice_squareTorus hL2
  have hz : ∀ s, (Finset.univ.filter fun i ↦ s ∈ fermionSites (squareTorusPlaquettes L) i).card ≤
      4 := fun s ↦ card_filter_fermionSites_squareTorus_le s
  have hl4 : ∀ p, (squareTorusPlaquettes L p).2.links.card = 4 := fun p ↦ by
    rw [Lattice.Path.links_eq_toFinset_linkList]
    exact (List.toFinset_card_of_nodup (hsq.nodup p)).trans rfl
  obtain ⟨hone, htwo⟩ := H (Λ := squareTorus L) (plaq := squareTorusPlaquettes L) (β := β) (t := t)
    (s := s) r (((le_max_left _ _).trans hLn).trans_eq hcardV.symm) hcard hs
    (connected_squareTorus hL2) hsq.nodup (fun _ ↦ rfl)
    (fun p ↦ by rw [hl4]; omega) (fun p p' ↦ links_squareTorusPlaquettes_injective hL2)
    (card_quarkSites_le hz fun p ↦ (hl4 p).le) (card_filter_quarkSites_le hz)
    (fun m hm h0 h1 ↦ four_le_sum_wallEnergy_squareTorus hL2 (by omega) hs hm h0 h1)
    ha hθ hθa hm hmθ ht hteq hβ hβle hj
  rw [← hF, ← hHint, ← hW] at hone htwo
  have hV0 : (0 : ℝ) < (Fintype.card (ZMod L × ZMod L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hvol := hn₁ (L ^ 2) ((le_max_right _ _).trans hLn)
  rw [← hcardV, show -(1 / 2 * (Fintype.card (ZMod L × ZMod L) : ℝ)) =
    -(Fintype.card (ZMod L × ZMod L) / 2) by ring, le_div_iff₀ (by positivity)] at hvol
  generalize (Fintype.card (ZMod L × ZMod L) : ℝ) = Vn at hone htwo hvol hV0
  have hteq' : ∀ e, ‖t e‖ ≤ K * θ := fun e ↦ (hteq e).trans_le (le_mul_of_one_le_left hθ.le hK)
  have hSle : ∀ S', S' ≤ max S₁ S₂ → ∀ a' b' : ℕ,
      ENNReal.ofReal (S' * (a' + b')) ≤ ENNReal.ofReal (max S₁ S₂ * (a' + b')) := fun S' h a' b' ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by positivity))
  -- a ground state lies in the span of the low states
  have hlast : ∀ {J : Type} [Fintype J] {Ψ : J → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕
      ZMod L × ZMod L) (κ × Finset (Fin N))} {En : J → ℝ} {E₀ δ : ℝ}, 1 ≤ Fintype.card J →
      IsGappedGroundSpaceOn F
        (latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s)) Hint Ψ En E₀ δ
          (δ + 3 / 4 * q) →
      ∀ Ω ∈ F, ∀ E : ℝ, (∀ j, E ≤ En j) →
        (∀ x, latticeEnergy ev (fun _ ↦ a) (staggeredEnergy (Fin N) m s) x * Ω x + Hint Ω x =
          E * Ω x) → Ω ∈ Submodule.span ℂ (Set.range Ψ) := by
    intro J _ Ψ En E₀ δ hJ h
    have : Nonempty J := Fintype.card_pos_iff.1 hJ
    subst hF
    exact hb.mem_span_of_low_eigen hT (show 0 < 3 / 4 * q by positivity) h
  rcases le_total (m * N * Vn) q with hcase | hcase
  · -- two low states
    obtain ⟨Ψ, En, E₀, h1, h2, h3⟩ := htwo (by linarith)
    have hsplit : (1 + 1 / 4) * (m * N * Vn) + 6 * ((3 : ℕ) * Vn) * Real.exp (-(Vn / 2)) * j ≤
        3 / 2 * q := by linarith
    have h1' := h1.mono hsplit le_rfl
    have harea := H₂ L hL2 (s := s) r hteq' hβle hm.le hmθ
      (by rw [hF, hHint] at h1'; exact h1') (by linarith) h2
      (by simpa only [Fintype.card_fin] using h3 (by linarith))
    have h1'' := h1'.mono le_rfl (show 3 / 2 * q + 3 / 4 * q ≤ (1 - 1 / 4) * W by linarith)
    refine ⟨Bool, inferInstance, Ψ, En, E₀, 3 / 2 * q, by simp, by simp, h1'',
      fun w hw hw1 s' a' b' h4 h5 h6 h7 ↦ (harea w hw hw1 s' a' b' h4 h5 h6 h7).trans
        (hSle _ (le_max_right _ _) _ _), fun Ω hΩ hΩ1 E hE heig s' a' b' h4 h5 h6 h7 ↦ ?_⟩
    exact (harea Ω (hlast (by simp) h1'' Ω hΩ E hE heig) hΩ1 s' a' b' h4 h5 h6 h7).trans
      (hSle _ (le_max_right _ _) _ _)
  · -- one ground state
    obtain ⟨Ψ, E₀, h1, -, h2⟩ := hone (by
      refine le_of_mul_le_mul_right ?_ hV0
      push_cast at hvol ⊢
      linarith)
    have h1' := (isGappedGroundSpaceOn_unit h1).mono le_rfl
      (show 3 / 4 * q ≤ (1 - 1 / 4) * min W (m * N * Vn) by
        have : q ≤ min W (m * N * Vn) := le_min (by linarith) hcase
        linarith)
    have harea := H₁ L hL2 (s := s) r hteq' hβle hm.le hmθ
      (by rw [hF, hHint] at h1'; exact h1') (fun w hw hw1 e ↦ by
        have h4 := norm_apply_eq_of_mem_span (Ψ := fun _ ↦ Ψ) h1.norm_eq_one hw hw1
        simp only [h4]
        exact h2 e)
    have h1'' := h1'.mono le_rfl (show 0 + 3 / 4 * q ≤ 3 / 4 * q by linarith)
    refine ⟨Unit, inferInstance, fun _ ↦ Ψ, fun _ ↦ E₀, E₀, 0, by simp, by simp, h1'',
      fun w hw hw1 s' a' b' h4 h5 h6 h7 ↦ (harea w hw hw1 s' a' b' h4 h5 h6 h7).trans
        (hSle _ (le_max_left _ _) _ _), fun Ω hΩ hΩ1 E hE heig s' a' b' h4 h5 h6 h7 ↦ ?_⟩
    exact (harea Ω (hlast (by simp) h1'' Ω hΩ E hE heig) hΩ1 s' a' b' h4 h5 h6 h7).trans
      (hSle _ (le_max_left _ _) _ _)

end YangMills

end LGT

end
