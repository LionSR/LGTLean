/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpecialUnitaryPhysicalThermal
import LGTLean.Models.YangMills.SymmetryProjections
import LGTLean.Realization.CasimirPartition
import LGTLean.Reduction.ThermalNetworkBound
import LGTLean.States.PEPS.LatticeBonds

/-!
# Tensor networks for the thermal states of a compact lattice gauge theory

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices on a finite lattice, **without a cutoff of the
electric field**, with finitely many states of the matter at a vertex and with matter operators that
commute at different vertices; the pure gauge theory is the case of one state. Let `ρ` be its Gibbs
state on the gauge-invariant states at the inverse temperature `β₀`.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_thermal_network`). For every `β₀ > 0`, all
couplings and every `0 < ε ≤ 1` there is a density matrix `σ` on finitely many states of every link
and vertex such that

* `σ` is invariant under the gauge transformations, exactly; * `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for
  all bounded operators `O`, that is `‖ρ - σ‖₁ ≤ ε`; * `σ` is a tensor network with a tensor at
  every link and at every vertex and a bond between a link and each of its ends
  (`LGT.YangMills.MatterSites.incidence`), with bond dimensions at most `exp (C (1 + β₀) log² (K (1
  + β₀ + 1/β₀)/ε))`, `K` the number of the vertices, links and plaquettes.

`C` depends on the group, on bounds of the couplings and on the number of plaquettes and links at a
vertex. It does not depend on the size of the lattice, on `β₀` or on `ε`. So at a fixed temperature
the bond dimension is quasi-polynomial in `K/ε`.

* `LGT.YangMills.exists_thermal_network_specialUnitary` — pure `SU(N)` theory with the
  Kogut–Susskind couplings on the torus `(ℤ_L)^d`, every `N ≥ 2`, `d` and `g ≠ 0`.

**What is not proved.** Fermions are not covered: with the Jordan–Wigner strings the hopping terms
are not local. The bound grows with `β₀`; nothing is said about ground states. That the positive
operator `σ` has a purification with a small bond dimension is not stated, and no efficient
contraction is claimed.

*Proof.* `LGT.exists_network_thermal_bound` for the energies of the links and vertices. The
partition function of a link is bounded by a power of the temperature
(`LGT.RepFunctions.exists_sum_exp_casimir_le_pow`), the state without flux and matter has a small
energy, and the projection onto the gauge-invariant states is a product of projections at the
vertices (`LGTLean/Models/YangMills/SymmetryProjections.lean`). For the method see
`docs/conjectures/thermal_states.md`, section 3. -/

open Finset ManyBody Matrix MeasureTheory SimpleGraph LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ENNReal ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice

universe uκ um uV uE

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type uκ} {m : Type um} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **The Gibbs state on the gauge-invariant states** of the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, with matter
operators that commute at different vertices, at the inverse temperature `β₀`: an orthonormal basis
`ψ_k` of the gauge-invariant states, `H ψ_k = λ_k ψ_k`, and the weights `p_k`. -/
structure IsLatticeGibbsState {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] (b : Module.Basis κ ℂ (Space D))
    (bm : Module.Basis m ℂ Mm) (ev : κ → ℝ) (o : κ) (μ₀ : m) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) (plaq : P → Σ x : V, Λ.Path x x) (a : E → ℝ)
    (M : V → m → ℝ) (β : P → ℂ) (t : E → ℂ) (β₀ : ℝ) {η : Type*}
    (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ) : Prop where
  /-- The vectors are gauge invariant. -/
  physical : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀
  /-- They are orthonormal. -/
  orthonormal : Orthonormal ℂ ψ
  /-- They are a basis of the gauge-invariant states. -/
  complete : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)
  /-- They are eigenvectors, `H ψ_k = λ_k ψ_k`. -/
  eigen : ∀ k x, latticeEnergy ev a M x * ψ k x +
    (∑ q, latticeTerm b bm Λ plaq matter β t q) (ψ k) x = lam k * ψ k x
  /-- The weights are the Gibbs weights. -/
  weight_eq : ∀ k, p k = Real.exp (-(β₀ * lam k)) / z
  /-- Their sum is one. -/
  hasSum : HasSum p 1

/-- **A gauge-invariant tensor network near a state** `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` in trace norm: a
density matrix `σ` between finitely many states `s` of every link and vertex, invariant under the
symmetries `𝒰`, with `|tr (ρ O) - tr (σ O)| ≤ ε ‖O‖` for all bounded operators `O`, that is a
tensor network with tensors at the links and vertices and bonds between a link and its ends, of
bond dimension at most `χ`. -/
def HasNetworkApproximation {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {X : Type*} (Λ : Lattice V E)
    (𝒰 : Set (ConfigL2 (E ⊕ V) X →L[ℂ] ConfigL2 (E ⊕ V) X)) {η : Type*}
    (ψ : η → ConfigL2 (E ⊕ V) X) (p : η → ℝ) (ε χ : ℝ) : Prop :=
  ∃ (s : E ⊕ V → Finset X) (σ : Matrix (∀ e, s e) (∀ e, s e) ℂ) (d : E × Bool → ℕ),
    σ.PosSemidef ∧ σ.trace = 1 ∧ (∀ U ∈ 𝒰, compressMatrix (boxConfig s) U * σ = σ) ∧
    HasOperatorNetwork (incidence Λ) d σ ∧ (∀ b, (d b : ℝ) ≤ χ) ∧
    ∀ (O : ConfigL2 (E ⊕ V) X →L[ℂ] ConfigL2 (E ⊕ V) X) {x : ℂ},
      HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, O (ψ k)⟫_ℂ) x →
      ‖x - (σ * compressMatrix (boxConfig s) O).trace‖ ≤ ε * ‖O‖

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m}

/-- **The partition functions of the sites are bounded by a power of the temperature.** The constant
depends on the least electric coupling, on the group and on the number of the states of the matter
only. -/
theorem IsLinkBasis.exists_partition_site_le_pow [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (μ₀ : m) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ z₀ : ℝ, 1 ≤ z₀ ∧ ∀ {V : Type uV} {E : Type uE} {a : E → ℝ} {M : V → m → ℝ},
      (∀ e, a₀ ≤ a e) → (∀ v ν, 0 ≤ M v ν) → ∀ (s : E ⊕ V) (β : ℝ), 0 < β →
        (Summable fun x : κ × m ↦ Real.exp (-(β * siteWeight ev a a₀ 0 μ₀ M s x))) ∧
          ∑' x : κ × m, Real.exp (-(β * siteWeight ev a a₀ 0 μ₀ M s x)) ≤
            z₀ * (1 + 1 / β) ^ (2 * Fintype.card n ^ 2) := by
  have := Fintype.ofFinite m
  obtain ⟨Z, hZ1, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  have hm : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ₀⟩
  set r := 2 * Fintype.card n ^ 2 with hr
  have ha1 : 1 ≤ 1 + 1 / a₀ := by linarith [show 0 < 1 / a₀ by positivity]
  refine ⟨Fintype.card m * (Z * (1 + 1 / a₀) ^ r), one_le_mul_of_one_le_of_one_le hm
    (one_le_mul_of_one_le_of_one_le hZ1 (one_le_pow₀ ha1)), fun {V E a M} ha hM s β hβ ↦ ?_⟩
  have hF : ∀ F : Finset (κ × m), ∑ x ∈ F, Real.exp (-(β * siteWeight ev a a₀ 0 μ₀ M s x)) ≤
      Fintype.card m * (Z * (1 + 1 / a₀) ^ r) * (1 + 1 / β) ^ r := fun F ↦ by
    classical
    have hle : ∀ x : κ × m, Real.exp (-(β * siteWeight ev a a₀ 0 μ₀ M s x)) ≤
        Real.exp (-(β * a₀ * ev x.1)) := fun x ↦ by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h2 : a₀ * ev x.1 ≤ siteWeight ev a a₀ 0 μ₀ M s x := by
        have h3 : 0 ≤ matterWeight 0 μ₀ M s x.2 := by
          rcases s with e | v
          · simp [matterWeight]
          · exact hM v _
        have h4 : a₀ * ev x.1 ≤ electricWeight a a₀ s * ev x.1 := by
          refine mul_le_mul_of_nonneg_right ?_ (hb.ev_nonneg hc _)
          rcases s with e | v
          exacts [ha e, le_rfl]
        rw [siteWeight]
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hβ.le
    have h5 : 1 + 1 / (β * a₀) ≤ (1 + 1 / a₀) * (1 + 1 / β) := by
      have h6 : 1 / (β * a₀) = 1 / a₀ * (1 / β) := by rw [one_div_mul_one_div, mul_comm]
      have h7 : 0 < 1 / β := by positivity
      have h8 : 0 < 1 / a₀ := by positivity
      rw [h6]
      linarith
    calc _ ≤ ∑ x ∈ F.image Prod.fst ×ˢ (univ : Finset m), Real.exp (-(β * a₀ * ev x.1)) :=
          (sum_le_sum fun x _ ↦ hle x).trans (sum_le_sum_of_subset_of_nonneg (fun x hx ↦
            mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩) fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = Fintype.card m * ∑ k ∈ F.image Prod.fst, Real.exp (-(β * a₀ * ev k)) := by
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          change ∑ _y : m, Real.exp (-(β * a₀ * ev k)) = _
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card m * (Z * ((1 + 1 / a₀) * (1 + 1 / β)) ^ r) := by
          gcongr
          refine (hZ hb.haarInner_eq hb.casimir_eq (hb.ev_nonneg hc) (mul_pos hβ ha₀) _).trans ?_
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have hs := summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

section Terms

variable {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {f : κ → ℕ}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The terms of the Hamiltonian commute with the symmetries. -/
theorem commute_latticeTerm (hΛ : MatterLattice.IsSquareLattice Λ plaq)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (β : P → ℂ) (t : E → ℂ) (q : P ⊕ E) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀,
      Commute (latticeTerm b bm Λ plaq matter β t q) U := by
  have h1 := isSiteTerm_loopEnd (bm := bm) (matter := matter) hΛ hf hM q
  rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
  · obtain ⟨h2, h3⟩ := conj_gauge_loopEnd (b := b) (bm := bm) (pl := plaq) (matter := matter)
      (Pi.mulSingle v g) q
    exact (commute_gaugeL2_hermitianTerm hl hr hM h1 _ _ h2 h3).symm
  · obtain ⟨h2, h3⟩ := commute_idleSign_loopEnd (b := b) (bm := bm) (pl := plaq)
      (matter := matter) o μ₀ s q
    exact (commute_extendL2 (isL2Bounded_idleSign o μ₀ s) (h1.isL2Bounded_smul_add _)
      ((h2.smul_right _).add_right (h3.smul_right _))).symm

end Terms

/-- **Tensor networks for the thermal states of a compact lattice gauge theory**, at every coupling
and temperature and without a cutoff of the electric field. Let the lattice be finite, with
plaquettes of four different links and at most `d` plaquettes and links at every vertex, and let the
matter operators at different vertices commute, with finitely many states of the matter at a vertex,
nonnegative masses and a gauge-invariant vector `χ_v ≠ 0` at every vertex; the pure theory is the
case of one state. Given bounds `a₀ > 0` of the electric couplings from below, `B` of the magnetic
couplings and the hopping amplitudes, `M₁` of the masses, and `d`, there is `C` such that for every
inverse temperature `β₀ > 0` the Gibbs state on the gauge-invariant states exists, and for every
`0 < ε ≤ 1` there is a gauge-invariant density matrix within `ε` of it in trace norm that is a
tensor network with bond dimensions at most

`exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`,

`K` the number of the vertices, links and plaquettes. -/
theorem IsLinkBasis.exists_thermal_network [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {f : κ → ℕ} (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (bm : Module.Basis m ℂ Mm) (μ₀ : m) {a₀ B M₁ : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hM₁ : 0 ≤ M₁)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V]
      [Nonempty V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ}
      {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {a₁ : ℝ} {χ : V → Mm},
      MatterLattice.IsSquareLattice Λ plaq → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      (∀ v ν, 0 ≤ M v ν) → (∀ v, χ v ≠ 0) → (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      (∀ v, #{q : P ⊕ E | .inr v ∈ termRegion Λ plaq q} ≤ d) → ∀ {β₀ : ℝ}, 0 < β₀ →
      ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ),
        IsLatticeGibbsState b bm ev o μ₀ Λ matter plaq a M β t β₀ ψ lam p z ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          HasNetworkApproximation Λ (physicalSymmetries b bm Λ matter o μ₀) ψ p ε
            (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card V + Fintype.card E + Fintype.card P) *
              (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  classical
  obtain ⟨z₀, hz₀, hZ⟩ := hb.exists_partition_site_le_pow (m := m) hT hc μ₀ ha₀
  obtain ⟨C, hC, key⟩ := exists_network_thermal_bound (12 * d) (max 12 (d + 1)) 3
    (2 * Fintype.card n ^ 2) (J := 2 * Fintype.card n * B) (e₀ := M₁) (by positivity) hz₀ hM₁
  refine ⟨C, hC, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq matter a M β t a₁ χ hΛ hbd hM0 hχ0 hχ hd β₀ hβ₀
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hMu := hbd.unitary
  set u : E ⊕ V → κ × m → ℝ := siteWeight ev a a₀ 0 μ₀ M with hu
  have hu0 : ∀ s x, 0 ≤ u s x := fun s x ↦ by
    rcases s with e | v
    · refine add_nonneg (mul_nonneg (ha₀.le.trans (hbd.le_electric e)) (hb.ev_nonneg hc _)) ?_
      simp [matterWeight]
    · exact add_nonneg (mul_nonneg ha₀.le (hb.ev_nonneg hc _)) (hM0 v _)
  have hu' : ∀ k : E ⊕ V → κ × m, 0 ≤ ∑ s, u s (k s) := fun k ↦ sum_nonneg fun s _ ↦ hu0 s _
  have hZ' := hZ (V := V) hbd.le_electric hM0
  set Tq : P ⊕ E → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
    latticeTerm b bm Λ plaq matter β t with hTq
  have hterm := isSiteTerm_loopEnd (bm := bm) (matter := matter) hΛ hf hMu
  have hTs : ∀ q, IsSelfAdjoint (Tq q) := fun q ↦ (hterm q).isSelfAdjoint _
  have hTs' : IsSelfAdjoint (∑ q, Tq q) := isSelfAdjoint_sum _ fun q _ ↦ hTs q
  have hTn : ∀ q, ‖Tq q‖ ≤ 2 * Fintype.card n * B := fun q ↦ by
    refine ((hterm q).norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases q with p | e
    exacts [hbd.plaquette_le p, hbd.hopping_le e]
  have hcomm : ∀ q, ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, Commute (Tq q) U :=
    commute_latticeTerm hΛ hf hl hr hMu β t
  have hinv := siteWeight_eq_of_gaugeMatrices (Λ := Λ) (matter := matter) (a := a) (a₀ := a₀)
    (μ₀ := μ₀) (bm := bm) hT hb.casimir_eq hbd.mass_invariant
  have hcons := physicalSymmetries_conserve hl hr hMu o μ₀ hinv
  -- the Gibbs state exists
  have h𝓥 : ∀ x, x ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, U x = x := fun x ↦
    mem_physicalSubspace_iff_symmetries hl hr hMu o μ₀
  have hclosed : IsClosed (physicalSubspace b bm Λ matter o μ₀ :
      Set (ConfigL2 (E ⊕ V) (κ × m))) := by
    have h1 : (physicalSubspace b bm Λ matter o μ₀ : Set (ConfigL2 (E ⊕ V) (κ × m))) =
        fixedSpace (physicalSymmetries b bm Λ matter o μ₀) := Set.ext h𝓥
    rw [h1]
    exact isClosed_fixedSpace _
  obtain ⟨y, hyP, hy1, e₀, he₀, hye⟩ := hb.exists_trialState (Λ := Λ) (μ₀ := μ₀) hbd hχ0 hχ
  have hne : physicalSubspace b bm Λ matter o μ₀ ≠ ⊥ := fun h0 ↦ by
    rw [h0, Submodule.mem_bot] at hyP
    rw [hyP, norm_zero] at hy1
    exact zero_ne_one hy1
  have hTP : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      (∑ q, Tq q) x ∈ physicalSubspace b bm Λ matter o μ₀ := fun x hx ↦ by
    refine (h𝓥 _).2 fun U hU ↦ ?_
    have h1 : Commute U (∑ q, Tq q) := Commute.sum_right _ _ _ fun q _ ↦ (hcomm q U hU).symm
    rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, (h𝓥 x).1 hx U hU]
  obtain ⟨η, ψ, lam, p, z, h1, h2, h3, -⟩ := exists_isThermalFamily hu' hβ₀
    (summable_exp_neg_sum fun s ↦ (hZ' s β₀ hβ₀).1) hTs'
    (physicalSubspace b bm Λ matter o μ₀) hclosed hne hTP fun g C hC x hx ↦ by
      refine (h𝓥 _).2 fun U hU ↦ ?_
      rw [commute_mulOp_of_conserve (hcons U hU) g C hC, (h𝓥 x).1 hx U hU]
  refine ⟨η, ψ, lam, p, z,
    { physical := h2
      orthonormal := h1.orthonormal
      complete := h3
      eigen := fun k x ↦ ?_
      weight_eq := h1.weight_eq
      hasSum := h1.hasSum }, fun ε hε hε1 ↦ ?_⟩
  · by_cases hx : ∀ s, idleValue o μ₀ s x = 1
    · rw [← sum_siteWeight_eq (a₀ := a₀) (Δ₀ := 0) (a := a) (M := M) hb.ev_vacuum hx]
      have h4 := h1.eigen k x
      push_cast at h4 ⊢
      exact h4
    · push Not at hx
      obtain ⟨s, hs⟩ := hx
      rw [(h2 k).2 x s hs, (hTP _ (h2 k)).2 x s hs]
      simp
  -- the network
  have hlinks : ∀ q, (plaq q).2.links.Nonempty ∧ (plaq q).2.links.card ≤ 4 := fun q ↦ by
    refine ⟨links_nonempty_of_length_ne_zero _ ?_,
      (Lattice.Path.card_links_le_length _).trans_eq (hΛ.length_eq q)⟩
    rw [hΛ.length_eq q]
    norm_num
  have hvert : ∀ v, #{e : E | Λ.src e = v ∨ Λ.dst e = v} ≤ d := fun v ↦ by
    refine le_trans (card_le_card_of_injOn (Sum.inr : E → P ⊕ E) (fun e he ↦ ?_)
      Sum.inr_injective.injOn) (hd v)
    have h4 := (mem_filter.1 (mem_coe.1 he)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simpa [termRegion, hopSites, eq_comm] using h4
  have hq : ∀ i, #(symmetrySites Λ i) ≤ max 12 (d + 1) := by
    rintro (v | s)
    · refine le_trans ?_ (le_max_right _ _)
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      rw [card_map]
      exact hvert v
    · exact (card_singleton s).trans_le (le_trans (by norm_num) (le_max_left 12 (d + 1)))
  have hr3 : ∀ s : E ⊕ V, #{i | s ∈ symmetrySites Λ i} ≤ 3 := by
    rintro (e | v)
    · refine (card_le_card (t := {.inl (Λ.src e), .inl (Λ.dst e), .inr (.inl e)})
        fun i hi ↦ ?_).trans card_le_three
      have h4 := (mem_filter.1 hi).2
      rcases i with w | s
      · have h5 : Λ.src e = w ∨ Λ.dst e = w := by simpa [symmetrySites, gaussSites] using h4
        rcases h5 with rfl | rfl <;> simp
      · have h5 : .inl e = s := by simpa [symmetrySites] using h4
        simp [← h5]
    · refine (card_le_card (t := {.inl v, .inr (.inr v)}) fun i hi ↦ ?_).trans
        (card_le_two.trans (by norm_num))
      have h4 := (mem_filter.1 hi).2
      rcases i with w | s
      · have h5 : v = w := by simpa [symmetrySites, gaussSites] using h4
        simp [h5]
      · have h5 : .inr v = s := by simpa [symmetrySites] using h4
        simp [← h5]
  have hN : (Fintype.card (E ⊕ V) : ℝ) ≤ Fintype.card V + Fintype.card E + Fintype.card P := by
    rw [Fintype.card_sum]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card P)]
  have hNι : (Fintype.card (P ⊕ E) : ℝ) ≤ Fintype.card V + Fintype.card E + Fintype.card P := by
    rw [Fintype.card_sum]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hloc : ∀ i, ∀ q, Commute (localProjection b bm Λ matter o μ₀ i) (Tq q) := fun i q ↦
    commute_localProjection hl hr hMu i fun U hU ↦
      hcomm q U (mem_physicalSymmetries_iff.2 ⟨i, hU⟩)
  obtain ⟨s, σ, D', hlevel, hσ, hσ1, hPσ, hnet, hbond, hO⟩ := key (inc := incidence Λ) (u := u)
    (T := Tq) (S := termRegion Λ plaq) (P := localProjection b bm Λ matter o μ₀)
    (R := symmetrySites Λ) (χ := y) exists_incidence hu0
    (fun q ↦ (configNet _ _).mono (loopSites_subset_termRegion q)
      ((hterm q).hasSiteProducts _).mem_region) hTs hTn
    (termRegion_nonempty fun q ↦ (hlinks q).1) (isBondConnected_termRegion fun q ↦ (hlinks q).1)
    (fun q ↦ (card_termRegion_le (fun q ↦ (hlinks q).2) q).trans (le_max_left _ _))
    (degree_overlapGraph_termRegion_le (fun q ↦ (hlinks q).2) hd)
    (localProjection_mem hl hr hMu o μ₀) (isStarProjection_localProjection o μ₀)
    (by
      rintro (v | s)
      exacts [insert_nonempty _ _, singleton_nonempty s])
    (by
      rintro (v | s)
      exacts [isBondConnected_gaussSites v, isBondConnected_singleton s])
    hq hr3 (commute_localProjection_localProjection hl hr hMu o μ₀) hloc
    (fun i x y hxy s ↦ localProjection_conserve hl hr hMu o μ₀ hinv i hxy s) hZ' hN hNι hy1
    ((mem_physicalSubspace_iff_localProjection hl hr hMu o μ₀).1 hyP) hye
    (he₀.trans (mul_le_mul_of_nonneg_left (by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card P),
        Nat.cast_nonneg (α := ℝ) (Fintype.card E)]) hM₁)) hβ₀ h1
    (fun k ↦ (mem_physicalSubspace_iff_localProjection hl hr hMu o μ₀).1 (h2 k))
    (fun x hx ↦ h3 x ((mem_physicalSubspace_iff_localProjection hl hr hMu o μ₀).2 hx)) hε hε1
  refine ⟨s, σ, D', hσ, hσ1, fun U hU ↦ ?_, hnet, hbond, hO⟩
  -- the symmetries
  obtain ⟨i, hi⟩ := mem_physicalSymmetries_iff.1 hU
  have h4 : U * localProjection b bm Λ matter o μ₀ i = localProjection b bm Λ matter o μ₀ i := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine fixedProjection_apply_eq_self_iff.1 ?_ U hi
    exact congrArg (fun X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦ X x)
      (isStarProjection_localProjection o μ₀ i).isIdempotentElem.eq
  have h5 : ∀ a, ∀ x, (∀ b, boxConfig s b ≠ x) → U (ketL2 x) (boxConfig s a) = 0 := fun a x hx ↦ by
    by_contra h0
    have h6 : ∀ s', u s' (boxConfig s a s') = u s' (x s') := fun s' ↦ by
      by_contra h7
      exact h0 (hcons U hU _ _ s' h7)
    exact hx (fun s' ↦ ⟨x s', hlevel s' _ (a s').property _ (h6 s')⟩) rfl
  rw [← hPσ i, ← Matrix.mul_assoc, ← compressMatrix_mul_of_conserve _ h5, h4]

/-! ### The pure theory -/

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- One state of the matter with trivial gauge transformations. -/
theorem isUnitaryMatter_trivial (D : G →* Matrix n n ℂ) :
    IsUnitaryMatter (Module.Basis.singleton Unit ℂ) (Matter.trivial D (Module.End ℂ ℂ)) where
  charge _ := .one
  annihilation _ := ⟨.zero, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ .one, by simp [Matter.trivial]⟩
  creation _ := ⟨.zero, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ .one, by simp [Matter.trivial]⟩

/-- **At most `4 d²` plaquettes and links touch a vertex of the torus `(ℤ_L)^d`.** -/
theorem card_termRegion_hypercubicTorus_le {L d : ℕ} [NeZero L] (v : Fin d → ZMod L) :
    #{q : (Fin d → ZMod L) × LatticePlane d ⊕ (Fin d → ZMod L) × Fin d |
      .inr v ∈ termRegion (hypercubicTorus L d) (hypercubicPlaquettes L d) q} ≤ 4 * d ^ 2 := by
  classical
  -- the four corners of a plaquette
  let corner : Bool × Bool → LatticePlane d → (Fin d → ZMod L) := fun c q ↦
    (if c.1 then Pi.single q.val.1 1 else 0) + if c.2 then Pi.single q.val.2 1 else 0
  let F : (Bool × Bool) × (LatticePlane d ⊕ Fin d) →
      (Fin d → ZMod L) × LatticePlane d ⊕ (Fin d → ZMod L) × Fin d := fun x ↦
    x.2.elim (fun q ↦ .inl (v - corner x.1 q, q))
      fun i ↦ .inr (v - if x.1.1 then Pi.single i 1 else 0, i)
  have hsub : (univ.filter fun q : (Fin d → ZMod L) × LatticePlane d ⊕ (Fin d → ZMod L) × Fin d ↦
      .inr v ∈ termRegion (hypercubicTorus L d) (hypercubicPlaquettes L d) q) ⊆ univ.image F := by
    intro q hq
    have hq := (mem_filter.1 hq).2
    rw [mem_image]
    rcases q with ⟨x, q⟩ | ⟨x, i⟩
    · obtain ⟨e, he, hv⟩ := mem_biUnion.1 (inr_mem_disjSum.1 hq)
      have h1 := mem_map_steps_of_mem_links _ he
      change e ∈ (hypercubicPlaquette _ _ _).steps.map Prod.fst at h1
      rw [steps_hypercubicPlaquette] at h1
      have key : ∃ c, v = x + corner c q := by
        have hv' : v = e.1 ∨ v = e.1 + Pi.single e.2 1 := by
          simpa [PEPS.linkEnds, hypercubicTorus] using hv
        simp only [hypercubicPlaquettes, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl
        · exact ⟨(false, false), by simp [corner]⟩
        · exact ⟨(true, false), by simp [corner]⟩
        · exact ⟨(true, false), by simp [corner]⟩
        · exact ⟨(true, true), by simp [corner, add_assoc]⟩
        · exact ⟨(false, true), by simp [corner]⟩
        · exact ⟨(true, true), by simp only [corner, ite_true]; abel⟩
        · exact ⟨(false, false), by simp [corner]⟩
        · exact ⟨(false, true), by simp [corner]⟩
      obtain ⟨c, hc⟩ := key
      exact ⟨(c, .inl q), mem_univ _, by simp [F, hc]⟩
    · have hv' : v = x ∨ v = x + Pi.single i 1 := by
        simpa [termRegion, hopSites, hypercubicTorus] using hq
      rcases hv' with rfl | rfl
      · exact ⟨((false, false), .inr i), mem_univ _, by simp [F]⟩
      · exact ⟨((true, false), .inr i), mem_univ _, by simp [F]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left 4 (card_latticePlane_add_le d)

section SpecialUnitary

variable {n : Type} [Fintype n] [LinearOrder n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **Tensor networks for the thermal states of pure `SU(N)` lattice gauge theory** on the torus
`(ℤ_L)^d` of any dimension, for every `N ≥ 2`, at every coupling and temperature and without a
cutoff of the electric field. There is an orthonormal basis of eigenvectors of the electric energy
of a link with the following property. For every `g ≠ 0` and every dimension `d` there is `C` such
that for every `L ≥ 2` and `β₀ > 0` the Gibbs state of

`H = (g²/2) Σ_e E_e² - 1/(2g²) Σ_p (tr U_p + tr U_p†)`

on the gauge-invariant states exists, and for every `0 < ε ≤ 1` there is a gauge-invariant density
matrix within `ε` of it in trace norm that is a tensor network with bond dimensions at most
`exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`, `K` the number of the vertices, links and
plaquettes. -/
theorem exists_thermal_network_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {g : ℝ}, g ≠ 0 → ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {β₀ : ℝ}, 0 < β₀ →
          ∃ (η : Type) (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) (κ × Unit))
            (lam p : η → ℝ) (z : ℝ),
            IsLatticeGibbsState b (Module.Basis.singleton Unit ℂ) ev o () (hypercubicTorus L d)
              (fun _ ↦ Matter.trivial (specialUnitaryHom n) (Module.End ℂ ℂ))
              (hypercubicPlaquettes L d) (fun _ ↦ g ^ 2 / 2) (fun _ _ ↦ 0)
              (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (fun _ ↦ 0) β₀ ψ lam p z ∧
            ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
              HasNetworkApproximation (hypercubicTorus L d)
                (physicalSymmetries b (Module.Basis.singleton Unit ℂ) (hypercubicTorus L d)
                  (fun _ ↦ Matter.trivial (specialUnitaryHom n) (Module.End ℂ ℂ)) o ()) ψ p ε
                (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card (Fin d → ZMod L) +
                  Fintype.card ((Fin d → ZMod L) × Fin d) +
                  Fintype.card ((Fin d → ZMod L) × LatticePlane d)) *
                    (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {g} hg d ↦ ?_⟩
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨C, hC, H⟩ := hb.exists_thermal_network (B := 1 / (2 * g ^ 2)) (M₁ := 0) hT
    fundamentalCasimir_pos hf.unitary (Module.Basis.singleton Unit ℂ) () hg2 (by positivity) le_rfl
    (4 * d ^ 2)
  refine ⟨C, hC, fun {L _} hL {β₀} hβ₀ ↦ ?_⟩
  exact H (a₁ := g ^ 2 / 2) (χ := fun _ ↦ 1) (MatterLattice.isSquareLattice_hypercubicTorus hL)
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := fun _ ↦ (norm_magnetic_coupling g).le
      hopping_le := fun _ ↦ by rw [norm_zero]; positivity
      mass_le := fun _ _ ↦ by simp
      unitary := fun _ ↦ isUnitaryMatter_trivial _
      mass_invariant := fun _ _ ↦ Commute.one_left _ }
    (fun _ _ ↦ le_rfl) (fun _ ↦ one_ne_zero) (fun _ _ ↦ rfl) card_termRegion_hypercubicTorus_le hβ₀

end SpecialUnitary

end YangMills

end LGT

end
