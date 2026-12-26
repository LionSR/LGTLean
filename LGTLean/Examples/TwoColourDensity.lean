/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ChargeDecayTorus
import LGTLean.Examples.BaryonDecay
import LGTLean.Models.YangMills.TwoColours
import LGTLean.Reduction.ThermalCommutator

/-!
# No order of the staggered density for two colours in one and two dimensions

For the gauge group `SU(2)` with massless quarks on a lattice with two colours of vertices, the
staggered density `s_v = (-1)^v (n_v - 1)` belongs to a triplet of the enlarged symmetry of
`LGTLean/Models/YangMills/TwoColours.lean`, together with the pair operators
`ψ†_{v,0} ψ†_{v,1}`, the baryons of `SU(2)`, and their adjoints. So its correlations are those of
charged operators, which decay in one and two dimensions at every positive temperature.

* `LGT.YangMills.MatterSites.IsFermionMatter.hasSum_pairDensity`: the correlation of the densities
  is twice that of the pair operators, on any lattice with two colours of vertices, in the Gibbs
  state at every coupling and temperature.
* `LGT.YangMills.exists_abs_staggered_correlation_le_specialUnitary_two`: for `SU(2)` with massless
  quarks on the torus `(ℤ/L)^d`, `d ≤ 2`, the correlations of the staggered density vanish at large
  distance, uniformly in `L`, at every coupling and every positive temperature.

The theorem does not concern `SU(N)` with `N ≥ 3`, where the staggered density is not related to a
charged operator, nor the ground state, nor three dimensions.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FluxTail
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

section Identity

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

omit [Fintype V] [Fintype E] in
/-- A diagonal matter operator is diagonal. -/
theorem MatterSites.matterAlg_basis_of_eigen {A : Module.End ℂ Mm} {q : m → ℂ}
    (hq : ∀ μ, A (bm μ) = q μ • bm μ) (v : V) (k : E ⊕ V → κ × m) :
    matterAlg E b bm v A (𝐁 k) = q (k (.inr v)).2 • 𝐁 k := by
  have h1 : ∀ a : κ × m, A.lTensor (Space D) (b.tensorProduct bm a) =
      q a.2 • b.tensorProduct bm a := fun a ↦ by
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, hq, TensorProduct.tmul_smul]
  have h2 : matterAlg E b bm v A =
      siteAction (b.tensorProduct bm) (.inr v) (A.lTensor (Space D)) := rfl
  rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]

omit [Fintype V] [Fintype E] in
theorem MatterSites.isL2Bounded_pairDensity (hF : IsFermionMatter bm matter τ par) (v : V) :
    IsL2Bounded 𝐁 ((𝐒).pairDensity v) 2 := by
  obtain ⟨h1, h2, -⟩ := isL2Bounded_pairCreation (b := b) (Λ := Λ) hF v
  have h3 : (𝐒).pairDensity v = (𝐒).pairCreation v * (𝐒).pairAnnihilation v +
      (-1 : ℂ) • ((𝐒).pairAnnihilation v * (𝐒).pairCreation v) := by
    rw [(𝐒).pairCreation_mul_pairAnnihilation hF.car, neg_one_smul]
    abel
  rw [h3]
  exact ((h1.mul zero_le_one h2).add ((h2.mul zero_le_one h1).smul (-1))).mono (by norm_num)

/-- **The correlation of the densities is the correlation of the pair operators**, for two colours,
at every coupling. Let the matrices have determinant one, let the fermions be massless, the hopping
amplitudes real and the signs `ε_v = ±1` alternate along the links. In the Gibbs state on the
gauge-invariant states, for all vertices `v` and `w`,

`ε_v ε_w ρ((n_v - 1) (n_w - 1)) = 2 ρ(B†_v B_w)` with `B_w = ψ†_{w,0} ψ†_{w,1}` and `B†_v` its
adjoint. -/
theorem MatterSites.IsFermionMatter.hasSum_pairDensity (hF : IsFermionMatter bm matter τ par)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hdet : ∀ g, (D g).det = 1)
    {ε : V → ℂ} (hε : ∀ e, ε (Λ.dst e) = -ε (Λ.src e)) (hε1 : ∀ v, ε v * ε v = 1)
    (ht : ∀ e, star (t e) = t e) {ev : κ → ℝ} {a : E → ℝ} {β₀ : ℝ} {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ} {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a fun _ _ ↦ 0)
      (∑ i, fermionCoupling b bm Λ matter τ r plaq β t i) β₀ ψ lam p z) {o : κ} {μ₀ : m}
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (v w : V) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, extendL2 𝐁
      ((𝐒).pairAnnihilation v * (𝐒).pairCreation w) (ψ k)⟫_ℂ) x₀) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, ((ε v * ε w) • extendL2 𝐁
      ((𝐒).pairDensity v * (𝐒).pairDensity w)) (ψ k)⟫_ℂ) (2 * x₀) := by
  obtain ⟨C, hC0, hC⟩ := exists_isL2Bounded_pairSum (b := b) (Λ := Λ) hF ε
  obtain ⟨hA1, hA2, -⟩ := isL2Bounded_pairCreation (b := b) (Λ := Λ) hF v
  obtain ⟨hB1, hB2, -⟩ := isL2Bounded_pairCreation (b := b) (Λ := Λ) hF w
  have hDv := isL2Bounded_pairDensity (b := b) (Λ := Λ) hF v
  have hDw := isL2Bounded_pairDensity (b := b) (Λ := Λ) hF w
  set X := extendL2 𝐁 (pairSum b bm Λ matter ε) with hX
  have hO := hA2.mul zero_le_one hDw
  have hDD := hDv.mul zero_le_two hDw
  have hAB := hA2.mul zero_le_one hB1
  have hcomm : X * extendL2 𝐁 ((𝐒).pairAnnihilation v * (𝐒).pairDensity w) -
      extendL2 𝐁 ((𝐒).pairAnnihilation v * (𝐒).pairDensity w) * X =
        ε v • extendL2 𝐁 ((𝐒).pairDensity v * (𝐒).pairDensity w) -
          (2 * ε w) • extendL2 𝐁 ((𝐒).pairAnnihilation v * (𝐒).pairCreation w) := by
    rw [hX, ← extendL2_mul hC0 hC hO, ← extendL2_mul (by positivity) hO hC, sub_eq_iff_eq_add]
    have h1 := (𝐒).pairSum_commutator hF.car ε v w
    have h2 : pairSum b bm Λ matter ε * ((𝐒).pairAnnihilation v * (𝐒).pairDensity w) =
        ε v • ((𝐒).pairDensity v * (𝐒).pairDensity w) +
          (-(2 * ε w)) • ((𝐒).pairAnnihilation v * (𝐒).pairCreation w) +
            ((𝐒).pairAnnihilation v * (𝐒).pairDensity w) * pairSum b bm Λ matter ε := by
      rw [neg_smul, ← sub_eq_add_neg, ← h1, pairSum, sub_add_cancel]
    rw [h2, extendL2_add ((hDD.smul _).add (hAB.smul _)) (hO.mul (by positivity) hC),
      extendL2_add (hDD.smul _) (hAB.smul _), extendL2_smul hDD, extendL2_smul hAB, neg_smul,
      sub_eq_add_neg]
  have h1 := hψ.hasSum_commutator (isSelfAdjoint_sum _ fun i _ ↦ hF.isSelfAdjoint hU r i)
    (𝓥 := physicalSubspace b bm Λ matter o μ₀) hψP hψc
    (S := X) (Commute.sum_right _ _ _ fun i _ ↦ hF.commute_pairSum hU r hdet hε ht i)
    (fun x y hxy ↦ by
      rw [latticeEnergy, latticeEnergy]
      congr 1
      exact sum_congr rfl fun e _ ↦ by rw [fst_eq_of_pairSum_ne_zero hF ε hxy])
    (fun x hx ↦ (pairSum_mem_physicalSubspace hF hl hr hdet ε o μ₀ hx).1)
    (fun x hx ↦ (pairSum_mem_physicalSubspace hF hl hr hdet ε o μ₀ hx).2)
    (extendL2 𝐁 ((𝐒).pairAnnihilation v * (𝐒).pairDensity w))
  rw [hcomm] at h1
  have h2 := (h1.mul_left (ε w)).add (hx₀.mul_left 2)
  rw [mul_zero, zero_add] at h2
  refine h2.congr_fun fun k ↦ ?_
  simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_right, inner_smul_right]
  linear_combination (2 * (p k : ℂ) * ⟪ψ k, extendL2 𝐁
      ((𝐒).pairAnnihilation v * (𝐒).pairCreation w) (ψ k)⟫_ℂ) * hε1 w

end Identity

/-- The pair operators change the number of fermions at their vertex by two. -/
theorem MatterSites.isCharged_pair {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
    [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
    {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
    {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {N : m → ℕ}
    (hF : IsFermionMatter bm matter τ par) (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ) (v : V) :
    IsCharged N (Pi.single v (2 : ℝ)) ((siteSystem b bm Λ matter).pairCreation v) ∧
      IsCharged N (Pi.single v (-2 : ℝ)) ((siteSystem b bm Λ matter).pairAnnihilation v) := by
  let _ := rankOrder r
  have h1 := fun a ↦ isCharged_jw (b := b) (Λ := Λ) hF hN r v a
  constructor
  · rw [(siteSystem b bm Λ matter).pairCreation_eq hF.string]
    have h2 := (h1 0).1.mul (h1 1).1
    rwa [← Pi.single_add, one_add_one_eq_two] at h2
  · have h3 : (siteSystem b bm Λ matter).pairAnnihilation v =
        (siteSystem b bm Λ matter).jwAnnihilation τ v 1 *
          (siteSystem b bm Λ matter).jwAnnihilation τ v 0 :=
      ((siteSystem b bm Λ matter).jw_same τ (fun v ↦ (hF.string v).mul_self) v _ _).symm
    rw [h3]
    have h2 := (h1 1).2.mul (h1 0).2
    rwa [← Pi.single_add, show (-1 : ℝ) + -1 = -2 by norm_num] at h2

/-! ### The torus -/

/-- The sign of a vertex of the torus. -/
def torusSign {L d : ℕ} (v : Fin d → ZMod L) : ℂ := if evenVertex L d v then 1 else -1

/-- **The product of two staggered densities** as an operator, for two colours. -/
theorem mulOp_torusStaggeredDensity {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {L d : ℕ} [NeZero L]
    (hF : IsFermionMatter (FermionFock.basis (Fin 2))
      (fun _ : Fin d → ZMod L ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity)
      (fockSign (Fin d → ZMod L) (Fin 2))) (v w : Fin d → ZMod L)
    (h1 : ∀ x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin 2),
      |torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤ 1) :
    mulOp (fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x) 1 h1 =
      (torusSign v * torusSign w) •
        extendL2 (configBasisL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L))
          (κ × Finset (Fin 2)))
          ((siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
            fun _ ↦ FermionFock.matter D).pairDensity v *
          (siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
            fun _ ↦ FermionFock.matter D).pairDensity w) := by
  classical
  set S := siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
    fun _ ↦ FermionFock.matter D with hS
  set 𝔹 := configBasisL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset (Fin 2))
    with h𝔹
  have hb : ∀ (u : Fin d → ZMod L) k, S.pairDensity u (𝔹 k) =
      ((#(k (.inr u)).2 : ℂ) - 1) • 𝔹 k := fun u k ↦ by
    refine matterAlg_basis_of_eigen (E := (Fin d → ZMod L) × Fin d) (b := b)
      (bm := FermionFock.basis (Fin 2))
      (A := FermionFock.cdag 0 * FermionFock.c 0 + FermionFock.cdag 1 * FermionFock.c 1 - 1)
      (q := fun s ↦ (#s : ℂ) - 1) (fun s ↦ ?_) u k
    have h2 := FermionFock.totalNumber_basis s
    rw [FermionFock.totalNumber, Fin.sum_univ_two] at h2
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_smul, one_smul]
    exact congrArg (· - _) h2
  have hC : IsL2Bounded 𝔹 (S.pairDensity v * S.pairDensity w) (2 * 2) :=
    (isL2Bounded_pairDensity hF v).mul zero_le_two (isL2Bounded_pairDensity hF w)
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  have h3 : ∀ k, (S.pairDensity v * S.pairDensity w) (𝔹 k) =
      (((#(k (.inr v)).2 : ℂ) - 1) * ((#(k (.inr w)).2 : ℂ) - 1)) • 𝔹 k := fun k ↦ by
    rw [mul_apply_eq_comp, hb, map_smul, hb, smul_smul, mul_comm]
  rw [mulOp_apply, _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, extendL2_apply_of_eigen hC h3,
    torusStaggeredDensity_eq, torusStaggeredDensity_eq, torusSign, torusSign, smul_eq_mul]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- **The staggered density and the pair operators**, for a compact group of `2 × 2` matrices of
determinant one with massless fermions on a torus of even size, with real hopping amplitudes: the
mean of `s_v s_w` in the Gibbs state is twice the mean of `B†_v B_w`. -/
theorem IsGaugeGibbs.exists_hasSum_pair {G : Type*} [Group G]
    {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {L d : ℕ} [NeZero L] (hL : Even L) {a : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ} {r : (Fin d → ZMod L) ↪ ℕ}
    {β₀ : ℝ} {η : Type*} {ψ : η → _} {lam p : η → ℝ} {z : ℝ}
    (hG : IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z) {f : κ → ℕ}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hdet : ∀ g, (D g).det = 1)
    (ht : ∀ e, star (t e) = t e) (v w : Fin d → ZMod L) :
    ∃ x₀ : ℂ, HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, extendL2 (configBasisL2 _ _)
      ((siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
          fun _ ↦ FermionFock.matter D).pairAnnihilation v *
        (siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
          fun _ ↦ FermionFock.matter D).pairCreation w) (ψ k)⟫_ℂ) x₀ ∧
      ((configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x : ℝ) : ℂ) =
        2 * x₀ := by
  have hF : IsFermionMatter (FermionFock.basis (Fin 2))
      (fun _ : Fin d → ZMod L ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) (fockSign (Fin d → ZMod L) (Fin 2)) :=
    isFermionMatter_fock_lattice hU
  have hs := evenVertex_dst (D := d) hL
  have hprod : ∀ x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin 2),
      |torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤ 1 := fun x ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_torusStaggeredDensity_le v x) (abs_torusStaggeredDensity_le w x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 := (hG.thermal.summable_mean (extendL2 (configBasisL2 _ _)
      ((siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
          fun _ ↦ FermionFock.matter D).pairAnnihilation v *
        (siteSystem b (FermionFock.basis (Fin 2)) (hypercubicTorus L d)
          fun _ ↦ FermionFock.matter D).pairCreation w))).hasSum
  refine ⟨_, h1, ?_⟩
  have h2 := hF.hasSum_pairDensity hf r hl hr hdet (ε := torusSign) (fun e ↦ by
    rw [torusSign, torusSign, hs]
    cases evenVertex L d ((hypercubicTorus L d).src e) <;> simp) (fun v ↦ by
    rw [torusSign]
    split_ifs <;> simp) ht hG.thermal hG.physical hG.complete v w h1
  rw [← mulOp_torusStaggeredDensity hF v w hprod] at h2
  exact (hG.thermal.hasSum_configMean hprod).unique h2

/-- **No order of the staggered density for two colours in dimension one**, at every coupling and
every positive temperature. Let the gauge group be a compact group of unitary `2 × 2` matrices of
determinant one, such as `SU(2)`, with massless fermions on the cycle of even length `L`, with real
hopping amplitudes `|t_e| ≤ t₀`. In the Gibbs state on the gauge-invariant states the staggered
density `s_v = (-1)^v (n_v - 1)` satisfies, for `v ≠ w`,

`|ρ(s_v s_w)| ≤ 2 exp (-|v - w| / (16 t₀ β₀ + 2))`,

for all `L`, all electric couplings `a > 0` and all `β_p`. -/
theorem IsLinkBasis.abs_staggered_correlation_le_one {G : Type*} [Group G]
    {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {κ : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin 2) ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (hdet : ∀ g, (D g).det = 1) {L : ℕ} [NeZero L]
    (hL : Even L) {a β₀ t₀ : ℝ} (ha : 0 < a) (hβ₀ : 0 < β₀) (ht₀ : 0 ≤ t₀)
    {t : (Fin 1 → ZMod L) × Fin 1 → ℂ} (ht : ∀ e, star (t e) = t e) (htt : ∀ e, ‖t e‖ ≤ t₀)
    {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
    {r : (Fin 1 → ZMod L) ↪ ℕ} {η : Type*} {ψ : η → _} {lam p : η → ℝ} {z : ℝ}
    (hG : IsGaugeGibbs b ev o (hypercubicTorus L 1) (hypercubicSquares L 1) β t a r β₀
            ψ lam p z) {v w : Fin 1 → ZMod L} (hvw : v ≠ w) :
    |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤
      2 * Real.exp (-(1 / (16 * t₀ * β₀ + 2) * latticeDist v w)) := by
  have hF : IsFermionMatter (FermionFock.basis (Fin 2))
      (fun _ : Fin 1 → ZMod L ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) (fockSign (Fin 1 → ZMod L) (Fin 2)) :=
    isFermionMatter_fock_lattice hU
  obtain ⟨x₀, hx₀, h1⟩ := hG.exists_hasSum_pair hL hU hf (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) hdet ht v w
  have hX := (isCharged_pair (b := b) (Λ := hypercubicTorus L 1) hF isNumberedMatter_fock r v).2.mul
    (isCharged_pair (b := b) (Λ := hypercubicTorus L 1) hF isNumberedMatter_fock r w).1
  rw [add_comm] at hX
  have hXb := ((isL2Bounded_pairCreation (b := b) (Λ := hypercubicTorus L 1) hF v).2.1.mul
    zero_le_one (isL2Bounded_pairCreation (b := b) (Λ := hypercubicTorus L 1) hF w).1).mono
      (one_mul 1).le
  have h2 := hb.norm_charged_mean_le_one hT hc₀ hf hF isNumberedMatter_fock r (fun _ ↦ ha.le)
    (fun _ _ ↦ le_rfl) (fun v g ↦ by
      have h3 : diagonalEnd (FermionFock.basis (Fin 2)) (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 :=
        (FermionFock.basis (Fin 2)).ext fun s ↦ by
          rw [diagonalEnd_basis, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
      rw [h3]
      exact Commute.zero_right _) htt hβ₀ hG.thermal hG.physical hG.complete
    (singleton_nonempty v) (hX.transfer hvw.symm hXb) (ℓ := latticeDist v w) (fun u hu u' hu' ↦ by
      rw [mem_singleton.1 hu, mem_singleton.1 hu']) ht₀ hx₀
  have h4 := h2.trans (mul_le_of_le_one_left (by positivity) (norm_extendL2_le zero_le_one hXb))
  have h5 : |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| =
      2 * ‖x₀‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, norm_mul, Complex.norm_ofNat]
  rw [h5]
  refine mul_le_mul_of_nonneg_left (h4.trans_eq ?_) zero_le_two
  have h6 : ((2 : ℝ) ^ 2 / (4 * (8 * (Fintype.card (Fin 2) : ℝ) * t₀ * β₀ *
      #({v} : Finset (Fin 1 → ZMod L)) + |2|))) = 1 / (16 * t₀ * β₀ + 2) := by
    rw [card_singleton, Fintype.card_fin, abs_two]
    push_cast
    have h7 : 0 < 16 * t₀ * β₀ + 2 := by positivity
    have h8 : 0 < 8 * 2 * t₀ * β₀ * 1 + 2 := by positivity
    rw [div_eq_div_iff (by positivity) h7.ne']
    ring
  rw [h6]

/-- **No order of the staggered density for two colours in dimension two**, at every coupling and
every positive temperature. Let the gauge group be a compact group of unitary `2 × 2` matrices of
determinant one, such as `SU(2)`, with massless fermions on the torus `(ℤ/L)²` of even size, with
  real
hopping amplitudes `|t_e| ≤ t₀`. In the Gibbs state on the gauge-invariant states the staggered
density `s_v = (-1)^v (n_v - 1)` satisfies, for `v ≠ w`,

`|ρ(s_v s_w)| ≤ 2 (|v - w| + 1)^{-1/(64 t₀ β₀ + 2)}`,

for all `L`, all electric couplings `a > 0` and all `β_p`. -/
theorem IsLinkBasis.abs_staggered_correlation_le_two {G : Type*} [Group G]
    {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {κ : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin 2) ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (hdet : ∀ g, (D g).det = 1) {L : ℕ} [NeZero L]
    (hL : Even L) {a β₀ t₀ : ℝ} (ha : 0 < a) (hβ₀ : 0 < β₀) (ht₀ : 0 ≤ t₀)
    {t : (Fin 2 → ZMod L) × Fin 2 → ℂ} (ht : ∀ e, star (t e) = t e) (htt : ∀ e, ‖t e‖ ≤ t₀)
    {β : (Fin 2 → ZMod L) × {μν : Fin 2 × Fin 2 // μν.1 < μν.2} → ℂ}
    {r : (Fin 2 → ZMod L) ↪ ℕ} {η : Type*} {ψ : η → _} {lam p : η → ℝ} {z : ℝ}
    (hG : IsGaugeGibbs b ev o (hypercubicTorus L 2) (hypercubicSquares L 2) β t a r β₀
            ψ lam p z) {v w : Fin 2 → ZMod L} (hvw : v ≠ w) :
    |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤
      2 * ((latticeDist v w : ℝ) + 1) ^ (-(1 / (64 * t₀ * β₀ + 2))) := by
  have hF : IsFermionMatter (FermionFock.basis (Fin 2))
      (fun _ : Fin 2 → ZMod L ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) (fockSign (Fin 2 → ZMod L) (Fin 2)) :=
    isFermionMatter_fock_lattice hU
  obtain ⟨x₀, hx₀, h1⟩ := hG.exists_hasSum_pair hL hU hf (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) hdet ht v w
  have hX := (isCharged_pair (b := b) (Λ := hypercubicTorus L 2) hF isNumberedMatter_fock r v).2.mul
    (isCharged_pair (b := b) (Λ := hypercubicTorus L 2) hF isNumberedMatter_fock r w).1
  rw [add_comm] at hX
  have hXb := ((isL2Bounded_pairCreation (b := b) (Λ := hypercubicTorus L 2) hF v).2.1.mul
    zero_le_one (isL2Bounded_pairCreation (b := b) (Λ := hypercubicTorus L 2) hF w).1).mono
      (one_mul 1).le
  have h2 := hb.norm_charged_mean_le_two hT hc₀ hf hF isNumberedMatter_fock r (fun _ ↦ ha.le)
    (fun _ _ ↦ le_rfl) (fun v g ↦ by
      have h3 : diagonalEnd (FermionFock.basis (Fin 2)) (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 :=
        (FermionFock.basis (Fin 2)).ext fun s ↦ by
          rw [diagonalEnd_basis, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
      rw [h3]
      exact Commute.zero_right _) htt hβ₀ hG.thermal hG.physical hG.complete
    (singleton_nonempty v) (hX.transfer hvw.symm hXb) (ℓ := latticeDist v w) (fun u hu u' hu' ↦ by
      rw [mem_singleton.1 hu, mem_singleton.1 hu']) ht₀ hx₀
  have h4 := h2.trans (mul_le_of_le_one_left (by positivity) (norm_extendL2_le zero_le_one hXb))
  have h5 : |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| =
      2 * ‖x₀‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, norm_mul, Complex.norm_ofNat]
  rw [h5]
  refine mul_le_mul_of_nonneg_left (h4.trans_eq ?_) zero_le_two
  have h6 : ((2 : ℝ) ^ 2 / (4 * (32 * (Fintype.card (Fin 2) : ℝ) * t₀ * β₀ *
      #({v} : Finset (Fin 2 → ZMod L)) + |2|))) = 1 / (64 * t₀ * β₀ + 2) := by
    rw [card_singleton, Fintype.card_fin, abs_two]
    push_cast
    have h7 : 0 < 64 * t₀ * β₀ + 2 := by positivity
    have h8 : 0 < 32 * 2 * t₀ * β₀ * 1 + 2 := by positivity
    rw [div_eq_div_iff (by positivity) h7.ne']
    ring
  rw [h6]

/-- **No order of the staggered density for `SU(2)` in dimensions one and two.** Let `SU(2)` with
massless quarks be on the torus `(ℤ/L)^d` of even size, `d ≤ 2`, with the couplings `a > 0`, `β_p`
complex, and `t_e` real with `|t_e| ≤ t₀`. For every inverse temperature `β₀ > 0`:

* the Gibbs state on the gauge-invariant states exists;
* in it the correlations of the staggered density `s_v = (-1)^v (n_v - 1)` satisfy
  `|⟨s_v s_w⟩| ≤ 2 exp (-|v - w| / (16 t₀ β₀ + 2))` for `d = 1` and
  `|⟨s_v s_w⟩| ≤ 2 (|v - w| + 1)^{-1/(64 t₀ β₀ + 2)}` for `d = 2`, if `v ≠ w`.

There is no condition on the size of `a`, `β_p` or `β₀`, and no cutoff. -/
theorem exists_abs_staggered_correlation_le_specialUnitary_two
    [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin 2)) ∧
      ∀ (L : ℕ) [NeZero L], Even L → ∀ {a β₀ t₀ : ℝ}, 0 < a → 0 < β₀ → 0 ≤ t₀ →
        (∀ {t : (Fin 1 → ZMod L) × Fin 1 → ℂ}
          {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
          (r : (Fin 1 → ZMod L) ↪ ℕ), (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ ≤ t₀) →
          (∃ (η : Type) (ψ : η → _) (lam p : η → ℝ) (z : ℝ),
            IsGaugeGibbs b ev o (hypercubicTorus L 1) (hypercubicSquares L 1) β t a r β₀
            ψ lam p z) ∧
          ∀ {η : Type} {ψ : η → _} {lam p : η → ℝ} {z : ℝ},
            IsGaugeGibbs b ev o (hypercubicTorus L 1) (hypercubicSquares L 1) β t a r β₀
            ψ lam p z → ∀ v w, v ≠ w →
            |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤
              2 * Real.exp (-(1 / (16 * t₀ * β₀ + 2) * latticeDist v w))) ∧
        ∀ {t : (Fin 2 → ZMod L) × Fin 2 → ℂ}
          {β : (Fin 2 → ZMod L) × {μν : Fin 2 × Fin 2 // μν.1 < μν.2} → ℂ}
          (r : (Fin 2 → ZMod L) ↪ ℕ), (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ ≤ t₀) →
          (∃ (η : Type) (ψ : η → _) (lam p : η → ℝ) (z : ℝ),
            IsGaugeGibbs b ev o (hypercubicTorus L 2) (hypercubicSquares L 2) β t a r β₀
            ψ lam p z) ∧
          ∀ {η : Type} {ψ : η → _} {lam p : η → ℝ} {z : ℝ},
            IsGaugeGibbs b ev o (hypercubicTorus L 2) (hypercubicSquares L 2) β t a r β₀
            ψ lam p z → ∀ v w, v ≠ w →
            |configMean p ψ fun x ↦ torusStaggeredDensity 2 v x * torusStaggeredDensity 2 w x| ≤
              2 * ((latticeDist v w : ℝ) + 1) ^ (-(1 / (64 * t₀ * β₀ + 2))) := by
  have : Nontrivial (Fin 2) := Fin.nontrivial_iff_two_le.2 le_rfl
  have hC : 0 < fundamentalCasimir (Fin 2) := fundamentalCasimir_pos
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  have hdet : ∀ g, (specialUnitaryHom (Fin 2) g).det = 1 := fun g ↦ g.property.2
  refine ⟨κ, b, ev, o, hb, fun L _ hL a β₀ t₀ ha hβ₀ ht₀ ↦ ⟨?_, ?_⟩⟩
  · intro t β r ht htt
    obtain ⟨η, ψ, lam, p, z, h1, h2, h3⟩ := hb.exists_isThermalFamily hT hC hf.unitary
      (hypercubicSquares L 1) β t r ha hβ₀
    exact ⟨⟨η, ψ, lam, p, z, ⟨h1, h2, h3⟩⟩, fun {η ψ lam p z} hG v w hvw ↦
      hb.abs_staggered_correlation_le_one hT hC hf.unitary hdet hL ha hβ₀ ht₀ ht htt hG hvw⟩
  · intro t β r ht htt
    obtain ⟨η, ψ, lam, p, z, h1, h2, h3⟩ := hb.exists_isThermalFamily hT hC hf.unitary
      (hypercubicSquares L 2) β t r ha hβ₀
    exact ⟨⟨η, ψ, lam, p, z, ⟨h1, h2, h3⟩⟩, fun {η ψ lam p z} hG v w hvw ↦
      hb.abs_staggered_correlation_le_two hT hC hf.unitary hdet hL ha hβ₀ ht₀ ht htt hG hvw⟩

end YangMills

end LGT
