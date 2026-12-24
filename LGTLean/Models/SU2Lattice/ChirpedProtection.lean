/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Models.SU2Lattice.Trotter
import LGTLean.Net.ProductFormula.ChirpedCharges
import LGTLean.Realization.SU2TorusCharge
import LGTLean.Reduction.GaussPenaltyWindow

/-!
# Protection of a component of the Gauss law of `SU(2)` with fermions, without a spin cutoff

Let `H₀` be the Kogut–Susskind Hamiltonian of `SU(2)` with a colour doublet of fermions at every
vertex of a finite lattice of any kind, with all spins on the links, and let `Σ_j W_j` be a
perturbation by symmetric terms, `‖W_j‖ ≤ δ_j`, each localized in a connected set `T_j` of at most
`z` vertices. The perturbation need not be gauge invariant.

The generators of the Gauss law at a vertex do not commute. This file treats one of them, the third
component
```
G^z_v = Σ_{e out of v} L_z(e) + Σ_{e into v} R_z(e) + ψ†_v (σ_z / 2) ψ_v ,
```
which commutes with the electric energy and is diagonal in the states `|j m n⟩` of the links and in
the occupation states of the vertices, with half-integer values. The `G^z_v` of all vertices commute
with each other. They generate the gauge transformations with values in the diagonal matrices of
`SU(2)`, products of operators on single links and vertices.

Let the evolution over the time `t` be divided into `n` steps, and let the gauge transformation
`e^{-iθ_k Σ_v a_v 2 G^z_v}`, `θ_k = 2π (2k + 1) / (4 μ n)`, `μ = (r + 1)^N`, follow the step `k`,
where `a_v` are integers that do not depend on the Hamiltonian, `1 ≤ a_v ≤ (r + 1)^{N - 1}`, the
balls of radius `z - 1` have at most `N` vertices, and the perturbation changes the numbers
`2 j_e`, `n_v` and `2 G^z_v` by at most `r`. Then for every function `|h| ≤ 1` and every vertex
`h(2 G^z_v)` is conserved, in the operator norm on all states, up to
```
(2 r + 1)^p 2 δ₀ ( √(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2 ),
```
`τ = t / n`, where `δ₀` bounds the strength of the perturbation at a vertex, `ν₀` twice the strength
of the terms near a term of the perturbation, and `p` twice the number of vertices plus the number
of links of a set `T_j` (`LGT.SU2Lattice.Untruncated.exists_chirped_protection_le`). If
`G^z_v = l / 2` initially, the same number bounds the part of the state with another value of
`G^z_v`. The bound contains neither the number of vertices, nor the spins, nor the coupling `g²`,
and tends to zero like `√(τ ln (1/τ))` for a fixed time `t`.

**What is not protected.** A gauge-invariant state satisfies `G^z_v = 0`, but `G^z_v = 0` does not
imply gauge invariance: a perturbation can lead to states with a total spin `1` at `v` and
`G^z_v = 0`. The rotations about one axis do not suppress such transitions. For the full Gauss law
the projections onto the gauge-invariant states at a vertex take the place of `G^z_v`; with a
cutoff of the spin see `LGTLean.Models.SU2Lattice.TruncatedFermions` for the penalty.

*Sources.* The Hamiltonian is arXiv:1503.02312v2, `eq:KS_Ham`; the generators are those of Zohar and
Burrello, arXiv:1409.3085v2, `gausscharge` (lines 371–375). Gauge transformations between the steps
of a simulation: Tran, Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`), lines 247–333.
The angles and the bound are not taken from a source.
-/

open Finset ManyBody ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E]

local notation "𝕊" => RepBasis.system D (normCoupling D hD) Λ

/-- **The third component of the Gauss law of `SU(2)`** at the vertex `v`,
`G^z_v = Σ_{e out of v} L_z(e) + Σ_{e into v} R_z(e) + ψ†_v (σ_z / 2) ψ_v`.
Source: arXiv:1409.3085v2, `gausscharge`, lines 371–375. -/
def gaussOp (v : V) : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  (𝕊).gauss (fun _ ↦ leftGen ⊤ 2) (fun _ ↦ rightGen ⊤ 2)
    (fun _ ↦ FermionFock.oneBody (spinGen 1 2)) v

omit [DecidableEq E] [LinearOrder V] [Fintype V] in
/-- Twice the value of `G^z_v` in a configuration, an integer. -/
def gaussValue [DecidableEq V] (v : V) (q : (V → SiteLabel) × (E → LinkLabel)) : ℤ :=
  ∑ e with Λ.src e = v, leftWeight (q.2 e) + ∑ e with Λ.dst e = v, rightWeight (q.2 e) +
    colourWeight (q.1 v)

section Finite

omit [LinearOrder V] [Fintype V] [Fintype E]

variable [DecidableEq V] [Finite V] [Finite E]

/-- An operator of a link that is diagonal in the states `|j m n⟩` is diagonal in the
configurations. -/
theorem linkEmb_configBasis (e : E) {A : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    {a : LinkLabel → ℂ} (hA : ∀ k, A (linkBasis k) = a k • linkBasis k)
    (q : (V → SiteLabel) × (E → LinkLabel)) :
    (𝕊).linkEmb e A (configBasis V E q) = a (q.2 e) • configBasis V E q :=
  (GaugeSystem.isFactorAction_linkEmb Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis)
    e).apply_of_eigen hA q

/-- An operator of a vertex that is diagonal in the occupation states is diagonal in the
configurations. -/
theorem matterEmb_configBasis (v : V) {A : Module.End ℂ SU2Fermion.Site} {a : SiteLabel → ℂ}
    (hA : ∀ k, A (SU2Fermion.siteBasis k) = a k • SU2Fermion.siteBasis k)
    (q : (V → SiteLabel) × (E → LinkLabel)) :
    (𝕊).matterEmb v A (configBasis V E q) = a (q.1 v) • configBasis V E q :=
  (GaugeSystem.isFactorAction_matterEmb Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis)
    v).apply_of_eigen hA q

end Finite

omit [Fintype V] in
/-- **`G^z_v` is diagonal in the configurations**, with half-integer values. -/
theorem gaussOp_configBasis [Finite V] (v : V) (q : (V → SiteLabel) × (E → LinkLabel)) :
    gaussOp D hD Λ v (configBasis V E q) =
      ((gaussValue Λ v q : ℂ) / 2) • configBasis V E q := by
  rw [gaussOp, GaugeSystem.gauss, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sum_apply,
    matterEmb_configBasis D hD Λ v oneBody_two_siteBasis]
  simp only [linkEmb_configBasis D hD Λ _ leftGen_two_linkBasis,
    linkEmb_configBasis D hD Λ _ rightGen_two_linkBasis]
  rw [← sum_smul, ← sum_smul, ← add_smul, ← add_smul, gaussValue]
  push_cast
  rw [← sum_div, ← sum_div]
  congr 1
  ring

omit [Fintype V] in
/-- **The `G^z_v` are commuting Gauss laws localized at the vertices.** -/
theorem isGaussLaw_gaussOp : (𝕊).IsGaussLaw (fun _ ↦ FermionFock.parity) (gaussOp D hD Λ) := by
  have h1 : gaussOp D hD Λ = (𝕊).vertexCharge (fun _ ↦ FermionFock.oneBody (spinGen 1 2))
      (fun _ ↦ leftGen ⊤ 2) fun _ ↦ rightGen ⊤ 2 := funext fun v ↦ add_comm _ _
  rw [h1]
  exact GaugeSystem.isGaussLaw_vertexCharge (fun _ ↦ commute_leftGen_rightGen _ _ _ _)
    fun _ ↦ (FermionFock.commute_oneBody_parity _).symm

/-- **The net over the vertices** of the theory with all spins, in which `G^z_v` is localized at
`v`. -/
abbrev gaussNet : LocalNet ℂ V
    (Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) :=
  (𝕊).vertexNet (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (isGaussLaw_gaussOp D hD Λ)

variable {Z : Finset V} {X : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)}

omit [Fintype V] in
/-- An operator that commutes with `G^z_v` preserves its value. -/
theorem gaussValue_eq_of_commute [Finite V] {v : V} (h : Commute X (gaussOp D hD Λ v))
    {q j : (V → SiteLabel) × (E → LinkLabel)}
    (hj : (configBasis V E).repr (X (configBasis V E q)) j ≠ 0) :
    gaussValue Λ v j = gaussValue Λ v q := by
  have h1 := Module.Basis.eq_of_commute_of_repr_ne_zero (gaussOp_configBasis D hD Λ v) h hj
  exact_mod_cast (div_left_inj₀ two_ne_zero).1 h1

/-- The operators of a region change the `G^z_v` of its vertices only. -/
theorem gaussValue_eq_of_notMem (hX : X ∈ (gaussNet D hD Λ).region Z) {v : V} (hv : v ∉ Z)
    {q j : (V → SiteLabel) × (E → LinkLabel)}
    (hj : (configBasis V E).repr (X (configBasis V E q)) j ≠ 0) :
    gaussValue Λ v j = gaussValue Λ v q :=
  gaussValue_eq_of_commute D hD Λ ((gaussNet D hD Λ).commute_of_disjoint
    (disjoint_singleton_right.2 hv) hX (GaugeSystem.gaussLaw_mem_vertexNet _ _ v)) hj

/-- The operators of a region change the spins of the links with both ends in the region and the
numbers of fermions of its vertices only. -/
theorem charge_eq_of_notMem (hX : X ∈ (gaussNet D hD Λ).region Z) {i : E ⊕ V}
    (hi : i ∉ Λ.innerSites Z) {q j : (V → SiteLabel) × (E → LinkLabel)}
    (hj : (configBasis V E).repr (X (configBasis V E q)) j ≠ 0) :
    charge V E i j = charge V E i q := by
  rcases i with e | v
  · have h0 := linkEmb_configBasis D hD Λ e (electric_linkBasis fun k : ℕ ↦ (k : ℂ))
    have h1 := GaugeSystem.commute_linkEmb_of_mem_vertexNet _ _ hX
      (fun h ↦ hi (by simpa [Lattice.innerSites] using h))
      (a := LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ)) fun v ↦ (configBasis V E).ext fun k ↦ by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, gaussOp_configBasis, map_smul, h0, map_smul,
          gaussOp_configBasis, smul_comm]
    have h2 : ((j.2 e).1 : ℂ) = (q.2 e).1 :=
      Module.Basis.eq_of_commute_of_repr_ne_zero h0 h1 hj
    simp only [Sum.elim_inl]
    exact_mod_cast h2
  · have h0 := matterEmb_configBasis D hD Λ v siteNumber_siteBasis
    have h1 := GaugeSystem.commute_matterEmb_of_mem_vertexNet _ _ hX
      (v := v) (fun h ↦ hi (by simpa [Lattice.innerSites] using h))
      (a := siteNumber) (SU2Fermion.siteBasis.ext fun k ↦ by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, siteNumber_siteBasis, map_smul,
          SU2Fermion.parity_siteBasis, map_smul, siteNumber_siteBasis, smul_comm])
      fun w ↦ (configBasis V E).ext fun k ↦ by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, gaussOp_configBasis, map_smul, h0, map_smul,
          gaussOp_configBasis, smul_comm]
    have h2 : (occupation (j.1 v) : ℂ) = occupation (q.1 v) :=
      Module.Basis.eq_of_commute_of_repr_ne_zero h0 h1 hj
    rw [occupation_eq, occupation_eq] at h2
    exact_mod_cast h2

/-! ### The terms -/

section Terms

variable {P J : Type*} [Fintype P] [Fintype J] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (t : E → ℂ)

omit [Fintype P] in
/-- The plaquettes and the hopping terms are localized in the vertices of their paths. -/
theorem fluxTerms_mem (i : P ⊕ E) :
    GaugeSystem.fluxTerms (𝕊) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t i ∈
      (gaussNet D hD Λ).region (Sum.elim (fun p ↦ (plaq p).2.vertices) Λ.linkEnds i) := by
  have hJ : ∀ v, ((𝕊).matter v).IsJWString FermionFock.parity := fun _ ↦
    FermionFock.isJWString_parity D
  rcases i with p | e
  · have h1 := GaugeSystem.wilsonLoop_mem_vertexNet (S := 𝕊)
      (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (isGaussLaw_gaussOp D hD Λ)
      (plaq p).2 subset_rfl
    have h2 := GaugeSystem.wilsonLoop_mem_vertexNet (S := 𝕊)
      (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (isGaussLaw_gaussOp D hD Λ)
      (plaq p).2.reverse (subset_of_eq (Lattice.Path.vertices_reverse (plaq p).2))
    exact add_mem (Subalgebra.smul_mem _ h1 _) (Subalgebra.smul_mem _ h2 _)
  · have h1 := GaugeSystem.fermionHopping_mem_vertexNet (S := 𝕊)
      (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (isGaussLaw_gaussOp D hD Λ)
      (Z := Λ.linkEnds e) hJ
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) (subset_of_eq rfl)
    have h2 := GaugeSystem.fermionHopping_mem_vertexNet (S := 𝕊)
      (fun _ ↦ (FermionFock.isJWString_parity D).mul_self) (isGaussLaw_gaussOp D hD Λ)
      (Z := Λ.linkEnds e) hJ
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) (subset_of_eq (pair_comm _ _))
    exact add_mem (Subalgebra.smul_mem _ h1 _) (Subalgebra.smul_mem _ h2 _)

omit [Fintype P] in
/-- The plaquettes and the hopping terms commute with the `G^z_v`. -/
theorem commute_fluxTerms_gaussOp (i : P ⊕ E) (v : V) :
    Commute (GaugeSystem.fluxTerms (𝕊) (fun _ ↦ FermionFock.parity) plaq β Λ.linkPath t i)
      (gaussOp D hD Λ v) := by
  have hL : ∀ e, ((𝕊).link e).IsGenerator (spinGen 1 2) (leftGen ⊤ 2) (rightGen ⊤ 2) :=
    fun _ ↦ isGenerator_normCoupling hD 2
  have hloop : ∀ {x : V} (p : Λ.Path x x), Commute ((𝕊).wilsonLoop p) (gaussOp D hD Λ v) :=
    fun p ↦ (GaugeSystem.commute_gauss_wilsonLoop hL v p).symm
  have hhop : ∀ {x y : V} (p : Λ.Path x y),
      Commute ((𝕊).fermionHopping (fun _ ↦ FermionFock.parity) p) (gaussOp D hD Λ v) := fun p ↦
    (GaugeSystem.commute_gauss_fermionHopping hL (fun _ ↦ FermionFock.isGenerator_oneBody D _)
      (fun _ ↦ FermionFock.commute_oneBody_parity _) v p).symm
  rcases i with p | e
  · exact ((hloop _).smul_left _).add_left ((hloop _).smul_left _)
  · exact ((hhop _).smul_left _).add_left ((hhop _).smul_left _)

/-- **A local perturbation of the `SU(2)` theory that need not be gauge invariant**: symmetric terms
`W_j` with `‖W_j‖ ≤ δ_j`, localized in the sets `T_j` of vertices, that change `2 j_e`, `n_v` and
`2 G^z_v` by at most `r`. -/
structure IsPerturbation (T : J → Finset V)
    (W : J → Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) (δ : J → ℝ)
    (r : ℕ) : Prop where
  /-- The terms are localized. -/
  mem : ∀ j, W j ∈ (gaussNet D hD Λ).region (T j)
  /-- The bounds are nonnegative. -/
  nonneg : ∀ j, 0 ≤ δ j
  /-- The terms are bounded. -/
  bounded : ∀ j, IsL2Bounded (configBasis V E) (W j) (δ j)
  /-- The terms are symmetric. -/
  symm : ∀ j x y, basisInner (configBasis V E) (W j x) y = basisInner (configBasis V E) x (W j y)
  /-- The terms change `2 j_e` and `n_v` by at most `r`. -/
  charge_le : ∀ j i q q', (configBasis V E).repr (W j (configBasis V E q)) q' ≠ 0 →
    |charge V E i q' - charge V E i q| ≤ r
  /-- The terms change `2 G^z_v` by at most `r`. -/
  gauss_le : ∀ j v q q', (configBasis V E).repr (W j (configBasis V E q)) q' ≠ 0 →
    |gaussValue Λ v q' - gaussValue Λ v q| ≤ r

/-- **The third component of the Gauss law of `SU(2)` with fermions is conserved uniformly in the
spins and in the volume.** Let the balls of radius `z - 1` of the graph `Γ` have at most `N`
vertices. There are integers `1 ≤ a_v ≤ (r + 1)^{N - 1}` with the following property. Let `Σ_j W_j`
be a perturbation by symmetric terms with `‖W_j‖ ≤ δ_j`, localized in connected sets `T_j` of at
most `z` vertices, that change `2 j_e`, `n_v` and `2 G^z_v` by at most `r`. Let
`Σ_{j : v ∈ T_j} δ_j ≤ δ₀` for every vertex, let the plaquettes, hopping terms and perturbations
that meet a set `T_j` have total strength at most `ν₀ / 2`, with the bounds `4 |β_p|`, `2 |t_e|` and
`δ_{j'}`, and let `2 |T_j|` plus the number of links in `T_j` be at most `p`. Let `U` be generated
by the Kogut–Susskind Hamiltonian with all spins plus `Σ_j W_j`, and let `𝒞` be the circuit of
`n ≥ 1` steps `U(τ)`, the step `k` followed by `e^{-iθ_k Σ_v a_v 2 G^z_v}`,
`θ_k = 2π (2k + 1) / (4 μ n)`, `μ = (r + 1)^N`. Then for every vertex `x` and every function
`|h| ≤ 1`, with `t = n τ`,
`‖𝒞* h(2 G^z_x) 𝒞 - h(2 G^z_x)‖ ≤`
`(2 r + 1)^p 2 δ₀ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2)`;
and if `2 G^z_x = l` in the state `y`, the part of `𝒞 y` with `2 G^z_x ≠ l` has at most this norm
times `‖y‖`. -/
theorem exists_chirped_protection_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (Γ : SimpleGraph V)
    {z N : ℕ} (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (r + 1) ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {g2 : ℝ} {m : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)} {δ : J → ℝ}
        {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)} {p : ℕ} {δ₀ ν₀ : ℝ},
        IsPerturbation D hD Λ T W δ r → (∀ j, IsConnectedIn Γ (T j)) → (∀ j, #(T j) ≤ z) →
        (∀ j, #(Λ.innerSites (T j)) + #(T j) ≤ p) → (∀ v, ∑ j with v ∈ T j, δ j ≤ δ₀) →
        (∀ j, 2 * ∑ i ∈ meetingTerms (Sum.elim (Sum.elim (fun p ↦ (plaq p).2.vertices) Λ.linkEnds)
          T) (.inr j), Sum.elim (GaugeSystem.fluxTermBound (Fin 2) β t) δ i ≤ ν₀) →
        0 ≤ ν₀ → IsGeneratedBy (configBasis V E) U
          (hermitianHamiltonian D hD Λ plaq β g2 m t + ∑ j, W j) →
        ∀ (x : V) {n : ℕ}, 0 < n → ∀ τ : ℝ,
        (∀ {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → ‖conjIsometry (chirpedCircuit
              (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ v q) U
              ((r + 1 : ℝ) ^ N) τ n) (diagonalL2 fun q ↦ h (gaussValue Λ x q)) -
            diagonalL2 fun q ↦ h (gaussValue Λ x q)‖ ≤
          (2 * r + 1 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2))) ∧
        ∀ {l : ℤ} {y : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)},
          y ∈ cutoffSpace (fun q ↦ gaussValue Λ x q = l) →
          ‖(chirpedCircuit (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ v q) U
              ((r + 1 : ℝ) ^ N) τ n : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
                ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)) y -
            (cutoffSpace fun q ↦ gaussValue Λ x q = l).starProjection
              ((chirpedCircuit (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ v q) U
              ((r + 1 : ℝ) ^ N) τ n : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
                ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)) y)‖ ≤
          (2 * r + 1 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (r + 1 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)) * ‖y‖ := by
  obtain ⟨a, ha, key⟩ := exists_chirped_charge_protection_le (configBasis V E) Γ hN r
  refine ⟨a, ha, ?_⟩
  intro P J _ _ plaq β g2 m t T W δ U p δ₀ ν₀ hW hconn hz hp hδ hν hν0 hU x n hn τ
  have h0 := (isUnitary D hD Λ).isDiagonalAddTerms plaq β Λ.linkPath t
    (diagTerm_configBasis D hD Λ g2 m) (fun _ ↦ List.nodup_singleton _) hloop
  have hmem : ∀ i, Sum.elim (GaugeSystem.fluxTerms (𝕊) (fun _ ↦ FermionFock.parity) plaq β
      Λ.linkPath t) W i ∈ (gaussNet D hD Λ).region
        (Sum.elim (Sum.elim (fun p ↦ (plaq p).2.vertices) Λ.linkEnds) T i) := by
    rintro (i | j)
    exacts [fluxTerms_mem D hD Λ plaq β t i, hW.mem j]
  have hloc := isLocalChange_of_mem hmem (g := charge V E) (G := gaussValue Λ)
    (Y := Λ.innerSites) (fun h ↦ Λ.disjoint_innerSites h)
    (fun hX i hi q j hj ↦ charge_eq_of_notMem D hD Λ hX hi hj)
    fun hX v hv q j hj ↦ gaussValue_eq_of_notMem D hD Λ hX hv hj
  rw [Sum.comp_elim] at hloc
  refine key (f := chargeEnergy g2 m) ?_ hloc
    (fun i v q j hj ↦ gaussValue_eq_of_commute D hD Λ
      (commute_fluxTerms_gaussOp D hD Λ plaq β t i v) hj)
    (fun j i q q' hq ↦ hW.charge_le j i q q' hq) (fun j v q q' hq ↦ hW.gauss_le j v q q' hq)
    hconn hz hp hδ hν hν0 hU x hn τ
  have h1 := h0.add_terms hW.nonneg hW.bounded hW.symm
  rw [hermitianHamiltonian_eq]
  rwa [funext (diagEnergy_eq_sum_chargeEnergy g2 m)] at h1

end Terms

end Untruncated

end SU2Lattice

end LGT

end
