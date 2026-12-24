/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.RotatedSimulation
import LGTLean.Models.FluxMatter.Trotter
import LGTLean.Net.ProductFormula.ChirpedCharges

/-!
# Protection of the Gauss law of `U(1)` with fermions, uniformly in the flux and in the volume

Let `H₀` be the Kogut–Susskind Hamiltonian of `U(1)` with staggered fermions on a finite lattice of
any kind, with arbitrary integer fluxes, arbitrary electric energies `f_e(E_e)`, masses, magnetic
couplings and hopping amplitudes, and let `Σ_j W_j` be a perturbation by symmetric terms,
`‖W_j‖ ≤ δ_j`, each localized in a connected set `T_j` of at most `z` vertices, that change the flux
of a link by at most `r`. The perturbation need not be gauge invariant.

Let the evolution over the time `t` be divided into `n` steps, and let the gauge transformation
`e^{-iθ_k Σ_v a_v Q_v}`, `θ_k = 2π (2k + 1) / (4 μ n)`, follow the step `k`, where
`Q_v = div_v E + s_v - n_v` are the generators of the Gauss law and `a_v` are integers that do not
depend on the Hamiltonian, `1 ≤ a_v ≤ (2 g r + 2)^{N - 1}`, `μ = (2 g r + 2)^N`. Here at most `g`
links end at a vertex and the balls of radius `z - 1` have at most `N` vertices. Then for every
function `|h| ≤ 1` and every vertex `h(Q_v)` is conserved, in the operator norm on all states, up to
```
(4 g r + 3)^p 2 δ₀ ( √(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2 ),
```
`τ = t / n`, where `δ₀` bounds the strength of the perturbation at a vertex, `ν₀` twice the strength
of the terms near a term of the perturbation, and `p` twice the number of vertices plus the number
of links of a set `T_j` (`LGT.FluxMatter.exists_chirped_protection_le`). The same number bounds the
part of the state that violates the Gauss law, if it holds initially. The bound contains neither
the number of vertices nor the fluxes of the state nor the electric energies, and tends to zero
like `√(τ ln (1/τ))` for a fixed time `t`.

**Why the angles grow.** With one repeated rotation no bound of this kind holds uniformly in the
flux: `LGTLean.Models.FluxMatter.RotationResonance`. Neither does it for a penalty
`λ Σ_v a_v Q_v`: `LGTLean.Models.FluxMatter.GaussProtectionResonance`.

*Sources.* The Hamiltonian is that of Zohar and Burrello, arXiv:1409.3085v2, `Hint` (lines
343–351) and `mag` (lines 387–390). Gauge transformations between the steps of a simulation: Tran,
Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`), lines 247–333. The angles and the bound
are not taken from a source.
-/

open Finset ManyBody ManyBody.UnitaryFlow
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E]
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The operators of a region change the Gauss laws of its vertices only. -/
theorem gaussValue_eq_of_notMem {Z : Finset V} {X : Module.End ℂ (StateSpace ℂ ℤ V E)}
    (hX : X ∈ (gaussNet c Λ s).region Z) {v : V} (hv : v ∉ Z) {q j : Config ℤ V E}
    (hj : (configBasis ℤ V E).repr (X (configBasis ℤ V E q)) j ≠ 0) :
    gaussValue Λ s v j = gaussValue Λ s v q := by
  have h1 : Commute X (gaussOp c Λ s v) :=
    (gaussNet c Λ s).commute_of_disjoint (disjoint_singleton_right.2 hv) hX
      (gaussLaw_mem_vertexNet (S := system (integerPairing c) 1 (integerPairing_one c) Λ s)
        (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ s) v)
  exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (gaussOp_configBasis c Λ s v) h1 hj

/-- The operators of a region change the occupations of its vertices only. -/
theorem occupation_eq_of_notMem {Z : Finset V} {X : Module.End ℂ (StateSpace ℂ ℤ V E)}
    (hX : X ∈ (gaussNet c Λ s).region Z) {v : V} (hv : v ∉ Z) {q j : Config ℤ V E}
    (hj : (configBasis ℤ V E).repr (X (configBasis ℤ V E q)) j ≠ 0) :
    occupationCharge (j.1 v) = occupationCharge (q.1 v) := by
  have h1 := gaussValue_eq_of_notMem c Λ s hX hv hj
  have h2 : ∀ e, v = Λ.src e ∨ v = Λ.dst e → j.2 e = q.2 e := fun e he ↦
    flux_eq_of_not_subset c Λ s hX (fun h ↦ hv (h (Λ.mem_linkEnds.2 he))) hj
  have h3 : Λ.divergence j.2 v = Λ.divergence q.2 v := by
    rw [Lattice.divergence, Lattice.divergence]
    congr 1 <;> refine sum_congr rfl fun e _ ↦ ?_ <;> split_ifs with he <;> try rfl
    exacts [h2 e (.inl he.symm), h2 e (.inr he.symm)]
  rw [gaussValue, gaussValue, gaussCharge, gaussCharge, h3] at h1
  simp only [occupationCharge]
  linarith

/-! ### The terms -/

section Terms

variable {c Λ s} {P J : Type*} [Fintype P] [Fintype J]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {f : E → ℤ → ℝ} {m : V → ℝ} {t : E → ℂ}
  {T : J → Finset V} {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ} {r : ℕ}

variable (Λ plaq T) in
/-- The vertices of the terms: the ends of a link for a hopping term, the vertices of a plaquette,
and the sets `T_j`. -/
abbrev termVertices : (E ⊕ P) ⊕ J → Finset V :=
  Sum.elim (Sum.elim Λ.linkEnds fun p ↦ (plaq p).2.vertices) T

omit [Fintype P] [Fintype J] in
theorem perturbedTerms_mem (hW : IsPerturbation c Λ s T W δ r) (i : (E ⊕ P) ⊕ J) :
    Sum.elim (hopLoopTerms c Λ s plaq β t) W i ∈
      (gaussNet c Λ s).region (termVertices Λ plaq T i) := by
  rcases i with i | j
  exacts [hopLoopTerms_mem c Λ s i, hW.mem j]

/-- The terms change the fluxes, the occupations and the Gauss laws of their vertices only. -/
theorem isLocalChange_perturbedTerms (hW : IsPerturbation c Λ s T W δ r) :
    IsLocalChange (configBasis ℤ V E) (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (charge V E)
      (gaussValue Λ s) (Λ.innerSites ∘ termVertices Λ plaq T) (termVertices Λ plaq T)
      (meetingTerms (termVertices Λ plaq T)) :=
  isLocalChange_of_mem (perturbedTerms_mem hW) Λ.disjoint_innerSites
    (fun hX i hi q j hj ↦ by
      rcases i with e | v
      · exact flux_eq_of_not_subset c Λ s hX
          (fun h ↦ hi (by simpa [Lattice.innerSites] using h)) hj
      · exact occupation_eq_of_notMem c Λ s hX
          (fun h ↦ hi (by simpa [Lattice.innerSites] using h)) hj)
    fun hX v hv q j hj ↦ gaussValue_eq_of_notMem c Λ s hX hv hj

/-- The perturbed Hamiltonian is a diagonal operator plus bounded terms. -/
theorem isDiagonalAddTerms_perturbed (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hW : IsPerturbation c Λ s T W δ r) :
    IsDiagonalAddTerms (configBasis ℤ V E)
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t +
        ∑ j, W j) (fun q ↦ ∑ i, chargeEnergy f m i (charge V E i q))
      (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (Sum.elim (termBound β t) δ) := by
  have h := (isDiagonalAddTerms_fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ
    s plaq β f m t hloop).add_terms hW.nonneg hW.bounded hW.symm
  rwa [funext (diagEnergy_eq_sum_chargeEnergy f m)] at h

omit [Fintype J] in
/-- The perturbation changes the fluxes and the occupations by at most `2 g r + 1`. -/
theorem IsPerturbation.abs_charge_sub_le (hW : IsPerturbation c Λ s T W δ r) {g : ℕ}
    (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (j : J) (i : E ⊕ V) (q q' : Config ℤ V E)
    (hq : (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0) :
    |charge V E i q' - charge V E i q| ≤ (2 * g * r + 1 : ℕ) := by
  rcases i with e | v
  · have h2 : 1 ≤ g := (card_pos.2 ⟨e, by simp [Λ.mem_linkEnds]⟩).trans_le (hg (Λ.src e))
    refine (hW.flux_le j e q q' hq).trans ?_
    exact_mod_cast (by nlinarith : r ≤ 2 * g * r + 1)
  · have h1 : (1 : ℤ) ≤ (2 * g * r + 1 : ℕ) := by exact_mod_cast Nat.le_add_left _ _
    refine le_trans ?_ h1
    simp only [charge, Sum.elim_inr, occupationCharge]
    split_ifs <;> simp

omit [Fintype J] in
/-- The perturbation changes the Gauss laws by at most `2 g r + 1`. -/
theorem IsPerturbation.abs_gaussValue_sub_le (hW : IsPerturbation c Λ s T W δ r)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {g : ℕ} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (j : J)
    (v : V) (q q' : Config ℤ V E)
    (hq : (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0) :
    |gaussValue Λ s v q' - gaussValue Λ s v q| ≤ (2 * g * r + 1 : ℕ) := by
  have h1 := FluxMatter.abs_gaussValue_sub_le Λ s hloop (hg v) (ℓ := q.2) (w := r) (q := q')
    (q' := q) (fun e ↦ hW.flux_le j e q q' hq) (fun e ↦ by simp)
  push_cast
  exact h1

variable (c Λ s) in
omit [Fintype P] in
/-- The hopping terms and the plaquettes preserve the Gauss laws. -/
theorem hopLoopTerms_preserve (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (i : E ⊕ P) (v : V)
    (q q' : Config ℤ V E)
    (hq : (configBasis ℤ V E).repr (hopLoopTerms c Λ s plaq β t i (configBasis ℤ V E q)) q' ≠ 0) :
    gaussValue Λ s v q' = gaussValue Λ s v q := by
  exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (gaussOp_configBasis c Λ s v)
    (commute_hopLoopTerms_gaussOp c Λ s hloop plaq β t i v) hq

variable (c Λ s) in
/-- **The Gauss laws of `U(1)` with fermions are conserved under rotations of linearly growing
angle, uniformly in the flux.** Let at most `g` links end at a vertex and let the balls of radius
`z - 1` of the graph `Γ` have at most `N` vertices. There are integers
`1 ≤ a_v ≤ (2 g r + 2)^{N - 1}` with the following property. Let `Σ_j W_j` be a perturbation by
symmetric terms with `‖W_j‖ ≤ δ_j`, localized in connected sets `T_j` of at most `z` vertices, that
change a flux by at most `r`, let `U` be generated by the Kogut–Susskind Hamiltonian, with any
electric energies, plus `Σ_j W_j`, and let `𝒞` be the circuit of `n ≥ 1` steps `U(τ)`, the step `k`
followed by `e^{-iθ_k Σ_v a_v Q_v}`, `θ_k = 2π (2k + 1) / (4 μ n)`, `μ = (2 g r + 2)^N`. Then for
every vertex `x` and every function `|h| ≤ 1`, with `t = n τ`,
`‖𝒞* h(Q_x) 𝒞 - h(Q_x)‖ ≤ Σ_{j : x ∈ T_j} (4 g r + 3)^{p_j} 2 δ_j`
`(√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν_j |t|) + ν_j |t| |τ| / 2)`, where `p_j` is the number of
the links with both ends in `T_j` plus `2 |T_j|`, and `ν_j` is twice the sum of the bounds
`|t_e|`, `2 |β_p|`, `δ_{j'}` of the terms that meet `T_j`. -/
theorem exists_chirped_protection (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (Γ : SimpleGraph V)
    {z N g : ℕ} (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * r + 2) ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {f : E → ℤ → ℝ} {m : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ}
        {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}, IsPerturbation c Λ s T W δ r →
        (∀ j, IsConnectedIn Γ (T j)) → (∀ j, #(T j) ≤ z) →
        IsGeneratedBy (configBasis ℤ V E) U
          (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
            plaq β f m t + ∑ j, W j) →
        ∀ (x : V) {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → ∀ {n : ℕ}, 0 < n → ∀ τ : ℝ,
        ‖conjIsometry (chirpedCircuit (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ s v q) U
              ((2 * g * r + 2 : ℝ) ^ N) τ n) (diagonalL2 fun q ↦ h (gaussValue Λ s x q)) -
            diagonalL2 fun q ↦ h (gaussValue Λ s x q)‖ ≤
          ∑ j with x ∈ T j, (4 * g * r + 3 : ℝ) ^ (#(Λ.innerSites (T j)) + #(T j)) * (2 * δ j *
            (√(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + 2 * (∑ i ∈ meetingTerms (termVertices Λ plaq T) (.inr j),
                Sum.elim (termBound β t) δ i) * |n * τ|) +
              2 * (∑ i ∈ meetingTerms (termVertices Λ plaq T) (.inr j),
                Sum.elim (termBound β t) δ i) * |n * τ| * |τ| / 2)) := by
  have hρ : (((2 * g * r + 1 : ℕ) : ℤ) + 1) = 2 * g * r + 2 := by push_cast; ring
  have hρ1 : (((2 * g * r + 1 : ℕ) : ℝ) + 1) = 2 * g * r + 2 := by push_cast; ring
  have hρ2 : (2 * ((2 * g * r + 1 : ℕ) : ℝ) + 1) = 4 * g * r + 3 := by push_cast; ring
  obtain ⟨a, ha, key⟩ := exists_chirped_charge_protection (configBasis ℤ V E) Γ hN
    (2 * g * r + 1)
  rw [hρ] at ha
  simp only [hρ1, hρ2] at key
  refine ⟨a, ha, ?_⟩
  intro P J _ _ plaq β f m t T W δ U hW hconn hz hU
  have hloc := isLocalChange_perturbedTerms (plaq := plaq) (β := β) (t := t) hW
  rw [termVertices, Sum.comp_elim] at hloc
  exact key (isDiagonalAddTerms_perturbed hloop hW) hloc
    (hopLoopTerms_preserve c Λ s hloop) (fun j ↦ hW.abs_charge_sub_le hg j)
    (fun j ↦ hW.abs_gaussValue_sub_le hloop hg j) hconn hz hU

variable (c Λ s) in
/-- **The Gauss laws of `U(1)` with fermions are conserved uniformly in the flux and in the
volume.** In the setting of `LGT.FluxMatter.exists_chirped_protection` let
`Σ_{j : v ∈ T_j} δ_j ≤ δ₀` for every vertex, let the terms that meet a set `T_j` have total
strength at most `ν₀ / 2`, and let `2 |T_j|` plus the number of links in `T_j` be at most `p`. Then
`‖𝒞* h(Q_x) 𝒞 - h(Q_x)‖ ≤`
`(4 g r + 3)^p 2 δ₀ (√(|t| |τ| (1 + 2 μ (1 + ln n))) (1 + ν₀ |t|) + ν₀ |t| |τ| / 2)`
for every vertex `x` and every function `|h| ≤ 1`; and if `Q_x = l` in the state `y`, the part of
`𝒞 y` with `Q_x ≠ l` has at most this norm times `‖y‖`. -/
theorem exists_chirped_protection_le (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (Γ : SimpleGraph V)
    {z N g : ℕ} (hN : ∀ x, #(graphBall Γ x (z - 1)) ≤ N) (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    (r : ℕ) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * r + 2) ^ (N - 1)) ∧
      ∀ {P J : Type*} [Fintype P] [Fintype J] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
        {f : E → ℤ → ℝ} {m : V → ℝ} {t : E → ℂ} {T : J → Finset V}
        {W : J → Module.End ℂ (StateSpace ℂ ℤ V E)} {δ : J → ℝ}
        {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)} {p : ℕ} {δ₀ ν₀ : ℝ}, IsPerturbation c Λ s T W δ r →
        (∀ j, IsConnectedIn Γ (T j)) → (∀ j, #(T j) ≤ z) →
        (∀ j, #(Λ.innerSites (T j)) + #(T j) ≤ p) → (∀ v, ∑ j with v ∈ T j, δ j ≤ δ₀) →
        (∀ j, 2 * ∑ i ∈ meetingTerms (termVertices Λ plaq T) (.inr j),
          Sum.elim (termBound β t) δ i ≤ ν₀) →
        0 ≤ ν₀ → IsGeneratedBy (configBasis ℤ V E) U
          (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
            plaq β f m t + ∑ j, W j) →
        ∀ (x : V) {n : ℕ}, 0 < n → ∀ τ : ℝ,
        (∀ {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → ‖conjIsometry (chirpedCircuit
              (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ s v q) U
              ((2 * g * r + 2 : ℝ) ^ N) τ n) (diagonalL2 fun q ↦ h (gaussValue Λ s x q)) -
            diagonalL2 fun q ↦ h (gaussValue Λ s x q)‖ ≤
          (4 * g * r + 3 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2))) ∧
        ∀ {l : ℤ} {y : ℓ²(Config ℤ V E, ℂ)}, y ∈ cutoffSpace (fun q ↦ gaussValue Λ s x q = l) →
          ‖(chirpedCircuit (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ s v q) U
              ((2 * g * r + 2 : ℝ) ^ N) τ n : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)) y -
            (cutoffSpace fun q ↦ gaussValue Λ s x q = l).starProjection
              ((chirpedCircuit (diagonalFlow fun q ↦ ∑ v, (a v : ℝ) * gaussValue Λ s v q) U
              ((2 * g * r + 2 : ℝ) ^ N) τ n : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)) y)‖ ≤
          (4 * g * r + 3 : ℝ) ^ p * (2 * δ₀ *
            (√(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)) * ‖y‖ := by
  have hρ : (((2 * g * r + 1 : ℕ) : ℤ) + 1) = 2 * g * r + 2 := by push_cast; ring
  have hρ1 : (((2 * g * r + 1 : ℕ) : ℝ) + 1) = 2 * g * r + 2 := by push_cast; ring
  have hρ2 : (2 * ((2 * g * r + 1 : ℕ) : ℝ) + 1) = 4 * g * r + 3 := by push_cast; ring
  obtain ⟨a, ha, key⟩ := exists_chirped_charge_protection_le (configBasis ℤ V E) Γ hN
    (2 * g * r + 1)
  rw [hρ] at ha
  simp only [hρ1, hρ2] at key
  refine ⟨a, ha, ?_⟩
  intro P J _ _ plaq β f m t T W δ U p δ₀ ν₀ hW hconn hz hp hδ hν hν0 hU
  have hloc := isLocalChange_perturbedTerms (plaq := plaq) (β := β) (t := t) hW
  rw [termVertices, Sum.comp_elim] at hloc
  exact key (isDiagonalAddTerms_perturbed hloop hW) hloc
    (hopLoopTerms_preserve c Λ s hloop) (fun j ↦ hW.abs_charge_sub_le hg j)
    (fun j ↦ hW.abs_gaussValue_sub_le hloop hg j) hconn hz hp hδ hν hν0 hU

end Terms

end FluxMatter

end LGT

end
