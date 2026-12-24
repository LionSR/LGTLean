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

variable (Λ plaq T) in
/-- The terms that have a vertex in common with a term. -/
def meetingTerms (i : (E ⊕ P) ⊕ J) : Finset ((E ⊕ P) ⊕ J) :=
  {i' | ¬Disjoint (termVertices Λ plaq T i') (termVertices Λ plaq T i)}

variable (Λ) in
/-- The links with both ends in a set of vertices, together with these vertices. -/
def innerSites (Z : Finset V) : Finset (E ⊕ V) :=
  ({e | Λ.linkEnds e ⊆ Z} : Finset E).disjSum Z

omit [Fintype V] [DecidableEq E] in
theorem disjoint_innerSites {Z Z' : Finset V} (h : Disjoint Z Z') :
    Disjoint (innerSites Λ Z) (innerSites Λ Z') := by
  rw [disjoint_left]
  rintro (e | v) h1 h2
  · simp only [innerSites, inl_mem_disjSum, mem_filter, mem_univ, true_and] at h1 h2
    exact disjoint_left.1 h (h1 (Λ.mem_linkEnds.2 (.inl rfl))) (h2 (Λ.mem_linkEnds.2 (.inl rfl)))
  · simp only [innerSites, inr_mem_disjSum] at h1 h2
    exact disjoint_left.1 h h1 h2

omit [Fintype P] [Fintype J] in
theorem perturbedTerms_mem (hW : IsPerturbation c Λ s T W δ r) (i : (E ⊕ P) ⊕ J) :
    Sum.elim (hopLoopTerms c Λ s plaq β t) W i ∈
      (gaussNet c Λ s).region (termVertices Λ plaq T i) := by
  rcases i with i | j
  exacts [hopLoopTerms_mem c Λ s i, hW.mem j]

/-- The terms change the fluxes, the occupations and the Gauss laws of their vertices only. -/
theorem isLocalChange_perturbedTerms (hW : IsPerturbation c Λ s T W δ r) :
    IsLocalChange (configBasis ℤ V E) (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (charge V E)
      (gaussValue Λ s) (fun i ↦ innerSites Λ (termVertices Λ plaq T i)) (termVertices Λ plaq T)
      (meetingTerms Λ plaq T) where
  energy_eq := by
    rintro i (e | v) hi q j hj
    · refine flux_eq_of_not_subset c Λ s (perturbedTerms_mem hW i) (fun h ↦ hi ?_) hj
      simpa [innerSites] using h
    · refine occupation_eq_of_notMem c Λ s (perturbedTerms_mem hW i) (fun h ↦ hi ?_) hj
      simpa [innerSites] using h
  charge_eq i v hv q j hj := gaussValue_eq_of_notMem c Λ s (perturbedTerms_mem hW i) hv hj
  commute i i' hi := (gaussNet c Λ s).commute_of_disjoint (by simpa [meetingTerms] using hi)
    (perturbedTerms_mem hW i') (perturbedTerms_mem hW i)
  disjoint_energy i i' hi := disjoint_innerSites (by simpa [meetingTerms] using hi)
  disjoint_charge i i' hi := by simpa [meetingTerms] using hi

/-- The perturbed Hamiltonian is a diagonal operator plus bounded terms. -/
theorem isDiagonalAddTerms_perturbed (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hW : IsPerturbation c Λ s T W δ r) :
    IsDiagonalAddTerms (configBasis ℤ V E)
      (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t +
        ∑ j, W j) (fun q ↦ ∑ i, chargeEnergy f m i (charge V E i q))
      (Sum.elim (hopLoopTerms c Λ s plaq β t) W) (Sum.elim (termBound β t) δ) := by
  have h := isDiagonalAddTerms_fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
    plaq β f m t hloop
  refine ⟨fun q ↦ ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ a, Sum.elim (hopLoopTerms c Λ s plaq β t) W a (configBasis ℤ V E q) =
        ∑ i, hopLoopTerms c Λ s plaq β t i (configBasis ℤ V E q) +
          ∑ j, W j (configBasis ℤ V E q) := Fintype.sum_sum_type _
    rw [LinearMap.add_apply, h.apply_basis, LinearMap.sum_apply, diagEnergy_eq_sum_chargeEnergy,
      add_assoc, h1]
  · rintro (i | j)
    exacts [h.nonneg i, hW.nonneg j]
  · rintro (i | j)
    exacts [h.bounded i, hW.bounded j]
  · rintro (i | j)
    exacts [h.symm i, hW.symm j]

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
          ∑ j with x ∈ T j, (4 * g * r + 3 : ℝ) ^ (#(innerSites Λ (T j)) + #(T j)) * (2 * δ j *
            (√(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) *
              (1 + 2 * (∑ i ∈ meetingTerms Λ plaq T (.inr j), Sum.elim (termBound β t) δ i) *
                |n * τ|) +
              2 * (∑ i ∈ meetingTerms Λ plaq T (.inr j), Sum.elim (termBound β t) δ i) *
                |n * τ| * |τ| / 2)) := by
  classical
  obtain ⟨χ, hχN, hχ⟩ := exists_coloring_injOn Γ hN
  set ρ : ℕ := 2 * g * r + 1 with hρ
  have hρ1 : ((ρ : ℤ) + 1) = 2 * g * r + 2 := by rw [hρ]; push_cast; ring
  refine ⟨fun v ↦ (2 * g * r + 2) ^ χ v, fun v ↦ ⟨one_le_pow₀ (by lia),
    pow_le_pow_right₀ (by lia) (Nat.le_sub_one_of_lt (hχN v))⟩, ?_⟩
  intro P J _ _ plaq β f m t T W δ U hW hconn hz hU x h hh n hn τ
  have hflux : ∀ j v q q', (configBasis ℤ V E).repr (W j (configBasis ℤ V E q)) q' ≠ 0 →
      |gaussValue Λ s v q' - gaussValue Λ s v q| ≤ ρ := fun j v q q' hj ↦ by
    have h1 := abs_gaussValue_sub_le Λ s hloop (hg v) (ℓ := q.2) (w := r) (q := q') (q' := q)
      (fun e ↦ hW.flux_le j e q q' hj) (fun e ↦ by simp)
    rw [hρ]
    push_cast
    exact h1
  have key := norm_conj_chirped_charge_sub_le (isDiagonalAddTerms_perturbed hloop hW)
    (isLocalChange_perturbedTerms hW) (x := x)
    (B := ({j | x ∈ T j} : Finset J).map Function.Embedding.inr) (r := ρ)
    (w := fun v ↦ (((2 * g * r + 2 : ℤ) ^ χ v : ℤ) : ℝ)) (μ := (2 * g * r + 2 : ℝ) ^ N)
    (by
      rintro (i | j) hi q q' hq
      · exact_mod_cast Module.Basis.eq_of_commute_of_repr_ne_zero (gaussOp_configBasis c Λ s x)
          (commute_hopLoopTerms_gaussOp c Λ s hloop plaq β t i x) hq
      · refine gaussValue_eq_of_notMem c Λ s (hW.mem j) (fun hx ↦ hi ?_) hq
        simpa using hx)
    (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      rintro (e | v) q q' hq
      · have h1 := hW.flux_le j e q q' hq
        have h2 : 1 ≤ g := (card_pos.2 ⟨e, by simp [Λ.mem_linkEnds]⟩).trans_le (hg (Λ.src e))
        refine h1.trans ?_
        rw [hρ]
        exact_mod_cast (by nlinarith : r ≤ 2 * g * r + 1)
      · have h1 : (1 : ℤ) ≤ ρ := by rw [hρ]; exact_mod_cast Nat.le_add_left _ _
        refine le_trans ?_ h1
        simp only [charge, Sum.elim_inr, occupationCharge]
        split_ifs <;> simp)
    (by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact hflux j)
    (one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 * g * r by positivity]))
    (by
      intro i hi d hd hd0 hdx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      have h1 := abs_sum_pow_mul_mem_Icc hχN (hχ (T j) (hconn j) (hz j)) hd hd0 hdx
      rw [hρ1] at h1
      have h2 : ∑ v, (((2 * g * r + 2 : ℤ) ^ χ v : ℤ) : ℝ) * d v =
          ((∑ v, (2 * g * r + 2 : ℤ) ^ χ v * d v : ℤ) : ℝ) := by push_cast; rfl
      rw [h2, ← Int.cast_abs]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩)
    hU hh hn τ
  rw [sum_map] at key
  refine key.trans_eq (sum_congr rfl fun j _ ↦ ?_)
  have h1 : (2 * ((ρ : ℕ) : ℝ) + 1) = 4 * g * r + 3 := by rw [hρ]; push_cast; ring
  rw [h1]
  rfl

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
        (∀ j, #(innerSites Λ (T j)) + #(T j) ≤ p) → (∀ v, ∑ j with v ∈ T j, δ j ≤ δ₀) →
        (∀ j, 2 * ∑ i ∈ meetingTerms Λ plaq T (.inr j), Sum.elim (termBound β t) δ i ≤ ν₀) →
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
  obtain ⟨a, ha, key⟩ := exists_chirped_protection c Λ s hloop Γ hN hg r
  refine ⟨a, ha, ?_⟩
  intro P J _ _ plaq β f m t T W δ U p δ₀ ν₀ hW hconn hz hp hδ hν hν0 hU x n hn τ
  have h1 : ∀ {h : ℤ → ℂ}, (∀ l, ‖h l‖ ≤ 1) → _ := fun hh ↦
    (key hW hconn hz hU x hh hn τ).trans (?_ : _ ≤ (4 * g * r + 3 : ℝ) ^ p * (2 * δ₀ *
      (√(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) *
        (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)))
  · exact ⟨h1, norm_sub_starProjection_le_of_conjIsometry fun h hh ↦ h1 hh⟩
  · set q₀ := √(|n * τ| * |τ| * (1 + 2 * (2 * g * r + 2 : ℝ) ^ N * (1 + Real.log n))) with hq₀
    have hq0 : 0 ≤ q₀ := Real.sqrt_nonneg _
    calc _ ≤ ∑ j with x ∈ T j, δ j * ((4 * g * r + 3 : ℝ) ^ p * (2 *
          (q₀ * (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2))) := by
          refine sum_le_sum fun j _ ↦ ?_
          have h2 := hν j
          have h3 := hW.nonneg j
          have h4 : 0 ≤ ∑ i ∈ meetingTerms Λ plaq T (.inr j), Sum.elim (termBound β t) δ i :=
            sum_nonneg fun i _ ↦ (isDiagonalAddTerms_perturbed
              (plaq := plaq) (T := T) (m := m) (f := f) hloop hW).nonneg i
          calc _ ≤ (4 * g * r + 3 : ℝ) ^ p * (2 * δ j *
                (q₀ * (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2)) := by
                gcongr
                · linarith [show (0 : ℝ) ≤ 4 * g * r by positivity]
                · exact hp j
            _ = _ := by ring
      _ ≤ δ₀ * ((4 * g * r + 3 : ℝ) ^ p * (2 *
          (q₀ * (1 + ν₀ * |n * τ|) + ν₀ * |n * τ| * |τ| / 2))) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hδ x) (by positivity)
      _ = _ := by ring

end Terms

end FluxMatter

end LGT

end
