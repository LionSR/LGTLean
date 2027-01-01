/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicCubes
import LGTLean.Reduction.Digital.ControlledGaugeMatter

/-!
# The digital algorithm on the hypercubic torus

The digital algorithm of arXiv:1804.02082 for a lattice gauge theory in three space dimensions,
on the periodic hypercubic lattice `(ℤ_L)^d` with `L` even, for every `d`. Every even cube holds
one control, a copy of the gauge group prepared in `|e⟩`. The Hamiltonian is split as (`HamTrot`,
line 242)

`H = H_E + H_M + Σ_{π,a} H_{B,πa} + Σ_{μ,a} H_{GM,μa}`,

where `H_{B,πa}` collects the plaquettes of the plane `π` at the cubes of parity `a` and
`H_{GM,μa}` the gauge–matter terms of the links of direction `μ` at these cubes
(`LGT.Digital.sum_cubePartHamiltonian`). There are `d(d - 1)` magnetic and `2d` gauge–matter
parts, six of each for `d = 3`. Every part has a circuit that realizes its evolution exactly:

* `H_{B,πa}`: every control is translated by the holonomy of the plaquette of the plane `π` at its
  cube, by four simultaneous interactions of all controls with one link each
  (`LGT.Digital.plaquetteTranslation_eq`); the controls evolve under
  `H̃_B = λ_B Tr(Ũ + Ũ†)`; the translation is undone (lines 381–391);
* `H_{GM,μa}`: the links rotate the matter at their sources, the fermions tunnel freely and the
  rotation is undone (lines 428–433); or the same with every interaction mediated by the controls
  (lines 501–515, `LGT.Digital.controlledGaugeMatterStep`);
* `H_E` and `H_M` are sums of local terms and evolve directly (line 518).

For the odd parts the controls are moved by one unit vector `κ̂` onto the odd cubes. Each circuit
acts on `|ψ⟩ ⊗ |e, …, e⟩` as the evolution of its part and returns the controls to `|e, …, e⟩`
(`LGT.Digital.cubeCircuit_mul_attachKet`), so every sequence of circuits, with any times and in any
order, acts as the corresponding product of evolutions (`LGT.Digital.cubeWord_mul_attachKet`).
This covers the time step `W_τ = W_M W_E W_{GM,3o} ⋯ W_{GM,1e} W_B` of the source (`sequence`,
line 520) as well as the first- and second-order product formulas (lines 528–560). The magnetic
circuits in any order give `W_B = e^{-iτH_B}` with no error
(`LGT.Digital.list_prod_exp_magnetic`, line 391). The evolution of every part is gauge invariant
(`LGT.Digital.commute_gauge_exp_cubePartHamiltonian`, line 525), so the digitization does not break
the gauge symmetry.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 236–526.
The third plaquette isometry of the source, `S^{5894}` (line 298), traverses the plaquette of
`H_{B,3}` (line 260) backwards; the two orientations have the same `Tr U_□ + h.c.`, and here the
plane `(μ, ν)` is always traversed with `μ < ν`.

**Scope restriction (finite groups, even torus):** `G` is finite, the links are in the
group-element basis of a system of matrices, and the lattice is the periodic one of even side; the
source allows compact groups. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.Digital.CubePart` — the parts of the Hamiltonian.
* `LGT.Digital.cubePartHamiltonian` — `H_{B,πa}`, `H_E`, `H_M`, `H_{GM,μa}`.
* `LGT.Digital.plaquetteTranslation` — the four simultaneous link interactions.
* `LGT.Digital.cubeCircuit` — the circuit of a part.

## Main results

* `LGT.Digital.sum_cubePartHamiltonian` — `HamTrot`.
* `LGT.Digital.cubeCircuit_mul_attachKet` — every circuit is exact.
* `LGT.Digital.cubeWord_mul_attachKet` — every sequence of circuits is exact.
* `LGT.Digital.list_prod_exp_magnetic` — the magnetic parts combine to `e^{sH_B}`.
* `LGT.Digital.commute_gauge_exp_cubePartHamiltonian` — every factor is gauge invariant.
-/

open Matrix NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Digital

open GaugeSystem

/-- **The parts of the Hamiltonian** in the digital algorithm: the plaquettes of a plane at the
cubes of one parity, the electric and the mass terms, and the gauge–matter terms of the links of a
direction at the cubes of one parity. arXiv:1804.02082, `HamTrot`, line 242. -/
inductive CubePart (d : ℕ)
  | magnetic (π : Plane d) (a : ZMod 2)
  | electric
  | mass
  | gaugeMatter (μ : Fin d) (a : ZMod 2)

/-- The configurations of the links of the hypercubic torus and of the matter. -/
abbrev HypercubicConfig (L d : ℕ) (G M : Type*) : Type _ :=
  ((Fin d → ZMod L) × Fin d → G) × M

/-- Equality of configurations of the links, the matter and the controls is decidable. The
instance is stated because the search for it exceeds the default bounds. -/
instance {L d : ℕ} [NeZero L] (hL : 2 ∣ L) {G M : Type*} [DecidableEq G] [DecidableEq M] :
    DecidableEq (HypercubicConfig L d G M × (EvenCube (d := d) hL → G)) :=
  instDecidableEqProd

/-! ### The parts -/

section Parts

variable {L d : ℕ} [NeZero L] (hL : 2 ∣ L) {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {AL : (Fin d → ZMod L) × Fin d → Type*}
  {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [LinearOrder (Fin d → ZMod L)]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜} (sgn : ∀ v, AM v)
  (K : S.KogutSusskind ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2})
    (((Fin d → ZMod L) × Fin d) × Bool)) (t t' : (Fin d → ZMod L) × Fin d → ℂ)

omit [NeZero L] [LinearOrder (Fin d → ZMod L)] in
/-- **The magnetic term of the plaquette of the plane `π` at `x`**, in both orientations:
`β_+ Tr U_□ + β_- Tr U_□†`. arXiv:1804.02082, lines 256–260. -/
def planeTerm (π : Plane d) (x : Fin d → ZMod L) : 𝒜 :=
  K.plaquetteCoupling (x, π.forward) • S.wilsonLoop (hypercubicPlaquette x π.val.1 π.val.2) +
    K.plaquetteCoupling (x, π.backward) • S.wilsonLoop (hypercubicPlaquette x π.val.2 π.val.1)

/-- **The Hamiltonian of a part**: `H_{B,πa} = Σ_{x of parity a} H_{B,π}(x)`, `H_E`, `H_M` and
`H_{GM,μa} = Σ_{x of parity a} H_GM(x, μ)`. arXiv:1804.02082, lines 256–264 and 397–403. -/
def cubePartHamiltonian : CubePart d → 𝒜
  | .magnetic π a => ∑ x with hypercubicParity hL x = a, planeTerm K π x
  | .electric => S.electric K.electric
  | .mass => ∑ v, S.matterEmb v (K.mass v)
  | .gaugeMatter μ a =>
    ∑ x with hypercubicParity hL x = a, S.gaugeMatterTerm sgn (t (x, μ)) (t' (x, μ)) (x, μ)

omit [LinearOrder (Fin d → ZMod L)] in
/-- **The magnetic parts add up to the magnetic Hamiltonian** `H_B`. arXiv:1804.02082,
lines 256–264. -/
theorem sum_planeTerm
    (hP : K.plaquette = fun p ↦ ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩) :
    ∑ π, ∑ a, ∑ x with hypercubicParity hL x = a, planeTerm K π x =
      ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2 := by
  simp only [Finset.sum_fiberwise]
  rw [hP, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ (sum_ne_directions fun q ↦
    K.plaquetteCoupling (x, q) • S.wilsonLoop (hypercubicPlaquette x q.val.1 q.val.2)).symm

/-- **The splitting of the Hamiltonian** (`HamTrot`):
`H = Σ_{π,a} H_{B,πa} + H_E + H_M + Σ_{μ,a} H_{GM,μa}`, for hopping along every link and back.
arXiv:1804.02082, line 242. -/
theorem sum_cubePartHamiltonian
    (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
      (fun p ↦ ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩) K.plaquetteCoupling t t') :
    ∑ π, ∑ a, cubePartHamiltonian hL sgn K t t' (.magnetic π a) +
        cubePartHamiltonian hL sgn K t t' .electric + cubePartHamiltonian hL sgn K t t' .mass +
        ∑ μ, ∑ a, cubePartHamiltonian hL sgn K t t' (.gaugeMatter μ a) =
      K.fermionicHamiltonian sgn := by
  have hP : K.plaquette = fun p ↦ ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩ := by
    rw [hK]
    rfl
  have hGM : ∑ h, K.hopCoupling h • S.fermionHopping sgn (K.hop h).2.2 =
      ∑ μ, ∑ x, S.gaugeMatterTerm sgn (t (x, μ)) (t' (x, μ)) (x, μ) := by
    rw [hK, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [Fintype.sum_bool, add_comm]
      rfl
  rw [KogutSusskind.fermionicHamiltonian_eq, hGM]
  simp only [cubePartHamiltonian]
  rw [sum_planeTerm hL K hP]
  simp only [Finset.sum_fiberwise]
  rw [GaugeSystem.electric]
  abel

/-- **Every part of the Hamiltonian is gauge invariant.** arXiv:1804.02082, line 525. -/
theorem commute_gauge_cubePartHamiltonian (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    (g : (Fin d → ZMod L) → G) (k : CubePart d) :
    Commute (S.gauge g : 𝒜) (cubePartHamiltonian hL sgn K t t' k) := by
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ?_
  cases k with
  | magnetic π a => simp only [cubePartHamiltonian, planeTerm, map_sum, map_add, map_smul,
      conj_gauge_wilsonLoop]
  | electric =>
    simp only [cubePartHamiltonian, GaugeSystem.electric, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦
      S.conj_gauge_linkEmb_of_mem_invariants g e (K.electric_mem e)
  | mass =>
    simp only [cubePartHamiltonian, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦
      S.conj_gauge_matterEmb_of_mem_invariants g v (K.mass_mem v)
  | gaugeMatter μ a => simp only [cubePartHamiltonian, gaugeMatterTerm, map_sum, map_add, map_smul,
      S.conj_gauge_fermionHopping hτ]

end Parts

/-! ### The circuits -/

/-- **Circuits that each realize an evolution compose**: if the circuit `W k s` acts on
`|ψ⟩ ⊗ |v⟩` as `e^{s H_k}` on the system and returns the ancilla to `|v⟩`, then every sequence of
circuits acts as the product of the evolutions in the same order. arXiv:1804.02082, lines 391
and 518–524. -/
theorem list_prod_evolution_mul_attachKet {a b ι : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {W : ι → ℂ → Matrix (a × b) (a × b) ℂ} {H : ι → Matrix a a ℂ} {v : b → ℂ}
    (h : ∀ k s, W k s * attachKet v = attachKet v * exp (s • H k)) (w : List (ι × ℂ)) :
    (w.map fun k ↦ W k.1 k.2).prod * attachKet v =
      attachKet v * (w.map fun k ↦ exp (k.2 • H k.1)).prod :=
  list_prod_mul_attachKet (𝕜 := ℂ) (ι := ι × ℂ) (W := fun k ↦ W k.1 k.2)
    (A' := fun k ↦ exp (k.2 • H k.1)) (v := v) (fun k ↦ h k.1 k.2) w

section Circuits

variable {L d : ℕ} [NeZero L] (hL : 2 ∣ L) (κ : Fin d) {G : Type*} [Group G] [Fintype G]
  [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] [LinearOrder (Fin d → ZMod L)]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM
    (Matrix (HypercubicConfig L d G M) (HypercubicConfig L d G M) ℂ)} (sgn : ∀ v, AM v)
  (K : S.KogutSusskind ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2})
    (((Fin d → ZMod L) × Fin d) × Bool)) (t t' : (Fin d → ZMod L) × Fin d → ℂ)
  {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q)

variable (G M) in
/-- **The translation of the controls by the plaquettes of a plane**, built from the four
simultaneous interactions of all controls with one link each,
`∏_x 𝒰_1(x) ∏_x 𝒰_2(x) ∏_x 𝒰_3†(x) ∏_x 𝒰_4†(x)`, where `x` runs over the cubes holding the
controls and the links are `(x, μ)`, `(x + μ̂, ν)`, `(x + ν̂, μ)`, `(x, ν)`.
arXiv:1804.02082, lines 283–285 and 383. -/
def plaquetteTranslation (π : Plane d) (a : ZMod 2) :
    Matrix (HypercubicConfig L d G M × (EvenCube (d := d) hL → G))
      (HypercubicConfig L d G M × (EvenCube (d := d) hL → G)) ℂ :=
  registerCopy G M (fun j ↦ (cubeSite hL κ a j, π.val.1)) *
    registerCopy G M (fun j ↦ (cubeSite hL κ a j + Pi.single π.val.1 1, π.val.2)) *
    (registerCopy G M fun j ↦ (cubeSite hL κ a j + Pi.single π.val.2 1, π.val.1))ᴴ *
    (registerCopy G M fun j ↦ (cubeSite hL κ a j, π.val.2))ᴴ

omit [LinearOrder (Fin d → ZMod L)] in
/-- **The four simultaneous link interactions translate every control by the holonomy of the
plaquette at its cube.** arXiv:1804.02082, lines 283–285 and 383. -/
theorem plaquetteTranslation_eq (π : Plane d) (a : ZMod 2) :
    plaquetteTranslation hL κ G M π a =
      ctrlMul ℂ fun q j ↦
        (hypercubicPlaquette (cubeSite hL κ a j) π.val.1 π.val.2).holonomy q.1 := by
  simp only [plaquetteTranslation, registerCopy, conjTranspose_ctrlMul, ctrlMul_mul]
  congr 1
  funext q j
  simp [holonomy_hypercubicPlaquette, mul_assoc]

variable (D) in
/-- **The Hamiltonian of the controls**, `H̃_B = Σ_j (β_+ Tr Ũ_j + β_- Tr Ũ_j†)`, a sum of terms of
single controls, with the couplings of the plaquettes of the plane `π` at their cubes.
arXiv:1804.02082, lines 291–293 and 384. -/
def controlHamiltonian (π : Plane d) (a : ZMod 2) :
    Matrix (EvenCube (d := d) hL → G) (EvenCube (d := d) hL → G) ℂ :=
  diagonal fun h ↦ ∑ j, (K.plaquetteCoupling (cubeSite hL κ a j, π.forward) * (D (h j)).trace +
    K.plaquetteCoupling (cubeSite hL κ a j, π.backward) * (D (h j)⁻¹).trace)

/-- **The circuit of a part of the Hamiltonian**, with `s = -iτ`. For the magnetic parts the
controls are translated, evolve under `H̃_B` and are translated back; the electric and mass terms
evolve directly; for the gauge–matter parts `mediated` chooses between the circuit in which the
links and the fermions interact directly and the one in which all interactions go through the
controls. arXiv:1804.02082, lines 381–391, 428–433, 501–515 and 518. -/
def cubeCircuit (mediated : Bool) (k : CubePart d) (s : ℂ) :
    Matrix (HypercubicConfig L d G M × (EvenCube (d := d) hL → G))
      (HypercubicConfig L d G M × (EvenCube (d := d) hL → G)) ℂ :=
  match k with
  | .magnetic π a =>
    (plaquetteTranslation hL κ G M π a)ᴴ *
      ((1 : Matrix (HypercubicConfig L d G M) (HypercubicConfig L d G M) ℂ) ⊗ₖ
        exp (s • controlHamiltonian hL κ D K π a)) * plaquetteTranslation hL κ G M π a
  | .electric => exp (s • S.electric K.electric) ⊗ₖ 1
  | .mass => exp (s • ∑ v, S.matterEmb v (K.mass v)) ⊗ₖ 1
  | .gaugeMatter μ a =>
    let ε : EvenCube hL → (Fin d → ZMod L) × Fin d := fun j ↦ (cubeSite hL κ a j, μ)
    let W := S.parallelGaugeMatterUnit hQ (Finset.univ.toList.map ε)
    if mediated then controlledGaugeMatterStep S sgn ε t t' s
    else ((W : Matrix _ _ ℂ) * exp (s • ∑ j, S.hoppingTerm sgn (t (ε j)) (t' (ε j)) (ε j)) *
      (↑W⁻¹ : Matrix _ _ ℂ)) ⊗ₖ 1

variable (D) in
omit [NeZero L] [LinearOrder (Fin d → ZMod L)] [Fintype G] [DecidableEq G] [Fintype n]
  [DecidableEq n] [Fintype M] [DecidableEq M] in
/-- The two orientations of a plaquette have inverse holonomies. -/
theorem holonomy_plane_backward (π : Plane d) (x : Fin d → ZMod L)
    (g : (Fin d → ZMod L) × Fin d → G) :
    (hypercubicPlaquette x π.val.2 π.val.1).holonomy g =
      ((hypercubicPlaquette x π.val.1 π.val.2).holonomy g)⁻¹ :=
  holonomy_hypercubicPlaquette_swap g x π.val.1 π.val.2

include hQ hdiag in
omit [LinearOrder (Fin d → ZMod L)] in
/-- In the group-element basis the magnetic part of a plane and a parity is diagonal. -/
theorem sum_planeTerm_eq_diagonal (π : Plane d) (a : ZMod 2) :
    ∑ x with hypercubicParity hL x = a, planeTerm K π x =
      diagonal fun q ↦ ∑ x with hypercubicParity hL x = a,
        (K.plaquetteCoupling (x, π.forward) *
            (D ((hypercubicPlaquette x π.val.1 π.val.2).holonomy q.1)).trace +
          K.plaquetteCoupling (x, π.backward) *
            (D ((hypercubicPlaquette x π.val.1 π.val.2).holonomy q.1)⁻¹).trace) := by
  rw [diagonal_finsetSum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [planeTerm, wilsonLoop_eq_diagonal hQ hdiag, wilsonLoop_eq_diagonal hQ hdiag,
    ← diagonal_smul, ← diagonal_smul, diagonal_add]
  congr 1
  funext q
  simp only [Pi.smul_apply, smul_eq_mul, holonomy_hypercubicPlaquette_swap _ x π.val.1 π.val.2]

include hdiag in
/-- **Every circuit is exact**: on `|ψ⟩ ⊗ |e, …, e⟩` it acts as the evolution of its part of the
Hamiltonian on the links and the matter, and returns every control to `|e⟩`. For the magnetic
parts this is `timeevmag` (lines 388–390); for the gauge–matter parts lines 434–437 and
509–515. -/
theorem cubeCircuit_mul_attachKet (hτ : ∀ v, sgn v ∈ (S.matter v).invariants) (mediated : Bool)
    (k : CubePart d) (s : ℂ) :
    cubeCircuit hL κ sgn K t t' hQ mediated k s *
        attachKet (Pi.single (1 : EvenCube (d := d) hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenCube (d := d) hL → G) (1 : ℂ)) *
        exp (s • cubePartHamiltonian hL sgn K t t' k) := by
  cases k with
  | magnetic π a =>
    rw [cubeCircuit, plaquetteTranslation_eq, controlHamiltonian, cubePartHamiltonian,
      sum_planeTerm_eq_diagonal hL K hQ hdiag, ctrlMul_digital_evolution]
    congr 4
    funext q
    exact sum_cubeSite hL κ a fun x ↦ K.plaquetteCoupling (x, π.forward) *
        (D ((hypercubicPlaquette x π.val.1 π.val.2).holonomy q.1)).trace +
      K.plaquetteCoupling (x, π.backward) *
        (D ((hypercubicPlaquette x π.val.1 π.val.2).holonomy q.1)⁻¹).trace
  | electric => exact kronecker_one_mul_attachKet _ _
  | mass => exact kronecker_one_mul_attachKet _ _
  | gaugeMatter μ a =>
    have hsum := sum_cubeSite hL κ a fun x ↦
      S.gaugeMatterTerm sgn (t (x, μ)) (t' (x, μ)) (x, μ)
    rw [cubePartHamiltonian, ← hsum]
    cases mediated with
    | true =>
      exact controlledGaugeMatterStep_mul_attachKet hQ hdiag sgn hτ
        (ε := fun j ↦ (cubeSite hL κ a j, μ)) (src_link_injective hL κ μ a)
        (src_link_ne_dst_link hL κ μ a) t t' s
    | false =>
      have key := S.parallelGaugeMatter_evolution sgn hτ
        (fun e ↦ S.isGaugeMatterUnit_gaugeMatterUnit (hQ e) _) t t' s
        (Finset.univ.toList.map fun j : EvenCube hL ↦ (cubeSite hL κ a j, μ))
        (by
          rw [List.map_map]
          exact (Finset.nodup_toList _).map (src_link_injective hL κ μ a))
        (by
          simp only [List.mem_map]
          rintro _ ⟨j, -, rfl⟩ _ ⟨j', -, rfl⟩
          exact src_link_ne_dst_link hL κ μ a j j')
      simp only [List.map_map, Function.comp_def, Finset.sum_map_toList] at key
      rw [cubeCircuit]
      simp only [Bool.false_eq_true, ite_false, GaugeSystem.parallelGaugeMatterUnit, List.map_map,
        Function.comp_def]
      rw [key, kronecker_one_mul_attachKet]

include hdiag in
/-- **Every sequence of circuits is exact**: circuits of the parts `k` with times `s`, in any
order, act on `|ψ⟩ ⊗ |e, …, e⟩` as the product of the evolutions `e^{s H_k}` in the same order.
This contains the time step `W_τ` (`sequence`, line 520) and the product formulas of every
order. -/
theorem cubeWord_mul_attachKet (hτ : ∀ v, sgn v ∈ (S.matter v).invariants) (mediated : Bool)
    (w : List (CubePart d × ℂ)) :
    (w.map fun k ↦ cubeCircuit hL κ sgn K t t' hQ mediated k.1 k.2).prod *
        attachKet (Pi.single (1 : EvenCube (d := d) hL → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : EvenCube (d := d) hL → G) (1 : ℂ)) *
        (w.map fun k ↦ exp (k.2 • cubePartHamiltonian hL sgn K t t' k.1)).prod :=
  list_prod_evolution_mul_attachKet
    (cubeCircuit_mul_attachKet hL κ sgn K t t' hQ hdiag hτ mediated) w

include hQ hdiag in
/-- **The magnetic parts combine without error**, in any order:
`∏_{π,a} e^{s H_{B,πa}} = e^{s H_B}`. For `d = 3` this is
`W_{B,1e} W_{B,2e} W_{B,3e} W_{B,1o} W_{B,2o} W_{B,3o} = e^{-iτH_B}`.
arXiv:1804.02082, lines 266 and 391. -/
theorem list_prod_exp_magnetic
    (hP : K.plaquette = fun p ↦ ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩)
    {l : List (Plane d × ZMod 2)} (hl : l.Nodup) (hmem : ∀ q, q ∈ l) (s : ℂ) :
    (l.map fun q ↦ exp (s • cubePartHamiltonian hL sgn K t t' (.magnetic q.1 q.2))).prod =
      exp (s • ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) := by
  classical
  have hu : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (hmem i)
  rw [← sum_planeTerm hL K hP, ← Fintype.sum_prod_type
    (f := fun q : Plane d × ZMod 2 ↦ ∑ x with hypercubicParity hL x = q.2, planeTerm K q.1 x)]
  simp only [cubePartHamiltonian, sum_planeTerm_eq_diagonal hL K hQ hdiag]
  rw [list_prod_exp_smul_diagonal, ← diagonal_finsetSum]
  congr 3
  funext g
  rw [← List.sum_toFinset _ hl, hu]

/-- **The evolution of every part is gauge invariant**, so that the digitized evolution is gauge
invariant whatever the size of the time step. arXiv:1804.02082, line 525. -/
theorem commute_gauge_exp_cubePartHamiltonian (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    (g : (Fin d → ZMod L) → G) (k : CubePart d) (s : ℂ) :
    Commute (S.gauge g : Matrix _ _ ℂ) (exp (s • cubePartHamiltonian hL sgn K t t' k)) :=
  ((commute_gauge_cubePartHamiltonian hL sgn K t t' hτ g k).smul_right s).exp_right

end Circuits

end Digital

end LGT
