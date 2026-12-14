/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleTorus
import TNLean.PEPS.Examples.QuantumDouble.QuantumDoubleTorusKernel

/-!
# TNLean's blocked quantum double as the pure gauge theory of a finite group

TNLean's quantum double of a finite group `G` on the `w × h` torus, `3 ≤ w, h`
(`TNLean.PEPS.quantumDoubleKHamiltonian`), is the blocked model of arXiv:1001.3807v3, Eq. (7.10),
lines 2861–2923: every site `v` of the torus carries four spins
`(x₁, x₂, x₃, x₄) ∈ G⁴`, and the Hamiltonian is the sum of three families of projector penalties,
the product-one constraint `x₁ x₂ x₃ x₄ = 1` at every site, the product-one constraint around
the hole between four sites, and the average over `G` of the coherent color change of every
native bond `e` (`TNLean.PEPS.quantumDoubleKLatticeGauge`), which multiplies the two spins of
each adjacent site meeting at `e` by `u` on one side and `u⁻¹` on the other.

This file reads the blocked model as the pure gauge theory of `G` in the group-element basis on
the lattice `LGT.QuantumDouble.blockedTorus w h`: its vertices are the native bonds of the torus,
and its links are the four spins of every site, the spin `x_{i+1}` of `v` going from the bond
`(up, right, down, left) v` in position `i` to the next one clockwise. Every site is a square
plaquette `LGT.QuantumDouble.sitePlaquette` and every hole between four sites is a square
plaquette `LGT.QuantumDouble.holePlaquette`; the lattice is the medial lattice of the torus, a
square lattice turned through `45°`. The dictionary is exact:

* the configurations of the gauge field are TNLean's four-spin configurations
  (`LGT.QuantumDouble.blockedConfigEquiv`), and the state spaces are identified by the linear
  equivalence `LGT.QuantumDouble.blockedStateEquiv`;
* TNLean's coherent color changes are the gauge transformations, the bond `e` being the vertex
  `e` (`LGT.QuantumDouble.blockedConfig_gaugeAct`); the permutation matrix of the color change
  `u` on the bond `e` is the gauge transformation `u` at the vertex `e`, and the bond average is
  the average of the gauge transformations at `e`, the vertex term `A_e` of the quantum double;
* TNLean's site and hole projectors are the flatness projectors `Π_{1,p}` of the site and hole
  plaquettes, the plaquette terms `B_p`;
* so TNLean's Hamiltonian is `Σ_p (1 - Π_{1,p}) + Σ_e (1 - A_e)`
  (`LGT.QuantumDouble.conj_quantumDoubleKHamiltonian`), and its kernel is the gauge-invariant
  ground space `LGT.GroupElement.quantumDoubleGroundSpace` of the magnetic limit
  (`LGT.QuantumDouble.map_ker_quantumDoubleKHamiltonian`).

TNLean's kernel theorems then transport: the ground space of the gauge theory on the blocked torus
is spanned by TNLean's torus closures of its `G`-injective tensor, and it has dimension
`Nat.card (TNLean.PEPS.CommutingPairConjugacyClass G)`. This number of commuting pairs up to
simultaneous conjugation is that of `LGT.QuantumDouble.CommutingPairClass G`, so the dimension
from TNLean agrees with LGTLean's dimension `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace`
on the `L × L` square torus, and it counts the gauge orbits of flat configurations on the blocked
torus.

Sources: arXiv:1001.3807v3, Eq. (7.10), lines 2861–2923 (the blocked quantum double), and
Theorem 5.9 (its ground space), as formalized in TNLean; arXiv:1409.3085v2, lines 603–605 (the
ground state of the magnetic Hamiltonian of a finite group in the gauge-invariant sector is that
of Kitaev's quantum double). Neither source writes the dictionary between the two models; it is
proved here.

**Scope restriction (native simple torus):** TNLean's model, and with it this comparison, is
stated on the `w × h` torus with `3 ≤ w, h`. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.blockedTorus`, `LGT.QuantumDouble.blockedPlaquette` — the lattice of
  TNLean's blocked quantum double and its site and hole plaquettes.
* `LGT.QuantumDouble.blockedConfigEquiv` — the configurations of the gauge field as TNLean's
  four-spin configurations.
* `LGT.QuantumDouble.blockedStateEquiv` — the identification of the state spaces.
* `LGT.QuantumDouble.commutingPairClassEquiv` — LGTLean's and TNLean's commuting pairs up to
  simultaneous conjugation.

## Main results

* `LGT.QuantumDouble.isFlat_blockedPlaquette_iff` — flatness is TNLean's flatness.
* `LGT.QuantumDouble.conj_quantumDoubleKLatticeBondMatrix`,
  `LGT.QuantumDouble.conj_quantumDoubleKLatticeBondAverage` — the color changes are the gauge
  transformations.
* `LGT.QuantumDouble.conj_quantumDoubleKLatticeLocalProjector`,
  `LGT.QuantumDouble.conj_quantumDoubleKLatticePlaquetteProjector` — the site and hole projectors
  are the flatness projectors.
* `LGT.QuantumDouble.conj_quantumDoubleKHamiltonian` — the Hamiltonians agree.
* `LGT.QuantumDouble.map_ker_quantumDoubleKHamiltonian` — the ground spaces agree.
* `LGT.QuantumDouble.quantumDoubleGroundSpace_blockedTorus_eq_span` — TNLean's torus closures
  span the ground space.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_blockedTorus`,
  `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_blockedTorus_eq_squareTorus`,
  `LGT.QuantumDouble.card_flatOrbit_blockedTorus` — the dimensions agree.
-/

open scoped TensorProduct
open ManyBody TNLean.PEPS LGT.GroupElement

noncomputable section

namespace LGT

namespace QuantumDouble

/-! ### Configurations -/

section Config

variable {w h : ℕ} {G : Type*}

local notation "TV" => TorusVertex w h

/-- The four-spin configuration of TNLean attached to a configuration of the gauge field: the
spins `(x₁, x₂, x₃, x₄)` of the site `v` are the links `(v, 0), …, (v, 3)`. -/
def blockedConfig (g : TV × Fin 4 → G) : QuantumDoubleKLatticeConfig w h G :=
  fun v ↦ (g (v, 0), g (v, 1), g (v, 2), g (v, 3))

/-- The configurations of the gauge field on the blocked torus are TNLean's four-spin
configurations. -/
def blockedConfigEquiv : (TV × Fin 4 → G) ≃ QuantumDoubleKLatticeConfig w h G where
  toFun := blockedConfig
  invFun x e := ![(x e.1).1, (x e.1).2.1, (x e.1).2.2.1, (x e.1).2.2.2] e.2
  left_inv g := funext fun ⟨v, i⟩ ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

@[simp]
theorem blockedConfig_blockedConfigEquiv_symm (x : QuantumDoubleKLatticeConfig w h G) :
    blockedConfig (blockedConfigEquiv.symm x) = x :=
  blockedConfigEquiv.apply_symm_apply x

end Config

section Lattice

variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (2 < w)] [Fact (2 < h)]

local instance : Fact (1 < w) := ⟨by have := Fact.out (p := 2 < w); omega⟩
local instance : Fact (1 < h) := ⟨by have := Fact.out (p := 2 < h); omega⟩

local notation "TV" => TorusVertex w h
local notation "TE" => Edge (torusGraph w h)

/-- The bond at the start of the spin `x_{i+1}` of the site `v`: the bonds of `v` in clockwise
order `(up, right, down, left)`. -/
def blockedSrc (v : TV) : Fin 4 → TE
  | 0 => torusUpEdge v
  | 1 => torusRightEdge v
  | 2 => torusDownEdge v
  | 3 => torusLeftEdge v

variable (w h) in
/-- **The lattice of TNLean's blocked quantum double**: its vertices are the native bonds of the
`w × h` torus, and its links the four spins of every site, the spin `x_{i+1}` of `v` going from
the bond of `v` in position `i` of `(up, right, down, left)` to the next one. This is the medial
lattice of the torus. -/
abbrev blockedTorus : Lattice TE (TV × Fin 4) where
  src e := blockedSrc e.1 e.2
  dst e := blockedSrc e.1 (e.2 + 1)

/-- A path transported along equalities of its endpoints. This is `LGT.Z2.castPath`, repeated to
keep this file independent of the `ℤ₂` example. -/
private def castPath {V E : Type*} {Λ : Lattice V E} {x x' y y' : V} (hx : x = x')
    (hy : y = y') (p : Λ.Path x y) : Λ.Path x' y' :=
  hx ▸ hy ▸ p

private theorem holonomy_castPath {V E G : Type*} [Group G] {Λ : Lattice V E} {x x' y y' : V}
    (hx : x = x') (hy : y = y') (p : Λ.Path x y) (g : E → G) :
    (castPath hx hy p).holonomy g = p.holonomy g := by
  subst hx hy
  rfl

/-- The plaquette of the site `v`: its four spins in clockwise order, from the bond above `v`. -/
def sitePlaquette (v : TV) : (blockedTorus w h).Path (torusUpEdge v) (torusUpEdge v) :=
  .forward (Λ := blockedTorus w h) (v, 0) <| .forward (v, 1) <| .forward (v, 2) <|
    .forward (v, 3) <| .nil _

/-- The plaquette of the hole whose lower-left site is `v`: the spins `x₂` of `(v₁, v₂ + 1)`,
`x₁` of `v`, `x₄` of `(v₁ + 1, v₂)` and `x₃` of `(v₁ + 1, v₂ + 1)`, from the bond to the right
of `(v₁, v₂ + 1)`. -/
def holePlaquette (v : TV) :
    (blockedTorus w h).Path (torusRightEdge (v.1, v.2 + 1)) (torusRightEdge (v.1, v.2 + 1)) :=
  .forward ((v.1, v.2 + 1), 1) <| castPath (torusDownEdge_add_one v).symm rfl <|
    .forward (Λ := blockedTorus w h) (v, 0) <| castPath (torusLeftEdge_add_one v) rfl <|
      .forward (Λ := blockedTorus w h) ((v.1 + 1, v.2), 3) <|
        castPath (torusDownEdge_add_one (v.1 + 1, v.2)) rfl <|
          .forward (Λ := blockedTorus w h) ((v.1 + 1, v.2 + 1), 2) <|
            castPath rfl (torusLeftEdge_add_one (v.1, v.2 + 1)) <| .nil _

/-- The plaquettes of the blocked torus: `inl v` is the site `v`, `inr v` the hole whose
lower-left site is `v`. -/
def blockedPlaquette : TV ⊕ TV → Σ x : TE, (blockedTorus w h).Path x x
  | .inl v => ⟨_, sitePlaquette v⟩
  | .inr v => ⟨_, holePlaquette v⟩

variable {G : Type*} [Group G]

/-- **TNLean's coherent color changes are the gauge transformations**: the color change `u` of
the native bonds acts on the four-spin configuration of `g` as the gauge transformation `u` of
the blocked torus acts on `g`. -/
theorem blockedConfig_gaugeAct (u : TE → G) (g : TV × Fin 4 → G) :
    blockedConfig (gaugeAct (Λ := blockedTorus w h) u g) =
      quantumDoubleKLatticeGauge u (blockedConfig g) :=
  rfl

/-- The holonomy of a site plaquette is TNLean's product of the four spins of the site. -/
theorem holonomy_sitePlaquette (g : TV × Fin 4 → G) (v : TV) :
    (sitePlaquette v).holonomy g = quantumDoubleKHolonomy (blockedConfig g v) := by
  change g (v, 0) * (g (v, 1) * (g (v, 2) * (g (v, 3) * 1))) = _
  simp [quantumDoubleKHolonomy, blockedConfig, mul_assoc]

/-- The holonomy of a hole plaquette is TNLean's product of the four spins around the hole. -/
theorem holonomy_holePlaquette (g : TV × Fin 4 → G) (v : TV) :
    (holePlaquette v).holonomy g = quantumDoubleKLatticePlaquetteHolonomy (blockedConfig g) v := by
  erw [holePlaquette, Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy,
    holonomy_castPath, Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy,
    holonomy_castPath, Lattice.Path.holonomy]
  simp [quantumDoubleKLatticePlaquetteHolonomy, blockedConfig, mul_assoc]

/-- **Flatness is TNLean's flatness**: a configuration has trivial holonomy around every site
and hole plaquette exactly when its four-spin configuration satisfies the product-one constraint
at every site and around every hole. -/
theorem isFlat_blockedPlaquette_iff (g : TV × Fin 4 → G) :
    IsFlat blockedPlaquette g ↔ IsQuantumDoubleKFlat (blockedConfig g) := by
  simp only [IsFlat, Sum.forall, blockedPlaquette, holonomy_sitePlaquette,
    holonomy_holePlaquette, IsQuantumDoubleKFlat]

/-! ### The state spaces and the operators -/

variable [Fintype G] [DecidableEq G]

/-- The basis configurations of the pure gauge theory on the blocked torus are TNLean's four-spin
configurations. -/
def blockedIndexEquiv : (TE → Unit) × (TV × Fin 4 → G) ≃ QuantumDoubleKLatticeConfig w h G :=
  (Equiv.uniqueProd _ _).trans blockedConfigEquiv

variable (w h G) in
/-- **The identification of the state spaces**: a function `ψ` of TNLean's four-spin
configurations is the state `Σ_g ψ(x(g)) |g⟩` of the pure gauge theory on the blocked torus, where
`x(g)` is `LGT.QuantumDouble.blockedConfig g`. -/
def blockedStateEquiv :
    (QuantumDoubleKLatticeConfig w h G → ℂ) ≃ₗ[ℂ] PureState ℂ G TE (TV × Fin 4) :=
  LinearEquiv.funCongrLeft ℂ ℂ blockedIndexEquiv ≪≫ₗ
    (pureBasis ℂ G TE (TV × Fin 4)).equivFun.symm

omit [Group G] [DecidableEq G] in
theorem repr_blockedStateEquiv (ψ : QuantumDoubleKLatticeConfig w h G → ℂ)
    (p : (TE → Unit) × (TV × Fin 4 → G)) :
    (pureBasis ℂ G TE (TV × Fin 4)).repr (blockedStateEquiv w h G ψ) p =
      ψ (blockedConfig p.2) := by
  rw [blockedStateEquiv, LinearEquiv.trans_apply, pureBasis_repr_equivFun_symm]
  rfl

/-- An endomorphism transported along a linear equivalence is determined by its intertwining
relation. -/
private theorem conj_eq_of_apply {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (e : M ≃ₗ[ℂ] N) (f : Module.End ℂ M) (O : Module.End ℂ N)
    (hf : ∀ x, e (f x) = O (e x)) : e.conj f = O :=
  LinearMap.ext fun y ↦ by simpa [LinearEquiv.conj_apply] using hf (e.symm y)

/-- **The site projectors are the flatness projectors of the site plaquettes**: TNLean's
product-one projector at the site `v` is `Π_{1,p}` for the plaquette of `v`. -/
theorem conj_quantumDoubleKLatticeLocalProjector (v : TV) :
    (blockedStateEquiv w h G).conj
        (Matrix.mulVecLin (quantumDoubleKLatticeLocalProjector (G := G) v)) =
      flatProjector (sitePlaquette v) :=
  conj_eq_of_apply _ _ _ fun ψ ↦ (pureBasis ℂ G TE (TV × Fin 4)).repr.injective <|
    Finsupp.ext fun p ↦ by
      rw [flatProjector, repr_holonomyOp, repr_blockedStateEquiv, repr_blockedStateEquiv,
        Matrix.mulVecLin_apply, quantumDoubleKLatticeLocalProjector, Matrix.mulVec_diagonal,
        holonomy_sitePlaquette]

/-- **The hole projectors are the flatness projectors of the hole plaquettes**: TNLean's
product-one projector around the hole with lower-left site `v` is `Π_{1,p}` for the plaquette of
that hole. -/
theorem conj_quantumDoubleKLatticePlaquetteProjector (v : TV) :
    (blockedStateEquiv w h G).conj
        (Matrix.mulVecLin (quantumDoubleKLatticePlaquetteProjector (G := G) v)) =
      flatProjector (holePlaquette v) :=
  conj_eq_of_apply _ _ _ fun ψ ↦ (pureBasis ℂ G TE (TV × Fin 4)).repr.injective <|
    Finsupp.ext fun p ↦ by
      rw [flatProjector, repr_holonomyOp, repr_blockedStateEquiv, repr_blockedStateEquiv,
        Matrix.mulVecLin_apply, quantumDoubleKLatticePlaquetteProjector, Matrix.mulVec_diagonal,
        holonomy_holePlaquette]

variable {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ)

omit [Fintype G] [DecidableEq G] in
/-- The coefficients of a gauge transformed state of the pure gauge theory. -/
theorem repr_gauge {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Λ : Lattice V E) (k : V → G) (ψ : PureState ℂ G V E) (p : (V → Unit) × (E → G)) :
    (pureBasis ℂ G V E).repr (((pureSystem (𝕜 := ℂ) D Λ).gauge k : Module.End ℂ _) ψ) p =
      (pureBasis ℂ G V E).repr ψ (p.1, gaugeAct (Λ := Λ) k⁻¹ p.2) := by
  have := (pureBasis ℂ G V E).repr_apply_eq_of_apply_eq_basis _ (gaugePerm (Λ := Λ) k)
    (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact gauge_tensorBasis D k _ _) ψ ((gaugePerm (Λ := Λ) k).symm p)
  rwa [Equiv.apply_symm_apply] at this

omit [DecidableEq G] in
/-- **A coherent color change is a gauge transformation**: TNLean's change of the bond colors by
`u`, which sends the configuration `x` to `quantumDoubleKLatticeGauge u x`, is the gauge
transformation `u` of the blocked torus. -/
theorem blockedStateEquiv_latticeGauge (u : TE → G) (ψ : QuantumDoubleKLatticeConfig w h G → ℂ) :
    blockedStateEquiv w h G (fun x ↦ ψ (quantumDoubleKLatticeGauge u⁻¹ x)) =
      ((pureSystem (𝕜 := ℂ) D (blockedTorus w h)).gauge u : Module.End ℂ _)
        (blockedStateEquiv w h G ψ) :=
  (pureBasis ℂ G TE (TV × Fin 4)).repr.injective <| Finsupp.ext fun p ↦ by
    rw [repr_gauge, repr_blockedStateEquiv, repr_blockedStateEquiv, blockedConfig_gaugeAct]

/-- **The color change on one bond is the gauge transformation at one vertex**: TNLean's
permutation matrix of the color change `u` on the bond `e` is the gauge transformation equal to
`u` at the vertex `e` of the blocked torus and to `1` elsewhere. -/
theorem conj_quantumDoubleKLatticeBondMatrix (e : TE) (u : G) :
    (blockedStateEquiv w h G).conj (Matrix.mulVecLin (quantumDoubleKLatticeBondMatrix e u)) =
      ((pureSystem (𝕜 := ℂ) D (blockedTorus w h)).gauge (Pi.mulSingle e u) : Module.End ℂ _) :=
  conj_eq_of_apply _ _ _ fun ψ ↦ by
    rw [Matrix.mulVecLin_apply, quantumDoubleKLatticeBondMatrix_mulVec,
      ← blockedStateEquiv_latticeGauge, ← Pi.mulSingle_inv]
    rfl

/-- **The bond average is the vertex term of the quantum double**: TNLean's average of the color
changes on the bond `e` is the average `A_e = |G|⁻¹ Σ_u U_e(u)` of the gauge transformations at
the vertex `e` of the blocked torus. -/
theorem conj_quantumDoubleKLatticeBondAverage (e : TE) :
    (blockedStateEquiv w h G).conj (Matrix.mulVecLin (quantumDoubleKLatticeBondAverage e)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ u : G,
        ((pureSystem (𝕜 := ℂ) D (blockedTorus w h)).gauge (Pi.mulSingle e u) :
          Module.End ℂ _) := by
  rw [quantumDoubleKLatticeBondAverage, ← Matrix.toLin'_apply', map_smul, map_sum, map_smul,
    map_sum]
  simp only [Matrix.toLin'_apply', conj_quantumDoubleKLatticeBondMatrix D]

variable (G) in
/-- **TNLean's blocked quantum-double Hamiltonian is Kitaev's Hamiltonian of the gauge theory**:
transported to the blocked torus, it is `Σ_p (1 - Π_{1,p})` over the site and hole plaquettes
plus `Σ_e (1 - A_e)` over the vertices, `A_e` the average of the gauge transformations at `e`.
Source: arXiv:1001.3807v3, Eq. (7.10), lines 2918–2923, as formalized in TNLean. -/
theorem conj_quantumDoubleKHamiltonian :
    (blockedStateEquiv w h G).conj (Matrix.mulVecLin (quantumDoubleKHamiltonian G w h)) =
      (∑ v : TV, (1 - flatProjector (sitePlaquette v))) +
        ((∑ v : TV, (1 - flatProjector (holePlaquette v))) +
          ∑ e : TE, (1 - (Fintype.card G : ℂ)⁻¹ • ∑ u : G,
            ((pureSystem (𝕜 := ℂ) D (blockedTorus w h)).gauge (Pi.mulSingle e u) :
              Module.End ℂ _))) := by
  rw [quantumDoubleKHamiltonian_eq_sum, ← Matrix.toLin'_apply']
  simp only [map_add, map_sum, quantumDoubleKLatticeLocalTerm, quantumDoubleKLatticePlaquetteTerm,
    quantumDoubleKLatticeBondTerm, map_sub, Matrix.mulVecLin_one, LinearEquiv.conj_id,
    Matrix.toLin'_apply', conj_quantumDoubleKLatticeLocalProjector,
    conj_quantumDoubleKLatticePlaquetteProjector, conj_quantumDoubleKLatticeBondAverage D,
    Module.End.one_eq_id]

/-! ### The ground spaces -/

/-- **The kernel of TNLean's Hamiltonian is the ground space of the gauge theory**: a function of
the four-spin configurations is annihilated by TNLean's blocked quantum-double Hamiltonian
exactly when the corresponding state is a gauge-invariant ground state of the magnetic limit on
the blocked torus. -/
theorem blockedStateEquiv_mem_quantumDoubleGroundSpace_iff
    (ψ : QuantumDoubleKLatticeConfig w h G → ℂ) :
    blockedStateEquiv w h G ψ ∈ quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette ↔
      ψ ∈ LinearMap.ker (Matrix.mulVecLin (quantumDoubleKHamiltonian G w h)) := by
  rw [mem_quantumDoubleGroundSpace_iff, mem_ker_quantumDoubleKHamiltonian_iff]
  simp only [repr_blockedStateEquiv, blockedConfig_gaugeAct, isFlat_blockedPlaquette_iff]
  refine and_congr ⟨fun hf x hx ↦ ?_, fun hf p hp ↦ ?_⟩ ⟨fun hg u x ↦ ?_, fun hg k p ↦ hg k _⟩
  · by_contra hne
    exact hx (by simpa using hf (fun _ ↦ (), blockedConfigEquiv.symm x) (by simpa using hne))
  · by_contra hnf
    exact hp (hf _ hnf)
  · simpa using hg u (fun _ ↦ (), blockedConfigEquiv.symm x)

variable (G) in
/-- **The ground spaces agree**: the identification of the state spaces carries the kernel of
TNLean's blocked quantum-double Hamiltonian onto the gauge-invariant ground space of the
magnetic limit of the pure gauge theory on the blocked torus. -/
theorem map_ker_quantumDoubleKHamiltonian :
    (LinearMap.ker (Matrix.mulVecLin (quantumDoubleKHamiltonian G w h))).map
        (blockedStateEquiv w h G : _ →ₗ[ℂ] PureState ℂ G TE (TV × Fin 4)) =
      quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette := by
  ext φ
  rw [Submodule.mem_map_equiv, ← blockedStateEquiv_mem_quantumDoubleGroundSpace_iff,
    LinearEquiv.apply_symm_apply]

variable (G) in
/-- **TNLean's torus closures span the ground space**: the gauge-invariant ground space of the
magnetic limit on the blocked torus is spanned by the transported closures of TNLean's
`G`-injective tensor along commuting pairs. Source: arXiv:1001.3807v3, Theorem 5.7 and
Eq. (7.10), as formalized in TNLean. -/
theorem quantumDoubleGroundSpace_blockedTorus_eq_span :
    quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette =
      Submodule.span ℂ (Set.range fun p : {p : G × G // Commute p.1 p.2} ↦
        blockedStateEquiv w h G (torusGClosure (width := w) (height := h)
          (rightRegularMatrix G) (quantumDoubleKTensor G) p.1.1 p.1.2)) := by
  rw [← map_ker_quantumDoubleKHamiltonian, ker_quantumDoubleKHamiltonian_eq_span_commutingClosure,
    Submodule.map_span, ← Set.range_comp]
  rfl

omit [Fintype G] in
variable (G) in
/-- **The dimension of the ground space, from TNLean**: the gauge-invariant ground space of the
magnetic limit on the blocked torus has dimension the number of commuting pairs in `G` up to
simultaneous conjugation. Source: arXiv:1001.3807v3, Theorem 5.9, as formalized in TNLean. -/
theorem finrank_quantumDoubleGroundSpace_blockedTorus [Finite G] :
    Module.finrank ℂ (quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette) =
      Nat.card (CommutingPairConjugacyClass G) := by
  have := Fintype.ofFinite G
  rw [← map_ker_quantumDoubleKHamiltonian, LinearEquiv.finrank_map_eq,
    finrank_ker_quantumDoubleKHamiltonian]

end Lattice

/-! ### The two counts of commuting pairs -/

section CommutingPairs

variable (G : Type*) [Group G]

/-- **LGTLean's and TNLean's commuting pairs up to simultaneous conjugation are the same**: the
classes `LGT.QuantumDouble.CommutingPairClass G` of commuting pairs, and the commuting classes
`TNLean.PEPS.CommutingPairConjugacyClass G` of pairs. -/
def commutingPairClassEquiv : CommutingPairClass G ≃ CommutingPairConjugacyClass G where
  toFun := Quotient.lift
    (fun p ↦ ⟨pairConjugacyClass G p.1,
      (PairConjugacyClass.isCommuting_pairConjugacyClass p.1).mpr p.2⟩) (by
    rintro p q ⟨x, h₁, h₂⟩
    exact Subtype.ext ((pairConjugacyClass_eq_iff q.1 p.1).mpr ⟨x, h₁, h₂⟩).symm)
  invFun C := ⟦⟨C.1.out, by
    have h := C.2
    rwa [← Quotient.out_eq C.1] at h⟩⟧
  left_inv := Quotient.ind fun p ↦ by
    obtain ⟨x, h₁, h₂⟩ := (pairConjugacyClass_eq_iff (pairConjugacyClass G p.1).out p.1).mp
      (Quotient.out_eq _)
    refine Quotient.sound ⟨x⁻¹, ?_, ?_⟩
    · change p.1.1 = x⁻¹ * (pairConjugacyClass G p.1).out.1 * x⁻¹⁻¹
      rw [h₁]
      group
    · change p.1.2 = x⁻¹ * (pairConjugacyClass G p.1).out.2 * x⁻¹⁻¹
      rw [h₂]
      group
  right_inv C := Subtype.ext (Quotient.out_eq C.1)

end CommutingPairs

section Dimensions

variable {w h : ℕ} [NeZero w] [NeZero h] [Fact (2 < w)] [Fact (2 < h)]
  (G : Type*) [Group G] [Finite G]

local instance : Fact (1 < w) := ⟨by have := Fact.out (p := 2 < w); omega⟩
local instance : Fact (1 < h) := ⟨by have := Fact.out (p := 2 < h); omega⟩

/-- **The dimensions agree**: the dimension of the ground space on TNLean's blocked torus, from
TNLean, is that of the ground space on the `L × L` square torus, from LGTLean, both being the
number of commuting pairs in `G` up to simultaneous conjugation. -/
theorem finrank_quantumDoubleGroundSpace_blockedTorus_eq_squareTorus [DecidableEq G] (L : ℕ)
    [NeZero L] :
    Module.finrank ℂ (quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette) =
      Module.finrank ℂ
        (quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L)) := by
  rw [finrank_quantumDoubleGroundSpace_blockedTorus,
    finrank_quantumDoubleGroundSpace (𝕜 := ℂ) (G := G) (L := L),
    Nat.card_congr (commutingPairClassEquiv G)]

/-- **The gauge orbits of flat configurations on the blocked torus** are as many as the commuting
pairs in `G` up to simultaneous conjugation. -/
theorem card_flatOrbit_blockedTorus :
    Nat.card (FlatOrbit G (blockedTorus w h) blockedPlaquette) =
      Nat.card (CommutingPairClass G) := by
  classical
  rw [← GroupElement.finrank_quantumDoubleGroundSpace ℂ G (blockedTorus w h) blockedPlaquette,
    finrank_quantumDoubleGroundSpace_blockedTorus, Nat.card_congr (commutingPairClassEquiv G)]

/-- For an abelian group the ground space on the blocked torus has dimension `|G|²`. -/
theorem finrank_quantumDoubleGroundSpace_blockedTorus_of_comm (A : Type*) [CommGroup A]
    [Fintype A] [DecidableEq A] :
    Module.finrank ℂ (quantumDoubleGroundSpace ℂ A (blockedTorus w h) blockedPlaquette) =
      Fintype.card A ^ 2 := by
  rw [← map_ker_quantumDoubleKHamiltonian, LinearEquiv.finrank_map_eq,
    finrank_ker_quantumDoubleKHamiltonian_of_commGroup]

end Dimensions

end QuantumDouble

end LGT

end
