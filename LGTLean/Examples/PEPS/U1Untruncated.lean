/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.U1
import LGTLean.Gauge.LinkMatter
import LGTLean.Realization.AbelianFlux
import LGTLean.States.PEPS.StateVector

/-!
# The untruncated `U(1)` gauge-invariant PEPS

The `U(1)` state of Zohar and Burrello on a finite lattice, with all integer fluxes on the links
and on the virtual legs, and all integer charges on the vertices. The vertex tensor is
`A^q_η = α^q_η δ_{div η, q}` and the link tensor `B^l = β^l |l)(l|`, for arbitrary weights `α` and
`β`.

* For every flux `l` the link tensor has the single entry `β^l`, so every coefficient of the state
  is a finite sum: it is the product of the weights when the charges are the divergence of the
  fluxes, and zero otherwise. The state is invariant under every gauge transformation, with no
  condition on the weights.
* If every weight `β_e` has finite support, the state has finitely many nonzero coefficients and
  is a vector of the state space `(⨂ v, ℤ →₀ ℂ) ⊗ (⨂ e, ℤ →₀ ℂ)` of the untruncated theory. It
  lies in the physical subspace of the gauge system of integer links
  (`LGT.AbelianFlux.integerLink`) and integer charges. The fluxes in the support of `β_e` are
  arbitrary integers, the spaces and the operators are not truncated.
* If no weight vanishes and the lattice has a link, infinitely many coefficients are nonzero.
  Such a state is given here by its coefficients only; if they are square summable it is a vector
  of the Hilbert space, see `LGTLean/Examples/PEPS/U1Normalizable.lean`.

The state is nonzero as soon as the weights do not vanish on one flux configuration, such as the
one without flux and charge.

**Scope restriction (finitely many nonzero coefficients):** for the statement about vectors; see
the module docstring of `LGTLean/States/PEPS/StateVector.lean` and
`docs/paper-gaps/zb15_finite_alphabets.tex`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 336–337 (the vertex tensor), 443–444 (the
link tensor) and 341–345, 414–432 (gauge invariance), on the square lattice; here on an arbitrary
finite lattice.

## Main definitions

* `LGT.PEPS.U1.integerState` — the coefficients of the state.
* `LGT.PEPS.U1.integerCharge` — the matter site with all integer charges.
* `LGT.PEPS.U1.integerVector` — the state as a vector.

## Main results

* `LGT.PEPS.U1.integerState_apply` — the coefficients.
* `LGT.PEPS.U1.integerState_invariant` — gauge invariance, for arbitrary weights.
* `LGT.PEPS.U1.integerState_ne_zero` — the state is nonzero.
* `LGT.PEPS.U1.finite_support_integerState`, `LGT.PEPS.U1.infinite_support_integerState` — when
  finitely many and when infinitely many coefficients are nonzero.
* `LGT.PEPS.U1.integerVector_mem_physical`, `LGT.PEPS.U1.integerVector_ne_zero` — the state is a
  nonzero physical vector.
-/

open scoped TensorProduct
open TNLean.Network.DependentBondNetwork Function

noncomputable section

namespace LGT

namespace PEPS

namespace U1

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (Λ : Lattice V E)

/-- The coefficients of the untruncated `U(1)` state with the weights `α` of the vertex tensors and
`β` of the link tensors, on the configurations of integer charges and integer fluxes. Source:
arXiv:1511.08426, lines 336–337 and 443–444. -/
def integerState (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ ℤ) v → ℤ → ℂ)
    (β : E → ℤ → ℂ) : (V → ℤ) → (E → ℤ) → ℂ :=
  gpeps Λ (fun _ ↦ ℤ) (vertexTensor Λ id (fun _ ↦ id) α) (linkTensor β)

variable (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ ℤ) v → ℤ → ℂ) (β : E → ℤ → ℂ)

/-- **The coefficients of the untruncated state**: the product of the weights when the charge at
every vertex is the divergence of the fluxes, and zero otherwise. -/
theorem integerState_apply (σ : V → ℤ) (τ : E → ℤ) :
    integerState Λ α β σ τ =
      if ∀ v, div Λ id v (linkConfig Λ τ v) = σ v then
        (∏ e, β e (τ e)) * ∏ v, α v (linkConfig Λ τ v) (σ v) else 0 :=
  gpeps_eq Λ id (fun _ ↦ id) α β σ τ

/-- **Gauge invariance of the untruncated `U(1)` state**, for arbitrary weights: the charge `q`
transforms by `χ(g)^q`, and a link of flux `l` by `χ(g)^{-l}` at its source and `χ(g)^l` at its
target. Every sum is finite, and infinitely many coefficients may be nonzero. Source:
arXiv:1511.08426, lines 341–345 and 414–432. -/
theorem integerState_invariant {G : Type*} [Group G] (χ : G →* ℂˣ) (k : V → G) :
    rowGaugeOp Λ (fun _ ↦ charMatrix χ id) (fun _ ↦ charMatrix χ fun l ↦ -l)
        (fun _ ↦ charMatrix χ id) k (integerState Λ α β) = integerState Λ α β :=
  gpeps_rowInvariant Λ id (fun _ ↦ id) χ α β k

variable {α β}

/-- The coefficient at a flux configuration on which no weight vanishes, with the charges given by
the Gauss law, is nonzero. -/
theorem integerState_div_ne_zero (τ : E → ℤ) (hβ : ∀ e, β e (τ e) ≠ 0)
    (hα : ∀ v, α v (linkConfig Λ τ v) (div Λ id v (linkConfig Λ τ v)) ≠ 0) :
    integerState Λ α β (fun v ↦ div Λ id v (linkConfig Λ τ v)) τ ≠ 0 := by
  rw [integerState_apply, ite_eq_left fun _ ↦ rfl]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hβ e)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hα v)

/-- **The untruncated state is nonzero** if the weights of the configuration without flux and
charge do not vanish. -/
theorem integerState_ne_zero (hβ : ∀ e, β e 0 ≠ 0) (hα : ∀ v, α v (fun _ ↦ 0) 0 ≠ 0) :
    integerState Λ α β ≠ 0 := fun h ↦ by
  have hdiv : ∀ v, div Λ id v (linkConfig Λ (fun _ ↦ 0) v) = 0 := fun v ↦
    Finset.sum_eq_zero fun p _ ↦ by simp [linkConfig]
  exact integerState_div_ne_zero Λ (fun _ ↦ 0) hβ (fun v ↦ by rw [hdiv]; exact hα v)
    (congrFun (congrFun h _) _)

omit [Fintype V] in
/-- The vertex tensor takes finitely supported values: the charge is the divergence of the
virtual fluxes. -/
theorem finite_support_vertexTensor (v : V) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ ℤ) v) :
    (support (vertexTensor Λ id (fun _ ↦ id) α v η)).Finite :=
  (Set.finite_singleton (div Λ id v η)).subset fun q hq ↦ by
    by_contra h
    exact hq (ite_eq_right fun h' ↦ h h'.symm)

/-- **Finitely many nonzero coefficients**: if the weight of every link has finite support, the
state has finitely many nonzero coefficients. The weights `α` are arbitrary. -/
theorem finite_support_integerState (hβ : ∀ e, (support (β e)).Finite) :
    (support fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2).Finite :=
  finite_support_gpeps Λ (fun _ ↦ ℤ) (finite_support_vertexTensor Λ) fun e ↦
    ((hβ e).image fun l ↦ (l, l, l)).subset fun q hq ↦ by
      rcases q with ⟨l, a, b⟩
      simp only [linkTensor, Matrix.diagonal_apply, Set.mem_ofPred_eq] at hq
      split_ifs at hq with h1 h2
      · subst h1
        subst h2
        exact ⟨_, hq, rfl⟩
      · exact absurd rfl hq
      · exact absurd rfl hq

/-- **Infinitely many nonzero coefficients**: if no weight vanishes and the lattice has a link, the
state is not a finite combination of basis states. -/
theorem infinite_support_integerState [Nonempty E] (hβ : ∀ e l, β e l ≠ 0)
    (hα : ∀ v η q, α v η q ≠ 0) :
    (support fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun τ : E → ℤ ↦ ((fun v ↦ div Λ id v (linkConfig Λ τ v)), τ))
    (fun τ τ' h ↦ (Prod.ext_iff.mp h).2) fun τ ↦ ?_
  exact integerState_div_ne_zero Λ τ (fun e ↦ hβ e _) fun v ↦ hα v _ _

/-! ### The state as a vector of the untruncated theory -/

section Vector

variable [DecidableEq E] {G : Type*} [Group G] (χ : G →* ℂˣ)

/-- The matter site with all integer charges: the states `|q⟩`, `q ∈ ℤ`, with `|q⟩ ↦ χ(g)^q |q⟩`,
and the operator raising the charge by one as creation operator. It is the matter site of the
link of integer flux. -/
def integerCharge : Matter (AbelianFlux.charRep χ) (Module.End ℂ (ℤ →₀ ℂ)) :=
  (AbelianFlux.integerLink χ).toMatter ()

theorem opMatrix_integerLink_right (g : G) :
    opMatrix ((AbelianFlux.integerLink χ).right g : Module.End ℂ (ℤ →₀ ℂ)) =
      charMatrix χ id g := by
  change opMatrix (diagEnd (AbelianFlux.fluxChar (AbelianFlux.integerPairing χ) g)) = _
  rw [opMatrix_diagEnd, charMatrix]
  rfl

theorem opMatrix_integerLink_left (g : G) :
    opMatrix ((AbelianFlux.integerLink χ).left g : Module.End ℂ (ℤ →₀ ℂ)) =
      charMatrix χ (fun l ↦ -l) g := by
  change opMatrix (diagEnd (AbelianFlux.fluxChar (AbelianFlux.integerPairing χ) g⁻¹)) = _
  rw [opMatrix_diagEnd, charMatrix]
  congr 1
  funext l
  simp [AbelianFlux.fluxChar, AbelianFlux.integerPairing]

variable (α) in
/-- The untruncated `U(1)` state as a vector of the state space of integer charges on the vertices
and integer fluxes on the links, for link weights with finite support. -/
def integerVector (hβ : ∀ e, (support (β e)).Finite) :
    (⨂[ℂ] _ : V, (ℤ →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ →₀ ℂ)) :=
  basisState (fun _ ↦ Finsupp.basisSingleOne) (fun _ ↦ Finsupp.basisSingleOne) (integerState Λ α β)
    (finite_support_integerState Λ hβ)

/-- **The untruncated `U(1)` state lies in the physical subspace** of the gauge system with the
link of integer flux on every link and the integer charge on every vertex, for every gauge group
with a character `χ`, such as `U(1)` itself with `Circle.toUnits`. Source: arXiv:1511.08426,
`Lsym`, lines 341–345. -/
theorem integerVector_mem_physical (hβ : ∀ e, (support (β e)).Finite) :
    integerVector Λ α hβ ∈ (GaugeSystem.tensor Λ (fun _ ↦ AbelianFlux.integerLink χ)
      (fun _ ↦ integerCharge χ)).physical := by
  refine (basisState_mem_physical_iff Λ _ _ _ _ _).mpr fun k ↦ ?_
  have hR : ∀ g, basisMatrix Finsupp.basisSingleOne
      ((AbelianFlux.integerLink χ).right g : Module.End ℂ (ℤ →₀ ℂ)) = charMatrix χ id g :=
    opMatrix_integerLink_right χ
  have hL : ∀ g, basisMatrix Finsupp.basisSingleOne
      ((AbelianFlux.integerLink χ).left g : Module.End ℂ (ℤ →₀ ℂ)) =
        charMatrix χ (fun l ↦ -l) g := opMatrix_integerLink_left χ
  have hQ : ∀ g, basisMatrix Finsupp.basisSingleOne
      ((integerCharge χ).charge g : Module.End ℂ (ℤ →₀ ℂ)) = charMatrix χ id g := hR
  simp only [hQ, hR, hL]
  exact integerState_invariant Λ α β χ k

omit [DecidableEq E] in
/-- **The untruncated `U(1)` state is a nonzero vector** if the weights of the configuration
without flux and charge do not vanish. -/
theorem integerVector_ne_zero (hβ : ∀ e, (support (β e)).Finite) (hβ0 : ∀ e, β e 0 ≠ 0)
    (hα0 : ∀ v, α v (fun _ ↦ 0) 0 ≠ 0) : integerVector Λ α hβ ≠ 0 :=
  (basisState_eq_zero_iff _ _ _).not.mpr (integerState_ne_zero Λ hβ0 hα0)

end Vector

end U1

end PEPS

end LGT

end
