/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFock
import LGTLean.Realization.MatterLoopAlgebra

/-!
# The gauge-invariant operators of `SU(N)` with fermions

The generation theorem of `LGTLean/Realization/MatterLoopAlgebra.lean` for operators. The states
are the finitely supported functions of the configurations `g : E → G` of the links with values
in the matter space `𝓗`, that is `|g⟩ ⊗ 𝓗`; a function `X` of the links with values in the matter
operators acts by `|g⟩ ⊗ φ ↦ |g⟩ ⊗ X(g) φ`, and a gauge transformation by
`|g⟩ ⊗ φ ↦ |k · g⟩ ⊗ Θ_k φ`. The operator of `X` commutes with the gauge transformations if and
only if `X` is gauge invariant (`LGT.commute_gaugeOperator_iff`).

The matter is a finite family of fermion multiplets of `N` colours at vertices of the lattice, on
their common Fock space, so that all modes anticommute (`LGT.fockFields`). For `SU(N)` on a
connected lattice an operator that is a polynomial in the link variables and in the `ψ`, `ψ†`
commutes with the gauge transformations if and only if it is a polynomial in the Wilson loops,
the strings and the junctions of `N` strings (`LGT.commute_gaugeOperator_fock_iff`).
-/

open Matrix

noncomputable section

namespace LGT

open LinkFunction GroupElement

variable {G : Type*} [Group G] {V E : Type*} {Λ : Lattice V E}

/-! ### Functions of links and matter as operators -/

section Operator

variable {𝓗 : Type*} [AddCommGroup 𝓗] [Module ℂ 𝓗]

/-- The operator `|g⟩ ⊗ φ ↦ |g⟩ ⊗ X(g) φ`, as a representation of the algebra of functions of the
links with values in the matter operators. -/
def linkMatterOperator :
    ((E → G) → Module.End ℂ 𝓗) →ₐ[ℂ] Module.End ℂ ((E → G) →₀ 𝓗) :=
  AlgHom.ofLinearMap
    { toFun := fun X ↦ Finsupp.lsum ℂ fun g ↦ Finsupp.lsingle g ∘ₗ X g
      map_add' := fun X Y ↦ Finsupp.lhom_ext fun g φ ↦ by simp
      map_smul' := fun c X ↦ Finsupp.lhom_ext fun g φ ↦ by simp }
    (Finsupp.lhom_ext fun g φ ↦ by simp) fun X Y ↦ Finsupp.lhom_ext fun g φ ↦ by simp

/-- The gauge transformation `|g⟩ ⊗ φ ↦ |k · g⟩ ⊗ Θ_k φ`. -/
def gaugeOperator (Λ : Lattice V E) (Θ : (V → G) →* (Module.End ℂ 𝓗)ˣ) (k : V → G) :
    Module.End ℂ ((E → G) →₀ 𝓗) :=
  Finsupp.lsum ℂ fun g ↦ Finsupp.lsingle (gaugeAct (Λ := Λ) k g) ∘ₗ (Θ k : Module.End ℂ 𝓗)

omit [Group G] in
@[simp]
theorem linkMatterOperator_single (X : (E → G) → Module.End ℂ 𝓗) (g : E → G) (φ : 𝓗) :
    linkMatterOperator X (Finsupp.single g φ) = Finsupp.single g (X g φ) := by
  simp [linkMatterOperator]

omit [Group G] in
theorem linkMatterOperator_injective :
    Function.Injective (linkMatterOperator (E := E) (G := G) (𝓗 := 𝓗)) := fun X Y h ↦ by
  funext g
  refine LinearMap.ext fun φ ↦ ?_
  have := LinearMap.congr_fun h (Finsupp.single g φ)
  rw [linkMatterOperator_single, linkMatterOperator_single] at this
  exact Finsupp.single_injective _ this

@[simp]
theorem gaugeOperator_single (Θ : (V → G) →* (Module.End ℂ 𝓗)ˣ) (k : V → G) (g : E → G) (φ : 𝓗) :
    gaugeOperator Λ Θ k (Finsupp.single g φ) =
      Finsupp.single (gaugeAct (Λ := Λ) k g) ((Θ k : Module.End ℂ 𝓗) φ) := by
  simp [gaugeOperator]

/-- **The operator of a function of links and matter commutes with the gauge transformations if
and only if the function is gauge invariant.** -/
theorem commute_gaugeOperator_iff (Θ : (V → G) →* (Module.End ℂ 𝓗)ˣ)
    (X : (E → G) → Module.End ℂ 𝓗) :
    (∀ k, Commute (gaugeOperator Λ Θ k) (linkMatterOperator X)) ↔
      ∀ k g, conjAlgEquiv ℂ (Θ k) (X g) = X (gaugeAct (Λ := Λ) k g) := by
  have key : ∀ k, Commute (gaugeOperator Λ Θ k) (linkMatterOperator X) ↔
      ∀ g, (Θ k : Module.End ℂ 𝓗) * X g = X (gaugeAct (Λ := Λ) k g) * Θ k := fun k ↦ by
    constructor
    · intro h g
      refine LinearMap.ext fun φ ↦ ?_
      have := LinearMap.congr_fun h.eq (Finsupp.single g φ)
      simp only [Module.End.mul_apply, linkMatterOperator_single, gaugeOperator_single] at this
      exact Finsupp.single_injective _ this
    · intro h
      refine Finsupp.lhom_ext fun g φ ↦ ?_
      simp only [Module.End.mul_apply, linkMatterOperator_single, gaugeOperator_single]
      exact congrArg _ (LinearMap.congr_fun (h g) φ)
  refine forall_congr' fun k ↦ (key k).trans (forall_congr' fun g ↦ ?_)
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul]

end Operator

/-! ### Fermion multiplets on their common Fock space -/

section Fock

variable {N : ℕ} (D : G →* Matrix (Fin N) (Fin N) ℂ) {F : Type*} [Fintype F] [DecidableEq F]
  (loc : F → V)

/-- The gauge transformations of the modes `(a, f)`: colour `a` of the multiplet `f` transforms
by `D` at the vertex of `f`. -/
def modeRep : (V → G) →* Matrix (Fin N × F) (Fin N × F) ℂ where
  toFun k := blockDiagonal fun f ↦ D (k (loc f))
  map_one' := by
    simp only [Pi.one_apply, map_one]
    exact blockDiagonal_one
  map_mul' k k' := by simp [← blockDiagonal_mul]

/-- **Fermion multiplets** `ψ_f`, `ψ†_f` of `N` colours at the vertices `loc f`, on the Fock space
of all their modes. The gauge transformations act by second quantization. -/
def fockFields : MatterFields D V F (Module.End ℂ (FermionFock.Fock (Fin N × F))) where
  loc := loc
  ψ f a := FermionFock.c (a, f)
  ψdag f a := FermionFock.cdag (a, f)
  act k := conjAlgEquiv ℂ ((FermionFock.matter (modeRep D loc)).charge k)
  act_ψ k f a := by
    have h := congrFun ((FermionFock.matter (modeRep D loc)).charge_ψ k) (a, f)
    refine h.trans ?_
    simp only [mulVec, dotProduct, liftMatrix, FermionFock.matter, modeRep, Fintype.sum_prod_type]
    simp [blockDiagonal_apply, Algebra.smul_def, ite_mul, apply_ite]
  act_ψdag k f a := by
    have h := congrFun ((FermionFock.matter (modeRep D loc)).charge_ψdag k) (a, f)
    refine h.trans ?_
    simp only [vecMul, dotProduct, liftMatrix, FermionFock.matter, modeRep, Fintype.sum_prod_type]
    simp [blockDiagonal_apply, Algebra.smul_def, Algebra.commutes, apply_ite]
  sgn := -1
  exchange := by
    have h : ∀ {u v : Module.End ℂ (FermionFock.Fock (Fin N × F))} (p : Prop) [Decidable p],
        u * v + v * u = (if p then 1 else 0) →
          ∃ c : ℂ, u * v = (-1 : ℂ) • (v * u) + algebraMap ℂ _ c := fun p _ huv ↦
      ⟨if p then 1 else 0, by
        rw [apply_ite (algebraMap ℂ _), map_one, map_zero, ← huv, neg_one_smul]
        abel⟩
    rintro _ (⟨⟨f, a⟩, rfl⟩ | ⟨⟨f, a⟩, rfl⟩) _ (⟨⟨f', a'⟩, rfl⟩ | ⟨⟨f', a'⟩, rfl⟩)
    · exact h False ((FermionFock.c_c _ _).trans (by simp))
    · exact h _ (FermionFock.c_cdag _ _)
    · exact h _ ((add_comm _ _).trans (FermionFock.c_cdag _ _))
    · exact h False ((FermionFock.cdag_cdag _ _).trans (by simp))

/-- **The gauge-invariant operators of `SU(N)` with fermions**: on a connected lattice, finite or
infinite, an operator that is a polynomial in the matrix elements of the link variables and their
inverses and in the fermion multiplets commutes with the gauge transformations if and only if it
is a polynomial in the Wilson loops, the strings `ψ†_x W ψ_y` and the junctions of `N` strings.
Without the junctions this is the assertion of arXiv:1503.02312, lines 807–812, which is false;
see `LGTLean/Models/SU2Lattice/Baryon.lean`. -/
theorem commute_gaugeOperator_fock_iff {loc : F → V} (hconn : ∀ x y, Nonempty (Λ.Path x y))
    [Nonempty V]
    {X : (E → specialUnitaryGroup (Fin N) ℂ) → Module.End ℂ (FermionFock.Fock (Fin N × F))}
    (hX : X ∈ (fockFields (specialUnitaryGroup (Fin N) ℂ).subtype loc).fieldAlgebra E) :
    (∀ k, Commute (gaugeOperator Λ (FermionFock.matter
        (modeRep (specialUnitaryGroup (Fin N) ℂ).subtype loc)).charge k) (linkMatterOperator X)) ↔
      X ∈ (fockFields (specialUnitaryGroup (Fin N) ℂ).subtype loc).stringAlgebra Λ := by
  rw [commute_gaugeOperator_iff, MatterFields.mem_stringAlgebra_specialUnitaryGroup_iff _ hconn]
  exact (and_iff_right hX).symm

end Fock

end LGT
