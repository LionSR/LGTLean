/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Matter

/-!
# Transporting and twisting a matter site

Two operations on the structure of a matter site.

* **Transport.** An algebra homomorphism `φ : A → B` carries a matter site on `A` to one on `B`,
  with the gauge action and the multiplets composed with `φ` (`LGT.Matter.map`). For an
  isomorphism `End(H) ≃ End(H')` induced by a basis of a finite-dimensional space `H`, this
  writes a matter site in a basis, as the configuration matrices of
  `LGT.GroupElement.matrixSystem` require.
* **Restriction.** A group homomorphism `f : H → G` restricts a matter site for `G` to one for
  `H`, with the gauge action `θ_{f(h)}` and the representation `D ∘ f`
  (`LGT.Matter.comap`). For the inclusion of a subgroup this is the matter of a theory in which
  only the subgroup is gauged (arXiv:2209.07355v2, lines 397–407).
* **Twist by a character.** Multiplying the gauge action by a character `χ` of the gauge group,
  `θ_g ↦ χ(g) θ_g`, changes no conjugation, so the multiplets transform as before
  (`LGT.Matter.twist`). The staggered fermions of arXiv:1607.08121 carry such a twist,
  `θ_g = e^{iφ_a Q_a} det(D(g⁻¹))^N` with `N = 0` on the even vertices and `N = 1` on the odd ones
  (lines 188–205).

The sum `Σ_a ψ†_a ψ_a` is invariant under the gauge action of every matter site
(`LGT.Matter.dotProduct_ψdag_ψ_mem_invariants`): the factors `D(g)` and `D(g⁻¹)` cancel. It is the
number operator of a fermion site of any number of colours, the mass term `ψ†(x) ψ(x)` of
arXiv:1607.08121, line 404.

## Main definitions

* `LGT.Matter.map` — a matter site transported along an algebra homomorphism.
* `LGT.Matter.comap` — a matter site restricted along a group homomorphism.
* `LGT.Matter.twist` — the gauge action multiplied by a character.

## Main results

* `LGT.Matter.map_mem_invariants`, `LGT.Matter.mem_twist_invariants`.
* `LGT.Matter.dotProduct_ψdag_ψ_mem_invariants` — `Σ_a ψ†_a ψ_a` is gauge invariant.
* `LGT.Matter.vecMul_liftMatrix_dotProduct_ψ_mem_invariants` — so is `Σ_{ab} ψ†_a Γ_{ab} ψ_b` for a
  matrix `Γ` commuting with the representation.
-/

open Matrix

namespace LGT

namespace Matter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B]

/-! ### Transport -/

/-- The image under an algebra homomorphism of a matrix of scalars, lifted to `A`, is the matrix
lifted to `B`. -/
theorem mapMatrix_liftMatrix (φ : A →ₐ[𝕜] B) (M : Matrix n n 𝕜) :
    φ.mapMatrix (liftMatrix A M) = liftMatrix B M := by
  ext i j
  simp [liftMatrix_apply]

/-- **A matter site transported along an algebra homomorphism** `φ`: the gauge action and the
multiplets are followed by `φ`. Source: arXiv:1409.3085v2, lines 148–153. -/
def map (φ : A →ₐ[𝕜] B) (m : Matter D A) : Matter D B where
  charge := (Units.map (φ : A →* B)).comp m.charge
  ψ := φ ∘ m.ψ
  ψdag := φ ∘ m.ψdag
  charge_ψdag g := by
    funext a
    have h := congrArg φ (congrFun (m.charge_ψdag g) a)
    simp only [Function.comp_apply, map_conjAlgEquiv] at h
    simp only [Function.comp_apply, MonoidHom.comp_apply]
    rw [h, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [liftMatrix_apply]
  charge_ψ g := by
    funext a
    have h := congrArg φ (congrFun (m.charge_ψ g) a)
    simp only [Function.comp_apply, map_conjAlgEquiv] at h
    simp only [Function.comp_apply, MonoidHom.comp_apply]
    rw [h, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [liftMatrix_apply]

@[simp]
theorem map_ψ (φ : A →ₐ[𝕜] B) (m : Matter D A) (a : n) : (m.map φ).ψ a = φ (m.ψ a) :=
  rfl

@[simp]
theorem map_ψdag (φ : A →ₐ[𝕜] B) (m : Matter D A) (a : n) : (m.map φ).ψdag a = φ (m.ψdag a) :=
  rfl

theorem map_charge (φ : A →ₐ[𝕜] B) (m : Matter D A) (g : G) :
    ((m.map φ).charge g : B) = φ (m.charge g) :=
  rfl

/-- The image of a gauge-invariant operator is gauge invariant. -/
theorem map_mem_invariants (φ : A →ₐ[𝕜] B) (m : Matter D A) {a : A} (ha : a ∈ m.invariants) :
    φ a ∈ (m.map φ).invariants :=
  (mem_invariants_iff _).mpr fun g ↦ ((mem_invariants_iff _).mp ha g).map φ

/-! ### Restriction along a group homomorphism -/

/-- **A matter site restricted along a group homomorphism** `f : H →* G`: the gauge action is
`θ_{f(h)}`, and the multiplets transform in the representation `D ∘ f`. For the inclusion of a
subgroup `N` this is the matter of the theory in which only `N` is gauged.
Source: arXiv:2209.07355v2, lines 397–407. -/
def comap {H : Type*} [Group H] (f : H →* G) (m : Matter D A) : Matter (D.comp f) A where
  charge := m.charge.comp f
  ψ := m.ψ
  ψdag := m.ψdag
  charge_ψdag h := m.charge_ψdag (f h)
  charge_ψ h := by
    change conjAlgEquiv 𝕜 (m.charge (f h)) ∘ m.ψ = liftMatrix A (D (f h⁻¹)) *ᵥ m.ψ
    rw [map_inv]
    exact m.charge_ψ (f h)

theorem comap_charge {H : Type*} [Group H] (f : H →* G) (m : Matter D A) (h : H) :
    (m.comap f).charge h = m.charge (f h) :=
  rfl

/-! ### Twist by a character -/

/-- Conjugation by a unit is unchanged when the unit is multiplied by a scalar. -/
theorem conjAlgEquiv_map_algebraMap_mul (c : 𝕜ˣ) (u : Aˣ) (x : A) :
    conjAlgEquiv 𝕜 (Units.map (algebraMap 𝕜 A : 𝕜 →* A) c * u) x = conjAlgEquiv 𝕜 u x := by
  simp only [conjAlgEquiv_apply, mul_inv_rev, Units.val_mul, Units.coe_map, ← map_inv,
    MonoidHom.coe_ofClass]
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Units.mul_inv, one_smul]

/-- **The gauge action multiplied by a character** `χ`: `θ_g ↦ χ(g) θ_g`. The scalars `χ(g)` are
central, so the multiplets transform as before. Source: arXiv:1607.08121, lines 188–205. -/
def twist (m : Matter D A) (χ : G →* 𝕜ˣ) : Matter D A where
  charge :=
    { toFun := fun g ↦ Units.map (algebraMap 𝕜 A : 𝕜 →* A) (χ g) * m.charge g
      map_one' := by simp
      map_mul' := fun g h ↦ by
        ext
        simp only [map_mul, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
        rw [mul_assoc, mul_assoc, ← mul_assoc (m.charge g : A), ← Algebra.commutes]
        simp only [mul_assoc] }
  ψ := m.ψ
  ψdag := m.ψdag
  charge_ψdag g := by
    funext a
    exact (conjAlgEquiv_map_algebraMap_mul _ _ _).trans (congrFun (m.charge_ψdag g) a)
  charge_ψ g := by
    funext a
    exact (conjAlgEquiv_map_algebraMap_mul _ _ _).trans (congrFun (m.charge_ψ g) a)

@[simp]
theorem twist_ψ (m : Matter D A) (χ : G →* 𝕜ˣ) : (m.twist χ).ψ = m.ψ :=
  rfl

@[simp]
theorem twist_ψdag (m : Matter D A) (χ : G →* 𝕜ˣ) : (m.twist χ).ψdag = m.ψdag :=
  rfl

/-- **Twisting by a character changes no invariant**: the scalars `χ(g)` are central. -/
theorem mem_twist_invariants (m : Matter D A) (χ : G →* 𝕜ˣ) {a : A} (ha : a ∈ m.invariants) :
    a ∈ (m.twist χ).invariants := by
  refine (mem_invariants_iff _).mpr fun g ↦ ?_
  change Commute (algebraMap 𝕜 A (χ g) * m.charge g) a
  exact (Algebra.commute_algebraMap_left _ a).mul_left ((mem_invariants_iff _).mp ha g)

/-! ### The number operator -/

/-- **`Σ_a ψ†_a ψ_a` is gauge invariant** at every matter site: under the gauge action the
factors `D(g)` of `ψ†` and `D(g⁻¹)` of `ψ` cancel. For fermions it is the number operator, the
mass term of arXiv:1607.08121, lines 400–405. -/
theorem dotProduct_ψdag_ψ_mem_invariants (m : Matter D A) : m.ψdag ⬝ᵥ m.ψ ∈ m.invariants := by
  refine (mem_invariants_iff _).mpr fun g ↦ commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  have h1 : conjAlgEquiv 𝕜 (m.charge g) (m.ψdag ⬝ᵥ m.ψ) =
      (conjAlgEquiv 𝕜 (m.charge g) ∘ m.ψdag) ⬝ᵥ (conjAlgEquiv 𝕜 (m.charge g) ∘ m.ψ) := by
    simp only [dotProduct, map_sum, map_mul, Function.comp_apply]
  rw [h1, m.charge_ψdag, m.charge_ψ, ← dotProduct_mulVec, mulVec_mulVec, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one, map_one, one_mulVec]

/-- **`Σ_{ab} ψ†_a Γ_{ab} ψ_b` is gauge invariant** at every matter site when the matrix `Γ`
commutes with the representation, as the matrix `β = σ_z` of the mass term `M ψ† β ψ` of naive
fermions does with the scalar action of `U(1)` (arXiv:1503.02312v2, lines 1960–1966). -/
theorem vecMul_liftMatrix_dotProduct_ψ_mem_invariants (m : Matter D A) {Γ : Matrix n n 𝕜}
    (hΓ : ∀ g, Commute Γ (D g)) : (m.ψdag ᵥ* liftMatrix A Γ) ⬝ᵥ m.ψ ∈ m.invariants := by
  refine (mem_invariants_iff _).mpr fun g ↦ commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  have h1 : conjAlgEquiv 𝕜 (m.charge g) ((m.ψdag ᵥ* liftMatrix A Γ) ⬝ᵥ m.ψ) =
      (conjAlgEquiv 𝕜 (m.charge g) ∘ (m.ψdag ᵥ* liftMatrix A Γ)) ⬝ᵥ
        (conjAlgEquiv 𝕜 (m.charge g) ∘ m.ψ) := by
    simp only [dotProduct, map_sum, map_mul, Function.comp_apply]
  rw [h1, comp_vecMul_liftMatrix, m.charge_ψdag, m.charge_ψ, dotProduct_mulVec, vecMul_vecMul,
    vecMul_vecMul, ← map_mul, ← map_mul, ← Matrix.mul_assoc, ← (hΓ g).eq, Matrix.mul_assoc,
    ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]

end Matter

end LGT
