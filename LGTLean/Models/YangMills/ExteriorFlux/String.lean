/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Electric
import LGTLean.Models.YangMills.StaticString

/-!
# The string between two static charges in an exterior power

On a finite lattice with `SU(N)` link variables in the defining representation let static charges in
the representation `B = Λ^a ℂ^N` and its conjugate be placed at the vertices `x ≠ y` (`staticPair`),
for `a ∈ ℤ/N` represented by `0 ≤ a < N`. For a path `p` from `x` to `y` that visits no link twice,
`LGT.YangMills.exteriorString a p` is the state in which the charges are joined by the Wilson line
`B(U_p)` and there is no flux off `p`. It is a vector of the original state space, with the links in
the representative functions of the defining representation, because the matrix elements of `B` are
minors of `U`. It generalizes the string of arXiv:1503.02312v2, lines 1127–1157, from `a = 1` to
exterior charges; the minors are the compound matrix of arXiv:2112.02090v1, eq:qr-suN.

It is gauge invariant, not zero, and has on every link of `p` the electric energy
`fluxCost a = (N + 1) a (N - a) / (2 N)`, in the normalization of arXiv:hep-lat/0107007v2, Appendix
A.3, (56)–(59), and no energy on the other links.

## Main definitions

* `LGT.YangMills.exteriorString`

## Main results

* `LGT.YangMills.exteriorString_mem_physical`, `LGT.YangMills.exteriorString_mem_linkEigenspace`:
  gauge invariance and the energy of every link.
-/

open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

/-- Every matrix element of the `a`-th exterior power is a representative function of the defining
representation and an eigenfunction of `E²` with the eigenvalue `fluxCost a`. -/
theorem hasEigenEntries_exteriorHom (a : ZMod N) (hT : IsColourBasis T) :
    HasEigenEntries (casimir T) (fluxCost a) (exteriorHom N a.val) := by
  intro i j
  exact ⟨minor i j, casimir_tupleMinor (NeZero.ne N) hT (compoundEmb i) (compoundEmb j),
    fun g ↦ (exteriorHom_apply i j g).symm⟩

omit [NeZero N] in
/-- The central element `e^{2πi/N}` acts on the `a`-th exterior power by `e^{2πi a/N}`. -/
theorem exteriorHom_centre (a : ZMod N) {z : G₀} (hz : D₀ z = rootN N • 1) :
    (exteriorHom N a.val) z = (fluxPhase a : ℂ) • 1 := by
  ext i j
  have he (g : G₀) :
      (exteriorHom N a.val) g i j = ((D₀ g).submatrix (compoundEmb i) (compoundEmb j)).det :=
    (exteriorHom_apply i j g).trans (tupleMinor_apply _ _ _)
  have h1 := he 1
  rw [map_one, map_one] at h1
  rw [he, hz, submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul, Fintype.card_fin,
    ← h1, Matrix.smul_apply, smul_eq_mul, fluxPhase_val]

/-- The central element `e^{2πi/N}` acts on the static charges by the phase of the residue `a` at
`x` and `-a` at `y`. In the sign convention for the divergence of the flux on the links this is the
pair of charges with the residue `-a` at `x`. -/
theorem exterior_charge (a : ZMod N) (hxy : x ≠ y) {z : G₀} (hz : D₀ z = rootN N • 1)
    (v : V) (w : (pairColour x y v).Index (CompoundIndex N a.val) → ℂ) :
    ((staticPair D₀ (exteriorHom N a.val) x y v).charge z : Module.End ℂ _) w =
      (fluxPhase (-Lattice.pairCharge x y (-a) v) : ℂ) • w := by
  rw [staticPair_charge (Units.ne_zero (fluxPhase a)) (exteriorHom_centre a hz)]
  congr 1
  rw [Lattice.pairCharge_apply]
  by_cases hx : v = x
  · subst v
    simp [pairColour_left, hxy.symm, StaticColour.centralCharge]
  by_cases hy : v = y
  · subst v
    simp [pairColour_right hxy, hxy, StaticColour.centralCharge, fluxPhase_neg]
  simp [pairColour_of_ne hx hy, Ne.symm hx, Ne.symm hy, fluxPhase_zero,
    StaticColour.centralCharge]

variable [Fintype V] [Fintype E]

private theorem exists_exteriorString (a : ZMod N) (p : Λ.Path x y)
    (hp : p.links.card = p.length) :
    ∃ φ : (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀),
      ∀ u, value u φ = value u (pairState Λ p (pureVacuum (exteriorHom N a.val) V E)) := by
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  obtain ⟨φ, _, hv⟩ := exists_pairString hT (hasEigenEntries_exteriorHom a hT) p hp
  exact ⟨φ, hv⟩

/-- The state of the two opposite charges in the `a`-th exterior power joined by the Wilson line
along the path `p`, which visits no link twice. It is characterized by its values,
`value_exteriorString`, and does not depend on the electric couplings. -/
def exteriorString (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀) :=
  (exists_exteriorString a p hp).choose

/-- The value of the string at a configuration `u` is that of the Wilson line along `p` in the
`a`-th exterior power. -/
theorem value_exteriorString (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length)
    (u : E → G₀) : value u (exteriorString a p hp) =
      value u (pairState Λ p (pureVacuum (exteriorHom N a.val) V E)) :=
  (exists_exteriorString a p hp).choose_spec u

/-- For `x ≠ y` the string is gauge invariant. -/
theorem exteriorString_mem_physical (a : ZMod N) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ∈ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical :=
  mem_physical_staticPair hxy p (value_exteriorString a p hp)

/-- For `x ≠ y` the string is not zero. -/
theorem exteriorString_ne_zero (a : ZMod N) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ≠ 0 := by
  have : Nonempty (CompoundIndex N a.val) := Fintype.card_pos_iff.mp
    (by rw [card_compoundIndex]; exact Nat.choose_pos a.val_lt.le)
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  exact ne_zero_staticPair ((hasEigenEntries_exteriorHom a hT).continuous
    continuous_specialUnitaryHom) exteriorHom_unitary hxy p (value_exteriorString a p hp)

/-- On every link of `p` the string has the electric energy `fluxCost a`, and on every other link
the energy zero. -/
theorem exteriorString_mem_linkEigenspace (a : ZMod N) (hT : IsColourBasis T)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ∈ linkEigenspace Λ (staticPair D₀ (exteriorHom N a.val) x y) (casimir T)
      (fun e ↦ if e ∈ p.links then (fluxCost a : ℂ) else 0) := by
  obtain ⟨φ, he, hv⟩ := exists_pairString hT (hasEigenEntries_exteriorHom a hT) p hp
  have h : exteriorString a p hp = φ := value_ext fun u ↦
    (value_exteriorString a p hp u).trans (hv u).symm
  exact h.symm ▸ he

end LGT.YangMills
