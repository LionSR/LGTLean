/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.Electric
import LGTLean.Models.YangMills.StaticString

/-!
# An exterior string with its two charges

The string of arXiv:1503.02312v2, lines 1127–1157, can be built on
the original `SU(N)` links with charges of any exterior degree.
The Wilson representation is the compound matrix of minors of
arXiv:2112.02090v1, eq:qr-suN. Its Casimir is in the normalization
of arXiv:hep-lat/0107007v2, Appendix A.3, (56)–(59).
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

/-- Every entry of the exterior representation has the indicated
Casimir in the original link space. -/
theorem hasEigenEntries_exteriorHom (a : ZMod N) (hT : IsColourBasis T) :
    HasEigenEntries (casimir T) (fluxCost a) (exteriorHom N a.val) := by
  intro i j
  exact ⟨minor i j, casimir_tupleMinor (NeZero.ne N) hT (compoundEmb i) (compoundEmb j),
    fun g ↦ (exteriorHom_apply i j g).symm⟩

omit [NeZero N] in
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

/-- At the initial vertex the residue of the matter is `a`. Thus
the required divergence of the links in the conjugated basis is
the pair with initial residue `-a`. -/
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

/-- The state of the two opposite exterior charges joined by the
path `p`. The definition is independent of the electric coupling
and of the choice of Lie algebra basis. -/
def exteriorString (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀) :=
  (exists_exteriorString a p hp).choose

theorem value_exteriorString (a : ZMod N) (p : Λ.Path x y) (hp : p.links.card = p.length)
    (u : E → G₀) : value u (exteriorString a p hp) =
      value u (pairState Λ p (pureVacuum (exteriorHom N a.val) V E)) :=
  (exists_exteriorString a p hp).choose_spec u

theorem exteriorString_mem_physical (a : ZMod N) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ∈ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical :=
  mem_physical_staticPair hxy p (value_exteriorString a p hp)

theorem exteriorString_ne_zero (a : ZMod N) (hxy : x ≠ y)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ≠ 0 := by
  have : Nonempty (CompoundIndex N a.val) := Fintype.card_pos_iff.mp
    (by rw [card_compoundIndex]; exact Nat.choose_pos a.val_lt.le)
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  exact ne_zero_staticPair ((hasEigenEntries_exteriorHom a hT).continuous
    continuous_specialUnitaryHom) exteriorHom_unitary hxy p (value_exteriorString a p hp)

theorem exteriorString_mem_linkEigenspace (a : ZMod N) (hT : IsColourBasis T)
    (p : Λ.Path x y) (hp : p.links.card = p.length) :
    exteriorString a p hp ∈ linkEigenspace Λ (staticPair D₀ (exteriorHom N a.val) x y) (casimir T)
      (fun e ↦ if e ∈ p.links then (fluxCost a : ℂ) else 0) := by
  obtain ⟨φ, he, hv⟩ := exists_pairString hT (hasEigenEntries_exteriorHom a hT) p hp
  have h : exteriorString a p hp = φ := value_ext fun u ↦
    (value_exteriorString a p hp u).trans (hv u).symm
  exact h.symm ▸ he

end LGT.YangMills
