/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusGroundSpace

/-!
# Wegner duality of the `ℤ₂` gauge theory on the torus, sector by sector

On the `L × L` square torus the duality map of `LGT.Z2.dualityMap` is neither injective nor onto
the gauge-invariant subspace. The plaquette fluxes of a configuration satisfy the global
constraint `Π_p Φ_p = 1`, and a gauge-invariant wave function depends on the configuration
through its fluxes and its two windings, the holonomies around the non-contractible cycles. The
duality holds sector by sector. For a sector `s ∈ ℤ₂ × ℤ₂`, a character of the windings, the
twisted duality map is

`W_s |μ⟩ = Σ_{g : Φ(g) = μ} χ_s(winding g) |g⟩`.

It intertwines the plaquette operator `W_p` with the dual field `σ^z_p`, and the flip `X_e` of a
link with `ε_s(e)` times the flip of the dual spins of the plaquettes that `e` bounds (two for
`L ≥ 2`), where the sign `ε_s(e) = χ_s(winding X_e)` is `-1` on the links of the row `y = 0` or
of the column `x = 0` whose winding `s` twists. So `κ Σ_e (1 - X_e) - β Σ_p W_p` corresponds to
the Ising model `κ Σ_e (1 - ε_s(e) σ^x σ^x) - β Σ_p σ^z_p` with twisted boundary conditions.
Everything holds for every `L ≥ 1`. The map `W_s`
vanishes on the dual states with `Π_p σ^z_p = -1`, is injective on those with `Π_p σ^z_p = 1`,
and the gauge-invariant subspace is the direct sum of the images of the four sectors: it is
linearly equivalent to four copies of the dual states with `Π_p σ^z_p = 1`, and the
gauge-invariant spectrum is the union of the spectra of the four twisted Ising models on them.
The untwisted sector `s = 1` is the duality map `LGT.Z2.dualityMap` itself. In the gauge theory
the sectors are the eigenspaces of the 't Hooft loops, the products of `X_e` along the dual
cycles, which flip the windings; see `LGT.Z2.range_torusDualityMap` in
`LGTLean/Examples/Z2Square/TorusLoops.lean`.

Wegner's duality is not stated in the sources of this library; see the module docstring of
`LGTLean/Examples/Z2Square/Duality.lean`. ArXiv:1503.02312v2, lines 1043–1054, mentions only the
self-duality of the `ℤ_N` theory in `3 + 1` dimensions. The classical references are F. J.
Wegner, J. Math. Phys. 12 (1971) 2259, and J. B. Kogut, Rev. Mod. Phys. 51 (1979) 659; the
sectors on the torus are those of the toric code, A. Yu. Kitaev, Ann. Phys. 303 (2003) 2. The
plaquette operator is that of arXiv:1409.3085v2, `mag` (lines 387–390) and `discmag` (lines
588–601). Here the duality is proved, not cited.

**Scope restriction (`ℤ₂`, square torus):** the sector-by-sector duality is proved for the group
`ℤ₂` on the `L × L` square torus. See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.sectorSign` — the four characters of the windings.
* `LGT.Z2.torusDualityMap` — the twisted duality map of a sector.
* `LGT.Z2.twistSign`, `LGT.Z2.twistedDualHamiltonian` — the dual Ising model with twisted
  boundary conditions.
* `LGT.Z2.dualParity`, `LGT.Z2.dualConstraint` — `Π_p σ^z_p` and its eigenspace of eigenvalue
  `1`.
* `LGT.Z2.torusDualitySum`, `LGT.Z2.torusDualityEquiv` — the four sectors together, and the
  duality as a linear equivalence onto the gauge-invariant subspace.

## Main results

* `LGT.Z2.exists_plaquetteSign_eq` — every flux configuration with `Π_p μ_p = 1` occurs.
* `LGT.Z2.exists_gaugeAct_of_plaquetteSign_eq` — configurations with the same fluxes and
  windings are gauge equivalent.
* `LGT.Z2.winding_mulSingle` — the twisted dual bonds cross the row `y = 0` or the column
  `x = 0`.
* `LGT.Z2.torusDualityMap_one` — the untwisted sector is `LGT.Z2.dualityMap`.
* `LGT.Z2.hamiltonian_comp_torusDualityMap` — the duality map of a sector intertwines the
  Hamiltonian with the twisted Ising Hamiltonian.
* `LGT.Z2.torusDualityMap_dualBasis_eq_zero`, `LGT.Z2.torusDualityMap_injective` — the
  constraint `Π_p σ^z_p = 1`.
* `LGT.Z2.torus_exists_physical_eigenvector_iff` — Wegner duality of the spectra on the torus.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

section Sectors

/-- The pairing of `ℤ₂ = {±1}` with itself: `-1` exactly when both signs are `-1`. -/
def signPairing (a b : ℤˣ) : ℤˣ :=
  if a = -1 ∧ b = -1 then -1 else 1

theorem signPairing_mul_right : ∀ a b c : ℤˣ,
    signPairing a (b * c) = signPairing a b * signPairing a c := by
  unfold signPairing
  decide

theorem signPairing_comm : ∀ a b : ℤˣ, signPairing a b = signPairing b a := by
  unfold signPairing
  decide

/-- The character of the windings `w` that labels the sector `s`. -/
def sectorSign (s w : ℤˣ × ℤˣ) : ℤˣ :=
  signPairing s.1 w.1 * signPairing s.2 w.2

theorem sectorSign_mul_right (s w w' : ℤˣ × ℤˣ) :
    sectorSign s (w * w') = sectorSign s w * sectorSign s w' := by
  simp only [sectorSign, Prod.fst_mul, Prod.snd_mul, signPairing_mul_right]
  exact mul_mul_mul_comm _ _ _ _

theorem sectorSign_comm (s w : ℤˣ × ℤˣ) : sectorSign s w = sectorSign w s := by
  rw [sectorSign, sectorSign, signPairing_comm s.1, signPairing_comm s.2]

@[simp]
theorem sectorSign_one_left (w : ℤˣ × ℤˣ) : sectorSign 1 w = 1 := by
  simp [sectorSign, signPairing]

/-- **Orthogonality of the four characters of `ℤ₂ × ℤ₂`.** -/
theorem sum_sectorSign_mul (s s' : ℤˣ × ℤˣ) :
    ∑ w : ℤˣ × ℤˣ, ((sectorSign s w : ℤ) : ℂ) * ((sectorSign s' w : ℤ) : ℂ) =
      if s = s' then 4 else 0 := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [Fintype.sum_prod_type, hu]
  obtain ⟨a, b⟩ := s
  obtain ⟨a', b'⟩ := s'
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or a' with rfl | rfl <;>
    rcases Int.units_eq_one_or b' with rfl | rfl <;>
    simp [sectorSign, signPairing, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide)] <;> norm_num

end Sectors

variable {L : ℕ} [NeZero L]

section Classification

/-- **Two configurations with the same plaquette fluxes and the same windings are gauge
equivalent** on the torus. -/
theorem exists_gaugeAct_of_plaquetteSign_eq (g g' : (ZMod L × ZMod L) × Bool → ℤˣ)
    (hf : ∀ v, plaquetteSign g v = plaquetteSign g' v) (hw : winding g = winding g') :
    ∃ k, g' = GroupElement.gaugeAct (Λ := squareTorus L) k g := by
  obtain ⟨k, hk⟩ := exists_gaugeAct_of_flat (g' * g)
    (fun v ↦ by rw [plaquetteSign_mul, hf, Int.units_mul_self])
    (by rw [winding_mul, hw, Prod.ext_iff]
        exact ⟨Int.units_mul_self _, Int.units_mul_self _⟩)
  refine ⟨k, ?_⟩
  rw [gaugeAct_eq_mul, ← hk, mul_assoc, show g * g = 1 from funext fun _ ↦ Int.units_mul_self _,
    mul_one]

/-- On the ring `ZMod L`, a family of signs with product `1` is a coboundary:
`ν x = V x V (x + 1)`. -/
theorem exists_mul_add_one_eq (ν : ZMod L → ℤˣ) (hν : ∏ x, ν x = 1) :
    ∃ V : ZMod L → ℤˣ, ∀ x, V x * V (x + 1) = ν x := by
  let P : ℕ → ℤˣ := fun n ↦ ∏ s ∈ range n, ν s
  have hP : ∀ n, P (n + L) = P n := fun n ↦ by
    simp only [P, prod_range_add, prod_range_natCast_add ν n, hν, mul_one]
  have hmod : ∀ q r, P (r + L * q) = P r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hP, ih]
  have hcast : ∀ a : ℕ, P (a : ZMod L).val = P a := fun a ↦ by
    rw [ZMod.val_natCast, ← hmod (a / L) (a % L), Nat.mod_add_div]
  refine ⟨fun x ↦ P x.val, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, (a : ZMod L) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
  change P (a : ZMod L).val * P ((a : ZMod L) + 1).val = ν a
  rw [← Nat.cast_succ, hcast, hcast]
  simp only [P, prod_range_succ, ← mul_assoc, Int.units_mul_self, one_mul]

theorem units_mul_eq_of_mul_eq : ∀ a b c d m : ℤˣ, a * b = m * (c * d) → c * b * d * a = m := by
  decide

/-- **Every configuration of plaquette fluxes with product `1` occurs on the torus**: put the
row products of the fluxes on the horizontal links of the column `x = 0`, and solve along every
row with the vertical links. -/
theorem exists_plaquetteSign_eq (μ : ZMod L × ZMod L → ℤˣ) (hμ : ∏ v, μ v = 1) :
    ∃ g : (ZMod L × ZMod L) × Bool → ℤˣ, ∀ v, plaquetteSign g v = μ v := by
  obtain ⟨c, hc⟩ := exists_mul_add_one_eq (fun y ↦ ∏ x, μ (x, y)) (by
    rw [← hμ, Fintype.prod_prod_type, prod_comm])
  have hν : ∀ y, ∏ x, μ (x, y) * (if x = 0 then c y * c (y + 1) else 1) = 1 := fun y ↦ by
    rw [prod_mul_distrib, prod_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (mem_univ _)).elim, hc,
      Int.units_mul_self]
  choose V hV using fun y ↦ exists_mul_add_one_eq _ (hν y)
  refine ⟨fun e ↦ if e.2 then V e.1.2 e.1.1 else if e.1.1 = 0 then c e.1.2 else 1, fun v ↦ ?_⟩
  obtain ⟨x, y⟩ := v
  have h := hV y x
  simp only [plaquetteSign, Bool.false_eq_true, ite_false, ite_true]
  by_cases hx : x = 0
  · subst hx
    simp only [ite_true] at h ⊢
    exact units_mul_eq_of_mul_eq _ _ _ _ _ h
  · simp only [hx, ite_false, mul_one, one_mul] at h ⊢
    rw [mul_comm]
    exact h

end Classification

section TwistedDuality

/-- The plaquette fluxes of a configuration of the torus. -/
local notation "Φ" => fluxMap (squareTorus L) (squareTorusPlaquettes L)

/-- **The twisted duality map of the sector `s`**:
`|μ⟩ ↦ Σ_{g : Φ(g) = μ} χ_s(winding g) |g⟩`, defined by its coefficients. -/
def torusDualityMap (s : ℤˣ × ℤˣ) :
    DualSpace (ZMod L × ZMod L) →ₗ[ℂ] StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) :=
  (configBasis _ _).equivFun.symm.toLinearMap ∘ₗ
    LinearMap.pi fun q ↦ ((sectorSign s (winding q.2) : ℤ) : ℂ) •
      (Finsupp.lapply (Φ q.2) ∘ₗ (dualBasis (ZMod L × ZMod L)).repr.toLinearMap)

theorem configBasis_repr_torusDualityMap (s : ℤˣ × ℤˣ) (x : DualSpace (ZMod L × ZMod L))
    (q : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) :
    (configBasis _ _).repr (torusDualityMap s x) q =
      ((sectorSign s (winding q.2) : ℤ) : ℂ) * (dualBasis _).repr x (Φ q.2) := by
  rw [torusDualityMap, LinearMap.comp_apply, LinearEquiv.coe_coe, configBasis_repr_equivFun_symm]
  rfl

/-- **The untwisted sector is the duality map** `LGT.Z2.dualityMap` of the torus. -/
theorem torusDualityMap_one :
    torusDualityMap (L := L) 1 = dualityMap (squareTorus L) (squareTorusPlaquettes L) :=
  LinearMap.ext fun x ↦ (configBasis _ _).ext_elem fun q ↦ by
    rw [configBasis_repr_torusDualityMap, configBasis_repr_dualityMap, sectorSign_one_left,
      Units.val_one, Int.cast_one, one_mul]

/-- The twisted duality map is gauge invariant. -/
theorem torusDualityMap_mem_physical (s : ℤˣ × ℤˣ) (x : DualSpace (ZMod L × ZMod L)) :
    torusDualityMap s x ∈ (system (L := L)).physical := by
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff]
  intro k q
  rw [configBasis_repr_torusDualityMap, configBasis_repr_torusDualityMap, fluxMap_gaugeAct,
    winding_gaugeAct]

/-- **Wegner duality on the torus, magnetic term**: `W_p` corresponds to `σ^z_p` in every
sector. -/
theorem wilsonLoop_comp_torusDualityMap (s : ℤˣ × ℤˣ) (p : ZMod L × ZMod L) :
    (system (L := L)).wilsonLoop (squarePlaquette p) ∘ₗ torusDualityMap s =
      torusDualityMap s ∘ₗ dualZ p := by
  refine LinearMap.ext fun x ↦ (configBasis _ _).ext_elem fun q ↦ ?_
  have h1 := (configBasis _ _).repr_apply_eq_mul_of_apply_eq_smul
    ((latticeSystem (squareTorus L)).wilsonLoop (squareTorusPlaquettes L p).2)
    (fun q ↦ ((((squareTorusPlaquettes L p).2.holonomy q.2 : ℤˣ) : ℤ) : ℂ))
    (fun q ↦ by
      rw [tensorBasisBasis_apply]
      exact wilsonLoop_tensorBasis' _ (squareTorusPlaquettes L p).2 q.2) (torusDualityMap s x) q
  have h2 := (dualBasis _).repr_apply_eq_mul_of_apply_eq_smul (dualZ p)
    (fun μ ↦ ((μ p : ℤ) : ℂ)) (dualZ_dualBasis p) x (Φ q.2)
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  erw [h1]
  rw [configBasis_repr_torusDualityMap, configBasis_repr_torusDualityMap, h2]
  simp only [fluxMap]
  ring

/-- The sign of the dual bond of the link `e` in the sector `s`: the character of the windings
of the configuration with the single link `e` flipped. -/
def twistSign (s : ℤˣ × ℤˣ) (e : (ZMod L × ZMod L) × Bool) : ℤˣ :=
  sectorSign s (winding (Pi.mulSingle e (-1)))

/-- The windings of the configuration with the single link `e` flipped: the first is `-1` for
the horizontal links of the row `y = 0`, the second for the vertical links of the column
`x = 0`. So the twist of the sector `s` acts on the dual bonds that cross these two cycles. -/
theorem winding_mulSingle (e : (ZMod L × ZMod L) × Bool) :
    winding (Pi.mulSingle e (-1)) =
      (if e.1.2 = 0 ∧ e.2 = false then -1 else 1, if e.1.1 = 0 ∧ e.2 = true then -1 else 1) := by
  obtain ⟨⟨a, b⟩, d⟩ := e
  simp only [winding, Pi.mulSingle_apply, Prod.mk.injEq]
  cases d <;> simp [eq_comm (b := b), eq_comm (b := a), ite_and]

/-- **Wegner duality on the torus, electric term**: the flip `X_e` corresponds to `ε_s(e)` times
the flip of the dual spins of the plaquettes that `e` bounds. -/
theorem linkEmb_flip_comp_torusDualityMap (s : ℤˣ × ℤˣ) (e : (ZMod L × ZMod L) × Bool) :
    (latticeSystem (squareTorus L)).linkEmb e flip ∘ₗ torusDualityMap s =
      torusDualityMap s ∘ₗ
        (((twistSign s e : ℤ) : ℂ) • dualBond (squareTorus L) (squareTorusPlaquettes L) e) := by
  refine LinearMap.ext fun x ↦ (configBasis _ _).ext_elem fun q ↦ ?_
  let σ : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ) ≃
      (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ) :=
    (Equiv.refl _).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1)))
  let τ : (ZMod L × ZMod L → ℤˣ) ≃ (ZMod L × ZMod L → ℤˣ) :=
    Equiv.mulRight (bondSign (squareTorus L) (squareTorusPlaquettes L) e)
  have h1 := (configBasis _ _).repr_apply_eq_of_apply_eq_basis
    ((latticeSystem (squareTorus L)).linkEmb e flip) σ (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact linkEmb_flip_tensorBasis _ e q.2) (torusDualityMap s x) (σ.symm q)
  have h2 := (dualBasis _).repr_apply_eq_of_apply_eq_basis
    (dualBond (squareTorus L) (squareTorusPlaquettes L) e) τ
    (dualBond_dualBasis _ _ e) x (τ.symm (Φ q.2))
  rw [Equiv.apply_symm_apply] at h1 h2
  have hδ : (Pi.mulSingle e (-1) : (ZMod L × ZMod L) × Bool → ℤˣ)⁻¹ = Pi.mulSingle e (-1) := by
    rw [← Pi.mulSingle_inv, Int.units_inv_eq_self]
  have hσ : (σ.symm q).2 = q.2 * Pi.mulSingle e (-1) := by
    change q.2 * (Pi.mulSingle e (-1))⁻¹ = _
    rw [hδ]
  have hτ : τ.symm (Φ q.2) = Φ q.2 * bondSign (squareTorus L) (squareTorusPlaquettes L) e := by
    change Φ q.2 * (bondSign (squareTorus L) (squareTorusPlaquettes L) e)⁻¹ = _
    rw [bondSign_inv]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, configBasis_repr_torusDualityMap,
    configBasis_repr_torusDualityMap, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, h2,
    hσ, hτ, fluxMap_mul_mulSingle, winding_mul, sectorSign_mul_right, twistSign, Units.val_mul,
    Int.cast_mul, smul_eq_mul]
  ring

/-- **The dual Ising Hamiltonian with twisted boundary conditions**
`κ Σ_e (1 - ε_s(e) Π_{p ∋ e} σ^x_p) - β Σ_p σ^z_p`. -/
def twistedDualHamiltonian (s : ℤˣ × ℤˣ) (κ β : ℂ) :
    Module.End ℂ (DualSpace (ZMod L × ZMod L)) :=
  κ • ∑ e, (1 - ((twistSign s e : ℤ) : ℂ) • dualBond (squareTorus L) (squareTorusPlaquettes L) e) -
    β • ∑ p, dualZ p

theorem twistedDualHamiltonian_one (κ β : ℂ) :
    twistedDualHamiltonian (L := L) 1 κ β =
      dualHamiltonian (squareTorus L) (squareTorusPlaquettes L) κ β := by
  simp [twistedDualHamiltonian, twistSign, dualHamiltonian]

/-- **Wegner duality on the torus, sector by sector**: the twisted duality map of the sector `s`
intertwines the Hamiltonian `κ Σ_e (1 - X_e) - β Σ_p W_p` of the `ℤ₂` gauge theory on the torus
with the twisted Ising Hamiltonian. -/
theorem hamiltonian_comp_torusDualityMap (s : ℤˣ × ℤˣ) (κ β : ℂ) :
    (couplings (L := L) κ β).interaction.hamiltonian ∘ₗ torusDualityMap s =
      torusDualityMap s ∘ₗ twistedDualHamiltonian s κ β := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 := fun e ↦ LinearMap.congr_fun (linkEmb_flip_comp_torusDualityMap s e) x
  have h2 := fun p ↦ LinearMap.congr_fun (wilsonLoop_comp_torusDualityMap s p) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  rw [hamiltonian_eq]
  simp only [electricHamiltonian, magneticHamiltonian, twistedDualHamiltonian, electric_eq,
    map_sub, map_one, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Module.End.one_apply, map_sum, map_smul, h1, h2]

/-- The product `Π_p σ^z_p` of the dual fields. -/
def dualParity : Module.End ℂ (DualSpace (ZMod L × ZMod L)) :=
  PiTensorProduct.map fun _ ↦ diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ)

theorem dualParity_dualBasis (μ : ZMod L × ZMod L → ℤˣ) :
    dualParity (dualBasis _ μ) = (((∏ p, μ p : ℤˣ) : ℤ) : ℂ) • dualBasis _ μ := by
  rw [basisVecBasis_apply, dualParity, basisVec, PiTensorProduct.map_tprod]
  simp only [diagEnd_single, mul_one]
  rw [show (fun p ↦ Finsupp.single (μ p) ((μ p : ℤ) : ℂ)) =
      fun p ↦ ((μ p : ℤ) : ℂ) • Finsupp.single (μ p) (1 : ℂ) from
    funext fun p ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    MultilinearMap.map_smul_univ]
  push_cast
  rfl

variable (L) in
/-- **The dual constraint** `Π_p σ^z_p = 1`: the eigenspace of the product of the dual fields of
eigenvalue `1`. -/
def dualConstraint : Submodule ℂ (DualSpace (ZMod L × ZMod L)) :=
  LinearMap.ker (dualParity - 1)

theorem mem_dualConstraint_iff (x : DualSpace (ZMod L × ZMod L)) :
    x ∈ dualConstraint L ↔ ∀ μ, (dualBasis _).repr x μ ≠ 0 → ∏ p, μ p = 1 := by
  rw [dualConstraint, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have := apply_eq_smul_iff_of_diag (dualBasis _) dualParity _ dualParity_dualBasis x 1
  rw [one_smul] at this
  rw [this]
  refine forall₂_congr fun μ _ ↦ ?_
  rw [Int.cast_eq_one, Units.val_eq_one]

/-- **The twisted duality maps vanish on the dual configurations with `Π_p μ_p = -1`**: no
configuration of the links has these fluxes. -/
theorem torusDualityMap_dualBasis_eq_zero (s : ℤˣ × ℤˣ) {μ : ZMod L × ZMod L → ℤˣ}
    (hμ : ∏ p, μ p ≠ 1) : torusDualityMap s (dualBasis _ μ) = 0 := by
  refine (configBasis _ _).ext_elem fun q ↦ ?_
  have hne : μ ≠ Φ q.2 := by
    rintro rfl
    exact hμ (by simpa [fluxMap_torus] using prod_plaquetteSign q.2)
  rw [configBasis_repr_torusDualityMap, Module.Basis.repr_self, Finsupp.single_apply,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, map_zero, Finsupp.coe_zero,
    Pi.zero_apply]

/-- The four twisted duality maps together: `x ↦ Σ_s W_s (x s)`. -/
def torusDualitySum :
    (ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L)) →ₗ[ℂ]
      StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) :=
  ∑ s, torusDualityMap s ∘ₗ LinearMap.proj s

theorem torusDualitySum_apply (x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L)) :
    torusDualitySum x = ∑ s, torusDualityMap s (x s) := by
  simp only [torusDualitySum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

theorem configBasis_repr_torusDualitySum (x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L))
    (q : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) :
    (configBasis _ _).repr (torusDualitySum x) q =
      ∑ s, ((sectorSign s (winding q.2) : ℤ) : ℂ) * (dualBasis _).repr (x s) (Φ q.2) := by
  simp only [torusDualitySum_apply, map_sum, Finsupp.finsetSum_apply,
    configBasis_repr_torusDualityMap]

/-- **The four sectors are independent on the dual constraint**: a family of dual states with
`Π_p σ^z_p = 1` whose twisted duality images sum to zero vanishes. -/
theorem torusDualitySum_eq_zero {x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L)}
    (hx : ∀ s, x s ∈ dualConstraint L) (h0 : torusDualitySum x = 0) : x = 0 := by
  funext s
  refine (dualBasis _).ext_elem fun μ ↦ ?_
  rw [Pi.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hμ : ∏ p, μ p = 1
  · obtain ⟨g₀, hg₀⟩ := exists_plaquetteSign_eq μ hμ
    have hz : ∀ w, ∑ s', ((sectorSign s' w : ℤ) : ℂ) * (dualBasis _).repr (x s') μ = 0 :=
      fun w ↦ by
        let g := g₀ * windingConfig (winding g₀ * w)
        have hgf : Φ g = μ := funext fun v ↦ by
          rw [fluxMap_torus, plaquetteSign_mul, plaquetteSign_windingConfig, mul_one, hg₀]
        have hgw : winding g = w := by
          rw [winding_mul, winding_windingConfig, ← mul_assoc, Prod.ext_iff]
          exact ⟨by simp [Int.units_mul_self], by simp [Int.units_mul_self]⟩
        have := configBasis_repr_torusDualitySum x (fun _ ↦ (), g)
        rw [h0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
        simpa [hgf, hgw] using this.symm
    have h4 : (4 : ℂ) * (dualBasis _).repr (x s) μ = 0 := by
      calc (4 : ℂ) * (dualBasis _).repr (x s) μ =
          ∑ s', (if s = s' then 4 else 0) * (dualBasis _).repr (x s') μ := by
            simp
        _ = ∑ w, ((sectorSign s w : ℤ) : ℂ) *
            ∑ s', ((sectorSign s' w : ℤ) : ℂ) * (dualBasis _).repr (x s') μ := by
            simp_rw [← sum_sectorSign_mul, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by simp [hz]
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  · by_contra hne
    exact hμ ((mem_dualConstraint_iff _).mp (hx s) μ hne)

/-- **The twisted duality map of a sector is injective on the dual constraint**
`Π_p σ^z_p = 1`. -/
theorem torusDualityMap_injective (s : ℤˣ × ℤˣ) {x : DualSpace (ZMod L × ZMod L)}
    (hx : x ∈ dualConstraint L) (h0 : torusDualityMap s x = 0) : x = 0 := by
  have := torusDualitySum_eq_zero (x := Pi.single s x)
    (fun s' ↦ by
      by_cases h : s' = s
      · subst h
        simpa using hx
      · simp [h])
    (by
      rw [torusDualitySum_apply, Finset.sum_eq_single s (fun b _ hb ↦ by simp [hb]) (by simp)]
      simpa using h0)
  simpa using congrFun this s

/-- **The four sectors span the gauge-invariant subspace**: every gauge-invariant state is
`Σ_s W_s (x s)` for dual states `x s` with `Π_p σ^z_p = 1`. -/
theorem exists_torusDualitySum_eq {ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hψ : ψ ∈ (system (L := L)).physical) :
    ∃ x : ℤˣ × ℤˣ → DualSpace (ZMod L × ZMod L),
      (∀ s, x s ∈ dualConstraint L) ∧ torusDualitySum x = ψ := by
  classical
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff] at hψ
  let F : (ZMod L × ZMod L → ℤˣ) → ℤˣ × ℤˣ → ℂ := fun μ w ↦
    if h : ∃ g, Φ g = μ ∧ winding g = w then (configBasis _ _).repr ψ (fun _ ↦ (), h.choose)
    else 0
  have hF : ∀ q : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ),
      F (Φ q.2) (winding q.2) = (configBasis _ _).repr ψ q := fun q ↦ by
    have h : ∃ g, Φ g = Φ q.2 ∧ winding g = winding q.2 := ⟨q.2, rfl, rfl⟩
    obtain ⟨hf, hw⟩ := h.choose_spec
    obtain ⟨k, hk⟩ := exists_gaugeAct_of_plaquetteSign_eq h.choose q.2
      (fun v ↦ by rw [← fluxMap_torus, ← fluxMap_torus, hf]) hw
    calc F (Φ q.2) (winding q.2) = (configBasis _ _).repr ψ (fun _ ↦ (), h.choose) := by
          simp only [F, h, ↓reduceDIte]
      _ = (configBasis _ _).repr ψ
          (fun _ ↦ (), GroupElement.gaugeAct (Λ := squareTorus L) k h.choose) :=
          (hψ k (fun _ ↦ (), h.choose)).symm
      _ = (configBasis _ _).repr ψ q := by rw [← hk]
  refine ⟨fun s ↦ (dualBasis _).equivFun.symm fun μ ↦
    (1 / 4 : ℂ) * ∑ w, ((sectorSign s w : ℤ) : ℂ) * F μ w, fun s ↦ ?_, ?_⟩
  · rw [mem_dualConstraint_iff]
    intro μ hμ
    by_contra h1
    refine hμ ?_
    rw [← Module.Basis.coord_apply, Module.Basis.coord_equivFun_symm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
    have : ¬ ∃ g, Φ g = μ ∧ winding g = w := by
      rintro ⟨g, rfl, -⟩
      exact h1 (by simpa [fluxMap_torus] using prod_plaquetteSign g)
    simp only [F, this, ↓reduceDIte, mul_zero]
  · refine (configBasis _ _).ext_elem fun q ↦ ?_
    rw [configBasis_repr_torusDualitySum, ← hF q]
    simp only [← Module.Basis.coord_apply, Module.Basis.coord_equivFun_symm]
    have key : ∀ w, ∑ s, ((sectorSign s (winding q.2) : ℤ) : ℂ) * ((sectorSign s w : ℤ) : ℂ) =
        if winding q.2 = w then 4 else 0 := fun w ↦ by
      rw [← sum_sectorSign_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [sectorSign_comm s, sectorSign_comm s]
    calc ∑ s, ((sectorSign s (winding q.2) : ℤ) : ℂ) *
          ((1 / 4 : ℂ) * ∑ w, ((sectorSign s w : ℤ) : ℂ) * F (Φ q.2) w) =
        (1 / 4 : ℂ) * ∑ w, (∑ s, ((sectorSign s (winding q.2) : ℤ) : ℂ) *
          ((sectorSign s w : ℤ) : ℂ)) * F (Φ q.2) w := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = F (Φ q.2) (winding q.2) := by
          simp_rw [key, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          ring

/-- The twisted Ising Hamiltonians preserve the dual constraint `Π_p σ^z_p = 1`: a link bounds
two plaquettes, whose dual spins it flips together. -/
theorem twistedDualHamiltonian_mem_dualConstraint (s : ℤˣ × ℤˣ) (κ β : ℂ)
    {x : DualSpace (ZMod L × ZMod L)} (hx : x ∈ dualConstraint L) :
    twistedDualHamiltonian s κ β x ∈ dualConstraint L := by
  have h1 : Φ 1 = 1 := funext fun v ↦ by simp [fluxMap_torus, plaquetteSign]
  have hbond : ∀ e, ∏ p, bondSign (squareTorus L) (squareTorusPlaquettes L) e p = 1 := fun e ↦ by
    have := fluxMap_mul_mulSingle (squareTorus L) (squareTorusPlaquettes L) 1 e
    rw [one_mul, h1, one_mul] at this
    rw [← this]
    simpa only [fluxMap_torus] using prod_plaquetteSign (L := L) _
  have hZ : ∀ p, dualZ p x ∈ dualConstraint L := fun p ↦ by
    rw [mem_dualConstraint_iff] at hx ⊢
    intro μ hμ
    rw [(dualBasis _).repr_apply_eq_mul_of_apply_eq_smul (dualZ p) (fun μ ↦ ((μ p : ℤ) : ℂ))
      (dualZ_dualBasis p) x μ] at hμ
    exact hx μ (right_ne_zero_of_mul hμ)
  have hB : ∀ e, dualBond (squareTorus L) (squareTorusPlaquettes L) e x ∈ dualConstraint L := by
    intro e
    rw [mem_dualConstraint_iff] at hx ⊢
    intro μ hμ
    let τ : (ZMod L × ZMod L → ℤˣ) ≃ (ZMod L × ZMod L → ℤˣ) :=
      Equiv.mulRight (bondSign (squareTorus L) (squareTorusPlaquettes L) e)
    have h2 := (dualBasis _).repr_apply_eq_of_apply_eq_basis
      (dualBond (squareTorus L) (squareTorusPlaquettes L) e) τ (dualBond_dualBasis _ _ e) x
      (τ.symm μ)
    rw [Equiv.apply_symm_apply] at h2
    rw [h2] at hμ
    have := hx _ hμ
    change ∏ p, (μ * (bondSign (squareTorus L) (squareTorusPlaquettes L) e)⁻¹) p = 1 at this
    rwa [bondSign_inv, Pi.mul_def, prod_mul_distrib, hbond, mul_one] at this
  simp only [twistedDualHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, Module.End.one_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ ↦
    Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (hB e))))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ hZ p))

/-- **Wegner duality on the torus, spectrum**: the gauge-invariant eigenvalues of
`κ Σ_e (1 - X_e) - β Σ_p W_p` on the torus are exactly the eigenvalues of the four twisted Ising
Hamiltonians on the dual states with `Π_p σ^z_p = 1`. -/
theorem torus_exists_physical_eigenvector_iff (κ β μ : ℂ) :
    (∃ ψ ∈ (system (L := L)).physical, ψ ≠ 0 ∧
        (couplings (L := L) κ β).interaction.hamiltonian ψ = μ • ψ) ↔
      ∃ s, ∃ x ∈ dualConstraint L, x ≠ 0 ∧ twistedDualHamiltonian s κ β x = μ • x := by
  have hH := fun s x ↦ LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s κ β) x
  simp only [LinearMap.comp_apply] at hH
  constructor
  · rintro ⟨ψ, hψ, hne, hev⟩
    obtain ⟨x, hx, rfl⟩ := exists_torusDualitySum_eq hψ
    have hsum : torusDualitySum (fun s ↦ twistedDualHamiltonian s κ β (x s) - μ • x s) = 0 := by
      simp only [torusDualitySum_apply, map_sum, map_sub, map_smul, ← hH] at hev ⊢
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hev, sub_self]
    have hzero := torusDualitySum_eq_zero (fun s ↦ Submodule.sub_mem _
      (twistedDualHamiltonian_mem_dualConstraint s κ β (hx s))
      (Submodule.smul_mem _ μ (hx s))) hsum
    obtain ⟨s, hs⟩ : ∃ s, x s ≠ 0 := by
      by_contra! h
      exact hne (by rw [show x = 0 from funext h, map_zero])
    exact ⟨s, x s, hx s, hs, sub_eq_zero.mp (congrFun hzero s)⟩
  · rintro ⟨s, x, hx, hne, hev⟩
    exact ⟨torusDualityMap s x, torusDualityMap_mem_physical s x,
      fun h ↦ hne (torusDualityMap_injective s hx h), by rw [hH, hev, map_smul]⟩

variable (L) in
/-- **Wegner duality on the torus as a linear equivalence**: four copies of the dual states with
`Π_p σ^z_p = 1`, one for each sector, are the gauge-invariant subspace of the `ℤ₂` gauge theory
on the torus. -/
def torusDualityEquiv : (ℤˣ × ℤˣ → dualConstraint L) ≃ₗ[ℂ] (system (L := L)).physical :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _
      (torusDualitySum ∘ₗ LinearMap.pi fun s ↦ (dualConstraint L).subtype ∘ₗ LinearMap.proj s)
      fun x ↦ by
        rw [LinearMap.comp_apply, torusDualitySum_apply]
        exact Submodule.sum_mem _ fun s _ ↦ torusDualityMap_mem_physical s _)
    ⟨fun x y hxy ↦ by
      have h : torusDualitySum (fun s ↦ (x s : DualSpace (ZMod L × ZMod L))) =
          torusDualitySum (fun s ↦ (y s : DualSpace (ZMod L × ZMod L))) :=
        congrArg Subtype.val hxy
      have := torusDualitySum_eq_zero
        (x := (fun s ↦ (x s : DualSpace (ZMod L × ZMod L))) - fun s ↦ (y s : DualSpace _))
        (fun s ↦ Submodule.sub_mem (dualConstraint L) (x s).2 (y s).2)
        (by rw [map_sub, h, sub_self])
      funext s
      exact Subtype.ext (sub_eq_zero.mp (congrFun this s)),
    fun ψ ↦ by
      obtain ⟨x, hx, hψ⟩ := exists_torusDualitySum_eq ψ.2
      exact ⟨fun s ↦ ⟨x s, hx s⟩, Subtype.ext hψ⟩⟩

end TwistedDuality

end Z2

end LGT

end
