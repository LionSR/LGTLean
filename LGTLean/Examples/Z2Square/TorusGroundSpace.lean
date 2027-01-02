/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality
import LGTLean.Gauge.Lattices.SquareTorusWindings

/-!
# The four-fold ground-space degeneracy of the toric code on the torus

The pure `ℤ₂` gauge theory on the `L × L` square torus at `κ = 0`, with Hamiltonian
`-β Σ_p W_p`. For `β ≠ 0` the gauge-invariant states of energy `-β L²`, which is the ground energy
for `β > 0`, are those fixed by every plaquette operator (`LGT.Z2.toricCode_ground_iff`). They form
a space of dimension four for every `L ≥ 1`.

The proof is the first homology of the torus with `ℤ₂` coefficients, made concrete. A
configuration of signs on the links is flat when every plaquette holonomy is `1`. Its windings
are the holonomies along the row `y = 0` and along the column `x = 0`, the two non-contractible
cycles; they are invariant under gauge transformations. A flat configuration with trivial
windings is a pure gauge: the gauge transformation is the holonomy along the path from the
origin up the column `x = 0` and then along a row, which closes up around the torus because the
flatness carries the trivial winding of the row `y = 0` to every row
(`LGT.Z2.torus_exists_eq_mul_of_flat`). Consequently every flat
configuration is gauge equivalent to exactly one of the four configurations
`LGT.Z2.windingConfig w`, which carry the sign `w.1` on the horizontal links of the column
`x = 0` and the sign `w.2` on the vertical links of the row `y = 0`. A gauge-invariant ground
state has its wave function supported on flat configurations and constant on gauge orbits, so it
is determined by its four values on these representatives: the ground space is linearly
equivalent to the functions on `ℤ₂ × ℤ₂`, with basis the four states
`Σ_{g flat, winding g = w} |g⟩`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
593–601), and lines 603–605: for a finite group the ground state of the magnetic Hamiltonian in
the gauge-invariant sector is that of Kitaev's quantum double model; Haegeman, Van Acoleyen,
Schuch, Cirac and Verstraete, arXiv:1407.1025, file `gauge_manualbib.tex`, lines 259–270 (the
toric-code ground state `Ψ_TC` of the `ℤ₂` theory at zero coupling) and line 1273 (the ground
space of a `G`-injective parent Hamiltonian on the torus has a degeneracy given by the quantum
double, at the virtual level). The four-fold degeneracy of the gauge-invariant ground space on
the torus is not stated in these sources. The classical reference is A. Yu. Kitaev,
*Fault-tolerant quantum computation by anyons*, Ann. Phys. 303 (2003) 2, Section 3. Here the
degeneracy is proved, not cited.

The setting is the sources' toric-code example, the group `ℤ₂` on the `L × L` square torus. The
quantum double of a general finite group is treated in
`LGTLean/Models/PureGauge/QuantumDoubleTorus.lean` on the torus and in
`LGTLean/Models/PureGauge/QuantumDoubleSurface.lean` on surfaces of every genus. See
`docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.toricCodeGroundSpace` — the gauge-invariant states fixed by every plaquette.
* `LGT.Z2.toricCodeGroundEquiv`, `LGT.Z2.toricCodeGroundBasis` — the ground space as the
  functions on `ℤ₂ × ℤ₂`, and its basis of four states.

## Main results

* `LGT.Z2.winding_gaugeAct` — the windings are gauge invariant.
* `LGT.Z2.exists_gaugeAct_of_flat` — a flat configuration with trivial windings is a pure gauge.
* `LGT.Z2.existsUnique_gaugeAct_windingConfig` — every flat configuration is gauge equivalent to
  exactly one of the four configurations `windingConfig w`.
* `LGT.Z2.mem_toricCodeGroundSpace_iff` — the ground states are the wave functions supported on
  flat configurations and constant on gauge orbits.
* `LGT.Z2.finrank_toricCodeGroundSpace`, `LGT.Z2.finrank_physical_inf_eigenspace` — the
  gauge-invariant eigenspace of `-β Σ_p W_p` for `-β L²` has dimension four, `β ≠ 0`.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

/-! ### The square torus -/

variable {L : ℕ}

/-- The flux map of the torus is the family of plaquette holonomies `plaquetteSign`. -/
theorem fluxMap_torus (g : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) :
    fluxMap (squareTorus L) (squareTorusPlaquettes L) g v = plaquetteSign g v := by
  simp only [fluxMap, holonomy_squarePlaquette, Int.units_inv_eq_self, plaquetteSign]

/-- The plaquette holonomies are multiplicative in the configuration. -/
theorem plaquetteSign_mul (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) :
    plaquetteSign (g * g') v = plaquetteSign g v * plaquetteSign g' v := by
  rw [← fluxMap_torus, ← fluxMap_torus, ← fluxMap_torus, fluxMap_mul, Pi.mul_apply]

/-- A gauge transformation does not change the plaquette holonomies. -/
theorem plaquetteSign_gaugeAct (k : ZMod L × ZMod L → ℤˣ) (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (v : ZMod L × ZMod L) :
    plaquetteSign (GroupElement.gaugeAct (Λ := squareTorus L) k g) v = plaquetteSign g v := by
  rw [← fluxMap_torus, ← fluxMap_torus, fluxMap_gaugeAct]

variable [NeZero L]

/-- The windings of a pure gauge are trivial: the gauge transformation cancels around each
cycle. -/
theorem winding_gaugeAct_one (k : ZMod L × ZMod L → ℤˣ) :
    winding (GroupElement.gaugeAct (Λ := squareTorus L) k 1) = 1 := by
  have h1 : ∏ x : ZMod L, k (x + 1, 0) = ∏ x, k (x, 0) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have h2 : ∏ y : ZMod L, k (0, y + 1) = ∏ y, k (0, y) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  simp only [winding, GroupElement.gaugeAct, Pi.one_apply, mul_one, Int.units_inv_eq_self,
    prod_mul_distrib, h1, h2, Int.units_mul_self, Prod.mk_eq_one, and_self]

/-- **The windings are gauge invariant.** -/
theorem winding_gaugeAct (k : ZMod L × ZMod L → ℤˣ) (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    winding (GroupElement.gaugeAct (Λ := squareTorus L) k g) = winding g := by
  rw [gaugeAct_eq_mul, winding_mul, winding_gaugeAct_one, one_mul]

/-- The configurations `windingConfig w` are flat. -/
omit [NeZero L] in
theorem plaquetteSign_windingConfig (w : ℤˣ × ℤˣ) (v : ZMod L × ZMod L) :
    plaquetteSign (windingConfig w) v = 1 := by
  obtain ⟨a, b⟩ := w
  simp only [plaquetteSign, windingConfig]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    split_ifs <;> decide

section PureGauge

variable (h : (ZMod L × ZMod L) × Bool → ℤˣ)

/-- In a flat configuration every row has the same holonomy. -/
theorem prod_row_eq (hflat : ∀ v, plaquetteSign h v = 1) (y : ZMod L) :
    ∏ x : ZMod L, h ((x, y), false) = ∏ x : ZMod L, h ((x, 0), false) :=
  torus_prod_row_eq_of_flat (fun u ↦ h (u, false)) (fun u ↦ h (u, true))
    (fun x y ↦ hflat (x, y)) y 0

/-- In a flat configuration every column has the same holonomy. -/
theorem prod_column_eq (hflat : ∀ v, plaquetteSign h v = 1) (x : ZMod L) :
    ∏ y : ZMod L, h ((x, y), true) = ∏ y : ZMod L, h ((0, y), true) :=
  torus_prod_column_eq_of_flat (fun u ↦ h (u, false)) (fun u ↦ h (u, true))
    (fun x y ↦ hflat (x, y)) x 0

/-- **A flat configuration with trivial windings is a pure gauge** on the torus: the gauge
transformation is the holonomy along the path from the origin up the column `x = 0` and then
along a row (`LGT.Z2.torus_exists_eq_mul_of_flat`). -/
theorem exists_gaugeAct_of_flat (hflat : ∀ v, plaquetteSign h v = 1) (hw : winding h = 1) :
    ∃ k, h = GroupElement.gaugeAct (Λ := squareTorus L) k 1 := by
  obtain ⟨K, hK⟩ := torus_exists_eq_mul_of_flat (fun u ↦ h (u, false)) (fun u ↦ h (u, true))
    (fun x y ↦ hflat (x, y)) (fun y ↦ (prod_row_eq h hflat y).trans (congrArg Prod.fst hw))
    (congrArg Prod.snd hw)
  refine ⟨K, funext fun ⟨⟨x, y⟩, d⟩ ↦ ?_⟩
  cases d
  · change h ((x, y), false) = K (x, y) * 1 * (K (x + 1, y))⁻¹
    rw [mul_one, Int.units_inv_eq_self]
    exact (hK x y).1
  · change h ((x, y), true) = K (x, y) * 1 * (K (x, y + 1))⁻¹
    rw [mul_one, Int.units_inv_eq_self]
    exact (hK x y).2

end PureGauge

/-- **Every flat configuration is gauge equivalent to the configuration with the same
windings.** -/
theorem exists_gaugeAct_windingConfig (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (hflat : ∀ v, plaquetteSign g v = 1) :
    ∃ k, g = GroupElement.gaugeAct (Λ := squareTorus L) k (windingConfig (winding g)) := by
  obtain ⟨k, hk⟩ := exists_gaugeAct_of_flat (g * windingConfig (winding g))
    (fun v ↦ by rw [plaquetteSign_mul, hflat, plaquetteSign_windingConfig, one_mul])
    (by rw [winding_mul, winding_windingConfig, Prod.ext_iff]
        exact ⟨Int.units_mul_self _, Int.units_mul_self _⟩)
  refine ⟨k, ?_⟩
  rw [gaugeAct_eq_mul, ← hk, mul_assoc, windingConfig_mul_self, mul_one]

/-- **The gauge orbits of flat configurations on the torus**: every flat configuration is gauge
equivalent to exactly one of the four configurations `windingConfig w`, the one with its
windings. This is `H₁(T², ℤ₂) = ℤ₂ × ℤ₂`. -/
theorem existsUnique_gaugeAct_windingConfig (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (hflat : ∀ v, plaquetteSign g v = 1) :
    ∃! w : ℤˣ × ℤˣ, ∃ k, g = GroupElement.gaugeAct (Λ := squareTorus L) k (windingConfig w) :=
  ⟨winding g, exists_gaugeAct_windingConfig g hflat, fun w ⟨k, hk⟩ ↦ by
    rw [hk, winding_gaugeAct, winding_windingConfig]⟩

variable (L) in
/-- **The gauge-invariant ground space of the toric-code limit**: the gauge-invariant states
fixed by every plaquette operator, `A_v = B_p = 1`. By `LGT.Z2.toricCodeGroundSpace_eq` these
are the gauge-invariant states of energy `-β L²` of `-β Σ_p W_p` for `β ≠ 0`. -/
def toricCodeGroundSpace :
    Submodule ℂ (StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (system (L := L)).physical ⊓
    ⨅ v, LinearMap.ker ((system (L := L)).wilsonLoop (squarePlaquette v) - 1)

/-- A state is in the gauge-invariant ground space if and only if it is gauge invariant and fixed
by every plaquette operator. -/
theorem mem_toricCodeGroundSpace_iff'
    (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    ψ ∈ toricCodeGroundSpace L ↔ ψ ∈ (system (L := L)).physical ∧
      ∀ v, (system (L := L)).wilsonLoop (squarePlaquette v) ψ = ψ := by
  simp only [toricCodeGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

/-- **The ground space of the toric-code limit is the gauge-invariant eigenspace of the ground
energy** `-β L²` of `-β Σ_p W_p`, for `β ≠ 0`; it is the lowest energy if `β > 0`. Source:
arXiv:1409.3085v2, lines 601–603. -/
theorem toricCodeGroundSpace_eq {β : ℂ} (hβ : β ≠ 0) :
    toricCodeGroundSpace L = (system (L := L)).physical ⊓
      Module.End.eigenspace (couplings (L := L) 0 β).interaction.hamiltonian
        (-β * (L ^ 2 : ℕ)) := by
  ext ψ
  rw [mem_toricCodeGroundSpace_iff', Submodule.mem_inf, Module.End.mem_eigenspace_iff,
    toricCode_ground_iff hβ]

/-- **The coefficients of the ground states**: a state lies in the gauge-invariant ground space
exactly when its wave function vanishes off the flat configurations and is constant on gauge
orbits. -/
theorem mem_toricCodeGroundSpace_iff
    (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    ψ ∈ toricCodeGroundSpace L ↔
      (∀ p, (configBasis _ _).repr ψ p ≠ 0 → ∀ v, plaquetteSign p.2 v = 1) ∧
        ∀ (k : ZMod L × ZMod L → ℤˣ) p, (configBasis _ _).repr ψ
            (p.1, GroupElement.gaugeAct (Λ := squareTorus L) k p.2) =
          (configBasis _ _).repr ψ p := by
  rw [mem_toricCodeGroundSpace_iff', GaugeSystem.mem_physical_iff,
    GroupElement.gauge_invariant_iff, and_comm]
  refine and_congr_left' ?_
  have hW : ∀ v, (system (L := L)).wilsonLoop (squarePlaquette v) ψ = ψ ↔
      ∀ p, (configBasis _ _).repr ψ p ≠ 0 → plaquetteSign p.2 v = 1 := fun v ↦ by
    have := apply_eq_smul_iff_of_diag (configBasis _ _)
      ((system (L := L)).wilsonLoop (squarePlaquette v)) _ (fun p ↦ by
        rw [tensorBasisBasis_apply]; exact plaquette_tensorBasis v p.1 p.2) ψ 1
    rw [one_smul] at this
    rw [this]
    refine forall₂_congr fun p _ ↦ ?_
    change ((plaquetteSign p.2 v : ℤ) : ℂ) = 1 ↔ _
    rw [Int.cast_eq_one, Units.val_eq_one]
  simp_rw [hW]
  exact forall_comm.trans (forall_congr' fun p ↦ forall_comm)

/-- The coefficients `Σ_{g flat} f(winding g) |g⟩` of the ground state attached to a function
`f` on the windings. -/
def groundCoeff (f : ℤˣ × ℤˣ → ℂ)
    (p : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) : ℂ :=
  if ∀ v, plaquetteSign p.2 v = 1 then f (winding p.2) else 0

theorem configBasis_repr_equivFun_symm (c : (ZMod L × ZMod L → Unit) ×
    ((ZMod L × ZMod L) × Bool → ℤˣ) → ℂ) (p : (ZMod L × ZMod L → Unit) ×
    ((ZMod L × ZMod L) × Bool → ℤˣ)) :
    (configBasis _ _).repr ((configBasis _ _).equivFun.symm c) p = c p := by
  rw [← Module.Basis.coord_apply, Module.Basis.coord_equivFun_symm]

/-- For every function `f` of the windings, the state `Σ_{g flat} f(winding g) |g⟩` is in the
gauge-invariant ground space. -/
theorem equivFun_symm_groundCoeff_mem (f : ℤˣ × ℤˣ → ℂ) :
    (configBasis _ _).equivFun.symm (groundCoeff (L := L) f) ∈ toricCodeGroundSpace L := by
  rw [mem_toricCodeGroundSpace_iff]
  simp only [configBasis_repr_equivFun_symm]
  refine ⟨fun p hp ↦ ?_, fun k p ↦ ?_⟩
  · by_contra h
    exact hp (ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
  · simp only [groundCoeff, plaquetteSign_gaugeAct, winding_gaugeAct]

variable (L) in
/-- **The gauge-invariant ground space of the toric code is the space of functions on
`ℤ₂ × ℤ₂`**: a ground state is determined by its coefficients on the four configurations
`windingConfig w`. -/
def toricCodeGroundEquiv : toricCodeGroundSpace L ≃ₗ[ℂ] (ℤˣ × ℤˣ → ℂ) where
  toFun ψ w := (configBasis (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)).repr ψ
    (fun _ ↦ (), windingConfig w)
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp
  invFun f := ⟨(configBasis _ _).equivFun.symm (groundCoeff f), equivFun_symm_groundCoeff_mem f⟩
  left_inv ψ := by
    obtain ⟨hflat, hgauge⟩ := (mem_toricCodeGroundSpace_iff ψ.val).mp ψ.property
    refine Subtype.ext ((configBasis _ _).ext_elem fun p ↦ ?_)
    simp only [configBasis_repr_equivFun_symm, groundCoeff]
    split_ifs with h
    · obtain ⟨k, hk⟩ := exists_gaugeAct_windingConfig p.2 h
      obtain ⟨m, g⟩ := p
      obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
      dsimp only at hk ⊢
      exact (hgauge k (fun _ ↦ (), windingConfig (winding g))).symm.trans (by rw [← hk])
    · by_contra hne
      exact h (hflat p (Ne.symm hne))
  right_inv f := by
    funext w
    change (configBasis _ _).repr ((configBasis _ _).equivFun.symm (groundCoeff f)) _ = _
    simp only [configBasis_repr_equivFun_symm, groundCoeff, plaquetteSign_windingConfig,
      implies_true, ite_true, winding_windingConfig]

/-- **The gauge-invariant ground space of the toric code on the `L × L` torus has dimension
four**, for every `L ≥ 1`. Source: the topological degeneracy of Kitaev, Ann. Phys. 303 (2003)
2, Section 3; for the gauge theory, arXiv:1409.3085v2, lines 603–605. -/
theorem finrank_toricCodeGroundSpace : Module.finrank ℂ (toricCodeGroundSpace L) = 4 := by
  rw [(toricCodeGroundEquiv L).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_units_int]

/-- **The four-fold degeneracy of the toric code on the torus**: for `β ≠ 0` the gauge-invariant
eigenspace of `-β Σ_p W_p` at the energy `-β L²`, the lowest one if `β > 0`, has dimension four. -/
theorem finrank_physical_inf_eigenspace {β : ℂ} (hβ : β ≠ 0) :
    Module.finrank ℂ ↥((system (L := L)).physical ⊓
      Module.End.eigenspace (couplings (L := L) 0 β).interaction.hamiltonian
        (-β * (L ^ 2 : ℕ))) = 4 := by
  rw [← toricCodeGroundSpace_eq hβ, finrank_toricCodeGroundSpace]

variable (L) in
/-- **The basis of four ground states**: the state of winding `w` is `Σ_{g flat, winding g = w}
|g⟩`. -/
def toricCodeGroundBasis : Module.Basis (ℤˣ × ℤˣ) ℂ (toricCodeGroundSpace L) :=
  (Pi.basisFun ℂ (ℤˣ × ℤˣ)).map (toricCodeGroundEquiv L).symm

/-- The coefficients of the basis state of winding `w`: one at the flat configurations with
winding `w` and zero otherwise. -/
theorem configBasis_repr_toricCodeGroundBasis (w : ℤˣ × ℤˣ)
    (p : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)) :
    (configBasis _ _).repr (toricCodeGroundBasis L w : StateSpace (ZMod L × ZMod L)
        ((ZMod L × ZMod L) × Bool)) p =
      if (∀ v, plaquetteSign p.2 v = 1) ∧ winding p.2 = w then 1 else 0 := by
  rw [toricCodeGroundBasis, Module.Basis.map_apply]
  change (configBasis _ _).repr ((configBasis _ _).equivFun.symm
    (groundCoeff (Pi.basisFun ℂ (ℤˣ × ℤˣ) w))) p = _
  rw [configBasis_repr_equivFun_symm, groundCoeff, Pi.basisFun_apply]
  by_cases h : ∀ v, plaquetteSign p.2 v = 1
  · simp only [h, implies_true, ite_true, true_and, Pi.single_apply]
  · simp only [h, ite_false, false_and]

end Z2

end LGT

end
