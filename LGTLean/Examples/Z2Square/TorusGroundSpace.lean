/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality

/-!
# The four-fold ground-space degeneracy of the toric code on the torus

The pure `ℤ₂` gauge theory on the `L × L` square torus at `κ = 0`, with Hamiltonian
`-β Σ_p W_p`. Its gauge-invariant ground space for `β ≠ 0` consists of the gauge-invariant states
fixed by every plaquette operator (`LGT.Z2.toricCode_ground_iff`), and has dimension four for
every `L ≥ 1`.

The proof is the first homology of the torus with `ℤ₂` coefficients, made concrete. A
configuration of signs on the links is flat when every plaquette holonomy is `1`. Its windings
are the holonomies along the row `y = 0` and along the column `x = 0`, the two non-contractible
cycles; they are invariant under gauge transformations. A flat configuration with trivial
windings is a pure gauge: the gauge transformation is the holonomy along the path from the
origin up the column `x = 0` and then along a row, which closes up around the torus because the
flatness carries the trivial winding of the row `y = 0` to every row. This integration is
stated once for a rectangular torus `ZMod w × ZMod h` (`LGT.Z2.torus_exists_eq_mul_of_flat`); it
mentions no gauge theory, and also serves the checkerboard torus of
`LGTLean/Examples/PEPS/ToricCodeTorusDimension.lean`. Consequently every flat
configuration is gauge equivalent to exactly one of the four configurations
`LGT.Z2.windingConfig w`, which carry the sign `w.1` on the horizontal links of the column
`x = 0` and the sign `w.2` on the vertical links of the row `y = 0`. A gauge-invariant ground
state has its wave function supported on flat configurations and constant on gauge orbits, so it
is determined by its four values on these representatives: the ground space is linearly
equivalent to the functions on `ℤ₂ × ℤ₂`, with basis the four states
`Σ_{g flat, winding g = w} |g⟩`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
588–601), and lines 603–605: for a finite group the ground state of the magnetic Hamiltonian in
the gauge-invariant sector is that of Kitaev's quantum double model; Haegeman, Van Acoleyen,
Schuch, Cirac and Verstraete, arXiv:1407.1025, file `gauge_manualbib.tex`, lines 259–270 (the
toric-code ground state `Ψ_TC` of the `ℤ₂` theory at zero coupling) and line 1273 (the ground
space of a `G`-injective parent Hamiltonian on the torus has a degeneracy given by the quantum
double, at the virtual level). The four-fold degeneracy of the gauge-invariant ground space on
the torus is not stated in these sources. The classical reference is A. Yu. Kitaev,
*Fault-tolerant quantum computation by anyons*, Ann. Phys. 303 (2003) 2, Section 3. Here the
degeneracy is proved, not cited.

**Scope restriction (torus, `ℤ₂`):** the degeneracy is proved for the group `ℤ₂` on the
`L × L` square torus, the setting of the sources' toric-code example; surfaces of higher genus
are not treated. The quantum double of a general finite group on the torus is
`LGTLean/Models/PureGauge/QuantumDoubleTorus.lean`. See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.cyclicPrefixProd` — the product of the values of a function on `ZMod n` before `x`.
* `LGT.Z2.winding` — the holonomies around the two non-contractible cycles.
* `LGT.Z2.windingConfig` — the flat configuration with prescribed windings.
* `LGT.Z2.toricCodeGroundSpace` — the gauge-invariant states fixed by every plaquette.
* `LGT.Z2.toricCodeGroundEquiv`, `LGT.Z2.toricCodeGroundBasis` — the ground space as the
  functions on `ℤ₂ × ℤ₂`, and its basis of four states.

## Main results

* `LGT.Z2.torus_exists_eq_mul_of_flat` — a flat connection with trivial row and column holonomies
  on a rectangular torus is a coboundary.
* `LGT.Z2.winding_gaugeAct` — the windings are gauge invariant.
* `LGT.Z2.exists_gaugeAct_of_flat` — a flat configuration with trivial windings is a pure gauge.
* `LGT.Z2.existsUnique_gaugeAct_windingConfig` — every flat configuration is gauge equivalent to
  exactly one of the four configurations `windingConfig w`.
* `LGT.Z2.mem_toricCodeGroundSpace_iff` — the ground states are the wave functions supported on
  flat configurations and constant on gauge orbits.
* `LGT.Z2.finrank_toricCodeGroundSpace`, `LGT.Z2.finrank_physical_inf_eigenspace` — the
  gauge-invariant ground space of `-β Σ_p W_p` on the torus has dimension four.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

/-! ### Integration on a rectangular torus -/

section Integration

variable {n : ℕ}

/-- A function on `ZMod n` that does not change under `x ↦ x + 1` is constant. -/
theorem apply_eq_apply_zero_of_add_one [NeZero n] {α : Type*} (f : ZMod n → α)
    (hf : ∀ x, f (x + 1) = f x) (x : ZMod n) : f x = f 0 := by
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = a
  induction a with
  | zero => rw [Nat.cast_zero]
  | succ a ih => rw [Nat.cast_succ, hf, ih]

/-- The product `f 0 * f 1 * ⋯ * f (x - 1)` of the values of `f` before `x`, with `x` read as
an integer between `0` and `n - 1`. -/
def cyclicPrefixProd {M : Type*} [CommMonoid M] (f : ZMod n → M) (x : ZMod n) : M :=
  ∏ s ∈ range x.val, f s

variable {M : Type*} [CommMonoid M] (f : ZMod n → M)

theorem cyclicPrefixProd_zero : cyclicPrefixProd f 0 = 1 := by
  simp [cyclicPrefixProd]

variable [NeZero n]

/-- The product of `f` over `n` consecutive residues starting at `a` is the product over all of
`ZMod n`. -/
theorem prod_range_natCast_add (a : ℕ) :
    ∏ s ∈ range n, f ((a + s : ℕ) : ZMod n) = ∏ x, f x := by
  rw [← Fin.prod_univ_eq_prod_range (fun s ↦ f ((a + s : ℕ) : ZMod n))]
  refine Fintype.prod_bijective (fun s : Fin n ↦ ((a + s : ℕ) : ZMod n))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s t hst ↦ ?_, by simp⟩) _ _
    fun _ ↦ rfl
  have : ((s : ℕ) : ZMod n) = (t : ℕ) := by
    push_cast at hst
    exact add_left_cancel hst
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt s.2, Nat.mod_eq_of_lt t.2] at this
  exact Fin.ext this

/-- When the product of all values of `f` is `1`, the prefix product at the residue of `a` is
the product of the first `a` values. -/
theorem cyclicPrefixProd_natCast (hf : ∏ s, f s = 1) (a : ℕ) :
    cyclicPrefixProd f a = ∏ s ∈ range a, f s := by
  have hq : ∀ b q : ℕ, ∏ s ∈ range (b + n * q), f s = ∏ s ∈ range b, f s := fun b q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, prod_range_add, prod_range_natCast_add, hf, mul_one, ih]
  rw [cyclicPrefixProd, ZMod.val_natCast, ← hq (a % n) (a / n), Nat.mod_add_div]

theorem cyclicPrefixProd_add_one (hf : ∏ s, f s = 1) (x : ZMod n) :
    cyclicPrefixProd f (x + 1) = cyclicPrefixProd f x * f x := by
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_succ, cyclicPrefixProd_natCast f hf,
    cyclicPrefixProd_natCast f hf, prod_range_succ]

end Integration

section RectangleTorus

variable {w h : ℕ} [NeZero w] [NeZero h]

private theorem units_eq_of_mul_mul_mul_eq_one : ∀ p q r : ℤˣ, p * q * r * q = 1 → r = p := by
  decide

private theorem units_eq_of_mul_mul_mul_eq_one' : ∀ p q r : ℤˣ, p * q * p * r = 1 → q = r := by
  decide

private theorem units_eq_prefix : ∀ c r f : ℤˣ, f = c * r * (c * (r * f)) := by
  decide

private theorem units_eq_base : ∀ c b : ℤˣ, b = c * 1 * (c * b * 1) := by
  decide

private theorem units_eq_step : ∀ A B A' c r c' r' : ℤˣ, A * B * A' * (c * r * (c' * r')) = 1 →
    B = c * (r * A) * (c' * (r' * A')) := by
  decide

/-- **A flat connection with trivial windings on a rectangular torus is a pure gauge.** Let
`a (x, y)` be a sign on the horizontal link from `(x, y)` to `(x + 1, y)` and `b (x, y)` one on
the vertical link from `(x, y)` to `(x, y + 1)` of the `w × h` torus. If the holonomy of every
plaquette is `1`, every row has holonomy `1` and the column `x = 0` has holonomy `1`, then
`a` and `b` are the coboundary of a function `K` on the vertices: `K` is the holonomy along
the path up the column `x = 0` and then along a row. On the `L × L` torus this gives
`LGT.Z2.exists_gaugeAct_of_flat`, and on the checkerboard torus
`LGT.Z2.exists_gaugeAct_one_of_checkerboardSeam_eq_one`. -/
theorem torus_exists_eq_mul_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1)
    (hrow : ∀ y, ∏ x, a (x, y) = 1) (hcol : ∏ y, b (0, y) = 1) :
    ∃ K : ZMod w × ZMod h → ℤˣ, ∀ x y,
      a (x, y) = K (x, y) * K (x + 1, y) ∧ b (x, y) = K (x, y) * K (x, y + 1) := by
  refine ⟨fun v ↦
    cyclicPrefixProd (fun t ↦ b (0, t)) v.2 * cyclicPrefixProd (fun s ↦ a (s, v.2)) v.1,
    fun x y ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [cyclicPrefixProd_add_one _ (hrow y)]
    exact units_eq_prefix _ _ _
  · dsimp only
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = m
    induction m with
    | zero =>
      rw [Nat.cast_zero, cyclicPrefixProd_zero, cyclicPrefixProd_zero,
        cyclicPrefixProd_add_one _ hcol]
      exact units_eq_base _ _
    | succ m ih =>
      rw [Nat.cast_succ, cyclicPrefixProd_add_one _ (hrow y),
        cyclicPrefixProd_add_one _ (hrow (y + 1))]
      exact units_eq_step _ _ _ _ _ _ _ (ih ▸ hflat _ _)

/-- In a flat connection every row has the same holonomy. -/
theorem torus_prod_row_eq_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1) (y y' : ZMod h) :
    ∏ x, a (x, y) = ∏ x, a (x, y') := by
  have hstep : ∀ y, ∏ x, a (x, y + 1) = ∏ x, a (x, y) := fun y ↦ by
    have h1 : ∏ x, (a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y)) = 1 :=
      prod_eq_one fun x _ ↦ hflat x y
    have h2 : ∏ x, b (x + 1, y) = ∏ x, b (x, y) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    simp only [prod_mul_distrib, h2] at h1
    exact units_eq_of_mul_mul_mul_eq_one _ _ _ h1
  rw [apply_eq_apply_zero_of_add_one (fun y ↦ ∏ x, a (x, y)) hstep y,
    apply_eq_apply_zero_of_add_one (fun y ↦ ∏ x, a (x, y)) hstep y']

/-- In a flat connection every column has the same holonomy. -/
theorem torus_prod_column_eq_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1) (x x' : ZMod w) :
    ∏ y, b (x, y) = ∏ y, b (x', y) := by
  have hstep : ∀ x, ∏ y, b (x + 1, y) = ∏ y, b (x, y) := fun x ↦ by
    have h1 : ∏ y, (a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y)) = 1 :=
      prod_eq_one fun y _ ↦ hflat x y
    have h2 : ∏ y, a (x, y + 1) = ∏ y, a (x, y) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    simp only [prod_mul_distrib, h2] at h1
    exact units_eq_of_mul_mul_mul_eq_one' _ _ _ h1
  rw [apply_eq_apply_zero_of_add_one (fun x ↦ ∏ y, b (x, y)) hstep x,
    apply_eq_apply_zero_of_add_one (fun x ↦ ∏ y, b (x, y)) hstep x']

end RectangleTorus

/-! ### The square torus -/

variable {L : ℕ}

/-- The flux map of the torus is the family of plaquette holonomies `plaquetteSign`. -/
theorem fluxMap_torus (g : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) :
    fluxMap (squareTorus L) (squareTorusPlaquettes L) g v = plaquetteSign g v := by
  simp only [fluxMap, holonomy_squarePlaquette, Int.units_inv_eq_self, plaquetteSign]

theorem plaquetteSign_mul (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) :
    plaquetteSign (g * g') v = plaquetteSign g v * plaquetteSign g' v := by
  rw [← fluxMap_torus, ← fluxMap_torus, ← fluxMap_torus, fluxMap_mul, Pi.mul_apply]

/-- A gauge transformation does not change the plaquette holonomies. -/
theorem plaquetteSign_gaugeAct (k : ZMod L × ZMod L → ℤˣ) (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (v : ZMod L × ZMod L) :
    plaquetteSign (GroupElement.gaugeAct (Λ := squareTorus L) k g) v = plaquetteSign g v := by
  rw [← fluxMap_torus, ← fluxMap_torus, fluxMap_gaugeAct]

variable [NeZero L]

/-- **The windings** of a configuration of signs: the holonomies along the row `y = 0` and along
the column `x = 0`, the two non-contractible cycles of the torus. -/
def winding (g : (ZMod L × ZMod L) × Bool → ℤˣ) : ℤˣ × ℤˣ :=
  (∏ x : ZMod L, g ((x, 0), false), ∏ y : ZMod L, g ((0, y), true))

theorem winding_mul (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) :
    winding (g * g') = winding g * winding g' := by
  simp only [winding, Pi.mul_apply, prod_mul_distrib, Prod.mk_mul_mk]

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

/-- The flat configuration with windings `w`: the sign `w.1` on the horizontal links of the
column `x = 0`, the sign `w.2` on the vertical links of the row `y = 0`, and `1` elsewhere. -/
def windingConfig (w : ℤˣ × ℤˣ) : (ZMod L × ZMod L) × Bool → ℤˣ
  | ((x, _), false) => if x = 0 then w.1 else 1
  | ((_, y), true) => if y = 0 then w.2 else 1

omit [NeZero L] in
theorem plaquetteSign_windingConfig (w : ℤˣ × ℤˣ) (v : ZMod L × ZMod L) :
    plaquetteSign (windingConfig w) v = 1 := by
  obtain ⟨a, b⟩ := w
  simp only [plaquetteSign, windingConfig]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    split_ifs <;> decide

theorem winding_windingConfig (w : ℤˣ × ℤˣ) : winding (windingConfig (L := L) w) = w := by
  simp [winding, windingConfig]

omit [NeZero L] in
theorem windingConfig_mul_self (w : ℤˣ × ℤˣ) :
    windingConfig (L := L) w * windingConfig w = 1 :=
  funext fun _ ↦ Int.units_mul_self _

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

theorem mem_toricCodeGroundSpace_iff'
    (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    ψ ∈ toricCodeGroundSpace L ↔ ψ ∈ (system (L := L)).physical ∧
      ∀ v, (system (L := L)).wilsonLoop (squarePlaquette v) ψ = ψ := by
  simp only [toricCodeGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- **The ground space of the toric-code limit is the gauge-invariant eigenspace of the ground
energy** `-β L²` of `-β Σ_p W_p`, for `β ≠ 0`. Source: arXiv:1409.3085v2, lines 600–603. -/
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
    obtain ⟨hflat, hgauge⟩ := (mem_toricCodeGroundSpace_iff ψ.1).mp ψ.2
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
eigenspace of `-β Σ_p W_p` at the ground energy `-β L²` has dimension four. -/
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
