/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic

/-!
# The windings of a configuration of signs on the torus

The first homology of the torus with `ℤ₂` coefficients, made concrete on the square lattice
`LGT.squareTorus L`. A configuration `g` of signs `±1` on the links is flat when its holonomy
around every plaquette is `1`. Its windings are its holonomies around the two non-contractible
cycles, the row `y = 0` and the column `x = 0` (`LGT.Z2.rowLoop`, `LGT.Z2.columnLoop`). A flat
configuration with trivial windings is a coboundary `g_ℓ = K(src ℓ) K(dst ℓ)`
(`LGT.Z2.torus_exists_eq_mul_of_flat`, stated for a rectangular torus `ZMod w × ZMod h`): `K` is
the holonomy along the path from the origin up the column `x = 0` and then along a row, which
closes up around the torus because the flatness carries the trivial winding of the row `y = 0` to
every row. Hence the holonomy of a flat configuration around every closed path is determined by
its windings (`LGT.Z2.holonomy_eq_of_flat`): the plaquettes and the two cycles generate the
closed paths. The configuration `LGT.Z2.windingConfig w` is flat with windings `w`.

The statements mention no gauge theory. They serve the toric code of
`LGTLean/Examples/Z2Square/TorusGroundSpace.lean`, its loop operators in
`LGTLean/Examples/Z2Square/TorusLoops.lean`, the checkerboard torus of
`LGTLean/Examples/PEPS/ToricCodeTorusDimension.lean`, and the topological sectors of the
auxiliary `ℤ₂` gauge field of arXiv:1805.05347, line 446
(`LGTLean/Reduction/FermionElimination/Z2TorusSectors.lean`).

## Main definitions

* `LGT.Z2.cyclicPrefixProd`, `LGT.Z2.cyclicPrefixSum` — the product, or the sum, of the values of a
  function on `ZMod n` before `x`.
* `LGT.Z2.rowLoop`, `LGT.Z2.columnLoop` — the non-contractible cycles of the torus.
* `LGT.Z2.winding` — the holonomies around the two non-contractible cycles.
* `LGT.Z2.windingConfig` — the flat configuration with prescribed windings.
* `LGT.Z2.originPath` — a path from the origin to every vertex.

## Main results

* `LGT.Z2.torus_exists_eq_mul_of_flat` — a flat connection with trivial row and column holonomies
  on a rectangular torus is a coboundary.
* `LGT.Z2.winding_eq_holonomy` — the windings are the holonomies of the two cycles.
* `LGT.Z2.squareTorus_connected` — the square lattice on the torus is connected.
* `LGT.Z2.holonomy_eq_of_flat` — two flat configurations with the same windings have the same
  holonomy around every closed path.
-/

open Finset

noncomputable section

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E}

/-- The holonomy of the product of two configurations of an abelian group. -/
theorem holonomy_mul {A : Type*} [CommGroup A] (g g' : E → A) :
    ∀ {x y : V} (p : Λ.Path x y), p.holonomy (g * g') = p.holonomy g * p.holonomy g'
  | _, _, .nil _ => by simp [holonomy]
  | _, _, .forward e p => by
    simp only [holonomy, Pi.mul_apply, holonomy_mul g g' p]
    ac_rfl
  | _, _, .backward e p => by
    simp only [holonomy, Pi.mul_apply, holonomy_mul g g' p, mul_inv]
    ac_rfl

/-- The holonomy of a coboundary `ℓ ↦ K(src ℓ) K(dst ℓ)` of signs along a path from `x` to `y`
is `K(x) K(y)`; it is `1` along a closed path. -/
theorem holonomy_coboundary (K : V → ℤˣ) :
    ∀ {x y : V} (p : Λ.Path x y),
      p.holonomy (fun e ↦ K (Λ.src e) * K (Λ.dst e)) = K x * K y
  | _, _, .nil v => by simp [holonomy, Int.units_mul_self]
  | _, _, .forward e p => by
    rw [holonomy, holonomy_coboundary K p, mul_assoc, ← mul_assoc (K (Λ.dst e)),
      Int.units_mul_self, one_mul]
  | _, _, .backward e p => by
    rw [holonomy, holonomy_coboundary K p, Int.units_inv_eq_self, mul_comm (K (Λ.src e)),
      mul_assoc, ← mul_assoc (K (Λ.src e)), Int.units_mul_self, one_mul]

end Lattice.Path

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
@[to_additive cyclicPrefixSum /-- The sum `f 0 + f 1 + ⋯ + f (x - 1)` of the values of `f` before
`x`, with `x` read as an integer between `0` and `n - 1`. -/]
def cyclicPrefixProd {M : Type*} [CommMonoid M] (f : ZMod n → M) (x : ZMod n) : M :=
  ∏ s ∈ range x.val, f s

variable {M : Type*} [CommMonoid M] (f : ZMod n → M)

/-- The empty prefix product is `1`. -/
@[to_additive cyclicPrefixSum_zero /-- The empty prefix sum is `0`. -/]
theorem cyclicPrefixProd_zero : cyclicPrefixProd f 0 = 1 := by
  simp [cyclicPrefixProd]

variable [NeZero n]

/-- The product of `f` over `n` consecutive residues starting at `a` is the product over all of
`ZMod n`. -/
@[to_additive /-- The sum of `f` over `n` consecutive residues starting at `a` is the sum over all
of `ZMod n`. -/]
theorem prod_range_natCast_add (a : ℕ) :
    ∏ s ∈ range n, f ((a + s : ℕ) : ZMod n) = ∏ x, f x := by
  rw [← Fin.prod_univ_eq_prod_range (fun s ↦ f ((a + s : ℕ) : ZMod n))]
  refine Fintype.prod_bijective (fun s : Fin n ↦ ((a + s : ℕ) : ZMod n))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s t hst ↦ ?_, by simp⟩) _ _
    fun _ ↦ rfl
  have : ((s : ℕ) : ZMod n) = (t : ℕ) := by
    push_cast at hst
    exact add_left_cancel hst
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt t.isLt] at this
  exact Fin.ext this

/-- When the product of all values of `f` is `1`, the prefix product at the residue of `a` is
the product of the first `a` values. -/
@[to_additive cyclicPrefixSum_natCast /-- When the sum of all values of `f` is `0`, the prefix sum
at the residue of `a` is the sum of the first `a` values. -/]
theorem cyclicPrefixProd_natCast (hf : ∏ s, f s = 1) (a : ℕ) :
    cyclicPrefixProd f a = ∏ s ∈ range a, f s := by
  have hq : ∀ b q : ℕ, ∏ s ∈ range (b + n * q), f s = ∏ s ∈ range b, f s := fun b q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, prod_range_add, prod_range_natCast_add, hf, mul_one, ih]
  rw [cyclicPrefixProd, ZMod.val_natCast, ← hq (a % n) (a / n), Nat.mod_add_div]

/-- A step of the prefix product around a cycle whose total product is `1`. -/
@[to_additive cyclicPrefixSum_add_one /-- A step of the prefix sum around a cycle whose total sum
is `0`. -/]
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

/-- The path along the row at height `y` that starts at `x` and follows `n` horizontal links. -/
def rowWalk (y : ZMod L) : (n : ℕ) → (x : ZMod L) → (squareTorus L).Path (x, y) ((· + 1)^[n] x, y)
  | 0, x => .nil (x, y)
  | n + 1, x => (Lattice.Path.forward ((x, y), false) (rowWalk y n (x + 1))).cast rfl
      (congrArg (fun z ↦ (z, y)) (Function.iterate_succ_apply (· + 1) n x).symm)

/-- The path along the column `x` that starts at height `y` and follows `n` vertical links. -/
def columnWalk (x : ZMod L) : (n : ℕ) → (y : ZMod L) →
    (squareTorus L).Path (x, y) (x, (· + 1)^[n] y)
  | 0, y => .nil (x, y)
  | n + 1, y => (Lattice.Path.forward ((x, y), true) (columnWalk x n (y + 1))).cast rfl
      (congrArg (fun z ↦ (x, z)) (Function.iterate_succ_apply (· + 1) n y).symm)

/-- The holonomy of a horizontal walk is the product over its links. -/
theorem holonomy_rowWalk {A : Type*} [CommGroup A]
    (g : (ZMod L × ZMod L) × Bool → A) (y : ZMod L) :
    ∀ (n : ℕ) (x : ZMod L), (rowWalk y n x).holonomy g = ∏ i ∈ range n, g ((x + i, y), false)
  | 0, x => by simp [rowWalk, Lattice.Path.holonomy]
  | n + 1, x => by
    rw [rowWalk, Lattice.Path.holonomy_cast, Lattice.Path.holonomy]
    rw [holonomy_rowWalk g y n (x + 1), prod_range_succ', mul_comm]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc,
      add_comm (1 : ZMod L)]

/-- The holonomy of a vertical walk is the product over its links. -/
theorem holonomy_columnWalk {A : Type*} [CommGroup A]
    (g : (ZMod L × ZMod L) × Bool → A) (x : ZMod L) :
    ∀ (n : ℕ) (y : ZMod L), (columnWalk x n y).holonomy g = ∏ i ∈ range n, g ((x, y + i), true)
  | 0, y => by simp [columnWalk, Lattice.Path.holonomy]
  | n + 1, y => by
    rw [columnWalk, Lattice.Path.holonomy_cast, Lattice.Path.holonomy]
    rw [holonomy_columnWalk g x n (y + 1), prod_range_succ', mul_comm]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc,
      add_comm (1 : ZMod L)]

/-- `L` steps of `+1` return to the start on `ZMod L`. -/
theorem iterate_add_one_self (x : ZMod L) : (· + 1)^[L] x = x := by
  rw [add_right_iterate_apply, nsmul_one, ZMod.natCast_self, add_zero]

/-- **The non-contractible loop along the row at height `y`**, from `(0, y)` once around the
torus. -/
def rowLoop (y : ZMod L) : (squareTorus L).Path (0, y) (0, y) :=
  (rowWalk y L 0).cast rfl (congrArg (·, y) (iterate_add_one_self 0))

/-- **The non-contractible loop along the column `x`**, from `(x, 0)` once around the torus. -/
def columnLoop (x : ZMod L) : (squareTorus L).Path (x, 0) (x, 0) :=
  (columnWalk x L 0).cast rfl (congrArg (x, ·) (iterate_add_one_self 0))

/-- The flat configuration with windings `w`: the sign `w.1` on the horizontal links of the
column `x = 0`, the sign `w.2` on the vertical links of the row `y = 0`, and `1` elsewhere. -/
def windingConfig (w : ℤˣ × ℤˣ) : (ZMod L × ZMod L) × Bool → ℤˣ
  | ((x, _), false) => if x = 0 then w.1 else 1
  | ((_, y), true) => if y = 0 then w.2 else 1

variable [NeZero L]

/-- **The windings** of a configuration of signs: the holonomies along the row `y = 0` and along
the column `x = 0`, the two non-contractible cycles of the torus. -/
def winding (g : (ZMod L × ZMod L) × Bool → ℤˣ) : ℤˣ × ℤˣ :=
  (∏ x : ZMod L, g ((x, 0), false), ∏ y : ZMod L, g ((0, y), true))

/-- The windings of a product of configurations multiply. -/
theorem winding_mul (g g' : (ZMod L × ZMod L) × Bool → ℤˣ) :
    winding (g * g') = winding g * winding g' := by
  simp only [winding, Pi.mul_apply, prod_mul_distrib, Prod.mk_mul_mk]

/-- The holonomy of the row loop at height `y` is the product of the horizontal links of the
row. -/
theorem holonomy_rowLoop {A : Type*} [CommGroup A]
    (g : (ZMod L × ZMod L) × Bool → A) (y : ZMod L) :
    (rowLoop y).holonomy g = ∏ x, g ((x, y), false) := by
  rw [rowLoop, Lattice.Path.holonomy_cast, holonomy_rowWalk]
  simpa using prod_range_natCast_add (fun x ↦ g ((x, y), false)) 0

/-- The holonomy of the column loop `x` is the product of the vertical links of the column. -/
theorem holonomy_columnLoop {A : Type*} [CommGroup A]
    (g : (ZMod L × ZMod L) × Bool → A) (x : ZMod L) :
    (columnLoop x).holonomy g = ∏ y, g ((x, y), true) := by
  rw [columnLoop, Lattice.Path.holonomy_cast, holonomy_columnWalk]
  simpa using prod_range_natCast_add (fun y ↦ g ((x, y), true)) 0

/-- The windings are the holonomies of the row loop at height `0` and of the column loop `0`. -/
theorem winding_eq_holonomy (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    winding g = ((rowLoop 0).holonomy g, (columnLoop 0).holonomy g) := by
  rw [holonomy_rowLoop, holonomy_columnLoop, winding]

/-- The path from the origin to `v`: up the column `x = 0` to the height of `v`, then along the
row of `v`. -/
def originPath (v : ZMod L × ZMod L) : (squareTorus L).Path (0, 0) v :=
  ((columnWalk 0 v.2.val 0).cast rfl (by
      rw [add_right_iterate_apply, nsmul_one, zero_add, ZMod.natCast_zmod_val])).append
    ((rowWalk v.2 v.1.val 0).cast rfl (by
      rw [add_right_iterate_apply, nsmul_one, zero_add, ZMod.natCast_zmod_val]))

/-- **The square lattice on the torus is connected.** -/
theorem squareTorus_connected (x y : ZMod L × ZMod L) : Nonempty ((squareTorus L).Path x y) :=
  ⟨(originPath x).reverse.append (originPath y)⟩

/-- The configuration `windingConfig w` has winding `w` (arXiv:1805.05347, line 446). -/
theorem winding_windingConfig (w : ℤˣ × ℤˣ) : winding (windingConfig (L := L) w) = w := by
  simp [winding, windingConfig]

omit [NeZero L] in
/-- A winding configuration squares to `1`. -/
theorem windingConfig_mul_self (w : ℤˣ × ℤˣ) :
    windingConfig (L := L) w * windingConfig w = 1 :=
  funext fun _ ↦ Int.units_mul_self _

/-! ### Flat configurations -/

omit [NeZero L] in
/-- The configuration with windings `w` is flat. -/
theorem holonomy_squarePlaquette_windingConfig (w : ℤˣ × ℤˣ) (v : ZMod L × ZMod L) :
    (squarePlaquette v).holonomy (windingConfig w) = 1 := by
  obtain ⟨a, b⟩ := w
  simp only [holonomy_squarePlaquette, windingConfig, Int.units_inv_eq_self]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    split_ifs <;> decide

/-- **A flat configuration with trivial windings is a coboundary** on the square torus. -/
theorem exists_coboundary_of_flat (g : (ZMod L × ZMod L) × Bool → ℤˣ)
    (hflat : ∀ v, (squarePlaquette v).holonomy g = 1) (hw : winding g = 1) :
    ∃ K : ZMod L × ZMod L → ℤˣ, ∀ e,
      g e = K ((squareTorus L).src e) * K ((squareTorus L).dst e) := by
  have hflat' : ∀ x y, g ((x, y), false) * g ((x + 1, y), true) * g ((x, y + 1), false) *
      g ((x, y), true) = 1 := fun x y ↦ by
    simpa [holonomy_squarePlaquette, Int.units_inv_eq_self] using hflat (x, y)
  have hrow : ∀ y, ∏ x, g ((x, y), false) = 1 := fun y ↦
    (torus_prod_row_eq_of_flat (fun u ↦ g (u, false)) (fun u ↦ g (u, true)) hflat' y 0).trans
      (congrArg Prod.fst hw)
  obtain ⟨K, hK⟩ := torus_exists_eq_mul_of_flat (fun u ↦ g (u, false)) (fun u ↦ g (u, true))
    hflat' hrow (congrArg Prod.snd hw)
  exact ⟨K, fun ⟨⟨x, y⟩, d⟩ ↦ by cases d <;> simp [hK x y]⟩

/-- **The plaquettes and the two cycles generate the closed paths**: two flat configurations of
signs with the same windings have the same holonomy around every closed path of the torus. -/
theorem holonomy_eq_of_flat {g g' : (ZMod L × ZMod L) × Bool → ℤˣ}
    (hg : ∀ v, (squarePlaquette v).holonomy g = 1) (hg' : ∀ v, (squarePlaquette v).holonomy g' = 1)
    (hw : winding g = winding g') {x : ZMod L × ZMod L} (p : (squareTorus L).Path x x) :
    p.holonomy g = p.holonomy g' := by
  obtain ⟨K, hK⟩ := exists_coboundary_of_flat (g * g')
    (fun v ↦ by rw [Lattice.Path.holonomy_mul, hg, hg', one_mul])
    (by rw [winding_mul, hw, Prod.ext_iff]
        exact ⟨Int.units_mul_self _, Int.units_mul_self _⟩)
  have h := Lattice.Path.holonomy_coboundary K p
  rw [← funext hK, Lattice.Path.holonomy_mul, Int.units_mul_self] at h
  rw [← mul_one (p.holonomy g'), ← h, mul_comm (p.holonomy g), ← mul_assoc, Int.units_mul_self,
    one_mul]

end Z2

end LGT
