/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Realization.GroupElementGauge
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Flat configurations and windings on the hypercubic torus

A configuration `g` of elements of a group `G` on the links of the hypercubic torus `(ℤ_L)^d` is
flat when its holonomy around every plaquette is `1`. Its windings are its holonomies around the
`d` coordinate cycles. For every `d` and `L ≥ 1` the windings of a flat configuration commute, and
a gauge transformation brings the configuration to that of its windings, `a_μ` on the links of
direction `μ` that end at `x_μ = 0` and `1` elsewhere (`LGT.QuantumDouble.gaugeAct_boxGauge`).
For an abelian group the plaquettes and the `d` cycles therefore determine the holonomy around
every closed path (`LGT.QuantumDouble.holonomy_eq_of_hypercubicWinding_eq`).

**The proof.** A configuration `g` moves the pairs of a vertex and a group element along the
links: `T_μ (x, u) = (x + μ̂, u g(x, μ))`. The plaquette relations say that the `T_μ` commute with
each other, so that a flat configuration is an action of `ℕ^d` on these pairs, and `T^n (0, 1)` is
the pair of the vertex `n mod L` and the holonomy of any path from the origin to `n` in the
unwrapped lattice. The operators `T_μ^L` multiply `(0, 1)` by the holonomies around the `d`
cycles, which therefore commute. The gauge transformation is `x ↦ hol(x)`, with the coordinates of
`x` represented in `{0, …, L - 1}`.

The statements serve the ground-space degeneracy of
`LGTLean/Models/PureGauge/QuantumDoubleHypercubic.lean` and the topological sectors of the
auxiliary `ℤ₂` gauge field of arXiv:1805.05347, line 446, in
`LGTLean/Reduction/FermionElimination/Z2HypercubicSectors.lean`.

## Main definitions

* `LGT.QuantumDouble.hypercubicPlaquettes` — the plaquettes `μ < ν` at every vertex.
* `LGT.QuantumDouble.transport` — the action of `ℕ^d` of a flat configuration.
* `LGT.QuantumDouble.hypercubicWinding` — the holonomies around the `d` cycles, those of the closed
  paths `LGT.QuantumDouble.coordinateLoop`.
* `LGT.QuantumDouble.tupleConfig` — the configuration of a tuple of windings.

## Main results

* `LGT.QuantumDouble.commute_hypercubicWinding` — the windings of a flat configuration commute.
* `LGT.QuantumDouble.gaugeAct_boxGauge` — a flat configuration is gauge equivalent to the
  configuration of its windings.
* `LGT.QuantumDouble.hypercubicTorus_connected` — the lattice is connected.
* `LGT.QuantumDouble.holonomy_eq_of_hypercubicWinding_eq` — flat configurations of an abelian group
  with the same windings have the same holonomy around every closed path.
-/

open LGT.GroupElement

noncomputable section

namespace LGT

namespace QuantumDouble

section ZModLemmas

variable {L : ℕ} [NeZero L]

theorem val_add_one_of_ne_zero {x : ZMod L} (h : x + 1 ≠ 0) : (x + 1).val = x.val + 1 := by
  have hc : ((x.val + 1 : ℕ) : ZMod L) = x + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hlt : x.val + 1 < L := by
    refine lt_of_le_of_ne (ZMod.val_lt x) fun hL ↦ h ?_
    rw [← hc, hL, ZMod.natCast_self]
  rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem val_add_one_of_eq_zero {x : ZMod L} (h : x + 1 = 0) : x.val + 1 = L := by
  have hc : ((x.val + 1 : ℕ) : ZMod L) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, h]
  have hd := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hc)
  have := ZMod.val_lt x
  omega

omit [NeZero L] in
theorem natCast_add_one_ne_zero {n : ℕ} (h : n + 1 < L) : (n : ZMod L) + 1 ≠ 0 := by
  rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd ↦ absurd (Nat.le_of_dvd (Nat.succ_pos _) hd) (by omega)

end ZModLemmas

variable {G : Type*} [Group G] {L d : ℕ}

variable (L d) in
/-- **The plaquettes of the hypercubic torus**, one for every vertex and every pair of directions
`μ < ν`, as in `H_B` of arXiv:1804.02082, lines 155 and 253–267. -/
def hypercubicPlaquettes (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩

/-- The relation of a flat plaquette, for every pair of directions. -/
theorem hypercubic_plaquette_relation {g : (Fin d → ZMod L) × Fin d → G}
    (hflat : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1) (x : Fin d → ZMod L)
    (μ ν : Fin d) :
    g (x, μ) * g (x + Pi.single μ 1, ν) = g (x, ν) * g (x + Pi.single ν 1, μ) := by
  have key : ∀ μ ν : Fin d, μ < ν →
      g (x, μ) * g (x + Pi.single μ 1, ν) = g (x, ν) * g (x + Pi.single ν 1, μ) := fun μ ν h ↦ by
    have h' := hflat (x, ⟨(μ, ν), h⟩)
    simp only [hypercubicPlaquettes, holonomy_hypercubicPlaquette] at h'
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
  rcases lt_trichotomy μ ν with h | rfl | h
  exacts [key _ _ h, rfl, (key _ _ h).symm]

/-! ### Windings -/

/-- The ordered product of the links `(s μ̂, μ)`, `s = 0, …, n - 1`: the holonomy of the straight
path of length `n` from the origin in the direction `μ`. -/
def lineHol (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) : ℕ → G
  | 0 => 1
  | n + 1 => lineHol g μ n * g (Pi.single μ (n : ZMod L), μ)

@[simp]
theorem lineHol_zero (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) : lineHol g μ 0 = 1 :=
  rfl

theorem lineHol_succ (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) (n : ℕ) :
    lineHol g μ (n + 1) = lineHol g μ n * g (Pi.single μ (n : ZMod L), μ) :=
  rfl

/-- **The windings** of a configuration: its holonomies around the `d` coordinate cycles of the
torus, starting at the origin. -/
def hypercubicWinding (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) : G :=
  lineHol g μ L

theorem single_natCast_succ (μ : Fin d) (n : ℕ) :
    (Pi.single μ ((n + 1 : ℕ) : ZMod L) : Fin d → ZMod L) =
      Pi.single μ (n : ZMod L) + Pi.single μ 1 := by
  rw [Nat.cast_succ, Pi.single_add]

theorem lineHol_gaugeAct (k : (Fin d → ZMod L) → G) (g : (Fin d → ZMod L) × Fin d → G)
    (μ : Fin d) (n : ℕ) :
    lineHol (gaugeAct (Λ := hypercubicTorus L d) k g) μ n =
      k 0 * lineHol g μ n * (k (Pi.single μ (n : ZMod L)))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lineHol_succ, lineHol_succ, ih, gaugeAct, single_natCast_succ]
    change _ * (k (Pi.single μ (n : ZMod L)) * g (Pi.single μ (n : ZMod L), μ) *
      (k (Pi.single μ (n : ZMod L) + Pi.single μ 1))⁻¹) = _
    group

/-- **A gauge transformation conjugates the windings** by its value at the origin. -/
theorem hypercubicWinding_gaugeAct (k : (Fin d → ZMod L) → G)
    (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) :
    hypercubicWinding (gaugeAct (Λ := hypercubicTorus L d) k g) μ =
      k 0 * hypercubicWinding g μ * (k 0)⁻¹ := by
  rw [hypercubicWinding, lineHol_gaugeAct, ZMod.natCast_self, Pi.single_zero, hypercubicWinding]

/-! ### Transport along the links -/

/-- **The transport along the links of direction `μ`**: `(x, u) ↦ (x + μ̂, u g(x, μ))`. -/
def shift (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) :
    Function.End ((Fin d → ZMod L) × G) :=
  fun p ↦ (p.1 + Pi.single μ 1, p.2 * g (p.1, μ))

/-- **For a flat configuration the transports in different directions commute.** -/
theorem commute_shift {g : (Fin d → ZMod L) × Fin d → G}
    (hflat : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1) (μ ν : Fin d) :
    Commute (shift g μ) (shift g ν) := by
  funext ⟨x, u⟩
  refine Prod.ext (add_right_comm _ _ _) ?_
  change u * g (x, ν) * g (x + Pi.single ν 1, μ) = u * g (x, μ) * g (x + Pi.single μ 1, ν)
  rw [mul_assoc, mul_assoc, hypercubic_plaquette_relation hflat x μ ν]

section Flat

variable {g : (Fin d → ZMod L) × Fin d → G}
  (hflat : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1)

/-- **The transport of a flat configuration**, the action of `ℕ^d` generated by the transports
along the links. -/
def transport : (Fin d → Multiplicative ℕ) →* Function.End ((Fin d → ZMod L) × G) :=
  MonoidHom.noncommPiCoprod (fun μ ↦ powersHom _ (shift g μ)) (by
    intro μ ν _ m n
    exact (commute_shift hflat μ ν).pow_pow _ _)

theorem transport_mulSingle (μ : Fin d) (n : ℕ) :
    transport hflat (Pi.mulSingle μ (Multiplicative.ofAdd n)) = shift g μ ^ n :=
  MonoidHom.noncommPiCoprod_mulSingle (fun μ ↦ powersHom _ (shift g μ)) μ (Multiplicative.ofAdd n)

theorem transport_mul_apply (n n' : Fin d → Multiplicative ℕ) (p : (Fin d → ZMod L) × G) :
    transport hflat (n * n') p = transport hflat n (transport hflat n' p) := by
  rw [map_mul]
  rfl

theorem transport_one_apply (p : (Fin d → ZMod L) × G) : transport hflat 1 p = p := by
  rw [map_one]
  rfl

theorem shift_pow_succ_apply (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) (n : ℕ)
    (p : (Fin d → ZMod L) × G) : (shift g μ ^ (n + 1)) p = shift g μ ((shift g μ ^ n) p) := by
  rw [pow_succ']
  rfl

theorem shift_pow_apply (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) (n : ℕ) :
    ∀ (x : Fin d → ZMod L) (u : G), (shift g μ ^ n) (x, u) =
      (x + Pi.single μ (n : ZMod L), u * ((shift g μ ^ n) (x, 1)).2) := by
  induction n with
  | zero =>
    intro x u
    rw [Nat.cast_zero, Pi.single_zero, add_zero]
    exact Prod.ext rfl (mul_one u).symm
  | succ n ih =>
    intro x u
    rw [shift_pow_succ_apply, shift_pow_succ_apply, ih x u, ih x 1, single_natCast_succ]
    exact Prod.ext (add_assoc _ _ _) (by simp only [shift, one_mul, mul_assoc])

/-- The transport moves the vertex by `n` and commutes with the multiplication from the left. -/
theorem transport_apply (n : Fin d → Multiplicative ℕ) :
    ∀ (x : Fin d → ZMod L) (u : G), transport hflat n (x, u) =
      (x + fun μ ↦ ((n μ).toAdd : ZMod L), u * (transport hflat n (x, 1)).2) := by
  refine Pi.mulSingle_induction
    (fun n : Fin d → Multiplicative ℕ ↦ ∀ (x : Fin d → ZMod L) (u : G), transport hflat n (x, u) =
      (x + fun μ ↦ ((n μ).toAdd : ZMod L), u * (transport hflat n (x, 1)).2)) n ?_ ?_ ?_
  · intro x u
    rw [transport_one_apply, transport_one_apply]
    refine Prod.ext (funext fun μ ↦ ?_) (mul_one u).symm
    simp
  · intro n n' h h' x u
    rw [transport_mul_apply, transport_mul_apply, h' x u, h' x 1, h _ (u * _), h _ (1 * _)]
    refine Prod.ext (funext fun μ ↦ ?_) (by simp only [one_mul, mul_assoc])
    simp only [Pi.add_apply, Pi.mul_apply, toAdd_mul, Nat.cast_add]
    ring
  · intro μ m x u
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective m
    rw [transport_mulSingle, shift_pow_apply]
    refine Prod.ext (congrArg (x + ·) (funext fun i ↦ ?_)) rfl
    by_cases hi : i = μ
    · subst hi; simp
    · simp [hi]

/-- The holonomy of a flat configuration from the origin to the point `n ∈ ℕ^d` of the unwrapped
lattice. -/
def pathHol (n : Fin d → ℕ) : G :=
  (transport hflat (fun μ ↦ .ofAdd (n μ)) (0, 1)).2

theorem transport_zero_one (n : Fin d → ℕ) :
    transport hflat (fun μ ↦ .ofAdd (n μ)) (0, 1) = (fun μ ↦ (n μ : ZMod L), pathHol hflat n) := by
  rw [transport_apply]
  exact Prod.ext (zero_add _) (one_mul _)

@[simp]
theorem pathHol_zero : pathHol hflat 0 = 1 := by
  have : (fun μ : Fin d ↦ Multiplicative.ofAdd ((0 : Fin d → ℕ) μ)) = 1 := rfl
  rw [pathHol, this, transport_one_apply]

theorem ofAdd_add_single (n : Fin d → ℕ) (μ : Fin d) (m : ℕ) :
    (fun ν ↦ Multiplicative.ofAdd ((n + Pi.single μ m : Fin d → ℕ) ν)) =
      Pi.mulSingle μ (Multiplicative.ofAdd m) * fun ν ↦ Multiplicative.ofAdd (n ν) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [ofAdd_add, mul_comm]
  · simp [h]

/-- A step in the direction `μ` multiplies the holonomy by the variable of the link. -/
theorem pathHol_add_single (n : Fin d → ℕ) (μ : Fin d) :
    pathHol hflat (n + Pi.single μ 1) = pathHol hflat n * g (fun ν ↦ (n ν : ZMod L), μ) := by
  rw [pathHol, ofAdd_add_single, transport_mul_apply, transport_mulSingle, pow_one,
    transport_zero_one]
  rfl

theorem shift_pow_zero_one (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) (n : ℕ) :
    (shift g μ ^ n) (0, 1) = (Pi.single μ (n : ZMod L), lineHol g μ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Pi.single_zero]
    rfl
  | succ n ih =>
    rw [shift_pow_succ_apply, ih, single_natCast_succ]
    rfl

/-- **Going around the torus in the direction `μ` first multiplies the holonomy by the winding**
from the left. -/
theorem pathHol_add_single_period (n : Fin d → ℕ) (μ : Fin d) :
    pathHol hflat (n + Pi.single μ L) = hypercubicWinding g μ * pathHol hflat n := by
  rw [pathHol, ofAdd_add_single, mul_comm, transport_mul_apply, transport_mulSingle,
    shift_pow_zero_one, ZMod.natCast_self, Pi.single_zero, transport_apply]
  rfl

include hflat in
/-- **The windings of a flat configuration commute.** -/
theorem commute_hypercubicWinding (μ ν : Fin d) :
    Commute (hypercubicWinding g μ) (hypercubicWinding g ν) := by
  have h (μ ν : Fin d) : pathHol hflat (0 + Pi.single ν L + Pi.single μ L) =
      hypercubicWinding g μ * hypercubicWinding g ν := by
    rw [pathHol_add_single_period, pathHol_add_single_period, pathHol_zero, mul_one]
  rw [Commute, SemiconjBy, ← h, ← h, add_right_comm]

/-- The gauge transformation of a flat configuration by its holonomies from the origin, with the
coordinates of a vertex represented in `{0, …, L - 1}`. -/
def boxGauge (x : Fin d → ZMod L) : G :=
  pathHol hflat fun μ ↦ (x μ).val

end Flat

/-! ### The configuration of a commuting tuple -/

/-- **The configuration of a tuple `a`**: `a_μ` on the links of direction `μ` that end at
`x_μ = 0`, and `1` elsewhere. -/
def tupleConfig (a : Fin d → G) (e : (Fin d → ZMod L) × Fin d) : G :=
  if e.1 e.2 + 1 = 0 then a e.2 else 1

/-- The configuration of a commuting tuple is flat. -/
theorem isFlat_tupleConfig {a : Fin d → G} (h : ∀ μ ν, Commute (a μ) (a ν)) :
    ∀ p, (hypercubicPlaquettes L d p).2.holonomy (tupleConfig a) = 1 := by
  rintro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have h₁ : (x + Pi.single μ 1 : Fin d → ZMod L) ν = x ν := by simp [hμν.ne']
  have h₂ : (x + Pi.single ν 1 : Fin d → ZMod L) μ = x μ := by simp [hμν.ne]
  simp only [hypercubicPlaquettes, holonomy_hypercubicPlaquette, tupleConfig, h₁, h₂]
  split_ifs <;> simp [(h μ ν).eq]

theorem lineHol_tupleConfig (a : Fin d → G) (μ : Fin d) {n : ℕ} (hn : n < L) :
    lineHol (tupleConfig (L := L) a) μ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lineHol_succ, ih (by omega), tupleConfig]
    simp [natCast_add_one_ne_zero hn]

/-- The windings of the configuration of `a` are `a`. -/
theorem hypercubicWinding_tupleConfig [NeZero L] (a : Fin d → G) (μ : Fin d) :
    hypercubicWinding (tupleConfig (L := L) a) μ = a μ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hc : ((m : ℕ) : ZMod L) + 1 = 0 := by
    rw [← Nat.cast_succ, ← hm, ZMod.natCast_self]
  have e : hypercubicWinding (tupleConfig (L := L) a) μ =
      lineHol (tupleConfig (L := L) a) μ (m + 1) := congrArg _ hm
  rw [e, lineHol_succ, lineHol_tupleConfig a μ (by omega)]
  simp [tupleConfig, hc]

/-- A constant gauge transformation conjugates the configuration of a tuple. -/
theorem gaugeAct_const_tupleConfig (h : G) (a : Fin d → G) :
    gaugeAct (Λ := hypercubicTorus L d) (fun _ ↦ h) (tupleConfig a) =
      tupleConfig fun μ ↦ h * a μ * h⁻¹ := by
  funext e
  simp only [gaugeAct, tupleConfig]
  split_ifs <;> simp

/-- **Every flat configuration is gauge equivalent to the configuration of its windings.** -/
theorem gaugeAct_boxGauge [NeZero L] {g : (Fin d → ZMod L) × Fin d → G}
    (hflat : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1) :
    gaugeAct (Λ := hypercubicTorus L d) (boxGauge hflat) g =
      tupleConfig (hypercubicWinding g) := by
  funext ⟨x, μ⟩
  change boxGauge hflat x * g (x, μ) * (boxGauge hflat (x + Pi.single μ 1))⁻¹ =
    if x μ + 1 = 0 then hypercubicWinding g μ else 1
  have hstep : boxGauge hflat x * g (x, μ) =
      pathHol hflat ((fun ν ↦ (x ν).val) + Pi.single μ 1) := by
    rw [pathHol_add_single]
    simp only [ZMod.natCast_zmod_val]
    rfl
  rw [hstep]
  split_ifs with h
  · have hv : (fun ν ↦ (x ν).val) + Pi.single μ 1 =
        (fun ν ↦ ((x + Pi.single μ 1 : Fin d → ZMod L) ν).val) + Pi.single μ L := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp [h, val_add_one_of_eq_zero h]
      · simp [hν]
    rw [hv, pathHol_add_single_period, boxGauge, mul_inv_cancel_right]
  · have hv : (fun ν ↦ (x ν).val) + Pi.single μ 1 =
        fun ν ↦ ((x + Pi.single μ 1 : Fin d → ZMod L) ν).val := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp [val_add_one_of_ne_zero h]
      · simp [hν]
    rw [hv, boxGauge, mul_inv_cancel]

/-! ### The coordinate cycles as closed paths -/

/-- The straight path from the origin along the direction `μ`. -/
def linePath (μ : Fin d) : (n : ℕ) → (hypercubicTorus L d).Path 0 (Pi.single μ (n : ZMod L))
  | 0 => (Lattice.Path.nil 0).cast rfl (by simp)
  | n + 1 => ((linePath μ n).append
      (.forward (Λ := hypercubicTorus L d) (Pi.single μ (n : ZMod L), μ) (.nil _))).cast rfl
        (single_natCast_succ μ n).symm

/-- **The closed path around the torus in the direction `μ`** from the origin. -/
def coordinateLoop (μ : Fin d) : (hypercubicTorus L d).Path 0 0 :=
  (linePath μ L).cast rfl (by simp)

theorem holonomy_linePath (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) (n : ℕ) :
    (linePath μ n).holonomy g = lineHol g μ n := by
  induction n with
  | zero => simp [linePath, Lattice.Path.holonomy]
  | succ n ih =>
    simp [linePath, Lattice.Path.holonomy_append, Lattice.Path.holonomy, ih, lineHol_succ]

/-- The windings are the holonomies around the coordinate cycles. -/
theorem holonomy_coordinateLoop (g : (Fin d → ZMod L) × Fin d → G) (μ : Fin d) :
    (coordinateLoop μ).holonomy g = hypercubicWinding g μ := by
  simp [coordinateLoop, holonomy_linePath, hypercubicWinding]

/-- **The hypercubic torus is connected.** -/
theorem hypercubicTorus_connected [NeZero L] (x y : Fin d → ZMod L) :
    Nonempty ((hypercubicTorus L d).Path x y) := by
  have h₁ (x : Fin d → ZMod L) (μ : Fin d) (n : ℕ) :
      Nonempty ((hypercubicTorus L d).Path x (x + Pi.single μ (n : ZMod L))) := by
    induction n with
    | zero => exact ⟨(Lattice.Path.nil x).cast rfl (by simp)⟩
    | succ n ih =>
      obtain ⟨p⟩ := ih
      exact ⟨(p.append (.forward (Λ := hypercubicTorus L d) (x + Pi.single μ (n : ZMod L), μ)
        (.nil _))).cast rfl (by rw [single_natCast_succ, ← add_assoc])⟩
  have h₂ (z : Fin d → ZMod L) (s : Finset (Fin d)) :
      Nonempty ((hypercubicTorus L d).Path x (x + ∑ μ ∈ s, Pi.single μ (z μ))) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(Lattice.Path.nil x).cast rfl (by simp)⟩
    | cons μ s hμ ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨q⟩ := h₁ (x + ∑ μ ∈ s, Pi.single μ (z μ)) μ (z μ).val
      exact ⟨(p.append q).cast rfl (by
        rw [Finset.sum_cons, ZMod.natCast_zmod_val, add_assoc, add_comm (Finset.sum _ _)])⟩
  obtain ⟨p⟩ := h₂ (y - x) Finset.univ
  exact ⟨p.cast rfl (by rw [Finset.univ_sum_single, add_sub_cancel])⟩

/-- **The plaquettes and the `d` coordinate cycles determine the holonomies** of a configuration
of an abelian group around all closed paths: two flat configurations with the same windings have
the same holonomy around every closed path. -/
theorem holonomy_eq_of_hypercubicWinding_eq [NeZero L] {A : Type*} [CommGroup A]
    {g g' : (Fin d → ZMod L) × Fin d → A}
    (hg : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1)
    (hg' : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g' = 1)
    (h : hypercubicWinding g = hypercubicWinding g') {x : Fin d → ZMod L}
    (p : (hypercubicTorus L d).Path x x) : p.holonomy g = p.holonomy g' := by
  have key {g : (Fin d → ZMod L) × Fin d → A}
      (hg : ∀ p, (hypercubicPlaquettes L d p).2.holonomy g = 1) :
      p.holonomy g = p.holonomy (tupleConfig (hypercubicWinding g)) := by
    rw [← gaugeAct_boxGauge hg, holonomy_gaugeAct, mul_right_comm, mul_inv_cancel, one_mul]
  rw [key hg, key hg', h]

end QuantumDouble

end LGT

end
