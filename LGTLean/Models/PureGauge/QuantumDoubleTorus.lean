/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.PureGauge.QuantumDouble
import Mathlib.Data.ZMod.Basic

/-!
# The ground-space degeneracy of the quantum double on the torus

The pure gauge theory of a finite group `G` on the `L × L` square torus, in its magnetic limit:
the gauge-invariant states fixed by the flatness projector of every plaquette
(`LGT.GroupElement.quantumDoubleGroundSpace`). By
`LGT.GroupElement.finrank_quantumDoubleGroundSpace` the dimension of this ground space is the
number of gauge orbits of flat configurations. Here these orbits are identified with the
commuting pairs `(a, b)` in `G` up to simultaneous conjugation, that is with `Hom(ℤ², G) / G`,
the flat connections on the torus up to gauge.

The proof generalizes that of the `ℤ₂` case (`LGTLean/Examples/Z2Square/TorusGroundSpace.lean`)
to a nonabelian group. The windings of a configuration are its ordered holonomies around the row
`y = 0` and the column `x = 0`, starting at the origin; a gauge transformation conjugates both by
its value at the origin. In a flat configuration the plaquette relations carry the row holonomy
along the column, so the two windings commute. The gauge transformation `k(x, y)`, the holonomy
along the path from the origin up the column `x = 0` to the height `y` and then along the row to
`x`, brings a flat configuration to the configuration `LGT.QuantumDouble.windingConfig a b` of
its windings, which carries `a` on the horizontal links of the column `x = L - 1`, `b` on the
vertical links of the row `y = L - 1`, and `1` elsewhere.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
585–601), and lines 603–605: the ground state of the magnetic Hamiltonian of a finite group in
the gauge-invariant sector is that of Kitaev's quantum double model. The degeneracy of that ground
state on the torus is not stated in the local sources (arXiv:1409.3085, arXiv:1804.02082). The
classical reference is A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, Ann. Phys.
303 (2003) 2, Sections 4–5, where the ground space on a closed surface is described by flat
connections up to gauge; on the torus they are the commuting pairs up to conjugation. Here the
degeneracy is proved, not cited.

**Scope restriction (torus):** the degeneracy is computed on the `L × L` square torus; surfaces of
higher genus are treated on their one-vertex cellulation
(`LGTLean/Models/PureGauge/QuantumDoubleSurface.lean`), while the description of the ground space
by gauge orbits of flat configurations (`LGT.GroupElement.quantumDoubleGroundEquiv`), and their
count `|Hom(π₁, G) / G|` (`LGTLean/Models/PureGauge/QuantumDoubleGeneral.lean`), hold on every
connected lattice. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.winding` — the holonomies around the two cycles of the torus.
* `LGT.QuantumDouble.windingConfig` — the flat configuration of a commuting pair.
* `LGT.QuantumDouble.CommutingPairClass` — commuting pairs up to simultaneous conjugation.
* `LGT.QuantumDouble.flatOrbitEquiv` — the gauge orbits of flat configurations on the torus are
  the commuting pairs up to conjugation.

## Main results

* `LGT.QuantumDouble.winding_gaugeAct` — a gauge transformation conjugates the windings.
* `LGT.QuantumDouble.commute_winding` — the windings of a flat configuration commute.
* `LGT.QuantumDouble.gaugeAct_treeGauge` — every flat configuration is gauge equivalent to the
  configuration of its windings.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace` — the gauge-invariant ground space of the
  quantum double on the torus has dimension the number of commuting pairs up to conjugation.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_of_comm` — for an abelian group, `|G|²`;
  `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_units_int` — four for `ℤ₂`.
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

variable {G : Type*} [Group G] {L : ℕ}

/-- The ordered product of the horizontal links `(s, y)`, `s = 0, …, n - 1`, of the row at
height `y`: the holonomy of the path of length `n` along the row from `(0, y)`. -/
def rowHol (g : (ZMod L × ZMod L) × Bool → G) (y : ZMod L) : ℕ → G
  | 0 => 1
  | n + 1 => rowHol g y n * g (((n : ZMod L), y), false)

/-- The ordered product of the vertical links `(0, t)`, `t = 0, …, n - 1`, of the column
`x = 0`: the holonomy of the path of length `n` up the column from the origin. -/
def colHol (g : (ZMod L × ZMod L) × Bool → G) : ℕ → G
  | 0 => 1
  | n + 1 => colHol g n * g (((0 : ZMod L), (n : ZMod L)), true)

@[simp]
theorem rowHol_zero (g : (ZMod L × ZMod L) × Bool → G) (y : ZMod L) : rowHol g y 0 = 1 :=
  rfl

theorem rowHol_succ (g : (ZMod L × ZMod L) × Bool → G) (y : ZMod L) (n : ℕ) :
    rowHol g y (n + 1) = rowHol g y n * g (((n : ZMod L), y), false) :=
  rfl

@[simp]
theorem colHol_zero (g : (ZMod L × ZMod L) × Bool → G) : colHol g 0 = 1 :=
  rfl

theorem colHol_succ (g : (ZMod L × ZMod L) × Bool → G) (n : ℕ) :
    colHol g (n + 1) = colHol g n * g (((0 : ZMod L), (n : ZMod L)), true) :=
  rfl

/-- **The windings** of a configuration: its holonomies around the row `y = 0` and around the
column `x = 0`, the two non-contractible cycles of the torus, starting at the origin. -/
def winding (g : (ZMod L × ZMod L) × Bool → G) : G × G :=
  (rowHol g 0 L, colHol g L)

theorem rowHol_gaugeAct (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G)
    (y : ZMod L) (n : ℕ) :
    rowHol (gaugeAct (Λ := squareTorus L) k g) y n =
      k (0, y) * rowHol g y n * (k ((n : ZMod L), y))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rowHol_succ, rowHol_succ, ih, gaugeAct, Nat.cast_succ]
    group

theorem colHol_gaugeAct (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G) (n : ℕ) :
    colHol (gaugeAct (Λ := squareTorus L) k g) n =
      k (0, 0) * colHol g n * (k (0, (n : ZMod L)))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [colHol_succ, colHol_succ, ih, gaugeAct, Nat.cast_succ]
    group

/-- **A gauge transformation conjugates the windings** by its value at the origin. -/
theorem winding_gaugeAct (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G) :
    winding (gaugeAct (Λ := squareTorus L) k g) =
      (k (0, 0) * (winding g).1 * (k (0, 0))⁻¹, k (0, 0) * (winding g).2 * (k (0, 0))⁻¹) := by
  simp only [winding, rowHol_gaugeAct, colHol_gaugeAct, ZMod.natCast_self]

section Relations

variable {g : (ZMod L × ZMod L) × Bool → G}

/-- The relation of a flat plaquette: the two paths from its lower left to its upper right corner
have the same holonomy. -/
theorem plaquette_relation {v : ZMod L × ZMod L} (h : (squarePlaquette v).holonomy g = 1) :
    g (v, false) * g ((v.1 + 1, v.2), true) = g (v, true) * g ((v.1, v.2 + 1), false) := by
  rw [holonomy_squarePlaquette, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- If the first `x` plaquettes of the row at height `y` are flat, the vertical link at `x` is the
vertical link at `0` transported along the rows at heights `y` and `y + 1`. -/
theorem rowHol_mul_vertical (y : ZMod L) (x : ℕ)
    (h : ∀ s < x, (squarePlaquette ((s : ZMod L), y)).holonomy g = 1) :
    rowHol g y x * g (((x : ZMod L), y), true) = g ((0, y), true) * rowHol g (y + 1) x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [rowHol_succ, rowHol_succ, Nat.cast_succ, mul_assoc,
      plaquette_relation (h x (Nat.lt_succ_self x)), ← mul_assoc,
      ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs), mul_assoc]

/-- If the plaquettes of the first `n` rows are flat, the holonomy of the row at height `n`,
transported to the origin along the column `x = 0`, is the holonomy of the row `y = 0`. -/
theorem colHol_mul_rowHol (n : ℕ)
    (h : ∀ t < n, ∀ s < L, (squarePlaquette ((s : ZMod L), (t : ZMod L))).holonomy g = 1) :
    colHol g n * rowHol g (n : ZMod L) L = rowHol g 0 L * colHol g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := rowHol_mul_vertical (n : ZMod L) L (h n (Nat.lt_succ_self n))
    rw [ZMod.natCast_self] at h'
    rw [colHol_succ, Nat.cast_succ, mul_assoc, ← h', ← mul_assoc,
      ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), mul_assoc]

/-- **The windings of a flat configuration commute.** -/
theorem commute_winding (hflat : IsFlat (squareTorusPlaquettes L) g) :
    Commute (winding g).1 (winding g).2 := by
  have h := colHol_mul_rowHol L fun _ _ _ _ ↦ hflat _
  rw [ZMod.natCast_self] at h
  exact h.symm

end Relations

variable [DecidableEq (ZMod L)]

/-- **The configuration of a pair `(a, b)`**: `a` on the horizontal links of the column
`x = L - 1`, `b` on the vertical links of the row `y = L - 1`, and `1` elsewhere. -/
def windingConfig (a b : G) (e : (ZMod L × ZMod L) × Bool) : G :=
  if e.2 then (if e.1.2 + 1 = 0 then b else 1) else (if e.1.1 + 1 = 0 then a else 1)

/-- The configuration of a commuting pair is flat. -/
theorem isFlat_windingConfig {a b : G} (h : Commute a b) :
    IsFlat (squareTorusPlaquettes L) (windingConfig a b) := by
  intro v
  simp only [holonomy_squarePlaquette, windingConfig, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> simp [h.eq]

theorem rowHol_windingConfig (a b : G) (y : ZMod L) {n : ℕ} (hn : n < L) :
    rowHol (windingConfig a b) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowHol_succ, ih (by omega), windingConfig]
    simp [natCast_add_one_ne_zero hn]

theorem colHol_windingConfig (a b : G) {n : ℕ} (hn : n < L) :
    colHol (windingConfig (L := L) a b) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colHol_succ, ih (by omega), windingConfig]
    simp [natCast_add_one_ne_zero hn]

/-- The windings of the configuration of `(a, b)` are `(a, b)`. -/
theorem winding_windingConfig [NeZero L] (a b : G) :
    winding (windingConfig (L := L) a b) = (a, b) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hc : ((m : ℕ) : ZMod L) + 1 = 0 := by
    rw [← Nat.cast_succ, ← hm, ZMod.natCast_self]
  have e1 : rowHol (windingConfig (L := L) a b) 0 L = rowHol (windingConfig a b) 0 (m + 1) :=
    congrArg _ hm
  have e2 : colHol (windingConfig (L := L) a b) L = colHol (windingConfig a b) (m + 1) :=
    congrArg _ hm
  rw [winding, e1, e2, rowHol_succ, colHol_succ, rowHol_windingConfig a b 0 (by omega),
    colHol_windingConfig a b (by omega)]
  simp [windingConfig, hc]

/-- A constant gauge transformation conjugates the configuration of a pair. -/
theorem gaugeAct_const_windingConfig (h a b : G) :
    gaugeAct (Λ := squareTorus L) (fun _ ↦ h) (windingConfig a b) =
      windingConfig (h * a * h⁻¹) (h * b * h⁻¹) := by
  funext e
  simp only [gaugeAct, windingConfig]
  split_ifs <;> simp

/-- The gauge transformation of a configuration along the tree of the column `x = 0` and the
rows: the holonomy along the path from the origin up the column to the height `y` and then
along the row to `x`. -/
def treeGauge [NeZero L] (g : (ZMod L × ZMod L) × Bool → G) (v : ZMod L × ZMod L) : G :=
  colHol g v.2.val * rowHol g v.2 v.1.val

/-- **Every flat configuration is gauge equivalent to the configuration of its windings**: the
tree gauge transformation brings it to `windingConfig (winding g).1 (winding g).2`. -/
theorem gaugeAct_treeGauge [NeZero L] {g : (ZMod L × ZMod L) × Bool → G}
    (hflat : IsFlat (squareTorusPlaquettes L) g) :
    gaugeAct (Λ := squareTorus L) (treeGauge g) g =
      windingConfig (winding g).1 (winding g).2 := by
  funext ⟨⟨x, y⟩, d⟩
  cases d
  · change colHol g y.val * rowHol g y x.val * g ((x, y), false) *
        (colHol g y.val * rowHol g y (x + 1).val)⁻¹ = if x + 1 = 0 then rowHol g 0 L else 1
    have hR : rowHol g y x.val * g ((x, y), false) = rowHol g y (x.val + 1) := by
      rw [rowHol_succ, ZMod.natCast_zmod_val]
    rw [mul_assoc (colHol g y.val), hR]
    split_ifs with h
    · have hA := colHol_mul_rowHol y.val fun _ _ _ _ ↦ hflat _
      rw [ZMod.natCast_zmod_val] at hA
      rw [h, ZMod.val_zero, rowHol_zero, mul_one, val_add_one_of_eq_zero h, hA]
      group
    · rw [val_add_one_of_ne_zero h]
      group
  · change colHol g y.val * rowHol g y x.val * g ((x, y), true) *
        (colHol g (y + 1).val * rowHol g (y + 1) x.val)⁻¹ = if y + 1 = 0 then colHol g L else 1
    have hT := rowHol_mul_vertical y x.val fun _ _ ↦ hflat _
    rw [ZMod.natCast_zmod_val] at hT
    have hC : colHol g y.val * g ((0, y), true) = colHol g (y.val + 1) := by
      rw [colHol_succ, ZMod.natCast_zmod_val]
    rw [mul_assoc (colHol g y.val), hT, ← mul_assoc (colHol g y.val), hC]
    split_ifs with h
    · rw [h, ZMod.val_zero, colHol_zero, val_add_one_of_eq_zero h]
      group
    · rw [val_add_one_of_ne_zero h]
      group

section CommutingPairs

variable (G) in
/-- Simultaneous conjugation of commuting pairs of group elements. -/
def conjSetoid : Setoid {p : G × G // Commute p.1 p.2} where
  r p q := ∃ h : G, q.val.1 = h * p.val.1 * h⁻¹ ∧ q.val.2 = h * p.val.2 * h⁻¹
  iseqv :=
    { refl p := ⟨1, by simp, by simp⟩
      symm := by
        rintro p q ⟨h, h1, h2⟩
        exact ⟨h⁻¹, by rw [h1]; group, by rw [h2]; group⟩
      trans := by
        rintro p q r ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
        exact ⟨h' * h, by rw [h1', h1]; group, by rw [h2', h2]; group⟩ }

variable (G) in
/-- **The commuting pairs of `G` up to simultaneous conjugation**: the homomorphisms `ℤ² → G` up
to conjugation, that is the flat connections on the torus up to gauge. -/
abbrev CommutingPairClass : Type _ :=
  Quotient (conjSetoid G)

instance decidablePredCommute [DecidableEq G] : DecidablePred fun p : G × G ↦ Commute p.1 p.2 :=
  fun p ↦ inferInstanceAs (Decidable (p.1 * p.2 = p.2 * p.1))

/-- The commuting-pair classes of a finite group with decidable equality form a finite type
whose cardinality can be computed. -/
instance [Fintype G] [DecidableEq G] : Fintype (CommutingPairClass G) :=
  @Quotient.fintype _ _ (conjSetoid G) fun p q ↦
    inferInstanceAs (Decidable (∃ h : G, q.val.1 = h * p.val.1 * h⁻¹ ∧ q.val.2 = h * p.val.2 * h⁻¹))

variable [NeZero L]

/-- The class of the windings of a flat configuration. -/
def windingClass (g : {g : (ZMod L × ZMod L) × Bool → G // IsFlat (squareTorusPlaquettes L) g}) :
    CommutingPairClass G :=
  ⟦⟨winding g.val, commute_winding g.property⟩⟧

variable (G L) in
/-- **The gauge orbits of flat configurations on the torus are the commuting pairs up to
simultaneous conjugation.** -/
def flatOrbitEquiv :
    FlatOrbit G (squareTorus L) (squareTorusPlaquettes L) ≃ CommutingPairClass G where
  toFun := Quotient.lift windingClass (by
    rintro g _ ⟨k, hk⟩
    refine Quotient.sound ⟨k (0, 0), ?_, ?_⟩ <;>
      simp only [← hk, winding_gaugeAct])
  invFun := Quotient.lift (fun p ↦ ⟦⟨windingConfig p.val.1 p.val.2,
    isFlat_windingConfig p.property⟩⟧) (by
    rintro p q ⟨h, h1, h2⟩
    refine Quotient.sound ⟨fun _ ↦ h, ?_⟩
    change gaugeAct (fun _ ↦ h) (windingConfig p.val.1 p.val.2) = windingConfig q.val.1 q.val.2
    rw [gaugeAct_const_windingConfig, h1, h2])
  left_inv := by
    refine Quotient.ind fun g ↦ ?_
    refine Quotient.sound ⟨(treeGauge g.val)⁻¹, ?_⟩
    change gaugeAct _ (windingConfig (winding g.val).1 (winding g.val).2) = g.val
    rw [← gaugeAct_treeGauge g.property, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  right_inv := by
    refine Quotient.ind fun p ↦ ?_
    change windingClass _ = _
    simp only [windingClass, winding_windingConfig]

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (G L) in
/-- **The ground-space degeneracy of the quantum double on the torus**: the gauge-invariant
ground space of the magnetic limit of the pure gauge theory of a finite group `G` on the `L × L`
square torus has dimension the number of commuting pairs in `G` up to simultaneous conjugation,
`|Hom(ℤ², G) / G|`, for every `L ≥ 1`. Source: arXiv:1409.3085v2, lines 603–605, for the
identification with the quantum double; the degeneracy itself is Kitaev, Ann. Phys. 303 (2003)
2, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G (squareTorus L) (squareTorusPlaquettes L)) =
      Nat.card (CommutingPairClass G) := by
  rw [GroupElement.finrank_quantumDoubleGroundSpace, Nat.card_congr (flatOrbitEquiv G L)]

end CommutingPairs

section Abelian

variable {A : Type*} [CommGroup A]

variable (A) in
/-- For an abelian group, conjugation is trivial and the commuting-pair classes are the pairs. -/
def commutingPairClassEquivOfComm : CommutingPairClass A ≃ A × A where
  toFun := Quotient.lift (fun p ↦ p.val) (by
    rintro p q ⟨h, h1, h2⟩
    ext <;> simp [h1, h2])
  invFun p := ⟦⟨p, Commute.all _ _⟩⟧
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Fintype A] [DecidableEq A] [NeZero L]

variable (A L) in
/-- **For an abelian group the ground space of the quantum double on the torus has dimension
`|G|²`.** -/
theorem finrank_quantumDoubleGroundSpace_of_comm :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 A (squareTorus L) (squareTorusPlaquettes L)) =
      Fintype.card A ^ 2 := by
  rw [finrank_quantumDoubleGroundSpace, Nat.card_congr (commutingPairClassEquivOfComm A),
    Nat.card_eq_fintype_card, Fintype.card_prod, sq]

variable (L) in
/-- **The toric code**: for `ℤ₂` the ground space of the quantum double on the torus has
dimension four, as in `LGT.Z2.finrank_toricCodeGroundSpace`. -/
theorem finrank_quantumDoubleGroundSpace_units_int :
    Module.finrank 𝕜
      (quantumDoubleGroundSpace 𝕜 ℤˣ (squareTorus L) (squareTorusPlaquettes L)) = 4 := by
  rw [finrank_quantumDoubleGroundSpace_of_comm, Fintype.card_units_int]
  norm_num

end Abelian

end QuantumDouble

end LGT

end
