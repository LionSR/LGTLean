/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.PureGauge.QuantumDoubleTorus
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# The ground-space degeneracy of a finite gauge theory on the hypercubic torus

The pure gauge theory of a finite group `G` on the periodic hypercubic lattice `(ℤ_L)^d`, in its
magnetic limit: the gauge-invariant states fixed by the flatness projector of every plaquette
(`LGT.GroupElement.quantumDoubleGroundSpace`). In three dimensions this is the weak-coupling limit
of the pure gauge part of the cubic-lattice Hamiltonian of arXiv:1804.02082. The dimension is the
number of gauge orbits of flat configurations, and these orbits are the `d`-tuples of pairwise
commuting elements of `G` up to simultaneous conjugation, `Hom(ℤ^d, G) / G`, for every `d` and
every `L ≥ 1`. For an abelian group the dimension is `|G|^d`: eight for the three-dimensional
toric code. By Burnside's lemma the dimension times `|G|` is the number of commuting
`(d + 1)`-tuples, the partition function of the theory of flat connections on the
`(d + 1)`-dimensional torus.

**The proof.** A configuration `g` moves the pairs of a vertex and a group element along the
links: `T_μ (x, u) = (x + μ̂, u g(x, μ))`. The plaquette relations say that the `T_μ` commute with
each other, so that a flat configuration is an action of `ℕ^d` on these pairs, and `T^n (0, 1)` is
the pair of the vertex `n mod L` and the holonomy of any path from the origin to `n` in the
unwrapped lattice. The operators `T_μ^L` multiply `(0, 1)` by the holonomies around the `d`
cycles, which therefore commute. The gauge transformation `x ↦ hol(x)`, with the coordinates of
`x` represented in `{0, …, L - 1}`, brings `g` to the configuration of its windings, which carries
the winding `a_μ` on the links of direction `μ` that end at `x_μ = 0`, and `1` elsewhere. This
replaces the row-by-row argument of `LGTLean/Models/PureGauge/QuantumDoubleTorus.lean`, the case
`d = 2`, and needs no choice of a tree.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
585–601), and lines 603–605: the ground state of the magnetic Hamiltonian of a finite group in
the gauge-invariant sector is that of a quantum double model. The degeneracy on a torus is not
stated there, nor in arXiv:1804.02082, and is proved here. The source uses the name quantum double
in two dimensions; in `d` dimensions the same ground space is that of the theory of flat
connections. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.hypercubicPlaquettes` — the plaquettes `μ < ν` at every vertex.
* `LGT.QuantumDouble.CommutingTuple`, `LGT.QuantumDouble.CommutingTupleClass` — tuples of pairwise
  commuting elements, and their classes under simultaneous conjugation.
* `LGT.QuantumDouble.transport` — the action of `ℕ^d` of a flat configuration.
* `LGT.QuantumDouble.hypercubicWinding` — the holonomies around the `d` cycles.
* `LGT.QuantumDouble.hypercubicFlatOrbitEquiv` — gauge orbits of flat configurations are classes of
  commuting tuples.

## Main results

* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_hypercubic` — the dimension of the
  gauge-invariant ground space is the number of commuting `d`-tuples up to conjugation.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_hypercubic_mul_card` — times `|G|`, it is the
  number of commuting `(d + 1)`-tuples.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_hypercubic_of_comm` — `|G|^d` for an abelian
  group; `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_cubic_units_int` — eight for `ℤ₂` in
  three dimensions.
-/

open LGT.GroupElement

noncomputable section

namespace LGT

namespace QuantumDouble

/-! ### Commuting tuples -/

section CommutingTuple

variable (ι G : Type*) [Group G]

/-- The families of pairwise commuting elements of `G`, that is the homomorphisms `ℤ^ι → G`. -/
def CommutingTuple : Type _ :=
  {a : ι → G // ∀ i j, Commute (a i) (a j)}

instance [Finite ι] [Finite G] : Finite (CommutingTuple ι G) :=
  inferInstanceAs (Finite {a : ι → G // ∀ i j, Commute (a i) (a j)})

variable {ι G} in
@[ext]
theorem CommutingTuple.ext {a b : CommutingTuple ι G} (h : ∀ i, a.1 i = b.1 i) : a = b :=
  Subtype.ext (funext h)

/-- Simultaneous conjugation of commuting families. -/
instance : MulAction (ConjAct G) (CommutingTuple ι G) where
  smul h a := ⟨fun i ↦ h • a.1 i, fun i j ↦ by
    simpa only [ConjAct.smul_def] using (a.2 i j).conj _⟩
  one_smul a := CommutingTuple.ext fun i ↦ one_smul _ (a.1 i)
  mul_smul h h' a := CommutingTuple.ext fun i ↦ mul_smul h h' (a.1 i)

variable {ι G} in
theorem CommutingTuple.smul_apply (h : ConjAct G) (a : CommutingTuple ι G) (i : ι) :
    (h • a).1 i = ConjAct.ofConjAct h * a.1 i * (ConjAct.ofConjAct h)⁻¹ :=
  rfl

/-- **The commuting families up to simultaneous conjugation**, `Hom(ℤ^ι, G) / G`: the flat
connections on the `ι`-dimensional torus up to gauge. -/
abbrev CommutingTupleClass : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (CommutingTuple ι G)

variable {G} in
/-- A commuting `d`-tuple fixed by the conjugation with `h` is a commuting `(d + 1)`-tuple with
first entry `h`. -/
def sigmaFixedByEquiv (d : ℕ) :
    (Σ h : ConjAct G, MulAction.fixedBy (CommutingTuple (Fin d) G) h) ≃
      CommutingTuple (Fin (d + 1)) G where
  toFun p := ⟨Fin.cons (ConjAct.ofConjAct p.1) p.2.1.1, by
    have h : ∀ i, Commute (ConjAct.ofConjAct p.1) (p.2.1.1 i) := fun i ↦ by
      have := congrArg (fun a : CommutingTuple (Fin d) G ↦ a.1 i) p.2.2
      simp only [CommutingTuple.smul_apply] at this
      exact mul_inv_eq_iff_eq_mul.mp this
    refine Fin.cases (Fin.cases (Commute.refl _) fun j ↦ ?_) fun i ↦ Fin.cases ?_ fun j ↦ ?_
    · simpa using h j
    · simpa using (h i).symm
    · simpa using p.2.1.2 i j⟩
  invFun a := ⟨ConjAct.toConjAct (a.1 0), ⟨⟨fun i ↦ a.1 i.succ, fun i j ↦ a.2 _ _⟩, by
    refine CommutingTuple.ext fun i ↦ ?_
    exact mul_inv_eq_iff_eq_mul.mpr (a.2 0 i.succ)⟩⟩
  left_inv p := by
    obtain ⟨h, ⟨a, ha⟩⟩ := p
    rfl
  right_inv a := CommutingTuple.ext fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- **Burnside's lemma for commuting tuples**: the number of classes of commuting `d`-tuples times
`|G|` is the number of commuting `(d + 1)`-tuples. -/
theorem card_commutingTupleClass_mul_card [Finite G] (d : ℕ) :
    Nat.card (CommutingTupleClass (Fin d) G) * Nat.card G =
      Nat.card (CommutingTuple (Fin (d + 1)) G) := by
  rw [← Nat.card_congr (sigmaFixedByEquiv (G := G) d),
    Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup (ConjAct G) _), Nat.card_prod]
  rfl

variable {A : Type*} [CommGroup A]

variable (A) in
/-- For an abelian group every family commutes and conjugation is trivial. -/
def commutingTupleClassEquivOfComm : CommutingTupleClass ι A ≃ (ι → A) where
  toFun := Quotient.lift (fun a ↦ a.1) (by
    rintro a b ⟨h, rfl⟩
    funext i
    simp [CommutingTuple.smul_apply])
  invFun a := ⟦⟨a, fun _ _ ↦ Commute.all _ _⟩⟧
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl

end CommutingTuple

variable {G : Type*} [Group G] {L d : ℕ}

variable (L d) in
/-- **The plaquettes of the hypercubic torus**, one for every vertex and every pair of directions
`μ < ν`, as in `H_B` of arXiv:1804.02082, lines 155 and 253–267. -/
def hypercubicPlaquettes (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 p.2.1.1 p.2.1.2⟩

/-- The relation of a flat plaquette, for every pair of directions. -/
theorem hypercubic_plaquette_relation {g : (Fin d → ZMod L) × Fin d → G}
    (hflat : IsFlat (hypercubicPlaquettes L d) g) (x : Fin d → ZMod L) (μ ν : Fin d) :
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
    (hflat : IsFlat (hypercubicPlaquettes L d) g) (μ ν : Fin d) :
    Commute (shift g μ) (shift g ν) := by
  funext ⟨x, u⟩
  refine Prod.ext (add_right_comm _ _ _) ?_
  change u * g (x, ν) * g (x + Pi.single ν 1, μ) = u * g (x, μ) * g (x + Pi.single μ 1, ν)
  rw [mul_assoc, mul_assoc, hypercubic_plaquette_relation hflat x μ ν]

section Flat

variable {g : (Fin d → ZMod L) × Fin d → G} (hflat : IsFlat (hypercubicPlaquettes L d) g)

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
    IsFlat (hypercubicPlaquettes L d) (tupleConfig a) := by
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
    (hflat : IsFlat (hypercubicPlaquettes L d) g) :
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

/-! ### The degeneracy -/

section Degeneracy

variable [NeZero L]

variable (G L d) in
/-- **The gauge orbits of flat configurations on the hypercubic torus are the commuting `d`-tuples
up to simultaneous conjugation.** -/
def hypercubicFlatOrbitEquiv :
    FlatOrbit G (hypercubicTorus L d) (hypercubicPlaquettes L d) ≃
      CommutingTupleClass (Fin d) G where
  toFun := Quotient.lift
    (fun g ↦ ⟦⟨hypercubicWinding g.1, commute_hypercubicWinding g.2⟩⟧) (by
      rintro g g' ⟨k, hk⟩
      refine Quotient.sound ⟨(ConjAct.toConjAct (k 0))⁻¹, CommutingTuple.ext fun μ ↦ ?_⟩
      change (k 0)⁻¹ * hypercubicWinding g'.1 μ * ((k 0)⁻¹)⁻¹ = hypercubicWinding g.1 μ
      rw [← hk, hypercubicWinding_gaugeAct]
      group)
  invFun := Quotient.lift (fun a ↦ ⟦⟨tupleConfig a.1, isFlat_tupleConfig a.2⟩⟧) (by
    rintro _ a ⟨h, rfl⟩
    refine Quotient.sound ⟨fun _ ↦ (ConjAct.ofConjAct h)⁻¹, ?_⟩
    change gaugeAct (fun _ ↦ (ConjAct.ofConjAct h)⁻¹) (tupleConfig (h • a).1) = tupleConfig a.1
    rw [gaugeAct_const_tupleConfig]
    refine congrArg tupleConfig (funext fun μ ↦ ?_)
    rw [CommutingTuple.smul_apply]
    group)
  left_inv := by
    refine Quotient.ind fun g ↦ ?_
    refine Quotient.sound ⟨(boxGauge g.2)⁻¹, ?_⟩
    change gaugeAct _ (tupleConfig (hypercubicWinding g.1)) = g.1
    rw [← gaugeAct_boxGauge g.2, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  right_inv := by
    refine Quotient.ind fun a ↦ ?_
    refine congrArg (Quotient.mk _) (CommutingTuple.ext fun μ ↦ ?_)
    exact hypercubicWinding_tupleConfig a.1 μ

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (G L d) in
/-- **The ground-space degeneracy on the hypercubic torus**: the gauge-invariant ground space of
the magnetic limit of the pure gauge theory of a finite group `G` on `(ℤ_L)^d` has dimension the
number of `d`-tuples of pairwise commuting elements of `G` up to simultaneous conjugation, for
every `d` and every `L ≥ 1`. Source: arXiv:1409.3085v2, lines 603–605, for the ground space; the
degeneracy is proved here. -/
theorem finrank_quantumDoubleGroundSpace_hypercubic :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (hypercubicTorus L d) (hypercubicPlaquettes L d)) =
      Nat.card (CommutingTupleClass (Fin d) G) := by
  rw [GroupElement.finrank_quantumDoubleGroundSpace,
    Nat.card_congr (hypercubicFlatOrbitEquiv G L d)]

variable (G L d) in
/-- **The degeneracy times the order of the group is the number of commuting `(d + 1)`-tuples.** -/
theorem finrank_quantumDoubleGroundSpace_hypercubic_mul_card :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (hypercubicTorus L d) (hypercubicPlaquettes L d)) *
      Nat.card G = Nat.card (CommutingTuple (Fin (d + 1)) G) := by
  rw [finrank_quantumDoubleGroundSpace_hypercubic, card_commutingTupleClass_mul_card]

variable (L d) in
/-- **For an abelian group the ground space on `(ℤ_L)^d` has dimension `|G|^d`.** -/
theorem finrank_quantumDoubleGroundSpace_hypercubic_of_comm (A : Type*) [CommGroup A] [Fintype A]
    [DecidableEq A] :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 A (hypercubicTorus L d) (hypercubicPlaquettes L d)) =
      Fintype.card A ^ d := by
  rw [finrank_quantumDoubleGroundSpace_hypercubic,
    Nat.card_congr (commutingTupleClassEquivOfComm (Fin d) A), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

variable (L) in
/-- **The three-dimensional toric code**: for `ℤ₂` the gauge-invariant ground space on the cubic
torus has dimension eight. -/
theorem finrank_quantumDoubleGroundSpace_cubic_units_int :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 ℤˣ (hypercubicTorus L 3) (hypercubicPlaquettes L 3)) = 8 := by
  rw [finrank_quantumDoubleGroundSpace_hypercubic_of_comm, Fintype.card_units_int]
  norm_num

end Degeneracy

end QuantumDouble

end LGT
