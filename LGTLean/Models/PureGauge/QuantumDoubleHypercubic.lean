/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleTorus
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.ConjAct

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

**The proof.** The holonomies of a flat configuration around the `d` cycles commute, and a gauge
transformation brings the configuration to that of its windings, which carries the winding `a_μ`
on the links of direction `μ` that end at `x_μ = 0`, and `1` elsewhere
(`LGTLean/Realization/HypercubicWindings.lean`). The argument there, an action of `ℕ^d` by
transport along the links, replaces the row-by-row argument of
`LGTLean/Models/PureGauge/QuantumDoubleTorus.lean`, the case `d = 2`, and needs no choice of a tree.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
586–601), and lines 603–605: the ground state of the magnetic Hamiltonian of a finite group in
the gauge-invariant sector is that of a quantum double model. The degeneracy on a torus is not
stated there, nor in arXiv:1804.02082, and is proved here. The source uses the name quantum double
in two dimensions; in `d` dimensions the same ground space is that of the theory of flat
connections. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.CommutingTuple`, `LGT.QuantumDouble.CommutingTupleClass` — tuples of pairwise
  commuting elements, and their classes under simultaneous conjugation.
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
theorem CommutingTuple.ext {a b : CommutingTuple ι G} (h : ∀ i, a.val i = b.val i) : a = b :=
  Subtype.ext (funext h)

/-- Simultaneous conjugation of commuting families. -/
instance : MulAction (ConjAct G) (CommutingTuple ι G) where
  smul h a := ⟨fun i ↦ h • a.val i, fun i j ↦ by
    simpa only [ConjAct.smul_def] using (a.property i j).conj _⟩
  one_smul a := CommutingTuple.ext fun i ↦ one_smul _ (a.val i)
  mul_smul h h' a := CommutingTuple.ext fun i ↦ mul_smul h h' (a.val i)

variable {ι G} in
theorem CommutingTuple.smul_apply (h : ConjAct G) (a : CommutingTuple ι G) (i : ι) :
    (h • a).val i = ConjAct.ofConjAct h * a.val i * (ConjAct.ofConjAct h)⁻¹ :=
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
  toFun p := ⟨Fin.cons (ConjAct.ofConjAct p.1) p.2.val.val, by
    have h : ∀ i, Commute (ConjAct.ofConjAct p.1) (p.2.val.val i) := fun i ↦ by
      have := congrArg (fun a : CommutingTuple (Fin d) G ↦ a.val i) p.2.property
      simp only [CommutingTuple.smul_apply] at this
      exact mul_inv_eq_iff_eq_mul.mp this
    refine Fin.cases (Fin.cases (Commute.refl _) fun j ↦ ?_) fun i ↦ Fin.cases ?_ fun j ↦ ?_
    · simpa using h j
    · simpa using (h i).symm
    · simpa using p.2.val.property i j⟩
  invFun a := ⟨ConjAct.toConjAct (a.val 0), ⟨⟨fun i ↦ a.val i.succ, fun i j ↦ a.property _ _⟩, by
    refine CommutingTuple.ext fun i ↦ ?_
    exact mul_inv_eq_iff_eq_mul.mpr (a.property 0 i.succ)⟩⟩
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
  toFun := Quotient.lift (fun a ↦ a.val) (by
    rintro a b ⟨h, rfl⟩
    funext i
    simp [CommutingTuple.smul_apply])
  invFun a := ⟦⟨a, fun _ _ ↦ Commute.all _ _⟩⟧
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl

end CommutingTuple

variable {G : Type*} [Group G] {L d : ℕ}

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
    (fun g ↦ ⟦⟨hypercubicWinding g.val, commute_hypercubicWinding g.property⟩⟧) (by
      rintro g g' ⟨k, hk⟩
      refine Quotient.sound ⟨(ConjAct.toConjAct (k 0))⁻¹, CommutingTuple.ext fun μ ↦ ?_⟩
      change (k 0)⁻¹ * hypercubicWinding g'.val μ * ((k 0)⁻¹)⁻¹ = hypercubicWinding g.val μ
      rw [← hk, hypercubicWinding_gaugeAct]
      group)
  invFun := Quotient.lift (fun a ↦ ⟦⟨tupleConfig a.val, isFlat_tupleConfig a.property⟩⟧) (by
    rintro _ a ⟨h, rfl⟩
    refine Quotient.sound ⟨fun _ ↦ (ConjAct.ofConjAct h)⁻¹, ?_⟩
    change gaugeAct (fun _ ↦ (ConjAct.ofConjAct h)⁻¹) (tupleConfig (h • a).val) = tupleConfig a.val
    rw [gaugeAct_const_tupleConfig]
    refine congrArg tupleConfig (funext fun μ ↦ ?_)
    rw [CommutingTuple.smul_apply]
    group)
  left_inv := by
    refine Quotient.ind fun g ↦ ?_
    refine Quotient.sound ⟨(boxGauge g.property)⁻¹, ?_⟩
    change gaugeAct _ (tupleConfig (hypercubicWinding g.val)) = g.val
    rw [← gaugeAct_boxGauge g.property, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  right_inv := by
    refine Quotient.ind fun a ↦ ?_
    refine congrArg (Quotient.mk _) (CommutingTuple.ext fun μ ↦ ?_)
    exact hypercubicWinding_tupleConfig a.val μ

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
