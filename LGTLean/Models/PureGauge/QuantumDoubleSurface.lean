/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SurfacePolygon
import LGTLean.Models.PureGauge.QuantumDoubleTorus
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PresentedGroup

/-!
# The ground-space degeneracy of the quantum double on a surface of genus `n`

The pure gauge theory of a finite group `G` on the one-vertex cellulation of the closed orientable
surface `Σ_n` of genus `n` (`LGT.surfacePolygon`): one vertex, `2n` links `a₁, b₁, …, a_n, b_n`
and one plaquette, the `4n`-gon with boundary `a₁ b₁ a₁⁻¹ b₁⁻¹ ⋯ a_n b_n a_n⁻¹ b_n⁻¹`. By
`LGT.GroupElement.finrank_quantumDoubleGroundSpace` the dimension of the gauge-invariant ground
space of the quantum double is the number of gauge orbits of flat configurations. A configuration
is a `2n`-tuple `(a₁, b₁, …, a_n, b_n)` of elements of `G`; it is flat when
`∏ᵢ ⁅aᵢ, bᵢ⁆ = 1`, and a gauge transformation, a single element of `G` at the one vertex,
conjugates the tuple. So the ground space has dimension the number of `2n`-tuples with
`∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to simultaneous conjugation, that is `|Hom(π₁(Σ_n), G) / G|`, with
`π₁(Σ_n) = ⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩` (`LGT.QuantumDouble.SurfaceGroup`).

For genus one this is the number of commuting pairs up to conjugation, as on the `L × L` square
torus (`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace`): the one-vertex torus and the square
torus have ground spaces of the same dimension. For an abelian group the dimension is `|G|^{2n}`,
`4ⁿ` for `ℤ₂`, the toric code on a surface of genus `n`; for the sphere it is one.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
585–601), and lines 603–605: the ground state of the magnetic Hamiltonian of a finite group in
the gauge-invariant sector is that of Kitaev's quantum double model. The degeneracy on a surface
of genus `n` is not stated in the source; the classical reference is A. Yu. Kitaev,
*Fault-tolerant quantum computation by anyons*, Ann. Phys. 303 (2003) 2, Sections 4–5, where the
ground space on a closed surface is described by flat connections up to gauge. Here it is proved
for the one-vertex cellulation.

**Scope restriction (one-vertex cellulation):** the degeneracy on a surface of genus `n` is
computed here for the minimal cellulation by the `4n`-gon. On every connected lattice with a
spanning tree it is `|Hom(π₁, G) / G|` for the fundamental group of the lattice with its
plaquettes (`LGTLean/Models/PureGauge/QuantumDoubleGeneral.lean`), and this group is unchanged
by the subdivision of a plaquette by a diagonal and, in genus one, by the refinement to the
`L × L` square torus; its identification with the surface group for an arbitrary cellulation of
the surface of genus `n` is not proved. See `docs/paper-gaps/qd_torus_scope.tex`.

## Main definitions

* `LGT.QuantumDouble.surfaceRelator` — the product `∏ᵢ ⁅aᵢ, bᵢ⁆` of a `2n`-tuple.
* `LGT.QuantumDouble.SurfaceRepClass` — the `2n`-tuples with `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to
  simultaneous conjugation.
* `LGT.QuantumDouble.SurfaceGroup` — the fundamental group of the surface of genus `n`, by its
  standard presentation.
* `LGT.QuantumDouble.HomConjClass` — the homomorphisms between two groups up to conjugation.
* `LGT.QuantumDouble.surfaceFlatOrbitEquiv` — the gauge orbits of flat configurations are the
  classes of `2n`-tuples.

## Main results

* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface` — the ground space of the quantum
  double on the surface of genus `n` has dimension the number of `2n`-tuples with
  `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to simultaneous conjugation.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass` — that is,
  `|Hom(π₁(Σ_n), G) / G|`.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_one` — in genus one, the dimension
  on the `L × L` square torus.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_zero` — one on the sphere.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_of_comm` — `|G|^{2n}` for an
  abelian group; `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_units_int` — `4ⁿ`
  for `ℤ₂`.
-/

open LGT.GroupElement
open scoped commutatorElement

noncomputable section

namespace LGT

namespace QuantumDouble

variable {G : Type*} [Group G] {n : ℕ}

/-! ### Tuples and their relator -/

section Tuples

/-- The relator `∏ᵢ ⁅aᵢ, bᵢ⁆` of a `2n`-tuple `(a₁, b₁, …, a_n, b_n)`, written as the family of
pairs `i ↦ (aᵢ, bᵢ)`. -/
def surfaceRelator (x : Fin n → G × G) : G :=
  (List.ofFn fun i ↦ ⁅(x i).1, (x i).2⁆).prod

/-- Simultaneous conjugation of a `2n`-tuple by `k`. -/
def conjTuple (k : G) (x : Fin n → G × G) : Fin n → G × G :=
  fun i ↦ (k * (x i).1 * k⁻¹, k * (x i).2 * k⁻¹)

theorem conjTuple_one (x : Fin n → G × G) : conjTuple 1 x = x := by
  funext i
  simp [conjTuple]

theorem conjTuple_conjTuple (k k' : G) (x : Fin n → G × G) :
    conjTuple k (conjTuple k' x) = conjTuple (k * k') x := by
  funext i
  simp only [conjTuple, mul_inv_rev, mul_assoc]

/-- The relator of a conjugated tuple is the conjugated relator. -/
theorem surfaceRelator_conjTuple (k : G) (x : Fin n → G × G) :
    surfaceRelator (conjTuple k x) = k * surfaceRelator x * k⁻¹ := by
  have h : ∀ a b : G, ⁅k * a * k⁻¹, k * b * k⁻¹⁆ = MulAut.conj k ⁅a, b⁆ := fun a b ↦ by
    rw [map_commutatorElement, MulAut.conj_apply, MulAut.conj_apply]
  simp only [surfaceRelator, conjTuple, h]
  rw [← MulAut.conj_apply k (List.ofFn _).prod, map_list_prod, List.map_ofFn]
  rfl

variable (G n) in
/-- Simultaneous conjugation of the `2n`-tuples whose relator is trivial. -/
def surfaceConjSetoid : Setoid {x : Fin n → G × G // surfaceRelator x = 1} where
  r x y := ∃ k : G, conjTuple k x.1 = y.1
  iseqv :=
    { refl x := ⟨1, conjTuple_one x.1⟩
      symm := by
        rintro x y ⟨k, hk⟩
        exact ⟨k⁻¹, by rw [← hk, conjTuple_conjTuple, inv_mul_cancel, conjTuple_one]⟩
      trans := by
        rintro x y z ⟨k, hk⟩ ⟨k', hk'⟩
        exact ⟨k' * k, by rw [← conjTuple_conjTuple, hk, hk']⟩ }

variable (G n) in
/-- **The `2n`-tuples `(a₁, b₁, …, a_n, b_n)` with `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to simultaneous
conjugation**: the homomorphisms from the fundamental group of the surface of genus `n` to `G` up
to conjugation (`LGT.QuantumDouble.surfaceRepClassEquivHomConjClass`), that is the flat
connections on the surface up to gauge. -/
abbrev SurfaceRepClass : Type _ :=
  Quotient (surfaceConjSetoid G n)

/-- The classes of `2n`-tuples of a finite group with decidable equality form a finite type
whose cardinality can be computed. -/
instance [Fintype G] [DecidableEq G] : Fintype (SurfaceRepClass G n) :=
  @Quotient.fintype _ _ (surfaceConjSetoid G n) fun x y ↦
    inferInstanceAs (Decidable (∃ k : G, conjTuple k x.1 = y.1))

variable (G n) in
/-- **Burnside's count of the classes of `2n`-tuples**: `|G|` times the number of classes is the
number of pairs of an element `k` and a tuple with trivial relator which commutes with `k`. -/
theorem card_surfaceRepClass_mul_card [Fintype G] [DecidableEq G] :
    Nat.card (SurfaceRepClass G n) * Fintype.card G =
      ∑ k : G, Fintype.card {x : Fin n → G × G // surfaceRelator x = 1 ∧ conjTuple k x = x} := by
  classical
  let act : MulAction G {x : Fin n → G × G // surfaceRelator x = 1} :=
    { smul k x := ⟨conjTuple k x.1, by rw [surfaceRelator_conjTuple, x.2, mul_one, mul_inv_cancel]⟩
      one_smul x := Subtype.ext (conjTuple_one x.1)
      mul_smul k k' x := Subtype.ext (conjTuple_conjTuple k k' x.1).symm }
  have e : SurfaceRepClass G n ≃
      MulAction.orbitRel.Quotient G {x : Fin n → G × G // surfaceRelator x = 1} :=
    Quotient.congr (Equiv.refl _) fun x y ↦
      ⟨fun h ↦ let ⟨k, hk⟩ := (surfaceConjSetoid G n).symm h; ⟨k, Subtype.ext hk⟩,
        fun ⟨k, hk⟩ ↦ (surfaceConjSetoid G n).symm ⟨k, congrArg Subtype.val hk⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  exact Fintype.sum_congr _ _ fun k ↦ Fintype.card_congr <|
    (Equiv.subtypeEquivRight fun x ↦ Subtype.ext_iff).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun x ↦ conjTuple k x = x)

end Tuples

/-! ### Configurations on the polygon -/

section Polygon

/-- The `2n`-tuple of a configuration on the polygon: `aᵢ = g (i, false)`, `bᵢ = g (i, true)`. -/
def toTuple (g : Fin n × Bool → G) : Fin n → G × G :=
  fun i ↦ (g (i, false), g (i, true))

/-- The configuration on the polygon of a `2n`-tuple. -/
def ofTuple (x : Fin n → G × G) : Fin n × Bool → G :=
  fun e ↦ bif e.2 then (x e.1).2 else (x e.1).1

omit [Group G] in
@[simp]
theorem toTuple_ofTuple (x : Fin n → G × G) : toTuple (ofTuple x) = x :=
  rfl

omit [Group G] in
@[simp]
theorem ofTuple_toTuple (g : Fin n × Bool → G) : ofTuple (toTuple g) = g := by
  funext ⟨i, b⟩
  cases b <;> rfl

/-- **A configuration on the polygon is flat exactly when the relator of its tuple is
trivial.** -/
theorem isFlat_surfacePlaquettes_iff (g : Fin n × Bool → G) :
    IsFlat (surfacePlaquettes n) g ↔ surfaceRelator (toTuple g) = 1 := by
  have h : (surfacePlaquette n).holonomy g = surfaceRelator (toTuple g) :=
    holonomy_surfacePlaquette g
  exact ⟨fun hg ↦ h ▸ hg (), fun hg _ ↦ h ▸ hg⟩

/-- A gauge transformation conjugates the tuple of a configuration by its value at the one
vertex. -/
theorem toTuple_gaugeAct (k : Unit → G) (g : Fin n × Bool → G) :
    toTuple (gaugeAct (Λ := surfacePolygon n) k g) = conjTuple (k ()) (toTuple g) :=
  rfl

theorem gaugeAct_ofTuple (k : G) (x : Fin n → G × G) :
    gaugeAct (Λ := surfacePolygon n) (fun _ ↦ k) (ofTuple x) = ofTuple (conjTuple k x) := by
  funext ⟨i, b⟩
  cases b <;> rfl

variable (G n) in
/-- **The gauge orbits of flat configurations on the surface of genus `n` are the `2n`-tuples
with `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to simultaneous conjugation.** -/
def surfaceFlatOrbitEquiv :
    FlatOrbit G (surfacePolygon n) (surfacePlaquettes n) ≃ SurfaceRepClass G n where
  toFun := Quotient.lift
    (fun g ↦ ⟦⟨toTuple g.1, (isFlat_surfacePlaquettes_iff g.1).1 g.2⟩⟧) (by
      rintro g g' ⟨k, hk⟩
      exact Quotient.sound ⟨k (), by rw [← toTuple_gaugeAct, hk]⟩)
  invFun := Quotient.lift
    (fun x ↦ ⟦⟨ofTuple x.1,
      (isFlat_surfacePlaquettes_iff _).2 (by rw [toTuple_ofTuple]; exact x.2)⟩⟧)
    (by
      rintro x y ⟨k, hk⟩
      refine Quotient.sound ⟨fun _ ↦ k, ?_⟩
      change gaugeAct _ (ofTuple x.1) = ofTuple y.1
      rw [gaugeAct_ofTuple, hk])
  left_inv := by
    refine Quotient.ind fun g ↦ Quotient.sound ⟨1, ?_⟩
    change gaugeAct 1 (ofTuple (toTuple g.1)) = g.1
    rw [gaugeAct_one, ofTuple_toTuple]
  right_inv := Quotient.ind fun _ ↦ rfl

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (G n) in
/-- **The ground-space degeneracy of the quantum double on the closed orientable surface of genus
`n`**: on the one-vertex cellulation by the `4n`-gon, the gauge-invariant ground space of the
magnetic limit of the pure gauge theory of a finite group `G` has dimension the number of
`2n`-tuples `(a₁, b₁, …, a_n, b_n)` with `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` up to simultaneous conjugation.
Source: arXiv:1409.3085v2, lines 603–605, for the identification with the quantum double; the
degeneracy itself is Kitaev, Ann. Phys. 303 (2003) 2, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace_surface :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (surfacePolygon n) (surfacePlaquettes n)) =
      Nat.card (SurfaceRepClass G n) := by
  rw [GroupElement.finrank_quantumDoubleGroundSpace, Nat.card_congr (surfaceFlatOrbitEquiv G n)]

end Polygon

/-! ### The fundamental group -/

section FundamentalGroup

variable (n) in
/-- The relator `∏ᵢ [aᵢ, bᵢ]` of the fundamental group of the surface of genus `n`, in the free
group on `a₁, b₁, …, a_n, b_n`, with `aᵢ = (i, false)` and `bᵢ = (i, true)`. -/
def surfaceWord : FreeGroup (Fin n × Bool) :=
  (List.ofFn fun i ↦ ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

variable (n) in
/-- **The fundamental group of the closed orientable surface of genus `n`**, by its standard
presentation `⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`. -/
abbrev SurfaceGroup : Type :=
  PresentedGroup {surfaceWord n}

theorem lift_surfaceWord (f : Fin n × Bool → G) :
    FreeGroup.lift f (surfaceWord n) = surfaceRelator (toTuple f) := by
  simp only [surfaceWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, FreeGroup.lift_apply_of]
  rfl

variable (Γ G) in
/-- Conjugation of homomorphisms `Γ →* G` by elements of `G`. -/
def homConjSetoid (Γ : Type*) [Group Γ] : Setoid (Γ →* G) where
  r φ ψ := ∃ k : G, (MulAut.conj k).toMonoidHom.comp φ = ψ
  iseqv :=
    { refl φ := ⟨1, by ext; simp⟩
      symm := by
        rintro φ ψ ⟨k, rfl⟩
        exact ⟨k⁻¹, by ext; simp [mul_assoc]⟩
      trans := by
        rintro φ ψ χ ⟨k, rfl⟩ ⟨k', rfl⟩
        exact ⟨k' * k, by ext; simp [mul_assoc]⟩ }

variable (G) in
/-- **The homomorphisms from `Γ` to `G` up to conjugation by `G`**, `Hom(Γ, G) / G`. -/
abbrev HomConjClass (Γ : Type*) [Group Γ] : Type _ :=
  Quotient (homConjSetoid G Γ)

theorem surfaceRelator_toTuple_comp_of (φ : SurfaceGroup n →* G) :
    surfaceRelator (toTuple fun e ↦ φ (PresentedGroup.of e)) = 1 := by
  rw [← lift_surfaceWord]
  have h : FreeGroup.lift (fun e ↦ φ (PresentedGroup.of e)) = φ.comp (PresentedGroup.mk _) :=
    FreeGroup.ext_hom _ _ fun e ↦ by simp [PresentedGroup.of]
  rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]

variable (G n) in
/-- **The `2n`-tuples with `∏ᵢ ⁅aᵢ, bᵢ⁆ = 1` are the homomorphisms from the fundamental group of
the surface of genus `n`**: a homomorphism is determined by the images of the generators, which
satisfy the relator. -/
def surfaceTupleEquivHom :
    {x : Fin n → G × G // surfaceRelator x = 1} ≃ (SurfaceGroup n →* G) where
  toFun x := PresentedGroup.toGroup (f := ofTuple x.1) fun r hr ↦ by
    rw [Set.mem_singleton_iff.1 hr, lift_surfaceWord, toTuple_ofTuple]
    exact x.2
  invFun φ := ⟨toTuple fun e ↦ φ (PresentedGroup.of e), surfaceRelator_toTuple_comp_of φ⟩
  left_inv x := Subtype.ext (funext fun i ↦ by simp [toTuple, ofTuple])
  right_inv φ := PresentedGroup.ext fun ⟨i, b⟩ ↦ by
    cases b <;> simp

variable (G n) in
/-- **The classes of `2n`-tuples are the homomorphisms from the fundamental group of the surface
of genus `n` up to conjugation**, `Hom(π₁(Σ_n), G) / G`. -/
def surfaceRepClassEquivHomConjClass : SurfaceRepClass G n ≃ HomConjClass G (SurfaceGroup n) :=
  Quotient.congr (surfaceTupleEquivHom G n) fun x y ↦ by
    refine exists_congr fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine PresentedGroup.ext fun ⟨i, b⟩ ↦ ?_
      have hi := congrFun h i
      cases b
      · simpa [surfaceTupleEquivHom, conjTuple, ofTuple] using congrArg Prod.fst hi
      · simpa [surfaceTupleEquivHom, conjTuple, ofTuple] using congrArg Prod.snd hi
    · funext i
      have h1 := congrArg (fun φ : SurfaceGroup n →* G ↦ φ (PresentedGroup.of (i, false))) h
      have h2 := congrArg (fun φ : SurfaceGroup n →* G ↦ φ (PresentedGroup.of (i, true))) h
      simp only [surfaceTupleEquivHom, Equiv.coe_fn_mk, MonoidHom.comp_apply,
        PresentedGroup.toGroup.of, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1 h2
      exact Prod.ext h1 h2

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (G n) in
/-- **The ground-space degeneracy of the quantum double on the surface of genus `n` is
`|Hom(π₁(Σ_n), G) / G|`**, on the one-vertex cellulation. Source: arXiv:1409.3085v2, lines
603–605, for the identification with the quantum double; the degeneracy is Kitaev, Ann. Phys. 303
(2003) 2, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (surfacePolygon n) (surfacePlaquettes n)) =
      Nat.card (HomConjClass G (SurfaceGroup n)) := by
  rw [finrank_quantumDoubleGroundSpace_surface,
    Nat.card_congr (surfaceRepClassEquivHomConjClass G n)]

end FundamentalGroup

/-! ### Genus zero and one -/

section LowGenus

theorem surfaceRelator_zero (x : Fin 0 → G × G) : surfaceRelator x = 1 := by
  simp [surfaceRelator]

theorem surfaceRelator_one (x : Fin 1 → G × G) : surfaceRelator x = ⁅(x 0).1, (x 0).2⁆ := by
  simp [surfaceRelator]

variable (G) in
/-- **In genus one, the classes of tuples are the commuting pairs up to conjugation**, those of the
square torus. -/
def surfaceRepClassOneEquiv : SurfaceRepClass G 1 ≃ CommutingPairClass G :=
  Quotient.congr
    ((Equiv.funUnique (Fin 1) (G × G)).subtypeEquiv fun x ↦ by
      rw [surfaceRelator_one, commutatorElement_eq_one_iff_commute]
      rfl)
    fun x y ↦ by
      refine exists_congr fun k ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 := congrFun h 0
        exact ⟨(congrArg Prod.fst h0).symm, (congrArg Prod.snd h0).symm⟩
      · funext i
        rw [Fin.fin_one_eq_zero i]
        exact Prod.ext h.1.symm h.2.symm

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (G) in
/-- **In genus one the one-vertex cellulation and the `L × L` square torus have ground spaces of
the same dimension**, the number of commuting pairs up to conjugation. -/
theorem finrank_quantumDoubleGroundSpace_surface_one (L : ℕ) [NeZero L] :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (surfacePolygon 1) (surfacePlaquettes 1)) =
      Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (squareTorus L) (squareTorusPlaquettes L)) := by
  rw [finrank_quantumDoubleGroundSpace_surface, finrank_quantumDoubleGroundSpace,
    Nat.card_congr (surfaceRepClassOneEquiv G)]

variable (G) in
/-- **On the sphere the ground space of the quantum double is one-dimensional.** -/
theorem finrank_quantumDoubleGroundSpace_surface_zero :
    Module.finrank 𝕜
      (quantumDoubleGroundSpace 𝕜 G (surfacePolygon 0) (surfacePlaquettes 0)) = 1 := by
  rw [finrank_quantumDoubleGroundSpace_surface, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟦⟨fun i ↦ i.elim0, surfaceRelator_zero _⟩⟧⟩⟩
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound ⟨1, funext fun i ↦ i.elim0⟩

end LowGenus

/-! ### Abelian groups -/

section Abelian

variable {A : Type*} [CommGroup A]

theorem surfaceRelator_of_comm (x : Fin n → A × A) : surfaceRelator x = 1 := by
  have h : ∀ a b : A, ⁅a, b⁆ = 1 := fun a b ↦ by
    rw [commutatorElement_def, mul_inv_cancel_comm, mul_inv_cancel]
  simp [surfaceRelator, h]

variable (A n) in
/-- For an abelian group every tuple has trivial relator and conjugation is trivial: the classes
of tuples are the tuples. -/
def surfaceRepClassEquivOfComm : SurfaceRepClass A n ≃ (Fin n → A × A) where
  toFun := Quotient.lift (fun x ↦ x.1) (by
    rintro x y ⟨k, hk⟩
    rw [← hk]
    funext i
    simp [conjTuple])
  invFun x := ⟦⟨x, surfaceRelator_of_comm x⟩⟧
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Fintype A] [DecidableEq A]

variable (A n) in
/-- **For an abelian group the ground space of the quantum double on the surface of genus `n` has
dimension `|G|^{2n}`.** -/
theorem finrank_quantumDoubleGroundSpace_surface_of_comm :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 A (surfacePolygon n) (surfacePlaquettes n)) =
      Fintype.card A ^ (2 * n) := by
  rw [finrank_quantumDoubleGroundSpace_surface,
    Nat.card_congr (surfaceRepClassEquivOfComm (A := A) (n := n)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul,
    sq]

variable (n) in
/-- **The toric code on a surface of genus `n`**: for `ℤ₂` the ground space of the quantum double
has dimension `4ⁿ`. -/
theorem finrank_quantumDoubleGroundSpace_surface_units_int :
    Module.finrank 𝕜
      (quantumDoubleGroundSpace 𝕜 ℤˣ (surfacePolygon n) (surfacePlaquettes n)) = 4 ^ n := by
  rw [finrank_quantumDoubleGroundSpace_surface_of_comm, Fintype.card_units_int, pow_mul]
  norm_num

end Abelian

end QuantumDouble

end LGT

end
