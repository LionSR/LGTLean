/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind

/-!
# Phases of the hopping terms absorbed into the gauge field

Let `z_e` be an element of the gauge group for every link such that `D(z_e⁻¹) = ζ_e` is a scalar:
for example `z_e = ±1` in `U(1)`, in `ℤ_N` with `N` even or in `SU(2)`. The product `T` of the left
translations of the links `e` by `z_e` multiplies the link variables by phases, `T U_e T⁻¹ =
ζ_e U_e`, and commutes with the electric terms and with the matter. So it multiplies the Wilson
line of a path `p` by the product `ζ(p)` of the phases along `p`, and

`T H(β, t) T⁻¹ = H(ζ β, ζ t)`:

the coupling of the plaquette `p` is multiplied by `ζ(p)` and that of the hopping term along the
path `h` by `ζ(h)`. Phases of the hopping terms, such as those of staggered fermions, are therefore
unitarily equivalent to phases of the plaquette terms, on every lattice and for every gauge group
that contains them.

This is not a gauge transformation: `T` changes the Wilson loops unless `ζ` is a pure gauge.

Source of the question: Zohar, Cirac and Reznik, arXiv:1303.5040, lines 1614–1616, on the phases
that the hopping terms need for the Dirac equation; see
`LGTLean/Examples/StaggeredPhases.lean`.

## Main definitions

* `LGT.GaugeSystem.linkTranslation` — the product of the left translations of the links.
* `LGT.GaugeSystem.KogutSusskind.withPhases` — the couplings multiplied by the phases.

## Main results

* `LGT.GaugeSystem.isPhased_linkTranslation_wilsonLine`.
* `LGT.GaugeSystem.KogutSusskind.conj_linkTranslation_fermionicHamiltonian` — phases of the
  hopping terms are equivalent to phases of the plaquettes.
-/

open Matrix

namespace LGT

/-- A scalar matrix lifts to the same scalar matrix. -/
theorem liftMatrix_smul_one {𝕜 : Type*} [CommRing 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Type*) [Ring A] [Algebra 𝕜 A] (c : 𝕜) :
    liftMatrix A (c • (1 : Matrix n n 𝕜)) = c • (1 : Matrix n n A) := by
  ext i j
  by_cases h : i = j <;> simp [liftMatrix, h, Algebra.algebraMap_eq_smul_one]

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- The left translation of the link `e` by `g`, as a unit of the observables. -/
def leftUnit (e : E) (g : G) : 𝒜ˣ :=
  Units.map (S.linkEmb e : AL e →* 𝒜) ((S.link e).left g)

theorem coe_leftUnit (e : E) (g : G) :
    (S.leftUnit e g : 𝒜) = S.linkEmb e ((S.link e).left g) :=
  rfl

variable (z : E → G)

theorem pairwise_commute_leftUnit (s : Set E) :
    s.Pairwise (Function.onFun Commute fun e ↦ S.leftUnit e (z e)) := fun _ _ _ _ h ↦
  Units.ext (S.link_commute h _ _)

variable [Fintype E]

/-- **The product of the left translations of all links `e` by `z e`.** -/
def linkTranslation : 𝒜ˣ :=
  Finset.univ.noncommProd (fun e ↦ S.leftUnit e (z e)) (S.pairwise_commute_leftUnit z _)

/-- An operator commuting with the translations of all links except `e` has under the product the
phase it has under the translation of `e`. -/
theorem isPhased_linkTranslation {X : 𝒜} (e : E) {ζ : 𝕜}
    (h : IsPhased (S.leftUnit e (z e) : 𝒜) ζ X)
    (h' : ∀ e' ≠ e, Commute (S.leftUnit e' (z e') : 𝒜) X) :
    IsPhased (S.linkTranslation z : 𝒜) ζ X := by
  classical
  have hT : S.linkTranslation z = S.leftUnit e (z e) *
      (Finset.univ.erase e).noncommProd (fun e ↦ S.leftUnit e (z e))
        (S.pairwise_commute_leftUnit z _) :=
    (Finset.mul_noncommProd_erase _ (Finset.mem_univ e) _ _).symm
  have hc : Commute (((Finset.univ.erase e).noncommProd (fun e ↦ S.leftUnit e (z e))
      (S.pairwise_commute_leftUnit z _) : 𝒜ˣ) : 𝒜) X := by
    refine Finset.noncommProd_induction _ _ _ (fun u : 𝒜ˣ ↦ Commute (u : 𝒜) X)
      (fun a b ha hb ↦ ?_) (Commute.one_left X) fun e' he' ↦ h' e' (Finset.ne_of_mem_erase he')
    rw [Units.val_mul]
    exact ha.mul_left hb
  rw [hT, Units.val_mul, ← mul_one ζ]
  exact h.mul_left (IsPhased.of_commute hc)

theorem commute_linkTranslation {X : 𝒜} (h : ∀ e, Commute (S.leftUnit e (z e) : 𝒜) X) :
    Commute (S.linkTranslation z : 𝒜) X := by
  refine Finset.noncommProd_induction _ _ _ (fun u : 𝒜ˣ ↦ Commute (u : 𝒜) X)
    (fun a b ha hb ↦ ?_) (Commute.one_left X) fun e _ ↦ h e
  rw [Units.val_mul]
  exact ha.mul_left hb

/-- The translations of the links commute with the matter. -/
theorem commute_linkTranslation_matterEmb (v : V) (a : AM v) :
    Commute (S.linkTranslation z : 𝒜) (S.matterEmb v a) :=
  S.commute_linkTranslation z fun e ↦ S.link_matter_commute e v _ a

/-- The translations of the links commute with the invariant operators of the links. -/
theorem commute_linkTranslation_linkEmb {e : E} {a : AL e} (ha : a ∈ (S.link e).invariants) :
    Commute (S.linkTranslation z : 𝒜) (S.linkEmb e a) :=
  S.commute_linkTranslation z fun e' ↦ by
    by_cases h : e' = e
    · subst h
      exact (((S.link e').mem_invariants_iff.mp ha).1 _).map (S.linkEmb e')
    · exact S.link_commute h _ _

section Phases

variable {z} {ζ : E → 𝕜ˣ} (hz : ∀ e, D (z e)⁻¹ = (ζ e : 𝕜) • (1 : Matrix n n 𝕜))

include hz

omit [Fintype E] in
theorem apply_eq_smul_one (e : E) : D (z e) = ((ζ e)⁻¹ : 𝕜ˣ) • (1 : Matrix n n 𝕜) := by
  have h : D (z e) * D (z e)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [hz, mul_smul_comm, mul_one] at h
  rw [← h, Units.smul_def, smul_smul, Units.inv_mul, one_smul]

omit [Fintype E] in
/-- The translation by `z e` multiplies the link variable by `ζ e`. -/
theorem isPhased_leftUnit_U (e : E) (i j : n) :
    IsPhased (S.leftUnit e (z e) : 𝒜) (ζ e : 𝕜) (S.U e i j) := by
  have h := congrFun (congrFun ((S.link e).left_U (z e)) i) j
  rw [hz, liftMatrix_smul_one, smul_mul_assoc, Matrix.one_mul] at h
  have h' : IsPhased ((S.link e).left (z e) : AL e) (ζ e : 𝕜) ((S.link e).U i j) := by
    rw [IsPhased, ← smul_mul_assoc]
    change conjAlgEquiv 𝕜 _ _ = _ at h
    rw [conjAlgEquiv_apply] at h
    rw [← Matrix.smul_apply, ← h, mul_assoc, Units.inv_mul, mul_one]
  exact h'.map (S.linkEmb e)

omit [Fintype E] in
/-- The translation by `z e` multiplies the reverse link variable by `(ζ e)⁻¹`. -/
theorem isPhased_leftUnit_Urev (e : E) (i j : n) :
    IsPhased (S.leftUnit e (z e) : 𝒜) (((ζ e)⁻¹ : 𝕜ˣ) : 𝕜) (S.Urev e i j) := by
  have h := congrFun (congrFun ((S.link e).left_Urev (z e)) i) j
  rw [apply_eq_smul_one hz, Units.smul_def, liftMatrix_smul_one, mul_smul_comm,
    Matrix.mul_one] at h
  have h' : IsPhased ((S.link e).left (z e) : AL e) (((ζ e)⁻¹ : 𝕜ˣ) : 𝕜) ((S.link e).Urev i j) := by
    rw [IsPhased, ← smul_mul_assoc]
    change conjAlgEquiv 𝕜 _ _ = _ at h
    rw [conjAlgEquiv_apply] at h
    rw [← Matrix.smul_apply, ← h, mul_assoc, Units.inv_mul, mul_one]
  exact h'.map (S.linkEmb e)

/-- **The translations of the links multiply the Wilson line of a path by the product of the
phases along it.** -/
theorem isPhased_linkTranslation_wilsonLine : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    IsPhased (S.linkTranslation z : 𝒜) ((p.holonomy ζ : 𝕜ˣ) : 𝕜) (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, Lattice.Path.holonomy, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact IsPhased.of_commute (Commute.one_right _)
    · exact IsPhased.zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Lattice.Path.holonomy, Units.val_mul, Matrix.mul_apply]
    exact IsPhased.sum _ fun k _ ↦ (S.isPhased_linkTranslation z e (S.isPhased_leftUnit_U hz e i k)
      fun e' h ↦ S.link_commute h _ _).mul (isPhased_linkTranslation_wilsonLine p k j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Lattice.Path.holonomy, Units.val_mul, Matrix.mul_apply]
    exact IsPhased.sum _ fun k _ ↦ (S.isPhased_linkTranslation z e
      (S.isPhased_leftUnit_Urev hz e i k)
      fun e' h ↦ S.link_commute h _ _).mul (isPhased_linkTranslation_wilsonLine p k j)

theorem isPhased_linkTranslation_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsPhased (S.linkTranslation z : 𝒜) ((p.holonomy ζ : 𝕜ˣ) : 𝕜) (S.wilsonLoop p) :=
  IsPhased.sum _ fun i _ ↦ S.isPhased_linkTranslation_wilsonLine hz p i i

/-- **The translations of the links multiply a fermionic hopping term by the product of the phases
along its path.** -/
theorem isPhased_linkTranslation_fermionHopping [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
    {x y : V} (p : Λ.Path x y) :
    IsPhased (S.linkTranslation z : 𝒜) ((p.holonomy ζ : 𝕜ˣ) : 𝕜) (S.fermionHopping τ p) := by
  have hstr : ∀ t, Commute (S.linkTranslation z : 𝒜) (S.jwStringOn τ t) := fun t ↦
    Finset.noncommProd_commute _ _ _ _ fun v _ ↦ S.commute_linkTranslation_matterEmb z v _
  have h := IsPhased.dotProduct_mulVec (𝕜 := 𝕜)
    (fun a ↦ IsPhased.of_commute (𝕜 := 𝕜) ((hstr (Finset.univ.filter (· < x))).mul_right
      (S.commute_linkTranslation_matterEmb z x ((S.matter x).ψdag a))))
    (S.isPhased_linkTranslation_wilsonLine hz p)
    (fun b ↦ IsPhased.of_commute (𝕜 := 𝕜) ((hstr (Finset.univ.filter (· < y))).mul_right
      (S.commute_linkTranslation_matterEmb z y ((S.matter y).ψ b))))
  rw [one_mul, mul_one] at h
  exact h

end Phases

namespace KogutSusskind

variable {S} {P H : Type*} (K : S.KogutSusskind P H) (ζ : E → 𝕜ˣ)

/-- The Hamiltonian `K` with every coupling of a plaquette or of a hopping term multiplied by the
product of the phases `ζ` along its path. -/
def withPhases : S.KogutSusskind P H where
  electric := K.electric
  electric_mem := K.electric_mem
  mass := K.mass
  mass_mem := K.mass_mem
  plaquette := K.plaquette
  plaquetteCoupling p := (((K.plaquette p).2.holonomy ζ : 𝕜ˣ) : 𝕜) * K.plaquetteCoupling p
  hop := K.hop
  hopCoupling h := (((K.hop h).2.2.holonomy ζ : 𝕜ˣ) : 𝕜) * K.hopCoupling h

variable {ζ} {z : E → G} [LinearOrder V] [Fintype V] [Fintype P] [Fintype H]

/-- **Phases of the hopping terms are equivalent to phases of the plaquettes**: if `D(z_e⁻¹)` is
the scalar `ζ_e`, the translations of the links by `z_e` conjugate the Kogut–Susskind Hamiltonian
with fermionic matter to the one whose plaquette and hopping couplings are multiplied by the
products of the phases along their paths. -/
theorem conj_linkTranslation_fermionicHamiltonian
    (hz : ∀ e, D (z e)⁻¹ = (ζ e : 𝕜) • (1 : Matrix n n 𝕜)) (τ : ∀ v, AM v) :
    conjAlgEquiv 𝕜 (S.linkTranslation z) (K.fermionicHamiltonian τ) =
      (K.withPhases ζ).fermionicHamiltonian τ := by
  simp only [fermionicHamiltonian_eq, map_add, map_sum, map_smul]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦
      conjAlgEquiv_apply_of_commute (S.commute_linkTranslation_linkEmb z (K.electric_mem e))
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦
      conjAlgEquiv_apply_of_commute (S.commute_linkTranslation_matterEmb z v _)
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [conjAlgEquiv_apply, (S.isPhased_linkTranslation_wilsonLoop hz _).conj_eq, smul_smul,
      mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [conjAlgEquiv_apply, (S.isPhased_linkTranslation_fermionHopping hz τ _).conj_eq, smul_smul,
      mul_comm]
    rfl

end KogutSusskind

end GaugeSystem

end LGT
