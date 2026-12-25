/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SignDressing
import LGTLean.Models.YangMills.FermionSpectrum
import LGTLean.Models.YangMills.MatterSites

/-!
# Fermions coupled to a compact gauge group: the terms after the elimination of the strings

This file applies `LGTLean/Gauge/SignDressing.lean` to the gauge theory on the sites `E ⊕ V`
(`LGTLean/Models/YangMills/MatterSites.lean`). The fermions are those of the library: the operators
`LGT.GaugeSystem.jwAnnihilation` and `LGT.GaugeSystem.jwCreation` with Jordan–Wigner strings, which
satisfy the canonical anticommutation relations at all vertices
(`LGT.GaugeSystem.jwAnnihilation_jwCreation`), and the hopping term
`LGT.GaugeSystem.fermionHopping`.

Let `W` be the sign `LGT.GaugeSystem.interlacingSign` and `𝒢_e` the gauge transformation by the
parity element at the vertices in the interval of `e`. The operators

`W tr U_p W` and `W (ψ†_x U_e ψ_y) W 𝒢_e`

are terms made of operators on single sites (`LGT.LocalCutoff.IsSiteTerm`), with the norm and the
number of products of the terms without fermions. They act on the links that touch the plaquette, or
the link `e`. On gauge-invariant states `𝒢_e` is one.

## Main results

* `LGT.YangMills.MatterSites.isSiteTerm_dressedLoop`,
  `LGT.YangMills.MatterSites.isSiteTerm_dressedHopping`.
* `LGT.YangMills.MatterSites.signL2_isometry`, `LGT.YangMills.MatterSites.signL2_signL2`,
  `LGT.YangMills.MatterSites.cut_signL2`: `W` is a unitary involution on `ℓ²` that commutes with
  the energies of the sites.
-/

open ManyBody MeasureTheory LGT.LocalCutoff
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ManyBody

/-- **Canonical fermions have a defect**: `ψ† ψ + ψ ψ† = 1`. -/
theorem HasDefect.of_car {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
    {A A' : Module.End ℂ M} (h : IsAdjoint b A A') (hc : A' * A + A * A' = 1) :
    HasDefect b A A' :=
  ⟨h, 1, fun _ ↦ A', fun _ ↦ A, fun _ ↦ h.symm, by rwa [Fintype.sum_unique]⟩

/-- A self-adjoint involution has a defect, zero. -/
theorem HasDefect.of_involution {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Module.End ℂ M} (h : IsAdjoint b A A) (hc : A * A = 1) :
    HasDefect b A A :=
  ⟨h, 0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simpa using hc⟩

/-- A multiple by a number of modulus at most one. -/
theorem IsProductSum.smul {𝔼 κ : Type*} [Fintype 𝔼] {S : Finset 𝔼}
    {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {N : ℕ} (h : IsProductSum S A N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    IsProductSum S (z • A) N := by
  refine ⟨?_, (h.hasSiteProducts_smul z).mono subset_rfl hz le_rfl⟩
  obtain ⟨⟨C, hC, h1⟩, -⟩ := h
  exact ⟨‖z‖ * C, by positivity, h1.smul z⟩

/-- The sign of a set of pairs of commuting self-adjoint operators is self-adjoint. -/
theorem isAdjoint_pairSign {κ M E : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
    {P : E → Module.End ℂ M} (hc : ∀ e e', Commute (P e) (P e'))
    (h : ∀ e, IsAdjoint b (P e) (P e)) (s : Finset (Sym2 E)) :
    IsAdjoint b (pairSign ℂ hc s) (pairSign ℂ hc s) := by
  classical
  have h2 : ∀ p, IsAdjoint b (pairSignFactor ℂ hc p) (pairSignFactor ℂ hc p) := fun p ↦ by
    induction p with
    | _ e e' =>
      have h3 := (h e).mul (h e')
      rw [(hc e' e).eq] at h3
      have h4 := (((IsAdjoint.one.add (h e)).add (h e')).add (h3.smul (-1))).smul (⅟2 : ℂ)
      rwa [show star (⅟2 : ℂ) = ⅟2 by simp, show star (-1 : ℂ) = -1 by simp, neg_one_smul,
        ← sub_eq_add_neg] at h4
  induction s using Finset.induction_on with
  | empty => rw [pairSign_empty]; exact .one
  | insert p s hp ih =>
    have h3 : Commute (pairSign ℂ hc s) (pairSignFactor ℂ hc p) :=
      commute_pairSignFactor ℂ hc fun _ _ ↦ (commute_pairSign ℂ hc fun _ _ _ _ ↦ hc _ _).symm
    have h4 := (h2 p).mul ih
    rw [h3.eq] at h4
    rwa [pairSign_insert ℂ hc hp]

end ManyBody

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### Links that touch -/

section Touching

variable {V E : Type*} [DecidableEq V] [Fintype E] {Λ : Lattice V E}

/-- The links that touch a set of links. -/
def _root_.LGT.Lattice.touching (Λ : Lattice V E) (s : Finset E) : Finset E :=
  Finset.univ.filter fun e' ↦ ∃ e ∈ s, Λ.Touches e e'

theorem _root_.LGT.Lattice.mem_touching {s : Finset E} {e' : E} :
    e' ∈ Λ.touching s ↔ ∃ e ∈ s, Λ.Touches e e' := by
  simp [Lattice.touching]

theorem _root_.LGT.Lattice.subset_touching (s : Finset E) : s ⊆ Λ.touching s := fun e he ↦
  Lattice.mem_touching.2 ⟨e, he, Λ.touches_self e⟩

/-- The sites of a dressed hopping term: the ends of the link and the links that touch it. -/
def dressedHopSites (Λ : Lattice V E) (e : E) : Finset (E ⊕ V) :=
  (Λ.touching {e}).disjSum {Λ.src e, Λ.dst e}

end Touching

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [LinearOrder V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {z : G} {c : V → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

variable (bm Λ matter τ z c) in
/-- **Canonical fermions with a parity element of the gauge group.** The matter at every vertex has
the canonical anticommutation relations, `ψ†_a` is the adjoint of `ψ_a`, the parity `τ_v` is
self-adjoint, and a central element `z` of the group with `z² = 1` and `D(z) = -1` acts on the
matter at `v` as `c_v τ_v`, `c_v = ±1`. -/
structure IsFermionic : Prop where
  /-- The element is central. -/
  mem_center : z ∈ Subgroup.center G
  /-- The element has order two. -/
  mul_self : z * z = 1
  /-- It acts as `-1` in the representation of the link variable. -/
  neg_one : D z = -1
  /-- The action on the matter. -/
  charge : ∀ v, ((matter v).charge z : Module.End ℂ Mm) = c v • τ v
  /-- The constants are signs. -/
  sign_mul_self : ∀ v, c v * c v = 1
  /-- The string elements are fermion parities. -/
  string : ∀ v, (matter v).IsJWString (τ v)
  /-- The canonical anticommutation relations. -/
  car : ∀ v, (matter v).IsCAR
  /-- The creation operators are the adjoints of the annihilation operators. -/
  isAdjoint : ∀ v a, IsAdjoint bm ((matter v).ψ a) ((matter v).ψdag a)
  /-- The parities are self-adjoint. -/
  isAdjoint_string : ∀ v, IsAdjoint bm (τ v) (τ v)

namespace IsFermionic

variable (h : IsFermionic bm matter τ z c)

include h

omit [LinearOrder V] [Fintype V] in
/-- Canonical fermions with a unitary action of the gauge group are unitary matter. -/
theorem isUnitaryMatter (v : V)
    (hg : ∀ g, IsAdjoint bm ((matter v).charge g).val ((matter v).charge g⁻¹).val) :
    IsUnitaryMatter bm (matter v) := by
  have h1 : ∀ a, (matter v).ψ a * (matter v).ψdag a + (matter v).ψdag a * (matter v).ψ a = 1 :=
    fun a ↦ by simpa using (h.car v).ψ_ψdag a a
  exact ⟨hg, fun a ↦ .of_car (h.isAdjoint v a) (by rw [add_comm]; exact h1 a),
    fun a ↦ .of_car (h.isAdjoint v a).symm (h1 a)⟩

omit [Fintype V] [Fintype E] in
theorem isParityElement : (𝐒).IsParityElement τ z c where
  mem_center := h.mem_center
  mul_self := h.mul_self
  neg_one := h.neg_one
  right_eq_left _ := by
    refine Units.ext (LinearMap.ext fun f ↦ RepFunctions.ext fun x ↦ ?_)
    change f.val (x * z) = f.val (z⁻¹ * x)
    rw [inv_eq_of_mul_eq_one_right h.mul_self, Subgroup.mem_center_iff.1 h.mem_center x]
  charge := h.charge
  sign_mul_self := h.sign_mul_self
  string := h.string

omit [Fintype V] [Fintype E] in
theorem isUnitary {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) :
    (𝐒).IsUnitary τ (configBasisL2 (E ⊕ V) (κ × m)) where
  link_adjoint e i j := isAdjoint_linkAlg e (hU.isAdjoint i j)
  link_invertible _ := gaugeLink_isInvertible D
  link_transpose e := by
    obtain ⟨h1, h2⟩ := transpose_linkU_mul D
    constructor
    · have h3 := congrArg (linkAlg V b bm e).mapMatrix h1
      rwa [map_mul, map_one] at h3
    · have h3 := congrArg (linkAlg V b bm e).mapMatrix h2
      rwa [map_mul, map_one] at h3
  matter_adjoint v a := isAdjoint_matterAlg v (h.isAdjoint v a)
  string_adjoint v := isAdjoint_matterAlg v (h.isAdjoint_string v)
  string := h.string
  car := h.car

end IsFermionic

/-! ### The parity of a link -/

section Parity

variable (hz2 : z * z = 1) (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))

include hz2 hl

omit [Fintype V] [Fintype E] [LinearOrder V] [DecidableEq E] in
theorem hasDefect_parity : HasDefect b (leftHom D z) (leftHom D z) := by
  refine .of_involution ?_ ?_
  · have h1 := hl z
    rwa [inv_eq_of_mul_eq_one_right hz2] at h1
  · rw [← map_mul, hz2, map_one]

omit [Fintype V] [Fintype E] in
theorem isAdjoint_centralParityOn (s : Finset E) :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).centralParityOn z s)
      ((𝐒).centralParityOn z s) := by
  induction s using Finset.induction_on with
  | empty => rw [centralParityOn, involutionProd_empty]; exact .one
  | insert e s he ih =>
    have h1 := (isAdjoint_linkAlg (V := V) (bm := bm) e (hasDefect_parity hz2 hl).isAdjoint).mul ih
    have h2 : Commute ((𝐒).centralParity z e) (involutionProd ((𝐒).commute_centralParity z) s) :=
      commute_involutionProd _ fun _ _ ↦ (𝐒).commute_centralParity z _ _
    rw [centralParityOn, involutionProd_insert _ he]
    nth_rw 2 [h2.eq]
    exact h1

omit hl [Fintype V] [Fintype E] in
theorem centralParityOn_mul_self (s : Finset E) :
    (𝐒).centralParityOn z s * (𝐒).centralParityOn z s = 1 := by
  refine involutionProd_mul_self _ (fun e ↦ ?_) s
  change linkAlg V b bm e (leftHom D z) * linkAlg V b bm e (leftHom D z) = 1
  rw [← map_mul, ← map_mul, hz2, map_one, map_one]

/-- Multiplication with parities of links does not change the number of products. -/
theorem isProductSum_mul_centralParityOn {S : Finset (E ⊕ V)}
    {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {N : ℕ} (h : IsProductSum S A N) (s : Finset E)
    (hs : ∀ e ∈ s, .inl e ∈ S) : IsProductSum S (A * (𝐒).centralParityOn z s) N := by
  induction s using Finset.induction_on with
  | empty => rwa [centralParityOn, involutionProd_empty, mul_one]
  | insert e s he ih =>
    have h1 := ih fun e' he' ↦ hs e' (Finset.mem_insert_of_mem he')
    have h2 : Commute ((𝐒).centralParity z e) (involutionProd ((𝐒).commute_centralParity z) s) :=
      commute_involutionProd _ fun _ _ ↦ (𝐒).commute_centralParity z _ _
    rw [centralParityOn, involutionProd_insert _ he, h2.eq, ← mul_assoc]
    have h3 : HasDefect (b.tensorProduct bm) ((leftHom D z).rTensor Mm)
        ((leftHom D z).rTensor Mm) :=
      (hasDefect_parity hz2 hl).map (b' := b.tensorProduct bm)
        (Module.End.rTensorAlgHom ℂ (Space D) Mm) fun h ↦ h.rTensor bm
    exact h1.mul_siteAction (b := b.tensorProduct bm) (x := .inl e)
      (hs e (Finset.mem_insert_self _ _)) h3

omit hz2 hl [Fintype V] [Fintype E] in
theorem raisesBy_centralParityOn {f : κ → ℕ} (hP : RaisesBy b f 0 (leftHom D z)) (s : Finset E)
    (x : E ⊕ V) : RaisesBy (configBasisL2 (E ⊕ V) (κ × m)) (fun k ↦ f (k x).1) 0
      ((𝐒).centralParityOn z s) := by
  induction s using Finset.induction_on with
  | empty => rw [centralParityOn, involutionProd_empty]; exact .one
  | insert e s he ih =>
    rw [centralParityOn, involutionProd_insert _ he]
    refine ((raisesBy_linkAlg (V := V) (bm := bm) e hP x).mul ih).mono ?_
    split_ifs <;> simp

/-- **A term times parities of links** is again a term made of operators on single sites. -/
theorem isSiteTerm_of_dressed {f : κ → ℕ} (hP : RaisesBy b f 0 (leftHom D z))
    {S S' : Finset (E ⊕ V)} {X X' Y Y' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} {N : ℕ}
    (h : IsSiteTerm (fun a : κ × m ↦ f a.1) S Y Y' C N) (hS : S ⊆ S')
    (hX : IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) X X') {s s' : Finset E}
    (hs : ∀ e ∈ s, .inl e ∈ S') (hs' : ∀ e ∈ s', .inl e ∈ S') {ε ε' : ℂ} (hε : ε * ε = 1)
    (hε' : ε' * ε' = 1) (h1 : X = ε • (Y * (𝐒).centralParityOn z s))
    (h2 : X' = ε' • (Y' * (𝐒).centralParityOn z s')) :
    IsSiteTerm (fun a : κ × m ↦ f a.1) S' X X' C N := by
  have hnorm : ∀ {ε : ℂ}, ε * ε = 1 → ‖ε‖ = 1 := fun {ε} hε ↦ by
    have h3 := congrArg norm hε
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg ε]
  have hbd : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).centralParityOn z s) 1 :=
    (HasDefect.of_involution (isAdjoint_centralParityOn hz2 hl s)
      (centralParityOn_mul_self hz2 s)).isL2Bounded
  exact
    { isAdjoint := hX
      nonneg := h.nonneg
      isL2Bounded := by
        rw [h1]
        refine ((h.isL2Bounded.mul h.nonneg hbd).smul ε).mono ?_
        rw [hnorm hε, one_mul, mul_one]
      products := by
        rw [h1]
        exact (isProductSum_mul_centralParityOn hz2 hl (h.products.mono hS le_rfl) s hs).smul
          (hnorm hε).le
      products_adjoint := by
        rw [h2]
        exact (isProductSum_mul_centralParityOn hz2 hl (h.products_adjoint.mono hS le_rfl) s'
          hs').smul (hnorm hε').le
      raisesBy x := by
        rw [h1]
        exact ((h.raisesBy x).mul (raisesBy_centralParityOn hP s x)).smul ε
      raisesBy_adjoint x := by
        rw [h2]
        exact ((h.raisesBy_adjoint x).mul (raisesBy_centralParityOn hP s' x)).smul ε' }

/-- The sign that absorbs the strings is self-adjoint. -/
theorem isAdjoint_interlacingSign :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).interlacingSign z)
      ((𝐒).interlacingSign z) :=
  isAdjoint_pairSign _ (fun e ↦
    isAdjoint_linkAlg (V := V) (bm := bm) e (hasDefect_parity hz2 hl).isAdjoint) _

end Parity

/-! ### The dressed terms -/

section Dressed

variable (b bm Λ matter z) in
/-- The gauge transformation by `z` at the vertices in the interval of the link `e`. -/
def intervalGauge (e : E) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  ((𝐒).gauge fun v ↦ if v ∈ Λ.interval e then z else 1).val

variable {f : κ → ℕ} (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) (hP : RaisesBy b f 0 (leftHom D z))

include h hU hl hP

/-- **The dressed Wilson loop** `W tr U_p W` is a term made of operators on the links that touch the
loop, with the norm and the number of products of the loop. -/
theorem isSiteTerm_dressedLoop {x : V} (p : Λ.Path x x) (hp : (p.steps.map Prod.fst).Nodup) :
    IsSiteTerm (fun a : κ × m ↦ f a.1) ((Λ.touching p.links).map Function.Embedding.inl)
      ((𝐒).interlacingSign z * (𝐒).wilsonLoop p * (𝐒).interlacingSign z)
      ((𝐒).interlacingSign z * (𝐒).wilsonLoop p.reverse * (𝐒).interlacingSign z)
      (Fintype.card n) (Fintype.card n * Fintype.card n ^ p.length) := by
  have h0 : (𝐒).IsParityElement τ z c := h.isParityElement
  have h1 := isSiteTerm_wilsonLoop (bm := bm) (matter := matter) hU p hp
  obtain ⟨ε, hε, h2⟩ := h0.exists_interlacingSign_mul_wilsonLoop p
  obtain ⟨ε', hε', h3⟩ := h0.exists_interlacingSign_mul_wilsonLoop p.reverse
  have hW := isAdjoint_interlacingSign (bm := bm) (Λ := Λ) (matter := matter) h.mul_self hl
  refine isSiteTerm_of_dressed h.mul_self hl hP h1
    (Finset.map_subset_map.2 (Lattice.subset_touching _)) ?_ (fun e he ↦ ?_) (fun e he ↦ ?_) hε hε'
      h2 h3
  · have h4 := (hW.mul h1.isAdjoint).mul hW
    rwa [← mul_assoc] at h4
  · exact Finset.mem_map_of_mem _
      (Lattice.mem_touching.2 (Lattice.Path.exists_touches_of_mem_interlaced p he))
  · obtain ⟨e', h4, h5⟩ := Lattice.Path.exists_touches_of_mem_interlaced p.reverse he
    rw [Lattice.Path.links_reverse] at h4
    exact Finset.mem_map_of_mem _ (Lattice.mem_touching.2 ⟨e', h4, h5⟩)

/-- **The dressed hopping term of fermions** `W (ψ†_x U_e ψ_y) W 𝒢_e` is a term made of operators on
the two vertices and the links that touch `e`, with the norm and the number of products of the
hopping term without fermions. `𝒢_e` is a gauge transformation. -/
theorem isSiteTerm_dressedHopping (hM : ∀ v, IsUnitaryMatter bm (matter v))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (e : E) (he : Λ.src e ≠ Λ.dst e) :
    IsSiteTerm (fun a : κ × m ↦ f a.1) (dressedHopSites Λ e)
      ((𝐒).interlacingSign z * (𝐒).fermionHopping τ (.forward e (.nil _)) *
        (𝐒).interlacingSign z * intervalGauge b bm Λ matter z e)
      ((𝐒).interlacingSign z * (𝐒).fermionHopping τ (.backward e (.nil _)) *
        (𝐒).interlacingSign z * intervalGauge b bm Λ matter z e)
      (Fintype.card n) (Fintype.card n * Fintype.card n) := by
  have h0 : (𝐒).IsParityElement τ z c := h.isParityElement
  have h1 := isSiteTerm_hopping (Λ := Λ) (bm := bm) (matter := matter) hU hM e he
  have hW := isAdjoint_interlacingSign (bm := bm) (Λ := Λ) (matter := matter) h.mul_self hl
  set W := (𝐒).interlacingSign z with hWdef
  set 𝒢 := intervalGauge b bm Λ matter z e with h𝒢
  -- the gauge transformation is an involution
  have hG2 : 𝒢 * 𝒢 = 1 := by
    rw [h𝒢, intervalGauge, ← Units.val_mul, ← map_mul]
    have h2 : ((fun v ↦ if v ∈ Λ.interval e then z else 1) *
        fun v ↦ if v ∈ Λ.interval e then z else 1 : V → G) = 1 := by
      funext v
      simp only [Pi.mul_apply, Pi.one_apply]
      split_ifs
      exacts [h.mul_self, one_mul 1]
    rw [h2, map_one, Units.val_one]
  have hGa : IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) 𝒢 𝒢 :=
    isAdjoint_of_mem_isometrySubmonoid
      (gauge_mem_isometrySubmonoid (Λ := Λ) (matter := matter) hl hr hM _) hG2
  have hGW : Commute W 𝒢 := h0.commute_interlacingSign_gauge _
  have hGF : ∀ {x y : V} (p : Λ.Path x y), Commute 𝒢 ((𝐒).fermionHopping τ p) := fun p ↦
    commute_of_conjAlgEquiv_apply_eq
      ((𝐒).conj_gauge_fermionHopping (fun v ↦ (h.string v).mem_invariants) _ p)
  obtain ⟨ε, hε, h2⟩ := h0.exists_interlacingSign_mul_fermionHopping he (.forward e (.nil _)) e
    (by simp [Lattice.Path.interlaced]) fun l ↦ Lattice.mem_interval.symm
  obtain ⟨ε', hε', h3⟩ := h0.exists_interlacingSign_mul_fermionHopping he.symm
    (.backward e (.nil _)) e (by simp [Lattice.Path.interlaced]) fun l ↦ by
      rw [min_comm, max_comm]; exact Lattice.mem_interval.symm
  have hsite : ∀ e' ∈ Λ.dressing e, Sum.inl e' ∈ dressedHopSites Λ e := fun e' he' ↦
    Finset.inl_mem_disjSum.2 (Lattice.mem_touching.2
      ⟨e, Finset.mem_singleton_self e, Lattice.touches_of_mem_dressing he'⟩)
  refine isSiteTerm_of_dressed (bm := bm) (matter := matter) (Λ := Λ) h.mul_self hl hP h1
    (fun s hs ↦ ?_) ?_ hsite hsite hε hε' ?_ ?_
  · simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_insert_self _ _)
    · exact Finset.inl_mem_disjSum.2 (Lattice.subset_touching _ (Finset.mem_singleton_self e))
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · have h4 := (h.isUnitary (Λ := Λ) hU).isAdjoint_fermionHopping (.forward e (.nil _))
    have h5 := ((hW.mul h4).mul hW).mul hGa
    have h6 : 𝒢 * (W * ((𝐒).fermionHopping τ (Lattice.Path.forward e (.nil _)).reverse * W)) =
        W * (𝐒).fermionHopping τ (.backward e (.nil _)) * W * 𝒢 := by
      have h7 := (hGW.symm.mul_right (hGF (.backward e (.nil _)))).mul_right hGW.symm
      rw [← h7.eq]
      simp only [mul_assoc]
      rfl
    rwa [h6] at h5
  · rw [h2, smul_mul_assoc, mul_assoc]
    change ε • (_ * (𝒢 * 𝒢)) = _
    rw [hG2, mul_one]
  · rw [h3, smul_mul_assoc, mul_assoc]
    change ε' • (_ * (𝒢 * 𝒢)) = _
    rw [hG2, mul_one]

end Dressed

end MatterSites

end YangMills

end LGT

end
