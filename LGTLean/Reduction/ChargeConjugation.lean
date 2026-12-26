/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SecondOrderHopping

/-!
# Charge conjugation of a lattice gauge theory with fermions

A charge conjugation of a gauge system with fermions is an operator `C` with

`C ψ_x = η_x ψ†_x C`, `C ψ†_x = η_x ψ_x C`, `C U_{ab} = (U†)_{ba} C`, `C (U†)_{ab} = U_{ba} C`,

with signs `η_x` (`LGT.GaugeSystem.IsChargeConjugation`). It is linear, not antilinear. It

* commutes with the hopping term `t_e ψ†_x U_e ψ_y + h.c.` if `t_e` is **real** and `η_x η_y = -1`
  at the ends (`LGT.GaugeSystem.IsChargeConjugation.commute_hopTerm`). On a bipartite lattice
  `η_x = (-1)^x` has this property for every link. For a complex `t_e` the image of the hopping term
  is the one with `conj t_e` (`LGT.GaugeSystem.IsChargeConjugation.mul_hopTerm`);
* maps a Wilson loop to the loop of the reversed path, so it commutes with a plaquette term with a
  real coefficient (`LGT.GaugeSystem.IsChargeConjugation.commute_wilsonLoop_add`);
* maps the number `n_x` of fermions to `N - n_x`
  (`LGT.GaugeSystem.IsChargeConjugation.mul_number`), so a staggered mass is not invariant.

**Existence.** If every link has an operator that exchanges `U` and the transposed reverse link
variable, and every matter site an exchange of particles and holes, then the product of these
operators is a charge conjugation, for any signs `η`
(`LGT.GaugeSystem.isChargeConjugation_chargeConj`). The operators at the sites have to be chosen
with signs that depend on the order of the vertices: the exchange of particles and holes at the
vertices before `x` multiplies the Jordan–Wigner string of `x` by a sign, which is `-1` for every
such vertex if the number of colours is odd.

Lattice models with this symmetry have been studied for a long time; the statements here are
elementary and are proved directly.

## Main definitions

* `LGT.GaugeSystem.IsChargeConjugation` — the relations of `C`.
* `LGT.Matter.IsParticleHole` — an exchange of particles and holes at one matter site.
* `LGT.GaugeSystem.chargeConj` — the product of operators at the links and the vertices.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {M : Type*}
  [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) (τ : ∀ v, AM v)
  [LinearOrder V] [Fintype V]

/-- **A charge conjugation**: an operator that exchanges creation and annihilation of fermions, with
a sign `η_x` at every vertex, and the link variables with the transposed reverse link variables. -/
structure IsChargeConjugation (C : Module.End ℂ M) (η : V → ℂ) : Prop where
  annihilation : ∀ x a, C * S.jwAnnihilation τ x a = η x • (S.jwCreation τ x a * C)
  creation : ∀ x a, C * S.jwCreation τ x a = η x • (S.jwAnnihilation τ x a * C)
  U : ∀ e a b, C * S.U e a b = S.Urev e b a * C
  Urev : ∀ e a b, C * S.Urev e a b = S.U e b a * C

namespace IsChargeConjugation

variable {S τ} {C : Module.End ℂ M} {η : V → ℂ} (h : S.IsChargeConjugation τ C η)

include h

/-- The image of a hop with a matrix `W` of operators of one link. -/
private theorem mul_dressedHop (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {e : E} {x y : V} (hxy : x ≠ y) {w w' : Matrix n n (AL e)}
    (hw : ∀ a b, C * S.linkEmb e (w a b) = S.linkEmb e (w' b a) * C) :
    C * S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y =
      (-(η x * η y)) • (S.dressedHop τ y ((S.linkEmb e).mapMatrix w') x * C) := by
  rw [S.dressedHop_link, S.dressedHop_link, Finset.sum_comm, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : S.jwAnnihilation τ x a * S.jwCreation τ y b =
      -(S.jwCreation τ y b * S.jwAnnihilation τ x a) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [S.jwAnnihilation_jwCreation hJ hc, ite_eq_right fun h ↦ hxy h.1]
  change C * (S.linkEmb e (w a b) * (S.jwCreation τ x a * S.jwAnnihilation τ y b)) = _ •
    (S.linkEmb e (w' b a) * (S.jwCreation τ y b * S.jwAnnihilation τ x a) * C)
  calc _ = C * S.linkEmb e (w a b) * S.jwCreation τ x a * S.jwAnnihilation τ y b := by
        noncomm_ring
    _ = S.linkEmb e (w' b a) * (C * S.jwCreation τ x a) * S.jwAnnihilation τ y b := by
        rw [hw]; noncomm_ring
    _ = η x • (S.linkEmb e (w' b a) * S.jwAnnihilation τ x a *
          (C * S.jwAnnihilation τ y b)) := by
        rw [h.creation]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (η x * η y) • (S.linkEmb e (w' b a) *
          (S.jwAnnihilation τ x a * S.jwCreation τ y b) * C) := by
        rw [h.annihilation]
        simp only [mul_smul_comm, smul_smul, mul_assoc]
    _ = _ := by rw [h1, mul_neg, neg_mul, smul_neg, neg_smul]

/-- **The image of a hopping term** has the conjugate coefficient and the sign `-η_x η_y`. -/
theorem mul_hopTerm (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    (t : E → ℂ) {e : E} (he : Λ.src e ≠ Λ.dst e) :
    C * S.hopTerm τ t e =
      (-(η (Λ.src e) * η (Λ.dst e))) • (S.hopTerm τ (fun e ↦ star (t e)) e * C) := by
  have h1 := h.mul_dressedHop hJ hc he (h.U e)
  have h2 := h.mul_dressedHop hJ hc he.symm (h.Urev e)
  rw [S.hopTerm_eq_dressedHop, S.hopTerm_eq_dressedHop, mul_add, mul_smul_comm, mul_smul_comm, h1,
    h2, mul_comm (η (Λ.dst e)), star_star,
    add_mul, smul_mul_assoc, smul_mul_assoc]
  module

/-- **A charge conjugation commutes with the hopping term** of a link with a real coefficient, if
the signs at the ends are opposite. -/
theorem commute_hopTerm (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {t : E → ℂ} {e : E} (he : Λ.src e ≠ Λ.dst e) (ht : star (t e) = t e)
    (hη : η (Λ.src e) * η (Λ.dst e) = -1) : Commute C (S.hopTerm τ t e) := by
  have h1 := h.mul_hopTerm hJ hc t he
  rw [hη, neg_neg, one_smul] at h1
  rw [Commute, SemiconjBy, h1]
  simp only [hopTerm, ht]

/-- **The number of fermions goes to the number of holes**, `C n_x = (N - n_x) C`. -/
theorem mul_number (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {x : V} (hη : η x * η x = 1) :
    C * S.matterEmb x (S.matter x).number =
      ((Fintype.card n : ℂ) • 1 - S.matterEmb x (S.matter x).number) * C := by
  have h1 : S.matterEmb x (S.matter x).number =
      ∑ a, S.jwCreation τ x a * S.jwAnnihilation τ x a := by
    rw [matterEmb_number_eq_dressedHop hJ, dressedHop, one_mulVec, dotProduct]
  have h2 : (Fintype.card n : ℂ) • (1 : Module.End ℂ M) - ∑ a, S.jwCreation τ x a *
      S.jwAnnihilation τ x a = ∑ a, S.jwAnnihilation τ x a * S.jwCreation τ x a := by
    have h3 : ∀ a, S.jwAnnihilation τ x a * S.jwCreation τ x a =
        1 - S.jwCreation τ x a * S.jwAnnihilation τ x a := fun a ↦ by
      rw [eq_sub_iff_add_eq, S.jwAnnihilation_jwCreation hJ hc]
      simp
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
  rw [h1, h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc, h.creation, smul_mul_assoc, mul_assoc, h.annihilation, mul_smul_comm, smul_smul,
    hη, one_smul, mul_assoc]

/-- **The image of a Wilson line** is the transposed line of the reversed path, if the entries of
the link variables commute. -/
theorem mul_wilsonLine
    (hU : ∀ (e : E) (a b : n) {x y : V} (p : Λ.Path x y) (c d : n),
      Commute (S.U e a b) (S.wilsonLine p c d) ∧ Commute (S.Urev e a b) (S.wilsonLine p c d)) :
    ∀ {x y : V} (p : Λ.Path x y) (a b : n),
      C * S.wilsonLine p a b = S.wilsonLine p.reverse b a * C
  | _, _, .nil _, a, b => by
    rw [Lattice.Path.reverse, wilsonLine_nil, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, Ne.symm hab]
  | _, _, .forward e p, a, b => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, h.U, mul_assoc, mul_wilsonLine hU p, ← mul_assoc,
      (hU e c a p.reverse b c).2.eq]
  | _, _, .backward e p, a, b => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← mul_assoc, h.Urev, mul_assoc, mul_wilsonLine hU p, ← mul_assoc,
      (hU e c a p.reverse b c).1.eq]

/-- **A charge conjugation commutes with a plaquette term** `β (W(p) + W(p)†)`. -/
theorem commute_wilsonLoop_add
    (hU : ∀ (e : E) (a b : n) {x y : V} (p : Λ.Path x y) (c d : n),
      Commute (S.U e a b) (S.wilsonLine p c d) ∧ Commute (S.Urev e a b) (S.wilsonLine p c d))
    {x : V} (p : Λ.Path x x) (β : ℂ) :
    Commute C (β • (S.wilsonLoop p + S.wilsonLoop p.reverse)) := by
  have h1 : ∀ q : Λ.Path x x, C * S.wilsonLoop q = S.wilsonLoop q.reverse * C := fun q ↦ by
    simp only [wilsonLoop, trace, diag_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ h.mul_wilsonLine hU q a a
  refine Commute.smul_right ?_ β
  rw [Commute, SemiconjBy, mul_add, add_mul, h1, h1, Lattice.Path.reverse_reverse, add_comm]

end IsChargeConjugation

end GaugeSystem

/-! ### The construction -/

/-- **An exchange of particles and holes at one matter site** with the sign `η`; it commutes with
the string element up to the factor `s`. -/
structure Matter.IsParticleHole {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (m : Matter D A) (τ c : A)
    (η s : ℂ) : Prop where
  ψ : ∀ a, c * m.ψ a = η • (m.ψdag a * c)
  ψdag : ∀ a, c * m.ψdag a = η • (m.ψ a * c)
  string : c * τ = s • (τ * c)

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {M : Type*}
  [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] (S : GaugeSystem Λ D AL AM (Module.End ℂ M))

/-- The product of one operator at every link. -/
def linkProd [Fintype E] (γ : ∀ e, AL e) : Module.End ℂ M :=
  univ.noncommProd (fun e ↦ S.linkEmb e (γ e)) fun _ _ _ _ h ↦ S.link_commute h _ _

theorem linkProd_mul_linkEmb [Fintype E] {γ : ∀ e, AL e} {e : E} {A B : AL e}
    (h : γ e * A = B * γ e) :
    S.linkProd γ * S.linkEmb e A = S.linkEmb e B * S.linkProd γ := by
  classical
  have h1 : S.linkProd γ = S.linkEmb e (γ e) * (univ.erase e).noncommProd
      (fun e ↦ S.linkEmb e (γ e)) fun _ _ _ _ h ↦ S.link_commute h _ _ := 
    (Finset.mul_noncommProd_erase univ (mem_univ e) _ _ _).symm
  have h2 : ∀ X, Commute (S.linkEmb e X) ((univ.erase e).noncommProd
      (fun e ↦ S.linkEmb e (γ e)) fun _ _ _ _ h ↦ S.link_commute h _ _) := fun X ↦
    Finset.noncommProd_commute _ _ _ _ fun l hl ↦
      S.link_commute (Finset.ne_of_mem_erase hl).symm _ _
  rw [h1, mul_assoc, ← (h2 A).eq, ← mul_assoc, ← map_mul, h, map_mul, mul_assoc]

theorem commute_linkProd_matterEmb [Fintype E] (γ : ∀ e, AL e) (v : V) (A : AM v) :
    Commute (S.linkProd γ) (S.matterEmb v A) :=
  (Finset.noncommProd_commute _ _ _ _ fun e _ ↦ (S.link_matter_commute e v _ _).symm).symm

variable [Fintype V]

theorem jwStringOn_univ_mul_matterEmb_of_eq {c : ∀ v, AM v} {v : V} {A B : AM v} {k : ℂ}
    (h : c v * A = k • (B * c v)) :
    S.jwStringOn c univ * S.matterEmb v A = k • (S.matterEmb v B * S.jwStringOn c univ) := by
  classical
  have h1 := S.commute_jwStringOn_matterEmb c (Finset.notMem_erase v univ)
  rw [S.jwStringOn_univ_eq v, mul_assoc, (h1 A).eq, ← mul_assoc, ← map_mul, h, map_smul, map_mul,
    smul_mul_assoc, mul_assoc]

/-- The image of a string: a sign for every vertex of the string. -/
theorem jwStringOn_univ_mul_jwStringOn {c τ : ∀ v, AM v} {s : ℂ}
    (h : ∀ v, c v * τ v = s • (τ v * c v)) (t : Finset V) :
    S.jwStringOn c univ * S.jwStringOn τ t =
      s ^ t.card • (S.jwStringOn τ t * S.jwStringOn c univ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert a t ha ih =>
    rw [Finset.insert_eq, S.jwStringOn_union τ (Finset.disjoint_singleton_left.2 ha),
      jwStringOn_singleton, ← mul_assoc, S.jwStringOn_univ_mul_matterEmb_of_eq (h a),
      smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, ← mul_assoc, ← Finset.insert_eq,
      Finset.card_insert_of_notMem ha, pow_succ']

variable [Fintype E]

/-- **The product of operators at all links and all vertices.** -/
def chargeConj (γ : ∀ e, AL e) (c : ∀ v, AM v) : Module.End ℂ M :=
  S.linkProd γ * S.jwStringOn c univ

theorem chargeConj_mul_linkEmb {γ : ∀ e, AL e} (c : ∀ v, AM v) {e : E} {A B : AL e}
    (h : γ e * A = B * γ e) :
    S.chargeConj γ c * S.linkEmb e A = S.linkEmb e B * S.chargeConj γ c := by
  rw [chargeConj, mul_assoc, ← (S.commute_linkEmb_jwStringOn (τ := c) e A univ).eq, ← mul_assoc,
    S.linkProd_mul_linkEmb h, mul_assoc]

theorem chargeConj_mul_matterEmb (γ : ∀ e, AL e) {c : ∀ v, AM v} {v : V} {A B : AM v} {k : ℂ}
    (h : c v * A = k • (B * c v)) :
    S.chargeConj γ c * S.matterEmb v A = k • (S.matterEmb v B * S.chargeConj γ c) := by
  rw [chargeConj, mul_assoc, S.jwStringOn_univ_mul_matterEmb_of_eq h, mul_smul_comm, ← mul_assoc,
    (S.commute_linkProd_matterEmb γ v B).eq, mul_assoc]

theorem chargeConj_mul_jwStringOn (γ : ∀ e, AL e) {c τ : ∀ v, AM v} {s : ℂ}
    (h : ∀ v, c v * τ v = s • (τ v * c v)) (t : Finset V) :
    S.chargeConj γ c * S.jwStringOn τ t =
      s ^ t.card • (S.jwStringOn τ t * S.chargeConj γ c) := by
  have h1 : Commute (S.linkProd γ) (S.jwStringOn τ t) :=
    Finset.noncommProd_commute _ _ _ _ fun v _ ↦ S.commute_linkProd_matterEmb γ v _
  rw [chargeConj, mul_assoc, S.jwStringOn_univ_mul_jwStringOn h, mul_smul_comm, ← mul_assoc,
    h1.eq, mul_assoc]

omit [Fintype E] in
/-- The part of a gauge transformation on the matter is the product over the vertices. -/
theorem jwStringOn_charge (g : V → G) :
    S.jwStringOn (fun v ↦ ((S.matter v).charge (g v) : AM v)) univ = S.gaugeMatter g :=
  (MonoidHom.noncommPiCoprod_apply S.matterUnitHom (hcomm := S.matterUnitHom_pairwise)
    (MonoidHom.pi S.matterAct g)).symm

omit [Fintype V] in
/-- The part of a gauge transformation on the links is the product over the links. -/
theorem linkProd_linkAct (g : V → G) :
    S.linkProd (fun e ↦ (S.linkAct e g : AL e)) = S.gaugeLinks g :=
  (MonoidHom.noncommPiCoprod_apply S.linkUnitHom (hcomm := S.linkUnitHom_pairwise)
    (MonoidHom.pi S.linkAct g)).symm

omit [Fintype V] in
theorem linkProd_mul_linkProd (γ γ' : ∀ e, AL e) :
    S.linkProd γ * S.linkProd γ' = S.linkProd fun e ↦ γ e * γ' e := by
  refine Eq.trans (Finset.noncommProd_mul_distrib (s := univ) (fun e ↦ S.linkEmb e (γ e))
    (fun e ↦ S.linkEmb e (γ' e)) (fun _ _ _ _ h ↦ S.link_commute h _ _)
    (fun _ _ _ _ h ↦ S.link_commute h _ _) fun _ _ _ _ h ↦ S.link_commute h _ _).symm ?_
  exact Finset.noncommProd_congr rfl (fun e _ ↦ (map_mul (S.linkEmb e) _ _).symm) _

/-- **The action on the gauge transformations**: if the operators at the links and the vertices
intertwine the transformations with the values `g'` and `g`, so does their product. -/
theorem chargeConj_mul_gauge {γ : ∀ e, AL e} {c : ∀ v, AM v} {g g' : V → G}
    (hγ : ∀ e, γ e * (S.linkAct e g' : AL e) = (S.linkAct e g : AL e) * γ e)
    (hc : ∀ v, c v * ((S.matter v).charge (g' v) : AM v) =
      ((S.matter v).charge (g v) : AM v) * c v) :
    S.chargeConj γ c * (S.gauge g' : Module.End ℂ M) =
      (S.gauge g : Module.End ℂ M) * S.chargeConj γ c := by
  have h1 : S.linkProd γ * S.gaugeLinks g' = S.gaugeLinks g * S.linkProd γ := by
    rw [← linkProd_linkAct, ← linkProd_linkAct, linkProd_mul_linkProd, linkProd_mul_linkProd]
    simp only [hγ]
  have h2 : S.jwStringOn c univ * S.gaugeMatter g' = S.gaugeMatter g * S.jwStringOn c univ := by
    rw [← jwStringOn_charge, ← jwStringOn_charge, jwStringOn_mul_jwStringOn,
      jwStringOn_mul_jwStringOn]
    simp only [hc]
  have h3 : ∀ g'' (c : ∀ v, AM v), Commute (S.gaugeLinks g'') (S.jwStringOn c univ) :=
    fun g'' c ↦ Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (S.commute_matterEmb_gaugeLinks g'' v _).symm
  have h4 : Commute (S.linkProd γ) (S.gaugeMatter g) := by
    rw [← jwStringOn_charge]
    exact Finset.noncommProd_commute _ _ _ _ fun v _ ↦ S.commute_linkProd_matterEmb γ v _
  rw [coe_gauge, coe_gauge, chargeConj]
  calc _ = S.linkProd γ * (S.jwStringOn c univ * S.gaugeLinks g') * S.gaugeMatter g' := by
        noncomm_ring
    _ = S.linkProd γ * S.gaugeLinks g' * (S.jwStringOn c univ * S.gaugeMatter g') := by
        rw [← (h3 g' c).eq]; noncomm_ring
    _ = S.gaugeLinks g * (S.linkProd γ * S.gaugeMatter g) * S.jwStringOn c univ := by
        rw [h1, h2]; noncomm_ring
    _ = _ := by rw [h4.eq]; noncomm_ring

/-- **The construction of a charge conjugation** with the signs `η_x`: the product of an operator
that exchanges `U` and the transposed `U†` at every link and of an exchange of particles and holes
at every vertex `x` with the sign `s^k η_x`, where `k` is the number of vertices before `x` and `s`
the factor from the string elements. -/
theorem isChargeConjugation_chargeConj [LinearOrder V] {τ c : ∀ v, AM v} {γ : ∀ e, AL e}
    {η : V → ℂ} {s : ℂ} (hs : s * s = 1)
    (hγ : ∀ e a b, γ e * (S.link e).U a b = (S.link e).Urev b a * γ e)
    (hγ' : ∀ e a b, γ e * (S.link e).Urev a b = (S.link e).U b a * γ e)
    (hc : ∀ v, (S.matter v).IsParticleHole (τ v) (c v)
      (s ^ (univ.filter (· < v)).card * η v) s) :
    S.IsChargeConjugation τ (S.chargeConj γ c) η := by
  have h1 : ∀ x (A B : AM x) (k : ℕ), c x * A = (s ^ k * η x) • (B * c x) →
      k = (univ.filter (· < x)).card →
      S.chargeConj γ c * (S.jwString τ x * S.matterEmb x A) =
        η x • (S.jwString τ x * S.matterEmb x B * S.chargeConj γ c) := fun x A B k hA hk ↦ by
    rw [← mul_assoc, jwString, S.chargeConj_mul_jwStringOn γ fun v ↦ (hc v).string, ← hk,
      smul_mul_assoc, mul_assoc, S.chargeConj_mul_matterEmb γ hA, mul_smul_comm, smul_smul,
      ← mul_assoc (s ^ k), ← mul_pow, hs, one_pow, one_mul, mul_assoc]
  exact ⟨fun x a ↦ h1 x _ _ _ ((hc x).ψ a) rfl, fun x a ↦ h1 x _ _ _ ((hc x).ψdag a) rfl,
    fun e a b ↦ S.chargeConj_mul_linkEmb c (hγ e a b),
    fun e a b ↦ S.chargeConj_mul_linkEmb c (hγ' e a b)⟩

end GaugeSystem

end LGT

end
