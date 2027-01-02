/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.TriangulatedDisc
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Averaging a product over the faces of a disc over coordinate signs

On an oriented triangulated disc let every edge `e` carry a vector `x e : A → ℝ`, and let every
face carry the trilinear form with coefficients `σ a b c` of the vectors on its three sides,
`faceVal σ x f`. Averaging `∏ f, (1 + β * faceVal σ x f)` over all changes of sign of the
coordinates on the nonboundary edges leaves the constant term and the terms in which every
nonboundary coordinate occurs squared (`IsDisc.sum_sgn_prod_one_add`). This is the 3rd equality in
the proof of Propositions `prop-linearization-intro` and `prop-linearization` of M. Skopenkov,
arXiv:2012.02591, freed from the algebra and from the integral. If in addition `σ a b c = 0`
unless `a + b + c = 0` in an elementary abelian `2`-group `A`, and the boundary vectors are
supported at `h (src e) + h (tgt e)`, then the sum over edge labellings becomes a sum over vertex
labellings (`IsDisc.sum_prod_eq_sum_vertex`), which is the 5th equality there. The sign of each
term is kept: it is `1` for quaternions and not for octonions.
-/

open Finset

namespace LGT.Euclidean.OrientedTriangulation

variable {V E F A : Type*} {T : OrientedTriangulation V E F}
variable [Fintype F] [DecidableEq E]

/-- The product of the coefficients `σ` over the faces, for an edge labelling `u`. -/
def faceSign (T : OrientedTriangulation V E F) (σ : A → A → A → ℝ) (u : E → A) : ℝ :=
  ∏ f, σ (u (T.side f 0)) (u (T.side f 1)) (u (T.side f 2))

section FaceVal

variable [Fintype A]

omit [Fintype F] [DecidableEq E] in
/-- The trilinear form with coefficients `σ`, evaluated on the three sides of a face. -/
def faceVal (T : OrientedTriangulation V E F) (σ : A → A → A → ℝ) (x : E → A → ℝ)
    (f : F) : ℝ :=
  ∑ l : Fin 3 → A, σ (l 0) (l 1) (l 2) * ∏ i, x (T.side f i) (l i)

end FaceVal

/-- The sign of a coordinate of an edge: `ε` on the nonboundary edges, `1` on the boundary. -/
def sgn (T : OrientedTriangulation V E F) (ε : {e // T.InnerEdge e} → A → ℤˣ) (e : E) (a : A) :
    ℝ :=
  if h : T.InnerEdge e then ((ε ⟨e, h⟩ a : ℤ) : ℝ) else 1

theorem sgn_of_inner (ε : {e // T.InnerEdge e} → A → ℤˣ) {e : E} (h : T.InnerEdge e) (a : A) :
    T.sgn ε e a = ((ε ⟨e, h⟩ a : ℤ) : ℝ) := by
  rw [sgn, dite_eq_left h]

theorem sgn_of_not_inner (ε : {e // T.InnerEdge e} → A → ℤˣ) {e : E} (h : ¬ T.InnerEdge e)
    (a : A) : T.sgn ε e a = 1 := by
  rw [sgn, dite_eq_right h]

theorem sgn_mul (δ ε : {e // T.InnerEdge e} → A → ℤˣ) (e : E) (a : A) :
    T.sgn (δ * ε) e a = T.sgn δ e a * T.sgn ε e a := by
  by_cases h : T.InnerEdge e
  · simp only [sgn_of_inner _ h, Pi.mul_apply, Units.val_mul, Int.cast_mul]
  · simp only [sgn_of_not_inner _ h, mul_one]

theorem sgn_mul_self (ε : {e // T.InnerEdge e} → A → ℤˣ) (e : E) (a : A) :
    T.sgn ε e a * T.sgn ε e a = 1 := by
  by_cases h : T.InnerEdge e
  · rw [sgn_of_inner _ h]
    exact_mod_cast Int.units_coe_mul_self _
  · rw [sgn_of_not_inner _ h, mul_one]

/-- The vectors `x` after the change of signs `ε`. -/
def signed (T : OrientedTriangulation V E F) (ε : {e // T.InnerEdge e} → A → ℤˣ) (x : E → A → ℝ)
    (e : E) (a : A) : ℝ :=
  T.sgn ε e a * x e a

/-- Two different places at which an edge occurs are all its places. -/
theorem flags_eq_pair [DecidableEq F] [Fintype V] [Fintype E] (hT : T.IsDisc)
    {p q : F × Fin 3} (hpq : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) :
    T.InnerEdge (T.side p.1 p.2) ∧ T.flags (T.side p.1 p.2) = {p, q} := by
  have hsub : ({p, q} : Finset _) ⊆ T.flags (T.side p.1 p.2) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · simp
    · rw [mem_singleton.mp hr]; simp [h]
  have hc := card_le_card hsub
  rw [card_pair hpq] at hc
  have hin : T.InnerEdge (T.side p.1 p.2) := by
    rcases hT.bdry_or_inner (T.side p.1 p.2) with h' | h'
    · rw [BdryEdge] at h'; omega
    · exact h'
  exact ⟨hin, (eq_of_subset_of_card_le hsub (by rw [card_pair hpq]; exact hin.le)).symm⟩

variable [Fintype A] [DecidableEq A] [Fintype V] [Fintype E]

/-- A sum over sign changes vanishes if one sign change reverses the summand. -/
theorem sum_eq_zero_of_flip {ι : Type*} [Group ι] [Fintype ι] (δ : ι) (G : ι → ℝ)
    (h : ∀ ε, G (δ * ε) = -G ε) : ∑ ε, G ε = 0 := by
  have h1 : ∑ ε, G (δ * ε) = ∑ ε, G ε := Equiv.sum_comp (Equiv.mulLeft δ) G
  simp only [h, sum_neg_distrib] at h1
  linarith

/-- The terms from a set of faces that is neither empty nor everything average to zero. -/
theorem IsDisc.sum_sgn_prod_eq_zero (hT : T.IsDisc) (σ : A → A → A → ℝ) (x : E → A → ℝ)
    {S : Finset F} (hne : S.Nonempty) (hS : S ≠ univ) :
    ∑ ε : {e // T.InnerEdge e} → A → ℤˣ, ∏ f ∈ S, T.faceVal σ (T.signed ε x) f = 0 := by
  classical
  obtain ⟨f, i, f', i', hs, hf, hf'⟩ : ∃ f i f' i',
      T.side f i = T.side f' i' ∧ f ∈ S ∧ f' ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hS (eq_univ_of_forall (hT.face_connected (· ∈ S) hne
      fun f i f' i' h hf => hcon f i f' i' h hf))
  have hpq : (f, i) ≠ (f', i') := fun h => hf' ((Prod.mk.inj h).1 ▸ hf)
  obtain ⟨hin, hfl⟩ := flags_eq_pair hT hpq hs
  simp only at hin hfl
  have hmem (g : F) (j : Fin 3) (hg : g ∈ S) : T.side g j = T.side f i ↔ g = f ∧ j = i := by
    rw [← mem_flags (p := (g, j)), hfl, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨fun h => h.resolve_right fun h => hf' (h.1 ▸ hg), .inl⟩
  let δ : {e // T.InnerEdge e} → A → ℤˣ := Pi.mulSingle ⟨T.side f i, hin⟩ (-1)
  have hδ (e : E) (a : A) : T.sgn δ e a = if e = T.side f i then -1 else 1 := by
    by_cases he : e = T.side f i
    · subst he; simp [sgn_of_inner _ hin, δ]
    · by_cases h : T.InnerEdge e
      · simp [sgn_of_inner _ h, δ, he]
      · simp [sgn_of_not_inner _ h, he]
  refine sum_eq_zero_of_flip δ _ fun ε => ?_
  have hface (g : F) (hg : g ∈ S) : T.faceVal σ (T.signed (δ * ε) x) g =
      (if g = f then -1 else 1) * T.faceVal σ (T.signed ε x) g := by
    simp only [faceVal, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [signed, sgn_mul, hδ, hmem g _ hg, mul_assoc]
    rw [prod_mul_distrib]
    by_cases hgf : g = f
    · simp [hgf, prod_ite_eq']
    · simp [hgf]
  rw [prod_congr rfl hface, prod_mul_distrib, prod_ite_eq' S f]
  simp [hf]

/-- The terms from all the faces average to the terms in which every nonboundary coordinate is
squared. -/
theorem IsDisc.sum_sgn_prod_univ (hT : T.IsDisc) (σ : A → A → A → ℝ) (x : E → A → ℝ) :
    ∑ ε : {e // T.InnerEdge e} → A → ℤˣ, ∏ f, T.faceVal σ (T.signed ε x) f =
      Fintype.card ({e // T.InnerEdge e} → A → ℤˣ) *
        ∑ u : E → A, T.faceSign σ u * ∏ e, x e (u e) ^ (T.flags e).card := by
  classical
  have hexp (ε : {e // T.InnerEdge e} → A → ℤˣ) : ∏ f, T.faceVal σ (T.signed ε x) f =
      ∑ L : F → Fin 3 → A, ((∏ f, σ (L f 0) (L f 1) (L f 2)) *
        ∏ p : F × Fin 3, x (T.side p.1 p.2) (L p.1 p.2)) *
          ∏ p : F × Fin 3, T.sgn ε (T.side p.1 p.2) (L p.1 p.2) := by
    simp only [faceVal]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun L _ => ?_
    rw [mul_assoc, ← prod_mul_distrib, Fintype.prod_prod_type, ← prod_mul_distrib]
    refine prod_congr rfl fun f _ => ?_
    congr 1
    exact prod_congr rfl fun i _ => by rw [signed, mul_comm]
  simp only [hexp]
  rw [sum_comm]
  simp only [← mul_sum]
  let Φ : (E → A) → F → Fin 3 → A := fun u f i => u (T.side f i)
  have hflag (e : E) : ∃ p : F × Fin 3, T.side p.1 p.2 = e := by
    have : (T.flags e).Nonempty := by
      rw [← card_pos]; rcases hT.bdry_or_inner e with h | h <;> rw [h] <;> norm_num
    obtain ⟨p, hp⟩ := this
    exact ⟨p, mem_flags.mp hp⟩
  have hΦ : Function.Injective Φ := by
    intro u v h
    funext e
    obtain ⟨p, rfl⟩ := hflag e
    exact congrFun (congrFun h p.1) p.2
  have hprod (y : E → A → ℝ) (u : E → A) :
      ∏ p : F × Fin 3, y (T.side p.1 p.2) (u (T.side p.1 p.2)) =
        ∏ e, y e (u e) ^ (T.flags e).card := by
    rw [← prod_fiberwise univ (fun p : F × Fin 3 => T.side p.1 p.2)]
    refine prod_congr rfl fun e _ => ?_
    rw [← prod_const]
    exact prod_congr rfl fun p hp => by rw [mem_flags.mp hp]
  have hzero (L : F → Fin 3 → A) (hL : L ∉ Set.range Φ) :
      ∑ ε : {e // T.InnerEdge e} → A → ℤˣ,
        ∏ p : F × Fin 3, T.sgn ε (T.side p.1 p.2) (L p.1 p.2) = 0 := by
    obtain ⟨p, q, hs, hne⟩ : ∃ p q : F × Fin 3,
        T.side p.1 p.2 = T.side q.1 q.2 ∧ L p.1 p.2 ≠ L q.1 q.2 := by
      by_contra hcon
      push Not at hcon
      choose P hP using hflag
      exact hL ⟨fun e => L (P e).1 (P e).2,
        funext fun f => funext fun i => hcon _ (f, i) (hP _)⟩
    have hpq : p ≠ q := fun h => hne (by rw [h])
    obtain ⟨hin, hfl⟩ := flags_eq_pair hT hpq hs
    let δ : {e // T.InnerEdge e} → A → ℤˣ :=
      Pi.mulSingle ⟨T.side p.1 p.2, hin⟩ (Pi.mulSingle (L p.1 p.2) (-1))
    refine sum_eq_zero_of_flip δ _ fun ε => ?_
    simp only [sgn_mul]
    rw [prod_mul_distrib]
    have : ∀ r : F × Fin 3, T.sgn δ (T.side r.1 r.2) (L r.1 r.2) = if r = p then -1 else 1 := by
      intro r
      by_cases hr : T.side r.1 r.2 = T.side p.1 p.2
      · have hr' : r ∈ T.flags (T.side p.1 p.2) := mem_flags.mpr hr
        rw [hfl, mem_insert, mem_singleton] at hr'
        rcases hr' with rfl | rfl
        · simp [sgn_of_inner _ hin, δ]
        · have h1 : T.InnerEdge (T.side r.1 r.2) := hs ▸ hin
          simp [sgn_of_inner _ h1, δ, hs, hpq.symm, hne.symm]
      · have hrp : r ≠ p := fun h => hr (by rw [h])
        by_cases h : T.InnerEdge (T.side r.1 r.2)
        · simp [sgn_of_inner _ h, δ, hr, hrp]
        · simp [sgn_of_not_inner _ h, hrp]
    simp only [this, prod_ite_eq', mem_univ, ite_true]
    ring
  rw [← sum_subset (subset_univ (univ.image Φ)) (fun L _ hL => by
      rw [hzero L (by simpa using hL), mul_zero]), sum_image hΦ.injOn, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hone (ε : {e // T.InnerEdge e} → A → ℤˣ) :
      ∏ p : F × Fin 3, T.sgn ε (T.side p.1 p.2) (Φ u p.1 p.2) = 1 := by
    rw [hprod (T.sgn ε) u]
    refine prod_eq_one fun e _ => ?_
    by_cases h : T.InnerEdge e
    · rw [h, pow_two, sgn_mul_self]
    · simp [sgn_of_not_inner _ h]
  simp only [hone, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [show (∏ p : F × Fin 3, x (T.side p.1 p.2) (Φ u p.1 p.2)) = _ from hprod x u]
  rw [mul_comm]; rfl

/-- **The sign average of the product over the faces.** -/
theorem IsDisc.sum_sgn_prod_one_add (hT : T.IsDisc) (σ : A → A → A → ℝ) (x : E → A → ℝ) (β : ℝ) :
    ∑ ε : {e // T.InnerEdge e} → A → ℤˣ, ∏ f, (1 + β * T.faceVal σ (T.signed ε x) f) =
      Fintype.card ({e // T.InnerEdge e} → A → ℤˣ) *
        (1 + β ^ Fintype.card F *
          ∑ u : E → A, T.faceSign σ u * ∏ e, x e (u e) ^ (T.flags e).card) := by
  classical
  simp only [prod_one_add, prod_mul_distrib, prod_const, powerset_univ]
  rw [sum_comm]
  simp only [← mul_sum]
  obtain ⟨e₀, he₀⟩ := hT.exists_bdry
  obtain ⟨p₀, -⟩ := card_eq_one.mp he₀
  have hne : (∅ : Finset F) ≠ univ := (univ_nonempty_iff.mpr ⟨p₀.1⟩).ne_empty.symm
  rw [← sum_subset (subset_univ {∅, univ}), sum_pair hne, hT.sum_sgn_prod_univ]
  · simp only [card_empty, pow_zero, prod_empty, sum_const, card_univ, nsmul_eq_mul, one_mul,
      mul_one]
    ring
  · intro S _ hS
    simp only [mem_insert, mem_singleton, not_or] at hS
    rw [hT.sum_sgn_prod_eq_zero σ x (nonempty_iff_ne_empty.mpr hS.1) hS.2, mul_zero]

omit [DecidableEq A]
variable [AddCommGroup A] [Module (ZMod 2) A]

/-- If only closed edge labellings contribute and the boundary vectors are supported at the
coboundary of `h`, the sum over edge labellings is a sum over extensions of `h` to the vertices. -/
theorem IsDisc.sum_prod_eq_sum_vertex [DecidableEq V] (hT : T.IsDisc) {σ : A → A → A → ℝ}
    (hσ : ∀ a b c, a + b + c ≠ 0 → σ a b c = 0) (h : V → A) {x : E → A → ℝ}
    (hx : ∀ e, T.BdryEdge e → ∀ a, a ≠ T.cobdry h e → x e a = 0) :
    ∑ u : E → A, T.faceSign σ u * ∏ e, x e (u e) ^ (T.flags e).card =
      ∑ H : {v // ¬ T.BdryVertex v} → A, T.faceSign σ (T.cobdry (T.extend h H)) *
        ∏ e, x e (T.cobdry (T.extend h H) e) ^ (T.flags e).card := by
  classical
  rw [← sum_image (s := univ) (g := fun H => T.cobdry (T.extend h H))
    (f := fun u => T.faceSign σ u * ∏ e, x e (u e) ^ (T.flags e).card)
    (hT.cobdry_extend_injective h).injOn]
  refine (sum_subset (subset_univ _) fun u _ hu => ?_).symm
  by_cases hc : T.curl u = 0
  · have : ∃ e, T.BdryEdge e ∧ u e ≠ T.cobdry h e := by
      by_contra hcon
      push Not at hcon
      obtain ⟨H, hH⟩ := hT.exists_cobdry_eq h hc hcon
      exact hu (mem_image.mpr ⟨H, mem_univ _, hH⟩)
    obtain ⟨e, he, hne⟩ := this
    rw [prod_eq_zero (mem_univ e) (by rw [hx e he _ hne, he, pow_one]), mul_zero]
  · obtain ⟨f, hf⟩ := Function.ne_iff.mp hc
    rw [faceSign, prod_eq_zero (mem_univ f) (hσ _ _ _ hf), zero_mul]

omit [AddCommGroup A] [Module (ZMod 2) A] [Fintype A] [Fintype V] in
/-- A product over the faces of a function of their sides is a product over the edges. -/
theorem prod_faces_eq_prod_edges (T : OrientedTriangulation V E F) (y : E → ℝ) :
    ∏ f, (y (T.side f 0) * y (T.side f 1) * y (T.side f 2)) = ∏ e, y e ^ (T.flags e).card := by
  have h1 : ∏ f, (y (T.side f 0) * y (T.side f 1) * y (T.side f 2)) =
      ∏ p : F × Fin 3, y (T.side p.1 p.2) := by
    rw [Fintype.prod_prod_type]
    exact prod_congr rfl fun f _ => by rw [Fin.prod_univ_three]
  rw [h1, ← prod_fiberwise univ (fun p : F × Fin 3 => T.side p.1 p.2)]
  refine prod_congr rfl fun e _ => ?_
  rw [← prod_const]
  exact prod_congr rfl fun p hp => by rw [mem_flags.mp hp]

omit [Fintype F] [DecidableEq E] [AddCommGroup A] [Module (ZMod 2) A] [Fintype V] [Fintype E] in
/-- In an algebra spanned by `w a`, a linear functional of the product `(x y) z` over the sides of a
face is the trilinear form whose coefficients are its values on the products of the `w a`. -/
theorem faceVal_eq {R : Type*} [NonUnitalNonAssocRing R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (w : A → R) (re : R →ₗ[ℝ] ℝ) (x : E → A → ℝ) (f : F) :
    T.faceVal (fun a b c => re (w a * w b * w c)) x f =
      re ((∑ a, x (T.side f 0) a • w a) * (∑ a, x (T.side f 1) a • w a) *
        ∑ a, x (T.side f 2) a • w a) := by
  let φ : (Fin 3 → A) ≃ (A × A) × A :=
    { toFun := fun l => ((l 0, l 1), l 2)
      invFun := fun p => ![p.1.1, p.1.2, p.2]
      left_inv := fun l => by funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hφ (l) : φ l = ((l 0, l 1), l 2) := rfl
  rw [sum_mul_sum, ← Fintype.sum_prod_type', sum_mul_sum, ← Fintype.sum_prod_type', map_sum,
    ← φ.sum_comp, faceVal]
  refine sum_congr rfl fun l _ => ?_
  simp only [hφ, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
    Fin.prod_univ_three]
  ring

end LGT.Euclidean.OrientedTriangulation
