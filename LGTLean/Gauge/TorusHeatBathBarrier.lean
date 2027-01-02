/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarStrip
import LGTLean.Gauge.TorusHeatBathGap

/-!
# Slow single-link relaxation on the torus from a plaquette barrier

Let `a` be the nonnegative plaquette action and `u` an observable. Suppose the sum
of two charges is determined by the ordered product whenever their joint action
is below `b`. Suppose also that every boundary product admits a length-`k` filling
of cost at most `s`, and a second filling of cost at most `t` with a uniformly
different total charge.

One link update can then change total charge only if at one endpoint two adjacent
faces cost at least `b`. Replacing two columns by cheap fillings removes at least
`b - 2s` of action. Disjoint strips contribute to the variance at cost at most
`max s t`. In particular, for `s ≤ t` any exponent strictly below `b - 2s - t`
is a lower bound on the exponential growth rate of the inverse heat-bath gap,
uniformly on all tori with height at least `k ≥ 2` and width at least two.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT

open HeatBath

variable {G : Type*} [Group G]

/-- Local data certifying a low-temperature obstruction. The two fillings and the
barrier are properties of the group and the plaquette interactions alone. -/
structure PlaquetteBarrier [TopologicalSpace G] (a u : G → ℝ)
    (k : ℕ) (b s t d : ℝ) : Prop where
  /-- Strip length. -/
  length : 2 ≤ k
  /-- The first filling is cheap. -/
  cost : s ≤ t
  /-- Separation from an arbitrary target value. -/
  separation : 0 < d
  /-- Regularity of the action. -/
  continuous : Continuous a
  /-- Regularity of the charge. -/
  continuous_charge : Continuous u
  /-- Action is basepoint independent. -/
  central : ∀ g h, a (h * g * h⁻¹) = a g
  /-- Charge is basepoint independent. -/
  central_charge : ∀ g h, u (h * g * h⁻¹) = u g
  /-- The action has been shifted to be nonnegative. -/
  nonneg : ∀ g, 0 ≤ a g
  /-- Two cheap pairs with the same product have the same charge. -/
  pair : ∀ p q r z, p * q = r * z → a p + a q < b → a r + a z < b →
    u p + u q = u r + u z
  /-- Separated fillings with prescribed product. -/
  fill : ∀ g, ∃ l r : List G, l.length = k ∧ r.length = k ∧ l.prod = g ∧ r.prod = g ∧
    (l.map a).sum ≤ s ∧ (r.map a).sum ≤ t ∧ 2 * d ≤ |(l.map u).sum - (r.map u).sum|

namespace PlanarChart

variable {E : Type*} [DecidableEq E] {W : (E → G) → ℝ} {w : G → ℝ}
  {M N k : ℕ} (C : PlanarChart W w M N)

/-- Two strips permit a cheap refilling of any adjacent pair in the lower left
corner, regardless of the orientation of the link. -/
private def twoStrips (k : ℕ) : Finset E := C.strip 0 0 k ∪ C.strip 1 0 k

/-- Sum over the first two columns up to height `k`. -/
def twoSum (a : G → ℝ) (x : E → G) (k : ℕ) : ℝ :=
  C.stripSum a x 0 0 k + C.stripSum a x 1 0 k

omit [DecidableEq E] in
private theorem pair_le_twoSum {i j : ℕ} (hij : i + j = 1) (hk : 2 ≤ k)
    (x : E → G) (f : G → ℝ) (hf : ∀ g, 0 ≤ f g) :
    f (planarHolonomy C.h C.v x 0 0) + f (planarHolonomy C.h C.v x i j) ≤
      C.twoSum f x k := by
  have h₀ (v l n) : 0 ≤ C.stripSum f x v l n := sum_nonneg fun _ _ ↦ hf _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [twoSum, stripSum_succ, stripSum_succ, stripSum_succ]
  rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num only <;> linarith [h₀ 0 2 n, h₀ 1 1 (n + 1), hf (planarHolonomy C.h C.v x 1 0),
      hf (planarHolonomy C.h C.v x 0 1)]

private theorem link_pair_indices [TopologicalSpace G] [IsTopologicalGroup G]
    (hM : 2 ≤ M) (hN : 2 ≤ N)
    {e : E} (he : e = C.h 0 1 ∨ e = C.v 1 0) :
    ∃ i j : ℕ, i + j = 1 ∧ ∃ p q : C(E → G, G), ∀ x : E → G,
      (∀ r l, r < M → l < N → (r, l) ∉ ({(0, 0), (i, j)} : Finset (ℕ × ℕ)) →
        ∀ y, AgreeOff {e} x y → planarHolonomy C.h C.v x r l = planarHolonomy C.h C.v y r l) ∧
      ∀ t : G, ∀ f : G → ℝ, (∀ g h, f (h * g * h⁻¹) = f g) →
        f (planarHolonomy C.h C.v (Function.update x e t) 0 0) +
        f (planarHolonomy C.h C.v (Function.update x e t) i j) = f (p x * t) + f (t⁻¹ * q x) := by
  rcases he with rfl | rfl
  · refine ⟨0, 1, rfl,
      ⟨fun x ↦ (x (C.v 1 0))⁻¹ * (x (C.h 0 0))⁻¹ * x (C.v 0 0), by fun_prop⟩,
      ⟨fun x ↦ x (C.v 0 1) * x (C.h 0 2) * (x (C.v 1 1))⁻¹, by fun_prop⟩,
      fun x ↦ ⟨?_, ?_⟩⟩
    · intro r l hr hl h y hy
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      apply C.planarHolonomy_congr (i₀ := 0) (j₀ := 0) (i₁ := 1) (j₁ := 2)
        (by omega) hN hr hl (by omega)
      intro z hz
      apply hy
      rw [mem_singleton]
      rintro rfl
      exact hz ((C.h_mem_region (by omega) hN (by omega) (by omega)).mpr (by omega))
    · intro t f hf
      have hv (r l) (hr : r ≤ M) (hl : l < N) : C.v r l ≠ C.h 0 1 :=
        C.v_ne_h hr hl (by omega) (by omega) (by omega)
      have hh (l) (hl : l ≤ N) (hl' : l ≠ 1) : C.h 0 l ≠ C.h 0 1 :=
        fun h ↦ hl' (C.h_inj (by omega) hl (by omega) (by omega) (by omega) h).2
      simp only [ContinuousMap.coe_mk, planarHolonomy, Function.update_self,
        Function.update_of_ne (hv 0 0 (by omega)
        (by omega)), Function.update_of_ne (hv 0 1 (by omega) (by omega)),
        Function.update_of_ne (hv 1 0 (by omega) (by omega)),
        Function.update_of_ne (hv 1 1 (by omega) (by omega)),
        Function.update_of_ne (hh 0 (by omega) (by omega)),
        Function.update_of_ne (hh 2 (by omega) (by omega)), Nat.zero_add, Nat.reduceAdd]
      congr 1
      · rw [← hf _ (x (C.v 1 0))⁻¹]
        congr 1
        group
      · congr 1
        group
  · refine ⟨1, 0, rfl,
      ⟨fun x ↦ x (C.h 1 1) * (x (C.v 2 0))⁻¹ * (x (C.h 1 0))⁻¹, by fun_prop⟩,
      ⟨fun x ↦ (x (C.h 0 0))⁻¹ * x (C.v 0 0) * x (C.h 0 1), by fun_prop⟩,
      fun x ↦ ⟨?_, ?_⟩⟩
    · intro r l hr hl h y hy
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      apply C.planarHolonomy_congr (i₀ := 0) (j₀ := 0) (i₁ := 2) (j₁ := 1)
        hM (by omega) hr hl (by omega)
      intro z hz
      apply hy
      rw [mem_singleton]
      rintro rfl
      exact hz ((C.v_mem_region hM (by omega) (by omega) (by omega)).mpr (by omega))
    · intro t f hf
      have hh (r l) (hr : r < M) (hl : l ≤ N) : C.h r l ≠ C.v 1 0 :=
        C.h_ne_v hr hl (by omega) (by omega) (by omega)
      have hv (r) (hr : r ≤ M) (hr' : r ≠ 1) : C.v r 0 ≠ C.v 1 0 :=
        fun h ↦ hr' (C.v_inj hr (by omega) (by omega) (by omega) (by omega) h).1
      simp only [ContinuousMap.coe_mk, planarHolonomy, Function.update_self,
        Function.update_of_ne (hh 0 0 (by omega)
        (by omega)), Function.update_of_ne (hh 0 1 (by omega) (by omega)),
        Function.update_of_ne (hh 1 0 (by omega) (by omega)),
        Function.update_of_ne (hh 1 1 (by omega) (by omega)),
        Function.update_of_ne (hv 0 (by omega) (by omega)),
        Function.update_of_ne (hv 2 (by omega) (by omega)), Nat.zero_add, Nat.reduceAdd]
      rw [add_comm]
      congr 1
      · rw [← hf _ ((x (C.h 1 0))⁻¹ * t)⁻¹]
        congr 1
        group
      · rw [← hf _ t⁻¹]
        congr 1
        group

omit [DecidableEq E] in
/-- A single update affects a fixed pair of faces. At suitable basepoints their
holonomies are `p x * t` and `t⁻¹ * q x` with continuous staples `p`, `q`.
Only `t` depends on the updated link. -/
theorem link_faces [TopologicalSpace G] [IsTopologicalGroup G] (hM : 2 ≤ M) (hN : 2 ≤ N)
    {e : E} (he : e = C.h 0 1 ∨ e = C.v 1 0) :
    ∃ D ⊆ range M ×ˢ range N, #D = 2 ∧
      (∀ x f, (∀ g, 0 ≤ f g) → ∀ k, 2 ≤ k → C.faceSum f x D ≤ C.twoSum f x k) ∧
      ∃ p q : C(E → G, G), ∀ x y, AgreeOff {e} x y →
        ∀ f : G → ℝ, (∀ g h, f (h * g * h⁻¹) = f g) →
          C.total f y - C.total f x = C.faceSum f y D - C.faceSum f x D ∧
          C.faceSum f y D = f (p x * y e) + f ((y e)⁻¹ * q x) := by
  classical
  obtain ⟨i, j, hij, p, q, hu⟩ := C.link_pair_indices hM hN he
  let D := ({(0, 0), (i, j)} : Finset (ℕ × ℕ))
  have ht : D ⊆ range M ×ˢ range N := by
    rintro ⟨r, l⟩ h
    simp only [D, mem_insert, mem_singleton, Prod.mk.injEq, mem_product, mem_range] at h ⊢
    omega
  have hn : (0, 0) ∉ ({(i, j)} : Finset (ℕ × ℕ)) := by
    simp only [mem_singleton, Prod.mk.injEq]
    omega
  refine ⟨D, ht, by unfold D; rw [card_insert_of_notMem hn, card_singleton],
    ?_, p, q, ?_⟩
  · intro x f hf k hk
    unfold faceSum D
    rw [sum_insert hn, sum_singleton]
    exact C.pair_le_twoSum hij hk x f hf
  intro x
  obtain ⟨hout, hp⟩ := hu x
  intro y hy f hf
  constructor
  · refine C.total_sub_of_congr f ht ?_
    rintro ⟨r, l⟩ h h'
    simp only [mem_product, mem_range] at h
    exact (hout _ _ h.1 h.2 h' _ hy).symm
  · have heq : Function.update x e (y e) = y := by
      funext r
      by_cases hr : r = e
      · simp [hr]
      rw [Function.update_of_ne hr]
      exact hy _ (by simp [hr])
    unfold faceSum D
    rw [sum_insert hn, sum_singleton]
    simpa only [heq] using hp (y e) f hf

omit [DecidableEq E] in
private theorem link_pair (hM : 2 ≤ M) (hk : 2 ≤ k) (hN : k ≤ N)
    {e : E} (he : e = C.h 0 1 ∨ e = C.v 1 0) (x : E → G) :
    ∃ p q : G, ∀ y, AgreeOff {e} x y → ∀ f : G → ℝ, (∀ g h, f (h * g * h⁻¹) = f g) →
      C.total f y - C.total f x =
        f (p * y e) + f ((y e)⁻¹ * q) - (f (p * x e) + f ((x e)⁻¹ * q)) ∧
      ((∀ g, 0 ≤ f g) → f (p * y e) + f ((y e)⁻¹ * q) ≤ C.twoSum f y k) := by
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨D, _, _, hd, p, q, hu⟩ := C.link_faces hM (hk.trans hN) he
  have hp := hu x
  refine ⟨p x, q x, ?_⟩
  intro y hy f hf
  rw [← (hp y hy f hf).2, ← (hp x (fun _ _ ↦ rfl) f hf).2]
  exact ⟨(hp y hy f hf).1, fun h ↦ hd y f h k hk⟩

variable [TopologicalSpace G] {a u : G → ℝ} {b s t d : ℝ}
  (P : PlaquetteBarrier a u k b s t d)

include P in
private theorem remove_pair (hM : 2 ≤ M) (hN : k ≤ N)
    (x : E → G) (hx : b ≤ C.twoSum a x k) :
    ∃ y, AgreeOff (C.twoStrips k) x y ∧ C.total a y ≤ C.total a x - (b - 2 * s) := by
  have hfill : CanFill a k s := by
    intro g
    obtain ⟨l, _, hl, _, hp, _, hc, -⟩ := P.fill g
    exact ⟨l, hl, hp, hc⟩
  obtain ⟨z, hz, _, h⟩ := C.fill_disjoint_strips (i := 0) (j := 0) (k := 1) (l := 0)
    (by omega) (by omega) hM (by omega) (by omega) P.central hfill x
  exact ⟨z, hz, h.trans (sub_le_sub_left (sub_le_sub_right hx _) _)⟩

include P in
private theorem separated_strip {i j : ℕ} (hi : i < M) (hj : j + k ≤ N)
    (x : E → G) (c : ℝ) :
    ∃ y, AgreeOff (C.strip i j k) x y ∧ C.total a y ≤ C.total a x + t ∧
      d ≤ |C.total u y - c| := by
  obtain ⟨l, r, hl, hr, hp, hq, hc, he, hd⟩ := P.fill (C.stripHol x i j k)
  obtain ⟨y, hy, hfy⟩ := C.fill_strip hi hj x l hl hp
  obtain ⟨z, hz, hfz⟩ := C.fill_strip hi hj x r hr hq
  have h₀ : 0 ≤ C.stripSum a x i j k := sum_nonneg fun _ _ ↦ P.nonneg _
  by_cases h : d ≤ |C.total u y - c|
  · refine ⟨y, hy, ?_, h⟩
    linarith only [C.total_sub_of_strip hi hj a hy, (hfy a P.central).le.trans hc, h₀, P.cost]
  refine ⟨z, hz, ?_, ?_⟩
  · linarith only [C.total_sub_of_strip hi hj a hz, (hfz a P.central).le.trans he, h₀]
  rw [← hfy u P.central_charge, ← hfz u P.central_charge,
    ← C.total_sub_of_strip hi hj u (hy.symm.trans hz)] at hd
  have h' := abs_sub_le (C.total u y) c (C.total u z)
  rw [abs_sub_comm c] at h'
  linarith only [h, hd, h']

include P in
omit [DecidableEq E] in
private theorem endpoint_cost (hM : 2 ≤ M) (hN : k ≤ N)
    {e : E} (he : e = C.h 0 1 ∨ e = C.v 1 0) {L : ℝ} (hL : ∀ g, |u g| ≤ L)
    (x y : E → G) (hxy : AgreeOff {e} x y) :
    |C.total u x - C.total u y| ≤ 4 * L ∧
      (C.total u x ≠ C.total u y → b ≤ C.twoSum a x k ∨ b ≤ C.twoSum a y k) := by
  obtain ⟨p, q, hp⟩ := C.link_pair hM P.length hN he x
  have hu := (hp y hxy u P.central_charge).1
  constructor
  · rw [abs_sub_comm, hu, abs_le]
    constructor <;> linarith only [abs_le.mp (hL (p * y e)), abs_le.mp (hL ((y e)⁻¹ * q)),
      abs_le.mp (hL (p * x e)), abs_le.mp (hL ((x e)⁻¹ * q))]
  · intro h
    by_contra! hb
    have h₁ := ((hp y hxy a P.central).2 P.nonneg).trans_lt hb.2
    have h₂ := ((hp x (fun _ _ ↦ rfl) a P.central).2 P.nonneg).trans_lt hb.1
    rw [P.pair _ _ _ _ (by group) h₁ h₂, sub_self] at hu
    exact h (sub_eq_zero.mp hu).symm

end PlanarChart

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- The additive torus observable in the orientation of a planar chart. -/
def torusPlaquetteSum (f : G → ℝ) (x : (ZMod M × ZMod N) × Bool → G) : ℝ :=
  ∑ v : ZMod M × ZMod N, f ((rectangularPlaquette v).holonomy x)⁻¹

/-- Convert a Boltzmann product to a single exponential. Inversion accounts
for the opposite plaquette orientations used by the chart and the torus. -/
theorem torusWeight_exp_eq {a w : G → ℝ} {β c : ℝ}
    (hw : ∀ g, w g = Real.exp (β * (c - a g⁻¹))) (x : (ZMod M × ZMod N) × Bool → G) :
    torusWeight w x = Real.exp (β * (M * (N : ℝ) * c - torusPlaquetteSum a x)) := by
  simp only [torusWeight, hw, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, torusPlaquetteSum]

private def baseChart (G : Type*) [Group G] (v : ZMod M × ZMod N) :=
  torusChart (w := fun _ : G ↦ (1 : ℝ)) (fun _ _ ↦ rfl) v

private theorem torusPlaquetteSum_eq {f : G → ℝ} (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (v : ZMod M × ZMod N) (x : (ZMod M × ZMod N) × Bool → G) :
    torusPlaquetteSum f x = (baseChart G v).total f x := by
  let w (g : G) := Real.exp (f g⁻¹)
  have hw : ∀ g h, w (h * g * h⁻¹) = w g := by
    intro g h
    simp [w, ← mul_assoc, hf]
  apply Real.exp_injective
  rw [torusPlaquetteSum, Real.exp_sum, PlanarChart.total, Real.exp_sum]
  change torusWeight w x = _
  rw [(torusChart hw v).weight_eq]
  change 1 * _ = _
  rw [one_mul]
  apply prod_congr rfl
  intro p _
  simp only [w, inv_inv]
  rfl

/-- A translated chart gives the same total for a central plaquette observable. -/
theorem torusPlaquetteSum_eq_total {f w : G → ℝ} (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (hw : ∀ g h, w (h * g * h⁻¹) = w g) (v : ZMod M × ZMod N) :
    torusPlaquetteSum f = (torusChart hw v).total f :=
  funext (torusPlaquetteSum_eq hf v)

private theorem link_origin (e : (ZMod M × ZMod N) × Bool) :
    ∃ v : ZMod M × ZMod N, e = (baseChart G v).h 0 1 ∨ e = (baseChart G v).v 1 0 := by
  obtain ⟨⟨i, j⟩, _ | _⟩ := e
  · exact ⟨(i, j - 1), Or.inl (by simp [baseChart, torusChart])⟩
  · exact ⟨(i - 1, j), Or.inr (by simp [baseChart, torusChart])⟩

/-- Place a given link in the standard pair position by translating the chart. -/
theorem exists_chart_of_link {w : G → ℝ} (hw : ∀ g h, w (h * g * h⁻¹) = w g)
    (e : (ZMod M × ZMod N) × Bool) :
    ∃ v : ZMod M × ZMod N, e = (torusChart hw v).h 0 1 ∨ e = (torusChart hw v).v 1 0 :=
  link_origin (G := G) e

namespace PlaquetteBarrier

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a u : G → ℝ} {k : ℕ} {b s t d β δ : ℝ}

private theorem change_neighbourhood {f : G → ℝ} (hf : Continuous f) (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧
      ∀ p q : G, ∀ v ∈ V, |f (p * v) + f (v⁻¹ * q) - (f p + f q)| ≤ δ := by
  let D (r : G × G × G) := |f (r.2.1 * r.1) + f (r.1⁻¹ * r.2.2) - (f r.2.1 + f r.2.2)|
  have hD : Continuous D := by unfold D; fun_prop
  have hs : ({1} : Set G) ×ˢ (Set.univ : Set (G × G)) ⊆ {r | D r < δ} := by
    rintro ⟨v, p, q⟩ ⟨hv, _⟩
    change v = 1 at hv
    simp [D, hv, hδ]
  obtain ⟨V, _, ho, _, hv, hw, h⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (isOpen_lt hD continuous_const) hs
  exact ⟨V, ho, hv rfl, fun p q v ht ↦ le_of_lt (h (a := (v, p, q))
    ⟨ht, hw (Set.mem_univ _)⟩)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Transport a uniform two-plaquette continuity bound to arbitrary periodic lattices. -/
theorem smallChanges {f : G → ℝ} {V : Set G} (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (hv : ∀ p q : G, ∀ v ∈ V, |f (p * v) + f (v⁻¹ * q) - (f p + f q)| ≤ δ) :
    SmallChanges (torusPlaquetteSum (M := M) (N := N) f) V δ := by
  intro x e t ht
  obtain ⟨v, he⟩ := link_origin (G := G) e
  obtain ⟨p, q, hp⟩ := (baseChart G v).link_pair hM hN le_rfl he x
  let y := Function.update x e (x e * t)
  have hy : AgreeOff {e} x y := fun i hi ↦ (Function.update_of_ne (by simpa using hi) _ _).symm
  rw [torusPlaquetteSum_eq hf v, torusPlaquetteSum_eq hf v, (hp y hy f hf).1]
  simpa only [y, Function.update_self, mul_inv_rev, mul_assoc] using hv (p * x e) ((x e)⁻¹ * q) t ht

/-- Uniform continuity under a one-link change, independent of the two side lengths. -/
theorem exists_smallChanges {f : G → ℝ} (hf : Continuous f)
    (hc : ∀ g h, f (h * g * h⁻¹) = f g) (hδ : 0 < δ) :
    ∃ V : Set G, IsOpen V ∧ 1 ∈ V ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → 2 ≤ N →
      SmallChanges (torusPlaquetteSum (M := M) (N := N) f) V δ := by
  obtain ⟨V, ho, h1, hv⟩ := change_neighbourhood hf hδ
  exact ⟨V, ho, h1, fun hM hN ↦ smallChanges hM hN hc hv⟩

private theorem le_twice_tiles {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n ≤ 2 * k * (n / k) := by
  have hq : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa)
  have hu : n < (n / k + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have hv : k ≤ n / k * k := by simpa using Nat.mul_le_mul_right k hq
  rw [add_mul, one_mul] at hu
  rw [mul_assoc, mul_comm k]
  omega

/-- Two links per face, and less than half of each side length lost to rounding. -/
theorem torus_packing {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hM : m ≤ M) (hN : n ≤ N) :
    (#(univ : Finset ((ZMod M × ZMod N) × Bool)) : ℝ) ≤
      8 * ↑(m * n) * ↑(M / m * (N / n)) := by
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, ZMod.card, ZMod.card]
  have h : M * N * 2 ≤ 8 * (m * n) * (M / m * (N / n)) := calc
    _ ≤ 2 * m * (M / m) * (2 * n * (N / n)) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_twice_tiles hm hM) (le_twice_tiles hn hN))
    _ = _ := by ring
  exact_mod_cast h

private theorem packing {k : ℕ} (hk : 0 < k) (hN : k ≤ N) :
    (#(univ : Finset ((ZMod M × ZMod N) × Bool)) : ℝ) ≤
      4 * (k : ℝ) * ↑(M / 1 * (N / k)) := by
  rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, ZMod.card, ZMod.card,
    Nat.div_one]
  have h : M * N * 2 ≤ 4 * k * (M * (N / k)) := calc
    _ ≤ M * (2 * k * (N / k)) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_twice_tiles hk hN))
    _ = _ := by ring
  exact_mod_cast h

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (P : PlaquetteBarrier a u k b s t d)
  {U : Weight ((ZMod M × ZMod N) × Bool) G} {F : C((ZMod M × ZMod N) × Bool → G, ℝ)}
  {V : Set G} {L K c ε : ℝ}

include P in
private theorem fixed_bound (hM : 2 ≤ M) (hN : k ≤ N)
    (hV : IsOpen V) (h1 : (1 : G) ∈ V)
    (hδ : 0 ≤ δ) (he : (↑(2 * k) : ℝ) * δ ≤ ε) (hd : ε < d)
    (hD : SmallChanges (torusPlaquetteSum (M := M) (N := N) a) V δ) (hF : SmallChanges F V δ)
    (hf : ∀ x, F x = torusPlaquetteSum u x) (hL : 0 < L) (hLu : ∀ g, |u g| ≤ L)
    (hβ : 0 ≤ β) (hU : ∀ x, U.val x = Real.exp (β * (c - torusPlaquetteSum a x)))
    (h : U.Poincare (fun _ ↦ ν) univ K) :
    (ν.real V ^ (2 * k) * Real.exp (-(β * (t + ε))) * (d - ε) ^ 2) /
      (4 * (k : ℝ) * ((4 * L) ^ 2 / (ν.real V ^ (2 * k) *
        Real.exp (β * (b - 2 * s - ε))))) ≤ K := by
  let C := baseChart G (0 : ZMod M × ZMod N)
  have hk : 0 < k := lt_of_lt_of_le (by decide) P.length
  have hv : 0 < ν.real V :=
    ENNReal.toReal_pos (hV.measure_pos ν ⟨1, h1⟩).ne' (measure_ne_top _ _)
  have hde := sub_pos.mpr hd
  refine C.ge_of_rectangles (fun _ ↦ ν) (m := 1) (by decide) hk (by omega) hN
    P.continuous P.continuous_charge
    (U := U) (F := F) (β := β) (c := c)
    (fun x ↦ by rw [hU, torusPlaquetteSum_eq P.central (0 : ZMod M × ZMod N)])
    (fun x ↦ by rw [hf, torusPlaquetteSum_eq P.central_charge (0 : ZMod M × ZMod N)])
    (fun e ↦ U.energy (fun _ ↦ ν) {e} F) (fun e ↦ U.energy_nonneg _ _ _) (h F)
    (by positivity) (packing hk hN) (by positivity) (by positivity) ?_ ?_
  · intro i j hi hj
    have hm : #(C.strip i j k) ≤ 2 * k := (C.strip_card i j k).trans (by omega)
    refine U.energy_ge_of_fillings ν hV hm hδ he hd.le hD hF hβ hU ?_
    intro x z
    simp only [hf, torusPlaquetteSum_eq P.central (0 : ZMod M × ZMod N),
      torusPlaquetteSum_eq P.central_charge (0 : ZMod M × ZMod N)]
    exact C.separated_strip P hi hj x z
  · intro e
    obtain ⟨v, hev⟩ := link_origin (G := G) e
    let D := baseChart G v
    have hm : #(D.twoStrips k) ≤ 2 * k := (card_union_le _ _).trans
      ((Nat.add_le_add (D.strip_card 0 0 k) (D.strip_card 1 0 k)).trans (by omega))
    refine U.energy_le_of_barrier ν (Bad := fun x ↦ b ≤ D.twoSum a x k) hV h1 hm
      hδ he hD hβ hU ?_ ?_
    · intro x hx
      simp only [torusPlaquetteSum_eq P.central v]
      exact D.remove_pair P hM hN x hx
    · intro x y hxy
      simp only [hf, torusPlaquetteSum_eq P.central_charge v]
      exact D.endpoint_cost P hM hN hev hLu x y hxy

include P in
/-- **Uniform low-temperature lower bound for the inverse heat-bath gap.**
The prefactor is independent of the number of plaquettes, aspect ratio, coupling,
and choice of additive constant in the action. This allows arbitrary joint volume
and low-temperature limits. -/
theorem poincare_ge {η : ℝ} (hη : η < b - 2 * s - t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M N : ℕ} [NeZero M] [NeZero N], 2 ≤ M → k ≤ N →
      ∀ {β c K : ℝ} {U : Weight ((ZMod M × ZMod N) × Bool) G}, 0 ≤ β →
      (∀ x, U.val x = Real.exp (β * (c - torusPlaquetteSum a x))) →
      U.Poincare (fun _ ↦ ν) univ K → C * Real.exp (β * η) ≤ K := by
  let ε := min (d / 2) ((b - 2 * s - t - η) / 2)
  have hd : ε < d := (min_le_left _ _).trans_lt (half_lt_self P.separation)
  have hε : 0 < ε := lt_min (half_pos P.separation) (half_pos (sub_pos.mpr hη))
  have hη' : η ≤ b - 2 * s - ε - (t + ε) := by
    linarith only [show ε ≤ (b - 2 * s - t - η) / 2 from min_le_right _ _]
  have hk : 0 < k := lt_of_lt_of_le (by decide) P.length
  let δ := ε / (↑(2 * k) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (↑(2 * k) : ℝ) * δ ≤ ε := by
    unfold δ
    exact (mul_div_cancel₀ _ (by positivity)).le
  obtain ⟨V, hV, h1, hv⟩ := exists_smallChanges P.continuous P.central hδ
  obtain ⟨T, hT, h2, ht⟩ := exists_smallChanges P.continuous_charge P.central_charge hδ
  let D := V ∩ T
  have hD : IsOpen D := hV.inter hT
  have hD₁ : (1 : G) ∈ D := ⟨h1, h2⟩
  have hm : 0 < ν.real D :=
    ENNReal.toReal_pos (hD.measure_pos ν ⟨1, hD₁⟩).ne' (measure_ne_top _ _)
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous_charge.continuousOn
  let L := max 1 A
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hu (g : G) : |u g| ≤ L := by
    rw [← Real.norm_eq_abs]
    exact (hA g (Set.mem_univ _)).trans (le_max_right _ _)
  have hp := sub_pos.mpr hd
  refine ⟨(ν.real D ^ (2 * k)) ^ 2 * (d - ε) ^ 2 / (4 * k * (4 * L) ^ 2), by positivity, ?_⟩
  intro M N _ _ hM hN β c K U hβ hU hK
  let F : C((ZMod M × ZMod N) × Bool → G, ℝ) :=
    ⟨torusPlaquetteSum u, by
      have h : torusPlaquetteSum (M := M) (N := N) u =
          (baseChart G (0 : ZMod M × ZMod N)).total u :=
        funext (torusPlaquetteSum_eq P.central_charge 0)
      rw [h]
      exact PlanarChart.continuous_total _ P.continuous_charge⟩
  have h₁ : SmallChanges (torusPlaquetteSum (M := M) (N := N) a) D δ :=
    fun x e t h ↦ hv hM (P.length.trans hN) x e t h.1
  have h₂ : SmallChanges F D δ :=
    fun x e t h ↦ ht hM (P.length.trans hN) x e t h.2
  refine le_trans ?_ (P.fixed_bound ν hM hN hD hD₁ hδ.le he hd h₁ h₂ (fun _ ↦ rfl)
    hL hu hβ hU hK)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη' hβ)) (by positivity)) ?_
  rw [mul_sub β _ (t + ε), sub_eq_add_neg _ (β * (t + ε)), Real.exp_add]
  apply le_of_eq
  field_simp

end PlaquetteBarrier

end LGT
