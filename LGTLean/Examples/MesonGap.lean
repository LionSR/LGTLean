/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonLabels

/-!
# A local change of a meson changes the energy

On an open chain with staggered fermions let `X` be an interval of links and vertices that does not
contain both ends of a meson. Consider a gauge-invariant operator on `X` that conserves the number
of the fermions, and a state with the labels of the meson in `X` and singlets at the vertices of
`LGT.YangMills.MatterSites.closedVertices`. `LGT.YangMills.MatterSites.meson_gap`: **if the labels
in `X` change, then the energy in `X` changes by at least `a C(A)`, upwards or downwards**, if
`a C(A) (|X| + 1) ≤ M`.

If the number of the quarks in `X` does not grow, then there is the same number of them in `X`, that
is none or one. Without quarks the flux cannot change. One quark can only have moved, and the length
of the string has changed by the distance.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J} {A : ι}
  {L y₁ y₂ : ℕ} {f : Fin (L + 1) → Bool} {X : Finset (Fin L ⊕ Fin (L + 1))}
  {x y : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n} {C : ι → ℝ} {a M : ℝ}

/-! ### Intervals -/

/-- The position of a link or a vertex; the link `e` is between the vertices `e` and `e + 1`. -/
def sitePosition : Fin L ⊕ Fin (L + 1) → ℕ := Sum.elim (fun e ↦ 2 * e + 1) fun v ↦ 2 * v

/-- The sets that contain all sites between two of their sites. -/
def IsChainInterval (X : Finset (Fin L ⊕ Fin (L + 1))) : Prop :=
  ∀ s ∈ X, ∀ u ∈ X, ∀ t, sitePosition s ≤ sitePosition t → sitePosition t ≤ sitePosition u → t ∈ X

theorem IsChainInterval.union {X X' : Finset (Fin L ⊕ Fin (L + 1))} (h : IsChainInterval X)
    (h' : IsChainInterval X') (hd : ¬Disjoint X X') : IsChainInterval (X ∪ X') := by
  obtain ⟨w, hw, hw'⟩ := Finset.not_disjoint_iff.1 hd
  intro s hs u hu t h1 h2
  rw [Finset.mem_union] at hs hu ⊢
  rcases hs with hs | hs <;> rcases hu with hu | hu
  · exact .inl (h s hs u hu t h1 h2)
  · rcases le_total (sitePosition t) (sitePosition w) with h3 | h3
    exacts [.inl (h s hs w hw t h1 h3), .inr (h' w hw' u hu t h3 h2)]
  · rcases le_total (sitePosition t) (sitePosition w) with h3 | h3
    exacts [.inr (h' s hs w hw' t h1 h3), .inl (h w hw u hu t h3 h2)]
  · exact .inr (h' s hs u hu t h1 h2)

/-! ### The labels of the meson -/

variable (o A f y₁ y₂) in
/-- **The labels of a meson in `X`**: one quark at each of the vertices `y₁` and `y₂`, no other
quarks, the representation `A` on the links between them, no flux on the others, and the idle
factors in their idle states. -/
structure IsMesonOn (X : Finset (Fin L ⊕ Fin (L + 1)))
    (x : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) : Prop where
  link : ∀ e, .inl e ∈ X → (x (.inl e)).1.1 = refLabel A o.1 y₁ y₂ e
  idle : ∀ e, .inl e ∈ X → (x (.inl e)).2 = ∅
  site : ∀ v, .inr v ∈ X → (x (.inr v)).1 = o
  matter : ∀ v, .inr v ∈ X → quarkDefect f v (x (.inr v)).2 =
    if (v : ℕ) = y₁ ∨ (v : ℕ) = y₂ then 1 else 0

/-- The link `k` is in `X`. -/
def LinkIn (X : Finset (Fin L ⊕ Fin (L + 1))) (k : ℕ) : Prop :=
  ∃ e : Fin L, (e : ℕ) = k ∧ .inl e ∈ X

variable (y₁ y₂) in
/-- **The vertices at which the colours of the meson in `X` form a singlet**: of the two indices of
the meson at the vertex both are in `X`, or none. -/
def closedVertices (X : Finset (Fin L ⊕ Fin (L + 1))) : Set (Fin (L + 1)) :=
  {v | ((v : ℕ) = y₁ → (.inr v ∈ X ↔ LinkIn X v)) ∧
    ((v : ℕ) = y₂ → (.inr v ∈ X ↔ LinkIn X (v - 1))) ∧
    (y₁ < v → (v : ℕ) < y₂ → (LinkIn X (v - 1) ↔ LinkIn X v))}

/-! ### Vertices with no quark and with one quark -/

/-- The number of the quarks as a natural number. -/
def quarkNat (f : Fin (L + 1) → Bool) (v : Fin (L + 1)) (ν : Finset n) : ℕ :=
  if f v then Fintype.card n - ν.card else ν.card

omit [LinearOrder n] in
theorem quarkDefect_eq_quarkNat (v : Fin (L + 1)) (ν : Finset n) :
    quarkDefect f v ν = quarkNat f v ν := by
  rw [quarkDefect, quarkNat]
  split_ifs
  · rw [Nat.cast_sub (Finset.card_le_univ ν)]
  · rfl

/-- The states with one quark. -/
theorem exists_quarkState {v : Fin (L + 1)} {ν : Finset n} (h : quarkNat f v ν = 1) :
    ∃ i, ν = quarkState (f v) i := by
  rw [quarkNat] at h
  split_ifs at h with hf
  · have h1 : νᶜ.card = 1 := by rw [Finset.card_compl, h]
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    refine ⟨i, ?_⟩
    rw [hf, ← compl_compl ν, hi]
    change _ = Finset.univ.erase i
    ext j
    simp
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    exact ⟨i, by rw [hi, Bool.eq_false_of_not_eq_true hf]; rfl⟩

omit [LinearOrder n] in
/-- The number of the fermions at a vertex with at most one quark. -/
theorem card_add_quarkNat (v : Fin (L + 1)) (ν : Finset n) :
    (ν.card : ℤ) = if f v then (Fintype.card n : ℤ) - quarkNat f v ν else quarkNat f v ν := by
  have h1 := Finset.card_le_univ ν
  rw [quarkNat]
  split_ifs <;> omega

/-! ### The flux along the chain -/

section Sweep

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
  {φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
  (hφ : ∀ v ∈ closedVertices y₁ y₂ X, ∀ h, partialL2 b (FermionFock.basis n) (chain L)
    (fun _ ↦ FermionFock.matter D) X (Pi.mulSingle v h) φ = φ) (hx : φ x ≠ 0)
include hl hr hU hdet hb hO hφ hx

/-- The flux does not change at a closed vertex without a quark. -/
theorem label_step {v : Fin (L + 1)} (hv : v ∈ closedVertices y₁ y₂ X)
    (hq : .inr v ∈ X → quarkNat f v (x (.inr v)).2 = 0) :
    labelBefore o X x v = labelAt o X x v :=
  label_eq_of_neutral hl hr hU hb hO (hφ v hv) hx fun hvX h ↦ by
    have h1 : (x (.inr v)).2 = quarkVacuum n f v :=
      eq_quarkVacuum v _ (by rw [quarkDefect_eq_quarkNat, hq hvX, Nat.cast_zero])
    rw [h1]
    exact charge_quarkVacuum hdet f v h

/-- **From the left to the right**: the flux on the left of the vertex `j` goes on to the link `k`
if there are no quarks. -/
theorem label_sweep_right {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ L)
    (hc : ∀ v : Fin (L + 1), j ≤ v → (v : ℕ) ≤ k → v ∈ closedVertices y₁ y₂ X)
    (hq : ∀ v : Fin (L + 1), j ≤ v → (v : ℕ) ≤ k → .inr v ∈ X →
      quarkNat f v (x (.inr v)).2 = 0) : labelAt o X x k = labelBefore o X x j := by
  induction k, hjk using Nat.le_induction with
  | base => exact (label_step hl hr hU hdet hb hO hφ hx (v := ⟨j, by omega⟩) (hc _ le_rfl le_rfl)
      (hq _ le_rfl le_rfl)).symm
  | succ k hjk ih =>
    rw [← ih (by omega) (fun v h1 h2 ↦ hc v h1 (by omega)) fun v h1 h2 ↦ hq v h1 (by omega)]
    exact (label_step hl hr hU hdet hb hO hφ hx (v := ⟨k + 1, by omega⟩)
      (hc _ (by simp only; omega) le_rfl) (hq _ (by simp only; omega) le_rfl)).symm

omit hl hr hU hdet hb hO hφ hx [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype n]
  [LinearOrder n] in
theorem labelAt_last : labelAt o X x L = o.1 := labelAt_of_notMem fun e he ↦ by omega

/-! ### One quark in the interval -/

variable (hD : (mulVecRepresentation D).IsIrreducible) (hA : A ≠ o.1) (hX : IsChainInterval X)
  (hy : y₁ < y₂) (hyL : y₂ ≤ L) {w : Fin (L + 1)} (hwX : .inr w ∈ X)
  (hw : quarkNat f w (x (.inr w)).2 = 1)
  (hw' : ∀ v, .inr v ∈ X → v ≠ w → quarkNat f v (x (.inr v)).2 = 0)
include hD hA hX hy hyL hwX hw hw'

/-- **The flux next to the left end of the meson**: if there is one quark in `X`, at `w`, then there
is no flux in `X` on the left of `w`, and the representation `A` on the right. -/
theorem label_of_left {v₁ : Fin (L + 1)} (hv₁ : (v₁ : ℕ) = y₁) (hv₁X : .inr v₁ ∈ X)
    (h2 : ∀ v : Fin (L + 1), (v : ℕ) = y₂ → .inr v ∉ X)
    (hAq : Nonempty ((mulVecRepresentation (conjRep (quarkRep D (f w)))).Equiv
      (mulVecRepresentation (R.rep A)))) {e : Fin L} (he : .inl e ∈ X) :
    (x (.inl e)).1.1 = if (w : ℕ) ≤ e then A else o.1 := by
  have hc : ∀ v : Fin (L + 1), (v : ℕ) ≤ e → v ∈ closedVertices y₁ y₂ X := fun v hv ↦ by
    refine ⟨fun h ↦ iff_of_true ?_ ⟨⟨v, by omega⟩, rfl, hX _ hv₁X _ he _ ?_ ?_⟩,
      fun h ↦ (h2 v h (hX _ hv₁X _ he _ ?_ ?_)).elim, fun h h' ↦
        iff_of_true ⟨⟨v - 1, by omega⟩, rfl, hX _ hv₁X _ he _ ?_ ?_⟩
          ⟨⟨v, by omega⟩, rfl, hX _ hv₁X _ he _ ?_ ?_⟩⟩
    · rwa [show v = v₁ from Fin.ext (h.trans hv₁.symm)]
    all_goals simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega
  have hq : ∀ v : Fin (L + 1), (v : ℕ) ≠ w → .inr v ∈ X → quarkNat f v (x (.inr v)).2 = 0 :=
    fun v hv hvX ↦ hw' v hvX fun h ↦ hv (by rw [h])
  rw [← labelAt_of_mem (o := o) he]
  split_ifs with h
  · -- on the right of the quark
    have h3 : labelBefore o X x w = o.1 := by
      by_cases h0 : (w : ℕ) = 0
      · rw [h0]; rfl
      · have h4 := label_sweep_right hl hr hU hdet hb hO hφ hx (j := 0) (k := w - 1)
          (Nat.zero_le _) (by omega) (fun v _ hv ↦ hc v (by omega)) fun v _ hv ↦ hq v (by omega)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk] at h4 ⊢
        exact h4
    obtain ⟨i, hi⟩ := exists_quarkState hw
    have h4 := label_right_of_quark hl hr hU hb hO (hφ w (hc w h)) hx hdet hD hA hwX hi hAq h3
    rcases Nat.eq_or_lt_of_le h with h5 | h5
    · rw [← h5, h4]
    · rw [label_sweep_right hl hr hU hdet hb hO hφ hx (j := w + 1) (k := e) h5 (by omega)
        (fun v _ hv ↦ hc v hv) fun v hv _ ↦ hq v (by omega)]
      exact h4
  · exact label_sweep_right hl hr hU hdet hb hO hφ hx (j := 0) (k := e) (Nat.zero_le _)
      (by omega) (fun v _ hv ↦ hc v hv) fun v _ hv ↦ hq v (by omega)

/-- **The flux next to the right end of the meson.** -/
theorem label_of_right {v₂ : Fin (L + 1)} (hv₂ : (v₂ : ℕ) = y₂) (hv₂X : .inr v₂ ∈ X)
    (h1 : ∀ v : Fin (L + 1), (v : ℕ) = y₁ → .inr v ∉ X)
    (hAq : Nonempty ((mulVecRepresentation (R.rep A)).Equiv
      (mulVecRepresentation (quarkRep D (f w))))) {e : Fin L} (he : .inl e ∈ X) :
    (x (.inl e)).1.1 = if (e : ℕ) < w then A else o.1 := by
  have hc : ∀ v : Fin (L + 1), (e : ℕ) < v → v ∈ closedVertices y₁ y₂ X := fun v hv ↦ by
    refine ⟨fun h ↦ (h1 v h (hX _ he _ hv₂X _ ?_ ?_)).elim, fun h ↦ iff_of_true ?_
      ⟨⟨v - 1, by omega⟩, rfl, hX _ he _ hv₂X _ ?_ ?_⟩, fun h h' ↦
        iff_of_true ⟨⟨v - 1, by omega⟩, rfl, hX _ he _ hv₂X _ ?_ ?_⟩
          ⟨⟨v, by omega⟩, rfl, hX _ he _ hv₂X _ ?_ ?_⟩⟩
    case refine_3 => rwa [show v = v₂ from Fin.ext (h.trans hv₂.symm)]
    all_goals simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega
  have hq : ∀ v : Fin (L + 1), (v : ℕ) ≠ w → .inr v ∈ X → quarkNat f v (x (.inr v)).2 = 0 :=
    fun v hv hvX ↦ hw' v hvX fun h ↦ hv (by rw [h])
  rw [← labelAt_of_mem (o := o) he]
  split_ifs with h
  · -- on the left of the quark
    have h3 : labelAt o X x w = o.1 := by
      by_cases h0 : (w : ℕ) = L
      · rw [h0]; exact labelAt_last
      · have h4 := label_sweep_right hl hr hU hdet hb hO hφ hx (j := w + 1) (k := L)
          (by omega) le_rfl (fun v hv _ ↦ hc v (by omega)) fun v hv _ ↦ hq v (by omega)
        rw [labelAt_last] at h4
        exact h4.symm
    obtain ⟨i, hi⟩ := exists_quarkState hw
    have h4 := label_left_of_quark hl hr hU hb hO (hφ w (hc w h)) hx hdet hD hA hwX hi hAq h3
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (w : ℕ) ≠ 0)
    rw [hk] at h4
    change labelAt o X x k = A at h4
    rcases Nat.eq_or_lt_of_le (by omega : (e : ℕ) ≤ k) with h5 | h5
    · rw [h5, h4]
    · have h6 := label_sweep_right hl hr hU hdet hb hO hφ hx (j := e + 1) (k := k) h5
        (by omega) (fun v hv _ ↦ hc v (by omega)) fun v _ hv ↦ hq v (by omega)
      rw [h4] at h6
      exact h6.symm
  · have h4 := label_sweep_right hl hr hU hdet hb hO hφ hx (j := e + 1) (k := L) (by omega)
      le_rfl (fun v hv _ ↦ hc v (by omega)) fun v hv _ ↦ hq v (by omega)
    rw [labelAt_last] at h4
    exact h4.symm

end Sweep

/-! ### Counting -/

private theorem exists_of_sum_eq_one {V : Type*} {W : Finset V} {g : V → ℕ}
    (h : ∑ v ∈ W, g v = 1) : ∃ w ∈ W, g w = 1 ∧ ∀ v ∈ W, v ≠ w → g v = 0 := by
  classical
  obtain ⟨w, hw, hw0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h]; exact one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hw] at h
  have h1 : ∑ v ∈ W.erase w, g v = 0 := by omega
  refine ⟨w, hw, by omega, fun v hv hne ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.1 h1 v (Finset.mem_erase.2 ⟨hne, hv⟩)

private theorem le_abs_of_ssubset {E : Type*} {S S' : Finset E} (h : S ⊂ S' ∨ S' ⊂ S) {g m : ℝ}
    (hg : 0 ≤ g) : g ≤ |g * S.card + m - (g * S'.card + m)| := by
  have h1 : g * S.card + m - (g * S'.card + m) = g * ((S.card : ℝ) - S'.card) := by ring
  rw [h1, abs_mul, abs_of_nonneg hg]
  refine le_mul_of_one_le_right hg ?_
  rcases h with h | h
  · have h2 : (S.card : ℝ) + 1 ≤ S'.card := by exact_mod_cast Finset.card_lt_card h
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h2 : (S'.card : ℝ) + 1 ≤ S.card := by exact_mod_cast Finset.card_lt_card h
    exact le_trans (by linarith) (le_abs_self _)

/-! ### No quark in the interval -/

section Main

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
  {φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
  (hφ : ∀ v ∈ closedVertices y₁ y₂ X, ∀ h, partialL2 b (FermionFock.basis n) (chain L)
    (fun _ ↦ FermionFock.matter D) X (Pi.mulSingle v h) φ = φ) (hx : φ x ≠ 0)
  (hy : y₁ < y₂) (hyL : y₂ ≤ L)
  {T : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
    ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
  (hT : ∀ v h, Commute T (partialL2 b (FermionFock.basis n) (chain L)
    (fun _ ↦ FermionFock.matter D) X (Pi.mulSingle v h)))
  (hxy : T (ketL2 y) x ≠ 0) (hyX : IsMesonOn o A y₁ y₂ f X y)
include hl hr hU hdet hb hO hφ hx hy hyL hT hxy hyX

omit hyL in
/-- **Without quarks in `X` the flux in `X` cannot change.** -/
theorem label_of_none (hq : ∀ v, .inr v ∈ X → quarkNat f v (x (.inr v)).2 = 0)
    (hq' : ∀ v, .inr v ∈ X → quarkNat f v (y (.inr v)).2 = 0) {e : Fin L} (he : .inl e ∈ X) :
    (x (.inl e)).1.1 = refLabel A o.1 y₁ y₂ e := by
  have hleft : ∀ e : Fin L, .inl e ∈ X → (e : ℕ) < y₁ → (x (.inl e)).1.1 = o.1 := fun e he h ↦ by
    rw [← labelAt_of_mem (o := o) he]
    exact label_sweep_right hl hr hU hdet hb hO hφ hx (j := 0) (k := e) (Nat.zero_le _)
      (by omega) (fun v _ hv ↦ ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩)
      fun v _ _ ↦ hq v
  have hvac : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n, ∀ v,
      quarkNat f v (z (.inr v)).2 = 0 → ∀ h, ((FermionFock.matter D).charge h).val
        (FermionFock.basis n (z (.inr v)).2) = FermionFock.basis n (z (.inr v)).2 :=
    fun z v hz h ↦ by
      have h1 : (z (.inr v)).2 = quarkVacuum n f v :=
        eq_quarkVacuum v _ (by rw [quarkDefect_eq_quarkNat, hz, Nat.cast_zero])
      rw [h1]
      exact charge_quarkVacuum hdet f v h
  by_cases h1 : (e : ℕ) < y₁
  · rw [hleft e he h1, refLabel, ite_eq_right fun h ↦ by omega]
  by_cases h2 : y₂ ≤ e
  · have h4 := label_sweep_right hl hr hU hdet hb hO hφ hx (j := e + 1) (k := L) (by omega)
      le_rfl (fun v hv _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩)
      fun v _ _ ↦ hq v
    rw [labelAt_last] at h4
    rw [← labelAt_of_mem (o := o) he, refLabel, ite_eq_right fun h ↦ by omega]
    exact h4.symm
  rw [refLabel_of_mem ⟨not_lt.1 h1, not_le.1 h2⟩]
  -- inside the meson
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  -- the first link of an interval
  have first : ∀ e : Fin L, y₁ ≤ e → (e : ℕ) < y₂ → .inl e ∈ X →
      ¬(y₁ < e ∧ LinkIn X (e - 1)) → (x (.inl e)).1.1 = A := fun e h1 h2 he h3 ↦ by
    have hyA : (y (.inl e)).1.1 = A := by rw [hyX.link e he, refLabel_of_mem ⟨h1, h2⟩]
    have hn : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
        (∀ e : Fin L, .inl e ∈ X → (e : ℕ) < y₁ → (z (.inl e)).1.1 = o.1) →
        (∀ v, .inr v ∈ X → quarkNat f v (z (.inr v)).2 = 0) →
        IsNeutralAt R (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) e.castSucc X
          {.inl e} z := fun z hz hzq ↦
      { link := fun e' he' hne hv ↦ by
          have hne' : (e' : ℕ) ≠ e := fun h ↦ hne (Finset.mem_singleton.2 (by rw [Fin.ext h]))
          rcases hv with hv | hv
          · exact (hne' (congrArg Fin.val (Fin.castSucc_injective _ hv))).elim
          · have h4 : (e' : ℕ) + 1 = e := congrArg (Fin.val (n := L + 1)) hv
            by_cases h5 : y₁ < e
            · exact (h3 ⟨h5, e', by omega, he'⟩).elim
            · rw [hz e' he' (by omega)]
              exact hO
        matter := fun hv ↦ hvac z _ (hzq _ hv) }
    by_contra hne
    obtain ⟨⟨⟨J, a, c⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl e) := ⟨_, rfl⟩
    obtain ⟨⟨⟨K, a', c'⟩, ν'⟩, hK⟩ : ∃ z, z = y (.inl e) := ⟨_, rfl⟩
    rw [← hJ] at hne
    rw [← hK] at hyA
    have h4 := (apply_out (Λ := chain L) (matter := fun _ ↦ FermionFock.matter D) (T := T)
      (J := J) (K := K) hl hr hM hb he rfl (ne_of_castSucc rfl) (hn x hleft hq)
      (hn y (fun e he h ↦ by rw [hyX.link e he, refLabel, ite_eq_right fun h ↦ by omega]) hq')
      (hT _)).1 (fun h ↦ hne (h.trans hyA)) a' c' a c ν' ν
    rw [hJ, hK, Function.update_eq_self, Function.update_eq_self] at h4
    exact hxy h4
  have key : ∀ k : ℕ, ∀ e : Fin L, (e : ℕ) = k → y₁ ≤ k → k < y₂ → .inl e ∈ X →
      (x (.inl e)).1.1 = A := fun k ↦ by
    induction k with
    | zero => exact fun e hk h1 h2 he ↦ first e (by omega) (by omega) he fun h ↦ by omega
    | succ k ih =>
      intro e hk h1 h2 he
      by_cases h3 : y₁ < e ∧ LinkIn X (e - 1)
      · obtain ⟨h3, e', he', heX'⟩ := h3
        have h4 := label_step hl hr hU hdet hb hO hφ hx (v := e.castSucc)
          ⟨fun h ↦ absurd h (by simp only [Fin.val_castSucc]; omega),
            fun h ↦ absurd h (by simp only [Fin.val_castSucc]; omega),
            fun _ _ ↦ iff_of_true ⟨e', he', heX'⟩ ⟨e, rfl, he⟩⟩ (hq _)
        rw [← labelAt_of_mem (o := o) he]
        refine h4.symm.trans ?_
        change labelBefore o X x (e : ℕ) = A
        rw [show (e : ℕ) = e' + 1 by omega]
        exact (labelAt_of_mem heX').trans (ih e' (by omega) (by omega) (by omega) heX')
      · exact first e (by omega) (by omega) he h3
  exact key e e rfl (not_lt.1 h1) (not_le.1 h2) he

omit hl hr hU hdet hb hO hφ hx hy hyL hT hxy hyX [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] [LinearOrder n] in
/-- The energy in `X` if the flux is `A` on the links of a set and trivial on the others. -/
theorem partEnergy_eq_card (hCo : C o.1 = 0) {P : Fin L → Prop} [DecidablePred P]
    (h : ∀ e, .inl e ∈ X → (x (.inl e)).1.1 = if P e then A else o.1) :
    partEnergy C (quarkDefect f) a M X x =
      a * C A * ((Finset.univ.filter fun e ↦ .inl e ∈ X).filter P).card +
        M * (∑ v with .inr v ∈ X, quarkNat f v (x (.inr v)).2 : ℕ) := by
  rw [partEnergy, Nat.cast_sum, Finset.mul_sum]
  congr 1
  · rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [h e (Finset.mem_filter.1 he).2]
    split_ifs <;> simp [hCo]
  · exact Finset.sum_congr rfl fun v _ ↦ by rw [quarkDefect_eq_quarkNat]

/-- **A local change of a meson changes the energy by at least `a C(A)`.** -/
theorem meson_gap (hD : (mulVecRepresentation D).IsIrreducible) (hA : A ≠ o.1)
    (hX : IsChainInterval X)
    (hXy : ∀ v v' : Fin (L + 1), (v : ℕ) = y₁ → (v' : ℕ) = y₂ → .inr v ∈ X → .inr v' ∉ X)
    (hA₁ : ∀ v : Fin (L + 1), (v : ℕ) = y₁ →
      Nonempty ((mulVecRepresentation (conjRep (quarkRep D (f v)))).Equiv
        (mulVecRepresentation (R.rep A))))
    (hA₂ : ∀ v : Fin (L + 1), (v : ℕ) = y₂ →
      Nonempty ((mulVecRepresentation (R.rep A)).Equiv (mulVecRepresentation (quarkRep D (f v)))))
    (hCo : C o.1 = 0) (hCA : 0 ≤ C A) (hC : ∀ J, 0 ≤ C J) (ha : 0 ≤ a)
    (hM : a * C A * ((Finset.univ.filter fun e ↦ (.inl e : Fin L ⊕ Fin (L + 1)) ∈ X).card + 1) ≤ M)
    (hN : ∑ v with .inr v ∈ X, (x (.inr v)).2.card = ∑ v with .inr v ∈ X, (y (.inr v)).2.card)
    (hidle : ∀ e, .inl e ∈ X → (x (.inl e)).2 = ∅) (hsite : ∀ v, .inr v ∈ X → (x (.inr v)).1 = o)
    (hxX : ¬IsMesonOn o A y₁ y₂ f X x) :
    a * C A ≤ |partEnergy C (quarkDefect f) a M X x - partEnergy C (quarkDefect f) a M X y| := by
  classical
  set F := Finset.univ.filter fun e ↦ (.inl e : Fin L ⊕ Fin (L + 1)) ∈ X with hF
  set W := Finset.univ.filter fun v ↦ (.inr v : Fin L ⊕ Fin (L + 1)) ∈ X with hW
  have hac : 0 ≤ a * C A := mul_nonneg ha hCA
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  have hyq : ∀ v, .inr v ∈ X → quarkNat f v (y (.inr v)).2 =
      if (v : ℕ) = y₁ ∨ (v : ℕ) = y₂ then 1 else 0 := fun v hv ↦ by
    have h1 := hyX.matter v hv
    rw [quarkDefect_eq_quarkNat] at h1
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  have hyl : ∀ e, .inl e ∈ X → (y (.inl e)).1.1 =
      if y₁ ≤ e ∧ (e : ℕ) < y₂ then A else o.1 := fun e he ↦ by
    rw [hyX.link e he, refLabel]
  -- the numbers of the quarks with signs
  have hsign : ∑ v ∈ W, (if f v then (-1 : ℤ) else 1) * quarkNat f v (x (.inr v)).2 =
      ∑ v ∈ W, (if f v then (-1 : ℤ) else 1) * quarkNat f v (y (.inr v)).2 := by
    have h1 : ∀ z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
        ∑ v ∈ W, (if f v then (-1 : ℤ) else 1) * quarkNat f v (z (.inr v)).2 =
          ((∑ v ∈ W, (z (.inr v)).2.card : ℕ) : ℤ) -
            ∑ v ∈ W, if f v then (Fintype.card n : ℤ) else 0 := fun z ↦ by
      rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [card_add_quarkNat (f := f) v]
      split_ifs <;> ring
    rw [h1, h1, hN]
  set Q := ∑ v ∈ W, quarkNat f v (x (.inr v)).2 with hQ
  set q := ∑ v ∈ W, quarkNat f v (y (.inr v)).2 with hq
  have hEy := partEnergy_eq_card (x := y) (f := f) (a := a) (M := M) hCo hyl
  change _ = _ + M * (q : ℝ) at hEy
  -- the matter of the reference
  have hmat : (∀ v, .inr v ∈ X → quarkNat f v (x (.inr v)).2 =
      if (v : ℕ) = y₁ ∨ (v : ℕ) = y₂ then 1 else 0) →
      (∀ e, .inl e ∈ X → (x (.inl e)).1.1 = refLabel A o.1 y₁ y₂ e) → False := fun h1 h2 ↦
    hxX ⟨h2, hidle, hsite, fun v hv ↦ by
      rw [quarkDefect_eq_quarkNat, h1 v hv]
      split_ifs <;> simp⟩
  by_cases h : q < Q
  · -- more quarks
    have h1 : partEnergy C (quarkDefect f) a M X x ≥ M * Q := by
      rw [partEnergy, hQ, Nat.cast_sum, Finset.mul_sum]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e _ ↦ mul_nonneg ha (hC _))
        (Finset.sum_le_sum fun v _ ↦ ?_)
      rw [quarkDefect_eq_quarkNat]
    have h2 : ((F.filter fun e : Fin L ↦ y₁ ≤ e ∧ (e : ℕ) < y₂).card : ℝ) ≤ F.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : (q : ℝ) + 1 ≤ Q := by exact_mod_cast h
    refine le_trans ?_ (le_abs_self _)
    rw [hEy]
    have h4 := mul_le_mul_of_nonneg_left h2 hac
    have h5 := mul_le_mul_of_nonneg_left h3 hM0
    linarith
  -- one quark of the reference in `X`
  have hone : ∀ v₀ : Fin (L + 1), .inr v₀ ∈ X →
      (∀ v : Fin (L + 1), .inr v ∈ X → ((v : ℕ) = y₁ ∨ (v : ℕ) = y₂ ↔ v = v₀)) →
      q = 1 ∧ ∃ w, .inr w ∈ X ∧ f w = f v₀ ∧ quarkNat f w (x (.inr w)).2 = 1 ∧
        ∀ v, .inr v ∈ X → v ≠ w → quarkNat f v (x (.inr v)).2 = 0 := fun v₀ hv₀ h0 ↦ by
    have hmem : ∀ {v : Fin (L + 1)}, .inr v ∈ X ↔ v ∈ W := by simp [hW]
    have h1 : ∀ v ∈ W, quarkNat f v (y (.inr v)).2 = if v = v₀ then 1 else 0 := fun v hv ↦ by
      rw [hyq v (hmem.2 hv)]
      exact if_congr (h0 v (hmem.2 hv)) rfl rfl
    have h2 : q = 1 := by
      rw [hq, Finset.sum_congr rfl h1, Finset.sum_ite_eq' W v₀, ite_eq_left (hmem.1 hv₀)]
    have h3 : ∑ v ∈ W, (if f v then (-1 : ℤ) else 1) * quarkNat f v (y (.inr v)).2 =
        if f v₀ then -1 else 1 := by
      rw [Finset.sum_eq_single_of_mem v₀ (hmem.1 hv₀) fun v hv hne ↦ by
        rw [h1 v hv, ite_eq_right hne, Nat.cast_zero, mul_zero], h1 v₀ (hmem.1 hv₀),
        ite_eq_left rfl, Nat.cast_one, mul_one]
    have h4 : Q = 1 := by
      by_contra h5
      have h6 : Q = 0 := by omega
      have h7 := Finset.sum_eq_zero_iff.1 h6
      rw [h3, Finset.sum_eq_zero fun v hv ↦ by rw [h7 v hv, Nat.cast_zero, mul_zero]] at hsign
      split_ifs at hsign
      omega
    obtain ⟨w, hw, hw1, hw2⟩ := exists_of_sum_eq_one h4
    refine ⟨h2, w, hmem.2 hw, ?_, hw1, fun v hv ↦ hw2 v (hmem.1 hv)⟩
    rw [h3, Finset.sum_eq_single_of_mem w hw fun v hv hne ↦ by
      rw [hw2 v hv hne, Nat.cast_zero, mul_zero], hw1, Nat.cast_one, mul_one] at hsign
    cases h8 : f w <;> cases h9 : f v₀ <;> rw [h8, h9] at hsign <;>
      exact absurd hsign (by decide)
  by_cases h₁ : ∃ v₁ : Fin (L + 1), (v₁ : ℕ) = y₁ ∧ .inr v₁ ∈ X
  · -- the left end
    obtain ⟨v₁, hv₁, hv₁X⟩ := h₁
    have h2 : ∀ v : Fin (L + 1), (v : ℕ) = y₂ → .inr v ∉ X := fun v hv ↦ hXy v₁ v hv₁ hv hv₁X
    obtain ⟨hq1, w, hwX, hfw, hw, hw'⟩ := hone v₁ hv₁X fun v hv ↦
      ⟨fun h ↦ Fin.ext (h.elim (fun h ↦ h.trans hv₁.symm) fun h ↦ (h2 v h hv).elim),
        fun h ↦ .inl (by rw [h, hv₁])⟩
    have hlt : ∀ e : Fin L, .inl e ∈ X → (e : ℕ) < y₂ := fun e he ↦ by
      by_contra h3
      refine h2 ⟨y₂, by omega⟩ rfl (hX _ hv₁X _ he _ ?_ ?_) <;>
        simp only [sitePosition, Sum.elim_inl, Sum.elim_inr] <;> omega
    have hxl : ∀ e, .inl e ∈ X → (x (.inl e)).1.1 = if (w : ℕ) ≤ e then A else o.1 :=
      fun e he ↦ label_of_left hl hr hU hdet hb hO hφ hx hD hA hX hy hyL hwX hw hw' hv₁ hv₁X h2
        (by rw [hfw]; exact hA₁ v₁ hv₁) he
    have hQ1 : Q = 1 := by
      rw [hQ, Finset.sum_eq_single_of_mem w (by simp [hW, hwX]) fun v hv hne ↦
        hw' v (by simpa [hW] using hv) hne, hw]
    have hEx := partEnergy_eq_card (x := x) (f := f) (a := a) (M := M) hCo hxl
    change _ = _ + M * (Q : ℝ) at hEx
    rw [hEx, hEy, hQ1, hq1]
    refine le_abs_of_ssubset ?_ hac
    rcases lt_trichotomy (w : ℕ) y₁ with h | h | h
    · refine .inr (Finset.ssubset_iff_subset_ne.2 ⟨fun e he ↦ ?_, fun h0 ↦ ?_⟩)
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨h3, by omega⟩
      · have h3 : (⟨w, by omega⟩ : Fin L) ∈ F.filter fun e : Fin L ↦ (w : ℕ) ≤ e :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hX _ hwX _ hv₁X _
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)⟩, le_rfl⟩
        rw [← h0] at h3
        have h4 : y₁ ≤ (w : ℕ) := (Finset.mem_filter.1 h3).2.1
        omega
    · refine (hmat (fun v hv ↦ ?_) fun e he ↦ ?_).elim
      · by_cases h3 : v = w
        · rw [h3, hw, ite_eq_left (.inl h)]
        · rw [hw' v hv h3, ite_eq_right]
          rintro (h4 | h4)
          exacts [h3 (Fin.ext (h4.trans h.symm)), h2 v h4 hv]
      · rw [hxl e he, refLabel, h]
        exact if_congr ⟨fun h3 ↦ ⟨h3, hlt e he⟩, fun h3 ↦ h3.1⟩ rfl rfl
    · refine .inl (Finset.ssubset_iff_subset_ne.2 ⟨fun e he ↦ ?_, fun h0 ↦ ?_⟩)
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨h3, by omega, hlt e ((Finset.mem_filter.1 h3).2)⟩
      · have h3 : (⟨y₁, by omega⟩ : Fin L) ∈ F.filter fun e : Fin L ↦ y₁ ≤ e ∧ (e : ℕ) < y₂ :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hX _ hv₁X _ hwX _
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)⟩, le_rfl, hy⟩
        rw [← h0] at h3
        have h4 : (w : ℕ) ≤ y₁ := (Finset.mem_filter.1 h3).2
        omega
  by_cases h₂ : ∃ v₂ : Fin (L + 1), (v₂ : ℕ) = y₂ ∧ .inr v₂ ∈ X
  · -- the right end
    obtain ⟨v₂, hv₂, hv₂X⟩ := h₂
    have h2 : ∀ v : Fin (L + 1), (v : ℕ) = y₁ → .inr v ∉ X := fun v hv h ↦ h₁ ⟨v, hv, h⟩
    obtain ⟨hq1, w, hwX, hfw, hw, hw'⟩ := hone v₂ hv₂X fun v hv ↦
      ⟨fun h ↦ Fin.ext (h.elim (fun h ↦ (h2 v h hv).elim) fun h ↦ h.trans hv₂.symm),
        fun h ↦ .inr (by rw [h, hv₂])⟩
    have hlt : ∀ e : Fin L, .inl e ∈ X → y₁ ≤ e := fun e he ↦ by
      by_contra h3
      refine h2 ⟨y₁, by omega⟩ rfl (hX _ he _ hv₂X _ ?_ ?_) <;>
        simp only [sitePosition, Sum.elim_inl, Sum.elim_inr] <;> omega
    have hxl : ∀ e, .inl e ∈ X → (x (.inl e)).1.1 = if (e : ℕ) < w then A else o.1 :=
      fun e he ↦ label_of_right hl hr hU hdet hb hO hφ hx hD hA hX hy hyL hwX hw hw' hv₂ hv₂X h2
        (by rw [hfw]; exact hA₂ v₂ hv₂) he
    have hQ1 : Q = 1 := by
      rw [hQ, Finset.sum_eq_single_of_mem w (by simp [hW, hwX]) fun v hv hne ↦
        hw' v (by simpa [hW] using hv) hne, hw]
    have hEx := partEnergy_eq_card (x := x) (f := f) (a := a) (M := M) hCo hxl
    change _ = _ + M * (Q : ℝ) at hEx
    rw [hEx, hEy, hQ1, hq1]
    refine le_abs_of_ssubset ?_ hac
    rcases lt_trichotomy (w : ℕ) y₂ with h | h | h
    · refine .inl (Finset.ssubset_iff_subset_ne.2 ⟨fun e he ↦ ?_, fun h0 ↦ ?_⟩)
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨h3, hlt e ((Finset.mem_filter.1 h3).2), by omega⟩
      · have h5 : (.inl ⟨w, by omega⟩ : Fin L ⊕ Fin (L + 1)) ∈ X := hX _ hwX _ hv₂X _
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)
        have h3 : (⟨w, by omega⟩ : Fin L) ∈ F.filter fun e : Fin L ↦ y₁ ≤ e ∧ (e : ℕ) < y₂ :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩, hlt _ h5, h⟩
        rw [← h0] at h3
        have h4 : (w : ℕ) < w := (Finset.mem_filter.1 h3).2
        omega
    · refine (hmat (fun v hv ↦ ?_) fun e he ↦ ?_).elim
      · by_cases h3 : v = w
        · rw [h3, hw, ite_eq_left (.inr h)]
        · rw [hw' v hv h3, ite_eq_right]
          rintro (h4 | h4)
          exacts [h2 v h4 hv, h3 (Fin.ext (h4.trans h.symm))]
      · rw [hxl e he, refLabel, h]
        exact if_congr ⟨fun h3 ↦ ⟨hlt e he, h3⟩, fun h3 ↦ h3.2⟩ rfl rfl
    · refine .inr (Finset.ssubset_iff_subset_ne.2 ⟨fun e he ↦ ?_, fun h0 ↦ ?_⟩)
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨h3, by omega⟩
      · have h3 : (⟨y₂, by omega⟩ : Fin L) ∈ F.filter fun e : Fin L ↦ (e : ℕ) < w :=
          Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hX _ hv₂X _ hwX _
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)
            (by simp only [sitePosition, Sum.elim_inl, Sum.elim_inr]; omega)⟩, h⟩
        rw [← h0] at h3
        have h4 : y₂ < y₂ := (Finset.mem_filter.1 h3).2.2
        omega
  · -- no end
    have h1 : ∀ v : Fin (L + 1), .inr v ∈ X → ¬((v : ℕ) = y₁ ∨ (v : ℕ) = y₂) := fun v hv h ↦
      h.elim (fun h ↦ h₁ ⟨v, h, hv⟩) fun h ↦ h₂ ⟨v, h, hv⟩
    have hy0 : ∀ v, .inr v ∈ X → quarkNat f v (y (.inr v)).2 = 0 := fun v hv ↦ by
      rw [hyq v hv, ite_eq_right (h1 v hv)]
    have hq0 : q = 0 := Finset.sum_eq_zero fun v hv ↦ hy0 v (by simpa [hW] using hv)
    have hx0 : ∀ v, .inr v ∈ X → quarkNat f v (x (.inr v)).2 = 0 := fun v hv ↦
      Finset.sum_eq_zero_iff.1 (by omega : Q = 0) v (by simp [hW, hv])
    exact (hmat (fun v hv ↦ by rw [hx0 v hv, ite_eq_right (h1 v hv)]) fun e he ↦
      label_of_none hl hr hU hdet hb hO hφ hx hy hT hxy hyX hx0 hy0 he).elim

end Main

end MatterSites

end YangMills

end LGT

end
