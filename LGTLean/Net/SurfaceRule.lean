/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SurfaceLayers
import LGTLean.Net.SurfaceExchange
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The rule of the surface for several copies of a history

Take independent copies `x_a` of a history, with cells of two kinds as in
`LGTLean/Net/SurfaceExchange.lean`. Call a cell *good* (`LGT.EventHistory.IsGoodCell`) if in every
copy it is clean or fixed, and no neighbour is of the other kind in the same copy. One may also
allow only one of the two kinds, by the predicate `ok`; then a cell of the other kind is not good.
Suppose that no chain of cells that are not good joins the first slab with one of the last two. Then
there is a connected surface of good cells (`LGTLean/Net/SeparatingSurface.lean`), on which each
copy has one kind. If there are more copies than allowed kinds, then two copies have the same kind,
and these are exchanged below the surface: three copies for both kinds, and two copies for one kind.

With `k₀` disjoint layers of good cells (`LGTLean/Net/SurfaceLayers.lean`) the rule takes the first
layer on which two copies have the same kind.

* `LGT.EventHistory.isGoodCell_exchange`: **the exchange does not change the set of good cells.** So
  the layers and the choice of the two copies are the same after it.
* `LGT.EventHistory.isRule_surfaceRule`: this is a rule in the sense of `LGT.EventHistory.IsRule`.
* `LGT.EventHistory.IsStuck`: the rule makes no choice on the layers `k < k₀`.
* `LGT.EventHistory.IsStuck.kind_ne`: then two copies have different kinds on each layer that is
  below the last two slabs.
* `LGT.EventHistory.IsStuck.exists_below`: with more copies than allowed kinds the rule makes a
  choice whenever there is a surface.
* `LGT.EventHistory.abs_sum_surface_le`: **the mean of `F₀ F₁`, `F₀` antisymmetric in the copies, is
  at most `sup |F₀ F₁|` times the weight of the families for which the rule makes no choice.**
-/

open Finset

noncomputable section

namespace LGT.EventHistory

open Surface

variable {P E V C G K : Type*} {K₀ : ℕ}

section Kinds

variable {N : ℕ} {near : P → P → Prop} {𝓛 : Lines E V G K} {supp : C → Set E}
  {Γ : Geometry near 𝓛 supp} {o : G} {neutral : V → Option K → Prop}
  {h k : History E V C G K (steps N K₀)}

/-- The kind of a cell depends on the events and the values in it only. -/
theorem isKind_congr {p : P} {t : ℕ} {κ : Bool}
    (h1 : ∀ e, p ∈ Γ.link e → ∀ T : Fin (steps N K₀), slab T = t → h.new e T = k.new e T ∧
      val 𝓛 h e T = val 𝓛 k e T ∧ val 𝓛 h e (T + 1) = val 𝓛 k e (T + 1))
    (h2 : ∀ v, p ∈ Γ.vertex v → ∀ T : Fin (steps N K₀), slab T = t → h.turn v T = k.turn v T)
    (h3 : ∀ c (T : Fin (steps N K₀)), Γ.cell c = p → slab T = t → h.mark c T = k.mark c T) :
    IsKind Γ o neutral h p t κ → IsKind Γ o neutral k p t κ := by
  cases κ with
  | false =>
    refine fun ⟨a1, a2⟩ ↦ ⟨fun e he b ↦ ?_, fun c T hc hT ↦
      (h3 c T hc hT).symm.trans (a2 c T hc hT)⟩
    obtain ⟨T, hT, hb, y, hy, hyo⟩ := a1 e he b
    exact ⟨T, hT, hb, y, (h1 e he T hT).1.symm.trans hy, hyo⟩
  | true =>
    refine fun ⟨a1, a2⟩ ↦ ⟨fun e he T hT ↦ ?_, fun v hv T hT ↦ (h2 v hv T hT) ▸ a2 v hv T hT⟩
    obtain ⟨-, b1, b2⟩ := h1 e he T hT
    exact ⟨b1.symm.trans (a1 e he T hT).1, b2.symm.trans (a1 e he T hT).2⟩

variable {ab mem : P → ℕ → Prop} (H : Layers near ab mem) (hK : 0 < K₀)
  {κ : Bool} (hκ : ∀ p t, mem p t → IsKind Γ o neutral h p t κ ∧ IsKind Γ o neutral k p t κ)
  (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o)
include H hK hκ hmove

/-- **Away from the surface** the kind of a cell after the exchange is that of the history from
which its events are taken. -/
theorem isKind_exchange_of_flag {p : P} {t : ℕ} {b : Bool}
    (he : ∀ e, p ∈ Γ.link e → ¬ IsS mem (Γ.link e) t ∧
      ∀ T : Fin (steps N K₀), slab T = t → lineFlag ab mem (Γ.link e) T = b)
    (hv : ∀ v, p ∈ Γ.vertex v → ∀ T : Fin (steps N K₀), slab T = t →
      lineFlag ab mem (Γ.vertex v) T = b)
    (hb : ab p t ↔ b = false) (κ' : Bool) :
    IsKind Γ o neutral (exchange (surfaceFlags Γ ab mem) h k) p t κ' ↔
      IsKind Γ o neutral (bif b then k else h) p t κ' := by
  have F := fits_surface H hK hκ hmove
  have h1 : ∀ e, p ∈ Γ.link e → ∀ T : Fin (steps N K₀), slab T = t →
      (exchange (surfaceFlags Γ ab mem) h k).new e T = (bif b then k else h).new e T ∧
      val 𝓛 (exchange (surfaceFlags Γ ab mem) h k) e T = val 𝓛 (bif b then k else h) e T ∧
      val 𝓛 (exchange (surfaceFlags Γ ab mem) h k) e (T + 1) =
        val 𝓛 (bif b then k else h) e (T + 1) := fun e hp T hT ↦ by
    obtain ⟨a1, a2⟩ := he e hp
    have a3 : (surfaceFlags (N := N) (K₀ := K₀) Γ ab mem).new e T = b := a2 T hT
    have a4 : ¬ IsS mem (Γ.link e) (slab T) := hT ▸ a1
    refine ⟨?_, ?_, ?_⟩
    · simp only [exchange, a3]
      cases b <;> rfl
    · obtain ⟨b', a5, a6⟩ := F.val_before e T fun h ↦ a4 h.2
      rw [a6, a5 fun h ↦ a4 h.2, a3]
    · rw [F.val_exchange e T fun h ↦ a4 h.2, a3]
  have h2 : ∀ v, p ∈ Γ.vertex v → ∀ T : Fin (steps N K₀), slab T = t →
      (exchange (surfaceFlags Γ ab mem) h k).turn v T = (bif b then k else h).turn v T :=
    fun v hp T hT ↦ by
      have a3 : (surfaceFlags (N := N) (K₀ := K₀) Γ ab mem).turn v T = b := hv v hp T hT
      simp only [exchange, a3]
      cases b <;> rfl
  have h3 : ∀ c (T : Fin (steps N K₀)), Γ.cell c = p → slab T = t →
      (exchange (surfaceFlags Γ ab mem) h k).mark c T = (bif b then k else h).mark c T :=
    fun c T hc hT ↦ by
      have a3 : (surfaceFlags (N := N) (K₀ := K₀) Γ ab mem).mark c T = b := by
        simp only [surfaceFlags, hc, hT, hb]
        cases b <;> simp
      simp only [exchange, a3]
      cases b <;> rfl
  exact ⟨isKind_congr h1 h2 h3, isKind_congr
    (fun e hp T hT ↦ ⟨(h1 e hp T hT).1.symm, (h1 e hp T hT).2.1.symm, (h1 e hp T hT).2.2.symm⟩)
    (fun v hp T hT ↦ (h2 v hp T hT).symm) fun c T hc hT ↦ (h3 c T hc hT).symm⟩

/-- Below the surface the kinds are those of the other history. -/
theorem isKind_exchange_below {p : P} {t : ℕ} (hp : ¬ ab p t) (κ' : Bool) :
    IsKind Γ o neutral (exchange (surfaceFlags Γ ab mem) h k) p t κ' ↔
      IsKind Γ o neutral k p t κ' :=
  isKind_exchange_of_flag H hK hκ hmove (b := true)
    (fun _ he ↦ ⟨fun h1 ↦ hp (H.above p t (h1 p he)), fun _ hT ↦
      lineFlag_of_isB H ⟨p, he, hT ▸ hp⟩⟩)
    (fun _ hv _ hT ↦ lineFlag_of_isB H ⟨p, hv, hT ▸ hp⟩) (by simp [hp]) κ'

/-- Above the surface the kinds do not change. -/
theorem isKind_exchange_above {p : P} {t : ℕ} (hp : ab p t) (hm : ¬ mem p t) (κ' : Bool) :
    IsKind Γ o neutral (exchange (surfaceFlags Γ ab mem) h k) p t κ' ↔
      IsKind Γ o neutral h p t κ' := by
  have key : ∀ A : Set P, p ∈ A → (∀ q ∈ A, near p q) →
      ∀ T : Fin (steps N K₀), slab T = t → lineFlag ab mem A T = false := fun A hA hn T hT ↦ by
    subst hT
    exact lineFlag_of_not H (H.not_isB_of hn (by omega) (by omega) hp hm) fun h1 ↦ hm (h1 p hA)
  exact isKind_exchange_of_flag H hK hκ hmove (b := false)
    (fun e he ↦ ⟨fun h1 ↦ hm (h1 p he), key _ he (Γ.near_link e p he)⟩)
    (fun v hv ↦ key _ hv (Γ.near_vertex v p hv)) (by simp [hp]) κ'

/-- **On the surface the kind does not change**, although a cell may contain lines of both
histories. -/
theorem isKind_exchange_mem {p : P} {t : ℕ} (hm : mem p t) :
    IsKind Γ o neutral (exchange (surfaceFlags Γ ab mem) h k) p t κ := by
  have F := fits_surface H hK hκ hmove
  obtain ⟨a1, a2⟩ := hκ p t hm
  cases κ with
  | false =>
    refine ⟨fun e he b ↦ ?_, fun c T hc hT ↦ ?_⟩
    · obtain ⟨T, hT, hb, y, hy, hyo⟩ := a1.1 e he b
      obtain ⟨T', hT', hb', y', hy', hyo'⟩ := a2.1 e he b
      have h1 : lineFlag ab mem (Γ.link e) T = lineFlag ab mem (Γ.link e) T' :=
        lineFlag_congr (hT.trans hT'.symm) (hb.trans hb'.symm)
      cases hf : lineFlag ab mem (Γ.link e) T with
      | false => exact ⟨T, hT, hb, y, by simp [exchange, surfaceFlags, hf, hy], hyo⟩
      | true => exact ⟨T', hT', hb', y', by simp [exchange, surfaceFlags, ← h1, hf, hy'], hyo'⟩
    · have h1 : ab p t := H.above p t hm
      simp [exchange, surfaceFlags, hc, hT, h1, a1.2 c T hc hT]
  | true =>
    refine ⟨fun e he T hT ↦ ?_, fun v hv T hT ↦ ?_⟩
    · obtain ⟨b1, b2⟩ := a1.1 e he T hT
      obtain ⟨c1, c2⟩ := a2.1 e he T hT
      obtain ⟨b, -, h1⟩ := F.val_before e T (by simp)
      rw [h1, F.val_exchange e T (by simp)]
      refine ⟨?_, ?_⟩
      · cases b
        exacts [b1, c1]
      · cases (surfaceFlags (N := N) (K₀ := K₀) Γ ab mem).new e T
        exacts [b2, c2]
    · simp only [exchange]
      cases (surfaceFlags (N := N) (K₀ := K₀) Γ ab mem).turn v T
      exacts [a1.2 v hv T hT, a2.2 v hv T hT]

end Kinds

/-! ### Good cells of all copies -/

section Copies

variable {M : ℕ} {near : P → P → Prop} {𝓛 : Lines E V G K} {supp : C → Set E}
  (Γ : Geometry near 𝓛 supp) (o : G) (neutral : V → Option K → Prop) (ok : Bool → Prop)
  (k : ℕ) {ι : Type*}

/-- **A good cell**: in every copy it is clean or fixed, with a kind that is allowed by `ok`, and no
neighbour is of the other kind in the same copy. -/
def IsGoodCell {N : ℕ} (x : ι → History E V C G K (steps N K₀)) (c : P × Fin (N + 1)) : Prop :=
  ∀ a, (∃ κ, ok κ ∧ IsKind Γ o neutral (x a) c.1 c.2 κ) ∧ ∀ c', Adj near c c' → ∀ κ κ',
    IsKind Γ o neutral (x a) c.1 c.2 κ → IsKind Γ o neutral (x a) c'.1 c'.2 κ' → κ = κ'

/-- The cells that are not within `k` good cells of the first slab. -/
def layerSet {N : ℕ} (x : ι → History E V C G K (steps N K₀)) : P × Fin (N + 1) → Prop :=
  Beyond near (IsGoodCell Γ o neutral ok x) k

/-- The flags for the layer `k`. -/
def familyFlags {N : ℕ} (x : ι → History E V C G K (steps N K₀)) : Flags E V C (steps N K₀) :=
  surfaceFlags Γ (AboveAt near (layerSet Γ o neutral ok k x))
    (MemAt near (layerSet Γ o neutral ok k x))

/-- **A choice for the layer `k`**: two copies with the same kind `κ` on it, if no cell in the last
two slabs is below it. There are `M + 2` slabs. -/
def IsChoice (x : ι → History E V C G K (steps (M + 1) K₀)) (q : ι × ι × Bool) : Prop :=
  q.1 ≠ q.2.1 ∧
    (∀ c : P × Fin (M + 1 + 1), M ≤ c.2 → ¬ Below near (layerSet Γ o neutral ok k x) c) ∧
    ∀ c, Mem near (layerSet Γ o neutral ok k x) c → IsKind Γ o neutral (x q.1) c.1 c.2 q.2.2 ∧
      IsKind Γ o neutral (x q.2.1) c.1 c.2 q.2.2

variable {Γ o neutral ok k} in
theorem familyFlags_congr {N : ℕ} {x x' : ι → History E V C G K (steps N K₀)}
    (h : IsGoodCell Γ o neutral ok x' = IsGoodCell Γ o neutral ok x) :
    familyFlags Γ o neutral ok k x' = familyFlags Γ o neutral ok k x := by
  unfold familyFlags layerSet
  rw [h]

/-- A choice for the first of the layers `k < k₀` for which there is one. -/
def IsFirstChoice (k₀ : ℕ) (x : ι → History E V C G K (steps (M + 1) K₀))
    (p : ℕ × ι × ι × Bool) : Prop :=
  p.1 < k₀ ∧ IsChoice Γ o neutral ok p.1 x p.2 ∧
    ∀ j < p.1, ¬ ∃ q, IsChoice Γ o neutral ok j x q

open scoped Classical in
/-- **The rule of the layers.** -/
def surfaceRule (k₀ : ℕ) (x : ι → History E V C G K (steps (M + 1) K₀)) :
    Option (ι × ι × Flags E V C (steps (M + 1) K₀)) :=
  if h : ∃ p, IsFirstChoice Γ o neutral ok k₀ x p then
    some (h.choose.2.1, h.choose.2.2.1, familyFlags Γ o neutral ok h.choose.1 x) else none

variable {Γ o neutral ok k} {x : ι → History E V C G K (steps (M + 1) K₀)} {q : ι × ι × Bool}

theorem IsChoice.last (h : IsChoice Γ o neutral ok k x q) (p : P) :
    ¬ Below near (layerSet Γ o neutral ok k x) (p, Fin.last (M + 1)) :=
  h.2.1 _ (by simp)

/-- The kinds on the surface, for all times. -/
theorem IsChoice.kind (h : IsChoice Γ o neutral ok k x q) (p : P) (t : ℕ)
    (hm : MemAt near (layerSet Γ o neutral ok k x) p t) :
    IsKind Γ o neutral (x q.1) p t q.2.2 ∧ IsKind Γ o neutral (x q.2.1) p t q.2.2 := by
  obtain ⟨ht, h1⟩ := hm
  exact h.2.2 _ h1

/-- For a family of good cells the surface has no cell in the last slab. -/
theorem IsChoice.last_slab (h : IsChoice Γ o neutral ok k x q) (p : P) :
    AboveAt near (layerSet Γ o neutral ok k x) p (M + 1) ∧
      ¬ MemAt near (layerSet Γ o neutral ok k x) p (M + 1) := by
  refine ⟨fun _ ↦ .start p (h.last p), fun ⟨_, _, b, h1, h2⟩ ↦ h.2.1 b ?_ h2⟩
  have := h1.2.1
  simp only at this
  omega

section Exchange

variable [DecidableEq ι] (hK : 0 < K₀) (hs : ∀ p q, near p q → near q p)
  (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o)
include hK hmove

/-- The kinds of all copies after the exchange, above the surface and on it. -/
theorem IsChoice.isKind_above (h : IsChoice Γ o neutral ok k x q) {c : P × Fin (M + 1 + 1)}
    (hc : Above near (layerSet Γ o neutral ok k x) c) (a : ι) (κ : Bool) :
    IsKind Γ o neutral (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x a) c.1 c.2 κ ↔
      IsKind Γ o neutral (x a) c.1 c.2 κ := by
  have H := layers h.last
  have hab : AboveAt near (layerSet Γ o neutral ok k x) c.1 c.2 := fun _ ↦ hc
  by_cases hi : a = q.1
  · subst hi
    rw [exchangeCopies_left]
    by_cases hm : MemAt near (layerSet Γ o neutral ok k x) c.1 c.2
    · have h1 := isKind_exchange_mem H hK h.kind hmove hm
      have h2 := (h.kind _ _ hm).1
      exact ⟨fun h3 ↦ h3.unique Γ o neutral h1 ▸ h2, fun h3 ↦ h3.unique Γ o neutral h2 ▸ h1⟩
    · exact isKind_exchange_above H hK h.kind hmove hab hm κ
  by_cases hj : a = q.2.1
  · subst hj
    rw [exchangeCopies_right h.1]
    have hκ := fun p t hm ↦ (h.kind p t hm).symm
    by_cases hm : MemAt near (layerSet Γ o neutral ok k x) c.1 c.2
    · have h1 := isKind_exchange_mem H hK hκ hmove hm
      have h2 := (h.kind _ _ hm).2
      exact ⟨fun h3 ↦ h3.unique Γ o neutral h1 ▸ h2, fun h3 ↦ h3.unique Γ o neutral h2 ▸ h1⟩
    · exact isKind_exchange_above H hK hκ hmove hab hm κ
  rw [exchangeCopies_of_ne hi hj]

/-- The kinds of all copies after the exchange, below the surface and on it: the two copies are
exchanged. -/
theorem IsChoice.isKind_below (h : IsChoice Γ o neutral ok k x q) {c : P × Fin (M + 1 + 1)}
    (hc : ¬ Above near (layerSet Γ o neutral ok k x) c ∨ Mem near (layerSet Γ o neutral ok k x) c)
    (a : ι) (κ : Bool) :
    IsKind Γ o neutral (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x a) c.1 c.2 κ ↔
      IsKind Γ o neutral (x (Equiv.swap q.1 q.2.1 a)) c.1 c.2 κ := by
  have H := layers h.last
  rcases hc with hc | hc
  · have hab : ¬ AboveAt near (layerSet Γ o neutral ok k x) c.1 c.2 := fun h1 ↦ hc (h1 c.2.isLt)
    by_cases hi : a = q.1
    · subst hi
      rw [exchangeCopies_left, Equiv.swap_apply_left]
      exact isKind_exchange_below H hK h.kind hmove hab κ
    by_cases hj : a = q.2.1
    · subst hj
      rw [exchangeCopies_right h.1, Equiv.swap_apply_right]
      exact isKind_exchange_below H hK (fun p t hm ↦ (h.kind p t hm).symm) hmove hab κ
    rw [exchangeCopies_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  · rw [h.isKind_above hK hmove hc.1]
    obtain ⟨h1, h2⟩ := h.2.2 c hc
    by_cases hi : a = q.1
    · subst hi
      rw [Equiv.swap_apply_left]
      exact ⟨fun h3 ↦ h3.unique Γ o neutral h1 ▸ h2, fun h3 ↦ h3.unique Γ o neutral h2 ▸ h1⟩
    by_cases hj : a = q.2.1
    · subst hj
      rw [Equiv.swap_apply_right]
      exact ⟨fun h3 ↦ h3.unique Γ o neutral h2 ▸ h1, fun h3 ↦ h3.unique Γ o neutral h1 ▸ h2⟩
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]

include hs

/-- **The exchange does not change the set of good cells.** -/
theorem isGoodCell_exchange (h : IsChoice Γ o neutral ok k x q) :
    IsGoodCell Γ o neutral ok (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x) =
      IsGoodCell Γ o neutral ok x := by
  funext c
  refine propext ?_
  have hA := fun {c} hc ↦ h.isKind_above hK hmove (c := c) hc
  have hB := fun {c} hc ↦ h.isKind_below hK hmove (c := c) hc
  by_cases hc : Above near (layerSet Γ o neutral ok k x) c
  · by_cases hm : Mem near (layerSet Γ o neutral ok k x) c
    · -- a cell of the surface is good before and after
      have h1 := IsLayer.isGood hs hm
      refine ⟨fun _ ↦ h1, fun _ a ↦ ⟨?_, fun c' hcc' κ κ' h2 h3 ↦ ?_⟩⟩
      · obtain ⟨κ, h0, h2⟩ := (h1 a).1
        exact ⟨κ, h0, (hA hc a κ).2 h2⟩
      · by_cases hc' : Above near (layerSet Γ o neutral ok k x) c'
        · exact (h1 a).2 c' hcc' κ κ' ((hA hc a κ).1 h2) ((hA hc' a κ').1 h3)
        · exact (h1 _).2 c' hcc' κ κ' ((hB (Or.inr hm) a κ).1 h2) ((hB (Or.inl hc') a κ').1 h3)
    · have hn : ∀ c', Adj near c c' → Above near (layerSet Γ o neutral ok k x) c' :=
        fun c' hcc' ↦ by_contra fun h1 ↦ hm (mem_of_adj hc hcc' h1)
      refine forall_congr' fun a ↦ and_congr
        (exists_congr fun κ ↦ and_congr_right fun _ ↦ hA hc a κ)
        (forall_congr' fun c' ↦ forall_congr' fun hcc' ↦ forall_congr' fun κ ↦
          forall_congr' fun κ' ↦ ?_)
      rw [hA hc a κ, hA (hn c' hcc') a κ']
  · have hn : ∀ c', Adj near c c' → ¬ Above near (layerSet Γ o neutral ok k x) c' ∨
        Mem near (layerSet Γ o neutral ok k x) c' := fun c' hcc' ↦ by
      by_cases h1 : Above near (layerSet Γ o neutral ok k x) c'
      · exact Or.inr (mem_of_adj h1 (hcc'.symm hs) hc)
      · exact Or.inl h1
    refine (Equiv.swap q.1 q.2.1).forall_congr fun a ↦ and_congr
      (exists_congr fun κ ↦ and_congr_right fun _ ↦ hB (Or.inl hc) a κ)
      (forall_congr' fun c' ↦ forall_congr' fun hcc' ↦ forall_congr' fun κ ↦
        forall_congr' fun κ' ↦ ?_)
    rw [hB (Or.inl hc) a κ, hB (hn c' hcc') a κ']

/-- The choices for the layer after the exchange are the same. -/
theorem isChoice_exchange (h : IsChoice Γ o neutral ok k x q) :
    IsChoice Γ o neutral ok k (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x) =
      IsChoice Γ o neutral ok k x := by
  funext q'
  unfold IsChoice layerSet
  rw [isGoodCell_exchange hK hs hmove h]
  refine propext (and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun c ↦
    forall_congr' fun hc ↦ ?_)
  rw [h.isKind_above hK hmove hc.1, h.isKind_above hK hmove hc.1]

/-- For a layer before, the two copies are interchanged. -/
theorem isChoice_exchange_of_lt (h : IsChoice Γ o neutral ok k x q) {j : ℕ} (hj : j < k)
    (q' : ι × ι × Bool) :
    IsChoice Γ o neutral ok j (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x) q' ↔
      IsChoice Γ o neutral ok j x
        (Equiv.swap q.1 q.2.1 q'.1, Equiv.swap q.1 q.2.1 q'.2.1, q'.2.2) := by
  unfold IsChoice layerSet
  rw [isGoodCell_exchange hK hs hmove h]
  refine and_congr (Equiv.injective _).ne_iff.symm (and_congr_right fun _ ↦
    forall_congr' fun c ↦ forall_congr' fun hc ↦ ?_)
  have h1 := Or.inl (b := Mem near (layerSet Γ o neutral ok k x) c) (IsLayer.not_above hs hc hj)
  rw [h.isKind_below hK hmove h1, h.isKind_below hK hmove h1]

/-- **The first choices after the exchange are the same.** -/
theorem isFirstChoice_exchange {k₀ : ℕ} {p : ℕ × ι × ι × Bool}
    (h : IsFirstChoice Γ o neutral ok k₀ x p) :
    IsFirstChoice Γ o neutral ok k₀
        (exchangeCopies p.2.1 p.2.2.1 (familyFlags Γ o neutral ok p.1 x) x) =
      IsFirstChoice Γ o neutral ok k₀ x := by
  obtain ⟨-, hc, hmin⟩ := h
  set x' := exchangeCopies p.2.1 p.2.2.1 (familyFlags Γ o neutral ok p.1 x) x with hx'
  have h1 : IsChoice Γ o neutral ok p.1 x' = IsChoice Γ o neutral ok p.1 x :=
    isChoice_exchange hK hs hmove hc
  have h2 : ∀ j < p.1, ¬ ∃ q, IsChoice Γ o neutral ok j x' q := fun j hj ⟨q, hq⟩ ↦
    hmin j hj ⟨_, (isChoice_exchange_of_lt hK hs hmove hc hj q).1 hq⟩
  funext p'
  refine propext (and_congr_right fun _ ↦ ?_)
  rcases lt_trichotomy p'.1 p.1 with h3 | h3 | h3
  · exact iff_of_false (fun h4 ↦ h2 _ h3 ⟨_, h4.1⟩) fun h4 ↦ hmin _ h3 ⟨_, h4.1⟩
  · rw [h3, h1]
    exact and_congr_right fun _ ↦ iff_of_true h2 hmin
  · exact iff_of_false (fun h4 ↦ h4.2 _ h3 ⟨p.2, h1 ▸ hc⟩) fun h4 ↦ h4.2 _ h3 ⟨p.2, hc⟩

/-- **The rule of the layers is a rule.** -/
theorem isRule_surfaceRule {k₀ : ℕ} {sat : C → (E → G) → Prop}
    (hsat : ∀ c g g', (∀ e ∈ supp c, g e = g' e) → sat c g → sat c g') :
    IsRule 𝓛 sat (surfaceRule (M := M) (K₀ := K₀) (ι := ι) Γ o neutral ok k₀) := by
  classical
  intro x i j f hx hr
  unfold surfaceRule at hr
  split_ifs at hr with h
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  have hfirst := h.choose_spec
  set p₀ := h.choose with hp₀
  obtain ⟨k, q⟩ := p₀
  have hc : IsChoice Γ o neutral ok k x q := hfirst.2.1
  have F := fits_surface (layers hc.last) hK hc.kind hmove
  -- the last step
  have hend : ∀ e (T : Fin (steps (M + 1) K₀)), slab T = M + 1 →
      ¬ IsS (MemAt near (layerSet Γ o neutral ok k x)) (Γ.link e) (slab T) ∧
      (familyFlags Γ o neutral ok k x).new e T = false := fun e T hT ↦ by
    obtain ⟨p, hp⟩ := Γ.link_nonempty e
    obtain ⟨a1, a2⟩ := hc.last_slab p
    have a3 : ¬ IsS (MemAt near (layerSet Γ o neutral ok k x)) (Γ.link e) (slab T) := by
      rw [hT]
      exact fun h1 ↦ a2 (h1 p hp)
    refine ⟨a3, lineFlag_of_not (layers hc.last) ?_ a3⟩
    rw [hT]
    exact (layers hc.last).not_isB_of (Γ.near_link e p hp) (by omega) (by omega) a1 a2
  have hpos : 0 < steps (M + 1) K₀ := by unfold steps; positivity
  have hval : ∀ {h h' : History E V C G K (steps (M + 1) K₀)} {clean fixed},
      Fits 𝓛 supp o (familyFlags Γ o neutral ok k x) clean fixed h h' →
      (∀ e T, clean e T → IsS (MemAt near (layerSet Γ o neutral ok k x)) (Γ.link e) (slab T)) →
      (fun e ↦ val 𝓛 (exchange (familyFlags Γ o neutral ok k x) h h') e (steps (M + 1) K₀)) =
        fun e ↦ val 𝓛 h e (steps (M + 1) K₀) := fun F hcl ↦ funext fun e ↦ by
    have hT : slab (⟨steps (M + 1) K₀ - 1, by omega⟩ : Fin (steps (M + 1) K₀)) = M + 1 := by
      unfold slab steps
      rw [Nat.div_eq_iff (by omega)]
      constructor <;> ring_nf <;> omega
    obtain ⟨a1, a2⟩ := hend e _ hT
    have a3 := F.val_exchange e _ fun h1 ↦ a1 (hcl e _ h1)
    rw [a2] at a3
    simpa only [Nat.sub_add_cancel hpos, Bool.cond_false] using a3
  refine ⟨hc.1, fun _ ↦ rfl, ⟨F.valid_exchange hsat (hx _) (hx _),
    F.symm.valid_exchange hsat (hx _) (hx _)⟩, ⟨hval F fun _ _ h1 ↦ h1.2,
    hval F.symm fun _ _ h1 ↦ h1.2⟩, ?_⟩
  have e1 := isFirstChoice_exchange hK hs hmove hfirst
  have e2 : familyFlags Γ o neutral ok k
      (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x) =
        familyFlags Γ o neutral ok k x := by
    exact familyFlags_congr (isGoodCell_exchange hK hs hmove hc)
  have h' : ∃ p, IsFirstChoice Γ o neutral ok k₀
      (exchangeCopies q.1 q.2.1 (familyFlags Γ o neutral ok k x) x) p := by rw [e1]; exact h
  have e3 : h'.choose = (k, q) := by
    rw [hp₀]
    congr 1
  unfold surfaceRule
  rw [dite_eq_left h', e3, e2]

end Exchange

/-! ### Two copies are of the same kind -/

/-- **There is no choice** for the layers `k < k₀`. -/
def IsStuck (Γ : Geometry near 𝓛 supp) (o : G) (neutral : V → Option K → Prop) (ok : Bool → Prop)
    (k₀ : ℕ) (x : ι → History E V C G K (steps (M + 1) K₀)) : Prop :=
  ∀ k < k₀, ¬ ∃ q, IsChoice Γ o neutral ok k x q

theorem isSome_surfaceRule {k₀ : ℕ} (h : ¬ IsStuck Γ o neutral ok k₀ x) :
    (surfaceRule Γ o neutral ok k₀ x).isSome := by
  classical
  unfold IsStuck at h
  push Not at h
  have h1 : ∃ k, k < k₀ ∧ ∃ q, IsChoice Γ o neutral ok k x q := by
    obtain ⟨k, hk, h2⟩ := h
    exact ⟨k, hk, h2⟩
  obtain ⟨hk, q, hq⟩ := Nat.find_spec h1
  have h2 : ∃ p, IsFirstChoice Γ o neutral ok k₀ x p :=
    ⟨(Nat.find h1, q), hk, hq, fun j hj h3 ↦ Nat.find_min h1 hj ⟨hj.trans hk, h3⟩⟩
  unfold surfaceRule
  rw [dite_eq_left h2]
  rfl

/-- **Without a choice two copies have different kinds on each layer**, if no cell of the last two
slabs is within `k`. -/
theorem IsStuck.kind_ne {k₀ : ℕ} (h : IsStuck Γ o neutral ok k₀ x) (hk : k < k₀)
    (hr : ∀ p, near p p) (hs : ∀ p q, near p q → near q p)
    (hP : ∀ p q, Relation.ReflTransGen near p q)
    (hn : ∀ c : P × Fin (M + 1 + 1), M ≤ c.2 → ¬ Within near (IsGoodCell Γ o neutral ok x) k c)
    {c₀ : P × Fin (M + 1 + 1)} (h₀ : IsLayer near (IsGoodCell Γ o neutral ok x) k c₀) {i j : ι}
    (hij : i ≠ j) {κ : Bool} (hi : IsKind Γ o neutral (x i) c₀.1 c₀.2 κ) :
    ¬ IsKind Γ o neutral (x j) c₀.1 c₀.2 κ := fun hj ↦ by
  classical
  have hn' : ∀ c : P × Fin (M + 1 + 1), M ≤ c.2 → ¬ Below near (layerSet Γ o neutral ok k x) c :=
    fun c hc h1 ↦ hn c hc (below_beyond_iff.1 h1)
  -- each copy has one kind on the layer
  have key : ∀ a, IsKind Γ o neutral (x a) c₀.1 c₀.2 κ →
      ∀ c, Mem near (layerSet Γ o neutral ok k x) c → IsKind Γ o neutral (x a) c.1 c.2 κ :=
    fun a ha c hc ↦ by
      have h1 := eq_of_locally_constant hr hs hP (fun p ↦ hn' _ (by simp))
        (fun c ↦ IsKind Γ o neutral (x a) c.1 c.2 κ) (fun c d hc hd hcd ↦ propext ⟨fun h2 ↦ ?_,
          fun h2 ↦ ?_⟩) h₀ hc
      · exact h1 ▸ ha
      · obtain ⟨κ', -, h3⟩ := (IsLayer.isGood hs hd a).1
        exact (IsLayer.isGood hs hc a).2 d hcd _ _ h2 h3 ▸ h3
      · obtain ⟨κ', -, h3⟩ := (IsLayer.isGood hs hc a).1
        exact (IsLayer.isGood hs hc a).2 d hcd _ _ h3 h2 ▸ h3
  exact h k hk ⟨(i, j, κ), hij, hn', fun c hc ↦ ⟨key i hi c hc, key j hj c hc⟩⟩

/-- **With more copies than allowed kinds** a family without a choice has cells of the last two
slabs that are joined with the first slab by cells that are not good. -/
theorem IsStuck.exists_below [Fintype ι] (h : IsStuck Γ o neutral ok 1 x)
    (hι : 1 < Fintype.card ι)
    (hok : ∀ f : ι → Bool, (∀ a, ok (f a)) → ∃ i j, i ≠ j ∧ f i = f j) (hr : ∀ p, near p p)
    (hs : ∀ p q, near p q → near q p) (hP : ∀ p q, Relation.ReflTransGen near p q) :
    ∃ c : P × Fin (M + 1 + 1), M ≤ c.2 ∧ Below near (IsGoodCell Γ o neutral ok x) c := by
  by_contra! hn
  have h0 : ∀ c : P × Fin (M + 1 + 1), Within near (IsGoodCell Γ o neutral ok x) 0 c →
      Below near (IsGoodCell Γ o neutral ok x) c := by
    have key : ∀ {j} {c : P × Fin (M + 1 + 1)}, Within near (IsGoodCell Γ o neutral ok x) j c →
        j = 0 → Below near (IsGoodCell Γ o neutral ok x) c := by
      intro j c h1
      induction h1 with
      | start j p => exact fun _ ↦ .start p
      | step _ hab hb ih => exact fun hj ↦ .step (ih hj) hab hb
      | pass _ _ _ => exact fun hj ↦ absurd hj (Nat.succ_ne_zero _)
    exact fun c h1 ↦ key h1 rfl
  have hn' : ∀ c : P × Fin (M + 1 + 1), M ≤ c.2 →
      ¬ Within near (IsGoodCell Γ o neutral ok x) 0 c := fun c hc h1 ↦ hn c hc (h0 c h1)
  by_cases hS : ∃ c₀, IsLayer near (IsGoodCell Γ o neutral ok x) 0 c₀
  · obtain ⟨c₀, h₀⟩ := hS
    choose f hf1 hf2 using fun a ↦ (IsLayer.isGood hs h₀ a).1
    obtain ⟨i, j, hij, h1⟩ := hok f hf1
    exact h.kind_ne one_pos hr hs hP hn' h₀ hij (hf2 i) (h1 ▸ hf2 j)
  · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hι
    exact h 0 one_pos ⟨(i, j, false), hij, fun c hc h1 ↦ hn' c hc (below_beyond_iff.1 h1),
      fun c hc ↦ (hS ⟨c, hc⟩).elim⟩

variable [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **The mean of a function that is antisymmetric in the copies** is at most its largest value
times the weight of the families without a choice for the layers `k < k₀`. -/
theorem abs_sum_surface_le (k₀ : ℕ) (hK : 0 < K₀) (hs : ∀ p q, near p q → near q p)
    (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o)
    {sat : C → (E → G) → Prop}
    (hsat : ∀ c g g', (∀ e ∈ supp c, g e = g' e) → sat c g → sat c g')
    {w : Factors E V C G K (steps (M + 1) K₀)} (hw : ∀ h, 0 ≤ weight 𝓛 sat w h)
    {F₀ F₁ : (ι → E → G) → ℝ} (hF : ∀ i j, i ≠ j → ∀ g, F₀ (g ∘ Equiv.swap i j) = -F₀ g)
    {B : ℝ} (hB : ∀ g g', |F₀ g * F₁ g'| ≤ B) :
    |∑ x : ι → History E V C G K (steps (M + 1) K₀), (∏ a, weight 𝓛 sat w (x a)) *
      (F₀ (fun a ↦ (x a).start) * F₁ fun a e ↦ val 𝓛 (x a) e (steps (M + 1) K₀))| ≤
      B * ∑ x : ι → History E V C G K (steps (M + 1) K₀) with IsStuck Γ o neutral ok k₀ x,
        ∏ a, weight 𝓛 sat w (x a) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ _ ↦ o) fun _ _ ↦ o)
  refine (abs_sum_le (isRule_surfaceRule (Γ := Γ) (ok := ok) (k₀ := k₀) hK hs hmove hsat) hw hF
    hB).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
      fun x _ _ ↦ prod_nonneg fun a _ ↦ hw (x a)) hB0)
  exact mem_filter.2 ⟨mem_univ _, by_contra fun h ↦ (mem_filter.1 hx).2 (isSome_surfaceRule h)⟩

end Copies

end LGT.EventHistory

end
