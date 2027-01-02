/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CopyExchange
import LGTLean.Net.SurfaceFlags

/-!
# Cells of two kinds, and the exchange below a surface

The time of a history is divided into slabs of `2K` steps, and the space into cells `p ∈ P`. A link
and a vertex belong to some cells, any two of which are near, and a constraint to one cell
(`LGT.EventHistory.Geometry`). In a slab a cell of a history can be

* *clean* (`LGT.EventHistory.IsClean`): each link of the cell is renewed in both halves of the slab,
  with a value other than `o`, and no constraint of the cell has a mark;
* *fixed* (`LGT.EventHistory.IsFixed`): all links of the cell have the value `o` in the whole slab,
  and all moves at its vertices are neutral, that is they keep this value.

Both conditions are for each link and vertex alone, or about marks. So they hold also for a cell
that contains lines of two different histories, if they hold in both. That the new value in a clean
cell is not `o` is used for the following: no mixture of two clean cells is fixed.

* `LGT.EventHistory.surfaceFlags`: the flags for the exchange below a surface.
* `LGT.EventHistory.fits_surface`: **if two histories are both clean or both fixed on a surface of
  the kind of `LGT.Surface.Mem`, the conditions `LGT.EventHistory.Fits` hold.**
-/

noncomputable section

namespace LGT.EventHistory

open Surface

variable {P E V C G K : Type*} {N K₀ : ℕ}

/-- **The cells**: in which cells a link, a vertex and a constraint are. -/
structure Geometry (near : P → P → Prop) (𝓛 : Lines E V G K) (supp : C → Set E) where
  /-- The cells of a link. -/
  link : E → Set P
  /-- The cells of a vertex. -/
  vertex : V → Set P
  /-- The cell of a constraint. -/
  cell : C → P
  link_nonempty : ∀ e, (link e).Nonempty
  cell_nonempty : ∀ p, ∃ e, p ∈ link e
  near_vertex : ∀ v, ∀ p ∈ vertex v, ∀ q ∈ vertex v, near p q
  near_link : ∀ e, ∀ p ∈ link e, ∀ q ∈ link e, near p q
  link_subset : ∀ e, ∀ v ∈ 𝓛.ends e, link e ⊆ vertex v
  cell_mem : ∀ c, ∀ e ∈ supp c, cell c ∈ link e

/-- The number of the steps: `N + 1` slabs with two halves of `K₀` steps. -/
abbrev steps (N K₀ : ℕ) : ℕ := (N + 1) * (2 * K₀)

/-- The slab of a step. -/
def slab (T : Fin (steps N K₀)) : ℕ := (T : ℕ) / (2 * K₀)

/-- The half of the slab: false for the first one. -/
def half (T : Fin (steps N K₀)) : Bool := decide (K₀ ≤ (T : ℕ) % (2 * K₀))

variable {near : P → P → Prop} {𝓛 : Lines E V G K} {supp : C → Set E}
  (Γ : Geometry near 𝓛 supp) (o : G) (neutral : V → Option K → Prop)

/-- **A clean cell** in the slab `t`. -/
def IsClean (h : History E V C G K (steps N K₀)) (p : P) (t : ℕ) : Prop :=
  (∀ e, p ∈ Γ.link e → ∀ b : Bool, ∃ T : Fin (steps N K₀), slab T = t ∧
    half T = b ∧ ∃ y, h.new e T = some y ∧ y ≠ o) ∧
  ∀ c (T : Fin (steps N K₀)), Γ.cell c = p → slab T = t → h.mark c T = false

/-- **A fixed cell** in the slab `t`. -/
def IsFixed (h : History E V C G K (steps N K₀)) (p : P) (t : ℕ) : Prop :=
  (∀ e, p ∈ Γ.link e → ∀ T : Fin (steps N K₀), slab T = t →
    val 𝓛 h e T = o ∧ val 𝓛 h e (T + 1) = o) ∧
  ∀ v, p ∈ Γ.vertex v → ∀ T : Fin (steps N K₀), slab T = t → neutral v (h.turn v T)

/-- The kind of a cell: clean for false, fixed for true. -/
def IsKind (h : History E V C G K (steps N K₀)) (p : P) (t : ℕ) : Bool → Prop
  | false => IsClean Γ o h p t
  | true => IsFixed Γ o neutral h p t

/-- No cell is clean and fixed. -/
theorem IsKind.unique {h : History E V C G K (steps N K₀)} {p : P} {t : ℕ} {κ κ' : Bool}
    (h1 : IsKind Γ o neutral h p t κ) (h2 : IsKind Γ o neutral h p t κ') : κ = κ' := by
  have key : IsClean Γ o h p t → ¬ IsFixed Γ o neutral h p t := fun h3 h4 ↦ by
    obtain ⟨e, he⟩ := Γ.cell_nonempty p
    obtain ⟨T, hT, -, y, hy, hyo⟩ := h3.1 e he false
    have h5 := (h4.1 e he T hT).2
    rw [val_succ, hy] at h5
    exact hyo h5
  cases κ <;> cases κ'
  exacts [rfl, (key h1 h2).elim, (key h2 h1).elim, rfl]

/-! ### The flags -/

variable (ab mem : P → ℕ → Prop)

/-- The flag of a line in the cells `A` at a step. -/
def lineFlag (A : Set P) (T : Fin (steps N K₀)) : Bool :=
  bif half T then up ab mem A (slab T) else lo ab mem A (slab T)

open scoped Classical in
/-- **The flags for the exchange below a surface.** -/
def surfaceFlags : Flags E V C (steps N K₀) where
  start _ := true
  turn v T := lineFlag ab mem (Γ.vertex v) T
  new e T := lineFlag ab mem (Γ.link e) T
  mark c T := decide (¬ ab (Γ.cell c) (slab T))

variable {ab mem}

/-- Two steps in a row are in the same slab, or in the second and the first half of two slabs. -/
theorem slab_succ {S T : Fin (steps N K₀)} (hK : 0 < K₀) (h : (T : ℕ) = S + 1) :
    slab T = slab S ∨ slab T = slab S + 1 ∧ half S = true ∧ half T = false := by
  unfold slab half
  have h1 := Nat.div_add_mod (S : ℕ) (2 * K₀)
  have h2 := Nat.mod_lt (S : ℕ) (show 0 < 2 * K₀ by omega)
  rw [h]
  by_cases h3 : (S : ℕ) % (2 * K₀) + 1 < 2 * K₀
  · left
    rw [Nat.div_eq_iff (by omega), mul_comm (_ / _)]
    constructor <;> omega
  · right
    have h4 : (S : ℕ) + 1 = (S / (2 * K₀) + 1) * (2 * K₀) := by
      rw [add_mul, mul_comm (_ / _)]
      omega
    rw [h4, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    exact ⟨rfl, by simp; omega, by simpa using hK.ne'⟩

/-- Steps between two steps of the same half slab are in it. -/
theorem slab_between {S T U : Fin (steps N K₀)} (h : slab S = slab T) (h' : half S = half T)
    (h1 : S ≤ U) (h2 : U ≤ T) : slab U = slab T ∧ half U = half T := by
  have h3 : slab U = slab T := le_antisymm (Nat.div_le_div_right h2)
    (h ▸ Nat.div_le_div_right h1)
  refine ⟨h3, ?_⟩
  unfold slab at h h3
  unfold half at h' ⊢
  have a1 := Nat.div_add_mod (S : ℕ) (2 * K₀)
  have a2 := Nat.div_add_mod (T : ℕ) (2 * K₀)
  have a3 := Nat.div_add_mod (U : ℕ) (2 * K₀)
  rw [h] at a1
  rw [h3] at a3
  have b1 : (S : ℕ) ≤ U := h1
  have b2 : (U : ℕ) ≤ T := h2
  rw [decide_eq_decide] at h' ⊢
  constructor <;> intro <;> omega

/-- The flag is the same in a half slab. -/
theorem lineFlag_congr {A : Set P} {S T : Fin (steps N K₀)} (h : slab S = slab T)
    (h' : half S = half T) : lineFlag ab mem A S = lineFlag ab mem A T := by
  rw [lineFlag, lineFlag, h, h']

variable (H : Layers near ab mem)
include H

/-- Below the surface the flag is true. -/
theorem lineFlag_of_isB {A : Set P} {T : Fin (steps N K₀)} (h : IsB ab A (slab T)) :
    lineFlag ab mem A T = true := by
  obtain ⟨h1, h2⟩ := H.flag_of_isB h
  rw [lineFlag, h1, h2]
  cases half T <;> rfl

/-- Above the surface the flag is false. -/
theorem lineFlag_of_not {A : Set P} {T : Fin (steps N K₀)} (h : ¬ IsB ab A (slab T))
    (h' : ¬ IsS mem A (slab T)) : lineFlag ab mem A T = false := by
  obtain ⟨h1, h2⟩ := H.flag_of_not h h'
  rw [lineFlag, h1, h2]
  cases half T <;> rfl

/-- Away from the surface the flag does not change in time. -/
theorem lineFlag_succ (hK : 0 < K₀) {A : Set P} (hA : ∀ p ∈ A, ∀ q ∈ A, near p q)
    {S T : Fin (steps N K₀)} (h : (T : ℕ) = S + 1) (h' : ¬ IsS mem A (slab T)) :
    lineFlag ab mem A S = lineFlag ab mem A T := by
  rcases slab_succ hK h with h1 | ⟨h1, h2, h3⟩
  · by_cases h4 : IsB ab A (slab T)
    · rw [lineFlag_of_isB H h4, lineFlag_of_isB H (h1 ▸ h4)]
    · rw [lineFlag_of_not H h4 h', lineFlag_of_not H (h1 ▸ h4) (h1 ▸ h')]
  · rw [lineFlag, lineFlag, h2, h3, h1]
    exact H.up_eq_lo hA (h1 ▸ h')

variable {Γ o neutral}

/-- **The window at the end of the clean part**: the second half of the last slab on the surface. -/
theorem exists_window (hK : 0 < K₀) {h k : History E V C G K (steps N K₀)}
    (hc : ∀ p t, mem p t → IsClean Γ o h p t ∧ IsClean Γ o k p t) {e : E}
    {S T : Fin (steps N K₀)} (hST : (T : ℕ) = S + 1) (hS : IsS mem (Γ.link e) (slab S))
    (hT : ¬ IsS mem (Γ.link e) (slab T)) : ∃ T₀ ≤ S,
    (∀ U, T₀ ≤ U → U ≤ S →
      lineFlag ab mem (Γ.link e) U = lineFlag ab mem (Γ.link e) S ∧
      ∀ v ∈ 𝓛.ends e, lineFlag ab mem (Γ.vertex v) U = lineFlag ab mem (Γ.link e) S) ∧
    (∃ U, T₀ ≤ U ∧ U ≤ S ∧ (h.new e U).isSome) ∧ ∃ U, T₀ ≤ U ∧ U ≤ S ∧ (k.new e U).isSome := by
  rcases slab_succ hK hST with h1 | ⟨h1, h2, h3⟩
  · exact absurd (h1 ▸ hS) hT
  obtain ⟨p, hp⟩ := Γ.link_nonempty e
  obtain ⟨a1, a2⟩ := hc p _ (hS p hp)
  obtain ⟨U₁, b1, b2, y₁, b3, -⟩ := a1.1 e hp true
  obtain ⟨U₂, c1, c2, y₂, c3, -⟩ := a2.1 e hp true
  -- every step of this half slab is at most `S`
  have hle : ∀ U : Fin (steps N K₀), slab U = slab S → U ≤ S := fun U hU ↦ by
    by_contra! h4
    have h5 : T ≤ U := by
      rw [Fin.le_def, hST]
      exact h4
    have h6 : slab T ≤ slab U := Nat.div_le_div_right h5
    omega
  refine ⟨min U₁ U₂, (min_le_left _ _).trans (hle U₁ b1), fun U h4 h5 ↦ ?_,
    ⟨U₁, min_le_left _ _, hle U₁ b1, by rw [b3]; rfl⟩,
    ⟨U₂, min_le_right _ _, hle U₂ c1, by rw [c3]; rfl⟩⟩
  have hmin : slab (min U₁ U₂) = slab S ∧ half (min U₁ U₂) = half S := by
    rcases min_choice U₁ U₂ with h6 | h6 <;> rw [h6]
    exacts [⟨b1, b2.trans h2.symm⟩, ⟨c1, c2.trans h2.symm⟩]
  obtain ⟨h6, h7⟩ := slab_between hmin.1 hmin.2 h4 h5
  refine ⟨lineFlag_congr h6 h7, fun v hv ↦ ?_⟩
  rw [lineFlag_congr h6 h7, lineFlag, lineFlag, h2]
  exact H.up_eq_up (Γ.link_subset e v hv) (Γ.near_vertex v) (h1 ▸ hT)

omit H in
/-- The marks of a cell of the surface. -/
theorem mark_of_mem {κ : Bool} {h k : History E V C G K (steps N K₀)}
    (hκ : ∀ p t, mem p t → IsKind Γ o neutral h p t κ ∧ IsKind Γ o neutral k p t κ) {c : C}
    {T : Fin (steps N K₀)} (hm : mem (Γ.cell c) (slab T))
    (h1 : h.mark c T = true ∨ k.mark c T = true) : κ = true := by
  cases κ with
  | true => rfl
  | false =>
    obtain ⟨a1, a2⟩ := hκ _ _ hm
    rw [a1.2 c T rfl rfl, a2.2 c T rfl rfl] at h1
    simp at h1

/-- **The exchange below a surface fits**, if both histories have the same kind on it. -/
theorem fits_surface (hK : 0 < K₀) {κ : Bool} {h k : History E V C G K (steps N K₀)}
    (hκ : ∀ p t, mem p t → IsKind Γ o neutral h p t κ ∧ IsKind Γ o neutral k p t κ)
    (hmove : ∀ e r, (∀ v ∈ 𝓛.ends e, neutral v (r v)) → 𝓛.move e r o = o) :
    Fits 𝓛 supp o (surfaceFlags Γ ab mem)
      (fun e T ↦ κ = false ∧ IsS mem (Γ.link e) (slab T))
      (fun e T ↦ κ = true ∧ IsS mem (Γ.link e) (slab T)) h k := by
  have hS : ∀ e (T : Fin (steps N K₀)), ¬ (κ = false ∧ IsS mem (Γ.link e) (slab T)) →
      ¬ (κ = true ∧ IsS mem (Γ.link e) (slab T)) → ¬ IsS mem (Γ.link e) (slab T) :=
    fun e T h1 h2 h3 ↦ by cases κ; exacts [h1 ⟨rfl, h3⟩, h2 ⟨rfl, h3⟩]
  refine ⟨fun e T h1 h2 v hv ↦ ?_, fun e T hT h1 h2 ↦ ?_, fun e S T hT h1 h2 ↦ ?_,
    fun e S T hT h1 h2 ↦ ?_, fun e T h1 ↦ ?_, fun e T h1 r hr ↦ ?_, fun c T h1 e he ↦ ?_⟩
  · obtain ⟨a1, a2⟩ := H.flag_eq (Γ.link_subset e v hv) (Γ.near_vertex v) (hS e T h1 h2)
    simp only [surfaceFlags, lineFlag, a1, a2]
  · obtain ⟨p, hp⟩ := Γ.link_nonempty e
    have h3 : slab T = 0 := by rw [slab, hT, Nat.zero_div]
    exact (lineFlag_of_isB H ⟨p, hp, h3 ▸ H.start p⟩).symm
  · exact lineFlag_succ H hK (Γ.near_link e) hT (hS e T h1 h2)
  · obtain ⟨rfl, h3⟩ := h1
    exact exists_window H hK hκ hT h3 fun h4 ↦ h2 ⟨rfl, h4⟩
  · obtain ⟨rfl, h3⟩ := h1
    obtain ⟨p, hp⟩ := Γ.link_nonempty e
    obtain ⟨a1, a2⟩ := hκ p _ (h3 p hp)
    exact ⟨a1.1 e hp T rfl, a2.1 e hp T rfl⟩
  · obtain ⟨rfl, h3⟩ := h1
    obtain ⟨p, hp⟩ := Γ.link_nonempty e
    obtain ⟨a1, a2⟩ := hκ p _ (h3 p hp)
    refine hmove e r fun v hv ↦ ?_
    have h4 := Γ.link_subset e v hv hp
    rcases hr v hv with h5 | h5 <;> rw [h5]
    exacts [a1.2 v h4 T rfl, a2.2 v h4 T rfl]
  · have hp := Γ.cell_mem c e he
    refine ⟨fun ⟨h2, h3⟩ ↦ ?_, ?_⟩
    · exact absurd (mark_of_mem hκ (h3 _ hp) h1) (by rw [h2]; simp)
    by_cases h2 : mem (Γ.cell c) (slab T)
    · obtain rfl := mark_of_mem hκ h2 h1
      obtain ⟨a1, a2⟩ := hκ _ _ h2
      exact Or.inr ((a1.1 e hp T rfl).2.trans (a2.1 e hp T rfl).2.symm)
    · left
      by_cases h3 : ab (Γ.cell c) (slab T)
      · have h4 : ¬ IsB ab (Γ.link e) (slab T) := H.not_isB_of (Γ.near_link e _ hp) (by omega)
          (by omega) h3 h2
        simp [surfaceFlags, lineFlag_of_not H h4 fun h5 ↦ h2 (h5 _ hp), h3]
      · simp [surfaceFlags, lineFlag_of_isB H ⟨_, hp, h3⟩, h3]

end LGT.EventHistory

end
