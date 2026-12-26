/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxExact
import LGTLean.Net.DualSum
import LGTLean.Net.GoodShell
import LGTLean.Net.ShellBlocks

/-!
# The dual graph of a sub-box, with one vertex for everything outside

* `LGT.CubicCells.collapse lo hi` — the map of the cubes that sends all cubes outside of the sub-box
  with the corners `lo` and `hi` to the exterior.
* `LGT.CubicCells.isExact_subBox` — **the plaquettes of the sub-box are exact with respect to the
  graph of its cubes and one more vertex**: a set of plaquettes of the sub-box has no boundary
  exactly when it is a cut of this graph. *Proof:* a cut of the dual graph of the whole box without
  plaquettes outside of the sub-box is constant outside, since the outside is connected.
* `LGT.Clusters.IsBad.collapse` — a bad shell stays bad if vertices of the first kind are
  identified.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising

noncomputable section

namespace LGT.Clusters

variable {ι V₁ V₁' E₁ V₂ E₂ : Type*} [DecidableEq E₁] [DecidableEq E₂] [DecidableEq V₁']
  {S₁ : E₁ → Finset V₁} {S₂ : E₂ → Finset V₂} {b : ι → Finset V₁} {T : Finset E₁ → Set ι}
  {L : Set E₂} {H : Finset E₂ → Set ι}

omit [DecidableEq E₁] in
theorem Reach.image (π : V₁ → V₁') {O : Finset E₁} {c : Finset V₁} {v : V₁}
    (h : Reach S₁ O c v) : Reach (fun e ↦ (S₁ e).image π) O (c.image π) (π v) := by
  induction h with
  | start hv => exact .start (mem_image_of_mem π hv)
  | step _ he hu hv ih => exact .step ih he (mem_image_of_mem π hu) (mem_image_of_mem π hv)

omit [DecidableEq E₁] in
theorem Reach.mono_set {O : Finset E₁} {c c' : Finset V₁} (h : c ⊆ c') {v : V₁}
    (hv : Reach S₁ O c v) : Reach S₁ O c' v := by
  induction hv with
  | start hv => exact .start (h hv)
  | step _ he hu hv ih => exact .step ih he hu hv

omit [DecidableEq E₁] in
theorem cluster_subset_image (π : V₁ → V₁') (O : Finset E₁) (v : V₁) :
    cluster S₁ O {v} ⊆ cluster (fun e ↦ (S₁ e).image π) O {π v} := fun e he ↦ by
  obtain ⟨h1, u, hu, h2⟩ := mem_cluster.1 he
  refine mem_cluster.2 ⟨h1, π u, mem_image_of_mem π hu, ?_⟩
  have h3 := h2.image π
  rwa [image_singleton] at h3

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- **Identification of vertices.** If vertices of the first kind are identified by a map `π`, a bad
shell stays bad, for blocks and an outside that contain the images. -/
theorem IsBad.collapse (π : V₁ → V₁') (hT : Monotone T) {Long : Finset E₂ → Prop} {r : Finset V₁}
    {X Y : Finset ι} {d : ι → ι → ℝ} {R : ℝ} {b' : ι → Finset V₁'} {r' : Finset V₁'}
    (hb : ∀ x, ∀ v ∈ b x, π v ∈ b' x) (hr : ∀ v ∈ r, π v ∈ r') {O₁ : Finset E₁} {O₂ : Finset E₂}
    (h : IsBad S₁ S₂ b T L H Long r X Y d R O₁ O₂) :
    IsBad (fun e ↦ (S₁ e).image π) S₂ b' T L H Long r' X Y d R O₁ O₂ := by
  have hmeet : ∀ {x y}, Meets S₁ (b x) (fun K ↦ y ∈ T K) O₁ →
      Meets (fun e ↦ (S₁ e).image π) (b' x) (fun K ↦ y ∈ T K) O₁ := fun {x y} ⟨v, hv, h1⟩ ↦
    ⟨π v, hb x v hv, hT (cluster_subset_image π O₁ v) h1⟩
  rcases h with h | ⟨y, hy, v, hv, h⟩ | ⟨x, hx, y, h1, h2⟩ | ⟨x, hx, l, h, h1⟩
  · exact .inl h
  · refine .inr (.inl ⟨y, hy, π v, hb y v hv, (h.image π).mono_set fun u hu ↦ ?_⟩)
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    exact hr w hw
  · exact .inr (.inr (.inl ⟨x, hx, y, h1, hmeet h2⟩))
  · refine .inr (.inr (.inr ⟨x, hx, l, ?_, h1⟩))
    clear h1 hx
    induction l generalizing x with
    | nil => trivial
    | cons t l ih =>
      obtain ⟨y, ℓ, z⟩ := t
      obtain ⟨h2, h3, h4⟩ := h
      exact ⟨hmeet h2, h3, ih z h4⟩

end LGT.Clusters

namespace LGT.CubicCells

open SpinClusters

variable {n : Fin 3 → ℕ}

/-- The cube is in the sub-box. -/
def InBox (lo hi : Fin 3 → ℕ) (c : BoxCube n) : Prop := ∀ j, lo j ≤ (c j : ℕ) ∧ (c j : ℕ) < hi j

open scoped Classical in
/-- All cubes outside of the sub-box are sent to the exterior. -/
def collapse (lo hi : Fin 3 → ℕ) (q : Option (BoxCube n)) : Option (BoxCube n) :=
  if ∃ c, q = some c ∧ InBox lo hi c then q else none

theorem collapse_some {lo hi : Fin 3 → ℕ} {c : BoxCube n} (h : InBox lo hi c) :
    collapse lo hi (some c) = some c := ite_eq_left ⟨c, rfl, h⟩

theorem collapse_none {lo hi : Fin 3 → ℕ} {q : Option (BoxCube n)}
    (h : ¬∃ c, q = some c ∧ InBox lo hi c) : collapse lo hi q = none := ite_eq_right h

open scoped Classical in
/-- The plaquettes of a sub-box. -/
def plaqSet (n lo hi : Fin 3 → ℕ) : Finset (BoxPlaq n) := univ.filter (· ∈ plaqsIn lo hi)

theorem mem_plaqSet {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} :
    p ∈ plaqSet n lo hi ↔ p ∈ plaqsIn lo hi := by simp [plaqSet]

/-- A plaquette outside of the sub-box has both sides outside. -/
theorem collapse_eq_none_of_notMem {lo hi : Fin 3 → ℕ} {p : BoxPlaq n} (hp : p ∉ plaqsIn lo hi) :
    collapse lo hi (plaqSrc p) = none ∧ collapse lo hi (plaqDst p) = none :=
  ⟨collapse_none fun ⟨_, h, hc⟩ ↦ hp (mem_plaqsIn_of_side (.inl h) hc),
    collapse_none fun ⟨_, h, hc⟩ ↦ hp (mem_plaqsIn_of_side (.inr h) hc)⟩

/-- The plaquette below a cube, in the direction `j`. -/
theorem exists_plaq_below (c : BoxCube n) (j : Fin 3) : ∃ p : BoxPlaq n, p.val.2 = j ∧
    (p.val.1 j : ℕ) = c j ∧ plaqDst p = some c ∧
      ((c j : ℕ) = 0 ∨ ∃ c' : BoxCube n, plaqSrc p = some c' ∧ (c' j : ℕ) + 1 = c j) := by
  refine ⟨⟨(fun i ↦ ⟨c i, (c i).isLt.trans (Nat.lt_succ_self _)⟩, j), (c (j + 1)).isLt,
    (c (j + 2)).isLt⟩, rfl, rfl, side_eq_some.2.2 fun i ↦ rfl, ?_⟩
  by_cases h : (c j : ℕ) = 0
  · exact .inl h
  · refine .inr ⟨Function.update c j ⟨c j - 1, (Nat.sub_le _ _).trans_lt (c j).isLt⟩,
      side_eq_some.1.2 fun i ↦ ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi
        simp only [Function.update_self, ite_true]
        omega
      · simp only [Function.update_of_ne hi, hi, ite_false, add_zero]
    · simp only [Function.update_self]
      omega

/-- The plaquette above a cube, in the direction `j`. -/
theorem exists_plaq_above (c : BoxCube n) (j : Fin 3) : ∃ p : BoxPlaq n, p.val.2 = j ∧
    (p.val.1 j : ℕ) = c j + 1 ∧ plaqSrc p = some c ∧
      ((c j : ℕ) + 1 = n j ∨ ∃ c' : BoxCube n, plaqDst p = some c' ∧ (c' j : ℕ) = c j + 1) := by
  obtain ⟨h1, h2, -⟩ := fin_ne j
  refine ⟨⟨(fun i ↦ ⟨c i + if i = j then 1 else 0, by have := (c i).isLt; split_ifs <;> omega⟩, j),
    ?_, ?_⟩, rfl, ?_, side_eq_some.1.2 fun i ↦ rfl, ?_⟩
  · simp only [h1, ite_false, add_zero]
    exact (c (j + 1)).isLt
  · simp only [h2, ite_false, add_zero]
    exact (c (j + 2)).isLt
  · simp
  by_cases h : (c j : ℕ) + 1 = n j
  · exact .inl h
  · have h3 := (c j).isLt
    refine .inr ⟨Function.update c j ⟨c j + 1, by omega⟩, side_eq_some.2.2 fun i ↦ ?_, ?_⟩
    · by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    · simp

/-- A side of a plaquette at the surface of the box is the exterior. -/
theorem plaqSrc_eq_none {p : BoxPlaq n} (h : (p.val.1 p.val.2 : ℕ) = 0) : plaqSrc p = none := by
  rcases h1 : plaqSrc p with - | c
  · rfl
  · have h2 := side_eq_some.1.1 h1 p.val.2
    rw [ite_eq_left rfl] at h2
    omega

theorem plaqDst_eq_none {p : BoxPlaq n} (h : (p.val.1 p.val.2 : ℕ) = n p.val.2) :
    plaqDst p = none := by
  rcases h1 : plaqDst p with - | c
  · rfl
  · have h2 := side_eq_some.2.1 h1 p.val.2
    have h3 := (c p.val.2).isLt
    omega

/-- **The outside of a sub-box is connected.** -/
theorem eq_none_of_outside {lo hi : Fin 3 → ℕ} {g : Option (BoxCube n) → ZMod 2}
    (hg : ∀ p : BoxPlaq n, p ∉ plaqsIn lo hi → g (plaqSrc p) = g (plaqDst p)) {c : BoxCube n}
    (hc : ¬InBox lo hi c) : g (some c) = g none := by
  obtain ⟨j, hj⟩ := not_forall.1 hc
  by_cases h : lo j ≤ (c j : ℕ)
  · -- upwards
    have h1 : hi j ≤ (c j : ℕ) := by
      by_contra h2
      exact hj ⟨h, not_le.1 h2⟩
    clear hj hc h
    induction hk : n j - (c j : ℕ) generalizing c with
    | zero => have := (c j).isLt; omega
    | succ k ih =>
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := exists_plaq_above c j
      have h3 : p ∉ plaqsIn lo hi := fun h3 ↦ by
        have h4 := h3 j
        rw [hp1] at h4
        omega
      have h4 := hg p h3
      rw [hp2] at h4
      rcases hp3 with h5 | ⟨c', h5, h6⟩
      · rw [h4, plaqDst_eq_none (by rw [hp, hp1, h5])]
      · rw [h4, h5]
        exact ih (by omega) (by omega)
  · -- downwards
    have h1 : (c j : ℕ) < lo j := not_le.1 h
    clear hj hc h
    induction hk : (c j : ℕ) generalizing c with
    | zero =>
      obtain ⟨p, hp, hp1, hp2, -⟩ := exists_plaq_below c j
      have h3 : p ∉ plaqsIn lo hi := fun h3 ↦ by
        have h4 := h3 j
        rw [hp1] at h4
        omega
      rw [← hp2, ← hg p h3, plaqSrc_eq_none (by rw [hp, hp1, hk])]
    | succ k ih =>
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := exists_plaq_below c j
      have h3 : p ∉ plaqsIn lo hi := fun h3 ↦ by
        have h4 := h3 j
        rw [hp1] at h4
        omega
      rcases hp3 with h5 | ⟨c', h5, h6⟩
      · omega
      · rw [← hp2, ← hg p h3, h5]
        exact ih (by omega) (by omega)

/-- **Exactness of a sub-box**, with one vertex for everything outside. -/
theorem isExact_subBox (lo hi : Fin 3 → ℕ) :
    IsExact (fun p : plaqSet n lo hi ↦ boxSet n (.inl p.val))
      (fun p ↦ collapse lo hi (plaqSrc p.val)) fun p ↦ collapse lo hi (plaqDst p.val) := fun f ↦ by
  classical
  -- the extension by zero
  set F : BoxPlaq n → ZMod 2 := fun p ↦ if h : p ∈ plaqSet n lo hi then f ⟨p, h⟩ else 0 with hF
  have hF1 : ∀ p : plaqSet n lo hi, F p.val = f p := fun p ↦ dite_eq_left p.property
  have hF0 : ∀ p, p ∉ plaqSet n lo hi → F p = 0 := fun p hp ↦ dite_eq_right hp
  have h1 : chainBoundary (fun p : plaqSet n lo hi ↦ boxSet n (.inl p.val)) f =
      chainBoundary (fun p ↦ boxSet n (.inl p)) F := by
    rw [chainBoundary, chainBoundary, ← sum_subset (subset_univ (plaqSet n lo hi)) fun p _ hp ↦ by
      rw [hF0 p hp, zero_smul], ← sum_coe_sort (plaqSet n lo hi)]
    exact sum_congr rfl fun p _ ↦ by rw [hF1]
  rw [h1, isExact_box n F]
  constructor
  · rintro ⟨g, hg⟩
    have hout : ∀ p : BoxPlaq n, p ∉ plaqsIn lo hi → g (plaqSrc p) = g (plaqDst p) :=
      fun p hp ↦ by
        have h2 := hg p
        rw [hF0 p fun h ↦ hp (mem_plaqSet.1 h)] at h2
        exact CharTwo.add_eq_zero.1 h2.symm
    have hπ : ∀ q, g (collapse lo hi q) = g q := fun q ↦ by
      by_cases h : ∃ c, q = some c ∧ InBox lo hi c
      · obtain ⟨c, rfl, hc⟩ := h
        rw [collapse_some hc]
      · rw [collapse_none h]
        rcases q with - | c
        · rfl
        · exact (eq_none_of_outside hout fun hc ↦ h ⟨c, rfl, hc⟩).symm
    exact ⟨g, fun p ↦ by rw [hπ, hπ, ← hg, hF1]⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun q ↦ g (collapse lo hi q), fun p ↦ ?_⟩
    by_cases hp : p ∈ plaqSet n lo hi
    · exact (hF1 ⟨p, hp⟩).trans (hg ⟨p, hp⟩)
    · obtain ⟨h2, h3⟩ := collapse_eq_none_of_notMem fun h ↦ hp (mem_plaqSet.2 h)
      rw [hF0 p hp]
      beta_reduce
      rw [h2, h3]
      exact (CharTwo.add_self_eq_zero _).symm

/-- The two sides of a plaquette of a sub-box are different, also after the identification. -/
theorem collapse_ne {lo hi : Fin 3 → ℕ} (hlo : ∀ j, lo j < hi j) (hn : ∀ j, hi j ≤ n j)
    {p : BoxPlaq n} (hp : p ∈ plaqsIn lo hi) :
    collapse lo hi (plaqSrc p) ≠ collapse lo hi (plaqDst p) := by
  have h0 := hp p.val.2
  rw [ite_eq_left rfl, add_zero] at h0
  have h1 : ∀ i, i ≠ p.val.2 → lo i ≤ (p.val.1 i : ℕ) ∧ (p.val.1 i : ℕ) < hi i := fun i hi ↦ by
    have h2 := hp i
    rw [ite_eq_right hi] at h2
    omega
  have hne : ∀ {c : BoxCube n}, plaqSrc p = some c → plaqDst p ≠ some c := fun h h' ↦ by
    have h2 := side_eq_some.1.1 h p.val.2
    have h3 := side_eq_some.2.1 h' p.val.2
    rw [ite_eq_left rfl] at h2
    omega
  have hsome : ∀ {q q' : Option (BoxCube n)} {c : BoxCube n}, q = some c → InBox lo hi c →
      q' ≠ some c → collapse lo hi q ≠ collapse lo hi q' := fun {q q' c} h hc h' h2 ↦ by
    rw [h, collapse_some hc] at h2
    by_cases h3 : ∃ c, q' = some c ∧ InBox lo hi c
    · obtain ⟨c', rfl, hc'⟩ := h3
      rw [collapse_some hc'] at h2
      exact h' h2.symm
    · rw [collapse_none h3] at h2
      exact Option.some_ne_none _ h2
  by_cases h : (p.val.1 p.val.2 : ℕ) < hi p.val.2
  · -- the upper side is in the sub-box
    have h2 : ∀ i, (p.val.1 i : ℕ) < hi i ∧ lo i ≤ (p.val.1 i : ℕ) := fun i ↦ by
      by_cases hi : i = p.val.2
      · rw [hi]; exact ⟨h, h0.1⟩
      · exact (h1 i hi).symm
    let c : BoxCube n := fun i ↦ ⟨p.val.1 i, (h2 i).1.trans_le (hn i)⟩
    have hc : plaqDst p = some c := side_eq_some.2.2 fun i ↦ rfl
    exact (hsome hc (fun i ↦ (h2 i).symm) fun h3 ↦ hne h3 hc).symm
  · -- the lower side is
    have h2 := hlo p.val.2
    have h3 : ∀ i, (p.val.1 i : ℕ) - (if i = p.val.2 then 1 else 0) < hi i ∧
        lo i ≤ (p.val.1 i : ℕ) - if i = p.val.2 then 1 else 0 := fun i ↦ by
      by_cases hi : i = p.val.2
      · rw [hi, ite_eq_left rfl]; omega
      · rw [ite_eq_right hi]; have := h1 i hi; omega
    let c : BoxCube n := fun i ↦ ⟨(p.val.1 i : ℕ) - if i = p.val.2 then 1 else 0,
      (h3 i).1.trans_le (hn i)⟩
    have hc : plaqSrc p = some c := side_eq_some.1.2 fun i ↦ by
      simp only [c]
      split_ifs with hi
      · rw [hi]; omega
      · omega
    exact hsome hc (fun i ↦ (h3 i).symm) (hne hc)

end LGT.CubicCells

end
