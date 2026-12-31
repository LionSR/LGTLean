/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.Moves
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Homologous chains are connected by moves

If two of the three extents of the periodic cubic lattice are at least `2`, every link `l` allows
every plaquette whose boundary vanishes at `l` (`add_of_clean`). It follows that two nonzero chains
whose difference is a sum of plaquette boundaries are connected by moves (`rel_of_mem_boundaries`).
This holds for coefficients in every nontrivial abelian group.
-/

namespace LGT.WegnerDual

variable {L : Fin 3 → ℕ} {A : Type*} [AddCommGroup A]

/-- Walking along a line of the lattice. -/
lemma walk [∀ i, NeZero (L i)] {P : CubicCells.TorusVertex L
    → Prop} (i : Fin 3) {c : CubicCells.TorusVertex L} (h : P c)
    (hs : ∀ n : ℕ, n + 1 < L i → P (c + n • u i) → P (c + n • u i
        + u i)) {c' : CubicCells.TorusVertex L}
    (hc : ∀ j, j ≠ i → c' j = c j) : P c' := by
  have key (n : ℕ) (hn : n < L i) : P (c + n • u i) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hs n hn (ih (by omega))
      rwa [add_assoc, ← succ_nsmul] at this
  have e : c' = c + (c' i - c i).val • u i := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.add_apply, Pi.smul_apply, u_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
        add_sub_cancel]
    · simp [u_ne hj, hc j hj]
  rw [e]
  exact key _ (ZMod.val_lt _)

lemma line_apply {i j : Fin 3} (hj : j ≠ i) (c : CubicCells.TorusVertex L) (n : ℕ) :
    (c + n • u i : CubicCells.TorusVertex L) j = c j := by
  simp [u_ne hj]

variable (A) in
/-- Every plaquette in the directions `e`, `f` with corner `c` is allowed by `l`. -/
def Good (l : Link L) (e f : Fin 3) (c : CubicCells.TorusVertex L) : Prop :=
  ∀ r, IsCorner e f r c → Add A l e f r

lemma Good.swap {l : Link L} {e f : Fin 3} {c : CubicCells.TorusVertex L} (h : Good A l e f c) :
    Good A l f e c :=
  fun r hr ↦ (h r hr.swap).swap

variable [Nontrivial A] {e f h : Fin 3}

section Vertical

/-! ### Links orthogonal to the plane of the two long directions -/

variable {v₀ : CubicCells.TorusVertex L}

lemma Good.up (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (hf : 2
    ≤ L f) {c : CubicCells.TorusVertex L}
    (hc : c e ≠ v₀ e) (hg : Good A (v₀, h) e f c) :
    Good A (v₀, h) e f (c + u f) ∧ Good A (v₀, h) e f (c + u h) := by
  have h1 : Add A (v₀, h) f h c := by
    refine (hg c (Or.inl rfl)).hop hef heh hfh hf (Or.inl rfl) (Or.inl rfl) fun a ↦ ?_
    have e1 : v₀ ≠ c + u f := fun h' ↦ hc (by rw [h']; simp [u_ne hef])
    have e2 : v₀ ≠ c := fun h' ↦ hc (by rw [h'])
    rw [bd_right hfh]; simp [e1, e2]
  have h2 (c' : CubicCells.TorusVertex L) (hc' : IsCorner h f c c') : Good A (v₀, h) e f c' :=
      fun r hr ↦
    (h1.swap.hop hfh.symm heh.symm hef.symm hf hc' hr.swap
      fun a ↦ bd_third hfh.symm heh.symm _ _ _).swap
  exact ⟨h2 _ (Or.inr (Or.inr (Or.inl rfl))), h2 _ (Or.inr (Or.inl rfl))⟩

variable [∀ i, NeZero (L i)]

lemma eq_or_eq (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (j : Fin 3) : j = e ∨ j = f ∨ j = h := by
  revert e f h j; decide

lemma good_vertical (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
    {c : CubicCells.TorusVertex L} (hc : c e ≠ v₀ e) : Good A (v₀, h) e f c := by
  have : Fact (1 < L e) := ⟨he⟩
  have : Fact (1 < L f) := ⟨hf⟩
  have h0 : Add A (v₀, h) e f v₀ := Add.of_perp hef ⟨heh.symm, hfh.symm, Or.inl (Or.inl rfl)⟩
  have hne : (v₀ + u e : CubicCells.TorusVertex L) e ≠ v₀ e := by simp
  -- the site next to the link
  have h1 : Good A (v₀, h) e f (v₀ + u e) := by
    have e1 : v₀ ≠ v₀ + u e + u f := fun h' ↦ by
      have := congrFun h' e; simp [u_ne hef] at this
    have e2 : v₀ ≠ v₀ + u e := fun h' ↦ by have := congrFun h' e; simp at this
    have h2 : Add A (v₀, h) f h (v₀ + u e) :=
      h0.hop hef heh hfh hf (Or.inr (Or.inl rfl)) (Or.inl rfl) fun a ↦ by
        rw [bd_right hfh]; simp [e1, e2]
    exact fun r hr ↦ (h2.swap.hop hfh.symm heh.symm hef.symm hf (Or.inl rfl) hr.swap
      fun a ↦ bd_third hfh.symm heh.symm _ _ _).swap
  -- all sites with the same coordinate `e`
  have h2 (c : CubicCells.TorusVertex L) (hc : c e = (v₀ + u e : CubicCells.TorusVertex L) e) :
      Good A (v₀, h) e f c := by
    have h3 :
        Good A (v₀, h) e f (Function.update c h ((v₀ + u e : CubicCells.TorusVertex L) h)) := by
      refine walk f h1 (fun n _ hn ↦ (hn.up hef heh hfh hf ?_).1) fun j hj ↦ ?_
      · rw [line_apply hef]; exact hne
      · rcases eq_or_eq hef heh hfh j with rfl | rfl | rfl
        · rw [Function.update_of_ne heh, hc]
        · exact absurd rfl hj
        · simp
    refine walk h h3 (fun n _ hn ↦ (hn.up hef heh hfh hf ?_).2) fun j hj ↦ ?_
    · rw [line_apply heh, Function.update_of_ne heh, hc]; exact hne
    · rw [Function.update_of_ne hj]
  -- all sites with another coordinate `f`
  have h3 (c : CubicCells.TorusVertex L) (hc : c f ≠ v₀ f) : Good A (v₀, h) e f c := by
    refine walk (P := Good A (v₀, h) e f) e
      (h2 (Function.update c e ((v₀ + u e : CubicCells.TorusVertex L) e)) (by simp))
      (fun n _ hn ↦ (hn.swap.up hef.symm hfh heh he ?_).1.swap) fun j hj ↦ ?_
    · rw [line_apply hef.symm, Function.update_of_ne hef.symm]; exact hc
    · rw [Function.update_of_ne hj]
  refine walk (P := Good A (v₀, h) e f) f
    (h3 (Function.update c f ((v₀ + u f : CubicCells.TorusVertex L) f)) (by simp))
    (fun n _ hn ↦ (hn.up hef heh hfh hf ?_).1) fun j hj ↦ ?_
  · rw [line_apply hef, Function.update_of_ne hef]; exact hc
  · rw [Function.update_of_ne hj]

lemma add_vertical (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
    (r : CubicCells.TorusVertex L) : Add A (v₀, h) e f r := by
  have : Fact (1 < L e) := ⟨he⟩
  by_cases hr : r e = v₀ e
  · exact good_vertical hef heh hfh he hf (c := r + u e) (by simp [hr]) r (Or.inr (Or.inl rfl))
  · exact good_vertical hef heh hfh he hf hr r (Or.inl rfl)

end Vertical

section Horizontal

/-! ### Links in the direction `e` of the plane of the two long directions -/

variable {v₀ : CubicCells.TorusVertex L}

omit [Nontrivial A] in
lemma exists_clean (hef : e ≠ f) (he : 2 ≤ L e) (c : CubicCells.TorusVertex L) :
    ∃ r, IsCorner e f r c ∧ ∀ a : A, bd e f r a (v₀, e) = 0 := by
  have : Fact (1 < L e) := ⟨he⟩
  have key (r : CubicCells.TorusVertex L) (hr : r e ≠ v₀ e) (a : A) : bd e f r a (v₀, e) = 0 := by
    have e1 : v₀ ≠ r := fun h' ↦ hr (by rw [h'])
    have e2 : v₀ ≠ r + u f := fun h' ↦ hr (by rw [h']; simp [u_ne hef])
    rw [bd_left hef]; simp [e1, e2]
  by_cases hc : c e = v₀ e
  · exact ⟨c - u e, Or.inr (Or.inl (by simp)), key _ (by simp [hc])⟩
  · exact ⟨c, Or.inl rfl, key _ hc⟩

/-- From a plaquette orthogonal to `e` to all those with one of its corners. -/
lemma Add.around (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
    {r c : CubicCells.TorusVertex L} (hr : Add A (v₀, e) f h r) (hc : IsCorner f h r c) : Good A
        (v₀, e) f h c := by
  obtain ⟨r', hr', hcl⟩ := exists_clean (A := A) (v₀ := v₀) hef he c
  have h1 : Add A (v₀, e) f e r' := hr.swap.hop hfh.symm heh.symm hef.symm hf hc.swap hr'.swap
    fun a ↦ by rw [bd_swap]; exact hcl _
  exact fun r'' hr'' ↦ h1.swap.hop hef heh hfh hf hr' hr'' fun a ↦ bd_third hef heh _ _ _

variable [∀ i, NeZero (L i)]

lemma add_normal (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
    (r : CubicCells.TorusVertex L) : Add A (v₀, e) f h r := by
  -- moving orthogonally to `e`
  have hplane (c c' : CubicCells.TorusVertex L) (hc : Good A (v₀, e) f h c) (hcc : c' e = c e) :
      Good A (v₀, e) f h c' := by
    have h1 : Good A (v₀, e) f h (Function.update c' h (c h)) := by
      refine walk f hc (fun n _ hn ↦ (hn _ (Or.inl rfl)).around hef heh hfh he hf
        (Or.inr (Or.inl rfl))) fun j hj ↦ ?_
      rcases eq_or_eq hef heh hfh j with rfl | rfl | rfl
      · rw [Function.update_of_ne heh, hcc]
      · exact absurd rfl hj
      · simp
    refine walk h h1 (fun n _ hn ↦ (hn _ (Or.inl rfl)).around hef heh hfh he hf
      (Or.inr (Or.inr (Or.inl rfl)))) fun j hj ↦ ?_
    rw [Function.update_of_ne hj]
  -- moving along `e`, away from the link
  have hstep (c : CubicCells.TorusVertex L) (hc : Good A (v₀, e) f h c) (hne : c e ≠ v₀ e) :
      Good A (v₀, e) f h (c + u e) := by
    have e1 : v₀ ≠ c := fun h' ↦ hne (by rw [h'])
    have e2 : v₀ ≠ c + u f := fun h' ↦ hne (by rw [h']; simp [u_ne hef])
    have h1 : Add A (v₀, e) f e c := (hc c (Or.inl rfl)).swap.hop hfh.symm heh.symm hef.symm hf
      (Or.inl rfl) (Or.inl rfl) fun a ↦ by rw [bd_swap, bd_left hef]; simp [e1, e2]
    exact fun r hr ↦ h1.swap.hop hef heh hfh hf (Or.inr (Or.inl rfl)) hr
      fun a ↦ bd_third hef heh _ _ _
  have h0 : Good A (v₀, e) f h (v₀ + u e) := fun r hr ↦
    Add.of_perp hfh ⟨hef, heh, Or.inr hr⟩
  have h1 : Good A (v₀, e) f h (Function.update (v₀ + u e : CubicCells.TorusVertex L) e (r e)) := by
    refine walk e h0 (fun n hn hn' ↦ hstep _ hn' ?_) fun j hj ↦ by rw [Function.update_of_ne hj]
    intro h'
    have h2 : ((n + 1 : ℕ) : ZMod (L e)) = 0 := by
      have h3 : v₀ e + 1 + n = v₀ e := by simpa using h'
      push_cast
      linear_combination h3
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  exact hplane _ r h1 (by simp) r (Or.inl rfl)

end Horizontal

variable [∀ i, NeZero (L i)]

/-- **Every link allows every plaquette** whose boundary vanishes there, if the extents in two
directions `e`, `f` are at least `2`. -/
theorem add_of_clean (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
    (l : Link L) {μ ν : Fin 3} (hμν : μ ≠ ν) (r : CubicCells.TorusVertex L) (hcl : ∀ a : A,
        bd μ ν r a l = 0) :
    Add A l μ ν r := by
  -- the six ordered pairs of directions reduce to three
  suffices H : ((∀ a : A, bd e f r a l = 0) → Add A l e f r) ∧
      ((∀ a : A, bd e h r a l = 0) → Add A l e h r) ∧
      ((∀ a : A, bd f h r a l = 0) → Add A l f h r) by
    have hsw {μ ν : Fin 3} (h' : (∀ a : A, bd μ ν r a l = 0) → Add A l μ ν r)
        (hc : ∀ a : A, bd ν μ r a l = 0) : Add A l ν μ r :=
      (h' fun a ↦ by rw [bd_swap]; exact hc _).swap
    obtain ⟨H1, H2, H3⟩ := H
    rcases eq_or_eq hef heh hfh μ with rfl | rfl | rfl <;>
      rcases eq_or_eq hef heh hfh ν with rfl | rfl | rfl
    exacts [absurd rfl hμν, H1 hcl, H2 hcl, hsw H1 hcl, absurd rfl hμν, H3 hcl, hsw H2 hcl,
      hsw H3 hcl, absurd rfl hμν]
  have main {e f : Fin 3} (hef : e ≠ f) (heh : e ≠ h) (hfh : f ≠ h) (he : 2 ≤ L e) (hf : 2 ≤ L f)
      (v : CubicCells.TorusVertex L) : ((∀ a : A, bd e f r a (v, e) = 0) → Add A (v, e) e f r) ∧
      ((∀ a : A, bd e h r a (v, e) = 0) → Add A (v, e) e h r) := by
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · exact ((add_normal hef heh hfh he hf r).swap.hop hfh.symm heh.symm hef.symm hf (Or.inl rfl)
        (Or.inl rfl) fun a ↦ by rw [bd_swap]; exact hc _).swap
    · obtain ⟨r', hr', hcl'⟩ := exists_clean (A := A) (v₀ := v) hef he r
      have h1 : Add A (v, e) f e r' := (add_normal hef heh hfh he hf r).swap.hop hfh.symm heh.symm
        hef.symm hf (Or.inl rfl) hr'.swap fun a ↦ by rw [bd_swap]; exact hcl' _
      exact h1.hop hef.symm hfh heh he hr'.swap (Or.inl rfl) hc
  obtain ⟨v, d⟩ := l
  rcases eq_or_eq hef heh hfh d with rfl | rfl | rfl
  · exact ⟨(main hef heh hfh he hf v).1, (main hef heh hfh he hf v).2,
      fun _ ↦ add_normal hef heh hfh he hf r⟩
  · have := main hef.symm hfh heh hf he v
    refine ⟨fun hc ↦ (this.1 fun a ↦ ?_).swap, fun _ ↦ add_normal hef.symm hfh heh hf he r, this.2⟩
    rw [bd_swap]; exact hc _
  · have h1 := add_vertical (A := A) (v₀ := v) hef heh hfh he hf r
    exact ⟨fun _ ↦ h1, fun hc ↦ h1.swap.hop hef.symm hfh heh he (Or.inl rfl) (Or.inl rfl) hc,
      fun hc ↦ h1.hop hef heh hfh hf (Or.inl rfl) (Or.inl rfl) hc⟩

/-! ### Chains which differ by a boundary -/

variable (L) in
/-- At most one of the three extents is smaller than `2`. -/
def Wide : Prop := ∀ i j : Fin 3, i ≠ j → 2 ≤ L i ∨ 2 ≤ L j

omit [∀ i, NeZero (L i)] in
lemma Wide.exists_long (hL : Wide L) :
    ∃ e f h : Fin 3, e ≠ f ∧ e ≠ h ∧ f ≠ h ∧ 2 ≤ L e ∧ 2 ≤ L f := by
  rcases hL 0 1 (by decide) with h0 | h1
  · rcases hL 1 2 (by decide) with h1 | h2
    exacts [⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩,
      ⟨0, 2, 1, by decide, by decide, by decide, h0, h2⟩]
  · rcases hL 0 2 (by decide) with h0 | h2
    exacts [⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩,
      ⟨1, 2, 0, by decide, by decide, by decide, h1, h2⟩]

lemma exists_third : ∀ μ ν : Fin 3, ∃ k, k ≠ μ ∧ k ≠ ν := by decide

omit [Nontrivial A] [∀ i, NeZero (L i)] in
/-- A plaquette without common links, and a link where its boundary does not vanish. -/
lemma exists_disjoint (hL : Wide L) {μ ν : Fin 3} (hμν : μ ≠ ν) (r : CubicCells.TorusVertex L) :
    ∃ (r' : CubicCells.TorusVertex L) (l : Link L), (∀ (a b : A) l',
        bd μ ν r a l' = 0 ∨ bd μ ν r' b l' = 0) ∧
      ∀ a : A, a ≠ 0 → bd μ ν r' a l ≠ 0 := by
  have hdis : ∃ r' : CubicCells.TorusVertex L, ∀ (a b : A) l',
      bd μ ν r a l' = 0 ∨ bd μ ν r' b l' = 0 := by
    -- a coordinate which separates the links in the direction `μ`, and one for the direction `ν`
    have key (r' : CubicCells.TorusVertex L) (h1 : ∃ k, k ≠ ν ∧ r' k ≠ r k) (h2 : ∃ k,
        k ≠ μ ∧ r' k ≠ r k)
        (a b : A) (l' : Link L) : bd μ ν r a l' = 0 ∨ bd μ ν r' b l' = 0 := by
      obtain ⟨v, d⟩ := l'
      by_cases hd : d = μ
      · subst hd
        obtain ⟨k, hk, hk'⟩ := h1
        rw [bd_left hμν, bd_left hμν]
        by_cases hv : v k = r k
        · right
          have e1 : v ≠ r' := fun h' ↦ hk' (by rw [← h', hv])
          have e2 : v ≠ r' + u ν := fun h' ↦ hk' (by rw [← hv, h']; simp [u_ne hk])
          simp [e1, e2]
        · left
          have e1 : v ≠ r := fun h' ↦ hv (by rw [h'])
          have e2 : v ≠ r + u ν := fun h' ↦ hv (by rw [h']; simp [u_ne hk])
          simp [e1, e2]
      · by_cases hd' : d = ν
        · subst hd'
          obtain ⟨k, hk, hk'⟩ := h2
          rw [bd_right hμν, bd_right hμν]
          by_cases hv : v k = r k
          · right
            have e1 : v ≠ r' := fun h' ↦ hk' (by rw [← h', hv])
            have e2 : v ≠ r' + u μ := fun h' ↦ hk' (by rw [← hv, h']; simp [u_ne hk])
            simp [e1, e2]
          · left
            have e1 : v ≠ r := fun h' ↦ hv (by rw [h'])
            have e2 : v ≠ r + u μ := fun h' ↦ hv (by rw [h']; simp [u_ne hk])
            simp [e1, e2]
        · exact Or.inl (bd_third hd hd' _ _ _)
    by_cases h : 2 ≤ L μ ∧ 2 ≤ L ν
    · have : Fact (1 < L μ) := ⟨h.1⟩
      have : Fact (1 < L ν) := ⟨h.2⟩
      exact ⟨r + u μ + u ν, key _ ⟨μ, hμν, by simp [u_ne hμν]⟩ ⟨ν, hμν.symm, by
        simp [u_ne hμν.symm]⟩⟩
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ μ ∧ k ≠ ν := exists_third μ ν
      have hk : 2 ≤ L k := by
        by_contra hk
        exact h ⟨(hL μ k hk1.symm).resolve_right hk, (hL ν k hk2.symm).resolve_right hk⟩
      have : Fact (1 < L k) := ⟨hk⟩
      exact ⟨r + u k, key _ ⟨k, hk2, by simp⟩ ⟨k, hk1, by simp⟩⟩
  obtain ⟨r', hr'⟩ := hdis
  rcases hL μ ν hμν with h | h
  · refine ⟨r', (r', ν), hr', fun a ha ↦ ?_⟩
    rw [bd_right hμν]; simpa [(add_u_ne h r').symm] using ha
  · refine ⟨r', (r', μ), hr', fun a ha ↦ ?_⟩
    rw [bd_left hμν]; simpa [(add_u_ne h r').symm] using ha

/-- The boundary of a plaquette can be added to every nonzero chain, if the result is not zero. -/
lemma rel_add_bd (hL : Wide L) {σ : Link L → A} (hσ : σ ≠ 0) {μ ν : Fin 3} (hμν : μ ≠ ν)
    (r : CubicCells.TorusVertex L) (a : A) (hne : σ + bd μ ν r a ≠ 0) : Rel σ (σ + bd μ ν r a) := by
  obtain ⟨e, f, h, hef, heh, hfh, he, hf⟩ := hL.exists_long
  have hadd (l : Link L) {r : CubicCells.TorusVertex L} (hcl : ∀ a : A,
      bd μ ν r a l = 0) : Add A l μ ν r :=
    add_of_clean hef heh hfh he hf l hμν r hcl
  obtain ⟨r', l₃, hdis, hl₃⟩ := exists_disjoint (A := A) hL hμν r
  have hc₃ (a : A) : bd μ ν r a l₃ = 0 := by
    obtain ⟨b, hb⟩ := exists_ne (0 : A)
    exact (hdis a b l₃).resolve_right (hl₃ b hb)
  by_cases h3 : σ l₃ = 0
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hσ
    obtain ⟨l', hl'⟩ := Function.ne_iff.1 hne
    rw [Pi.zero_apply] at hl hl'
    by_cases hcl : ∀ a : A, bd μ ν r a l = 0
    · exact (hadd l hcl).2 σ a hl
    by_cases hcl' : ∀ a : A, bd μ ν r a l' = 0
    · refine (hadd l' hcl').2 σ a ?_
      rwa [Pi.add_apply, hcl', add_zero] at hl'
    push Not at hcl hcl'
    obtain ⟨a₁, ha₁⟩ := hcl
    obtain ⟨a₂, ha₂⟩ := hcl'
    obtain ⟨b, hb⟩ := exists_ne (0 : A)
    have h1 := (hadd l (r := r') fun b ↦ (hdis a₁ b l).resolve_left ha₁).2 σ b hl
    have h2 := (hadd l₃ (r := r) hc₃).2 (σ + bd μ ν r' b) a (by
      rw [Pi.add_apply, h3, zero_add]; exact hl₃ b hb)
    have h4 := (hadd l' (r := r') fun b ↦ (hdis a₂ b l').resolve_left ha₂).2 _ b hl'
    refine (h1.trans h2).trans ?_
    rw [add_right_comm]
    exact h4.symm
  · exact (hadd l₃ hc₃).2 σ a h3

variable (L A) in
/-- The sums of plaquette boundaries. -/
def boundaries : AddSubgroup (Link L → A) :=
  AddSubgroup.closure {b | ∃ μ ν r a, μ ≠ ν ∧ b = bd μ ν r a}

/-- **Two nonzero chains which differ by a boundary are connected by moves**, if at most one extent
of the lattice is smaller than `2`. -/
theorem rel_of_mem_boundaries (hL : Wide L) {σ τ : Link L → A} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (h : τ - σ ∈ boundaries L A) : Rel σ τ := by
  obtain ⟨l, hl, hsum⟩ : ∃ l : List (Link L → A),
      (∀ b ∈ l, ∃ μ ν r a, μ ≠ ν ∧ b = bd μ ν r a) ∧ l.sum = τ - σ := by
    refine AddSubgroup.closure_induction (p := fun x _ ↦ ∃ l : List (Link L → A),
      (∀ b ∈ l, ∃ μ ν r a, μ ≠ ν ∧ b = bd μ ν r a) ∧ l.sum = x) (fun x hx ↦ ⟨[x], by simpa using hx,
        by simp⟩) ⟨[], by simp, rfl⟩ ?_ ?_ h
    · rintro x y - - ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
      refine ⟨l ++ l', fun b hb ↦ ?_, by simp⟩
      rcases List.mem_append.1 hb with hb | hb
      exacts [hl b hb, hl' b hb]
    · rintro x - ⟨l, hl, rfl⟩
      refine ⟨l.map (-·), fun b hb ↦ ?_, by rw [List.sum_neg]⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      obtain ⟨μ, ν, r, a, h', rfl⟩ := hl c hc
      exact ⟨μ, ν, r, -a, h', (bd_neg _ _ _ _).symm⟩
  have key : ∀ (l : List (Link L → A)), (∀ b ∈ l, ∃ μ ν r a, μ ≠ ν ∧ b = bd μ ν r a) →
      ∀ σ : Link L → A, σ ≠ 0 → σ + l.sum ≠ 0 → Rel σ (σ + l.sum) := by
    intro l
    induction l with
    | nil => intro _ σ _ _; rw [List.sum_nil, add_zero]; exact Relation.EqvGen.refl _
    | cons b l ih =>
      intro hl σ hσ hne
      have ih' := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨μ, ν, r, a, hμν, rfl⟩ := hl b List.mem_cons_self
      rw [List.sum_cons, ← add_assoc] at hne ⊢
      by_cases h0 : σ + bd μ ν r a = 0
      · -- the first step leads to zero: a disjoint plaquette is used as a detour
        rw [h0, zero_add] at hne ⊢
        obtain ⟨r', l₃, hdis, hl₃⟩ := exists_disjoint (A := A) hL hμν r
        obtain ⟨c, hc⟩ := exists_ne (0 : A)
        have hc₃ (a : A) : bd μ ν r a l₃ = 0 := (hdis a c l₃).resolve_right (hl₃ c hc)
        have hσ₃ : σ l₃ = 0 := by
          have := congrFun h0 l₃; rwa [Pi.add_apply, hc₃, add_zero] at this
        set y := bd μ ν r' c with hy
        have hy₃ : y l₃ ≠ 0 := hl₃ c hc
        have hy0 : y ≠ 0 := fun h' ↦ hy₃ (by rw [h']; rfl)
        have hσy : σ + y ≠ 0 := fun h' ↦ hy₃ (by
          have := congrFun h' l₃; rwa [Pi.add_apply, hσ₃, zero_add] at this)
        have h1 : Rel σ (σ + y) := rel_add_bd hL hσ hμν r' c hσy
        have h2 : Rel (σ + y) y := by
          have e : σ + y + bd μ ν r a = y := by rw [add_right_comm, h0, zero_add]
          have := rel_add_bd hL hσy hμν r a (by rw [e]; exact hy0)
          rwa [e] at this
        by_cases hys : y + l.sum = 0
        · -- the end is `-y`
          have e : l.sum = -y := (neg_eq_of_add_eq_zero_right hys).symm
          rw [e]
          have e1 : σ + bd μ ν r' (-c) ≠ 0 := by
            rw [bd_neg, ← hy]
            exact fun h' ↦ hy₃ (by
              have := congrFun h' l₃
              rwa [Pi.add_apply, hσ₃, zero_add, Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at this)
          have h3 := rel_add_bd hL hσ hμν r' (-c) e1
          have e2 : σ + bd μ ν r' (-c) + bd μ ν r a = -y := by
            rw [add_right_comm, h0, zero_add, bd_neg]
          have h4 := rel_add_bd hL e1 hμν r a (by rw [e2]; exact neg_ne_zero.2 hy0)
          rw [e2] at h4
          exact h3.trans h4
        · have h3 := ih' y hy0 hys
          have h4 : Rel l.sum (y + l.sum) := by
            have := rel_add_bd hL hne hμν r' c (by rw [add_comm]; exact hys)
            rwa [add_comm] at this
          exact ((h1.trans h2).trans h3).trans h4.symm
      · exact (rel_add_bd hL hσ hμν r a h0).trans (ih' _ h0 hne)
  have := key l hl σ hσ (by rw [hsum, add_sub_cancel]; exact hτ)
  rwa [hsum, add_sub_cancel] at this

end LGT.WegnerDual
