/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.Connected
import Mathlib.Algebra.BigOperators.Fin

/-!
# The first homology of the periodic cubic lattice

Let `ℤ/L₀ × ℤ/L₁ × ℤ/L₂` be the periodic cubic lattice, with arbitrary extents, and `A` an abelian
group. A chain `σ` assigns an element of `A` to every link `(v, i)`, `v` a site and `i` a
direction. Its divergence at `v` is `∑_i (σ(v, i) - σ(v - e_i, i))`, and its winding in the
direction `i` is the flux `∑_{v_i = 0} σ(v, i)` through the plane `v_i = 0`.

A chain without divergence is a sum of plaquette boundaries if and only if its three windings
vanish (`mem_boundaries_of_winding_eq_zero`, `winding_of_mem_boundaries`).

For the nontrivial direction, adding sums of plaquettes moves the whole flux in the direction `i`
into one line. There it is constant because of the vanishing divergence, and it is the winding.
The sums of plaquettes are found by integration along lines (`primitive`).

## Main definitions

* `LGT.WegnerDual.winding`, `LGT.WegnerDual.cycles`: the windings, and the chains without
  divergence.
* `LGT.WegnerDual.lineSum`, `LGT.WegnerDual.primitive`, `LGT.WegnerDual.layer`: the tools of the
  proof.

## Main results

* `LGT.WegnerDual.mem_boundaries_of_winding_eq_zero`, `LGT.WegnerDual.winding_of_mem_boundaries`.
-/

open Finset

namespace LGT.WegnerDual

open CubicCells (TorusLink TorusVertex)

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {A : Type*} [AddCommGroup A]

/-- The divergence of a chain at `v` is `∑_i (σ(v, i) - σ(v - e_i, i))`. -/
lemma divergence_apply (σ : TorusLink L → A) (v : TorusVertex L) :
    (cubicTorus L).divergence σ v = ∑ i, (σ (v, i) - σ (v - u i, i)) := by
  rw [Lattice.divergence, sum_sub_distrib, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by simp
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single (v - u i)]
    · simp
    · intro w _ hw; exact ite_eq_right fun h ↦ hw (by rw [← h]; simp)
    · simp

/-- The winding of a chain in the direction `i`: its flux `∑_{v_i = 0} σ(v, i)` through the plane
`v_i = 0`. -/
def winding (i : Fin 3) (σ : TorusLink L → A) : A := ∑ v : TorusVertex L,
    if v i = 0 then σ (v, i) else 0

lemma winding_add (i : Fin 3) (σ τ : TorusLink L → A) :
    winding i (σ + τ) = winding i σ + winding i τ := by
  rw [winding, winding, winding, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ by split_ifs <;> simp

lemma divergence_add' (σ τ : TorusLink L → A) (v : TorusVertex L) : (cubicTorus L).divergence
    (σ + τ) v =
    (cubicTorus L).divergence σ v + (cubicTorus L).divergence τ v := by
  simp only [divergence_apply, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by abel

variable (L A) in
/-- The group of the chains without divergence. -/
def cycles : AddSubgroup (TorusLink L → A) where
  carrier := {σ | ∀ v, (cubicTorus L).divergence σ v = 0}
  add_mem' h h' v := by rw [divergence_add', h, h', add_zero]
  zero_mem' v := by simp
  neg_mem' {σ} h v := by
    have := divergence_add' σ (-σ) v
    rw [h v, zero_add, add_neg_cancel] at this
    rw [← this]; simp

lemma sum_mem_cycles {b : TorusLink L → A} (h : ∀ v, ∑ i, (b (v, i) - b (v - u i, i)) = 0) :
    b ∈ cycles L A := fun v ↦ by rw [divergence_apply, h]

/-- The boundary of a plaquette has no divergence. -/
lemma bd_mem_cycles {μ ν : Fin 3} (hμν : μ ≠ ν) (r : TorusVertex L) (a : A) :
    bd μ ν r a ∈ cycles L A := by
  refine sum_mem_cycles fun v ↦ ?_
  obtain ⟨k, hk1, hk2⟩ := exists_third μ ν
  have huniv : (univ : Finset (Fin 3)) = {μ, ν, k} := by
    symm; rw [← Finset.card_eq_iff_eq_univ, card_eq_three.2 ⟨μ, ν, k, hμν, hk1.symm, hk2.symm, rfl⟩]
    rfl
  rw [huniv, sum_insert (by simp [hμν, hk1.symm]), sum_insert (by simp [hk2.symm]), sum_singleton,
    bd_third hk1 hk2, bd_third hk1 hk2, bd_left hμν, bd_left hμν, bd_right hμν, bd_right hμν]
  have e1 : (v - u μ = r) ↔ v = r + u μ := sub_eq_iff_eq_add
  have e2 : (v - u μ = r + u ν) ↔ v = r + u μ + u ν := by rw [sub_eq_iff_eq_add, add_right_comm]
  have e3 : (v - u ν = r + u μ) ↔ v = r + u μ + u ν := sub_eq_iff_eq_add
  have e4 : (v - u ν = r) ↔ v = r + u ν := sub_eq_iff_eq_add
  simp only [e1, e2, e3, e4]
  abel

/-- The boundary of a plaquette has no winding. -/
lemma winding_bd {μ ν : Fin 3} (hμν : μ ≠ ν) (r : TorusVertex L) (a : A) (i : Fin 3) :
    winding i (bd μ ν r a) = 0 := by
  have key (P : TorusVertex L → Prop) [DecidablePred P] (x y : TorusVertex L)
      (h : P x ↔ P y) :
      ∑ v, (if P v then (if v = x then a else 0) - (if v = y then a else 0) else 0) = 0 := by
    have : ∀ v, (if P v then (if v = x then a else 0) - (if v = y then a else 0) else 0) =
        (if v = x then (if P x then a else 0) else 0) -
          (if v = y then (if P y then a else 0) else 0) := by
      intro v
      by_cases h1 : v = x <;> by_cases h2 : v = y
      · subst h1; subst h2; split_ifs <;> simp
      · subst h1; simp [h2]
      · subst h2; simp [h1]; split_ifs <;> simp
      · simp [h1, h2]
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, h, sub_self]
  rw [winding]
  by_cases h1 : i = μ
  · subst h1
    simp only [bd_left hμν]
    exact key (fun v ↦ v i = 0) _ _ (by simp [u_ne hμν])
  by_cases h2 : i = ν
  · subst h2
    simp only [bd_right hμν]
    exact key (fun v ↦ v i = 0) _ _ (by simp [u_ne h1])
  · exact sum_eq_zero fun v _ ↦ by rw [bd_third h1 h2]; simp

/-- A sum of plaquette boundaries has no winding. -/
lemma winding_of_mem_boundaries {σ : TorusLink L → A} (h : σ ∈ boundaries L A) (i : Fin 3) :
    winding i σ = 0 := by
  have h0 : winding i (0 : TorusLink L → A) = 0 := by simp [winding]
  induction h using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨μ, ν, r, a, h, rfl⟩ := hx; exact winding_bd h r a i
  | zero => exact h0
  | add x y _ _ hx hy => rw [winding_add, hx, hy, add_zero]
  | neg x _ hx =>
    have := winding_add i x (-x)
    rw [add_neg_cancel, h0, hx, zero_add] at this
    exact this.symm

/-- A sum of plaquette boundaries has no divergence. -/
lemma boundaries_le_cycles : boundaries L A ≤ cycles L A := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨μ, ν, r, a, h, rfl⟩
  exact bd_mem_cycles h r a

/-! ### Integration along a line -/

/-- On a cycle, the partial sums from `0` integrate a function up to its total sum at `0`. -/
lemma cyclic_primitive {n : ℕ} [NeZero n] (g : ZMod n → A) (x : ZMod n) :
    ∑ k ∈ range (x.val + 1), g k - ∑ k ∈ range ((x - 1).val + 1), g k =
      g x - if x = 0 then ∑ t, g t else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred (NeZero.ne n)).symm⟩
  by_cases h0 : x = 0
  · subst h0
    have h1 : ∑ t, g t = ∑ k ∈ range (m + 1), g k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (k : ZMod (m + 1)))]
      exact sum_congr rfl fun t _ ↦ congrArg g (ZMod.natCast_zmod_val (n := m + 1) t).symm
    have h2 : ((0 : ZMod (m + 1)) - 1).val = m := by rw [zero_sub, ZMod.val_neg_one]
    rw [h2, ite_eq_left rfl, h1]; simp
  · have h1 : x.val ≠ 0 := fun h ↦ h0 ((ZMod.val_eq_zero x).1 h)
    have hx := ZMod.val_lt x
    have h2 : (x - 1).val + 1 = x.val := by
      have h3 : x - 1 = ((x.val - 1 : ℕ) : ZMod (m + 1)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h3, ZMod.val_natCast_of_lt (by omega)]; omega
    rw [h2, sum_range_succ, ZMod.natCast_zmod_val, ite_eq_right h0]
    abel

/-- The sum of `f` along the line through `v` in the direction `i`. -/
def lineSum (i : Fin 3) (f : TorusVertex L → A) (v : TorusVertex L) : A :=
    ∑ t, f (Function.update v i t)

/-- The sum of `f` along the line in the direction `i` from the coordinate `0` to `v`. -/
def primitive (i : Fin 3) (f : TorusVertex L → A) (v : TorusVertex L) : A :=
  ∑ n ∈ range ((v i).val + 1), f (Function.update v i (n : ZMod (L i)))

omit [∀ i, NeZero (L i)] in
lemma update_sub_u (i : Fin 3) (v : TorusVertex L) (t : ZMod (L i)) :
    Function.update (v - u i) i t = Function.update v i t := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj, u_ne hj]

/-- If `F` is the partial sum `primitive i f` of `f` along the direction `i`, then
`F(v) - F(v - e_i)` is `f(v)`, minus the sum of `f` over the whole line if `v_i = 0`. -/
lemma primitive_sub (i : Fin 3) (f : TorusVertex L → A) (v : TorusVertex L) :
    primitive i f v - primitive i f (v - u i) =
      f v - if v i = 0 then lineSum i f v else 0 := by
  have h := cyclic_primitive (fun t ↦ f (Function.update v i t)) (v i)
  rw [Function.update_eq_self] at h
  rw [← lineSum] at h
  rw [← h, primitive, primitive]
  simp only [update_sub_u]
  congr 1
  simp

omit [∀ i, NeZero (L i)] in
/-- If `f` does not depend on the coordinate `j ≠ i`, then neither does `primitive i f`. -/
lemma primitive_invariant {i j : Fin 3} (hij : i ≠ j) {f : TorusVertex L → A}
    (hf : ∀ v, f v = f (Function.update v j 0)) (v : TorusVertex L) :
    primitive i f (v - u j) = primitive i f v := by
  rw [primitive, primitive]
  have h1 : (v - u j : TorusVertex L) i = v i := by simp [u_ne hij]
  rw [h1]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [hf, hf (Function.update v i _), Function.update_comm hij, update_sub_u,
    Function.update_comm hij]

omit [∀ i, NeZero (L i)] in
/-- If `f` vanishes for `v_j ≠ 0`, `j ≠ i`, then so does `primitive i f`. -/
lemma primitive_support {i j : Fin 3} (hij : i ≠ j) {f : TorusVertex L → A}
    (hf : ∀ v, v j ≠ 0 → f v = 0) {v : TorusVertex L} (hv : v j ≠ 0) : primitive i f v
        = 0 :=
  sum_eq_zero fun n _ ↦ hf _ (by rwa [Function.update_of_ne hij.symm])

/-- If `f` vanishes for `v_j ≠ 0`, `j ≠ i`, then so do its sums along the lines in the direction
`i`. -/
lemma lineSum_support {i j : Fin 3} (hij : i ≠ j) {f : TorusVertex L → A}
    (hf : ∀ v, v j ≠ 0 → f v = 0) {v : TorusVertex L} (hv : v j ≠ 0) : lineSum i f v
        = 0 :=
  sum_eq_zero fun t _ ↦ hf _ (by rwa [Function.update_of_ne hij.symm])

omit [AddCommGroup A] in
/-- If `g(v) = g(v - e_i)` for all `v` with `v_i ≠ 0`, then `g` does not depend on the coordinate
`i`. -/
lemma invariant_of_step {i : Fin 3} {g : TorusVertex L → A} (h : ∀ v,
    v i ≠ 0 → g v = g (v - u i))
    (v : TorusVertex L) : g v = g (Function.update v i 0) := by
  refine walk (P := fun w ↦ g w = g (Function.update v i 0)) i (c := Function.update v i 0) rfl
    (fun n hn hP ↦ ?_) fun j hj ↦ by rw [Function.update_of_ne hj]
  rw [h _ ?_, add_sub_cancel_right]
  · exact hP
  · have e : (Function.update v i 0 + n • u i + u i : TorusVertex L) i = ((n
      + 1 : ℕ) : ZMod (L i)) := by
      simp
    rw [e, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h' ↦ absurd (Nat.le_of_dvd (by omega) h') (by omega)

/-- The sum `∑_r q(r) ∂p(r)` over the plaquettes `p(r)` at all sites `r` in the directions `μ`, `ν`.
-/
def layer (μ ν : Fin 3) (q : TorusVertex L → A) : TorusLink L → A := ∑ r, bd μ ν r (q r)

lemma layer_mem {μ ν : Fin 3} (hμν : μ ≠ ν) (q : TorusVertex L
    → A) : layer μ ν q ∈ boundaries L A :=
  sum_mem fun r _ ↦ AddSubgroup.subset_closure ⟨μ, ν, r, q r, hμν, rfl⟩

/-- The sum of the plaquettes in the directions `μ, ν` has the value `q(v) - q(v - e_ν)` on the link
`(v, μ)`. -/
lemma layer_left {μ ν : Fin 3} (hμν : μ ≠ ν) (q : TorusVertex L
    → A) (v : TorusVertex L) :
    layer μ ν q (v, μ) = q v - q (v - u ν) := by
  rw [layer, Finset.sum_apply]
  simp only [bd_left hμν, sum_sub_distrib, ← sub_eq_iff_eq_add]
  simp

/-- The sum of the plaquettes in the directions `μ, ν` has the value `q(v - e_μ) - q(v)` on the link
`(v, ν)`. -/
lemma layer_right {μ ν : Fin 3} (hμν : μ ≠ ν) (q : TorusVertex L
    → A) (v : TorusVertex L) :
    layer μ ν q (v, ν) = q (v - u μ) - q v := by
  rw [layer, Finset.sum_apply]
  simp only [bd_right hμν, sum_sub_distrib, ← sub_eq_iff_eq_add]
  simp

/-- The sum of the plaquettes in the directions `μ, ν` vanishes on the links in the third direction.
-/
lemma layer_third {μ ν k : Fin 3} (h1 : k ≠ μ) (h2 : k ≠ ν) (q : TorusVertex L
    → A) (v : TorusVertex L) :
    layer μ ν q (v, k) = 0 := by
  rw [layer, Finset.sum_apply]
  exact sum_eq_zero fun r _ ↦ bd_third h1 h2 _ _ _

/-- If the flux of `σ` in the direction `i` is constant along `i` and vanishes off the axis
`v_j = v_k = 0`, and the winding in the direction `i` is zero, then `σ(v, i) = 0` for all `v`. -/
lemma eq_zero_of_axis {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {σ : TorusLink L → A}
    (hinv : ∀ v, σ (v, i) = σ (Function.update v i 0, i))
    (hsupp : ∀ v, v j ≠ 0 ∨ v k ≠ 0 → σ (v, i) = 0) (hw : winding i σ
        = 0) (v : TorusVertex L) :
    σ (v, i) = 0 := by
  have h0 : σ (0, i) = 0 := by
    rw [← hw, winding, sum_eq_single 0]
    · simp
    · intro w _ hw0
      split_ifs with hi
      · refine hsupp w ?_
        by_contra! h
        refine hw0 (funext fun l ↦ ?_)
        rcases eq_or_eq hij hik hjk l with rfl | rfl | rfl
        exacts [hi, h.1, h.2]
      · rfl
    · simp
  by_cases h : v j ≠ 0 ∨ v k ≠ 0
  · exact hsupp v h
  · push Not at h
    rw [hinv, ← h0]
    congr 2
    funext l
    rcases eq_or_eq hij hik hjk l with rfl | rfl | rfl
    · simp
    · rw [Function.update_of_ne hij.symm, h.1]; rfl
    · rw [Function.update_of_ne hik.symm, h.2]; rfl

/-- **The first homology**: a chain without divergence and without winding is a sum of plaquette
boundaries. -/
theorem mem_boundaries_of_winding_eq_zero {σ : TorusLink L → A} (hσ : σ ∈ cycles L A)
    (hw : ∀ i, winding i σ = 0) : σ ∈ boundaries L A := by
  -- it is enough to treat `σ + b` for a boundary `b`
  have red {σ b : TorusLink L → A} (hb : b ∈ boundaries L A)
      (h : σ + b ∈ cycles L A → (∀ i, winding i (σ + b) = 0) → σ + b ∈ boundaries L A)
      (hσ : σ ∈ cycles L A) (hw : ∀ i, winding i σ = 0) : σ ∈ boundaries L A :=
    (AddSubgroup.add_mem_cancel_right _ hb).1 (h (add_mem hσ (boundaries_le_cycles hb)) fun i ↦ by
      rw [winding_add, hw, winding_of_mem_boundaries hb, add_zero])
  have hdiv {σ : TorusLink L → A} (hσ : σ ∈ cycles L A) (v : TorusVertex L) :
      (σ (v, 0) - σ (v - u 0, 0)) + (σ (v, 1) - σ (v - u 1, 1)) +
        (σ (v, 2) - σ (v - u 2, 2)) = 0 := by
    have := hσ v; rwa [divergence_apply, Fin.sum_univ_three] at this
  -- last step: flux along the direction `0` only
  have s6 (σ : TorusLink L → A) (h0 : ∀ v, v 1 ≠ 0 ∨ v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, σ (v, 1) = 0)
      (h2 : ∀ v, σ (v, 2) = 0) (hσ : σ ∈ cycles L A) (hw : ∀ i, winding i σ = 0) :
      σ ∈ boundaries L A := by
    have h3 := eq_zero_of_axis (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      (invariant_of_step (g := fun v ↦ σ (v, 0)) fun v _ ↦ by
        have := hdiv hσ v; rw [h1, h1, h2, h2] at this; simpa [sub_eq_zero] using this) h0 (hw 0)
    have : σ = 0 := by
      funext ⟨v, i⟩; fin_cases i
      exacts [h3 v, h1 v, h2 v]
    rw [this]; exact zero_mem _
  -- the flux in the direction `1` is moved to `v 0 = 0`
  have s5 (σ : TorusLink L → A) (h0 : ∀ v, v 1 ≠ 0 ∨ v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, v 2 ≠ 0 → σ (v, 1) = 0) (h2 : ∀ v, σ (v, 2) = 0) (hσ : σ ∈ cycles L A)
      (hw : ∀ i, winding i σ = 0) : σ ∈ boundaries L A := by
    have hinv {σ : TorusLink L → A} (h0 : ∀ v, v 1 ≠ 0 ∨ v 2 ≠ 0 → σ (v, 0) = 0)
        (h2 : ∀ v, σ (v, 2) = 0) (hσ : σ ∈ cycles L A) (v : TorusVertex L) :
        σ (v, 1) = σ (Function.update v 1 0, 1) :=
      invariant_of_step (g := fun v ↦ σ (v, 1)) (fun v hv ↦ by
        have := hdiv hσ v
        rw [h0 v (Or.inl hv), h0 (v - u 0) (Or.inl (by simpa [u_ne] using hv)), h2, h2] at this
        simpa [sub_eq_zero] using this) v
    set q := primitive 0 fun v ↦ σ (v, 1) with hq
    have hqinv (v : TorusVertex L) : q (v - u 1) = q v :=
      primitive_invariant (by decide) (hinv h0 h2 hσ) v
    have e0 (v : TorusVertex L) : (σ + layer 0 1 q) (v, 0) = σ (v, 0) := by
      rw [Pi.add_apply, layer_left (by decide), hqinv, sub_self, add_zero]
    have e1 (v : TorusVertex L) : (σ + layer 0 1 q) (v, 1) =
        if v 0 = 0 then lineSum 0 (fun v ↦ σ (v, 1)) v else 0 := by
      rw [Pi.add_apply, layer_right (μ := 0) (by decide), ← neg_sub (q v), hq, primitive_sub]; abel
    have e2 (v : TorusVertex L) : (σ + layer 0 1 q) (v, 2) = 0 := by
      rw [Pi.add_apply, layer_third (by decide) (by decide), h2, add_zero]
    refine red (layer_mem (μ := 0) (ν := 1) (by decide) q) (fun hσ' hw' ↦ ?_) hσ hw
    have h0' (v : TorusVertex L) (hv : v 1 ≠ 0 ∨ v 2 ≠ 0) : (σ + layer 0 1 q) (v,
        0) = 0 := by
      rw [e0, h0 v hv]
    refine s6 _ h0' ?_ e2 hσ' hw'
    refine eq_zero_of_axis (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      (hinv h0' e2 hσ') (fun v hv ↦ ?_) (hw' 1)
    rw [e1]
    rcases hv with hv | hv
    · rw [ite_eq_right hv]
    · rw [lineSum_support (by decide) h1 hv, ite_self]
  -- the flux in the direction `0` is moved to `v 1 = 0`
  have s4 (σ : TorusLink L → A) (h0 : ∀ v, v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, v 2 ≠ 0 → σ (v, 1) = 0)
      (h2 : ∀ v, σ (v, 2) = 0) (hσ : σ ∈ cycles L A) (hw : ∀ i, winding i σ = 0) :
      σ ∈ boundaries L A := by
    set q := primitive 1 fun v ↦ -σ (v, 0) with hq
    have hq0 {v : TorusVertex L} (hv : v 2 ≠ 0) : q v = 0 :=
      primitive_support (by decide) (fun v hv ↦ by rw [h0 v hv, neg_zero]) hv
    refine red (layer_mem (μ := 0) (ν := 1) (by decide) q) (s5 _ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
      fun v ↦ ?_) hσ hw
    · rw [Pi.add_apply, layer_left (by decide), hq, primitive_sub, add_sub, add_neg_cancel,
        zero_sub, neg_eq_zero]
      rcases hv with hv | hv
      · rw [ite_eq_right hv]
      · rw [lineSum_support (by decide) (fun v hv ↦ by rw [h0 v hv, neg_zero]) hv, ite_self]
    · rw [Pi.add_apply, layer_right (by decide), hq0 hv, hq0 (by simpa [u_ne] using hv), h1 v hv]
      simp
    · rw [Pi.add_apply, layer_third (by decide) (by decide), h2, add_zero]
  -- with the fluxes `0` and `1` in the plane `v 2 = 0`, the flux `2` is constant along `2`
  have hinv {σ : TorusLink L → A} (h0 : ∀ v, v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, v 2 ≠ 0 → σ (v, 1) = 0)
      (hσ : σ ∈ cycles L A) (v : TorusVertex L) : σ (v, 2) = σ (Function.update v 2 0,
          2) :=
    invariant_of_step (g := fun v ↦ σ (v, 2)) (fun v hv ↦ by
      have := hdiv hσ v
      rw [h0 v hv, h0 (v - u 0) (by simpa [u_ne] using hv), h1 v hv,
        h1 (v - u 1) (by simpa [u_ne] using hv)] at this
      simpa [sub_eq_zero] using this) v
  -- it is moved to `v 1 = 0`
  have s3 (σ : TorusLink L → A) (h0 : ∀ v, v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, v 2 ≠ 0 → σ (v, 1) = 0)
      (h2 : ∀ v, v 0 ≠ 0 → σ (v, 2) = 0) (hσ : σ ∈ cycles L A) (hw : ∀ i, winding i σ = 0) :
      σ ∈ boundaries L A := by
    set q := primitive 1 fun v ↦ σ (v, 2) with hq
    have hqinv (v : TorusVertex L) : q (v - u 2) = q v :=
      primitive_invariant (by decide) (hinv h0 h1 hσ) v
    have e0 (v : TorusVertex L) : (σ + layer 1 2 q) (v, 0) = σ (v, 0) := by
      rw [Pi.add_apply, layer_third (by decide) (by decide), add_zero]
    have e1 (v : TorusVertex L) : (σ + layer 1 2 q) (v, 1) = σ (v, 1) := by
      rw [Pi.add_apply, layer_left (by decide), hqinv, sub_self, add_zero]
    have h0' (v : TorusVertex L) (hv : v 2 ≠ 0) : (σ + layer 1 2 q) (v, 0) = 0 := by
        rw [e0, h0 v hv]
    have h1' (v : TorusVertex L) (hv : v 2 ≠ 0) : (σ + layer 1 2 q) (v, 1) = 0 := by
        rw [e1, h1 v hv]
    refine red (layer_mem (μ := 1) (ν := 2) (by decide) q)
      (fun hσ' hw' ↦ s4 _ h0' h1' ?_ hσ' hw') hσ hw
    refine eq_zero_of_axis (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
      (hinv h0' h1' hσ') (fun v hv ↦ ?_) (hw' 2)
    rw [Pi.add_apply, layer_right (by decide), ← neg_sub (q v), hq, primitive_sub]
    rcases hv with hv | hv
    · rw [lineSum_support (by decide) h2 hv, ite_self]; abel
    · rw [ite_eq_right hv]; abel
  -- it is moved to `v 0 = 0`
  have s2 (σ : TorusLink L → A) (h0 : ∀ v, v 2 ≠ 0 → σ (v, 0) = 0)
      (h1 : ∀ v, v 2 ≠ 0 → σ (v, 1) = 0)
      (hσ : σ ∈ cycles L A) (hw : ∀ i, winding i σ = 0) : σ ∈ boundaries L A := by
    set q := primitive 0 fun v ↦ σ (v, 2) with hq
    have hqinv (v : TorusVertex L) : q (v - u 2) = q v :=
      primitive_invariant (by decide) (hinv h0 h1 hσ) v
    refine red (layer_mem (μ := 0) (ν := 2) (by decide) q) (s3 _ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
      fun v hv ↦ ?_) hσ hw
    · rw [Pi.add_apply, layer_left (by decide), hqinv, sub_self, add_zero, h0 v hv]
    · rw [Pi.add_apply, layer_third (by decide) (by decide), add_zero, h1 v hv]
    · rw [Pi.add_apply, layer_right (by decide), ← neg_sub (q v), hq, primitive_sub,
        ite_eq_right hv]
      abel
  -- the fluxes `0` and `1` are moved to the plane `v 2 = 0`
  have s1 (σ : TorusLink L → A) (h0 : ∀ v, v 2 ≠ 0 → σ (v, 0) = 0) (hσ : σ ∈ cycles L A)
      (hw : ∀ i, winding i σ = 0) : σ ∈ boundaries L A := by
    refine red (layer_mem (μ := 1) (ν := 2) (by decide) (primitive 2 fun v ↦ -σ (v, 1)))
      (s2 _ (fun v hv ↦ ?_) fun v hv ↦ ?_) hσ hw
    · rw [Pi.add_apply, layer_third (by decide) (by decide), add_zero, h0 v hv]
    · rw [Pi.add_apply, layer_left (by decide), primitive_sub, ite_eq_right hv]; abel
  refine red (layer_mem (μ := 0) (ν := 2) (by decide) (primitive 2 fun v ↦ -σ (v, 0)))
    (s1 _ fun v hv ↦ ?_) hσ hw
  rw [Pi.add_apply, layer_left (by decide), primitive_sub, ite_eq_right hv]; abel

end LGT.WegnerDual
