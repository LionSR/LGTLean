/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SignForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Cover

/-!
# Local signs for fermions coupled to a gauge field with a parity

In a lattice gauge theory in which the link variable changes the parity of a label `a_e` of the
link, such as `a_e = 2 j_e` for `SU(2)`, the configurations have the parities of the numbers `n_v`
of fermions of the vertices and of the labels `a_e`. A fermion hops across the link `e` with the
sign `Π_{u < src e} (-1)^{n_u} Π_{u < dst e} (-1)^{n'_u}` of the Jordan–Wigner strings, `n'` and `n`
the occupations before and after the hop (`LGT.Lattice.stringSign`). This module multiplies the
configurations by signs `θ(n, a)` after which the sign of a hop depends only on the occupations of
the two ends of `e` and on the labels of a few links near `e`, and the sign of a plaquette term only
on the labels of the links near the plaquette (`LGT.Lattice.IsLocalSign`).

* If the ends of every link are consecutive in the order of the vertices, as on an open chain, this
  holds without signs, `θ = 1` (`LGT.Lattice.isLocalSign_one`).
* On an arbitrary finite graph it holds with
  `θ(n, a) = (-1)^{q(a) + Σ_u n_u Σ_{w < u} (n_w - (div a)_w)}`, `q` the quadratic form
  `LGT.Lattice.signForm` (`LGT.Lattice.isLocalSign_paritySign`). The parity of `n_w - (div a)_w` is
  that of the static charge, which is conserved, so that the second sign absorbs the difference
  between `n` and `div a` in the strings. No restriction on the static charges is needed.

That the fermions of a lattice gauge theory whose group contains `-1` can be eliminated by a unitary
transformation that leaves local interactions, with signs that depend on the electric fluxes near a
link, is due to Zohar and Cirac, arXiv:1805.05347. The signs of this module, and the proof on an
arbitrary finite graph, are the library's own; they generalize those of
`LGTLean/Models/FluxMatter/FluxSigns.lean` from fluxes to parities.

## Main definitions

* `LGT.Lattice.IsHop`, `LGT.Lattice.IsLoopChange` — the changes of the parities by the terms of the
  Hamiltonian.
* `LGT.Lattice.IsLocalSign` — signs of the configurations that make the signs of the terms local.
* `LGT.Lattice.paritySign` — the signs for an arbitrary graph.

## Main results

* `LGT.Lattice.isLocalSign_one`, `LGT.Lattice.isLocalSign_paritySign`.
-/

open Finset

noncomputable section

namespace LGT

namespace Lattice

variable {V E P : Type*} (Λ : Lattice V E) [LinearOrder V] [Fintype V]

/-- **The change of the parities by a hop** from `dst e` to `src e`: the occupations of the two ends
of `e` and the label of `e` change their parities, those of the other vertices do not, and the
labels of the other links do not change. -/
structure IsHop [DecidableEq E] (e : E) (n n' : V → ℤ) (a a' : E → ℤ) : Prop where
  even_sub : ∀ u, Even (n u - n' u -
    ((if Λ.src e = u then 1 else 0) - if Λ.dst e = u then 1 else 0))
  odd_sub : Odd (a e - a' e)
  eq_of_ne : ∀ f ≠ e, a f = a' f

/-- **The change of the labels by a plaquette term**, on the links in `C`: the parity of the
divergence does not change. -/
structure IsLoopChange [Fintype E] (C : Finset E) (a a' : E → ℤ) : Prop where
  eq_of_notMem : ∀ f ∉ C, a f = a' f
  even_sub : ∀ u, Even (Λ.divergence a u - Λ.divergence a' u)

/-- The sign of the Jordan–Wigner strings of a hop. -/
def stringSign (e : E) (n n' : V → ℤ) : ℂ :=
  (-1) ^ ((∑ u with u < Λ.src e, n u) + ∑ u with u < Λ.dst e, n' u)

/-- **Signs of the configurations that make the signs of the terms local**: with the signs `θ`, the
sign of a hop across `e` depends only on the occupations of the ends of `e` and the labels of the
links in `N_e`, and that of a term of the loop `C_p` only on the labels of the links in `N_p`. -/
structure IsLocalSign [Fintype E] [DecidableEq E] (C : P → Finset E)
    (θ : (V → ℤ) → (E → ℤ) → ℂ) (N : P ⊕ E → Finset E) : Prop where
  norm_eq_one : ∀ n a, ‖θ n a‖ = 1
  hop : ∀ e n n' a a' m m' c c', Λ.IsHop e n n' a a' → Λ.IsHop e m m' c c' →
    n (Λ.src e) = m (Λ.src e) → n' (Λ.src e) = m' (Λ.src e) → n (Λ.dst e) = m (Λ.dst e) →
      n' (Λ.dst e) = m' (Λ.dst e) → (∀ f ∈ N (.inr e), a f = c f ∧ a' f = c' f) →
        θ n a * Λ.stringSign e n n' * star (θ n' a') = θ m c * Λ.stringSign e m m' * star (θ m' c')
  loop : ∀ p n m a a' c c', Λ.IsLoopChange (C p) a a' → Λ.IsLoopChange (C p) c c' →
    (∀ f ∈ N (.inl p), a f = c f ∧ a' f = c' f) → θ n a * star (θ n a') = θ m c * star (θ m c')

variable {Λ}

/-- Powers of `-1` depend on the parity of the exponent. -/
private theorem neg_one_zpow_congr {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]

private theorem star_neg_one_zpow (a : ℤ) : star ((-1 : ℂ) ^ a) = (-1) ^ a := by
  rw [star_zpow₀, star_neg, star_one]

private theorem even_sum_sub {ι : Type*} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ i ∈ s, Even (f i - g i)) : Even (∑ i ∈ s, f i - ∑ i ∈ s, g i) := by
  rw [← sum_sub_distrib]
  exact even_sum _ h

namespace IsHop

variable [DecidableEq E] {e : E} {n n' : V → ℤ} {a a' : E → ℤ}

omit [Fintype V] in
theorem eq_add_single (h : Λ.IsHop e n n' a a') :
    a = a' + Pi.single e (a e - a' e) := by
  funext f
  by_cases hf : f = e
  · subst hf
    simp
  · simp [hf, h.eq_of_ne f hf]

/-- The change of a string that ends at `y`. -/
theorem even_sum_lt (h : Λ.IsHop e n n' a a') (y : V) :
    Even (∑ u with u < y, n u - ((∑ u with u < y, n' u) +
      ((if Λ.src e < y then 1 else 0) - if Λ.dst e < y then 1 else 0))) := by
  have h1 : ((if Λ.src e < y then 1 else 0) - if Λ.dst e < y then 1 else 0 : ℤ) =
      ∑ u with u < y, ((if Λ.src e = u then 1 else 0) - if Λ.dst e = u then 1 else 0) := by
    simp [sum_sub_distrib]
  rw [h1, ← sum_add_distrib]
  refine even_sum_sub fun u _ ↦ ?_
  rw [← sub_sub]
  exact h.even_sub u

end IsHop

/-! ### Consecutive vertices -/

/-- **On a lattice whose links connect consecutive vertices the signs of the hops are local**, for
instance on an open chain. -/
theorem isLocalSign_one [Fintype E] [DecidableEq E]
    (hΛ : ∀ e, Λ.src e ⋖ Λ.dst e ∨ Λ.dst e ⋖ Λ.src e) (C : P → Finset E) :
    Λ.IsLocalSign C (fun _ _ ↦ 1) fun _ ↦ ∅ where
  norm_eq_one _ _ := norm_one
  loop _ _ _ _ _ _ _ _ _ _ := rfl
  hop e n n' a a' m m' c c' h1 h2 hs hs' hd hd' _ := by
    rw [one_mul, one_mul, star_one, mul_one, mul_one]
    have hf : ∀ {x y : V}, x ⋖ y → ∀ k : V → ℤ, ∑ u with u < y, k u =
        (∑ u with u < x, k u) + k x := fun {x y} hxy k ↦ by
      have h3 : univ.filter (· < y) = insert x (univ.filter (· < x)) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        rw [hxy.lt_iff_le_left, le_iff_lt_or_eq, or_comm]
      rw [h3, sum_insert (by simp), add_comm]
    rcases hΛ e with h | h
    · have key : ∀ {k k' : V → ℤ} {l l' : E → ℤ}, Λ.IsHop e k k' l l' →
          Λ.stringSign e k k' = (-1) ^ k' (Λ.src e) := fun {k k' l l'} hk ↦ by
        obtain ⟨z, hz⟩ := hk.even_sum_lt (Λ.src e)
        rw [ite_eq_right (lt_irrefl _), ite_eq_right h.lt.not_gt] at hz
        refine neg_one_zpow_congr ⟨z + ∑ u with u < Λ.src e, k' u, ?_⟩
        rw [hf h]
        linarith
      rw [key h1, key h2, hs']
    · have key : ∀ {k k' : V → ℤ} {l l' : E → ℤ}, Λ.IsHop e k k' l l' →
          Λ.stringSign e k k' = (-1) ^ k (Λ.dst e) := fun {k k' l l'} hk ↦ by
        obtain ⟨z, hz⟩ := hk.even_sum_lt (Λ.dst e)
        rw [ite_eq_right (lt_irrefl _), ite_eq_right h.lt.not_gt] at hz
        refine neg_one_zpow_congr ⟨z + ∑ u with u < Λ.dst e, k' u, ?_⟩
        rw [hf h]
        linarith
      rw [key h1, key h2, hd]

/-! ### Arbitrary graphs -/

variable (Λ) in
/-- **The signs for an arbitrary graph**, `(-1)^{q(a) + Σ_u n_u Σ_{w < u} (n_w - (div a)_w)}`. -/
def paritySign [Fintype E] [DecidableEq E] (r : E → ℕ) (n : V → ℤ) (a : E → ℤ) : ℂ :=
  (-1) ^ (Λ.signForm r a + ∑ u, n u * ∑ w with w < u, (n w - Λ.divergence a w))

variable (Λ) in
/-- The links that have a vertex in common with a link of the term. -/
def touching [Fintype E] (C : P → Finset E) (k : P ⊕ E) : Finset E :=
  univ.filter fun f ↦ ∃ e ∈ Sum.elim C (fun e ↦ {e}) k, Λ.Touch e f

omit [Fintype V] in
theorem subset_touching [Fintype E] (C : P → Finset E) (k : P ⊕ E) :
    Sum.elim C (fun e ↦ {e}) k ⊆ Λ.touching C k := fun f hf ↦
  mem_filter.2 ⟨mem_univ f, f, hf, touch_self f⟩

section General

variable [Fintype E] [DecidableEq E] {r : E → ℕ}

omit [Fintype E] in
/-- The change of `Σ_u n_u Q_u` under a hop, for a conserved `Q`. -/
private theorem even_sum_mul_sub {e : E} {n n' : V → ℤ} {a a' : E → ℤ} (h : Λ.IsHop e n n' a a')
    {Q Q' : V → ℤ} (hQ : ∀ u, Even (Q u - Q' u)) :
    Even (∑ u, n u * Q u - ((∑ u, n' u * Q' u) + (Q' (Λ.src e) - Q' (Λ.dst e)))) := by
  have h1 : Q' (Λ.src e) - Q' (Λ.dst e) =
      ∑ u, ((if Λ.src e = u then 1 else 0) - if Λ.dst e = u then 1 else 0) * Q' u := by
    simp [sub_mul, sum_sub_distrib]
  rw [h1, ← sum_add_distrib]
  refine even_sum_sub fun u _ ↦ ?_
  obtain ⟨x, hx⟩ := h.even_sub u
  obtain ⟨y, hy⟩ := hQ u
  refine ⟨n u * y + x * Q' u, ?_⟩
  linear_combination (n u) * hy + (Q' u) * hx

omit [Fintype V] in
/-- The static charges are conserved modulo two under a hop. -/
theorem IsHop.even_charge {e : E} {n n' : V → ℤ} {a a' : E → ℤ} (h : Λ.IsHop e n n' a a') (w : V) :
    Even ((n w - Λ.divergence a w) - (n' w - Λ.divergence a' w)) := by
  have h1 : Λ.divergence a w = Λ.divergence a' w +
      ((if Λ.src e = w then a e - a' e else 0) - if Λ.dst e = w then a e - a' e else 0) := by
    rw [← divergence_single, ← divergence_add]
    exact congrArg (fun x ↦ Λ.divergence x w) h.eq_add_single
  obtain ⟨x, hx⟩ := h.even_sub w
  obtain ⟨y, hy⟩ := h.odd_sub
  rw [h1, hy]
  refine ⟨x - ((if Λ.src e = w then y else 0) - if Λ.dst e = w then y else 0), ?_⟩
  split_ifs at hx ⊢ <;> linarith

/-- **The sign of a hop** with the signs of the configurations. -/
theorem IsHop.paritySign_mul (hr : Function.Injective r) {e : E} {n n' : V → ℤ} {a a' : E → ℤ}
    (h : Λ.IsHop e n n' a a') :
    Λ.paritySign r n a * Λ.stringSign e n n' * star (Λ.paritySign r n' a') =
      (-1) ^ (Λ.signForm r (Pi.single e (a e - a' e)) +
        Λ.signShift r (Pi.single e (a e - a' e)) a' + if Λ.dst e < Λ.src e then 1 else 0) := by
  set δ := a e - a' e with hδ
  obtain ⟨x, hx⟩ := even_signForm_add (Λ := Λ) hr a' (Pi.single e δ)
  rw [← h.eq_add_single, orderForm_single] at hx
  obtain ⟨y, hy⟩ := even_sum_mul_sub h (Q := fun u ↦ ∑ w with w < u, (n w - Λ.divergence a w))
    (Q' := fun u ↦ ∑ w with w < u, (n' w - Λ.divergence a' w))
    fun u ↦ even_sum_sub fun w _ ↦ h.even_charge w
  obtain ⟨z, hz⟩ := h.even_sum_lt (Λ.src e)
  obtain ⟨o, ho⟩ := h.odd_sub
  rw [← hδ] at ho
  rw [ite_eq_right (lt_irrefl _)] at hz
  simp only [sum_sub_distrib] at hy
  rw [paritySign, paritySign, stringSign, star_neg_one_zpow, ← zpow_add₀ (by norm_num),
    ← zpow_add₀ (by norm_num)]
  simp only [sum_sub_distrib]
  refine neg_one_zpow_congr ⟨Λ.signForm r a' + o * ((∑ w with w < Λ.src e, Λ.divergence a' w) -
    ∑ w with w < Λ.dst e, Λ.divergence a' w) + x + y + z +
      (∑ u, n' u * ((∑ w with w < u, n' w) - ∑ w with w < u, Λ.divergence a' w)) +
        (∑ w with w < Λ.src e, n' w) - if Λ.dst e < Λ.src e then 1 else 0, ?_⟩
  linear_combination hx + hy + hz + ((∑ w with w < Λ.src e, Λ.divergence a' w) -
    ∑ w with w < Λ.dst e, Λ.divergence a' w) * ho

/-- **The sign of a plaquette term** with the signs of the configurations. -/
theorem IsLoopChange.paritySign_mul (hr : Function.Injective r) {C : Finset E} {a a' : E → ℤ}
    (h : Λ.IsLoopChange C a a') (n : V → ℤ) :
    Λ.paritySign r n a * star (Λ.paritySign r n a') =
      (-1) ^ (Λ.signForm r (a - a') + Λ.signShift r (a - a') a') := by
  obtain ⟨x, hx⟩ := even_signForm_add (Λ := Λ) hr a' (a - a')
  rw [add_sub_cancel] at hx
  obtain ⟨y, hy⟩ : Even (Λ.orderForm (a - a') a') := even_sum _ fun u _ ↦ even_sum _ fun w _ ↦ by
    split_ifs
    · rw [divergence_sub]
      exact (h.even_sub u).mul_right _
    · exact Even.zero
  obtain ⟨z, hz⟩ : Even (∑ u, n u * ∑ w with w < u, (n w - Λ.divergence a w) -
      ∑ u, n u * ∑ w with w < u, (n w - Λ.divergence a' w)) := even_sum_sub fun u _ ↦ by
    rw [← mul_sub]
    refine (even_sum_sub fun w _ ↦ ?_).mul_left _
    rw [sub_sub_sub_cancel_left, ← neg_sub]
    exact (h.even_sub w).neg
  rw [paritySign, paritySign, star_neg_one_zpow, ← zpow_add₀ (by norm_num)]
  refine neg_one_zpow_congr ⟨Λ.signForm r a' + x + y + z +
    ∑ u, n u * ∑ w with w < u, (n w - Λ.divergence a' w), ?_⟩
  linear_combination hx + hy + hz

/-- **The signs of the hops and of the plaquettes are local on an arbitrary graph**,
with the signs `LGT.Lattice.paritySign` of the configurations. -/
theorem isLocalSign_paritySign (hr : Function.Injective r) (C : P → Finset E) :
    Λ.IsLocalSign C (Λ.paritySign r) (Λ.touching C) where
  norm_eq_one n a := by rw [paritySign, norm_zpow, norm_neg, norm_one, one_zpow]
  hop e n n' a a' m m' c c' h1 h2 _ _ _ _ hN := by
    have he := hN e (subset_touching C _ (mem_singleton_self e))
    rw [h1.paritySign_mul hr, h2.paritySign_mul hr, he.1, he.2,
      signShift_congr fun f hf ↦ (hN f ?_).2]
    obtain ⟨e', h3, h4⟩ := hf
    obtain rfl : e' = e := by
      by_contra h5
      exact h3 (Pi.single_eq_of_ne h5 _)
    exact mem_filter.2 ⟨mem_univ f, e', mem_singleton_self e', h4⟩
  loop p n m a a' c c' h1 h2 hN := by
    have hs : ∀ f ∈ C p, f ∈ Λ.touching C (.inl p) := fun f hf ↦ subset_touching C (.inl p) hf
    have hδ : a - a' = c - c' := funext fun f ↦ by
      rw [Pi.sub_apply, Pi.sub_apply]
      by_cases hf : f ∈ C p
      · rw [(hN f (hs f hf)).1, (hN f (hs f hf)).2]
      · rw [h1.eq_of_notMem f hf, h2.eq_of_notMem f hf, sub_self, sub_self]
    rw [h1.paritySign_mul hr, h2.paritySign_mul hr, ← hδ, signShift_congr fun f hf ↦ (hN f ?_).2]
    obtain ⟨e, h3, h4⟩ := hf
    refine mem_filter.2 ⟨mem_univ f, e, by_contra fun h5 ↦ h3 ?_, h4⟩
    rw [Pi.sub_apply, h1.eq_of_notMem e h5, sub_self]

end General

end Lattice

end LGT
