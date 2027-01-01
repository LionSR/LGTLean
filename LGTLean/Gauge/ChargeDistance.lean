/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.FluxCut
import Mathlib.Order.Lattice.Nat

/-!
# The number of links carrying flux between two static charges

A flux `l` with values in an additive group has a static charge `a` at `x` and `-a` at `y` when its
divergence is `a` at `x`, `-a` at `y` and zero elsewhere. If `a ≠ 0`, the links carrying flux meet
every cut that separates `x` from `y`, since the net flux through the cut is `a`. So their number
is at least the distance from `x` to `y` in the graph: at least `n` when every path from `x` to `y`
has at least `n` links. The potential for the count by cuts (`LGTLean/Gauge/FluxCut.lean`) is the
distance from `x`, cut off at `n`.

For integer fluxes and a unit charge this is the combinatorial content of the statement of
arXiv:1503.02312v2, lines 1133–1137, that a flux line ranges between the charges and that "the
minimal energy is obtained for the direct line". The source asserts it; the argument is ours. It
holds for every nonzero charge and for every flux group, such as `ℤ_N`.

## Main definitions

* `LGT.Lattice.pairCharge` — the charge `a` at `x` and `-a` at `y`.

## Main results

* `LGT.Lattice.exists_potential_of_forall_path` — the distance from `x`, cut off at `n`.
* `LGT.Lattice.le_card_support_of_divergence_eq` — a flux with charges `±a ≠ 0` at `x`, `y` is
  carried by at least as many links as any path from `x` to `y` has.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E}

/-- **A pair of opposite static charges**: `a` at `x` and `-a` at `y`. -/
def pairCharge [DecidableEq V] {X : Type*} [AddCommGroup X] (x y : V) (a : X) : V → X :=
  Pi.single x a - Pi.single y a

theorem pairCharge_apply [DecidableEq V] {X : Type*} [AddCommGroup X] (x y : V) (a : X) (v : V) :
    pairCharge x y a v = (if x = v then a else 0) - if y = v then a else 0 := by
  rw [pairCharge, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm]

theorem pairCharge_ne_zero [DecidableEq V] {X : Type*} [AddCommGroup X] {x y : V} (hxy : x ≠ y)
    {a : X} (ha : a ≠ 0) : pairCharge x y a ≠ 0 := fun h ↦ ha (by
  simpa [pairCharge, hxy] using congrFun h x)

/-- **The distance from `x`, cut off at `n`**: if every path from `x` to `y` has at least `n` links,
there is a potential that changes by at most one along every link, with values `0` at `x` and `n` at
`y`. -/
theorem exists_potential_of_forall_path {x y : V} {n : ℕ}
    (h : ∀ p : Λ.Path x y, n ≤ p.length) :
    ∃ φ : V → ℤ, (∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) ∧ φ x = 0 ∧ φ y = n := by
  set s : V → Set ℕ := fun v ↦ {m | m = n ∨ ∃ p : Λ.Path x v, p.length = m} with hs
  have hne : ∀ v, (s v).Nonempty := fun v ↦ ⟨n, Or.inl rfl⟩
  -- One more link lengthens a path by one.
  have hstep : ∀ v w, (∀ p : Λ.Path x v, ∃ q : Λ.Path x w, q.length = p.length + 1) →
      sInf (s w) ≤ sInf (s v) + 1 := by
    intro v w hvw
    rcases Nat.sInf_mem (hne v) with h1 | ⟨p, hp⟩
    · exact (Nat.sInf_le (Or.inl rfl : n ∈ s w)).trans (by omega)
    · obtain ⟨q, hq⟩ := hvw p
      exact Nat.sInf_le (Or.inr ⟨q, by rw [hq, hp]⟩)
  refine ⟨fun v ↦ (sInf (s v) : ℕ), fun e ↦ ?_, ?_, ?_⟩
  · have h1 := hstep (Λ.src e) (Λ.dst e) fun p ↦
      ⟨p.append (.forward e (.nil _)), by simp [Path.length_append, Path.length]⟩
    have h2 := hstep (Λ.dst e) (Λ.src e) fun p ↦
      ⟨p.append (.backward e (.nil _)), by simp [Path.length_append, Path.length]⟩
    dsimp only
    rw [abs_le]
    constructor <;> omega
  · have : sInf (s x) ≤ 0 := Nat.sInf_le (Or.inr ⟨.nil x, rfl⟩)
    simpa using this
  · refine congrArg Nat.cast (le_antisymm (Nat.sInf_le (Or.inl rfl)) ?_)
    rcases Nat.sInf_mem (hne y) with h1 | ⟨p, hp⟩
    · exact h1.ge
    · exact (h p).trans hp.le

variable [Finite V] [DecidableEq V] [Fintype E] {X : Type*} [AddCommGroup X]

/-- **The flux of two static charges meets every cut between them.** -/
theorem exists_crossing_of_divergence_eq {l : E → X} {x y : V} {a : X} (ha : a ≠ 0)
    (hl : Λ.divergence l = pairCharge x y a) {A : Set V} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ e, l e ≠ 0 ∧ (Λ.src e ∈ A ↔ Λ.dst e ∉ A) := by
  classical
  have := Fintype.ofFinite V
  by_contra! h
  have hsum := sum_zsmul_divergence (Λ := Λ) l fun v ↦ if v ∈ A then 1 else 0
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset E)) fun e _ ↦ ?_] at hsum
  · refine ha ?_
    simpa [hl, pairCharge, smul_sub, Finset.sum_sub_distrib, Pi.single_apply, hx, hy,
      smul_ite] using hsum
  · by_cases hle : l e = 0
    · rw [hle, smul_zero]
    · have := h e hle
      by_cases h1 : Λ.src e ∈ A <;> by_cases h2 : Λ.dst e ∈ A <;> simp_all

/-- **The flux of two static charges is carried by at least as many links as their distance**: if
the divergence of `l` is `a ≠ 0` at `x`, `-a` at `y` and zero elsewhere, and every path from `x` to
`y` has at least `n` links, then at least `n` links carry flux. -/
theorem le_card_support_of_divergence_eq {l : E → X} {x y : V} {a : X} (ha : a ≠ 0)
    (hl : Λ.divergence l = pairCharge x y a) {n : ℕ} (hn : ∀ p : Λ.Path x y, n ≤ p.length)
    [DecidablePred fun e ↦ l e ≠ 0] : n ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card := by
  obtain ⟨φ, hφ, hx, hy⟩ := exists_potential_of_forall_path hn
  have h := Λ.sub_le_card_of_forall_cut (Finset.univ.filter fun e ↦ l e ≠ 0) (x := x) (y := y) φ hφ
    fun A hxA hyA ↦ by
      obtain ⟨e, he, hA⟩ := exists_crossing_of_divergence_eq ha hl hxA hyA
      exact ⟨e, by simpa using he, hA⟩
  rw [hx, hy, sub_zero] at h
  exact_mod_cast h

end Lattice

end LGT
