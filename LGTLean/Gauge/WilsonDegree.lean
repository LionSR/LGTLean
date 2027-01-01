/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.PathNodup

/-!
# Degree in the individual links of a Wilson polynomial

A Wilson line uses a link as often as it traverses it, counting both directions.
In a product the degrees add. In a sum one takes a common upper bound. This
gives a filtration even for link operators with noncommuting entries. A bound on
the degree controls the change of every flux height, and degree zero on a link
implies commutation with its full algebra.

This bookkeeping separates the two short loops in the screening question
of arXiv:1701.06941, §4.2, lines 1757–1768.
-/

open ManyBody

namespace LGT.GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ}
  {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Wilson polynomials admitting a presentation of degree at most `d e`
on each link `e`. -/
inductive WilsonDegree (S : GaugeSystem Λ D AL AM 𝒜) : (E → ℕ) → 𝒜 → Prop where
  | one : WilsonDegree S 0 1
  | zero (d : E → ℕ) : WilsonDegree S d 0
  | line {x y : V} (p : Λ.Path x y) (i j : n) :
      WilsonDegree S (fun e ↦ p.linkList.count e) (S.wilsonLine p i j)
  | add {d : E → ℕ} {A B : 𝒜} : WilsonDegree S d A → WilsonDegree S d B →
      WilsonDegree S d (A + B)
  | smul {d : E → ℕ} {A : 𝒜} : WilsonDegree S d A → ∀ c : ℂ, WilsonDegree S d (c • A)
  | mul {d d' : E → ℕ} {A B : 𝒜} : WilsonDegree S d A → WilsonDegree S d' B →
      WilsonDegree S (d + d') (A * B)
  | mono {d d' : E → ℕ} {A : 𝒜} : WilsonDegree S d A → d ≤ d' → WilsonDegree S d' A

namespace WilsonDegree

variable {S : GaugeSystem Λ D AL AM 𝒜} {d : E → ℕ} {A : 𝒜}

/-- A polynomial of degree zero on a link leaves all its observables untouched. -/
theorem commute_linkEmb (h : S.WilsonDegree d A) {e : E} (he : d e = 0) (K : AL e) :
    Commute (S.linkEmb e K) A := by
  induction h with
  | one => exact Commute.one_right _
  | zero => exact Commute.zero_right _
  | line p i j =>
    exact S.commute_linkEmb_wilsonLine K p
      (by rw [p.links_eq_toFinset_linkList, List.mem_toFinset]; exact List.count_eq_zero.mp he) i j
  | add _ _ h h' => exact (h he).add_right (h' he)
  | smul _ c h => exact (h he).smul_right c
  | mul _ _ h h' =>
    obtain ⟨hl, hr⟩ := Nat.add_eq_zero_iff.mp he
    exact (h hl).mul_right (h' hr)
  | mono _ hd h => exact h (Nat.eq_zero_of_le_zero ((hd e).trans_eq he))

/-- A test for membership in the commutant of a Wilson polynomial. -/
theorem commute_of_forall_line {X : 𝒜} (h : S.WilsonDegree d A)
    (hX : ∀ {x y : V} (p : Λ.Path x y) (i j : n), Commute X (S.wilsonLine p i j)) :
    Commute X A := by
  induction h with
  | one => exact Commute.one_right _
  | zero => exact Commute.zero_right _
  | line p i j => exact hX p i j
  | add _ _ h h' => exact h.add_right h'
  | smul _ c h => exact h.smul_right c
  | mul _ _ h h' => exact h.mul_right h'
  | mono _ _ h => exact h

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]
  {R : GaugeSystem Λ D AL AM (Module.End ℂ M)} {b : Module.Basis κ ℂ M}
  {f : E → κ → ℕ} {X : Module.End ℂ M}

/-- The degree on a link bounds the increase of its flux. -/
theorem raisesBy (h : R.WilsonDegree d X) (hf : R.IsFluxHeight b f) (e : E) :
    RaisesBy b (f e) (d e) X := by
  induction h with
  | one => exact RaisesBy.one
  | zero => exact RaisesBy.zero
  | line p i j => exact hf.raisesBy_wilsonLine e p i j
  | add _ _ h h' => exact h.add h'
  | smul _ c h => exact h.smul c
  | mul _ _ h h' => exact h.mul h'
  | mono _ hd h => exact h.mono (hd e)

end WilsonDegree

end LGT.GaugeSystem
