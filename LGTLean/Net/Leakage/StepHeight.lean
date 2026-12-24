/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Configurations

/-!
# Heights with arbitrary steps

The theorems on leakage and truncation are stated for heights with values in `ℕ` that every term
raises by at most one (`ManyBody.IsHeight`). They cover every real function `f` of the configuration
that the terms raise by at most `ν > 0`, such as an energy, a sum of occupation numbers or a flux
changed by a representation of higher charge: for a cutoff `f ≤ Λ` and a number `m` of steps, the
height `⌈(f - (Λ - m ν)) / ν⌉`, with negative values replaced by zero, is raised by at most one
(`ManyBody.isHeight_stepHeight`); it is zero exactly for `f ≤ Λ - m ν` and at most `m` exactly for
`f ≤ Λ` (`ManyBody.stepHeight_le_iff`, `ManyBody.stepHeight_le_natCast_iff`). Hence every theorem
for a state of height at most `k` and the cutoff `k + m` applies, with `k = 0`, to a state with
`f ≤ Λ - m ν` and the cutoff `f ≤ Λ`, that is with `m = ⌊(Λ - f_max) / ν⌋`, for every real `Λ`.

These statements mention no gauge theory and belong in QICLean.
-/

noncomputable section

namespace ManyBody

variable {κ M τ : Type*} [AddCommGroup M] [Module ℂ M]

/-- The number of steps of size `ν` by which `f` exceeds `a`, rounded up, and zero below `a`. -/
def stepHeight (f : κ → ℝ) (ν a : ℝ) (k : κ) : ℕ := ⌈(f k - a) / ν⌉₊

variable {f : κ → ℝ} {ν a : ℝ}

theorem stepHeight_le_iff (hν : 0 < ν) (n : ℕ) (k : κ) :
    stepHeight f ν a k ≤ n ↔ f k ≤ a + n * ν := by
  rw [stepHeight, Nat.ceil_le, div_le_iff₀ hν, sub_le_iff_le_add']

/-- The cutoff `f ≤ Λ` in terms of the number of steps, in the form of the truncation theorems with
`k = 0`. -/
theorem stepHeight_le_natCast_iff (hν : 0 < ν) (Λ : ℝ) (m : ℕ) (k : κ) :
    stepHeight f ν (Λ - m * ν) k ≤ 0 + m ↔ f k ≤ Λ := by
  rw [zero_add, stepHeight_le_iff hν, sub_add_cancel]

/-- States with `f ≤ Λ - m ν` have height zero. -/
theorem cutoffSpace_le_stepHeight (hν : 0 < ν) {b : ℝ} (hb : b ≤ a) :
    cutoffSpace (fun k ↦ f k ≤ b) ≤ cutoffSpace fun k ↦ stepHeight f ν a k ≤ 0 :=
  fun _ hx k hk ↦ hx k fun h ↦ hk <| (stepHeight_le_iff hν 0 k).2 <| by
    rw [Nat.cast_zero, zero_mul, add_zero]; exact h.trans hb

/-- **A real function raised by at most `ν` gives a height raised by at most one.** -/
theorem isHeight_stepHeight {b : Module.Basis κ ℂ M} {T : τ → Module.End ℂ M} {s : Finset τ}
    (hν : 0 < ν) (h0 : ∀ i ∉ s, ∀ k j, b.repr (T i (b k)) j ≠ 0 → f j ≤ f k)
    (h1 : ∀ i ∈ s, ∀ k j, b.repr (T i (b k)) j ≠ 0 → f j ≤ f k + ν) :
    IsHeight b T (stepHeight f ν a) s where
  le_of_notMem i hi k j hj := Nat.ceil_mono <| by
    have := h0 i hi k j hj
    gcongr
  le_of_mem i hi k j hj := by
    rw [stepHeight_le_iff hν]
    have h2 := h1 i hi k j hj
    have h3 := (stepHeight_le_iff (f := f) (a := a) hν _ k).1 le_rfl
    push_cast
    linarith

/-- **The projection onto a cutoff of several heights**, each with its own step and its own cutoff,
in the form of the truncation theorems with `k = 0`. -/
theorem cutoffEnd_stepHeight {ι : Type*} (b : Module.Basis κ ℂ M) {f : ι → κ → ℝ} {ν Λ : ι → ℝ}
    (hν : ∀ i, 0 < ν i) (m : ℕ) (p : ι → Prop)
    [DecidablePred fun j ↦ ∀ i, p i → stepHeight (f i) (ν i) (Λ i - m * ν i) j ≤ 0 + m]
    [DecidablePred fun j ↦ ∀ i, p i → f i j ≤ Λ i] :
    cutoffEnd b (fun j ↦ ∀ i, p i → stepHeight (f i) (ν i) (Λ i - m * ν i) j ≤ 0 + m) =
      cutoffEnd b fun j ↦ ∀ i, p i → f i j ≤ Λ i :=
  cutoffEnd_congr fun j ↦ forall_congr' fun i ↦ by rw [stepHeight_le_natCast_iff (hν i)]

end ManyBody

end
