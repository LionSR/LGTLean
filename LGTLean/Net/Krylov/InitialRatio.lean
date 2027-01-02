/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioTable

/-!
# Seeding the two integer passes

The two initial ratios are read before any rounding. The
largest of them and one supplies a safe common divisor.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

def steps (N j w : ℕ) (b : Bool) := min (w + 1) (Rates.length N j b)

def step (k j : ℕ) (b : Bool) (i : ℕ) :=
  T.rate k b (if b then j - (i + 1) else j + i)

def initial (b : Bool) :=
  if 0 < Rates.length N j b then T.step k j b 0 else (⟨0, 1⟩ : Fraction)

def seed :=
  let one : Fraction := ⟨1, 1⟩
  let m := (T.initial N j k false).greater (T.initial N j k true)
  (one.greater m).seed S

/-- Only ratios used within the output interval are required. -/
def Gives (R : Rates) :=
  ∀ b i, i < steps N j w b → (T.step k j b i).value = R.next j b i

variable {T N j w k S} {R : Rates} (h : T.Gives N j w k R)

include h

theorem Gives.initial (b : Bool) :
    (T.initial N j k b).value = R.initial N j b := by
  rw [Tables.initial, Rates.initial]
  split
  next hp => exact h b 0 (by rw [steps]; omega)
  · simp [Fraction.value]

theorem Gives.seed (S : ℕ) : (T.seed N j k S).value = S / R.divisor N j := by
  simp only [Tables.seed, Fraction.seed_value, Fraction.greater_value, h.initial, Rates.divisor]
  simp [Fraction.value]

end Tables

open ManyBody.LogConcavity RatioData

theorem IntegerChain.Models.gives {n : ℕ} {Z : IntegerChain n} {D : RatioData n}
    (h : Z.Models D) {j : ℕ} (hj : j ≤ n + 1) (w k : ℕ) :
    (Z.tables j w k).Gives (n + 1) j w k (D.rates k) := by
  intro b i hi
  obtain ⟨hw, hb⟩ := lt_min_iff.mp hi
  have hm := edge_mem hj b hw hb k
  apply h.rate _ hm b
  cases b <;> simp [Rates.length] at hb ⊢ <;> omega

end ManyBody.FourTerm

end
