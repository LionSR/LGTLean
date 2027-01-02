/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.IntegerSegment
import LGTLean.Net.Krylov.SegmentCost

/-!
# Executable bisection in the integer chain

Every tested edge is an interior edge of the original chain.
The comparison uses two entries of a shared table. The search
also returns the total size of the tables it built.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

namespace IntegerChain

open ManyBody.LogConcavity RatioData

variable {n : ℕ} (Z : IntegerChain n)

def probe (i : ℕ) :=
  let k := Nat.clog 7 (n + 1)
  let tab := Z.solve (firstRow n i 0 k) (spanRows n i 0 k)
  (decide (tab.atSite i ≤ tab.atSite (i + 1)), tab.entries.size)

def search := scan Z.probe (Nat.clog 2 (n + 1)) 0 (n + 1)

variable {Z} {D : RatioData n} (h : Z.Models D)

include h

theorem Models.probe {i : ℕ} (hi : i ≤ n) : Z.probe i = D.probe i := by
  let k := Nat.clog 7 (n + 1)
  have ht : i + 1 ≤ firstRow n i 0 k + spanRows n i 0 k + 1 := by
    unfold spanRows firstRow
    omega
  have he (j : ℕ) (hj : j ≤ i + 1) :
      ((Z.solve (firstRow n i 0 k) (spanRows n i 0 k)).atSite j : ℝ) =
        D.localVector i 0 k j := h.value (segment_le _ _ _ _) (hj.trans ht)
  simp only [IntegerChain.probe, RatioData.probe, solve_size, Prod.mk.injEq, and_true]
  rw [← he i (by omega), ← he (i + 1) le_rfl]
  simp [k]

theorem Models.scan_eq (r a b : ℕ) (hb : b ≤ n + 1) :
    scan Z.probe r a b = scan D.probe r a b := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih =>
    rw [scan, scan]
    split
    · rfl
    have hi : (a + b - 1) / 2 ≤ n := by omega
    dsimp only
    rw [h.probe hi, ih _ b hb, ih a ((a + b - 1) / 2 + 1) (by omega)]

theorem Models.search : Z.search.1 = D.seek ∧
    Z.search.2 ≤ Nat.clog 2 (n + 1) * comparisonSize n := by
  rw [IntegerChain.search, h.scan_eq _ _ _ le_rfl]
  exact scan_spec D.probe (comparisonSize_le n) _ _ _

end IntegerChain

end ManyBody.FourTerm

end
