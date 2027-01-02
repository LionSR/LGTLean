/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ShootingChambers
import LGTLean.Net.InversePositive.FirstZero

/-!
# Local bounds implied by contact

The fields are the scalar data at four consecutive sites, the
second of which precedes the prospective zero. For the passive
factor there are two independent lower bounds on the square
of the coupling. Both are polynomial after clearing denominators.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

open ManyBody.InversePositive

section Coefficients

variable {R : Type*} [Add R] [Sub R] [Mul R] [One R] [OfNat R 2]
  (s : Bool) (x y : Fin 3 → R) (t : R)

def front := edgeValue s (x + 1 + 1) (y - 1 - 1) t

def opposite := edgeValue (!s) (x + 1) (y - 1) t

def prior := siteValue s (x - 1) (y + 1) t

def remainder :=
  prior (!s) x y t - volume (x - 1) * (edgeValue (!s) (x - 1) (y + 1) t + volume (x - 1 - 1))

def diagonalTest :=
  front s x y t * opposite s x y t - opposite s x y t * volume (x - 1) - prior s x y t

def edgePair := edgeValue s x y t * front s x y t

def sumTest :=
  let a : R := 2 + 2
  2 * a * siteValue (!s) x y t +
    (2 + 1 : R) * front s x y t * (edgeValue (!s) x y t + volume (x - 1))

def reserve :=
  2 * siteValue s x y t - volume x * (2 * volume (x - 1) + edgeValue s x y t)

end Coefficients

variable (s : Bool) (x y : Fin 3 → ℝ) (t : ℝ)

def localWindow :=
  Window (front s x y t) (opposite s x y t) (edgeValue s x y t)
    (edgeValue (!s) x y t + volume (x - 1)) (siteValue s x y t) (siteValue (!s) x y t)
    (prior s x y t) (volume x) (volume (x - 1)) (remainder s x y t)

def localContact (r a b c d e : ℝ) :=
  Contact (front s x y t) (opposite s x y t) (edgeValue s x y t)
    (edgeValue (!s) x y t + volume (x - 1)) (siteValue s x y t) (siteValue (!s) x y t)
    (prior s x y t) (volume x) (volume (x - 1)) (remainder s x y t) r a b c d e

/-- Both estimates are scaled by sixteen. -/
def firstBound := 16 * (diagonalTest s x y t * siteValue s x y t)

def secondBound :=
  6 * (edgePair true x y t * remainder true x y t) +
    sumTest true x y t * reserve true x y t

def separation :=
  let p := front s x y t
  let q := opposite s x y t
  let r := edgeValue (!s) x y t + volume (x - 1)
  (if s then 3 * p / 8 else p / 6) * (p + r) < p * q - siteValue (!s) x y t

def strength := 6 * prior s x y t < edgePair s x y t

variable {s x y t} {r a b c d e : ℝ}

theorem local_first (hw : localWindow s x y t) (hc : localContact s x y t r a b c d e) :
    firstBound s x y t < 16 * r :=
  mul_lt_mul_of_pos_left (Window.first hw hc) (by norm_num)

theorem local_second (hw : localWindow true x y t)
    (hc : localContact true x y t r a b c d e) (hs : separation true x y t)
    (hk : strength true x y t) : secondBound x y t ≤ 16 * r := by
  have hp : 0 < front true x y t := Window.p hw
  have he : 0 ≤ prior true x y t := Window.hE hw
  have hf := Window.second hw hc (a := 3 * front true x y t / 8)
    (by positivity) (le_of_lt hs) (by
      unfold strength edgePair at hk
      linarith only [hk, he])
  unfold secondBound sumTest reserve edgePair
  dsimp only
  linarith only [hf]

end LGT.SU3Vertex.LoopChart.Shooting

end
