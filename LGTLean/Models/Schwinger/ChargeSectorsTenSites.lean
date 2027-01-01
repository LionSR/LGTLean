/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.ChargeSectors

/-!
# The charge sectors of the lattice Schwinger model on ten sites

arXiv:2409.13510, `main.tex`, lines 375–379, conjectures that at `μ = θ = 0` the lowest energy
`E^{(q)}` of the sector of charge `q` of the lattice Schwinger model increases with `|q|`. The
source tests this on `N = 10` sites with `a = 1 / g` and `m = g`; its phase diagrams use the same
lattice and both signs of `m`.

This file proves that on this lattice, for `m = -(7/20) g`,

`E^{(-1)} ≤ -(42/25) g < -(67/40) g ≤ E^{(0)}`,

so that the conjectured inequality `E^{(0)} < E^{(-1)}` fails. At `a = 1 / g` the
couplings are `J = w = g / 2`.

The proof is a certificate. For each of the two sectors there is a vector of natural numbers on
its configurations, 252 for `q = 0` and 210 for `q = -1`, to which `LGT.Schwinger.le_chargeEnergy`
and `LGT.Schwinger.chargeEnergy_le` apply. The entries are at most 1022 and 400. They were found
in floating-point arithmetic; the inequalities between integers are checked by evaluation in the
kernel.

## Main results

* `LGT.Schwinger.chargeEnergy_neg_one_lt_zero_ten_sites` — `E^{(-1)} < E^{(0)}` for `N = 10`,
  `a = 1 / g`, `m = -(7/20) g`.
-/

noncomputable section

namespace LGT

namespace Schwinger

/-- A finitely supported function from lists of Booleans to natural numbers, as a binary tree. -/
inductive Certificate
  | nil
  | leaf (n : ℕ)
  | node (a b : Certificate)

namespace Certificate

/-- The value of the function at a list. -/
def get : Certificate → List Bool → ℕ
  | leaf n, [] => n
  | node a _, false :: l => a.get l
  | node _ b, true :: l => b.get l
  | _, _ => 0

end Certificate

section Data

local notation "o" => Certificate.nil
local notation "l" => Certificate.leaf
local notation "n" => Certificate.node

/-- The vector for the lower bound on `E^{(0)}`. -/
def certZero : Certificate :=
  n (n (n (n (n (n o (n o (n o (n o (n o (l 1)))))) (n (n o (n o (n o (n o (l 1))))) (n (n o (n
  o (n o (l 2)))) (n (n o (n o (l 3))) (n (n o (l 3)) (n (l 3) o)))))) (n (n (n o (n o (n o (n o
  (l 2))))) (n (n o (n o (n o (l 4)))) (n (n o (n o (l 12))) (n (n o (l 14)) (n (l 12) o))))) (n
  (n (n o (n o (n o (l 10)))) (n (n o (n o (l 40))) (n (n o (l 51)) (n (l 46) o)))) (n (n (n o
  (n o (l 35))) (n (n o (l 58)) (n (l 56) o))) (n (n (n o (l 42)) (n (l 50) o)) (n (n (l 13) o)
  o)))))) (n (n (n (n o (n o (n o (n o (l 3))))) (n (n o (n o (n o (l 12)))) (n (n o (n o (l
  43))) (n (n o (l 53)) (n (l 46) o))))) (n (n (n o (n o (n o (l 40)))) (n (n o (n o (l 182)))
  (n (n o (l 241)) (n (l 216) o)))) (n (n (n o (n o (l 169))) (n (n o (l 289)) (n (l 283) o)))
  (n (n (n o (l 215)) (n (l 260) o)) (n (n (l 60) o) o))))) (n (n (n (n o (n o (n o (l 35)))) (n
  (n o (n o (l 169))) (n (n o (l 232)) (n (l 212) o)))) (n (n (n o (n o (l 200))) (n (n o (l
  361)) (n (l 362) o))) (n (n (n o (l 298)) (n (l 367) o)) (n (n (l 86) o) o)))) (n (n (n (n o
  (n o (l 132))) (n (n o (l 267)) (n (l 278) o))) (n (n (n o (l 279)) (n (l 351) o)) (n (n (l
  85) o) o))) (n (n (n (n o (l 63)) (n (l 82) o)) (n (n (l 23) o) o)) (n (n (n (l 4) o) o)
  o)))))) (n (n (n (n (n o (n o (n o (n o (l 3))))) (n (n o (n o (n o (l 14)))) (n (n o (n o (l
  53))) (n (n o (l 67)) (n (l 59) o))))) (n (n (n o (n o (n o (l 51)))) (n (n o (n o (l 241)))
  (n (n o (l 324)) (n (l 292) o)))) (n (n (n o (n o (l 232))) (n (n o (l 404)) (n (l 399) o)))
  (n (n (n o (l 308)) (n (l 376) o)) (n (n (l 86) o) o))))) (n (n (n (n o (n o (n o (l 58)))) (n
  (n o (n o (l 289))) (n (n o (l 404)) (n (l 373) o)))) (n (n (n o (n o (l 361))) (n (n o (l
  668)) (n (l 676) o))) (n (n (n o (l 567)) (n (l 701) o)) (n (n (l 163) o) o)))) (n (n (n (n o
  (n o (l 267))) (n (n o (l 547)) (n (l 573) o))) (n (n (n o (l 584)) (n (l 736) o)) (n (n (l
  178) o) o))) (n (n (n (n o (l 133)) (n (l 173) o)) (n (n (l 48) o) o)) (n (n (n (l 7) o) o)
  o))))) (n (n (n (n (n o (n o (n o (l 42)))) (n (n o (n o (l 215))) (n (n o (l 308)) (n (l 288)
  o)))) (n (n (n o (n o (l 298))) (n (n o (l 567)) (n (l 579) o))) (n (n (n o (l 502)) (n (l
  625) o)) (n (n (l 147) o) o)))) (n (n (n (n o (n o (l 279))) (n (n o (l 584)) (n (l 615) o)))
  (n (n (n o (l 637)) (n (l 806) o)) (n (n (l 196) o) o))) (n (n (n (n o (l 151)) (n (l 197) o))
  (n (n (l 55) o) o)) (n (n (n (l 8) o) o) o)))) (n (n (n (n (n o (n o (l 63))) (n (n o (l 133))
  (n (l 142) o))) (n (n (n o (l 151)) (n (l 191) o)) (n (n (l 48) o) o))) (n (n (n (n o (l 41))
  (n (l 53) o)) (n (n (l 16) o) o)) (n (n (n (l 3) o) o) o))) (n (n (n (n (n o (l 6)) (n (l 7)
  o)) (n (n (l 3) o) o)) (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o)))))) (n (n (n (n
  (n (n o (n o (n o (n o (l 3))))) (n (n o (n o (n o (l 12)))) (n (n o (n o (l 46))) (n (n o (l
  59)) (n (l 52) o))))) (n (n (n o (n o (n o (l 46)))) (n (n o (n o (l 216))) (n (n o (l 292))
  (n (l 265) o)))) (n (n (n o (n o (l 212))) (n (n o (l 373)) (n (l 370) o))) (n (n (n o (l
  288)) (n (l 352) o)) (n (n (l 81) o) o))))) (n (n (n (n o (n o (n o (l 56)))) (n (n o (n o (l
  283))) (n (n o (l 399)) (n (l 370) o)))) (n (n (n o (n o (l 362))) (n (n o (l 676)) (n (l 685)
  o))) (n (n (n o (l 579)) (n (l 718) o)) (n (n (l 168) o) o)))) (n (n (n (n o (n o (l 278))) (n
  (n o (l 573)) (n (l 602) o))) (n (n (n o (l 615)) (n (l 777) o)) (n (n (l 188) o) o))) (n (n
  (n (n o (l 142)) (n (l 184) o)) (n (n (l 51) o) o)) (n (n (n (l 7) o) o) o))))) (n (n (n (n (n
  o (n o (n o (l 50)))) (n (n o (n o (l 260))) (n (n o (l 376)) (n (l 352) o)))) (n (n (n o (n o
  (l 367))) (n (n o (l 701)) (n (l 718) o))) (n (n (n o (l 625)) (n (l 779) o)) (n (n (l 183) o)
  o)))) (n (n (n (n o (n o (l 351))) (n (n o (l 736)) (n (l 777) o))) (n (n (n o (l 806)) (n (l
  1022) o)) (n (n (l 248) o) o))) (n (n (n (n o (l 191)) (n (l 250) o)) (n (n (l 69) o) o)) (n
  (n (n (l 9) o) o) o)))) (n (n (n (n (n o (n o (l 82))) (n (n o (l 173)) (n (l 184) o))) (n (n
  (n o (l 197)) (n (l 250) o)) (n (n (l 62) o) o))) (n (n (n (n o (l 53)) (n (l 70) o)) (n (n (l
  20) o) o)) (n (n (n (l 4) o) o) o))) (n (n (n (n (n o (l 7)) (n (l 10) o)) (n (n (l 4) o) o))
  (n (n (n (l 2) o) o) o)) (n (n (n (n (l 1) o) o) o) o))))) (n (n (n (n (n (n o (n o (n o (l
  13)))) (n (n o (n o (l 60))) (n (n o (l 86)) (n (l 81) o)))) (n (n (n o (n o (l 86))) (n (n o
  (l 163)) (n (l 168) o))) (n (n (n o (l 147)) (n (l 183) o)) (n (n (l 44) o) o)))) (n (n (n (n
  o (n o (l 85))) (n (n o (l 178)) (n (l 188) o))) (n (n (n o (l 196)) (n (l 248) o)) (n (n (l
  61) o) o))) (n (n (n (n o (l 48)) (n (l 62) o)) (n (n (l 18) o) o)) (n (n (n (l 3) o) o) o))))
  (n (n (n (n (n o (n o (l 23))) (n (n o (l 48)) (n (l 51) o))) (n (n (n o (l 55)) (n (l 69) o))
  (n (n (l 18) o) o))) (n (n (n (n o (l 16)) (n (l 20) o)) (n (n (l 7) o) o)) (n (n (n (l 2) o)
  o) o))) (n (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 2) o) o)) (n (n (n (l 1) o) o) o)) (n (n
  (n (n (l 1) o) o) o) o)))) (n (n (n (n (n (n o (n o (l 4))) (n (n o (l 7)) (n (l 7) o))) (n (n
  (n o (l 8)) (n (l 9) o)) (n (n (l 3) o) o))) (n (n (n (n o (l 3)) (n (l 4) o)) (n (n (l 2) o)
  o)) (n (n (n (l 1) o) o) o))) (n (n (n (n (n o (l 2)) (n (l 2) o)) (n (n (l 1) o) o)) (n (n (n
  (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o))) (n (n (n (n (n (n o (l 1)) (n (l 1) o)) (n (n
  (l 1) o) o)) (n (n (n (l 1) o) o) o)) (n (n (n (n (l 1) o) o) o) o)) (n (n (n (n (n (l 1) o)
  o) o) o) o)))))

/-- The vector for the upper bound on `E^{(-1)}`. -/
def certNegOne : Certificate :=
  n (n (n (n (n (n (n o (n o (n o (n o (l 0))))) (n (n o (n o (n o (l 0)))) (n (n o (n o (l 0)))
  (n (n o (l 0)) (n (l 0) o))))) (n (n (n o (n o (n o (l 0)))) (n (n o (n o (l 0))) (n (n o (l
  0)) (n (l 0) o)))) (n (n (n o (n o (l 0))) (n (n o (l 0)) (n (l 0) o))) (n (n (n o (l 0)) (n
  (l 1) o)) (n (n (l 0) o) o))))) (n (n (n (n o (n o (n o (l 0)))) (n (n o (n o (l 0))) (n (n o
  (l 0)) (n (l 0) o)))) (n (n (n o (n o (l 0))) (n (n o (l 1)) (n (l 3) o))) (n (n (n o (l 4))
  (n (l 14) o)) (n (n (l 9) o) o)))) (n (n (n (n o (n o (l 0))) (n (n o (l 4)) (n (l 14) o))) (n
  (n (n o (l 16)) (n (l 58) o)) (n (n (l 39) o) o))) (n (n (n (n o (l 12)) (n (l 43) o)) (n (n
  (l 35) o) o)) (n (n (n (l 15) o) o) o))))) (n (n (n (n (n o (n o (n o (l 0)))) (n (n o (n o (l
  0))) (n (n o (l 0)) (n (l 1) o)))) (n (n (n o (n o (l 0))) (n (n o (l 5)) (n (l 17) o))) (n (n
  (n o (l 18)) (n (l 64) o)) (n (n (l 43) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 21)) (n
  (l 68) o))) (n (n (n o (l 82)) (n (l 282) o)) (n (n (l 193) o) o))) (n (n (n (n o (l 61)) (n
  (l 217) o)) (n (n (l 178) o) o)) (n (n (n (l 79) o) o) o)))) (n (n (n (n (n o (n o (l 1))) (n
  (n o (l 18)) (n (l 56) o))) (n (n (n o (l 70)) (n (l 242) o)) (n (n (l 169) o) o))) (n (n (n
  (n o (l 65)) (n (l 230) o)) (n (n (l 195) o) o)) (n (n (n (l 97) o) o) o))) (n (n (n (n (n o
  (l 34)) (n (l 123) o)) (n (n (l 114) o) o)) (n (n (n (l 74) o) o) o)) (n (n (n (n (l 13) o) o)
  o) o))))) (n (n (n (n (n (n o (n o (n o (l 0)))) (n (n o (n o (l 0))) (n (n o (l 0)) (n (l 2)
  o)))) (n (n (n o (n o (l 0))) (n (n o (l 6)) (n (l 21) o))) (n (n (n o (l 23)) (n (l 80) o))
  (n (n (l 53) o) o)))) (n (n (n (n o (n o (l 3))) (n (n o (l 28)) (n (l 88) o))) (n (n (n o (l
  107)) (n (l 365) o)) (n (n (l 251) o) o))) (n (n (n (n o (l 82)) (n (l 290) o)) (n (n (l 239)
  o) o)) (n (n (n (l 109) o) o) o)))) (n (n (n (n (n o (n o (l 3))) (n (n o (l 29)) (n (l 92)
  o))) (n (n (n o (l 116)) (n (l 400) o)) (n (n (l 281) o) o))) (n (n (n (n o (l 112)) (n (l
  398) o)) (n (n (l 341) o) o)) (n (n (n (l 175) o) o) o))) (n (n (n (n (n o (l 66)) (n (l 239)
  o)) (n (n (l 223) o) o)) (n (n (n (l 150) o) o) o)) (n (n (n (n (l 28) o) o) o) o)))) (n (n (n
  (n (n (n o (n o (l 2))) (n (n o (l 19)) (n (l 61) o))) (n (n (n o (l 79)) (n (l 272) o)) (n (n
  (l 194) o) o))) (n (n (n (n o (l 83)) (n (l 299) o)) (n (n (l 262) o) o)) (n (n (n (l 141) o)
  o) o))) (n (n (n (n (n o (l 63)) (n (l 232) o)) (n (n (l 221) o) o)) (n (n (n (l 153) o) o)
  o)) (n (n (n (n (l 30) o) o) o) o))) (n (n (n (n (n (n o (l 12)) (n (l 47) o)) (n (n (l 46) o)
  o)) (n (n (n (l 33) o) o) o)) (n (n (n (n (l 7) o) o) o) o)) (n (n (n (n (n (l 0) o) o) o) o)
  o))))) (n (n (n (n (n (n (n o (n o (n o (l 0)))) (n (n o (n o (l 0))) (n (n o (l 0)) (n (l 1)
  o)))) (n (n (n o (n o (l 0))) (n (n o (l 5)) (n (l 18) o))) (n (n (n o (l 20)) (n (l 69) o))
  (n (n (l 46) o) o)))) (n (n (n (n o (n o (l 2))) (n (n o (l 24)) (n (l 76) o))) (n (n (n o (l
  93)) (n (l 320) o)) (n (n (l 221) o) o))) (n (n (n (n o (l 73)) (n (l 258) o)) (n (n (l 214)
  o) o)) (n (n (n (l 99) o) o) o)))) (n (n (n (n (n o (n o (l 3))) (n (n o (l 28)) (n (l 88)
  o))) (n (n (n o (l 111)) (n (l 382) o)) (n (n (l 269) o) o))) (n (n (n (n o (l 109)) (n (l
  388) o)) (n (n (l 334) o) o)) (n (n (n (l 173) o) o) o))) (n (n (n (n (n o (l 66)) (n (l 242)
  o)) (n (n (l 228) o) o)) (n (n (n (l 154) o) o) o)) (n (n (n (n (l 29) o) o) o) o)))) (n (n (n
  (n (n (n o (n o (l 2))) (n (n o (l 23)) (n (l 73) o))) (n (n (n o (l 93)) (n (l 324) o)) (n (n
  (l 231) o) o))) (n (n (n (n o (l 101)) (n (l 360) o)) (n (n (l 317) o) o)) (n (n (n (l 172) o)
  o) o))) (n (n (n (n (n o (l 78)) (n (l 287) o)) (n (n (l 274) o) o)) (n (n (n (l 191) o) o)
  o)) (n (n (n (n (l 38) o) o) o) o))) (n (n (n (n (n (n o (l 16)) (n (l 60) o)) (n (n (l 59) o)
  o)) (n (n (n (l 43) o) o) o)) (n (n (n (n (l 9) o) o) o) o)) (n (n (n (n (n (l 0) o) o) o) o)
  o)))) (n (n (n (n (n (n (n o (n o (l 0))) (n (n o (l 4)) (n (l 15) o))) (n (n (n o (l 20)) (n
  (l 69) o)) (n (n (l 50) o) o))) (n (n (n (n o (l 22)) (n (l 79) o)) (n (n (l 70) o) o)) (n (n
  (n (l 38) o) o) o))) (n (n (n (n (n o (l 17)) (n (l 65) o)) (n (n (l 63) o) o)) (n (n (n (l
  44) o) o) o)) (n (n (n (n (l 8) o) o) o) o))) (n (n (n (n (n (n o (l 4)) (n (l 15) o)) (n (n
  (l 15) o) o)) (n (n (n (l 10) o) o) o)) (n (n (n (n (l 2) o) o) o) o)) (n (n (n (n (n (l 0) o)
  o) o) o) o))) (n (n (n (n (n (n (n o (l 0)) (n (l 1) o)) (n (n (l 1) o) o)) (n (n (n (l 1) o)
  o) o)) (n (n (n (n (l 0) o) o) o) o)) (n (n (n (n (n (l 0) o) o) o) o) o)) (n (n (n (n (n (n
  (l 0) o) o) o) o) o) o))))

end Data

/-- The electric fields `L_0, …, L_8`, followed by the charge. -/
def fields (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℤ × ℤ :=
  let f0 : ℤ := (if b0 then 1 else 0)
  let f1 : ℤ := f0 + (if b1 then 1 else 0) - 1
  let f2 : ℤ := f1 + (if b2 then 1 else 0)
  let f3 : ℤ := f2 + (if b3 then 1 else 0) - 1
  let f4 : ℤ := f3 + (if b4 then 1 else 0)
  let f5 : ℤ := f4 + (if b5 then 1 else 0) - 1
  let f6 : ℤ := f5 + (if b6 then 1 else 0)
  let f7 : ℤ := f6 + (if b7 then 1 else 0) - 1
  let f8 : ℤ := f7 + (if b8 then 1 else 0)
  let f9 : ℤ := f8 + (if b9 then 1 else 0) - 1
  (f0 * f0 + f1 * f1 + f2 * f2 + f3 * f3 + f4 * f4 +
    f5 * f5 + f6 * f6 + f7 * f7 + f8 * f8, f9)

/-- The sum `Σ_j (-1)^j N_j`. -/
def massSum (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℤ :=
  ((if b0 then 1 else 0) - (if b1 then 1 else 0)) +
    ((if b2 then 1 else 0) - (if b3 then 1 else 0)) +
    ((if b4 then 1 else 0) - (if b5 then 1 else 0)) +
    ((if b6 then 1 else 0) - (if b7 then 1 else 0)) +
    ((if b8 then 1 else 0) - (if b9 then 1 else 0))

/-- The sum over the hops of the vector given by `T`. -/
def hops (T : Certificate) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  (if b0 ≠ b1 then T.get [b1, b0, b2, b3, b4, b5, b6, b7, b8, b9] else 0) +
    (if b1 ≠ b2 then T.get [b0, b2, b1, b3, b4, b5, b6, b7, b8, b9] else 0) +
    (if b2 ≠ b3 then T.get [b0, b1, b3, b2, b4, b5, b6, b7, b8, b9] else 0) +
    (if b3 ≠ b4 then T.get [b0, b1, b2, b4, b3, b5, b6, b7, b8, b9] else 0) +
    (if b4 ≠ b5 then T.get [b0, b1, b2, b3, b5, b4, b6, b7, b8, b9] else 0) +
    (if b5 ≠ b6 then T.get [b0, b1, b2, b3, b4, b6, b5, b7, b8, b9] else 0) +
    (if b6 ≠ b7 then T.get [b0, b1, b2, b3, b4, b5, b7, b6, b8, b9] else 0) +
    (if b7 ≠ b8 then T.get [b0, b1, b2, b3, b4, b5, b6, b8, b7, b9] else 0) +
    (if b8 ≠ b9 then T.get [b0, b1, b2, b3, b4, b5, b6, b7, b9, b8] else 0)

/-- `(200 / g) (D(s) v(s) - w Σ_{s'} v(s')) + c v(s)` for the vector `v` given by `T`. -/
def excess (T : Certificate) (c : ℤ) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℤ :=
  (100 * (fields b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).1 -
    70 * massSum b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 + c) *
      T.get [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] - 100 * hops T b0 b1 b2 b3 b4 b5 b6 b7 b8 b9

theorem check_zero : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (fields b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).2 = 0 →
      0 < certZero.get [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] ∧
      0 ≤ excess certZero 335 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 := by
  decide +kernel

theorem check_neg_one : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (fields b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).2 = -1 →
      excess certNegOne 336 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ≤ 0 := by
  decide +kernel

theorem check_neg_one_support : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (fields b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).2 ≠ -1 →
      certNegOne.get [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = 0 := by
  decide +kernel

/-- A sum over nine links. -/
theorem sum_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ v, f v = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- A sum over ten sites. -/
theorem sum_ten {M : Type*} [AddCommMonoid M] (f : Fin (9 + 1) → M) :
    ∑ v, f v = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [Fin.sum_univ_castSucc, sum_nine]
  rfl

theorem list_ofFn_ten (s : Fin (9 + 1) → Bool) :
    List.ofFn s = [s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9] := rfl

theorem charge_eq (s : Fin (9 + 1) → Bool) (v : Fin (9 + 1)) :
    charge (bccjBackground 0) s v = (if s v then 1 else 0) - (((v : ℕ) % 2 : ℕ) : ℤ) := by
  simp [charge, HardCoreBoson.chargeOf, bccjBackground]

theorem totalCharge_ten (s : Fin (9 + 1) → Bool) :
    totalCharge s = (fields (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)).2 := by
  simp only [totalCharge, sum_ten, charge_eq, fields]
  norm_num [Fin.val_ofNat]
  ring

theorem sum_flux_sq_ten (s : Fin (9 + 1) → Bool) :
    ∑ e, flux (bccjBackground 0) s e ^ 2 =
      (fields (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)).1 := by
  have h0 := flux_of_val_eq_zero (bccjBackground 0) s 0 rfl
  have h1 := flux_of_val_eq_succ (bccjBackground 0) s 1 0 rfl
  have h2 := flux_of_val_eq_succ (bccjBackground 0) s 2 1 rfl
  have h3 := flux_of_val_eq_succ (bccjBackground 0) s 3 2 rfl
  have h4 := flux_of_val_eq_succ (bccjBackground 0) s 4 3 rfl
  have h5 := flux_of_val_eq_succ (bccjBackground 0) s 5 4 rfl
  have h6 := flux_of_val_eq_succ (bccjBackground 0) s 6 5 rfl
  have h7 := flux_of_val_eq_succ (bccjBackground 0) s 7 6 rfl
  have h8 := flux_of_val_eq_succ (bccjBackground 0) s 8 7 rfl
  have e0 : charge (bccjBackground 0) s (Fin.castSucc 0) = if s 0 then 1 else 0 := by
    rw [charge_eq]; simp
  have e1 : charge (bccjBackground 0) s (Fin.castSucc 1) = (if s 1 then 1 else 0) - 1 :=
    charge_eq s 1
  have e2 : charge (bccjBackground 0) s (Fin.castSucc 2) = (if s 2 then 1 else 0) - 0 :=
    charge_eq s 2
  have e3 : charge (bccjBackground 0) s (Fin.castSucc 3) = (if s 3 then 1 else 0) - 1 :=
    charge_eq s 3
  have e4 : charge (bccjBackground 0) s (Fin.castSucc 4) = (if s 4 then 1 else 0) - 0 :=
    charge_eq s 4
  have e5 : charge (bccjBackground 0) s (Fin.castSucc 5) = (if s 5 then 1 else 0) - 1 :=
    charge_eq s 5
  have e6 : charge (bccjBackground 0) s (Fin.castSucc 6) = (if s 6 then 1 else 0) - 0 :=
    charge_eq s 6
  have e7 : charge (bccjBackground 0) s (Fin.castSucc 7) = (if s 7 then 1 else 0) - 1 :=
    charge_eq s 7
  have e8 : charge (bccjBackground 0) s (Fin.castSucc 8) = (if s 8 then 1 else 0) - 0 :=
    charge_eq s 8
  rw [sum_nine, h8, h7, h6, h5, h4, h3, h2, h1, h0, e0, e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [fields]
  ring

theorem sum_mass_ten (s : Fin (9 + 1) → Bool) (m : ℝ) :
    ∑ v, bccjMass m v * (if s v then 1 else 0) =
      m * massSum (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) := by
  have h : ∀ v : Fin (9 + 1), bccjMass m v = m * (-1) ^ (v : ℕ) := fun _ ↦ rfl
  simp only [sum_ten, h, massSum]
  push_cast
  simp only [show ((0 : Fin (9 + 1)) : ℕ) = 0 from rfl, show ((1 : Fin (9 + 1)) : ℕ) = 1 from rfl,
    show ((2 : Fin (9 + 1)) : ℕ) = 2 from rfl, show ((3 : Fin (9 + 1)) : ℕ) = 3 from rfl,
    show ((4 : Fin (9 + 1)) : ℕ) = 4 from rfl, show ((5 : Fin (9 + 1)) : ℕ) = 5 from rfl,
    show ((6 : Fin (9 + 1)) : ℕ) = 6 from rfl, show ((7 : Fin (9 + 1)) : ℕ) = 7 from rfl,
    show ((8 : Fin (9 + 1)) : ℕ) = 8 from rfl, show ((9 : Fin (9 + 1)) : ℕ) = 9 from rfl]
  ring

/-- The vector given by `T` on the configurations of ten sites. -/
def Certificate.toFun (T : Certificate) (s : Fin (9 + 1) → Bool) : ℝ :=
  (T.get (List.ofFn s) : ℝ)

theorem hopSum_ten (T : Certificate) (s : Fin (9 + 1) → Bool) :
    hopSum T.toFun s =
      (hops T (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) : ℝ) := by
  have h : ∀ e : Fin 9,
      (if s (Fin.castSucc e) ≠ s (Fin.succ e) then T.toFun (exchange e s) else 0) =
      ((if s (Fin.castSucc e) ≠ s (Fin.succ e) then
        T.get (List.ofFn (s ∘ Equiv.swap (Fin.castSucc e) (Fin.succ e))) else 0 : ℕ) : ℝ) := by
    intro e
    split_ifs <;> simp [Certificate.toFun, exchange]
  rw [hopSum, Finset.sum_congr rfl fun e _ ↦ h e, ← Nat.cast_sum, sum_nine]
  rfl

/-- The integer `excess` is the inequality of the two bounds. -/
theorem excess_eq (T : Certificate) (c : ℤ) (g : ℝ) (s : Fin (9 + 1) → Bool) :
    g * excess T c (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) =
      200 * (diagEnergy (g / 2) (-(7 / 20) * g) s * T.toFun s - g / 2 * hopSum T.toFun s) +
        g * c * T.toFun s := by
  have h : (∑ e, (flux (bccjBackground 0) s e : ℝ) ^ 2) =
      ((fields (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)).1 : ℝ) := by
    exact_mod_cast sum_flux_sq_ten s
  rw [diagEnergy, ← Finset.mul_sum, h, sum_mass_ten, hopSum_ten, Certificate.toFun, list_ofFn_ten,
    excess]
  push_cast
  ring

/-- `E^{(0)} ≥ -(67/40) g` on ten sites at `a = 1 / g`, `m = -(7/20) g`. -/
theorem le_chargeEnergy_zero_ten_sites {g : ℝ} (hg : 0 < g) :
    -(67 / 40) * g ≤ chargeEnergy 9 (g / 2) (g / 2) (-(7 / 20) * g) 0 := by
  refine le_chargeEnergy certZero.toFun
    ⟨![false, true, false, true, false, true, false, true, false, true], ?_⟩ ?_ ?_
  · rw [totalCharge_ten]
    rfl
  · intro s hs
    rw [totalCharge_ten] at hs
    exact Nat.cast_pos.mpr (check_zero _ _ _ _ _ _ _ _ _ _ hs).1
  · intro s hs
    rw [totalCharge_ten] at hs
    have h1 := excess_eq certZero 335 g s
    have h2 := mul_nonneg hg.le (Int.cast_nonneg (R := ℝ) (check_zero _ _ _ _ _ _ _ _ _ _ hs).2)
    rw [h1] at h2
    push_cast at h2
    rw [abs_of_pos (by positivity)]
    linarith

/-- `E^{(-1)} ≤ -(42/25) g` on ten sites at `a = 1 / g`, `m = -(7/20) g`. -/
theorem chargeEnergy_neg_one_ten_sites_le {g : ℝ} (hg : 0 < g) :
    chargeEnergy 9 (g / 2) (g / 2) (-(7 / 20) * g) (-1) ≤ -(42 / 25) * g := by
  refine chargeEnergy_le certNegOne.toFun (fun s ↦ Nat.cast_nonneg _) ?_
    ⟨![false, true, false, true, false, true, false, true, false, false], ?_⟩ ?_
  · intro s hs
    rw [totalCharge_ten] at hs
    exact Nat.cast_eq_zero.mpr (check_neg_one_support _ _ _ _ _ _ _ _ _ _ hs)
  · refine Nat.cast_ne_zero.mpr ?_
    rw [list_ofFn_ten]
    decide +kernel
  · intro s hs
    rw [totalCharge_ten] at hs
    have h1 := excess_eq certNegOne 336 g s
    have h2 := mul_nonpos_of_nonneg_of_nonpos hg.le
      (Int.cast_nonpos (R := ℝ).mpr (check_neg_one _ _ _ _ _ _ _ _ _ _ hs))
    rw [h1] at h2
    push_cast at h2
    linarith

/-- **The conjecture of arXiv:2409.13510, lines 375–379, fails on the lattice of the source.** On
`N = 10` sites with `a = 1 / g`, that is `J = w = g / 2`, and `m = -(7/20) g`, the lowest energy of
the sector of charge `-1` lies below that of the neutral sector. -/
theorem chargeEnergy_neg_one_lt_zero_ten_sites {g : ℝ} (hg : 0 < g) :
    chargeEnergy 9 (g / 2) (g / 2) (-(7 / 20) * g) (-1) <
      chargeEnergy 9 (g / 2) (g / 2) (-(7 / 20) * g) 0 := by
  have h1 := chargeEnergy_neg_one_ten_sites_le hg
  have h2 := le_chargeEnergy_zero_ten_sites hg
  linarith

end Schwinger

end LGT

end
