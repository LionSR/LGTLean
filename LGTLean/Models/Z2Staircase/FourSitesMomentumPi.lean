/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSitesCertificates

/-!
# Integer certificates for the first-order resonance on four sites: momentum `π`

Setting: the `ℤ₂` gauge theory with hard-core matter on a ring of `L = 4` sites and links, with
the Hamiltonian `H₀ = J_a (A - f X)`, where `A` is the hopping term, `X = ∑_j τˣ_{j,j+1}` and
`f = J_f / J_a`. Let `E_0, …, E_3` be the four parts of the gauge-breaking error (`errorAct`),
with the coefficients `c₁, …, c₄`. A vector is a polynomial `v₀ + f v₁ + f² v₂` in `f` with
integer vectors `v_i`, and it has the eigenvalue `-1` under the translation by one site. It is
given by three lists of pairs `(k, c)`, one for each `v_i`: the value `c` is taken on the
configuration with the binary code `k` (`code`), which represents its orbit under the translation
(`orbitN`).

The initial state `y` and its partner `z` are annihilated by `A - f X` (`IsZeroMode`). The theorem
`isCert_…` with the error `E_i` states one of the identities

* `U1`, `U2`: `3 E_i y = 4 f z + (A - f X) u` for `i = 0, 1`;
* `U3`, `U4`: `3 f E_i y = ∓ 2 f z + (A - f X) u` for `i = 2, 3`;
* `W1`, `W2`: `(1 + f²) E_i z = 4 f y + (A - f X) u` for `i = 0, 1`;
* `W3`, `W4`: `(4 f + 4 f³) E_i z = ∓ 8 f y + (A - f X) u` for `i = 2, 3`,

where `u` is the vector whose name follows `isCert_` in the theorem. So up to the image of
`A - f X` the error exchanges `y` with its partner; `LGTLean/Models/Z2Staircase/FourSites.lean`
deduces from this the gauge violation at times of order `1/λ`. The general definitions and the
meaning of `IsCert` are in `LGTLean/Models/Z2Staircase/FourSitesCertificates.lean`. The vectors
were found by the script `scripts/numerics/staircase_four_sites.py`; the identities are verified
by evaluation in the kernel.
-/

noncomputable section

namespace LGT

namespace Z2Staircase

set_option maxRecDepth 4000

/-- The component `y` with momentum `π` of the initial state, as coefficients of `1, f, f²`; each
list gives the value on one configuration of an orbit of the translation. -/
def minusY : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -1), (205, -1), (194, -1), (200, -1)], [(165, -1), (170, 1)], []]

/-- The partner `z` of the initial state at momentum `π`: a state of energy zero to which the
error maps `y` in first order. -/
def minusZ : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 1), (197, 2), (201, 1), (198, 1), (202, 2), (204, 1)], [], []]

/-- The vector `u` in the identity `3 E_0 y = 4 f z + (A - f X) u` at momentum `π`, proved in
`isCert_minusU1`. -/
def minusU1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (199, -9), (195, -1), (205, -3), (197, -2), (201, -1), (194, -9), (200, -3), (192,
      -1)], [(171, -4), (165, -12), (161, -4)], [(195, 8), (197, 8)]]

/-- The vector `u` in the identity `3 E_1 y = 4 f z + (A - f X) u` at momentum `π`, proved in
`isCert_minusU2`. -/
def minusU2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (199, 9), (195, -1), (205, 3), (197, -2), (201, -1), (194, 9), (200, 3), (192, -1)],
      [(171, -4), (165, 12), (161, -4)], [(195, 8), (197, 8)]]

/-- The vector `u` in the identity `3 f E_2 y = -2 f z + (A - f X) u` at momentum `π`, proved in
`isCert_minusU3`. -/
def minusU3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, -1), (197, -2), (201, -1), (192, -1)], [(167, 3), (171, 2), (161, 2), (162,
      3)], [(195, -4), (197, -4)]]

/-- The vector `u` in the identity `3 f E_3 y = 2 f z + (A - f X) u` at momentum `π`, proved in
`isCert_minusU4`. -/
def minusU4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, -1), (195, 1), (197, 2), (201, 1), (192, 1)], [(171, 1), (161, 1)], [(195, 4), (197, 4)]]

/-- The vector `u` in the identity `(1 + f²) E_0 z = 4 f y + (A - f X) u` at momentum `π`, proved
in `isCert_minusW1`. -/
def minusW1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -2), (195, 4), (205, -2), (201, -4), (194, 2), (200, 2)], [(167, 2), (171, 2), (161, 2),
      (162, 2)], []]

/-- The vector `u` in the identity `(1 + f²) E_1 z = 4 f y + (A - f X) u` at momentum `π`, proved
in `isCert_minusW2`. -/
def minusW2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -2), (195, -4), (205, -2), (201, 4), (194, 2), (200, 2)], [(167, -2), (171, -2), (161,
      -2), (162, -2)], []]

/-- The vector `u` in the identity `(4 f + 4 f³) E_2 z = -8 f y + (A - f X) u` at momentum `π`,
proved in `isCert_minusW3`. -/
def minusW3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (203, -2), (205, -3), (193, 6), (206, -6), (194, -3), (196, 2), (200, -3)], [(175,
      -1), (165, -6), (160, -1)], [(199, -2), (203, -2), (205, -6), (193, 6), (206, -6), (194, 6),
      (196, 2), (200, 2)]]

/-- The vector `u` in the identity `(4 f + 4 f³) E_3 z = 8 f y + (A - f X) u` at momentum `π`,
proved in `isCert_minusW4`. -/
def minusW4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (203, 2), (205, -3), (193, -6), (206, 6), (194, -3), (196, -2), (200, -3)], [(175,
      -1), (165, -6), (160, -1)], [(199, 6), (203, 2), (205, 2), (193, -6), (206, 6), (194, -2),
      (196, -2), (200, -6)]]

/-- `(A - f X) y = 0` for the initial state `y = minusY` at momentum `π`. -/
theorem isZeroMode_minusY : IsZeroMode (-1) minusY := by decide +kernel

/-- `(A - f X) z = 0` for the partner `z = minusZ` at momentum `π`. -/
theorem isZeroMode_minusZ : IsZeroMode (-1) minusZ := by decide +kernel

/-- `3 E_0 y = 4 f z + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusU1`. -/
theorem isCert_minusU1 : IsCert (-1) 0 ![3, 0, 0, 0] minusY ![0, 4, 0, 0] minusZ minusU1 := by
  decide +kernel

/-- `3 E_1 y = 4 f z + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusU2`. -/
theorem isCert_minusU2 : IsCert (-1) 1 ![3, 0, 0, 0] minusY ![0, 4, 0, 0] minusZ minusU2 := by
  decide +kernel

/-- `3 f E_2 y = -2 f z + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusU3`. -/
theorem isCert_minusU3 : IsCert (-1) 2 ![0, 3, 0, 0] minusY ![0, -2, 0, 0] minusZ minusU3 := by
  decide +kernel

/-- `3 f E_3 y = 2 f z + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusU4`. -/
theorem isCert_minusU4 : IsCert (-1) 3 ![0, 3, 0, 0] minusY ![0, 2, 0, 0] minusZ minusU4 := by
  decide +kernel

/-- `(1 + f²) E_0 z = 4 f y + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusW1`. -/
theorem isCert_minusW1 : IsCert (-1) 0 ![1, 0, 1, 0] minusZ ![0, 4, 0, 0] minusY minusW1 := by
  decide +kernel

/-- `(1 + f²) E_1 z = 4 f y + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusW2`. -/
theorem isCert_minusW2 : IsCert (-1) 1 ![1, 0, 1, 0] minusZ ![0, 4, 0, 0] minusY minusW2 := by
  decide +kernel

/-- `(4 f + 4 f³) E_2 z = -8 f y + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusW3`. -/
theorem isCert_minusW3 : IsCert (-1) 2 ![0, 4, 0, 4] minusZ ![0, -8, 0, 0] minusY minusW3 := by
  decide +kernel

/-- `(4 f + 4 f³) E_3 z = 8 f y + (A - f X) u` at momentum `π`, with `y = minusY`, `z = minusZ`,
`u = minusW4`. -/
theorem isCert_minusW4 : IsCert (-1) 3 ![0, 4, 0, 4] minusZ ![0, 8, 0, 0] minusY minusW4 := by
  decide +kernel

end Z2Staircase

end LGT

end
