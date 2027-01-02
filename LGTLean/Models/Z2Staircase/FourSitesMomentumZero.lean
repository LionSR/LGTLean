/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSitesCertificates

/-!
# Integer certificates for the first-order resonance on four sites: momentum `0`

Setting: the `ℤ₂` gauge theory with hard-core matter on a ring of `L = 4` sites and links, with
the Hamiltonian `H₀ = J_a (A - f X)`, where `A` is the hopping term, `X = ∑_j τˣ_{j,j+1}` and
`f = J_f / J_a`. Let `E_0, …, E_3` be the four parts of the gauge-breaking error (`errorAct`),
with the coefficients `c₁, …, c₄`. A vector is a polynomial `v₀ + f v₁ + f² v₂` in `f` with
integer vectors `v_i`, and it has the eigenvalue `1` under the translation by one site. It is
given by three lists of pairs `(k, c)`, one for each `v_i`: the value `c` is taken on the
configuration with the binary code `k` (`code`), which represents its orbit under the translation
(`orbitN`).

The initial state `y` and its partners `z₃` and `z₄`, which belong to the error terms with `c₃`
and `c₄`, are annihilated by `A - f X` (`IsZeroMode`). The theorem `isCert_…` with the error `E_i`
states one of the identities

* `U1`, `U2`: `E_i y = (A - f X) u` for `i = 0, 1`;
* `U3`, `U4`: `3 f E_2 y = 2 f z₃ + (A - f X) u` and `3 f E_3 y = 2 f z₄ + (A - f X) u`;
* `W31`, `W32`, `W41`, `W42`: `E_i z_j = (A - f X) u` for `i = 0, 1` and `j = 3, 4`;
* `W33`, `W44`: `(1 + f²) E_2 z₃ = 2 y + (A - f X) u` and `(1 + f²) E_3 z₄ = 2 y + (A - f X) u`;
* `W34`, `W43`: `2 (1 + f²) E_3 z₃ = -2 y + (A - f X) u` and
  `2 (1 + f²) E_2 z₄ = -2 y + (A - f X) u`,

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

/-- The component `y` with momentum `0` of the initial state, as coefficients of `1, f, f²`; each
list gives the value on one configuration of an orbit of the translation. -/
def plusY : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -1), (205, 1), (194, 1), (200, -1)], [(165, -1), (170, 1)], []]

/-- The partner `z₃` of the initial state at momentum `0`: the state of energy zero to which the
error term `E_2`, with the coefficient `c₃`, maps `y` in first order. -/
def plusZ3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (197, 1), (201, 1), (198, 1), (202, 1), (204, -2)], [], []]

/-- The partner `z₄` of the initial state at momentum `0`: the state of energy zero to which the
error term `E_3`, with the coefficient `c₄`, maps `y` in first order. -/
def plusZ4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 1), (197, 1), (201, -2), (198, -2), (202, 1), (204, 1)], [], []]

/-- The vector `u` in the identity `E_0 y = (A - f X) u` at momentum `0`, proved in
`isCert_plusU1`. -/
def plusU1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (195, -2), (205, 1), (201, 2), (194, 3), (200, -1)], [(165, -4)], []]

/-- The vector `u` in the identity `E_1 y = (A - f X) u` at momentum `0`, proved in
`isCert_plusU2`. -/
def plusU2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, 3), (195, -2), (205, -1), (201, 2), (194, -3), (200, 1)], [(165, 4)], []]

/-- The vector `u` in the identity `3 f E_2 y = 2 f z₃ + (A - f X) u` at momentum `0`, proved in
`isCert_plusU3`. -/
def plusU3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, 1), (197, -2), (201, 1), (192, -1)], [(167, 3), (171, -2), (161, -2), (162,
      3)], [(195, 4), (197, -4)]]

/-- The vector `u` in the identity `3 f E_3 y = 2 f z₄ + (A - f X) u` at momentum `0`, proved in
`isCert_plusU4`. -/
def plusU4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, 1), (197, -2), (201, 1), (192, -1)], [(171, 1), (161, 1)], [(195, 4), (197,
      -4)]]

/-- The vector `u` in the identity `E_0 z₃ = (A - f X) u` at momentum `0`, proved in
`isCert_plusW31`. -/
def plusW31 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (201, 2)], [], []]

/-- The vector `u` in the identity `E_1 z₃ = (A - f X) u` at momentum `0`, proved in
`isCert_plusW32`. -/
def plusW32 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 2), (201, -2)], [], []]

/-- The vector `u` in the identity `(1 + f²) E_2 z₃ = 2 y + (A - f X) u` at momentum `0`, proved
in `isCert_plusW33`. -/
def plusW33 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, 1), (169, -1)], [(199, 1), (203, 1), (205, -1), (193, 1), (206, -1), (194, 1), (196,
      -1), (200, -1)], []]

/-- The vector `u` in the identity `2 (1 + f²) E_3 z₃ = -2 y + (A - f X) u` at momentum `0`,
proved in `isCert_plusW34`. -/
def plusW34 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, 1), (169, -1)], [(199, -1), (203, 1), (205, 1), (193, 1), (206, -1), (194, -1), (196,
      -1), (200, 1)], []]

/-- The vector `u` in the identity `E_0 z₄ = (A - f X) u` at momentum `0`, proved in
`isCert_plusW41`. -/
def plusW41 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (201, 2)], [], []]

/-- The vector `u` in the identity `E_1 z₄ = (A - f X) u` at momentum `0`, proved in
`isCert_plusW42`. -/
def plusW42 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 2), (201, -2)], [], []]

/-- The vector `u` in the identity `2 (1 + f²) E_2 z₄ = -2 y + (A - f X) u` at momentum `0`,
proved in `isCert_plusW43`. -/
def plusW43 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, -1), (169, 1)], [(199, -1), (203, -1), (205, 1), (193, -1), (206, 1), (194, -1), (196,
      1), (200, 1)], []]

/-- The vector `u` in the identity `(1 + f²) E_3 z₄ = 2 y + (A - f X) u` at momentum `0`, proved
in `isCert_plusW44`. -/
def plusW44 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, -1), (169, 1)], [(199, 1), (203, -1), (205, -1), (193, -1), (206, 1), (194, 1), (196,
      1), (200, -1)], []]

/-- `(A - f X) y = 0` for the initial state `y = plusY` at momentum `0`. -/
theorem isZeroMode_plusY : IsZeroMode 1 plusY := by decide +kernel

/-- `(A - f X) z₃ = 0` for the partner `z₃ = plusZ3` at momentum `0`. -/
theorem isZeroMode_plusZ3 : IsZeroMode 1 plusZ3 := by decide +kernel

/-- `(A - f X) z₄ = 0` for the partner `z₄ = plusZ4` at momentum `0`. -/
theorem isZeroMode_plusZ4 : IsZeroMode 1 plusZ4 := by decide +kernel

/-- `E_0 y = (A - f X) u` at momentum `0`, with `y = plusY`, `u = plusU1`. -/
theorem isCert_plusU1 : IsCert 1 0 ![1, 0, 0, 0] plusY ![0, 0, 0, 0] plusY plusU1 := by
  decide +kernel

/-- `E_1 y = (A - f X) u` at momentum `0`, with `y = plusY`, `u = plusU2`. -/
theorem isCert_plusU2 : IsCert 1 1 ![1, 0, 0, 0] plusY ![0, 0, 0, 0] plusY plusU2 := by
  decide +kernel

/-- `3 f E_2 y = 2 f z₃ + (A - f X) u` at momentum `0`, with `y = plusY`, `z₃ = plusZ3`,
`u = plusU3`. -/
theorem isCert_plusU3 : IsCert 1 2 ![0, 3, 0, 0] plusY ![0, 2, 0, 0] plusZ3 plusU3 := by
  decide +kernel

/-- `3 f E_3 y = 2 f z₄ + (A - f X) u` at momentum `0`, with `y = plusY`, `z₄ = plusZ4`,
`u = plusU4`. -/
theorem isCert_plusU4 : IsCert 1 3 ![0, 3, 0, 0] plusY ![0, 2, 0, 0] plusZ4 plusU4 := by
  decide +kernel

/-- `E_0 z₃ = (A - f X) u` at momentum `0`, with `y = plusY`, `z₃ = plusZ3`, `u = plusW31`. -/
theorem isCert_plusW31 : IsCert 1 0 ![1, 0, 0, 0] plusZ3 ![0, 0, 0, 0] plusY plusW31 := by
  decide +kernel

/-- `E_1 z₃ = (A - f X) u` at momentum `0`, with `y = plusY`, `z₃ = plusZ3`, `u = plusW32`. -/
theorem isCert_plusW32 : IsCert 1 1 ![1, 0, 0, 0] plusZ3 ![0, 0, 0, 0] plusY plusW32 := by
  decide +kernel

/-- `(1 + f²) E_2 z₃ = 2 y + (A - f X) u` at momentum `0`, with `y = plusY`, `z₃ = plusZ3`,
`u = plusW33`. -/
theorem isCert_plusW33 : IsCert 1 2 ![1, 0, 1, 0] plusZ3 ![2, 0, 0, 0] plusY plusW33 := by
  decide +kernel

/-- `2 (1 + f²) E_3 z₃ = -2 y + (A - f X) u` at momentum `0`, with `y = plusY`, `z₃ = plusZ3`,
`u = plusW34`. -/
theorem isCert_plusW34 : IsCert 1 3 ![2, 0, 2, 0] plusZ3 ![-2, 0, 0, 0] plusY plusW34 := by
  decide +kernel

/-- `E_0 z₄ = (A - f X) u` at momentum `0`, with `y = plusY`, `z₄ = plusZ4`, `u = plusW41`. -/
theorem isCert_plusW41 : IsCert 1 0 ![1, 0, 0, 0] plusZ4 ![0, 0, 0, 0] plusY plusW41 := by
  decide +kernel

/-- `E_1 z₄ = (A - f X) u` at momentum `0`, with `y = plusY`, `z₄ = plusZ4`, `u = plusW42`. -/
theorem isCert_plusW42 : IsCert 1 1 ![1, 0, 0, 0] plusZ4 ![0, 0, 0, 0] plusY plusW42 := by
  decide +kernel

/-- `2 (1 + f²) E_2 z₄ = -2 y + (A - f X) u` at momentum `0`, with `y = plusY`, `z₄ = plusZ4`,
`u = plusW43`. -/
theorem isCert_plusW43 : IsCert 1 2 ![2, 0, 2, 0] plusZ4 ![-2, 0, 0, 0] plusY plusW43 := by
  decide +kernel

/-- `(1 + f²) E_3 z₄ = 2 y + (A - f X) u` at momentum `0`, with `y = plusY`, `z₄ = plusZ4`,
`u = plusW44`. -/
theorem isCert_plusW44 : IsCert 1 3 ![1, 0, 1, 0] plusZ4 ![2, 0, 0, 0] plusY plusW44 := by
  decide +kernel

end Z2Staircase

end LGT

end
