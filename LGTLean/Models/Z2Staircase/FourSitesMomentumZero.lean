/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSitesCertificates

/-!
# Four sites: the certificates with the momentum `0`

The vectors with integer coefficients and the certificates of
`LGTLean/Models/Z2Staircase/FourSitesCertificates.lean` for the eigenvalue `1` of the translation.
They are written by the script `scripts/numerics/staircase_four_sites.py`. The
partner of the initial state is a combination of two vectors, for `c₃` and for `c₄`.
-/

noncomputable section

namespace LGT

namespace Z2Staircase

set_option maxRecDepth 4000

/-- `S^i` applied to the initial state, summed over `i` with the signs of the momentum. -/
def plusY : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -1), (205, 1), (194, 1), (200, -1)], [(165, -1), (170, 1)], []]

/-- The resonant partner of the initial state. -/
def plusZ3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (197, 1), (201, 1), (198, 1), (202, 1), (204, -2)], [], []]

/-- The resonant partner of the initial state. -/
def plusZ4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 1), (197, 1), (201, -2), (198, -2), (202, 1), (204, 1)], [], []]

/-- The dressing `u` of the certificate for the initial state. -/
def plusU1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (195, -2), (205, 1), (201, 2), (194, 3), (200, -1)], [(165, -4)], []]

/-- The dressing `u` of the certificate for the initial state. -/
def plusU2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, 3), (195, -2), (205, -1), (201, 2), (194, -3), (200, 1)], [(165, 4)], []]

/-- The dressing `u` of the certificate for the initial state. -/
def plusU3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, 1), (197, -2), (201, 1), (192, -1)], [(167, 3), (171, -2), (161, -2), (162,
      3)], [(195, 4), (197, -4)]]

/-- The dressing `u` of the certificate for the initial state. -/
def plusU4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, 1), (197, -2), (201, 1), (192, -1)], [(171, 1), (161, 1)], [(195, 4), (197,
      -4)]]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW31 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (201, 2)], [], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW32 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 2), (201, -2)], [], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW33 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, 1), (169, -1)], [(199, 1), (203, 1), (205, -1), (193, 1), (206, -1), (194, 1), (196,
      -1), (200, -1)], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW34 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, 1), (169, -1)], [(199, -1), (203, 1), (205, 1), (193, 1), (206, -1), (194, -1), (196,
      -1), (200, 1)], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW41 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, -2), (201, 2)], [], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW42 : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 2), (201, -2)], [], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW43 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, -1), (169, 1)], [(199, -1), (203, -1), (205, 1), (193, -1), (206, 1), (194, -1), (196,
      1), (200, 1)], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def plusW44 : Fin 3 → List (ℕ × ℤ) :=
  ![[(163, -1), (169, 1)], [(199, 1), (203, -1), (205, -1), (193, -1), (206, 1), (194, 1), (196,
      1), (200, -1)], []]

theorem isZeroMode_plusY : IsZeroMode 1 plusY := by decide +kernel

theorem isZeroMode_plusZ3 : IsZeroMode 1 plusZ3 := by decide +kernel

theorem isZeroMode_plusZ4 : IsZeroMode 1 plusZ4 := by decide +kernel

theorem isCert_plusU1 : IsCert 1 0 ![1, 0, 0, 0] plusY ![0, 0, 0, 0] plusY plusU1 := by
  decide +kernel

theorem isCert_plusU2 : IsCert 1 1 ![1, 0, 0, 0] plusY ![0, 0, 0, 0] plusY plusU2 := by
  decide +kernel

theorem isCert_plusU3 : IsCert 1 2 ![0, 3, 0, 0] plusY ![0, 2, 0, 0] plusZ3 plusU3 := by
  decide +kernel

theorem isCert_plusU4 : IsCert 1 3 ![0, 3, 0, 0] plusY ![0, 2, 0, 0] plusZ4 plusU4 := by
  decide +kernel

theorem isCert_plusW31 : IsCert 1 0 ![1, 0, 0, 0] plusZ3 ![0, 0, 0, 0] plusY plusW31 := by
  decide +kernel

theorem isCert_plusW32 : IsCert 1 1 ![1, 0, 0, 0] plusZ3 ![0, 0, 0, 0] plusY plusW32 := by
  decide +kernel

theorem isCert_plusW33 : IsCert 1 2 ![1, 0, 1, 0] plusZ3 ![2, 0, 0, 0] plusY plusW33 := by
  decide +kernel

theorem isCert_plusW34 : IsCert 1 3 ![2, 0, 2, 0] plusZ3 ![-2, 0, 0, 0] plusY plusW34 := by
  decide +kernel

theorem isCert_plusW41 : IsCert 1 0 ![1, 0, 0, 0] plusZ4 ![0, 0, 0, 0] plusY plusW41 := by
  decide +kernel

theorem isCert_plusW42 : IsCert 1 1 ![1, 0, 0, 0] plusZ4 ![0, 0, 0, 0] plusY plusW42 := by
  decide +kernel

theorem isCert_plusW43 : IsCert 1 2 ![2, 0, 2, 0] plusZ4 ![-2, 0, 0, 0] plusY plusW43 := by
  decide +kernel

theorem isCert_plusW44 : IsCert 1 3 ![1, 0, 1, 0] plusZ4 ![2, 0, 0, 0] plusY plusW44 := by
  decide +kernel

end Z2Staircase

end LGT

end
