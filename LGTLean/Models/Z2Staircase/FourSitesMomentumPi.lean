/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.FourSitesCertificates

/-!
# Four sites: the certificates with the momentum `π`

The vectors with integer coefficients and the certificates of
`LGTLean/Models/Z2Staircase/FourSitesCertificates.lean` for the eigenvalue `-1` of the translation.
They are written by the script `scripts/numerics/staircase_four_sites.py`. The
partner of the initial state is one vector, up to a factor.
-/

noncomputable section

namespace LGT

namespace Z2Staircase

set_option maxRecDepth 4000

/-- `S^i` applied to the initial state, summed over `i` with the signs of the momentum. -/
def minusY : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -1), (205, -1), (194, -1), (200, -1)], [(165, -1), (170, 1)], []]

/-- The resonant partner of the initial state. -/
def minusZ : Fin 3 → List (ℕ × ℤ) :=
  ![[(195, 1), (197, 2), (201, 1), (198, 1), (202, 2), (204, 1)], [], []]

/-- The dressing `u` of the certificate for the initial state. -/
def minusU1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (199, -9), (195, -1), (205, -3), (197, -2), (201, -1), (194, -9), (200, -3), (192,
      -1)], [(171, -4), (165, -12), (161, -4)], [(195, 8), (197, 8)]]

/-- The dressing `u` of the certificate for the initial state. -/
def minusU2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (199, 9), (195, -1), (205, 3), (197, -2), (201, -1), (194, 9), (200, 3), (192, -1)],
      [(171, -4), (165, 12), (161, -4)], [(195, 8), (197, 8)]]

/-- The dressing `u` of the certificate for the initial state. -/
def minusU3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, 1), (195, -1), (197, -2), (201, -1), (192, -1)], [(167, 3), (171, 2), (161, 2), (162,
      3)], [(195, -4), (197, -4)]]

/-- The dressing `u` of the certificate for the initial state. -/
def minusU4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(207, -1), (195, 1), (197, 2), (201, 1), (192, 1)], [(171, 1), (161, 1)], [(195, 4), (197, 4)]]

/-- The dressing `w` of the certificate for the resonant partner. -/
def minusW1 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -2), (195, 4), (205, -2), (201, -4), (194, 2), (200, 2)], [(167, 2), (171, 2), (161, 2),
      (162, 2)], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def minusW2 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -2), (195, -4), (205, -2), (201, 4), (194, 2), (200, 2)], [(167, -2), (171, -2), (161,
      -2), (162, -2)], []]

/-- The dressing `w` of the certificate for the resonant partner. -/
def minusW3 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (203, -2), (205, -3), (193, 6), (206, -6), (194, -3), (196, 2), (200, -3)], [(175,
      -1), (165, -6), (160, -1)], [(199, -2), (203, -2), (205, -6), (193, 6), (206, -6), (194, 6),
      (196, 2), (200, 2)]]

/-- The dressing `w` of the certificate for the resonant partner. -/
def minusW4 : Fin 3 → List (ℕ × ℤ) :=
  ![[(199, -3), (203, 2), (205, -3), (193, -6), (206, 6), (194, -3), (196, -2), (200, -3)], [(175,
      -1), (165, -6), (160, -1)], [(199, 6), (203, 2), (205, 2), (193, -6), (206, 6), (194, -2),
      (196, -2), (200, -6)]]

theorem isZeroMode_minusY : IsZeroMode (-1) minusY := by decide +kernel

theorem isZeroMode_minusZ : IsZeroMode (-1) minusZ := by decide +kernel

theorem isCert_minusU1 : IsCert (-1) 0 ![3, 0, 0, 0] minusY ![0, 4, 0, 0] minusZ minusU1 := by
  decide +kernel

theorem isCert_minusU2 : IsCert (-1) 1 ![3, 0, 0, 0] minusY ![0, 4, 0, 0] minusZ minusU2 := by
  decide +kernel

theorem isCert_minusU3 : IsCert (-1) 2 ![0, 3, 0, 0] minusY ![0, -2, 0, 0] minusZ minusU3 := by
  decide +kernel

theorem isCert_minusU4 : IsCert (-1) 3 ![0, 3, 0, 0] minusY ![0, 2, 0, 0] minusZ minusU4 := by
  decide +kernel

theorem isCert_minusW1 : IsCert (-1) 0 ![1, 0, 1, 0] minusZ ![0, 4, 0, 0] minusY minusW1 := by
  decide +kernel

theorem isCert_minusW2 : IsCert (-1) 1 ![1, 0, 1, 0] minusZ ![0, 4, 0, 0] minusY minusW2 := by
  decide +kernel

theorem isCert_minusW3 : IsCert (-1) 2 ![0, 4, 0, 4] minusZ ![0, -8, 0, 0] minusY minusW3 := by
  decide +kernel

theorem isCert_minusW4 : IsCert (-1) 3 ![0, 4, 0, 4] minusZ ![0, 8, 0, 0] minusY minusW4 := by
  decide +kernel

end Z2Staircase

end LGT

end
