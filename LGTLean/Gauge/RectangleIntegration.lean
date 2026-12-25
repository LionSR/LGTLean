/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConvolutionPower

/-!
# Integration over the links inside a rectangle of plaquettes

Consider a rectangle of `(m + 1) × (n + 1)` plaquettes of the square lattice, a finite gauge group
`G`, and a class function `w` on `G`, the Boltzmann factor of a plaquette. The sum over all the
links inside the rectangle of the product of `w(U_p)` over its plaquettes depends on the links of
its boundary through the holonomy around the rectangle only, and is
```
|G|^{number of inner links} w^{*(n+1)(m+1)}(holonomy),
```
a convolution power of `w` with one factor for each plaquette (`sum_rectangle_eq_convPow`).

The columns of the rectangle are indexed by `i : Fin (m + 1)` and the rows by `j : Fin (n + 1)`.
The vertical links are oriented upwards, the horizontal ones to the right. Inside column `i` there
are the `n` horizontal links `h i`, between the bottom link `c i` and the top link `d i`. Between
the columns there are the `m` vertical lines `V`, between the left side `L` and the right side `R`.
The holonomies start at the lower right corner and run clockwise.

Source: A. A. Migdal, *Recursion equations in gauge field theories*, Sov. Phys. JETP 42 (1975) 413.

## Main statements

* `LGT.RectangleIntegration.sum_column_eq_convPow` — one column.
* `LGT.RectangleIntegration.sum_rectangle_eq_convPow` — the rectangle.
-/

open Finset

namespace LGT.RectangleIntegration

open ConvolutionPower

variable {G : Type*} [Group G]

/-- The holonomy of a line of links. -/
def line {n : ℕ} (u : Fin n → G) : G :=
  (List.ofFn u).prod

theorem line_succ {n : ℕ} (u : Fin (n + 1) → G) : line u = u 0 * line fun i ↦ u i.succ := by
  rw [line, List.ofFn_succ, List.prod_cons, line]

theorem line_one (u : Fin 1 → G) : line u = u 0 := by
  simp [line]

variable [Fintype G]

/-- The holonomy of a line of independent uniformly distributed links is uniformly distributed. -/
theorem sum_line (n : ℕ) (F : G → ℝ) :
    ∑ u : Fin (n + 1) → G, F (line u) = (Fintype.card G : ℝ) ^ n * ∑ g, F g := by
  induction n generalizing F with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) G).symm.sum_comp]
    simp [line]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1 + 1) ↦ G).sum_comp, Fintype.sum_prod_type]
    have h : ∀ g : G, ∑ u : Fin (n + 1) → G,
        F (line ((Fin.consEquiv fun _ : Fin (n + 1 + 1) ↦ G) (g, u))) =
          (Fintype.card G : ℝ) ^ n * ∑ x, F x := fun g ↦ by
      have h' : ∑ x, F (g * x) = ∑ x, F x := Equiv.sum_comp (Equiv.mulLeft g) F
      rw [← h', ← ih fun x ↦ F (g * x)]
      refine sum_congr rfl fun u _ ↦ congrArg F ?_
      rw [line_succ]
      rfl
    rw [sum_congr rfl fun g _ ↦ h g, sum_const, card_univ, nsmul_eq_mul, pow_succ]
    ring

/-- The sum over several lines of a function of their holonomies. -/
theorem sum_lines (n m : ℕ) (Φ : (Fin m → G) → ℝ) :
    ∑ V : Fin m → Fin (n + 1) → G, Φ (fun i ↦ line (V i)) =
      ((Fintype.card G : ℝ) ^ n) ^ m * ∑ g, Φ g := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique, Fintype.sum_unique, pow_zero, one_mul]
    exact congrArg Φ (Subsingleton.elim _ _)
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ (Fin (n + 1) → G)).sum_comp,
      ← (Fin.consEquiv fun _ : Fin (m + 1) ↦ G).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have h : ∀ v : Fin (n + 1) → G, ∑ V : Fin m → Fin (n + 1) → G,
        Φ (fun i ↦ line ((Fin.cons v V : Fin (m + 1) → Fin (n + 1) → G) i)) =
          ((Fintype.card G : ℝ) ^ n) ^ m *
            ∑ g : Fin m → G, Φ (Fin.cons (line v) g : Fin (m + 1) → G) := fun v ↦ by
      rw [← ih fun g ↦ Φ (Fin.cons (line v) g : Fin (m + 1) → G)]
      refine sum_congr rfl fun V _ ↦ congrArg Φ (funext fun i ↦ ?_)
      cases i using Fin.cases <;> simp
    refine (sum_congr rfl fun v _ ↦ h v).trans ?_
    rw [← mul_sum, sum_line n fun x ↦ ∑ g : Fin m → G, Φ (Fin.cons x g : Fin (m + 1) → G),
      ← mul_assoc, ← pow_succ]
    rfl

variable [DecidableEq G]

/-- **One column.** The sum over the `n` horizontal links inside a column of `n + 1` plaquettes,
with the vertical links `u` on its left and `v` on its right, the bottom link `x` and the top link
`y`. -/
theorem sum_column_eq_convPow {w : G → ℝ} (hw : ∀ g h, w (h * g * h⁻¹) = w g) (n : ℕ)
    (u v : Fin (n + 1) → G) (x y : G) :
    ∑ t : Fin n → G, ∏ j : Fin (n + 1),
        w (((Fin.cons x t : Fin (n + 1) → G) j)⁻¹ * u j * (Fin.snoc t y : Fin (n + 1) → G) j *
          (v j)⁻¹) =
      (Fintype.card G : ℝ) ^ n * convPow w (n + 1) (x⁻¹ * line u * y * (line v)⁻¹) := by
  induction n generalizing x with
  | zero => simp [convPow_one, Fin.snoc, line_one]
  | succ n ih =>
    have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ G).sum_comp, Fintype.sum_prod_type]
    have hsum : ∀ z : G, ∑ t : Fin n → G, ∏ j : Fin (n + 1 + 1),
        w (((Fin.cons x (Fin.cons z t : Fin (n + 1) → G) : Fin (n + 1 + 1) → G) j)⁻¹ * u j *
          (Fin.snoc (Fin.cons z t : Fin (n + 1) → G) y : Fin (n + 1 + 1) → G) j * (v j)⁻¹) =
        (Fintype.card G : ℝ) ^ n * (w (x⁻¹ * u 0 * z * (v 0)⁻¹) *
          convPow w (n + 1) (z⁻¹ * line (fun j ↦ u j.succ) * y *
            (line fun j ↦ v j.succ)⁻¹)) := by
      intro z
      rw [mul_left_comm, ← ih (fun j ↦ u j.succ) (fun j ↦ v j.succ) z, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    refine (sum_congr rfl fun z _ ↦ hsum z).trans ?_
    have hshift : ∑ z, w (x⁻¹ * u 0 * z * (v 0)⁻¹) *
        convPow w (n + 1) (z⁻¹ * line (fun j ↦ u j.succ) * y * (line fun j ↦ v j.succ)⁻¹) =
        ∑ z, w z * convPow w (n + 1) (z⁻¹ * (x⁻¹ * line u * y * (line v)⁻¹)) := by
      rw [← Equiv.sum_comp ((Equiv.mulLeft (x⁻¹ * u 0)).trans (Equiv.mulRight (v 0)⁻¹)) fun z ↦
        w z * convPow w (n + 1) (z⁻¹ * (x⁻¹ * line u * y * (line v)⁻¹))]
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
      rw [← convPow_conj hw (n + 1) (z⁻¹ * line (fun j ↦ u j.succ) * y *
        (line fun j ↦ v j.succ)⁻¹) (v 0), line_succ u, line_succ v]
      congr 2
      group
    rw [← mul_sum, hshift, convPow_succ w (n + 1), conv, pow_succ]
    field_simp

/-- The holonomy of the plaquette in column `i` and row `j`. -/
def plaquette {m n : ℕ} (c d : Fin (m + 1) → G) (L R : Fin (n + 1) → G)
    (h : Fin (m + 1) → Fin n → G) (V : Fin m → Fin (n + 1) → G) (i : Fin (m + 1))
    (j : Fin (n + 1)) : G :=
  ((Fin.cons (c i) (h i) : Fin (n + 1) → G) j)⁻¹ *
    (Fin.cons L V : Fin (m + 1) → Fin (n + 1) → G) i j *
      (Fin.snoc (h i) (d i) : Fin (n + 1) → G) j *
        ((Fin.snoc V R : Fin (m + 1) → Fin (n + 1) → G) i j)⁻¹

/-- The holonomy around the rectangle: the left side upwards, the top to the right, the right side
downwards and the bottom to the left. -/
def boundaryHolonomy {m n : ℕ} (c d : Fin (m + 1) → G) (L R : Fin (n + 1) → G) : G :=
  line L * line d * (line R)⁻¹ * (line c)⁻¹

/-- **Integration over the links inside a rectangle.** The sum over the horizontal links `h` and the
vertical links `V` inside a rectangle of `(m + 1) × (n + 1)` plaquettes is a constant times the
convolution power of `w` with one factor for each plaquette, at the holonomy of the boundary. -/
theorem sum_rectangle_eq_convPow {w : G → ℝ} (hw : ∀ g h, w (h * g * h⁻¹) = w g) (m n : ℕ)
    (c d : Fin (m + 1) → G) (L R : Fin (n + 1) → G) :
    ∑ s : (Fin (m + 1) → Fin n → G) × (Fin m → Fin (n + 1) → G),
        ∏ i, ∏ j, w (plaquette c d L R s.1 s.2 i j) =
      (Fintype.card G : ℝ) ^ (n * (m + 1) + (n + 1) * m) *
        convPow w ((n + 1) * (m + 1)) (boundaryHolonomy c d L R) := by
  set φ := convPow w (n + 1) with hφ
  have hφc : ∀ g h, φ (h * g * h⁻¹) = φ g := convPow_conj hw (n + 1)
  -- the horizontal links of each column
  have hcol : ∀ V : Fin m → Fin (n + 1) → G,
      ∑ h : Fin (m + 1) → Fin n → G, ∏ i, ∏ j, w (plaquette c d L R h V i j) =
        ((Fintype.card G : ℝ) ^ n) ^ (m + 1) *
          ∏ i, φ (((Fin.cons (line L)⁻¹ (fun k ↦ (line (V k))⁻¹) : Fin (m + 1) → G) i)⁻¹ *
            d i * (Fin.snoc (fun k ↦ (line (V k))⁻¹) (line R)⁻¹ : Fin (m + 1) → G) i *
              (c i)⁻¹) := by
    intro V
    have hprod := (prod_univ_sum (fun _ : Fin (m + 1) ↦ (univ : Finset (Fin n → G)))
      fun i t ↦ ∏ j, w (((Fin.cons (c i) t : Fin (n + 1) → G) j)⁻¹ *
        (Fin.cons L V : Fin (m + 1) → Fin (n + 1) → G) i j *
          (Fin.snoc t (d i) : Fin (n + 1) → G) j *
            ((Fin.snoc V R : Fin (m + 1) → Fin (n + 1) → G) i j)⁻¹)).symm
    rw [Fintype.piFinset_univ] at hprod
    refine hprod.trans ?_
    rw [prod_congr rfl fun i _ ↦ sum_column_eq_convPow hw n _ _ (c i) (d i), prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin]
    refine congrArg _ (prod_congr rfl fun i _ ↦ ?_)
    have hL : ((Fin.cons (line L)⁻¹ (fun k ↦ (line (V k))⁻¹) : Fin (m + 1) → G) i)⁻¹ =
        line ((Fin.cons L V : Fin (m + 1) → Fin (n + 1) → G) i) := by
      cases i using Fin.cases <;> simp
    have hR : (Fin.snoc (fun k ↦ (line (V k))⁻¹) (line R)⁻¹ : Fin (m + 1) → G) i =
        (line ((Fin.snoc V R : Fin (m + 1) → Fin (n + 1) → G) i))⁻¹ := by
      cases i using Fin.lastCases <;> simp
    rw [hL, hR, ← hφ, ← hφc _ (c i)]
    congr 1
    group
  -- the vertical lines between the columns, in terms of their inverse holonomies
  have hline := sum_lines n m fun g ↦
    ∏ i, φ (((Fin.cons (line L)⁻¹ (fun k ↦ (g k)⁻¹) : Fin (m + 1) → G) i)⁻¹ * d i *
      (Fin.snoc (fun k ↦ (g k)⁻¹) (line R)⁻¹ : Fin (m + 1) → G) i * (c i)⁻¹)
  have hinv : ∑ g : Fin m → G,
      ∏ i, φ (((Fin.cons (line L)⁻¹ (fun k ↦ (g k)⁻¹) : Fin (m + 1) → G) i)⁻¹ * d i *
        (Fin.snoc (fun k ↦ (g k)⁻¹) (line R)⁻¹ : Fin (m + 1) → G) i * (c i)⁻¹) =
      ∑ g : Fin m → G, ∏ i, φ (((Fin.cons (line L)⁻¹ g : Fin (m + 1) → G) i)⁻¹ * d i *
        (Fin.snoc g (line R)⁻¹ : Fin (m + 1) → G) i * (c i)⁻¹) :=
    Equiv.sum_comp (Equiv.inv (Fin m → G)) fun g ↦
      ∏ i, φ (((Fin.cons (line L)⁻¹ g : Fin (m + 1) → G) i)⁻¹ * d i *
        (Fin.snoc g (line R)⁻¹ : Fin (m + 1) → G) i * (c i)⁻¹)
  rw [Fintype.sum_prod_type_right, sum_congr rfl fun V _ ↦ hcol V, ← mul_sum, hline, hinv,
    sum_column_eq_convPow hφc m d c, hφ, convPow_convPow, inv_inv, boundaryHolonomy]
  ring

end LGT.RectangleIntegration
