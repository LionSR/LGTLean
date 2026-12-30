/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingConfinement
import LGTLean.Examples.Z2Square.Duality
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.PureGauge.WeakCouplingInformation

/-!
# The topological term of the `ℤ_N` theory at weak coupling on the open square lattice

Let `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` be the Hamiltonian of the `ℤ_N` gauge theory on
the open square lattice of `(m + 1) × (n + 1)` vertices, `N ≥ 2`, and let
`96 e |λ| ≤ 2 - 2 cos(2 π / N)`. Then the conditional mutual information `I(A : C | B)` of the parts
of the annulus of links around a box, `A` on the right, `C` on the left and `B` at the bottom and at
the top, is at least `log N - 4 ((N - 1) ε / 2)^{1/2} log(e N)`, with an explicit `ε` that is a
polynomial in the size of the box and `r` times `e^{-r/2}`, if the bottom and the top have at least
the distance `2 r` and the box is not nearer than `r + 1` to the left, the right and the upper
boundary (`LGT.AbelianDuality.exists_groundState_information_rectangle`). The size of the lattice
does not enter, and no gap is assumed.

On the open lattice every configuration of fluxes occurs, and every configuration without flux is a
pure gauge, for every abelian group (`LGT.AbelianDuality.flux_rectangle_surjective`,
`LGT.AbelianDuality.exists_gaugeAct_of_flux_rectangle_eq_one`), so that the general theorem
`LGT.AbelianDuality.exists_groundState_information` applies. It gives the same for other regions, in
particular for wider annuli.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AbelianDuality

variable {m n : ℕ}

/-- The links of the rectangle. -/
abbrev RectangleLink (m n : ℕ) : Type := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)

section Group

variable {G : Type*} [CommGroup G]

theorem flux_rectangle (g : RectangleLink m n → G) (p : Fin m × Fin n) :
    flux (Z2.rectanglePlaquettes m n) g p =
      g (Sum.inl (p.1, p.2.castSucc)) * g (Sum.inr (p.1.succ, p.2)) *
        (g (Sum.inl (p.1, p.2.succ)))⁻¹ * (g (Sum.inr (p.1.castSucc, p.2)))⁻¹ :=
  holonomy_rectanglePlaquette g p

/-- **Every configuration of fluxes occurs on the rectangle.** -/
theorem flux_rectangle_surjective :
    Function.Surjective (flux (G := G) (Z2.rectanglePlaquettes m n)) := by
  intro μ
  refine ⟨Sum.elim 1 fun e ↦ Z2.prefixProd (fun i ↦ μ (i, e.2)) e.1, funext fun p ↦ ?_⟩
  simp only [flux_rectangle, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_mul, inv_one, mul_one,
    Fin.val_succ, Fin.val_castSucc, Z2.prefixProd_succ]
  exact mul_inv_cancel_comm _ _

/-- **Every configuration without flux on the rectangle is a pure gauge.** -/
theorem exists_gaugeAct_of_flux_rectangle_eq_one (g : RectangleLink m n → G)
    (hg : flux (Z2.rectanglePlaquettes m n) g = 1) :
    ∃ k, g = GroupElement.gaugeAct (Λ := squareRectangle m n) k 1 := by
  let row : Fin (n + 1) → Fin m → G := fun b i ↦ g (Sum.inl (i, b))
  let col : Fin n → G := fun j ↦ g (Sum.inr (0, j))
  have hv : ∀ (j : Fin n) (a : Fin (m + 1)),
      Z2.prefixProd (row j.castSucc) a * g (Sum.inr (a, j)) =
        col j * Z2.prefixProd (row j.succ) a := by
    intro j a
    induction a using Fin.induction with
    | zero => simp [col]
    | succ i ih =>
      have h := congrFun hg (i, j)
      rw [flux_rectangle, Pi.one_apply, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      rw [Fin.val_succ, Z2.prefixProd_succ, Z2.prefixProd_succ, mul_assoc,
        show row j.castSucc i * g (Sum.inr (i.succ, j)) =
          g (Sum.inr (i.castSucc, j)) * row j.succ i from h, ← mul_assoc]
      rw [Fin.val_castSucc] at ih
      rw [ih, mul_assoc]
  refine ⟨fun x ↦ (Z2.prefixProd col x.2 * Z2.prefixProd (row x.2) x.1)⁻¹, funext fun e ↦ ?_⟩
  simp only [GroupElement.gaugeAct, Pi.one_apply, mul_one, inv_inv]
  rw [eq_inv_mul_iff_mul_eq]
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · change Z2.prefixProd col b * Z2.prefixProd (row b) i.castSucc * row b i =
      Z2.prefixProd col b * Z2.prefixProd (row b) i.succ
    rw [Fin.val_succ, Z2.prefixProd_succ, Fin.val_castSucc, mul_assoc]
  · change Z2.prefixProd col j.castSucc * Z2.prefixProd (row j.castSucc) a * g (Sum.inr (a, j)) =
      Z2.prefixProd col j.succ * Z2.prefixProd (row j.succ) a
    rw [mul_assoc, hv, Fin.val_succ, Z2.prefixProd_succ, Fin.val_castSucc, mul_assoc]

end Group

/-! ### The plaquettes at a link -/

theorem mem_plaquettesAt_inl {i : Fin m} {b : Fin (n + 1)} {p : Fin m × Fin n} :
    p ∈ plaquettesAt (Z2.rectanglePlaquettes m n) (Sum.inl (i, b)) ↔
      p.1 = i ∧ (p.2.castSucc = b ∨ p.2.succ = b) := by
  simp only [plaquettesAt, rectanglePlaquette, Lattice.Path.links, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq,
    false_or, or_false, Finset.notMem_empty]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

theorem mem_plaquettesAt_inr {a : Fin (m + 1)} {j : Fin n} {p : Fin m × Fin n} :
    p ∈ plaquettesAt (Z2.rectanglePlaquettes m n) (Sum.inr (a, j)) ↔
      p.2 = j ∧ (p.1.castSucc = a ∨ p.1.succ = a) := by
  simp only [plaquettesAt, rectanglePlaquette, Lattice.Path.links, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_insert, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
    false_or, or_false, Finset.notMem_empty]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

/-- The distance of two plaquettes: the length of a shortest path from one to the other. -/
def plaquetteDist (p q : Fin m × Fin n) : ℕ := Nat.dist p.1 q.1 + Nat.dist p.2 q.2

theorem plaquetteDist_le_add_one (p : Fin m × Fin n) (e : RectangleLink m n)
    (p₁ : Fin m × Fin n) (h₁ : p₁ ∈ plaquettesAt (Z2.rectanglePlaquettes m n) e)
    (p₂ : Fin m × Fin n) (h₂ : p₂ ∈ plaquettesAt (Z2.rectanglePlaquettes m n) e) :
    plaquetteDist p p₁ ≤ plaquetteDist p p₂ + 1 := by
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · rw [mem_plaquettesAt_inl] at h₁ h₂
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    simp only [plaquetteDist, Nat.dist]
    omega
  · rw [mem_plaquettesAt_inr] at h₁ h₂
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    simp only [plaquetteDist, Nat.dist]
    omega

theorem card_plaquettesAt_le (e : RectangleLink m n) :
    (plaquettesAt (Z2.rectanglePlaquettes m n) e).card ≤ 2 := by
  by_contra! h
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · rw [mem_plaquettesAt_inl] at h₁ h₂ h₃
    simp only [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
    omega
  · rw [mem_plaquettesAt_inr] at h₁ h₂ h₃
    simp only [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
    omega

/-! ### The `ℤ_N` theory -/

section ZMod

variable {N : ℕ}

/-- The electric energy `-λ (X + X†)` of a link of the `ℤ_N` theory. -/
def znKernel (N : ℕ) (lam : ℝ) (h : Multiplicative (ZMod N)) : ℂ :=
  -(lam : ℂ) * ((if h = .ofAdd 1 then 1 else 0) + if h = .ofAdd (-1) then 1 else 0)

/-- The magnetic energy `W + W† = 2 cos(2 π a / N)` of a plaquette with the flux `a`. -/
def znPotential (N : ℕ) (a : Multiplicative (ZMod N)) : ℝ :=
  2 * Real.cos (2 * Real.pi / N * a.toAdd.val)

/-- The energy of a flux. -/
def znGap (N : ℕ) : ℝ := 2 - 2 * Real.cos (2 * Real.pi / N)

theorem znGap_pos (hN : 2 ≤ N) : 0 < znGap N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h : Real.cos (2 * Real.pi / N) < Real.cos 0 := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  rw [Real.cos_zero] at h
  unfold znGap
  linarith

variable [NeZero N]

theorem znPotential_add_le (a : Multiplicative (ZMod N)) (ha : a ≠ 1) :
    znPotential N a + znGap N ≤ znPotential N 1 := by
  have h2 := StrongCoupling.cos_val_le (N := N) (a := a.toAdd) fun h ↦
    ha (Multiplicative.toAdd.injective h)
  simp only [znPotential, znGap, toAdd_one, ZMod.val_zero, Nat.cast_zero, mul_zero, Real.cos_zero]
  linarith

theorem sum_norm_znKernel_le (lam : ℝ) : ∑ h, ‖znKernel N lam h‖ ≤ 2 * |lam| := by
  have h1 (h : Multiplicative (ZMod N)) : ‖znKernel N lam h‖ ≤
      |lam| * ((if h = .ofAdd 1 then 1 else 0) + if h = .ofAdd (-1) then 1 else 0) := by
    rw [znKernel, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (abs_nonneg _)
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun h _ ↦ h1 h).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **Weak coupling of the `ℤ_N` theory on the rectangle**: `96 e |λ| ≤ 2 - 2 cos(2 π / N)`. -/
theorem isWeaklyCoupled_rectangle (hN : 2 ≤ N) {lam : ℝ}
    (hlam : 96 * Real.exp 1 * |lam| ≤ znGap N) :
    IsWeaklyCoupled (Z2.rectanglePlaquettes m n) (znKernel N lam) (fun _ ↦ znPotential N)
      (znGap N) 2 4 where
  inv g := by
    have h1 : (g⁻¹ = Multiplicative.ofAdd (1 : ZMod N)) ↔ g = .ofAdd (-1) := by
      rw [inv_eq_iff_eq_inv, ofAdd_neg]
    have h2 : (g⁻¹ = Multiplicative.ofAdd (-1 : ZMod N)) ↔ g = .ofAdd 1 := by
      rw [inv_eq_iff_eq_inv, ofAdd_neg, inv_inv]
    simp only [znKernel, h1, h2, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
      map_add, apply_ite (starRingEnd ℂ), map_one, map_zero]
    rw [add_comm]
  pos := znGap_pos hN
  add_le _ a ha := znPotential_add_le a ha
  card_plaquettes_le := card_plaquettesAt_le
  card_links_le p := (card_links_rectanglePlaquette p).le
  two_le_left := le_rfl
  two_le_right := by norm_num
  weak := by
    have h1 := sum_norm_znKernel_le (N := N) lam
    rw [Real.sq_sqrt zero_le_two]
    calc 2 * Real.exp 1 * (2 * ∑ h, ‖znKernel N lam h‖) * (4 : ℕ) * ((2 : ℕ) + 1) ≤
        2 * Real.exp 1 * (2 * (2 * |lam|)) * (4 : ℕ) * ((2 : ℕ) + 1) := by gcongr
      _ = 96 * Real.exp 1 * |lam| := by push_cast; ring
      _ ≤ _ := hlam

end ZMod

/-! ### Paths on the rectangle -/

private theorem exists_row (b : Fin (n + 1)) : ∀ (t : ℕ) (a a' : Fin (m + 1)),
    (a' : ℕ) = a + t → ∃ p : (squareRectangle m n).Path (a, b) (a', b), p.length = t ∧
      ∀ e ∈ p.links, ∃ i : Fin m, e = Sum.inl (i, b) ∧ (a : ℕ) ≤ i ∧ (i : ℕ) < a'
  | 0, a, a', h => by
    obtain rfl : a' = a := Fin.ext h
    exact ⟨.nil _, rfl, fun e he ↦ by simp [Lattice.Path.links] at he⟩
  | t + 1, a, a', h => by
    have h1 : (a : ℕ) < m := by omega
    obtain ⟨i, rfl⟩ : ∃ i : Fin m, a = i.castSucc := ⟨⟨a, h1⟩, rfl⟩
    obtain ⟨p, hp, hp'⟩ := exists_row b t i.succ a' (by simp at h ⊢; omega)
    refine ⟨.forward (Sum.inl (i, b)) p, congrArg (· + 1) hp, fun e he ↦ ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨i, rfl, le_rfl, by simp at h ⊢; omega⟩
    · obtain ⟨i', h2, h3, h4⟩ := hp' e he
      exact ⟨i', h2, by simp at h3 ⊢; omega, h4⟩

private theorem exists_column (a : Fin (m + 1)) : ∀ (t : ℕ) (b b' : Fin (n + 1)),
    (b' : ℕ) = b + t → ∃ p : (squareRectangle m n).Path (a, b) (a, b'), p.length = t ∧
      ∀ e ∈ p.links, ∃ j : Fin n, e = Sum.inr (a, j) ∧ (b : ℕ) ≤ j ∧ (j : ℕ) < b'
  | 0, b, b', h => by
    obtain rfl : b' = b := Fin.ext h
    exact ⟨.nil _, rfl, fun e he ↦ by simp [Lattice.Path.links] at he⟩
  | t + 1, b, b', h => by
    have h1 : (b : ℕ) < n := by omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, b = j.castSucc := ⟨⟨b, h1⟩, rfl⟩
    obtain ⟨p, hp, hp'⟩ := exists_column a t j.succ b' (by simp at h ⊢; omega)
    refine ⟨.forward (Sum.inr (a, j)) p, congrArg (· + 1) hp, fun e he ↦ ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact ⟨j, rfl, le_rfl, by simp at h ⊢; omega⟩
    · obtain ⟨j', h2, h3, h4⟩ := hp' e he
      exact ⟨j', h2, by simp at h3 ⊢; omega, h4⟩

/-! ### The annulus around a box -/

variable (m n) in
/-- The box of the vertices `(a, b)` with `a₀ ≤ a ≤ a₀ + l` and `b₀ ≤ b ≤ b₀ + h`. -/
def box (a₀ l b₀ h : ℕ) : Finset (Fin (m + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun v ↦ (a₀ ≤ v.1 ∧ v.1 ≤ a₀ + l) ∧ b₀ ≤ v.2 ∧ v.2 ≤ b₀ + h

variable (m n) in
/-- The links that enter the box on the left. -/
def boxLeft (a₀ b₀ h : ℕ) : Finset (RectangleLink m n) :=
  (Finset.univ.filter fun e : Fin m × Fin (n + 1) ↦
    (e.1 : ℕ) + 1 = a₀ ∧ b₀ ≤ e.2 ∧ e.2 ≤ b₀ + h).disjSum ∅

variable (m n) in
/-- The links that leave the box on the right. -/
def boxRight (a₀ l b₀ h : ℕ) : Finset (RectangleLink m n) :=
  (Finset.univ.filter fun e : Fin m × Fin (n + 1) ↦
    (e.1 : ℕ) = a₀ + l ∧ b₀ ≤ e.2 ∧ e.2 ≤ b₀ + h).disjSum ∅

variable (m n) in
/-- The links at the bottom and at the top of the box. -/
def boxCaps (a₀ l b₀ h : ℕ) : Finset (RectangleLink m n) :=
  (∅ : Finset (Fin m × Fin (n + 1))).disjSum (Finset.univ.filter fun e : Fin (m + 1) × Fin n ↦
    (a₀ ≤ e.1 ∧ e.1 ≤ a₀ + l) ∧ ((e.2 : ℕ) + 1 = b₀ ∨ (e.2 : ℕ) = b₀ + h))

variable (m n) in
/-- The plaquettes with a link at the bottom or at the top of the box. -/
private def capPlaquettes (a₀ l b₀ h : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p ↦ (a₀ ≤ (p.1 : ℕ) + 1 ∧ p.1 ≤ a₀ + l) ∧
    ((p.2 : ℕ) + 1 = b₀ ∨ (p.2 : ℕ) = b₀ + h)

private theorem card_capPlaquettes_le {a₀ l b₀ h : ℕ} (ha : 1 ≤ a₀) :
    (capPlaquettes m n a₀ l b₀ h).card ≤ 2 * (l + 2) := by
  have h1 : (capPlaquettes m n a₀ l b₀ h).card ≤
      ((Finset.Icc (a₀ - 1) (a₀ + l)) ×ˢ ({b₀ - 1, b₀ + h} : Finset ℕ)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1 : ℕ), (p.2 : ℕ))) (fun p hp ↦ ?_)
      fun p _ p' _ h ↦ ?_
    · have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  refine h1.trans ?_
  rw [Finset.card_product, Nat.card_Icc, mul_comm]
  exact Nat.mul_le_mul Finset.card_le_two (by omega)

section Box

variable {a₀ l b₀ h : ℕ}

theorem inl_mem_boxLeft {i : Fin m} {b : Fin (n + 1)} :
    Sum.inl (i, b) ∈ boxLeft m n a₀ b₀ h ↔ (i : ℕ) + 1 = a₀ ∧ b₀ ≤ b ∧ b ≤ b₀ + h := by
  simp [boxLeft]

theorem inr_notMem_boxLeft {e : Fin (m + 1) × Fin n} :
    Sum.inr e ∉ boxLeft m n a₀ b₀ h := by simp [boxLeft]

private theorem inl_mem_boxRight {i : Fin m} {b : Fin (n + 1)} :
    Sum.inl (i, b) ∈ boxRight m n a₀ l b₀ h ↔ (i : ℕ) = a₀ + l ∧ b₀ ≤ b ∧ b ≤ b₀ + h := by
  simp [boxRight]

private theorem inr_notMem_boxRight {e : Fin (m + 1) × Fin n} :
    Sum.inr e ∉ boxRight m n a₀ l b₀ h := by simp [boxRight]

private theorem inr_mem_boxCaps {a : Fin (m + 1)} {j : Fin n} :
    Sum.inr (a, j) ∈ boxCaps m n a₀ l b₀ h ↔
      (a₀ ≤ a ∧ a ≤ a₀ + l) ∧ ((j : ℕ) + 1 = b₀ ∨ (j : ℕ) = b₀ + h) := by
  simp [boxCaps]

private theorem inl_notMem_boxCaps {e : Fin m × Fin (n + 1)} :
    Sum.inl e ∉ boxCaps m n a₀ l b₀ h := by simp [boxCaps]

private theorem mem_box {v : Fin (m + 1) × Fin (n + 1)} :
    v ∈ box m n a₀ l b₀ h ↔ (a₀ ≤ v.1 ∧ v.1 ≤ a₀ + l) ∧ b₀ ≤ v.2 ∧ v.2 ≤ b₀ + h := by
  simp [box]

/-- The three sets contain the links between the box and its complement. -/
theorem crossing_box_subset : (squareRectangle m n).crossing (box m n a₀ l b₀ h) ⊆
    boxRight m n a₀ l b₀ h ∪ boxCaps m n a₀ l b₀ h ∪ boxLeft m n a₀ b₀ h := by
  intro e he
  rw [Lattice.mem_crossing, mem_box, mem_box] at he
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · simp only [Fin.val_castSucc, Fin.val_succ] at he
    simp only [Finset.mem_union, inl_mem_boxRight, inl_mem_boxLeft, inl_notMem_boxCaps, or_false]
    omega
  · simp only [Fin.val_castSucc, Fin.val_succ] at he
    simp only [Finset.mem_union, inr_mem_boxCaps, inr_notMem_boxLeft, inr_notMem_boxRight,
      false_or, or_false]
    omega

theorem disjoint_boxRight_boxCaps :
    Disjoint (boxRight m n a₀ l b₀ h) (boxCaps m n a₀ l b₀ h) := by
  refine Finset.disjoint_left.2 fun e h1 h2 ↦ ?_
  rcases e with e | e
  exacts [inl_notMem_boxCaps h2, inr_notMem_boxRight h1]

theorem disjoint_boxCaps_boxLeft :
    Disjoint (boxCaps m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) := by
  refine Finset.disjoint_left.2 fun e h1 h2 ↦ ?_
  rcases e with e | e
  exacts [inl_notMem_boxCaps h1, inr_notMem_boxLeft h2]

theorem disjoint_boxRight_boxLeft :
    Disjoint (boxRight m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) := by
  refine Finset.disjoint_left.2 fun e h1 h2 ↦ ?_
  rcases e with ⟨i, b⟩ | e
  · rw [inl_mem_boxRight] at h1
    rw [inl_mem_boxLeft] at h2
    omega
  · exact inr_notMem_boxRight h1

private theorem disjoint_links_boxCaps {p : Fin m × Fin n}
    (hp : p ∉ capPlaquettes m n a₀ l b₀ h) :
    Disjoint (Z2.rectanglePlaquettes m n p).2.links (boxCaps m n a₀ l b₀ h) := by
  refine Finset.disjoint_left.2 fun e h1 h2 ↦ hp ?_
  have h3 : p ∈ plaquettesAt (Z2.rectanglePlaquettes m n) e :=
    Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩
  rcases e with e | ⟨a, j⟩
  · exact (inl_notMem_boxCaps h2).elim
  · rw [mem_plaquettesAt_inr] at h3
    rw [inr_mem_boxCaps] at h2
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h3
    refine Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩
    omega

private theorem holonomy_lineConfig_eq_one {G : Type*} [Group G] {p : Fin m × Fin n}
    (hp : p ∉ capPlaquettes m n a₀ l b₀ h) (z : Subgroup.center G) :
    (Z2.rectanglePlaquettes m n p).2.holonomy (GroupElement.lineConfig (squareRectangle m n)
      (box m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) z) = 1 := by
  have h1 (e) : GroupElement.lineConfig (squareRectangle m n) (box m n a₀ l b₀ h)
      (boxLeft m n a₀ b₀ h) z (Sum.inr e) = 1 := ite_eq_right inr_notMem_boxLeft
  have h2 (i : Fin m) (b : Fin (n + 1)) : GroupElement.lineConfig (squareRectangle m n)
      (box m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) z (Sum.inl (i, b)) =
        if (i : ℕ) + 1 = a₀ ∧ b₀ ≤ b ∧ b ≤ b₀ + h then z⁻¹ else 1 := by
    rw [GroupElement.lineConfig]
    refine if_ctx_congr inl_mem_boxLeft (fun h3 ↦ ?_) fun _ ↦ rfl
    have h4 : (i.castSucc, b) ∉ box m n a₀ l b₀ h := fun h4 ↦ by
      rw [mem_box] at h4
      simp only [Fin.val_castSucc] at h4
      omega
    have h5 : (i.succ, b) ∈ box m n a₀ l b₀ h := by
      rw [mem_box]
      simp only [Fin.val_succ]
      omega
    rw [GroupElement.loopConfig]
    simp only [h4, h5, ite_true, ite_false, one_mul]
  refine (holonomy_rectanglePlaquette _ p).trans ?_
  rw [h1, h1, h2, h2, mul_one, inv_one, mul_one]
  have h3 : ((p.1 : ℕ) + 1 = a₀ ∧ b₀ ≤ (p.2.castSucc : ℕ) ∧ (p.2.castSucc : ℕ) ≤ b₀ + h) ↔
      ((p.1 : ℕ) + 1 = a₀ ∧ b₀ ≤ (p.2.succ : ℕ) ∧ (p.2.succ : ℕ) ≤ b₀ + h) := by
    have h4 : ¬ _ := fun h4 ↦ hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h4⟩)
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [h3]
  exact mul_inv_cancel _

/-- The ends of the 't Hooft line on the left side are at the height of the bottom and the top. -/
theorem lineEnds_subset {G : Type*} [Group G] [DecidableEq G] {z : Subgroup.center G}
    {p : Fin m × Fin n} (hp : p ∈ GroupElement.lineEnds (Z2.rectanglePlaquettes m n)
      (box m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) z) :
    (p.2 : ℕ) + 1 = b₀ ∨ (p.2 : ℕ) = b₀ + h := by
  by_contra h1
  exact (Finset.mem_filter.1 hp).2 (holonomy_lineConfig_eq_one
    (fun h2 ↦ h1 (Finset.mem_filter.1 h2).2.2) z)

/-- A loop around the top of the box, that crosses its left and its right side once. -/
private theorem exists_loop {r : ℕ} (hr : 0 < r) (ha : r + 1 ≤ a₀) (hm : a₀ + l + r + 1 ≤ m)
    (hh : 2 * r ≤ h) (hn : b₀ + h + r + 1 ≤ n) :
    ∃ (x y : Fin (m + 1) × Fin (n + 1)) (p : (squareRectangle m n).Path x y)
      (q : (squareRectangle m n).Path y x), x ∈ box m n a₀ l b₀ h ∧ y ∉ box m n a₀ l b₀ h ∧
      Disjoint p.links (boxRight m n a₀ l b₀ h ∪ boxCaps m n a₀ l b₀ h) ∧
      Disjoint q.links (boxCaps m n a₀ l b₀ h ∪ boxLeft m n a₀ b₀ h) ∧
      (p.append q).length = 2 * (l + h + 2 * r + 3) ∧
      ∀ e ∈ (p.append q).links, ∀ p₁ ∈ plaquettesAt (Z2.rectanglePlaquettes m n) e,
        ∀ p₂ ∈ capPlaquettes m n a₀ l b₀ h, r ≤ plaquetteDist p₁ p₂ := by
  -- the coordinates
  let xl : Fin (m + 1) := ⟨a₀ - 1 - r, by omega⟩
  let x₁ : Fin (m + 1) := ⟨a₀ - 1, by omega⟩
  let x₂ : Fin (m + 1) := ⟨a₀, by omega⟩
  let xr : Fin (m + 1) := ⟨a₀ + l + 1 + r, by omega⟩
  let y₁ : Fin (n + 1) := ⟨b₀ + r, by omega⟩
  let y₂ : Fin (n + 1) := ⟨b₀ + h + 1 + r, by omega⟩
  obtain ⟨p₁, hp₁, hl₁⟩ := exists_row (m := m) y₁ 1 x₁ x₂ (by simp [x₁, x₂]; omega)
  obtain ⟨p₂, hp₂, hl₂⟩ := exists_row (m := m) y₁ r xl x₁ (by simp [x₁, xl]; omega)
  obtain ⟨p₃, hp₃, hl₃⟩ := exists_column (n := n) xl (h + 1) y₁ y₂ (by simp [y₁, y₂]; omega)
  obtain ⟨p₄, hp₄, hl₄⟩ := exists_row (m := m) y₂ (l + 2 + 2 * r) xl xr (by simp [xl, xr]; omega)
  obtain ⟨p₅, hp₅, hl₅⟩ := exists_column (n := n) xr (h + 1) y₁ y₂ (by simp [y₁, y₂]; omega)
  obtain ⟨p₆, hp₆, hl₆⟩ := exists_row (m := m) y₁ (l + 1 + r) x₂ xr (by simp [x₂, xr]; omega)
  set q := p₂.reverse.append (p₃.append (p₄.append (p₅.reverse.append p₆.reverse))) with hq
  have hql {e} (he : e ∈ q.links) : e ∈ p₂.links ∨ e ∈ p₃.links ∨ e ∈ p₄.links ∨ e ∈ p₅.links ∨
      e ∈ p₆.links := by
    simpa [hq, Lattice.Path.links_append, Lattice.Path.links_reverse] using he
  refine ⟨(x₂, y₁), (x₁, y₁), p₁.reverse, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_box]; simp [x₂, y₁]; omega
  · rw [mem_box]; simp [x₁, y₁]; omega
  · refine Finset.disjoint_left.2 fun e he he' ↦ ?_
    rw [Lattice.Path.links_reverse] at he
    obtain ⟨i, rfl, h1, h2⟩ := hl₁ e he
    simp only [Finset.mem_union, inl_mem_boxRight, inl_notMem_boxCaps, or_false] at he'
    simp only [x₂] at h2
    omega
  · refine Finset.disjoint_left.2 fun e he he' ↦ ?_
    rcases hql he with he | he | he | he | he
    · obtain ⟨i, rfl, h1, h2⟩ := hl₂ e he
      simp only [Finset.mem_union, inl_mem_boxLeft, inl_notMem_boxCaps, false_or] at he'
      simp only [x₁] at h2
      omega
    · obtain ⟨j, rfl, h1, h2⟩ := hl₃ e he
      simp only [Finset.mem_union, inr_mem_boxCaps, inr_notMem_boxLeft, or_false, xl] at he'
      omega
    · obtain ⟨i, rfl, h1, h2⟩ := hl₄ e he
      simp only [Finset.mem_union, inl_mem_boxLeft, inl_notMem_boxCaps, false_or, y₂] at he'
      omega
    · obtain ⟨j, rfl, h1, h2⟩ := hl₅ e he
      simp only [Finset.mem_union, inr_mem_boxCaps, inr_notMem_boxLeft, or_false, xr] at he'
      omega
    · obtain ⟨i, rfl, h1, h2⟩ := hl₆ e he
      simp only [Finset.mem_union, inl_mem_boxLeft, inl_notMem_boxCaps, false_or] at he'
      simp only [x₂] at h1
      omega
  · simp only [hq, Lattice.Path.length_append, Lattice.Path.length_reverse, hp₁, hp₂, hp₃, hp₄,
      hp₅, hp₆]
    omega
  · intro e he p' hp' p'' hp''
    rw [Lattice.Path.links_append, Finset.mem_union, Lattice.Path.links_reverse] at he
    have h0 := (Finset.mem_filter.1 hp'').2
    simp only [plaquetteDist, Nat.dist]
    rcases he with he | he
    · obtain ⟨i, rfl, h1, h2⟩ := hl₁ e he
      rw [mem_plaquettesAt_inl] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, y₁] at hp'
      omega
    rcases hql he with he | he | he | he | he
    · obtain ⟨i, rfl, h1, h2⟩ := hl₂ e he
      rw [mem_plaquettesAt_inl] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, y₁] at hp'
      omega
    · obtain ⟨j, rfl, h1, h2⟩ := hl₃ e he
      rw [mem_plaquettesAt_inr] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, xl] at hp'
      omega
    · obtain ⟨i, rfl, h1, h2⟩ := hl₄ e he
      rw [mem_plaquettesAt_inl] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, y₂] at hp'
      omega
    · obtain ⟨j, rfl, h1, h2⟩ := hl₅ e he
      rw [mem_plaquettesAt_inr] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, xr] at hp'
      omega
    · obtain ⟨i, rfl, h1, h2⟩ := hl₆ e he
      rw [mem_plaquettesAt_inl] at hp'
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, y₁] at hp'
      omega

end Box

/-- The bound `ε = 16 (l + h + 2 r + 3) (1 + 2 (l + 2) r) e^{-r/2}`. -/
def boxBound (l h r : ℕ) : ℝ :=
  16 * (l + h + 2 * r + 3) * (1 + 2 * (l + 2) * r) * Real.exp (-r / 2)

/-- **The topological term of the `ℤ_N` theory at weak coupling, uniformly in the volume.** Let
`N ≥ 2` and `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` on the open square lattice of
`(m + 1) × (n + 1)` vertices, with `96 e |λ| ≤ Δ_N`, `Δ_N = 2 - 2 cos(2 π / N)`. There is a
gauge-invariant ground state `Ω`, unique among the gauge-invariant states, with the gap `2 Δ_N / 3`,
and with the following property. Take a box of `(l + 1) × (h + 1)` vertices. Let `A` and `C` be the
links that leave it on the right and on the left, and `B` those that leave it at the bottom and at
the top. Let `r ≥ 1`, let `h ≥ 2 r`, and let the box have at least the distance `r + 1` from the
left, the right and the upper boundary of the lattice; it may touch the lower one. Put
`ε = 16 (l + h + 2 r + 3) (1 + 2 (l + 2) r) e^{-r/2}` (`LGT.AbelianDuality.boxBound`). Then
`|⟨Ω, K T_C(z) Ω⟩| ≤ ε ‖K‖` for all operators `K` on `B` and `z ≠ 1`, with `T_C(z)` the 't Hooft
line on `C`, and `I(A : C | B) ≥ log N - 4 ((N - 1) ε / 2)^{1/2} log(e N)`. -/
theorem exists_groundState_information_rectangle (m n : ℕ) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {lam : ℝ} (hlam : 96 * Real.exp 1 * |lam| ≤ znGap N) :
    ∃ (Ω : EuclideanSpace ℂ (Config fun _ : RectangleLink m n ↦ Multiplicative (ZMod N)))
      (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ (k : Fin (m + 1) × Fin (n + 1) → Multiplicative (ZMod N))
        (g : RectangleLink m n → Multiplicative (ZMod N)),
        Ω (GroupElement.gaugeAct (Λ := squareRectangle m n) k g) = Ω g) ∧
      GroupElement.hilbertHamiltonian (znKernel N lam) (fun g : RectangleLink m n → _ ↦
        ∑ p, (znPotential N ((rectanglePlaquette p).holonomy g) : ℂ)) Ω = (E₀ : ℂ) • Ω ∧
      (∀ ψ : EuclideanSpace ℂ (Config fun _ : RectangleLink m n ↦ Multiplicative (ZMod N)),
        (∀ (k : Fin (m + 1) × Fin (n + 1) → Multiplicative (ZMod N))
          (g : RectangleLink m n → Multiplicative (ZMod N)),
          ψ (GroupElement.gaugeAct (Λ := squareRectangle m n) k g) = ψ g) → ψ ≠ 0 →
        ∀ μ : ℂ, GroupElement.hilbertHamiltonian (znKernel N lam) (fun g : RectangleLink m n → _ ↦
          ∑ p, (znPotential N ((rectanglePlaquette p).holonomy g) : ℂ)) ψ = μ • ψ →
          ((∃ a : ℂ, ψ = a • Ω) ∧ μ = E₀) ∨ ∃ s : ℝ, μ = s ∧ E₀ + 2 * znGap N / 3 ≤ s) ∧
      ∀ a₀ l b₀ h r : ℕ, 0 < r → r + 1 ≤ a₀ → a₀ + l + r + 1 ≤ m → 2 * r ≤ h →
        b₀ + h + r + 1 ≤ n →
        (∀ z : Subgroup.center (Multiplicative (ZMod N)), z ≠ 1 →
          ∀ K : Matrix (RegionConfig (fun _ : RectangleLink m n ↦ Multiplicative (ZMod N))
              (boxCaps m n a₀ l b₀ h))
            (RegionConfig (fun _ : RectangleLink m n ↦ Multiplicative (ZMod N))
              (boxCaps m n a₀ l b₀ h)) ℂ,
          ‖⟪Ω, toEuclideanLin (place (boxCaps m n a₀ l b₀ h) K) (toEuclideanLin
            (place (boxLeft m n a₀ b₀ h) (GroupElement.shiftMatrix (boxLeft m n a₀ b₀ h) fun e ↦
              (GroupElement.loopConfig (squareRectangle m n) (box m n a₀ l b₀ h) z e :
                Multiplicative (ZMod N)))) Ω)⟫_ℂ‖ ≤ boxBound l h r * ‖K‖) ∧
        Real.log N - 4 * √((N - 1) * boxBound l h r / 2) * Real.log (Real.exp 1 * N) ≤
          conditionalMutualInformation (fun _ : RectangleLink m n ↦ Multiplicative (ZMod N)) Ω
            (boxRight m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) (boxCaps m n a₀ l b₀ h) := by
  obtain ⟨Ω, E₀, h1, h2, h3, h4, h5⟩ := exists_groundState_information (Λ := squareRectangle m n)
    (isWeaklyCoupled_rectangle (m := m) (n := n) hN hlam) flux_rectangle_surjective
    exists_gaugeAct_of_flux_rectangle_eq_one (dist := plaquetteDist)
    (fun p ↦ by simp [plaquetteDist]) plaquetteDist_le_add_one
  refine ⟨Ω, E₀, h1, h2, h3, fun ψ hψ hψ0 μ hμ ↦ ?_, fun a₀ l b₀ h r hr ha hm hh hn ↦ ?_⟩
  · rcases h4 ψ hψ hψ0 μ hμ with h6 | ⟨s, hs, h6⟩
    · exact .inl h6
    · refine .inr ⟨s, hs, le_trans (le_of_eq ?_) h6⟩
      push_cast
      ring
  · obtain ⟨x, y, p, q, hx, hy, hp, hq, hlen, hdist⟩ := exists_loop hr ha hm hh hn
    obtain ⟨h11, h6⟩ := h5 disjoint_boxRight_boxCaps disjoint_boxRight_boxLeft
      disjoint_boxCaps_boxLeft crossing_box_subset hx hy p q hp hq (capPlaquettes m n a₀ l b₀ h)
      (fun _ ↦ disjoint_links_boxCaps) (fun _ hp z ↦ holonomy_lineConfig_eq_one hp z) r hr
      hdist
    rw [Fintype.card_multiplicative, ZMod.card, hlen] at h6
    rw [hlen] at h11
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h7 : 0 ≤ Real.log (Real.exp 1 * N) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hN1)
    have h8 : ((capPlaquettes m n a₀ l b₀ h).card : ℝ) ≤ 2 * (l + 2) := by
      exact_mod_cast card_capPlaquettes_le (m := m) (n := n) (by omega)
    have h9 : lineBound (2 * (l + h + 2 * r + 3)) (capPlaquettes m n a₀ l b₀ h).card r ≤
        boxBound l h r := by
      rw [lineBound, boxBound]
      push_cast
      rw [← mul_assoc 8 2, show (8 : ℝ) * 2 = 16 by norm_num]
      gcongr
    have h10 : (0 : ℝ) ≤ N - 1 := by linarith
    refine ⟨fun z hz K ↦ (h11 z hz K).trans
      (mul_le_mul_of_nonneg_right h9 (norm_nonneg _)), le_trans ?_ h6⟩
    gcongr

end AbelianDuality

end LGT

end
