/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionCharge
import LGTLean.Realization.FermionFockBasis
import LGTLean.Realization.FermionGaussian.Covariance

/-!
# The square of a fermion bilinear in states with fixed occupations of the sites

For fermions `ψ_{x,α}` on sites `x` with flavours `α`, a matrix `f` on the pairs `(x, α)` and a
vector `Ψ` that is an eigenvector of the number of fermions of every site, only two kinds of terms
of `⟨(ψ† f ψ)²⟩` remain: with the parts `B_{xy} = Σ_{αβ} ψ†_{x,α} f_{xα,yβ} ψ_{y,β}`,
`⟨(ψ† f ψ)²⟩ = Σ_{x,y} ⟨B_{xx} B_{yy}⟩ + Σ_{x ≠ y} ⟨B_{xy} B_{yx}⟩`.
The two sums overlap at `x = y`, which is counted in the first one only.

For two flavours, one fermion on every site and a definite total `S^z`, both sums are given by the
spin correlations `⟨S^z_x⟩`, `⟨S^z_x S^z_y⟩` and `⟨S^+_x S^-_y⟩`. This is the expectation value of
the electric energy in a reference state of the Heisenberg model.

**Local fix (exchange terms):** the source prints the terms of the second sum for all `x`, `y`, and
omits `-2 Σ_x ⟨S^z_x⟩ |f_{x1,x2}|²`, which arises when `⟨S^-_x S^+_y⟩` is written as
`⟨S^+_y S^-_x⟩`. For `f = 1` the printed value is too small by twice the
number of fermions of the first flavour. See `docs/paper-gaps/bec23_heisenberg_exchange.tex`.

Source: Bender, Emonts and Cirac, arXiv:2304.05916, lines 885–905.

## Main definitions

* `LGT.FermionFock.sitePart` — the part `f_{xy}` of a matrix.
* `LGT.FermionFock.siteNumber`, `LGT.FermionFock.totalSpinZ` — the number of fermions of a site and
  the total `S^z`.
* `LGT.FermionFock.flavourOp`, `LGT.FermionFock.spinZ` — the operators `ψ†_{x,α} ψ_{x,β}` and
  `S^z_x`.
* `LGT.FermionFock.directTerm`, `LGT.FermionFock.exchangeTerm` — the two summands of the source.

## Main results

* `LGT.FermionFock.fockInner_oneBody_left` — the adjoint of `ψ† f ψ` is `ψ† f† ψ`.
* `LGT.FermionFock.expect_eq_zero_of_charge` — an operator that changes a conserved number has no
  expectation value.
* `LGT.FermionFock.expect_oneBody_mul_oneBody` — **the two kinds of terms**.
* `LGT.FermionFock.expect_oneBody_mul_self_spin` — **the value in terms of spin correlations**.
* `LGT.FermionFock.printed_sub_expect`, `LGT.FermionFock.printed_sub_expect_one`,
  `LGT.FermionFock.exists_printed_ne` — the printed sum.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

section General

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The adjoint of `ψ† f ψ` is `ψ† f† ψ`.** -/
theorem fockInner_oneBody_left (f : Matrix m m ℂ) (u v : Fock m) :
    fockInner m (oneBody f u) v = fockInner m u (oneBody fᴴ v) := by
  simp only [oneBody_apply, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_sum,
    map_smul, map_smulₛₗ, fockInner_cdag_left, fockInner_c_left, conjTranspose_apply]
  exact Finset.sum_comm

theorem oneBody_diagonal_mul_sub (w : m → ℂ) (f : Matrix m m ℂ) {q : ℂ}
    (hf : ∀ i j, f i j ≠ 0 → w i - w j = q) :
    oneBody (diagonal w) * oneBody f - oneBody f * oneBody (diagonal w) = q • oneBody f := by
  rw [oneBody_mul_oneBody_sub, ← map_smul]
  congr 1
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : f i j = 0
  · simp [h]
  · rw [← hf i j h]; ring

/-- **An operator that changes a conserved number has no expectation value**: if `Ψ` is an
eigenvector of `N = Σ_i w_i n_i`, with real `w` and eigenvalue, and `[N, K] = q K` with `q ≠ 0`,
then `⟨K⟩ = 0`. -/
theorem expect_eq_zero_of_charge {w : m → ℂ} (hw : star w = w) {Ψ : Fock m} {ν : ℂ}
    (hν : star ν = ν) (hΨ : oneBody (diagonal w) Ψ = ν • Ψ) {K : Module.End ℂ (Fock m)} {q : ℂ}
    (hK : oneBody (diagonal w) * K - K * oneBody (diagonal w) = q • K) (hq : q ≠ 0) :
    expect Ψ K = 0 := by
  have h1 : fockInner m Ψ (oneBody (diagonal w) (K Ψ)) = ν * fockInner m Ψ (K Ψ) := by
    have h := fockInner_oneBody_left (diagonal w) Ψ (K Ψ)
    rw [diagonal_conjTranspose, hw, hΨ, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h]
    exact congrArg (· * _) hν
  have h2 := congrArg (fockInner m Ψ) (LinearMap.congr_fun hK Ψ)
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΨ, map_smul, map_sub, map_smul,
    h1, smul_eq_mul, sub_self, LinearMap.smul_apply, map_smul, smul_eq_mul] at h2
  rw [expect_apply, (mul_eq_zero.mp h2.symm).resolve_left hq, zero_div]

theorem oneBody_diagonal_basis {m : Type*} [Fintype m] [LinearOrder m] (w : m → ℂ) (s : Finset m) :
    oneBody (diagonal w) (basis m s) = (∑ i ∈ s, w i) • basis m s := by
  have h : oneBody (diagonal w) = ∑ a, w a • number a := by
    rw [oneBody_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [diagonal_apply_ne _ hb.symm, zero_smul])
      (by simp), diagonal_apply_eq]
    rfl
  simp only [h, LinearMap.sum_apply, LinearMap.smul_apply, number_basis, smul_ite, smul_zero,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_smul]

/-- A set of occupied modes gives a common eigenvector of the operators `Σ_i w_i n_i`. -/
theorem exists_occupied (s : Finset m) :
    ∃ v : Fock m, v ≠ 0 ∧ ∀ w : m → ℂ, oneBody (diagonal w) v = (∑ i ∈ s, w i) • v := by
  let o : LinearOrder m := LinearOrder.lift' (Fintype.equivFin m) (Fintype.equivFin m).injective
  refine ⟨@basis m _ o s, (@basis m _ o).ne_zero s, fun w ↦ ?_⟩
  convert @oneBody_diagonal_basis m _ o w s

omit [Fintype m] in
/-- `ψ†_i ψ_j ψ†_j ψ_i = n_i - n_i n_j` for `i ≠ j`. -/
theorem hop_mul_hop_self {i j : m} (h : i ≠ j) :
    cdag i * c j * (cdag j * c i) = cdag i * c i - cdag i * c i * (cdag j * c j) := by
  have h2 : c j * cdag j = (1 : Module.End ℂ (Fock m)) - cdag j * c j := by
    rw [eq_sub_iff_add_eq, c_cdag]
    simp
  have h3 : c j * c i = -(c i * c j) := eq_neg_of_add_eq_zero_left (c_c _ _)
  have h4 : cdag j * c i = -(c i * cdag j) := eq_neg_of_add_eq_zero_right (c_cdag_of_ne h)
  calc cdag i * c j * (cdag j * c i) = cdag i * (c j * cdag j) * c i := by simp only [mul_assoc]
    _ = cdag i * c i - cdag i * (cdag j * (c j * c i)) := by rw [h2]; noncomm_ring
    _ = cdag i * c i - cdag i * (-(cdag j * c i) * c j) := by rw [h3]; noncomm_ring
    _ = _ := by rw [h4, neg_neg]; simp only [mul_assoc]

/-- The commutator with `N` of a product of two operators of definite charge. -/
theorem charge_mul {R : Type*} [Ring R] [Algebra ℂ R] {N K L : R} {p q : ℂ}
    (hK : N * K - K * N = p • K) (hL : N * L - L * N = q • L) :
    N * (K * L) - K * L * N = (p + q) • (K * L) := by
  have h : N * (K * L) - K * L * N = (N * K - K * N) * L + K * (N * L - L * N) := by noncomm_ring
  rw [h, hK, hL, smul_mul_assoc, mul_smul_comm, add_smul]

end General

/-! ### Modes on sites -/

variable {V : Type*} [Fintype V] [DecidableEq V] {m : Type*} [Fintype m] [DecidableEq m] (p : m → V)

/-- The part of the matrix `f` between the sites `x` and `y`, for modes `i` on the sites `p i`. -/
def sitePart (f : Matrix m m ℂ) (x y : V) : Matrix m m ℂ :=
  of fun i j ↦ if p i = x ∧ p j = y then f i j else 0

omit [Fintype m] [DecidableEq m] in
theorem sum_sitePart (f : Matrix m m ℂ) : ∑ x, ∑ y, sitePart p f x y = f := by
  ext i j
  simp only [Matrix.sum_apply, sitePart, of_apply, ite_and]
  simp

/-- The number `Σ_{p i = x} ψ†_i ψ_i` of the fermions of the site `x`. -/
def siteNumber (x : V) : Module.End ℂ (Fock m) :=
  oneBody (diagonal fun i ↦ if p i = x then 1 else 0)

omit [Fintype V] in
theorem siteNumber_mul_sitePart_sub (f : Matrix m m ℂ) (z x y : V) :
    siteNumber p z * oneBody (sitePart p f x y) - oneBody (sitePart p f x y) * siteNumber p z =
      (((if x = z then 1 else 0) - if y = z then 1 else 0 : ℤ) : ℂ) •
        oneBody (sitePart p f x y) := by
  refine oneBody_diagonal_mul_sub _ _ fun i j h ↦ ?_
  rw [sitePart, of_apply] at h
  obtain ⟨⟨rfl, rfl⟩, -⟩ := ite_ne_right_iff.mp h
  push_cast
  rfl

variable {Ψ : Fock m} {ν : V → ℂ}

omit [Fintype V] in
/-- Two parts of a matrix have an expectation value in a state with fixed occupations only if the
second one returns the fermion that the first one moves. -/
theorem expect_sitePart_mul_eq_zero (hν : ∀ x, star (ν x) = ν x)
    (hΨ : ∀ x, siteNumber p x Ψ = ν x • Ψ) (f g : Matrix m m ℂ) {x x' y y' : V}
    (h : ¬((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x))) :
    expect Ψ (oneBody (sitePart p f x x') * oneBody (sitePart p g y y')) = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, ((if x = z then 1 else 0) - (if x' = z then 1 else 0) +
      ((if y = z then 1 else 0) - if y' = z then 1 else 0) : ℤ) ≠ 0 := by
    by_cases h1 : x' = x
    · subst h1
      have h2 : y ≠ y' := fun h2 ↦ h (Or.inl ⟨rfl, h2.symm⟩)
      exact ⟨y', by simp [h2]⟩
    by_cases h2 : y' = x
    · have h3 : y ≠ x' := fun h3 ↦ h (Or.inr ⟨h3.symm, h2⟩)
      exact ⟨x', by simp [h2, h3, Ne.symm h1]⟩
    · refine ⟨x, ?_⟩
      simp only [h1, h2, ite_true, ite_false]
      split_ifs <;> norm_num
  have hc := charge_mul (siteNumber_mul_sitePart_sub p f z x x')
    (siteNumber_mul_sitePart_sub p g z y y')
  rw [← Int.cast_add] at hc
  refine expect_eq_zero_of_charge ?_ (hν z) (hΨ z) hc (Int.cast_ne_zero.mpr hz)
  funext i
  rw [Pi.star_apply]
  split_ifs <;> simp

/-- **The two kinds of terms**: in a state with fixed numbers of fermions on the sites,
`⟨(ψ† f ψ)(ψ† g ψ)⟩ = Σ_{x,y} ⟨B_{xx} B_{yy}⟩ + Σ_{x ≠ y} ⟨B_{xy} B_{yx}⟩`.
Source: arXiv:2304.05916, lines 885–887. -/
theorem expect_oneBody_mul_oneBody (hν : ∀ x, star (ν x) = ν x)
    (hΨ : ∀ x, siteNumber p x Ψ = ν x • Ψ) (f g : Matrix m m ℂ) :
    expect Ψ (oneBody f * oneBody g) =
      ∑ x, ∑ y, expect Ψ (oneBody (sitePart p f x x) * oneBody (sitePart p g y y)) +
        ∑ x, ∑ y ∈ Finset.univ.erase x,
          expect Ψ (oneBody (sitePart p f x y) * oneBody (sitePart p g y x)) := by
  have h : ∀ x x' y y', expect Ψ (oneBody (sitePart p f x x') * oneBody (sitePart p g y y')) =
      (if x' = x then if y' = y then
        expect Ψ (oneBody (sitePart p f x x) * oneBody (sitePart p g y y)) else 0 else 0) +
      if y = x' then if y' = x then if x' = x then 0 else
        expect Ψ (oneBody (sitePart p f x x') * oneBody (sitePart p g x' x)) else 0 else 0 := by
    intro x x' y y'
    by_cases h1 : x' = x
    · subst h1
      by_cases h2 : y' = y
      · subst h2; simp
      · rw [expect_sitePart_mul_eq_zero p hν hΨ f g (by grind)]
        simp [h2]
    · by_cases h2 : y = x' ∧ y' = x
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h1]
      · rw [expect_sitePart_mul_eq_zero p hν hΨ f g (by grind)]
        rw [not_and] at h2
        simp only [h1, ite_false, zero_add]
        split_ifs with h3 h4
        · exact absurd h4 (h2 h3)
        · rfl
        · rfl
  have h' : expect Ψ (oneBody f * oneBody g) = ∑ x, ∑ x', ∑ y, ∑ y',
      expect Ψ (oneBody (sitePart p f x x') * oneBody (sitePart p g y y')) := by
    conv_lhs => rw [← sum_sitePart p f, ← sum_sitePart p g]
    simp only [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    simp only [Finset.mul_sum, map_sum]
  rw [h', Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ h x x' y y']
  simp only [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Finset.sum_ite_irrel]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [← Finset.sum_erase _ (a := x) (by simp)]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hy)]

/-! ### Two flavours with one fermion on every site -/

section Spin

variable {f : Matrix (V × Fin 2) (V × Fin 2) ℂ}

/-- The operator `ψ†_{x,α} ψ_{x,β}`: `S^+_x` for `(0, 1)` and `S^-_x` for `(1, 0)`. -/
def flavourOp (x : V) (α β : Fin 2) : Module.End ℂ (Fock (V × Fin 2)) :=
  cdag (x, α) * c (x, β)

/-- `S^z_x = ½ (ψ†_{x,0} ψ_{x,0} - ψ†_{x,1} ψ_{x,1})`. -/
def spinZ (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 2 : ℂ) • (flavourOp x 0 0 - flavourOp x 1 1)

variable (V) in
/-- The total spin `S^z = Σ_x S^z_x`. -/
def totalSpinZ : Module.End ℂ (Fock (V × Fin 2)) :=
  oneBody (diagonal fun i ↦ if i.2 = 0 then 1 / 2 else -(1 / 2))

theorem oneBody_sitePart (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (x y : V) :
    oneBody (sitePart Prod.fst f x y) =
      ∑ α, ∑ β, f (x, α) (y, β) • (cdag (x, α) * c (y, β)) := by
  rw [oneBody_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz ↦ ?_) (by simp)]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y (fun z _ hz ↦ ?_) (by simp)]
    · simp [sitePart]
    · simp [sitePart, hz]
  · simp [sitePart, hz]

theorem oneBody_sitePart_self (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (x : V) :
    oneBody (sitePart Prod.fst f x x) = ∑ α, ∑ β, f (x, α) (x, β) • flavourOp x α β :=
  oneBody_sitePart f x x

theorem oneBody_single (i j : V × Fin 2) :
    oneBody (single i j (1 : ℂ)) = cdag i * c j := by
  rw [oneBody_apply, Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm])
    (by simp), Finset.sum_eq_single j (fun a _ ha ↦ by simp [ha.symm]) (by simp),
    single_apply_same, one_smul]

theorem siteNumber_eq (x : V) :
    siteNumber Prod.fst x = flavourOp x 0 0 + flavourOp x 1 1 := by
  have h : (diagonal fun i : V × Fin 2 ↦ if i.1 = x then (1 : ℂ) else 0) =
      single (x, 0) (x, 0) 1 + single (x, 1) (x, 1) 1 := by
    ext ⟨a, α⟩ ⟨b, β⟩
    fin_cases α <;> fin_cases β <;>
      simp [diagonal_apply, single_apply] <;> grind
  rw [siteNumber, h, map_add, oneBody_single, oneBody_single]
  rfl

/-- The total `S^z` of `ψ†_{x,α} ψ_{x,β}`. -/
theorem totalSpinZ_mul_flavourOp_sub (x : V) (α β : Fin 2) :
    totalSpinZ V * flavourOp x α β - flavourOp x α β * totalSpinZ V =
      ((β : ℤ) - (α : ℤ) : ℤ) • flavourOp x α β := by
  rw [← Int.cast_smul_eq_zsmul ℂ, flavourOp, ← oneBody_single, totalSpinZ]
  refine oneBody_diagonal_mul_sub _ _ fun i j h ↦ ?_
  obtain ⟨rfl, rfl⟩ : (x, α) = i ∧ (x, β) = j := by
    by_contra h'
    exact h (single_apply_of_ne _ _ _ _ _ h')
  fin_cases α <;> fin_cases β <;> norm_num

omit [Fintype V] in
/-- For distinct sites, `ψ†_{x,α} ψ_{y,β} ψ†_{y,γ} ψ_{x,δ}` is an exchange of flavours. -/
theorem hop_mul_hop {x y : V} (h : x ≠ y) (α β γ δ : Fin 2) :
    cdag (x, α) * c (y, β) * (cdag (y, γ) * c (x, δ)) =
      (if β = γ then flavourOp x α δ else 0) - flavourOp x α δ * flavourOp y γ β := by
  have h1 : c (y, β) * cdag (y, γ) =
      (if β = γ then 1 else 0 : Module.End ℂ (Fock (V × Fin 2))) - cdag (y, γ) * c (y, β) := by
    rw [eq_sub_iff_add_eq, c_cdag]
    simp
  have h2 : c (y, β) * c (x, δ) = -(c (x, δ) * c (y, β)) :=
    eq_neg_of_add_eq_zero_left (c_c _ _)
  have h3 : cdag (y, γ) * c (x, δ) = -(c (x, δ) * cdag (y, γ)) := by
    refine eq_neg_of_add_eq_zero_right (c_cdag_of_ne ?_)
    simp [h]
  calc _ = cdag (x, α) * (c (y, β) * cdag (y, γ)) * c (x, δ) := by noncomm_ring
    _ = cdag (x, α) * (if β = γ then 1 else 0) * c (x, δ) -
        cdag (x, α) * (cdag (y, γ) * (c (y, β) * c (x, δ))) := by rw [h1]; noncomm_ring
    _ = cdag (x, α) * (if β = γ then 1 else 0) * c (x, δ) -
        cdag (x, α) * (-(cdag (y, γ) * c (x, δ)) * c (y, β)) := by rw [h2]; noncomm_ring
    _ = _ := by
      rw [h3, neg_neg]
      congr 1
      split_ifs <;> simp [flavourOp]

omit [Fintype V] in
theorem commute_flavourOp [Finite V] {x y : V} (h : x ≠ y) (α β γ δ : Fin 2) :
    Commute (flavourOp x α β) (flavourOp y γ δ) := by
  have := Fintype.ofFinite V
  have hc := oneBody_mul_oneBody_sub (single (x, α) (x, β) (1 : ℂ)) (single (y, γ) (y, δ) 1)
  rw [single_mul_single_of_ne _ _ _ _ (by simp [h]), single_mul_single_of_ne _ _ _ _
    (by simp [h.symm]), sub_zero, map_zero, oneBody_single, oneBody_single] at hc
  exact sub_eq_zero.mp hc

omit [Fintype V] in
/-- `S^-_x S^+_x = S^+_x S^-_x - 2 S^z_x`. -/
theorem flavourOp_mul_self_swap [Finite V] (x : V) :
    flavourOp x 1 0 * flavourOp x 0 1 = flavourOp x 0 1 * flavourOp x 1 0 - (2 : ℂ) • spinZ x := by
  have := Fintype.ofFinite V
  have hc := oneBody_mul_oneBody_sub (single (x, (1 : Fin 2)) (x, (0 : Fin 2)) (1 : ℂ))
    (single (x, (0 : Fin 2)) (x, (1 : Fin 2)) 1)
  rw [single_mul_single_same, single_mul_single_same, map_sub, mul_one, oneBody_single,
    oneBody_single, oneBody_single, oneBody_single] at hc
  change flavourOp x 1 0 * flavourOp x 0 1 - flavourOp x 0 1 * flavourOp x 1 0 =
    flavourOp x 1 1 - flavourOp x 0 0 at hc
  rw [sub_eq_iff_eq_add.mp hc, spinZ, smul_smul]
  norm_num
  abel

variable {Ψ : Fock (V × Fin 2)} {σ : ℂ}

theorem expect_siteNumber_mul (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ) (x : V)
    (K : Module.End ℂ (Fock (V × Fin 2))) :
    expect Ψ (siteNumber Prod.fst x * K) = expect Ψ K ∧
      expect Ψ (K * siteNumber Prod.fst x) = expect Ψ K := by
  constructor
  · have h := fockInner_oneBody_left (diagonal fun i : V × Fin 2 ↦ if i.1 = x then 1 else 0) Ψ (K Ψ)
    have hs : (star fun i : V × Fin 2 ↦ if i.1 = x then (1 : ℂ) else 0) =
        fun i ↦ if i.1 = x then 1 else 0 := by
      funext i
      rw [Pi.star_apply]
      split_ifs <;> simp
    rw [diagonal_conjTranspose, hs] at h
    rw [expect_apply, expect_apply, mul_apply_eq_comp, siteNumber, ← h]
    exact congrArg (fun φ ↦ fockInner _ φ (K Ψ) / fockInner _ Ψ Ψ) (h1 x)
  · rw [expect_apply, expect_apply, mul_apply_eq_comp, h1]

/-- With a definite total `S^z`, products that change it have no expectation value. -/
theorem expect_eq_zero_of_spin (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ)
    {K : Module.End ℂ (Fock (V × Fin 2))} {q : ℤ}
    (hK : totalSpinZ V * K - K * totalSpinZ V = (q : ℂ) • K) (hq : q ≠ 0) : expect Ψ K = 0 := by
  refine expect_eq_zero_of_charge ?_ hσ hz hK (Int.cast_ne_zero.mpr hq)
  funext i
  rw [Pi.star_apply]
  split_ifs <;> simp

theorem expect_flavourOp_mul_eq_zero (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ) (x y : V)
    {α β γ δ : Fin 2} (h : (β : ℤ) - (α : ℤ) + ((δ : ℤ) - (γ : ℤ)) ≠ 0) :
    expect Ψ (flavourOp x α β * flavourOp y γ δ) = 0 := by
  have h1 := totalSpinZ_mul_flavourOp_sub x α β
  have h2 := totalSpinZ_mul_flavourOp_sub y γ δ
  rw [← Int.cast_smul_eq_zsmul ℂ] at h1 h2
  have h3 := charge_mul h1 h2
  rw [← Int.cast_add] at h3
  exact expect_eq_zero_of_spin hσ hz h3 h

theorem expect_flavourOp_eq_zero (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ) (x : V)
    {α β : Fin 2} (h : (β : ℤ) - (α : ℤ) ≠ 0) : expect Ψ (flavourOp x α β) = 0 := by
  have h1 := totalSpinZ_mul_flavourOp_sub x α β
  rw [← Int.cast_smul_eq_zsmul ℂ] at h1
  exact expect_eq_zero_of_spin hσ hz h1 h

/-- The occupations of one site: `⟨n_{x,0}⟩ = ½ + ⟨S^z_x⟩`, `⟨n_{x,1}⟩ = ½ - ⟨S^z_x⟩`. -/
theorem expect_flavourOp_diag (hΨ : Ψ ≠ 0) (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ) (x : V) :
    expect Ψ (flavourOp x 0 0) = 1 / 2 + expect Ψ (spinZ x) ∧
      expect Ψ (flavourOp x 1 1) = 1 / 2 - expect Ψ (spinZ x) := by
  have h := (expect_siteNumber_mul h1 x 1).1
  rw [mul_one, expect_one hΨ, siteNumber_eq, map_add] at h
  rw [spinZ, map_smul, map_sub, smul_eq_mul]
  constructor <;> linear_combination (1 / 2 : ℂ) * h

/-- The products of two occupations in terms of the correlations of `S^z`. -/
theorem expect_flavourOp_diag_mul (hΨ : Ψ ≠ 0) (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ) (x y : V) :
    expect Ψ (flavourOp x 0 0 * flavourOp y 0 0) = 1 / 4 + 1 / 2 * expect Ψ (spinZ x) +
        1 / 2 * expect Ψ (spinZ y) + expect Ψ (spinZ x * spinZ y) ∧
      expect Ψ (flavourOp x 0 0 * flavourOp y 1 1) = 1 / 4 + 1 / 2 * expect Ψ (spinZ x) -
        1 / 2 * expect Ψ (spinZ y) - expect Ψ (spinZ x * spinZ y) ∧
      expect Ψ (flavourOp x 1 1 * flavourOp y 0 0) = 1 / 4 - 1 / 2 * expect Ψ (spinZ x) +
        1 / 2 * expect Ψ (spinZ y) - expect Ψ (spinZ x * spinZ y) ∧
      expect Ψ (flavourOp x 1 1 * flavourOp y 1 1) = 1 / 4 - 1 / 2 * expect Ψ (spinZ x) -
        1 / 2 * expect Ψ (spinZ y) + expect Ψ (spinZ x * spinZ y) := by
  obtain ⟨hx0, hx1⟩ := expect_flavourOp_diag hΨ h1 x
  obtain ⟨hy0, hy1⟩ := expect_flavourOp_diag hΨ h1 y
  have e1 := (expect_siteNumber_mul h1 x (flavourOp y 0 0)).1
  have e2 := (expect_siteNumber_mul h1 x (flavourOp y 1 1)).1
  have e3 := (expect_siteNumber_mul h1 y (flavourOp x 0 0)).2
  have e4 := (expect_siteNumber_mul h1 y (flavourOp x 1 1)).2
  rw [siteNumber_eq, add_mul, map_add] at e1 e2
  rw [siteNumber_eq, mul_add, map_add] at e3 e4
  have hs : expect Ψ (spinZ x * spinZ y) = 1 / 4 *
      (expect Ψ (flavourOp x 0 0 * flavourOp y 0 0) - expect Ψ (flavourOp x 0 0 * flavourOp y 1 1) -
        expect Ψ (flavourOp x 1 1 * flavourOp y 0 0) +
        expect Ψ (flavourOp x 1 1 * flavourOp y 1 1)) := by
    rw [spinZ, spinZ, smul_mul_smul_comm, map_smul, sub_mul, mul_sub, mul_sub, map_sub, map_sub,
      map_sub, smul_eq_mul]
    ring
  rw [hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The summand of the source with the diagonal entries of `f`, for the sites `x` and `y`.
For Hermitian `f`, `f_{y1,y0}` is the conjugate of `f_{y0,y1}`.
Source: arXiv:2304.05916, lines 889–901. -/
def directTerm (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (Ψ : Fock (V × Fin 2)) (x y : V) : ℂ :=
  1 / 4 * (f (x, 0) (x, 0) * f (y, 0) (y, 0) + f (x, 1) (x, 1) * f (y, 1) (y, 1) +
      2 * f (x, 0) (x, 0) * f (y, 1) (y, 1)) +
    expect Ψ (spinZ x) * (f (x, 0) (x, 0) * f (y, 0) (y, 0) - f (x, 1) (x, 1) * f (y, 1) (y, 1) +
      f (x, 0) (x, 0) * f (y, 1) (y, 1) - f (x, 1) (x, 1) * f (y, 0) (y, 0)) +
    expect Ψ (spinZ x * spinZ y) * (f (x, 0) (x, 0) * f (y, 0) (y, 0) +
      f (x, 1) (x, 1) * f (y, 1) (y, 1) - 2 * f (x, 0) (x, 0) * f (y, 1) (y, 1)) +
    2 * expect Ψ (flavourOp x 0 1 * flavourOp y 1 0) * (f (x, 0) (x, 1) * f (y, 1) (y, 0))

/-- The summand of the source with the entries of `f` between the sites `x` and `y`. For Hermitian
`f` the products `f_{xα,yβ} f_{yβ,xα}` are `|f_{xα,yβ}|²`.
Source: arXiv:2304.05916, lines 889–901. -/
def exchangeTerm (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (Ψ : Fock (V × Fin 2)) (x y : V) : ℂ :=
  1 / 4 * (f (x, 0) (y, 0) * f (y, 0) (x, 0) + f (x, 1) (y, 1) * f (y, 1) (x, 1) +
      2 * (f (x, 0) (y, 1) * f (y, 1) (x, 0))) +
    expect Ψ (spinZ x * spinZ y) * (2 * (f (x, 0) (y, 1) * f (y, 1) (x, 0)) -
      f (x, 0) (y, 0) * f (y, 0) (x, 0) - f (x, 1) (y, 1) * f (y, 1) (x, 1)) -
    2 * expect Ψ (flavourOp x 0 1 * flavourOp y 1 0) * (f (x, 0) (y, 0) * f (y, 1) (x, 1))

omit [DecidableEq V] in
/-- Two double sums agree when their summands differ by an antisymmetric function. -/
theorem sum_sum_eq_of_antisymm {F H : V → V → ℂ} (h : V → V → ℂ)
    (hF : ∀ x y, F x y = H x y + (h x y - h y x)) : ∑ x, ∑ y, F x y = ∑ x, ∑ y, H x y := by
  simp only [hF, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x y ↦ h y x), sub_self, add_zero]

theorem sum_sum_erase_eq_of_antisymm {F H : V → V → ℂ} (h : V → V → ℂ)
    (hF : ∀ x y, x ≠ y → F x y = H x y + (h x y - h y x)) :
    ∑ x, ∑ y ∈ Finset.univ.erase x, F x y = ∑ x, ∑ y ∈ Finset.univ.erase x, H x y := by
  have he : ∀ (K : V → V → ℂ) x, ∑ y ∈ Finset.univ.erase x, K x y =
      ∑ y, if x = y then 0 else K x y := fun K x ↦ by
    rw [← Finset.sum_erase (a := x) (f := fun y ↦ if x = y then 0 else K x y) Finset.univ
      (ite_eq_left rfl)]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hy).symm]
  simp only [he]
  refine sum_sum_eq_of_antisymm (fun x y ↦ if x = y then 0 else h x y) fun x y ↦ ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, Ne.symm hxy, ite_false]
    exact hF x y hxy

/-- **The expectation value of `(ψ† f ψ)²` in terms of spin correlations**, for two flavours, one
fermion on every site and a definite total `S^z`: the terms with the diagonal entries of `f` are
summed over all pairs of sites, the exchange terms over pairs of distinct sites, and the square of
`f_{x0,x1}` has the additional term `-2 ⟨S^z_x⟩`.
Source: arXiv:2304.05916, lines 889–901, with the corrections of
`docs/paper-gaps/bec23_heisenberg_exchange.tex`. -/
theorem expect_oneBody_mul_self_spin (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (hΨ : Ψ ≠ 0)
    (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ) (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ) :
    expect Ψ (oneBody f * oneBody f) =
      ∑ x, ∑ y, directTerm f Ψ x y + ∑ x, ∑ y ∈ Finset.univ.erase x, exchangeTerm f Ψ x y -
        2 * ∑ x, expect Ψ (spinZ x) * (f (x, 0) (x, 1) * f (x, 1) (x, 0)) := by
  have hv := fun x y ↦ expect_flavourOp_diag_mul hΨ h1 x y
  have h0 := fun (x y : V) {α β γ δ : Fin 2} ↦ expect_flavourOp_mul_eq_zero hσ hz x y (α := α)
    (β := β) (γ := γ) (δ := δ)
  have hsw : ∀ x y, expect Ψ (flavourOp x 1 0 * flavourOp y 0 1) =
      expect Ψ (flavourOp y 0 1 * flavourOp x 1 0) -
        if y = x then 2 * expect Ψ (spinZ x) else 0 := fun x y ↦ by
    split_ifs with h
    · subst h
      rw [flavourOp_mul_self_swap, map_sub, map_smul, smul_eq_mul]
    · rw [(commute_flavourOp (Ne.symm h) 1 0 0 1).eq, sub_zero]
  have hzc : ∀ x y, expect Ψ (spinZ x * spinZ y) = expect Ψ (spinZ y * spinZ x) := fun x y ↦ by
    by_cases h : x = y
    · rw [h]
    · congr 1
      simp only [spinZ]
      exact (((commute_flavourOp h _ _ _ _).sub_right (commute_flavourOp h _ _ _ _)).sub_left
        ((commute_flavourOp h _ _ _ _).sub_right (commute_flavourOp h _ _ _ _))).smul_left _
        |>.smul_right _
  have hD : ∑ x, ∑ y,
      expect Ψ (oneBody (sitePart Prod.fst f x x) * oneBody (sitePart Prod.fst f y y)) =
      ∑ x, ∑ y, (directTerm f Ψ x y -
        if y = x then 2 * expect Ψ (spinZ x) * (f (x, 0) (x, 1) * f (x, 1) (x, 0)) else 0) := by
    refine sum_sum_eq_of_antisymm (fun x y ↦
      1 / 2 * expect Ψ (spinZ y) * (f (x, 0) (x, 0) * f (y, 0) (y, 0)) -
      1 / 2 * expect Ψ (spinZ y) * (f (x, 1) (x, 1) * f (y, 1) (y, 1)) +
      (1 / 4 + 1 / 2 * expect Ψ (spinZ x) + 1 / 2 * expect Ψ (spinZ y) -
        expect Ψ (spinZ x * spinZ y)) * (f (x, 1) (x, 1) * f (y, 0) (y, 0)) -
      expect Ψ (flavourOp x 0 1 * flavourOp y 1 0) * (f (x, 0) (x, 1) * f (y, 1) (y, 0)))
      fun x y ↦ ?_
    obtain ⟨v1, v2, v3, v4⟩ := hv x y
    have z0 := h0 x y (α := 0) (β := 0) (γ := 0) (δ := 1) (by norm_num)
    have z1 := h0 x y (α := 0) (β := 0) (γ := 1) (δ := 0) (by norm_num)
    have z2 := h0 x y (α := 0) (β := 1) (γ := 0) (δ := 0) (by norm_num)
    have z3 := h0 x y (α := 0) (β := 1) (γ := 0) (δ := 1) (by norm_num)
    have z4 := h0 x y (α := 0) (β := 1) (γ := 1) (δ := 1) (by norm_num)
    have z5 := h0 x y (α := 1) (β := 0) (γ := 0) (δ := 0) (by norm_num)
    have z6 := h0 x y (α := 1) (β := 0) (γ := 1) (δ := 0) (by norm_num)
    have z7 := h0 x y (α := 1) (β := 0) (γ := 1) (δ := 1) (by norm_num)
    have z8 := h0 x y (α := 1) (β := 1) (γ := 0) (δ := 1) (by norm_num)
    have z9 := h0 x y (α := 1) (β := 1) (γ := 1) (δ := 0) (by norm_num)
    have hx := hsw x y
    rw [oneBody_sitePart_self, oneBody_sitePart_self]
    simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul,
      smul_eq_mul, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9,
      v1, v2, v3, v4, hx, directTerm, hzc y x]
    split_ifs with h
    · subst h; ring
    · ring
  have hE : ∑ x, ∑ y ∈ Finset.univ.erase x,
      expect Ψ (oneBody (sitePart Prod.fst f x y) * oneBody (sitePart Prod.fst f y x)) =
      ∑ x, ∑ y ∈ Finset.univ.erase x, exchangeTerm f Ψ x y := by
    refine sum_sum_erase_eq_of_antisymm (fun x y ↦
      1 / 2 * expect Ψ (spinZ x) * (f (x, 0) (y, 0) * f (y, 0) (x, 0)) -
      1 / 2 * expect Ψ (spinZ x) * (f (x, 1) (y, 1) * f (y, 1) (x, 1)) +
      (-(1 / 4) + 1 / 2 * expect Ψ (spinZ x) + 1 / 2 * expect Ψ (spinZ y) -
        expect Ψ (spinZ x * spinZ y)) * (f (x, 0) (y, 1) * f (y, 1) (x, 0)) +
      expect Ψ (flavourOp x 0 1 * flavourOp y 1 0) * (f (x, 0) (y, 0) * f (y, 1) (x, 1)))
      fun x y hxy ↦ ?_
    obtain ⟨v1, v2, v3, v4⟩ := hv x y
    obtain ⟨u0, u1⟩ := expect_flavourOp_diag hΨ h1 x
    have w0 := expect_flavourOp_eq_zero hσ hz x (α := 0) (β := 1) (by norm_num)
    have w1 := expect_flavourOp_eq_zero hσ hz x (α := 1) (β := 0) (by norm_num)
    have z0 := h0 x y (α := 0) (β := 0) (γ := 0) (δ := 1) (by norm_num)
    have z1 := h0 x y (α := 0) (β := 0) (γ := 1) (δ := 0) (by norm_num)
    have z2 := h0 x y (α := 0) (β := 1) (γ := 0) (δ := 0) (by norm_num)
    have z3 := h0 x y (α := 0) (β := 1) (γ := 0) (δ := 1) (by norm_num)
    have z4 := h0 x y (α := 0) (β := 1) (γ := 1) (δ := 1) (by norm_num)
    have z5 := h0 x y (α := 1) (β := 0) (γ := 0) (δ := 0) (by norm_num)
    have z6 := h0 x y (α := 1) (β := 0) (γ := 1) (δ := 0) (by norm_num)
    have z7 := h0 x y (α := 1) (β := 0) (γ := 1) (δ := 1) (by norm_num)
    have z8 := h0 x y (α := 1) (β := 1) (γ := 0) (δ := 1) (by norm_num)
    have z9 := h0 x y (α := 1) (β := 1) (γ := 1) (δ := 0) (by norm_num)
    have hx := hsw x y
    rw [ite_eq_right (Ne.symm hxy), sub_zero] at hx
    rw [oneBody_sitePart, oneBody_sitePart]
    simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul,
      smul_eq_mul, hop_mul_hop hxy, map_sub, zero_ne_one, one_ne_zero, ite_true, ite_false,
      map_zero, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9,
      v1, v2, v3, v4, hx, u0, u1, w0, w1, exchangeTerm, hzc y x]
    ring
  rw [expect_oneBody_mul_oneBody Prod.fst (ν := fun _ ↦ 1) (fun _ ↦ star_one _)
    (fun x ↦ by rw [h1, one_smul]), hD, hE]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  ring_nf

/-! ### The printed sum -/

/-- **The printed sum over all pairs of sites** differs from the expectation value by the exchange
terms at `x = y` and the term of `S^z_x`. Source: arXiv:2304.05916, lines 889–901. -/
theorem printed_sub_expect (f : Matrix (V × Fin 2) (V × Fin 2) ℂ) (hΨ : Ψ ≠ 0)
    (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ) (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ) :
    ∑ x, ∑ y, (directTerm f Ψ x y + exchangeTerm f Ψ x y) - expect Ψ (oneBody f * oneBody f) =
      ∑ x, (exchangeTerm f Ψ x x +
        2 * expect Ψ (spinZ x) * (f (x, 0) (x, 1) * f (x, 1) (x, 0))) := by
  rw [expect_oneBody_mul_self_spin f hΨ h1 hσ hz]
  have h : ∀ x, ∑ y, exchangeTerm f Ψ x y =
      exchangeTerm f Ψ x x + ∑ y ∈ Finset.univ.erase x, exchangeTerm f Ψ x y := fun x ↦
    (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
  simp only [Finset.sum_add_distrib, h, Finset.mul_sum]
  ring_nf

/-- For `f = 1`, where `ψ† f ψ` is the number of fermions, the printed sum is too small by twice the
number of fermions of the first flavour. -/
theorem printed_sub_expect_one (hΨ : Ψ ≠ 0) (h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ)
    (hσ : star σ = σ) (hz : totalSpinZ V Ψ = σ • Ψ) :
    ∑ x, ∑ y, (directTerm 1 Ψ x y + exchangeTerm 1 Ψ x y) -
        expect Ψ (oneBody (1 : Matrix (V × Fin 2) (V × Fin 2) ℂ) * oneBody 1) =
      -2 * ∑ x, expect Ψ (flavourOp x 0 0) := by
  rw [printed_sub_expect 1 hΨ h1 hσ hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hp : flavourOp x 0 1 * flavourOp x 1 0 =
      flavourOp x 0 0 - flavourOp x 0 0 * flavourOp x 1 1 := hop_mul_hop_self (by simp)
  have hq : flavourOp x 0 0 * flavourOp x 0 0 = flavourOp x 0 0 := number_mul_self _
  obtain ⟨v1, v2, -, -⟩ := expect_flavourOp_diag_mul hΨ h1 x x
  have hs := congrArg (expect Ψ) hp
  rw [hq, (expect_flavourOp_diag hΨ h1 x).1] at v1
  rw [map_sub, v2, (expect_flavourOp_diag hΨ h1 x).1] at hs
  rw [exchangeTerm, hs, (expect_flavourOp_diag hΨ h1 x).1]
  simp only [one_apply_eq, one_apply_ne (show (x, (0 : Fin 2)) ≠ (x, 1) by simp), zero_mul]
  linear_combination (4 : ℂ) * v1

/-- **The printed formula fails** on every nonempty lattice: for the state with one fermion of the
first flavour on every site and `f = 1`. -/
theorem exists_printed_ne [Nonempty V] :
    ∃ Ψ : Fock (V × Fin 2), Ψ ≠ 0 ∧ (∀ x, siteNumber Prod.fst x Ψ = Ψ) ∧
      (∃ σ : ℝ, totalSpinZ V Ψ = (σ : ℂ) • Ψ) ∧
      expect Ψ (oneBody (1 : Matrix (V × Fin 2) (V × Fin 2) ℂ) * oneBody 1) ≠
        ∑ x, ∑ y, (directTerm 1 Ψ x y + exchangeTerm 1 Ψ x y) := by
  obtain ⟨Ψ, hΨ, hw⟩ := exists_occupied (Finset.univ.image fun x : V ↦ (x, (0 : Fin 2)))
  have hinj : Function.Injective fun x : V ↦ (x, (0 : Fin 2)) := fun x y h ↦ (Prod.ext_iff.mp h).1
  simp only [Finset.sum_image hinj.injOn] at hw
  have h1 : ∀ x, siteNumber Prod.fst x Ψ = Ψ := fun x ↦ by simp [siteNumber, hw]
  have hz : totalSpinZ V Ψ = ((Fintype.card V * (1 / 2) : ℝ) : ℂ) • Ψ := by simp [totalSpinZ, hw]
  refine ⟨Ψ, hΨ, h1, ⟨_, hz⟩, fun h ↦ ?_⟩
  have h2 := printed_sub_expect_one hΨ h1 (Complex.conj_ofReal _) hz
  have h3 : ∀ x : V, expect Ψ (flavourOp x 0 0) = 1 := fun x ↦ by
    have h4 : flavourOp x 0 0 Ψ = Ψ := by
      rw [flavourOp, ← oneBody_single, ← diagonal_single, hw]
      simp [Pi.single_apply]
    rw [expect_apply, h4, div_self (fockInner_self_ne_zero hΨ)]
  rw [← h, sub_self] at h2
  simp [h3] at h2

end Spin

end FermionFock

end LGT

end
