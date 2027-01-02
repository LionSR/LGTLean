/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Net.HeavyFermions

/-!
# Hopping along a link mediated by a heavy fermion in its middle

On any finite lattice let matter `ψ_v` sit on the vertices and heavy fermions `χ_e` with the energy
`λ` on the middles of the links, and let matter hop only between a vertex and the middle of a link
there:
```
λ Σ_e χ†_e χ_e + F + Σ_e (ψ†_x a_e χ_e + χ†_e b_e ψ_y + h.c.)
```
for a link `e` from `x` to `y`, with any matrices `a_e`, `b_e` of operators. On the states without
`χ` this is in second order the hopping along the links with the product of the two matrices, and
two terms in which a fermion returns to its vertex:
```
F - λ⁻¹ Σ_e (ψ†_x a_e b_e ψ_y + h.c. + ψ†_x a_e a_e† ψ_x + ψ†_y b_e† b_e ψ_y).
```
`LGT.Lattice.exists_linkAncilla_effective` gives a unitary equivalence up to
`2^{-n} · 2 J + (5 / 8) n (λ₁ / λ)² J` for every vertex and every link, with
`J = J₀ + 2 z α e^{2 κ₀}`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and any order `1 ≤ n ≤ λ / λ₁`. Here
`J₀` is the strength of `F` at a site, `z ≥ 2` a bound for the number of links at a vertex, and `α`
one for the norms of `ψ†_x a_e χ_e` and `χ†_e b_e ψ_y`.

**The counterterm.** With couplings `g a_e`, `g b_e` let `Q` be a projection that commutes with the
fermions, such that
```
a_e a_e† = N_e + 1,    b_e† b_e = N'_e + 1    on the range of Q,
```
as for the bosons of the two ends of a link in the prepotential formulation of `SU(2)`, below a
cutoff. If `F` contains the term `(g² / λ) Σ_e (ψ†_x N_e ψ_x + ψ†_y N'_e ψ_y)`, the terms of a
fermion that returns are cancelled up to a potential: what remains is the hopping and
`- (g² / λ) Σ_v z_v ψ†_v ψ_v`, with `z_v` the number of ends of links at `v`
(`LGT.Lattice.exists_linkAncilla_effective_counterterm`). If all `z_v` are equal this is a multiple
of the number of fermions, which is conserved. On an open chain `z_v` is two in the interior and one
at the two ends; up to a multiple of the number of fermions a potential `+ g² / λ` is left at the
two end vertices, which is of the order of the hopping.

No gauge group occurs in the statements. The matter and the matrices of a link need not commute with
each other; they commute with the occupation numbers of the `χ`. The matter need not consist of
fermions. All operators belong to a C*-algebra, and `α` is finite: for bosons this needs a cutoff,
and `α`, with it `J` and the required `λ`, grow with the square root of the cutoff. The bounds are
uniform in the number of sites and not in the cutoff.

Source: arXiv:1211.2241, `YM1d.tex`, lines 227–303 (the Hamiltonian, the counterterm and the
effective Hamiltonian) and 435–464 (the second order), for a chain, with `g = ε / 2^{1/4}`. The
coefficients are `g² / λ = ε² / (√2 λ)`, which is the `γ` of line 299, and `- g² / λ = β / √2` with
`β = - ε² / λ` of line 303. The term of a returning fermion is printed there with `N_R + N_L`
instead of `N_R + N_L + 2`, with the remark that a constant proportional to the number of fermions
is dropped (line 448). The potential at the ends of an open chain is not mentioned. The theorem with
an error is ours.

## Main results

* `LGT.Lattice.sum_star_mul_self_linkAncilla` — the second order, as an identity of operators.
* `LGT.Lattice.exists_linkAncilla_effective`.
* `LGT.Lattice.exists_linkAncilla_effective_counterterm`.
-/

open Finset Matrix ManyBody ManyBody.Potential

namespace LGT

namespace Lattice

variable {V E n m : Type*} [Fintype n] [Fintype m] {A : Type*} (Λ : Lattice V E)

section Ring

variable [NonUnitalRing A] [StarRing A] (ψ : V → n → A) (a : E → Matrix n m A)
  (b : E → Matrix m n A)

/-- **The operator of the vertices that the middle of a link is coupled to**:
`Φ_e = a_e† ψ_x + b_e ψ_y` for a link `e` from `x` to `y`. -/
def ancillaSource (e : E) : m → A :=
  (a e)ᴴ *ᵥ ψ (Λ.src e) + b e *ᵥ ψ (Λ.dst e)

/-- **The second order on a link**: `Φ†_e Φ_e` is the hop along the link with the matrix `a_e b_e`,
its adjoint, and the two terms in which the fermion returns. -/
theorem sum_star_mul_self_linkAncilla (e : E) :
    star (Λ.ancillaSource ψ a b e) ⬝ᵥ Λ.ancillaSource ψ a b e =
      star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
          star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)) +
        (star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
          star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e)) := by
  have h1 : star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)) =
      star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * (a e)ᴴ) *ᵥ ψ (Λ.src e) := by
    rw [← star_dotProduct_star, star_star, star_mulVec, conjTranspose_mul, dotProduct_mulVec]
  rw [h1, ancillaSource, star_add, star_mulVec, star_mulVec, conjTranspose_conjTranspose]
  simp only [add_dotProduct, dotProduct_add, dotProduct_mulVec, add_vecMul, vecMul_vecMul]
  abel

end Ring

section Effective

variable [CStarAlgebra A] {Λ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq m] {𝔄 : LocalNet ℂ (V ⊕ E) A} {𝒞 : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞]
  {φ : 𝒞 →ₐ[ℂ] A} {χ : E × m → A} {ψ : V → n → A} {a : E → Matrix n m A} {b : E → Matrix m n A}
  {ι : Type*} [Fintype ι] {T : ι → Finset (V ⊕ E)} {f : ι → A} {κ₀ κ' lam α J₀ : ℝ} {k z : ℕ}

/-- **The effective hopping mediated by a heavy fermion on every link**, on any finite lattice. The
fermions `χ_e` are localized at the middles of the links; the matter `ψ` and the entries of `a_e`
and `b_e` commute with their occupation numbers. For `k ≥ 1` and `λ ≥ k λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, `J = J₀ + 2 z α e^{2 κ₀}`, there is a unitary `Y` that transforms
`λ Σ_e χ†_e χ_e + F + Σ_e (ψ†_x a_e χ_e + χ†_e b_e ψ_y + h.c.)` on the states without `χ` into
```
F - λ⁻¹ Σ_e (ψ†_x a_e b_e ψ_y + h.c. + ψ†_x a_e a_e† ψ_x + ψ†_y b_e† b_e ψ_y)
```
up to `(|V| + |E|) (2^{-k} · 2 J + (5 / 8) k (λ₁ / λ)² J)`. -/
theorem exists_linkAncilla_effective (hm : IsFermionModes φ (fun p ↦ star (χ p)) χ)
    (hocc : ∀ p, occupation χ p ∈ 𝔄.region {.inr p.1})
    (hψ : ∀ p v i, Commute (occupation χ p) (ψ v i))
    (ha : ∀ p e i j, Commute (occupation χ p) (a e i j))
    (hb : ∀ p e i j, Commute (occupation χ p) (b e i j))
    (hfc : ∀ p i, Commute (occupation χ p) (f i)) (hfs : star (gather T f) = gather T f)
    (hf : ∀ i, f i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty)
    (hL : ∀ e, star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ (fun j ↦ χ (e, j)) +
      star (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)) ∈
        𝔄.region {.inl (Λ.src e), .inr e})
    (hR : ∀ e, star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e) +
      star (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)) ∈
        𝔄.region {.inl (Λ.dst e), .inr e})
    (hLα : ∀ e, ‖star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)‖ ≤ α)
    (hRα : ∀ e, ‖star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)‖ ≤ α)
    (hz : ∀ v, #{e | Λ.src e = v} + #{e | Λ.dst e = v} ≤ z) (hz2 : 2 ≤ z)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hk : 0 < k) (hα : 0 ≤ α) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    {J : ℝ} (hJ : J = J₀ + 2 * z * α * Real.exp (2 * κ₀))
    (hlam : k * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary A, ‖Y * (lam • ∑ p, occupation χ p + (∑ i, f i +
            ∑ e, (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ (fun j ↦ χ (e, j)) +
                star (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)) +
              (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e) +
                star (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)))))) * star Y *
            filledProj χ ∅ -
          (∑ i, f i - lam⁻¹ • ∑ e,
            (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
                star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)) +
              (star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
                star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e)))) * filledProj χ ∅‖ ≤
      (Fintype.card V + Fintype.card E) * ((1 / 2) ^ k * (2 * J) +
        5 / 8 * k * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  set L : E → A := fun e ↦ star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j) with hLd
  set R : E → A := fun e ↦ star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e) with hRd
  set Φ : E × m → A := fun p ↦ Λ.ancillaSource ψ a b p.1 p.2 with hΦd
  -- the terms and their supports
  let T' : ι ⊕ (E ⊕ E) → Finset (V ⊕ E) := Sum.elim T
    (Sum.elim (fun e ↦ {.inl (Λ.src e), .inr e}) fun e ↦ {.inl (Λ.dst e), .inr e})
  let t : ι ⊕ (E ⊕ E) → A := Sum.elim f
    (Sum.elim (fun e ↦ L e + star (L e)) fun e ↦ R e + star (R e))
  have hst : ∀ p (Z : A), Commute (occupation χ p) Z → Commute (occupation χ p) (star Z) :=
    fun p Z h ↦ by simpa only [(isSelfAdjoint_occupation p).star_eq] using h.star_star
  have hΦ : ∀ p q, Commute (occupation χ p) (Φ q) := fun p q ↦
    .add_right (.sum_right _ _ _ fun i _ ↦ (hst p _ (ha p q.1 i q.2)).mul_right (hψ p _ i))
      (.sum_right _ _ _ fun i _ ↦ (hb p q.1 q.2 i).mul_right (hψ p _ i))
  have hsum : ∑ i, t i = ∑ i, f i + heavyCoupling χ Φ := by
    have h1 : ∀ e, star (fun j ↦ χ (e, j)) ⬝ᵥ Λ.ancillaSource ψ a b e = star (L e) + R e :=
      fun e ↦ by
        rw [ancillaSource, dotProduct_add, hLd, ← star_dotProduct_star, star_star, star_mulVec,
          ← dotProduct_mulVec]
    have h2 : heavyCoupling χ Φ = ∑ e, (star (fun j ↦ χ (e, j)) ⬝ᵥ Λ.ancillaSource ψ a b e +
        star (star (fun j ↦ χ (e, j)) ⬝ᵥ Λ.ancillaSource ψ a b e)) := by
      rw [heavyCoupling, Fintype.sum_prod_type]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← star_dotProduct_star, star_star, sum_add_distrib]
      rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_add_distrib, h2]
    simp only [t, Sum.elim_inl, Sum.elim_inr, h1, star_add, star_star]
    refine congrArg _ (sum_congr rfl fun e _ ↦ ?_)
    abel
  have hsq : ∑ p, star (Φ p) * Φ p = ∑ e,
      star (Λ.ancillaSource ψ a b e) ⬝ᵥ Λ.ancillaSource ψ a b e := Fintype.sum_prod_type _
  have hs : star (gather T' t) = gather T' t := by
    rw [gather_sumElim, star_add, hfs, star_gather (.refl _) (fun _ ↦ rfl)]
    rintro (e | e)
    · change L e + star (L e) = star (L e + star (L e))
      rw [star_add, star_star, add_comm]
    · change R e + star (R e) = star (R e + star (R e))
      rw [star_add, star_star, add_comm]
  have he : 0 ≤ Real.exp (2 * κ₀) := (Real.exp_pos _).le
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hnorm : ∀ Z : A, ‖Z‖ ≤ α → ∀ s : Finset (V ⊕ E), #s ≤ 2 →
      Real.exp (κ₀ * #s) * ‖Z + star Z‖ ≤ 2 * α * Real.exp (2 * κ₀) := fun Z hZ s hs ↦ by
    have h1 : ‖Z + star Z‖ ≤ 2 * α := (norm_add_le _ _).trans (by rw [norm_star]; linarith)
    have h2 : (#s : ℝ) ≤ 2 := by exact_mod_cast hs
    have h3 : Real.exp (κ₀ * #s) ≤ Real.exp (2 * κ₀) :=
      Real.exp_le_exp.mpr (by nlinarith [hκ'.trans hκ.le])
    calc _ ≤ Real.exp (2 * κ₀) * (2 * α) :=
          mul_le_mul h3 h1 (norm_nonneg _) he
      _ = _ := mul_comm _ _
  have hcount : ∀ x : V ⊕ E, (#{e | x ∈ ({.inl (Λ.src e), .inr e} : Finset (V ⊕ E))} : ℝ) +
      #{e | x ∈ ({.inl (Λ.dst e), .inr e} : Finset (V ⊕ E))} ≤ z := by
    rintro (v | e)
    · refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (hz v))
      rw [Nat.cast_add]
      simp [eq_comm]
    · refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr hz2)
      simp [filter_eq]
      norm_num
  have hstr : ∀ x, ∑ i with x ∈ T' i, Real.exp (κ₀ * #(T' i)) * ‖t i‖ ≤ J := fun x ↦ by
    have h1 : ∀ (S : E → Finset (V ⊕ E)) (Z : E → A), (∀ e, #(S e) ≤ 2) → (∀ e, ‖Z e‖ ≤ α) →
        ∑ e with x ∈ S e, Real.exp (κ₀ * #(S e)) * ‖Z e + star (Z e)‖ ≤
          #{e | x ∈ S e} * (2 * α * Real.exp (2 * κ₀)) := fun S Z hS hZ ↦ by
      refine (sum_le_sum fun e _ ↦ hnorm _ (hZ e) _ (hS e)).trans_eq ?_
      rw [sum_const, nsmul_eq_mul]
    have h2 := h1 _ L (fun e ↦ card_le_two (a := .inl (Λ.src e)) (b := .inr e)) hLα
    have h3 := h1 _ R (fun e ↦ card_le_two (a := .inl (Λ.dst e)) (b := .inr e)) hRα
    have h4 := mul_le_mul_of_nonneg_right (hcount x)
      (by positivity : 0 ≤ 2 * α * Real.exp (2 * κ₀))
    have h5 := hfJ x
    rw [sum_filter] at h2 h3 h5 ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine (add_le_add h5 (add_le_add h2 h3)).trans ?_
    rw [hJ]
    linarith
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  obtain ⟨Y, D', V', K, H, h1⟩ := hm.exists_heavy_effective hΦ (F := ∑ i, f i) (T := T') (t := t)
    (loc := fun p ↦ .inr p.1) hocc (fun p ↦ .sum_right _ _ _ fun i _ ↦ hfc p i) hsum hs hl
    (by rintro (i | e | e); exacts [hf i, hL e, hR e])
    (by rintro (i | e | e); exacts [hT i, insert_nonempty _ _, insert_nonempty _ _])
    hκ' hκ hk hJ0 hstr hlam
  refine ⟨Y, H.mem_unitary, ?_⟩
  rw [hsq, sum_congr rfl fun e _ ↦ Λ.sum_star_mul_self_linkAncilla ψ a b e, Fintype.card_sum,
    Nat.cast_add, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
  rw [sum_add_distrib]
  exact h1

/-- **The mediated hopping with the counterterm.** The couplings are `g a_e` and `g b_e`, and `Q` is
an operator with `‖Q‖ ≤ 1` that commutes with the `ψ` and with the occupation numbers of the `χ`,
such that `a_e a_e† Q = (N_e + 1) Q` and `b_e† b_e Q = (N'_e + 1) Q` as matrices. If the local terms
`f_i` have the sum `F + (g² / λ) Σ_e (ψ†_x N_e ψ_x + ψ†_y N'_e ψ_y)`, then under the hypotheses of
`LGT.Lattice.exists_linkAncilla_effective` the Hamiltonian is on the states without `χ` and with `Q`
unitarily equivalent to
```
F - (g² / λ) (Σ_e (ψ†_x a_e b_e ψ_y + h.c.) + Σ_v z_v ψ†_v ψ_v)
```
up to `(|V| + |E|) (2^{-k} · 2 J + (5 / 8) k (λ₁ / λ)² J)`, with `z_v` the number of ends of links
at `v` and `J = J₀ + 2 z |g| α e^{2 κ₀}`. -/
theorem exists_linkAncilla_effective_counterterm [DecidableEq n]
    (hm : IsFermionModes φ (fun p ↦ star (χ p)) χ)
    (hocc : ∀ p, occupation χ p ∈ 𝔄.region {.inr p.1})
    (hψ : ∀ p v i, Commute (occupation χ p) (ψ v i))
    (ha : ∀ p e i j, Commute (occupation χ p) (a e i j))
    (hb : ∀ p e i j, Commute (occupation χ p) (b e i j))
    (hfc : ∀ p i, Commute (occupation χ p) (f i)) (hfs : star (gather T f) = gather T f)
    (hf : ∀ i, f i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty)
    (hL : ∀ e, star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ (fun j ↦ χ (e, j)) +
      star (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)) ∈
        𝔄.region {.inl (Λ.src e), .inr e})
    (hR : ∀ e, star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e) +
      star (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)) ∈
        𝔄.region {.inl (Λ.dst e), .inr e})
    (hLα : ∀ e, ‖star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)‖ ≤ α)
    (hRα : ∀ e, ‖star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)‖ ≤ α)
    (hz : ∀ v, #{e | Λ.src e = v} + #{e | Λ.dst e = v} ≤ z) (hz2 : 2 ≤ z)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hk : 0 < k) (hα : 0 ≤ α) (hJ₀ : 0 ≤ J₀)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    {g J : ℝ} (hJ : J = J₀ + 2 * z * (|g| * α) * Real.exp (2 * κ₀))
    (hlam : k * energyScale J κ₀ κ' ≤ lam) {Q F : A} {N N' : E → A} (hQ1 : ‖Q‖ ≤ 1)
    (hQψ : ∀ v i, Commute (ψ v i) Q) (hQχ : ∀ p, Commute (occupation χ p) Q)
    (haQ : ∀ e i j, (a e * (a e)ᴴ) i j * Q = if i = j then (N e + 1) * Q else 0)
    (hbQ : ∀ e i j, ((b e)ᴴ * b e) i j * Q = if i = j then (N' e + 1) * Q else 0)
    (hF : ∑ i, f i = F + (g ^ 2 / lam) • ∑ e,
      (∑ i, star (ψ (Λ.src e) i) * N e * ψ (Λ.src e) i +
        ∑ i, star (ψ (Λ.dst e) i) * N' e * ψ (Λ.dst e) i)) :
    ∃ Y ∈ unitary A, ‖Y * (lam • ∑ p, occupation χ p + (∑ i, f i +
            g • ∑ e, (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ (fun j ↦ χ (e, j)) +
                star (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)) +
              (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e) +
                star (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)))))) * star Y *
            (filledProj χ ∅ * Q) -
          (F - (g ^ 2 / lam) • (∑ e, (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
                star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e))) +
              ∑ v, (#{e | Λ.src e = v} + #{e | Λ.dst e = v}) • ∑ i, star (ψ v i) * ψ v i)) *
            (filledProj χ ∅ * Q)‖ ≤
      (Fintype.card V + Fintype.card E) * ((1 / 2) ^ k * (2 * J) +
        5 / 8 * k * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  have hga : ∀ (e : E), star (ψ (Λ.src e)) ⬝ᵥ (g • a e) *ᵥ (fun j ↦ χ (e, j)) =
      g • (star (ψ (Λ.src e)) ⬝ᵥ a e *ᵥ fun j ↦ χ (e, j)) := fun e ↦ by
    rw [smul_mulVec, dotProduct_smul]
  have hgb : ∀ (e : E), star (fun j ↦ χ (e, j)) ⬝ᵥ (g • b e) *ᵥ ψ (Λ.dst e) =
      g • (star (fun j ↦ χ (e, j)) ⬝ᵥ b e *ᵥ ψ (Λ.dst e)) := fun e ↦ by
    rw [smul_mulVec, dotProduct_smul]
  have hst : ∀ Z : A, star (g • Z) = g • star Z := fun Z ↦ by rw [star_smul, star_trivial]
  have hreg : ∀ (S : Finset (V ⊕ E)) (Z : A), Z ∈ 𝔄.region S → g • Z ∈ 𝔄.region S :=
    fun S Z hZ ↦ by
      rw [← Complex.coe_smul]
      exact (𝔄.region S).smul_mem hZ _
  have hgn : ∀ Z : A, ‖Z‖ ≤ α → ‖g • Z‖ ≤ |g| * α := fun Z hZ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZ (abs_nonneg g)
  obtain ⟨Y, hY, h1⟩ := exists_linkAncilla_effective (Λ := Λ) (a := fun e ↦ g • a e)
    (b := fun e ↦ g • b e) (α := |g| * α) hm hocc hψ (fun p e i j ↦ (ha p e i j).smul_right g)
    (fun p e i j ↦ (hb p e i j).smul_right g) hfc hfs hf hT
    (fun e ↦ by rw [hga, hst, ← smul_add]; exact hreg _ _ (hL e))
    (fun e ↦ by rw [hgb, hst, ← smul_add]; exact hreg _ _ (hR e))
    (fun e ↦ by rw [hga]; exact hgn _ (hLα e)) (fun e ↦ by rw [hgb]; exact hgn _ (hRα e))
    hz hz2 hl hκ' hκ hk (by positivity) hJ₀ hfJ hJ hlam
  refine ⟨Y, hY, ?_⟩
  set P := filledProj χ ∅ with hP
  have hPQ : Commute P Q := hm.commute_filledProj_of_occupation hQχ ∅
  -- the terms of a fermion that returns, on the range of `Q`
  have hret : ∀ (ξ : n → A) (M : Matrix n n A) (W : A), (∀ i, Commute (ξ i) Q) →
      (∀ i j, M i j * Q = if i = j then (W + 1) * Q else 0) →
      star ξ ⬝ᵥ M *ᵥ ξ * Q = (∑ i, star (ξ i) * W * ξ i + ∑ i, star (ξ i) * ξ i) * Q :=
    fun ξ M W hξ hM ↦ by
      rw [← sum_add_distrib, sum_mul, dotProduct, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      have h2 : ∀ j, M i j * ξ j * Q = if i = j then (W + 1) * ξ i * Q else 0 := fun j ↦ by
        rw [mul_assoc, (hξ j).eq, ← mul_assoc, hM]
        split_ifs with hij
        · rw [hij, mul_assoc, ← (hξ j).eq, mul_assoc]
        · rw [zero_mul]
      rw [mulVec, dotProduct, mul_assoc, sum_mul, sum_congr rfl fun j _ ↦ h2 j, sum_ite_eq,
        ite_eq_left (mem_univ i), Pi.star_apply]
      noncomm_ring
  have hcount : ∑ e, (∑ i, star (ψ (Λ.src e) i) * ψ (Λ.src e) i +
      ∑ i, star (ψ (Λ.dst e) i) * ψ (Λ.dst e) i) =
      ∑ v, (#{e | Λ.src e = v} + #{e | Λ.dst e = v}) • ∑ i, star (ψ v i) * ψ v i := by
    have h2 : ∀ (s : E → V) (w : V → A), ∑ e, w (s e) = ∑ v, #{e | s e = v} • w v := fun s w ↦ by
      rw [← sum_fiberwise univ s]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [sum_congr rfl fun e he ↦ congrArg w (mem_filter.mp he).2, sum_const]
    simp only [sum_add_distrib, add_smul]
    exact congrArg₂ _ (h2 Λ.src fun v ↦ ∑ i, star (ψ v i) * ψ v i)
      (h2 Λ.dst fun v ↦ ∑ i, star (ψ v i) * ψ v i)
  have h3 : ∀ e, star (ψ (Λ.src e)) ⬝ᵥ ((g • a e) * (g • b e)) *ᵥ ψ (Λ.dst e) +
        star (star (ψ (Λ.src e)) ⬝ᵥ ((g • a e) * (g • b e)) *ᵥ ψ (Λ.dst e)) +
      (star (ψ (Λ.src e)) ⬝ᵥ ((g • a e) * (g • a e)ᴴ) *ᵥ ψ (Λ.src e) +
        star (ψ (Λ.dst e)) ⬝ᵥ ((g • b e)ᴴ * (g • b e)) *ᵥ ψ (Λ.dst e)) =
      g ^ 2 • (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
          star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)) +
        (star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
          star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e))) := fun e ↦ by
    simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      smul_mulVec, dotProduct_smul, smul_add, star_smul]
  have h4 : (∑ i, f i - lam⁻¹ • ∑ e, g ^ 2 •
        (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
          star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)) +
        (star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
          star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e)))) * Q =
      (F - (g ^ 2 / lam) • (∑ e, (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
            star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e))) +
          ∑ v, (#{e | Λ.src e = v} + #{e | Λ.dst e = v}) • ∑ i, star (ψ v i) * ψ v i)) * Q := by
    have h5 : (∑ e, (star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
          star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e))) * Q =
        (∑ e, (∑ i, star (ψ (Λ.src e) i) * N e * ψ (Λ.src e) i +
            ∑ i, star (ψ (Λ.dst e) i) * N' e * ψ (Λ.dst e) i) +
          ∑ v, (#{e | Λ.src e = v} + #{e | Λ.dst e = v}) • ∑ i, star (ψ v i) * ψ v i) * Q := by
      rw [← hcount, ← sum_add_distrib, sum_mul, sum_mul]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [add_mul, hret _ _ _ (hQψ _) (haQ e), hret _ _ _ (hQψ _) (hbQ e), ← add_mul]
      congr 1
      abel
    have h7 := sum_add_distrib (s := univ)
      (f := fun e ↦ star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e) +
        star (star (ψ (Λ.src e)) ⬝ᵥ (a e * b e) *ᵥ ψ (Λ.dst e)))
      (g := fun e ↦ star (ψ (Λ.src e)) ⬝ᵥ (a e * (a e)ᴴ) *ᵥ ψ (Λ.src e) +
        star (ψ (Λ.dst e)) ⬝ᵥ ((b e)ᴴ * b e) *ᵥ ψ (Λ.dst e))
    rw [← smul_sum, smul_smul, inv_mul_eq_div, hF, h7]
    simp only [sub_mul, add_mul _ _ Q, smul_mul_assoc _ _ Q, smul_add, h5]
    abel
  have h6 : ∀ Z W W' : A, W * Q = W' * Q → ‖Z * (P * Q) - W' * (P * Q)‖ ≤ ‖Z * P - W * P‖ :=
    fun Z W W' h ↦ by
      have h7 : Z * (P * Q) - W' * (P * Q) = (Z * P - W * P) * Q := by
        rw [sub_mul, mul_assoc, mul_assoc, hPQ.eq, ← mul_assoc W, ← mul_assoc W', h]
      rw [h7]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ1)
  simp only [h3, hga, hgb, hst, ← smul_add, ← smul_sum (r := g)] at h1
  exact (h6 _ _ _ h4).trans h1

end Effective

end Lattice

end LGT
