/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Offset

/-!
# The product formula for two displaced Gaussian sums on a subgroup of `ℤ^ι`

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite, let `M` be a subgroup of `ℤ^ι`,
and for `x ∈ ℝ^ι` let

`subgroupMass M A x = ∑_{k ∈ M} exp (-π (k-x)·A(k-x))`,
`subgroupRatio M A x = subgroupMass M A x / subgroupMass M A 0`.

The sum and the difference of two elements of `M` have the same class in `M / 2M`. Summing over
this class first, one finds vectors `parityMass M A z`, indexed by `M / 2M`, such that

`subgroupMass M A x · subgroupMass M A y = ∑_c parityMass M A (x+y) c · parityMass M A (x-y) c`.

The Cauchy–Schwarz inequality then gives, for `ρ = subgroupMass M A`,

`ρ(x)² ρ(y)² ≤ ρ(0)² ρ(x+y) ρ(x-y)`.

The group `M` need not have finite index; it can, for instance, consist of the fields that vanish
at given sites.

The identity is that of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, equations (2) and (3).
Coordinates are in a lattice basis, with `A` the Gram matrix. Our displacement `x` gives the coset
shift `-x` in those coordinates. The statements mention no gauge field; they are kept here while
the interface between additive restrictions and gauge constraints is unsettled.

## Main definitions

* `ManyBody.IntegerGaussian.subgroupMass`, `ManyBody.IntegerGaussian.subgroupRatio`.

## Main results

* `ManyBody.IntegerGaussian.hasSum_parityMass_mul`: the product formula.
* `ManyBody.IntegerGaussian.subgroupMass_mul_sq_le`: the inequality.
-/

open Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian

section Parity

variable (G : Type*) [AddCommGroup G]

/-- The quotient `G / 2G` of an abelian group, here the group of allowed configurations. See
arXiv:1502.04796v3, lines 423–437. -/
abbrev ParityClass := G ⧸ (nsmulAddMonoidHom (α := G) 2).range

variable {G}

private theorem parity_sum_sub (c : ParityClass G) (a b : G) :
    (↑((a + b + c.out) + (a - b)) : ParityClass G) = c := by
  have hc : (↑c.out : ParityClass G) = c := Quotient.out_eq c
  refine Eq.trans ?_ hc
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨a, ?_⟩
  rw [nsmulAddMonoidHom_apply, two_nsmul]
  abel

variable (G) [IsAddTorsionFree G]

/-- For a torsion-free abelian group `G`, the bijection `(c, a, b) ↦ (a + b + c, a - b)` between
triples with `c ∈ G / 2G` and pairs, where `c` also denotes a chosen representative. The pair has
sum `2a + c` and difference `2b + c`. This is the change of variables in arXiv:1502.04796v3,
lines 423–437. -/
def parityEquiv : (ParityClass G × G × G) ≃ G × G :=
  Equiv.ofBijective (fun p ↦ (p.2.1 + p.2.2 + p.1.out, p.2.1 - p.2.2)) (by
    constructor
    · rintro ⟨c, a, b⟩ ⟨d, u, v⟩ h
      change (a + b + c.out, a - b) = (u + v + d.out, u - v) at h
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      have hc : c = d := by
        calc
          c = _ := (parity_sum_sub c a b).symm
          _ = d := by rw [hx, hy, parity_sum_sub]
      subst d
      have ha : a = u := by
        apply IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
          (show (2 : ℕ) ≠ 0 by decide) (show AddCommute a u from add_comm a u)
        rw [two_nsmul, two_nsmul]
        calc
          a + a = a + b + c.out + (a - b) - c.out := by abel
          _ = u + u := by rw [hx, hy]; abel
      subst u
      rw [add_left_cancel (add_right_cancel hx)]
    · rintro ⟨m, n⟩
      let c : ParityClass G := ↑(m + n)
      have hc : (↑(m + n) : ParityClass G) = ↑c.out := (Quotient.out_eq c).symm
      obtain ⟨a, ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hc
      rw [nsmulAddMonoidHom_apply, two_nsmul] at ha
      refine ⟨(c, a, a - n), ?_⟩
      change (a + (a - n) + c.out, a - (a - n)) = (m, n)
      rw [sub_sub_cancel]
      congr 1
      calc
        a + (a - n) + c.out = a + a + c.out - n := by abel
        _ = m := by rw [ha]; abel)

end Parity

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (M : AddSubgroup (ι → ℤ))

/-- The displaced partition sum restricted to an additive group of heights.
This is `ρ(M - x)` in the metric of `A`, as in arXiv:1502.04796v3, lines 398–405. -/
def subgroupMass (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑' k : M, offset A x k

theorem subgroupMass_top (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    subgroupMass ⊤ A x = ∑' k, offset A x k :=
  tsum_subtype_eq_of_support_subset (f := offset A x) (s := (Set.univ : Set (ι → ℤ)))
    (Set.subset_univ _)

theorem summable_subgroupOffset (hA : A.PosDef) (x : ι → ℝ) :
    Summable fun k : M ↦ offset A x k :=
  (summable_offset hA x).subtype (· ∈ M)

theorem subgroupMass_pos (hA : A.PosDef) (x : ι → ℝ) : 0 < subgroupMass M A x :=
  (summable_subgroupOffset M hA x).tsum_pos (fun k ↦ (offset_pos A x k).le)
    0 (offset_pos A x (0 : M))

/-- The factor `exp (-(π/2) v·Av)` with `v = 2a + c - z`, where `c` also denotes the chosen
representative of the class. See arXiv:1502.04796v3, lines 444–455. -/
def parityFactor (A : Matrix ι ι ℝ) (z : ι → ℝ) (c : ParityClass M) (a : M) : ℝ :=
  let v := embed (a : ι → ℤ) + embed a + embed c.out - z
  Real.exp (-π / 2 * (v ⬝ᵥ A *ᵥ v))

/-- The sum over `a ∈ M` of `exp (-(π/2) v·Av)` with `v = 2a + c - z`. It is one entry of the
vector in arXiv:1502.04796v3, lines 450–455. -/
def parityMass (A : Matrix ι ι ℝ) (z : ι → ℝ) (c : ParityClass M) : ℝ :=
  ∑' a : M, parityFactor M A z c a

private theorem parityFactor_mul (A : Matrix ι ι ℝ) (x y : ι → ℝ)
    (c : ParityClass M) (a b : M) :
    offset A x ((a + b + c.out : M) : ι → ℤ) * offset A y ((a - b : M) : ι → ℤ) =
      parityFactor M A (x + y) c a * parityFactor M A (x - y) c b := by
  let u := embed ((a + b + c.out : M) : ι → ℤ) - x
  let v := embed ((a - b : M) : ι → ℤ) - y
  have hp : embed a + embed a + embed c.out - (x + y) = u + v := by
    ext i
    simp [u, v, embed]
    ring
  have hm : embed b + embed b + embed c.out - (x - y) = u - v := by
    ext i
    simp [u, v, embed]
    ring
  change Real.exp (-π * (u ⬝ᵥ A *ᵥ u)) * Real.exp (-π * (v ⬝ᵥ A *ᵥ v)) = _
  unfold parityFactor
  dsimp only
  rw [hp, hm, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub]
  ring

/-- **The product formula**, equation (3) of arXiv:1502.04796v3: the sum over `c ∈ M / 2M` of
`parityMass M A (x+y) c · parityMass M A (x-y) c` converges to
`subgroupMass M A x · subgroupMass M A y`. The index of `2M` in `M` and that of `M` in `ℤ^ι` are
arbitrary. -/
theorem hasSum_parityMass_mul (hA : A.PosDef) (x y : ι → ℝ) :
    HasSum (fun c ↦ parityMass M A (x + y) c * parityMass M A (x - y) c)
      (subgroupMass M A x * subgroupMass M A y) := by
  let f : M × M → ℝ := fun z ↦ offset A x z.1 * offset A y z.2
  have hx := summable_subgroupOffset M hA x
  have hy := summable_subgroupOffset M hA y
  have hf : Summable f := hx.mul_of_nonneg hy
    (fun k ↦ (offset_pos A x k).le) (fun k ↦ (offset_pos A y k).le)
  have he : Summable (f ∘ parityEquiv M) := (parityEquiv M).summable_iff.mpr hf
  unfold subgroupMass
  rw [hx.tsum_mul_tsum hy hf, ← (parityEquiv M).tsum_eq f]
  change HasSum _ (∑' t, (f ∘ parityEquiv M) t)
  rw [he.tsum_prod]
  convert he.prod.hasSum using 1
  funext c
  rw [(he.prod_factor c).tsum_prod]
  change _ = ∑' a : M, ∑' b : M,
    offset A x ((a + b + c.out : M) : ι → ℤ) * offset A y ((a - b : M) : ι → ℤ)
  simp_rw [parityFactor_mul, tsum_mul_left, tsum_mul_right]
  rfl

/-- The sum over the classes of `(parityMass M A x c)²` is
`subgroupMass M A x · subgroupMass M A 0`. See arXiv:1502.04796v3, lines 456–460. -/
theorem hasSum_parityMass_sq (hA : A.PosDef) (x : ι → ℝ) :
    HasSum (fun c ↦ parityMass M A x c ^ 2)
      (subgroupMass M A x * subgroupMass M A 0) := by
  simpa only [add_zero, sub_zero, sq] using hasSum_parityMass_mul M hA x 0

/-- Theorem 2.1 of Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 398–405: with
`ρ = subgroupMass M A`, `ρ(x)² ρ(y)² ≤ ρ(0)² ρ(x+y) ρ(x-y)`. -/
theorem subgroupMass_mul_sq_le (hA : A.PosDef) (x y : ι → ℝ) :
    subgroupMass M A x ^ 2 * subgroupMass M A y ^ 2 ≤
      subgroupMass M A 0 ^ 2 * subgroupMass M A (x + y) * subgroupMass M A (x - y) := by
  have hp := hasSum_parityMass_sq M hA (x + y)
  have hm := hasSum_parityMass_sq M hA (x - y)
  have h := hasSum_parityMass_mul M hA x y
  rw [← mul_pow, show subgroupMass M A 0 ^ 2 * subgroupMass M A (x + y) *
      subgroupMass M A (x - y) = (subgroupMass M A (x + y) * subgroupMass M A 0) *
        (subgroupMass M A (x - y) * subgroupMass M A 0) by ring]
  exact le_of_tendsto_of_tendsto' (h.pow 2) (Filter.Tendsto.mul hp hm) fun s ↦
    Finset.sum_mul_sq_le_sq_mul_sq s (parityMass M A (x + y)) (parityMass M A (x - y))

/-- The normalized displaced sum `subgroupMass M A x / subgroupMass M A 0`, which is `f_M` of
arXiv:1502.04796v3, lines 506–526. -/
def subgroupRatio (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  subgroupMass M A x / subgroupMass M A 0

theorem subgroupRatio_pos (hA : A.PosDef) (x : ι → ℝ) : 0 < subgroupRatio M A x :=
  div_pos (subgroupMass_pos M hA x) (subgroupMass_pos M hA 0)

theorem subgroupRatio_zero (hA : A.PosDef) : subgroupRatio M A 0 = 1 :=
  div_self (subgroupMass_pos M hA 0).ne'

/-- Equation (4a) of arXiv:1502.04796v3 for two arbitrary displacements: with
`f = subgroupRatio M A`, `f(x)² f(y)² ≤ f(x+y) f(x-y)`. -/
theorem subgroupRatio_mul_sq_le (hA : A.PosDef) (x y : ι → ℝ) :
    subgroupRatio M A x ^ 2 * subgroupRatio M A y ^ 2 ≤
      subgroupRatio M A (x + y) * subgroupRatio M A (x - y) := by
  have h := subgroupMass_pos M hA 0
  unfold subgroupRatio
  field_simp
  exact subgroupMass_mul_sq_le M hA x y

/-- Equation (4b) of arXiv:1502.04796v3: with `f = subgroupRatio M A`, `f(x)⁴ ≤ f(2x)`. -/
theorem subgroupRatio_pow_four_le (hA : A.PosDef) (x : ι → ℝ) :
    subgroupRatio M A x ^ 4 ≤ subgroupRatio M A (2 • x) := by
  have h := subgroupRatio_mul_sq_le M hA x x
  rw [sub_self, subgroupRatio_zero M hA, mul_one] at h
  rw [two_nsmul, show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact h

/-- Equation (4c) of arXiv:1502.04796v3: with `f = subgroupRatio M A`,
`f(x) f(y) ≤ (f(x+y) + f(x-y)) / 2`. -/
theorem subgroupRatio_mul_le (hA : A.PosDef) (x y : ι → ℝ) :
    subgroupRatio M A x * subgroupRatio M A y ≤
      (subgroupRatio M A (x + y) + subgroupRatio M A (x - y)) / 2 := by
  have hp := subgroupRatio_pos M hA (x + y)
  have hm := subgroupRatio_pos M hA (x - y)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (subgroupRatio_mul_sq_le M hA x y).trans
    (by nlinarith [sq_nonneg (subgroupRatio M A (x + y) - subgroupRatio M A (x - y))])

end ManyBody.IntegerGaussian
