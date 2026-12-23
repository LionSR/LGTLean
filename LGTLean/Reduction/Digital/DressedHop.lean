/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionModes
import LGTLean.Reduction.Digital.GaugeMatter
import LGTLean.Reduction.Digital.TrotterMatter

/-!
# Dressed hops

A dressed hop is the operator `ψ†_x W ψ_y = Σ_{ab} ψ†_{x a} W_{ab} ψ_{y b}` with a matrix `W` of
operators, for instance the Wilson line of a path. If the entries of the matrices lie in a
commutative algebra commuting with the fermions (`GaugeSystem.IsCoefficientAlgebra`), the dressed
hops are closed under commutators:
`[ψ†_x W ψ_y, ψ†_{x'} W' ψ_{y'}] = δ_{y x'} ψ†_x W W' ψ_{y'} - δ_{y' x} ψ†_{x'} W' W ψ_y`.
The number operator of a vertex is the dressed hop from the vertex to itself with `W = 1`, so its
commutators are a special case. In a C*-algebra the Hermitian and the anti-Hermitian part of a
dressed hop with a unitary matrix `W` have norm at most `d_U`, the number of components. These are
the computations of arXiv:1804.02082, lines 1104–1136, for the gauge–matter terms.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: Appendix `App:error`
(lines 1099–1182).

## Main definitions

* `LGT.Matter.number` — the number operator of a matter site, summed over the components.
* `LGT.GaugeSystem.dressedHop`, `LGT.GaugeSystem.dressedBond` — `ψ†_x W ψ_y` with an arbitrary
  matrix of operators, and a hop with its reverse.
* `LGT.GaugeSystem.IsCoefficientAlgebra` — a commutative algebra of coefficients commuting
  with the fermions.

## Main results

* `LGT.GaugeSystem.lie_dressedHop_dressedHop` — the one-body commutator.
* `LGT.GaugeSystem.lie_matterEmb_number_dressedBond` — the commutator of the number operator of a
  vertex with a bond.
* `LGT.GaugeSystem.norm_dressedBond_le` — the norm `|t| d_U` of a bond.
-/

open Matrix ProductFormula

namespace LGT

/-! ### The number operator of a matter site -/

namespace Matter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (m : Matter D A)

/-- **The number operator** `N = Σ_a ψ†_a ψ_a` of a matter site, summed over the components of
the multiplet. The mass term of arXiv:1804.02082 is `M (-1)^x N(x)` (line 1131). -/
def number : A :=
  ∑ a, m.ψdag a * m.ψ a

variable {m}

/-- The number operator commutes with a string element, which anticommutes with both
multiplets. -/
theorem IsJWString.commute_number {τ : A} (hτ : m.IsJWString τ) : Commute m.number τ :=
  Commute.sum_left _ _ _ fun b _ ↦ by
    have h₁ : m.ψ b * τ = -(τ * m.ψ b) := by rw [hτ.anticomm_ψ, neg_neg]
    have h₂ : m.ψdag b * τ = -(τ * m.ψdag b) := by rw [hτ.anticomm_ψdag, neg_neg]
    unfold Commute SemiconjBy
    calc m.ψdag b * m.ψ b * τ = -(m.ψdag b * τ * m.ψ b) := by rw [mul_assoc, h₁]; noncomm_ring
      _ = τ * (m.ψdag b * m.ψ b) := by rw [h₂]; noncomm_ring

end Matter

namespace GaugeSystem

/-! ### The commutator of two dressed hops -/

section OneBody

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  (τ : ∀ v, AM v) [LinearOrder V] [Fintype V]

/-- **The dressed hop** `ψ†_x W ψ_y = Σ_{ab} ψ†_{x a} W_{ab} ψ_{y b}` with an arbitrary matrix
`W` of operators. For the Wilson line of a path it is the fermionic hopping term; for
`W = 1` the free tunnelling `ψ†_x · ψ_y` of arXiv:1804.02082, lines 1112–1118. -/
def dressedHop (x : V) (W : Matrix n n 𝒜) (y : V) : 𝒜 :=
  S.jwCreation τ x ⬝ᵥ (W *ᵥ S.jwAnnihilation τ y)

theorem fermionHopping_eq_dressedHop {x y : V} (p : Λ.Path x y) :
    S.fermionHopping τ p = S.dressedHop τ x (S.wilsonLine p) y :=
  rfl

/-- A dressed hop as `Σ_{ab} W_{ab} ψ†_{x a} ψ_{y b}` when the entries of `W` commute with the
creation operators at `x`. -/
theorem dressedHop_eq_sum {x y : V} {W : Matrix n n 𝒜}
    (hW : ∀ a b, Commute (W a b) (S.jwCreation τ x a)) :
    S.dressedHop τ x W y = ∑ a, ∑ b, W a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b) := by
  simp only [dressedHop, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, (hW a b).eq]

/-- **An algebra of coefficients** for the fermions: a subalgebra whose elements commute with one
another and with every global fermion operator. With commuting link entries the entries of the
Wilson lines lie in such an algebra; in the group-element basis it is spanned by the
projections `|g⟩⟨g|` of the links (arXiv:1804.02082, lines 1104–1118, where the link
operators are moved through the fermions). -/
structure IsCoefficientAlgebra (A : Subalgebra 𝕜 𝒜) : Prop where
  /-- The coefficients commute with one another. -/
  commute : ∀ a ∈ A, ∀ b ∈ A, Commute a b
  /-- The coefficients commute with the creation operators. -/
  commute_jwCreation : ∀ a ∈ A, ∀ z c, Commute a (S.jwCreation τ z c)
  /-- The coefficients commute with the annihilation operators. -/
  commute_jwAnnihilation : ∀ a ∈ A, ∀ z c, Commute a (S.jwAnnihilation τ z c)

omit [Fintype V] [LinearOrder V] [DecidableEq n] in
theorem mul_apply_mem {A : Subalgebra 𝕜 𝒜} {W W' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hW' : ∀ a b, W' a b ∈ A) (a b : n) : (W * W') a b ∈ A := by
  rw [Matrix.mul_apply]
  exact sum_mem fun c _ ↦ mul_mem (hW a c) (hW' c b)

variable {S τ}

theorem sum_mul_ite_anticomm_eq {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (x y x' y' : V) :
    ∑ a, ∑ b, ∑ c, ∑ d, W a b * W' c d *
        (if y = x' ∧ b = c then S.jwCreation τ x a * S.jwAnnihilation τ y' d else 0) =
      if y = x' then S.dressedHop τ x (W * W') y' else 0 := by
  by_cases h : y = x'
  · subst h
    simp only [true_and, ite_true]
    rw [S.dressedHop_eq_sum τ fun a b ↦ hA.commute_jwCreation _ (mul_apply_mem hW hW' a b) x a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [h]

/-- **The commutator of two dressed hops is a dressed hop** (the one-body commutator): for
coefficients in an algebra of coefficients and fermions satisfying the canonical
anticommutation relations,
`[ψ†_x W ψ_y, ψ†_{x'} W' ψ_{y'}] = δ_{y x'} ψ†_x W W' ψ_{y'} - δ_{y' x} ψ†_{x'} W' W ψ_y`.
This is the computation of arXiv:1804.02082, lines 1104–1118: the commutator of two
gauge–matter terms meeting at a vertex is a tunnelling term along the composed path. -/
theorem lie_dressedHop_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (x y x' y' : V) :
    ⁅S.dressedHop τ x W y, S.dressedHop τ x' W' y'⁆ =
      (if y = x' then S.dressedHop τ x (W * W') y' else 0) -
        (if y' = x then S.dressedHop τ x' (W' * W) y else 0) := by
  have term : ∀ a b c d,
      ⁅W a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b),
        W' c d * (S.jwCreation τ x' c * S.jwAnnihilation τ y' d)⁆ =
      W a b * W' c d *
          (if y = x' ∧ b = c then S.jwCreation τ x a * S.jwAnnihilation τ y' d else 0) -
        W' c d * W a b *
          (if y' = x ∧ d = a then S.jwCreation τ x' c * S.jwAnnihilation τ y b else 0) := by
    intro a b c d
    have h₁ : Commute (W' c d) (S.jwCreation τ x a * S.jwAnnihilation τ y b) :=
      (hA.commute_jwCreation _ (hW' c d) x a).mul_right
        (hA.commute_jwAnnihilation _ (hW' c d) y b)
    have h₂ : Commute (W a b) (S.jwCreation τ x' c * S.jwAnnihilation τ y' d) :=
      (hA.commute_jwCreation _ (hW a b) x' c).mul_right
        (hA.commute_jwAnnihilation _ (hW a b) y' d)
    have hf := mul_mul_sub_mul_mul_of_anticomm (S.jwAnnihilation_jwCreation hτ hc y x' b c)
      (S.jwAnnihilation_jwCreation hτ hc y' x d a) (S.jwCreation_anticomm hτ hc x x' a c)
      (S.jwAnnihilation_anticomm hτ hc y y' b d)
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul] at hf
    have e₁ : W a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b) *
        (W' c d * (S.jwCreation τ x' c * S.jwAnnihilation τ y' d)) =
        W a b * W' c d * (S.jwCreation τ x a * S.jwAnnihilation τ y b *
          (S.jwCreation τ x' c * S.jwAnnihilation τ y' d)) := by
      rw [mul_assoc, ← mul_assoc (S.jwCreation τ x a * _), ← h₁.eq]; noncomm_ring
    have e₂ : W' c d * (S.jwCreation τ x' c * S.jwAnnihilation τ y' d) *
        (W a b * (S.jwCreation τ x a * S.jwAnnihilation τ y b)) =
        W' c d * W a b * (S.jwCreation τ x' c * S.jwAnnihilation τ y' d *
          (S.jwCreation τ x a * S.jwAnnihilation τ y b)) := by
      rw [mul_assoc, ← mul_assoc (S.jwCreation τ x' c * _), ← h₂.eq]; noncomm_ring
    rw [Ring.lie_def, e₁, e₂, (hA.commute _ (hW' c d) _ (hW a b)).eq, ← mul_sub, hf, mul_sub]
  rw [S.dressedHop_eq_sum τ (fun a b ↦ hA.commute_jwCreation _ (hW a b) x a),
    S.dressedHop_eq_sum τ (fun a b ↦ hA.commute_jwCreation _ (hW' a b) x' a)]
  simp only [ProductFormula.finset_sum_lie, ProductFormula.lie_finset_sum, term,
    Finset.sum_sub_distrib]
  rw [sum_sum_sum_sum_comm, sum_mul_ite_anticomm_eq hA hW hW' x y x' y',
    sum_mul_ite_anticomm_eq hA hW' hW x' y' x y]

/-- `[t a + t' a', s b + s' b']` expanded by bilinearity. -/
theorem lie_smul_add_smul (t t' s s' : 𝕜) (a a' b b' : 𝒜) :
    ⁅t • a + t' • a', s • b + s' • b'⁆ = (t * s) • ⁅a, b⁆ + (t * s') • ⁅a, b'⁆ +
      (t' * s) • ⁅a', b⁆ + (t' * s') • ⁅a', b'⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    smul_sub]
  simp only [mul_comm s t, mul_comm s' t, mul_comm s t', mul_comm s' t']
  abel

variable (S τ) in
/-- **A dressed bond** `t ψ†_x W ψ_y + t' ψ†_y W' ψ_x`: a hop and its reverse. For the link
variable `W = U_e`, `W' = U_e†` and `t' = t̄` it is the gauge–matter term
`λ (ψ†_x U ψ_y + h.c.)` of arXiv:1804.02082, lines 1104–1106. -/
def dressedBond (t t' : 𝕜) (x : V) (W W' : Matrix n n 𝒜) (y : V) : 𝒜 :=
  t • S.dressedHop τ x W y + t' • S.dressedHop τ y W' x

/-- A dressed bond read in the other direction. -/
theorem dressedBond_comm (t t' : 𝕜) (x : V) (W W' : Matrix n n 𝒜) (y : V) :
    S.dressedBond τ t t' x W W' y = S.dressedBond τ t' t y W' W x :=
  add_comm _ _

/-- **The commutator of two dressed bonds meeting at one vertex**: for bonds from `v` to `y` and
from `v` to `z`, with `v, y, z` distinct,
`[t A + t' A', s B + s' B'] = t' s ψ†_y W' X ψ_z - t s' ψ†_z X' W ψ_y`, a single tunnelling term
from `y` to `z` along the path through `v` and its reverse. arXiv:1804.02082, lines 1104–1118;
the bonds `H_{GM,i}` and `H_{GM,j}` meeting at `x` give `ψ†_n(x + k_i) U† U ψ_n(x + k_j) - h.c.`.
-/
theorem lie_dressedBond_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' X X' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hX' : ∀ a b, X' a b ∈ A) {v y z : V} (hvy : v ≠ y) (hvz : v ≠ z)
    (hyz : y ≠ z) (t t' s s' : 𝕜) :
    ⁅S.dressedBond τ t t' v W W' y, S.dressedBond τ s s' v X X' z⁆ =
      (t' * s) • S.dressedHop τ y (W' * X) z - (t * s') • S.dressedHop τ z (X' * W) y := by
  rw [dressedBond, dressedBond, lie_smul_add_smul, lie_dressedHop_dressedHop hτ hc hA hW hX,
    lie_dressedHop_dressedHop hτ hc hA hW hX', lie_dressedHop_dressedHop hτ hc hA hW' hX,
    lie_dressedHop_dressedHop hτ hc hA hW' hX']
  simp only [hvy.symm, hvz.symm, hyz, hyz.symm, hvy, hvz, ite_true, ite_false, sub_zero,
    zero_sub, smul_zero, smul_neg, zero_add, add_zero]
  abel

variable (S τ) in
/-- The gauge–matter term of a link is the dressed bond of its link variable and reverse link
variable: `H_GM(e) = t ψ†_x U_e ψ_y + t' ψ†_y U_e^{rev} ψ_x` (arXiv:1607.08121, lines 410–418). -/
theorem gaugeMatterTerm_eq_dressedBond (t t' : 𝕜) (e : E) :
    S.gaugeMatterTerm τ t t' e =
      S.dressedBond τ t t' (Λ.src e) (S.U e) (S.Urev e) (Λ.dst e) := by
  simp only [gaugeMatterTerm, dressedBond, fermionHopping_eq_dressedHop, wilsonLine_forward,
    wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]

/-- **The number operator of a vertex is the free tunnelling term from the vertex to itself**,
`N_v = Σ_a ψ†_{v a} ψ_{v a}`: the strings cancel. -/
theorem matterEmb_number_eq_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (v : V) :
    S.matterEmb v (S.matter v).number = S.dressedHop τ v 1 v := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  simp only [dressedHop, Matrix.one_mulVec, dotProduct, jwCreation, jwAnnihilation, creation,
    annihilation, Function.comp_apply, S.jw_same τ hτ2, Matter.number, map_sum]

/-- **The number operator of a vertex and a dressed bond**:
`[N_v, t A + t' A'] = (δ_{vx} - δ_{vy}) (t A - t' A')` for the bond from `x` to `y` with
coefficients in an algebra of coefficients. arXiv:1804.02082, lines 1125–1133. -/
theorem lie_matterEmb_number_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (v x y : V)
    (t t' : 𝕜) :
    ⁅S.matterEmb v (S.matter v).number, S.dressedBond τ t t' x W W' y⁆ =
      ((if v = x then 1 else 0) - (if v = y then 1 else 0) : 𝕜) •
        S.dressedBond τ t (-t') x W W' y := by
  have h1 : ∀ a b, (1 : Matrix n n 𝒜) a b ∈ A := fun a b ↦ by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hadd : ∀ N a b : 𝒜, ⁅N, t • a + t' • b⁆ = t • ⁅N, a⁆ + t' • ⁅N, b⁆ := fun N a b ↦ by
    simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [matterEmb_number_eq_dressedHop hτ, dressedBond, hadd,
    lie_dressedHop_dressedHop hτ hc hA h1 hW, lie_dressedHop_dressedHop hτ hc hA h1 hW',
    dressedBond]
  rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;>
    simp [*, ne_comm.mp, eq_comm, sub_eq_add_neg]

end OneBody

/-! ### Norms in a C*-algebra -/

section CStarGauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [StarRing 𝒜] [CStarRing 𝒜] [StarModule ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V] [Fintype V]
  {A : StarSubalgebra ℂ 𝒜}

omit [StarRing 𝒜] [CStarRing 𝒜] [StarModule ℂ 𝒜] in
/-- A dressed hop is linear in its matrix. -/
theorem dressedHop_smul (x y : V) (c : ℂ) (W : Matrix n n 𝒜) :
    S.dressedHop τ x (c • W) y = c • S.dressedHop τ x W y := by
  rw [dressedHop, smul_mulVec, dotProduct_smul, dressedHop]

omit [CStarRing 𝒜] in
/-- **The adjoint of a dressed hop** is the dressed hop back with the adjoint matrix,
`(ψ†_x W ψ_y)† = ψ†_y W† ψ_x`, when `ψ_x† = ψ†_x` and the entries of `W` lie in a star algebra
of coefficients. -/
theorem star_dressedHop (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (x y : V) : star (S.dressedHop τ x W y) = S.dressedHop τ y Wᴴ x := by
  have hstar' : ∀ x a, star (S.jwCreation τ x a) = S.jwAnnihilation τ x a := fun x a ↦ by
    rw [← hstar, star_star]
  have hs : ∀ a b, star (W a b) ∈ A.toSubalgebra := fun a b ↦
    (star_mem (hW a b) : star (W a b) ∈ A)
  rw [S.dressedHop_eq_sum τ fun a b ↦ hA.commute_jwCreation _ (hW a b) x a,
    S.dressedHop_eq_sum τ (W := Wᴴ) fun a b ↦ hA.commute_jwCreation _ (hs b a) y a]
  simp only [star_sum, star_mul, hstar, hstar', conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  exact ((hA.commute_jwCreation _ (hs a b) y b).mul_right
    (hA.commute_jwAnnihilation _ (hs a b) x a)).eq.symm

omit [StarModule ℂ 𝒜] in
/-- **The norm of the number operator of a vertex** is at most the number `d_U = #n` of
components: each `ψ†_a ψ_a` is a projection. The mass term `M (-1)^x N(x)` of arXiv:1804.02082
(line 1131) therefore has norm at most `|M| d_U`. -/
theorem norm_matterEmb_number_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a) (v : V) :
    ‖S.matterEmb v (S.matter v).number‖ ≤ Fintype.card n := by
  have hp : ∀ a, IsStarProjection (S.jwCreation τ v a * S.jwAnnihilation τ v a) := fun a ↦ by
    have h1 := S.jwAnnihilation_jwCreation hτ hc v v a a
    simp only [and_self, ite_true] at h1
    have h2 : S.jwAnnihilation τ v a * S.jwAnnihilation τ v a = 0 := by
      have h := S.jwAnnihilation_anticomm hτ hc v v a a
      rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h
    refine ⟨?_, by rw [← hstar]; exact IsSelfAdjoint.star_mul_self _⟩
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc (S.jwAnnihilation τ v a), eq_sub_of_add_eq h1,
      sub_mul, one_mul, mul_assoc _ _ (S.jwAnnihilation τ v a), h2, mul_zero, sub_zero]
  rw [matterEmb_number_eq_dressedHop hτ, dressedHop, Matrix.one_mulVec, dotProduct]
  refine (norm_sum_le_of_le _ fun a _ ↦ (hp a).norm_le).trans_eq ?_
  simp

/-- **The norm of a dressed bond**: for fermions with `ψ_x† = ψ†_x` satisfying the canonical
anticommutation relations in a C*-algebra and a matrix `W` with `W† W = 1` and entries in a
commutative star algebra of coefficients, `‖t ψ†_x W ψ_y ± t̄ ψ†_y W† ψ_x‖ ≤ |t| d_U` for `x ≠ y`,
`d_U = #n` the dimension of the representation. With the sign `+` this is the norm
`λ_{GM} d_U` of the gauge–matter term of a link, arXiv:1804.02082, line 1122; with the sign `-`,
multiplied by the mass difference `±2M` of the end points, it is the commutator `[H_M, H_GM(e)]`
of lines 1125–1136. -/
theorem norm_dressedBond_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {x y : V} (hxy : x ≠ y) {t t' : ℂ} (ht : t' = star t ∨ t' = -star t) :
    ‖S.dressedBond τ t t' x W Wᴴ y‖ ≤ ‖t‖ * Fintype.card n := by
  obtain ⟨u, hu, htu⟩ : ∃ u : ℂ, star u * u = 1 ∧ t = (‖t‖ : ℂ) * u := by
    rcases eq_or_ne t 0 with rfl | h0
    · exact ⟨1, by simp, by simp⟩
    · have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      refine ⟨t / ‖t‖, ?_, by field_simp⟩
      rw [Complex.star_def, Complex.conj_mul', norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr h0)]
      norm_num
  have hW' : ∀ a b, (u • W) a b ∈ A := fun a b ↦ A.smul_mem (hW a b) u
  have hWu' : (u • W)ᴴ * (u • W) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, hWu, one_smul]
  have h := norm_star_dotProduct_mulVec_sub_star_le hA.commute
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha x c)
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha y c)
    (S.jwAnnihilation_anticomm hτ hc x x)
    (fun a b ↦ by rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp)
    (S.jwAnnihilation_anticomm hτ hc y y)
    (fun a b ↦ by rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp)
    (S.jwAnnihilation_anticomm hτ hc x y)
    (fun a b ↦ by rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp [hxy]) hW' hWu'
  have e : (fun a ↦ star (S.jwAnnihilation τ x a)) ⬝ᵥ ((u • W) *ᵥ S.jwAnnihilation τ y) =
      S.dressedHop τ x (u • W) y := by simp only [hstar]; rfl
  rw [e, star_dressedHop hstar hA hW', conjTranspose_smul, dressedHop_smul, dressedHop_smul] at h
  have h1 : t • S.dressedHop τ x W y = (‖t‖ : ℂ) • u • S.dressedHop τ x W y := by
    rw [smul_smul, ← htu]
  have h2 : star t • S.dressedHop τ y Wᴴ x = (‖t‖ : ℂ) • star u • S.dressedHop τ y Wᴴ x := by
    rw [smul_smul]
    nth_rw 1 [htu]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rcases ht with rfl | rfl
  · rw [dressedBond, h1, h2, ← smul_add, norm_smul, Complex.norm_real, norm_norm]
    exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)
  · rw [dressedBond, neg_smul, ← sub_eq_add_neg, h1, h2, ← smul_sub, norm_smul,
      Complex.norm_real, norm_norm]
    exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)

omit [StarModule ℂ 𝒜] in
/-- **The difference of the number operators of two vertices has norm at most `d_U`**:
`‖ψ†_x · ψ_x - ψ†_y · ψ_y‖ ≤ d_U` for `x ≠ y`, fermions with `ψ_x† = ψ†_x` satisfying the
canonical anticommutation relations in a C*-algebra. -/
theorem norm_dressedHop_one_sub_dressedHop_one_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a) {x y : V}
    (hxy : x ≠ y) :
    ‖S.dressedHop τ x 1 x - S.dressedHop τ y 1 y‖ ≤ Fintype.card n := by
  have e : ∀ z, S.dressedHop τ z 1 z =
      ∑ a, star (S.jwAnnihilation τ z a) * S.jwAnnihilation τ z a := fun z ↦ by
    simp only [dressedHop, Matrix.one_mulVec, dotProduct, hstar]
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖star (S.jwAnnihilation τ x a) * S.jwAnnihilation τ x a -
          star (S.jwAnnihilation τ y a) * S.jwAnnihilation τ y a‖ ≤ ∑ _a : n, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ ↦ by
          refine (norm_star_mul_sub_star_mul_le_one
            (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc x x a a))
            (eq_zero_of_add_self_eq_zero (S.jwAnnihilation_anticomm hτ hc y y a a)) ?_ ?_
            (S.jwAnnihilation_anticomm hτ hc x y a a) ?_).2.2
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp
          · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]; simp [hxy]
    _ = Fintype.card n := by simp

end CStarGauge

end GaugeSystem

end LGT
