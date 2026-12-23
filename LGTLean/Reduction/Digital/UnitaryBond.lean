/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.DressedHop
import LGTLean.Reduction.Digital.Hermitian

/-!
# Unitary bonds

A unitary bond is the tunnelling term `h_b = t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with `x ≠ y` and a
unitary matrix `W` of coefficients, the form of the gauge–matter terms of a link; its current is
`j_b = t ψ†_x W ψ_y - t̄ ψ†_y W† ψ_x`. Both have norm at most `|t| d_U`, with `d_U` the number of
components. Unitary bonds are closed under commutators: for two bonds that share one end point,
`[h_b, h_{b'}] = j_c` and `[j_b, h_{b'}] = ∓ h_c`, with `c` the bond between the two other end
points, of coupling `|t_c| = |t_b| |t_{b'}|`; bonds with no common end point commute. All nested
commutators of bonds therefore reduce to single bonds, of norm `d_U` times the product of the
couplings: `λ_{GM}² d_U` for two bonds (arXiv:1804.02082, line 1120) and `λ_{GM}³ d_U` for three
(line 1171), against `2 λ² d_U²` and `4 λ³ d_U³` from the norms of the bonds. The commutator of a
bond with the number operator of a vertex is its current up to a sign, which gives the bounds with
one or two mass terms (lines 1133–1136 and 1163–1164).

In the group-element basis the functions of the link configuration are an algebra of
coefficients, and the gauge–matter term of every link is a unitary bond
(`Digital.linkBond`, `Digital.gaugeMatterTerm_eq_unitaryBondTerm`).

Sources: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, Appendix `App:error`
(lines 1099–1182); Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, lines 227–231 and 410–418.

## Main definitions

* `LGT.GaugeSystem.UnitaryBond` — a hop with a unitary matrix of coefficients and its reverse.
* `LGT.GaugeSystem.UnitaryBond.through` — the bond between the far end points of two bonds that
  start at one vertex.
* `LGT.GaugeSystem.unitaryBondTerm`, `LGT.GaugeSystem.unitaryBondCurrent` — `h_b` and `j_b`.
* `LGT.Digital.linkDiagonalAlgebra`, `LGT.Digital.linkBond` — the coefficients and the bonds of
  the group-element basis.

## Main results

* `LGT.GaugeSystem.exists_lie_unitaryBond_eq` — the commutator of two bonds is a bond.
* `LGT.GaugeSystem.norm_lie_unitaryBondTerm_le`, `LGT.GaugeSystem.norm_lie_unitaryBondCurrent_le`,
  `LGT.GaugeSystem.norm_lie_lie_unitaryBondTerm_le` — the norms of the commutators.
* `LGT.GaugeSystem.lie_lie_unitaryBondTerm_eq_zero` — a third bond with no far end point of the
  first two commutes with their commutator.
-/

open Matrix ProductFormula

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ v, Ring (AM v)]

section UnitaryBond

variable {D : G →* Matrix n n ℂ} [∀ e, Algebra ℂ (AL e)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  {A : StarSubalgebra ℂ 𝒜}

/-- **A unitary bond**: the data of a gauge–matter term `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x` with
`x ≠ y` and a unitary matrix `W` of coefficients in a star algebra, the form of the bonds
`λ_{GM} (ψ†_x U ψ_y + h.c.)` of arXiv:1804.02082, lines 395–401 and 1104–1106. -/
structure UnitaryBond (V n : Type*) [Fintype n] [DecidableEq n] (A : StarSubalgebra ℂ 𝒜) where
  /-- The vertex where the hop starts. -/
  src : V
  /-- The vertex where the hop ends. -/
  dst : V
  /-- The coupling `t` of the hop. -/
  coupling : ℂ
  /-- The matrix `W` of the hop. -/
  mat : Matrix n n 𝒜
  /-- The two end points differ. -/
  src_ne_dst : src ≠ dst
  /-- The entries of `W` lie in the coefficient algebra. -/
  mat_mem : ∀ a b, mat a b ∈ A
  /-- `W† W = 1`. -/
  conjTranspose_mul_self : matᴴ * mat = 1
  /-- `W W† = 1`. -/
  mul_conjTranspose_self : mat * matᴴ = 1

namespace UnitaryBond

variable (b : UnitaryBond V n A)

/-- The end points of a unitary bond. -/
def verts : Finset V :=
  {b.src, b.dst}

/-- The same bond read from the other end: `t̄ ψ†_y W† ψ_x + t ψ†_x W ψ_y`. -/
def reverse : UnitaryBond V n A where
  src := b.dst
  dst := b.src
  coupling := star b.coupling
  mat := b.matᴴ
  src_ne_dst := b.src_ne_dst.symm
  mat_mem a c := star_mem (b.mat_mem c a)
  conjTranspose_mul_self := by
    rw [conjTranspose_conjTranspose]; exact b.mul_conjTranspose_self
  mul_conjTranspose_self := by
    rw [conjTranspose_conjTranspose]; exact b.conjTranspose_mul_self

/-- **The bond between the far end points** of a bond from `v` to `y` and a bond from `v` to `z`:
`t̄ s ψ†_y W† X ψ_z + h.c.`, the tunnelling along the path `y, v, z` of arXiv:1804.02082,
lines 1104–1118. -/
def through (b b' : UnitaryBond V n A) (hne : b.dst ≠ b'.dst) : UnitaryBond V n A where
  src := b.dst
  dst := b'.dst
  coupling := star b.coupling * b'.coupling
  mat := b.matᴴ * b'.mat
  src_ne_dst := hne
  mat_mem := mul_apply_mem (A := A.toSubalgebra)
    (fun a c ↦ star_mem (s := A) (b.mat_mem c a)) b'.mat_mem
  conjTranspose_mul_self := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc b.mat, b.mul_conjTranspose_self, Matrix.one_mul,
      b'.conjTranspose_mul_self]
  mul_conjTranspose_self := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc b'.mat, b'.mul_conjTranspose_self, Matrix.one_mul,
      b.conjTranspose_mul_self]

omit [LinearOrder V] in
/-- The entries of `W†` lie in the coefficient algebra. -/
theorem conjTranspose_mem (a c : n) : b.matᴴ a c ∈ A :=
  star_mem (b.mat_mem c a)

end UnitaryBond

variable [Fintype V]

variable (S τ) in
/-- **The Hermitian term of a unitary bond**, `t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x`. -/
def unitaryBondTerm (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (star b.coupling) b.src b.mat b.matᴴ b.dst

variable (S τ) in
/-- **The current of a unitary bond**, `t ψ†_x W ψ_y - t̄ ψ†_y W† ψ_x`: the commutator of the
number operator at `x` with the bond (`lie_matterEmb_number_unitaryBondTerm`). -/
def unitaryBondCurrent (b : UnitaryBond V n A) : 𝒜 :=
  S.dressedBond τ b.coupling (-star b.coupling) b.src b.mat b.matᴴ b.dst

/-- **A bond read from either end point**: the term does not change, and the current changes at
most by a sign. -/
theorem UnitaryBond.exists_src_eq (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)
    (b : UnitaryBond V n A) {v : V} (hv : v ∈ b.verts) :
    ∃ c : UnitaryBond V n A, c.src = v ∧ b.verts = {v, c.dst} ∧ ‖c.coupling‖ = ‖b.coupling‖ ∧
      S.unitaryBondTerm τ b = S.unitaryBondTerm τ c ∧
        (S.unitaryBondCurrent τ b = S.unitaryBondCurrent τ c ∨
          S.unitaryBondCurrent τ b = -S.unitaryBondCurrent τ c) := by
  simp only [UnitaryBond.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, rfl, rfl, rfl, rfl, .inl rfl⟩
  · refine ⟨b.reverse, rfl, Finset.pair_comm _ _, norm_star _, ?_, .inr ?_⟩
    · simp only [unitaryBondTerm, UnitaryBond.reverse, star_star, conjTranspose_conjTranspose]
      exact dressedBond_comm (S := S) (τ := τ) _ _ _ _ _ _
    · simp only [unitaryBondCurrent, UnitaryBond.reverse, star_star,
        conjTranspose_conjTranspose, dressedBond, neg_smul, neg_add_rev, neg_neg]

variable (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
  (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
  (hA : S.IsCoefficientAlgebra τ A.toSubalgebra)

/-! ### Commutators -/

section Commutator

include hτ hc hA

/-- **Bonds with no common end point commute**, whether or not they share links: only bonds
meeting at a vertex contribute in arXiv:1804.02082, lines 1104–1122. -/
theorem lie_unitaryBond_eq_zero {b b' : UnitaryBond V n A} (hd : Disjoint b.verts b'.verts) :
    ⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆ = 0 ∧
      ⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆ = 0 := by
  simp only [UnitaryBond.verts, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hd
  have key : ∀ t : ℂ, ⁅S.dressedBond τ b.coupling t b.src b.mat b.matᴴ b.dst,
      S.unitaryBondTerm τ b'⁆ = 0 := fun t ↦ by
    rw [unitaryBondTerm, dressedBond, dressedBond, lie_smul_add_smul,
      lie_dressedHop_dressedHop hτ hc hA b.mat_mem b'.mat_mem,
      lie_dressedHop_dressedHop hτ hc hA b.mat_mem b'.conjTranspose_mem,
      lie_dressedHop_dressedHop hτ hc hA b.conjTranspose_mem b'.mat_mem,
      lie_dressedHop_dressedHop hτ hc hA b.conjTranspose_mem b'.conjTranspose_mem]
    simp [h₁, h₂, h₃, h₄, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]
  exact ⟨key _, key _⟩

/-- **The commutator of two bonds that share one end point is a bond** `c` between the two other
end points, with `|t_c| = |t_b| |t_{b'}|`: `[h_b, h_{b'}] = j_c` and `[j_b, h_{b'}] = ± h_c`.
arXiv:1804.02082, lines 1104–1118: the bonds `H_{GM,i}` and `H_{GM,j}` meeting at `x` give
`ψ†_n(x + k_i) U† U ψ_n(x + k_j) - h.c.`. -/
theorem exists_lie_unitaryBond_eq {b b' : UnitaryBond V n A} (hd : ¬Disjoint b.verts b'.verts)
    (hne : b.verts ≠ b'.verts) :
    ∃ c : UnitaryBond V n A, c.verts = symmDiff b.verts b'.verts ∧
      ‖c.coupling‖ = ‖b.coupling‖ * ‖b'.coupling‖ ∧
      ⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆ = S.unitaryBondCurrent τ c ∧
        (⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆ = S.unitaryBondTerm τ c ∨
          ⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆ = -S.unitaryBondTerm τ c) := by
  obtain ⟨v, hv, hv'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨c, rfl, hbv, hbn, hbt, hbj⟩ := b.exists_src_eq S τ hv
  obtain ⟨c', hs, hbv', hbn', hbt', -⟩ := b'.exists_src_eq S τ hv'
  have hyz : c.dst ≠ c'.dst := fun h ↦ hne (by rw [hbv, hbv', h])
  have h₁ := c.src_ne_dst
  have h₂ := hs ▸ c'.src_ne_dst
  refine ⟨c.through c' hyz, ?_, ?_, ?_, ?_⟩
  · rw [hbv, hbv']
    ext u
    simp only [UnitaryBond.verts, UnitaryBond.through, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton]
    grind
  · rw [UnitaryBond.through, norm_mul, norm_star, hbn, hbn']
  · rw [hbt, hbt', unitaryBondTerm, unitaryBondTerm, unitaryBondCurrent, hs,
      lie_dressedBond_dressedBond hτ hc hA c.mat_mem c.conjTranspose_mem c'.mat_mem
        c'.conjTranspose_mem h₁ h₂ hyz]
    simp only [UnitaryBond.through, dressedBond, conjTranspose_mul, conjTranspose_conjTranspose,
      star_mul', star_star, neg_smul, sub_eq_add_neg]
  · have h : ⁅S.unitaryBondCurrent τ c, S.unitaryBondTerm τ b'⁆ =
        -S.unitaryBondTerm τ (c.through c' hyz) := by
      rw [hbt', unitaryBondCurrent, unitaryBondTerm, unitaryBondTerm, hs,
        lie_dressedBond_dressedBond hτ hc hA c.mat_mem c.conjTranspose_mem c'.mat_mem
          c'.conjTranspose_mem h₁ h₂ hyz]
      simp only [UnitaryBond.through, dressedBond, conjTranspose_mul,
        conjTranspose_conjTranspose, star_mul', star_star, neg_mul, neg_smul, sub_eq_add_neg,
        neg_add]
    rcases hbj with hbj | hbj
    · exact .inr (hbj ▸ h)
    · exact .inl (by rw [hbj, ring_neg_lie, h, neg_neg])

/-- **The nested commutator of three bonds vanishes away from the far end points**: if `b` and
`b'` have different end points and `b''` has no end point in their symmetric difference, then
`[[h_b, h_{b'}], h_{b''}] = 0`. For bonds meeting at `u` with other end points `x` and `y`,
`[h_b, h_{b'}]` is a tunnelling term between `x` and `y` and does not act at `u`. These are the
triples absent from the count of `[[H_{GM,i}, H_{GM,j}], H_{GM,l}]` in arXiv:1804.02082,
lines 1171–1180. -/
theorem lie_lie_unitaryBondTerm_eq_zero {b b' b'' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts)
    (h : Disjoint (symmDiff b.verts b'.verts) b''.verts) :
    ⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆ = 0 := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [(lie_unitaryBond_eq_zero hτ hc hA hd).1, ring_zero_lie]
  · obtain ⟨c, hcv, -, hcj, -⟩ := exists_lie_unitaryBond_eq hτ hc hA hd hne
    rw [hcj, (lie_unitaryBond_eq_zero hτ hc hA (hcv ▸ h)).2]

/-- `[N_v, t A + h.c.] = (δ_{vx} - δ_{vy}) (t A - h.c.)` (arXiv:1804.02082, lines 1125–1133). -/
theorem lie_matterEmb_number_unitaryBondTerm (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (S.matter v).number, S.unitaryBondTerm τ b⁆ =
      ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ) •
        S.unitaryBondCurrent τ b :=
  lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem b.conjTranspose_mem v _ _ _ _

/-- `[N_v, t A - h.c.] = (δ_{vx} - δ_{vy}) (t A + h.c.)`. -/
theorem lie_matterEmb_number_unitaryBondCurrent (b : UnitaryBond V n A) (v : V) :
    ⁅S.matterEmb v (S.matter v).number, S.unitaryBondCurrent τ b⁆ =
      ((if v = b.src then 1 else 0) - (if v = b.dst then 1 else 0) : ℂ) •
        S.unitaryBondTerm τ b := by
  rw [unitaryBondCurrent, lie_matterEmb_number_dressedBond hτ hc hA b.mat_mem
    b.conjTranspose_mem, neg_neg]
  rfl

end Commutator

/-! ### Norms -/

section Norm

variable [CStarRing 𝒜]
include hτ hc hstar hA

omit hτ hc [CStarRing 𝒜] in
/-- The term of a unitary bond is self-adjoint. -/
theorem isSelfAdjoint_unitaryBondTerm (b : UnitaryBond V n A) :
    IsSelfAdjoint (S.unitaryBondTerm τ b) := by
  rw [IsSelfAdjoint, unitaryBondTerm, dressedBond, star_add, star_smul, star_smul,
    star_dressedHop hstar hA b.mat_mem, star_dressedHop hstar hA b.conjTranspose_mem, star_star,
    conjTranspose_conjTranspose, add_comm]

/-- `‖t ψ†_x W ψ_y + h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1122). -/
theorem norm_unitaryBondTerm_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondTerm τ b‖ ≤ ‖b.coupling‖ * Fintype.card n :=
  norm_dressedBond_le hτ hc hstar hA b.mat_mem b.conjTranspose_mul_self b.src_ne_dst (.inl rfl)

/-- `‖t ψ†_x W ψ_y - h.c.‖ ≤ |t| d_U` (arXiv:1804.02082, line 1136). -/
theorem norm_unitaryBondCurrent_le (b : UnitaryBond V n A) :
    ‖S.unitaryBondCurrent τ b‖ ≤ ‖b.coupling‖ * Fintype.card n :=
  norm_dressedBond_le hτ hc hstar hA b.mat_mem b.conjTranspose_mul_self b.src_ne_dst (.inr rfl)

/-- **The commutator of two unitary bonds with different end points** has norm at most
`|t| |t'| d_U`: they commute unless they meet, and then the commutator is the current of one bond.
The constant `λ_{GM}² d_U` of arXiv:1804.02082, line 1120. -/
theorem norm_lie_unitaryBondTerm_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [(lie_unitaryBond_eq_zero hτ hc hA hd).1, norm_zero]
    positivity
  · obtain ⟨c, -, hcn, hcj, -⟩ := exists_lie_unitaryBond_eq hτ hc hA hd hne
    rw [hcj, ← hcn]
    exact norm_unitaryBondCurrent_le hτ hc hstar hA c

/-- **The commutator of the current of a bond with the term of a bond with different end points**
has norm at most `|t| |t'| d_U`: the constant of `[[H_M, H_{GM}], H_{GM}]` for each pair of
meeting bonds, arXiv:1804.02082, line 1163. -/
theorem norm_lie_unitaryBondCurrent_le {b b' : UnitaryBond V n A} (hne : b.verts ≠ b'.verts) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b'⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [(lie_unitaryBond_eq_zero hτ hc hA hd).2, norm_zero]
    positivity
  · obtain ⟨c, -, hcn, -, hcj⟩ := exists_lie_unitaryBond_eq hτ hc hA hd hne
    rw [← hcn]
    rcases hcj with hcj | hcj <;> rw [hcj]
    · exact norm_unitaryBondTerm_le hτ hc hstar hA c
    · exact (norm_neg _).trans_le (norm_unitaryBondTerm_le hτ hc hstar hA c)

/-- **The commutator of the current of a bond with its term**: `[t A - h.c., t A + h.c.] =
2|t|² (N_x - N_y)`, of norm at most `2 |t|² d_U`. -/
theorem norm_lie_unitaryBondCurrent_self_le (b : UnitaryBond V n A) :
    ‖⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆‖ ≤
      2 * ‖b.coupling‖ ^ 2 * Fintype.card n := by
  set X := S.dressedHop τ b.src b.mat b.dst
  set Y := S.dressedHop τ b.dst b.matᴴ b.src
  have e : ⁅S.unitaryBondCurrent τ b, S.unitaryBondTerm τ b⁆ =
      (2 * b.coupling * star b.coupling) • ⁅X, Y⁆ := by
    rw [unitaryBondCurrent, unitaryBondTerm, dressedBond, dressedBond, lie_smul_add_smul,
      ring_lie_self, ring_lie_self, ring_lie_comm X Y]
    module
  have hXY : ⁅X, Y⁆ = S.dressedHop τ b.src 1 b.src - S.dressedHop τ b.dst 1 b.dst := by
    rw [lie_dressedHop_dressedHop hτ hc hA b.mat_mem b.conjTranspose_mem]
    simp only [ite_true, b.mul_conjTranspose_self, b.conjTranspose_mul_self]
  rw [e, hXY, norm_smul]
  have h := norm_dressedHop_one_sub_dressedHop_one_le hτ hc hstar b.src_ne_dst
  have hn : ‖2 * b.coupling * star b.coupling‖ = 2 * ‖b.coupling‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_two]; ring
  rw [hn]
  have : (0 : ℝ) ≤ 2 * ‖b.coupling‖ ^ 2 := by positivity
  calc 2 * ‖b.coupling‖ ^ 2 * ‖S.dressedHop τ b.src 1 b.src - S.dressedHop τ b.dst 1 b.dst‖
      ≤ 2 * ‖b.coupling‖ ^ 2 * Fintype.card n := mul_le_mul_of_nonneg_left h this

/-- **The nested commutator of three unitary bonds has norm at most `|t| |t'| |t''| d_U`**, if
the first two have different end points and the three do not form a triangle (three bonds meeting
pairwise share a vertex, as on a bipartite lattice): the commutator of the first two is the
current of a bond whose end points are not those of the third. This is the constant `λ_{GM}³ d_U`
of each triple in arXiv:1804.02082, line 1171. -/
theorem norm_lie_lie_unitaryBondTerm_le {b b' b'' : UnitaryBond V n A}
    (hne : b.verts ≠ b'.verts)
    (h3 : ¬Disjoint b.verts b'.verts → ¬Disjoint b.verts b''.verts →
      ¬Disjoint b'.verts b''.verts → (b.verts ∩ b'.verts ∩ b''.verts).Nonempty) :
    ‖⁅⁅S.unitaryBondTerm τ b, S.unitaryBondTerm τ b'⁆, S.unitaryBondTerm τ b''⁆‖ ≤
      ‖b.coupling‖ * ‖b'.coupling‖ * ‖b''.coupling‖ * Fintype.card n := by
  by_cases hd : Disjoint b.verts b'.verts
  · rw [(lie_unitaryBond_eq_zero hτ hc hA hd).1, ring_zero_lie, norm_zero]
    positivity
  obtain ⟨c, hcv, hcn, hcj, -⟩ := exists_lie_unitaryBond_eq hτ hc hA hd hne
  rw [hcj, ← hcn]
  refine norm_lie_unitaryBondCurrent_le hτ hc hstar hA fun h ↦ ?_
  have hcard : ∀ b : UnitaryBond V n A, b.verts.card = 2 := fun b ↦
    Finset.card_pair b.src_ne_dst
  have hmeet : ∀ {s s' : Finset V}, s.card = 2 → s'.card = 2 → s ≠ s' →
      ¬Disjoint s (symmDiff s s') := fun hs hs' hss' h ↦ hss' (Finset.eq_of_subset_of_card_le
    (fun u hu ↦ by
      by_contra hu'
      exact Finset.disjoint_left.mp h hu (Finset.mem_symmDiff.mpr (.inl ⟨hu, hu'⟩)))
    (by rw [hs, hs']))
  rw [hcv] at h
  rw [← h] at h3
  obtain ⟨u, hu⟩ := h3 hd (hmeet (hcard b) (hcard b') hne)
    (symmDiff_comm b.verts b'.verts ▸ hmeet (hcard b') (hcard b) hne.symm)
  simp only [Finset.mem_inter, Finset.mem_symmDiff] at hu
  tauto

end Norm

end UnitaryBond

/-! ### Bonds of the Kogut–Susskind models with hopping along the links -/

/-- **The bonds of hopping along the links**: for `KogutSusskind.linkHopping`, with the bonds the
links (`grp = Prod.fst`), the bond term of a link is its gauge–matter term
`t_e ψ†_x U_e ψ_y + t'_e ψ†_y U_e^{rev} ψ_x` (arXiv:1607.08121, lines 410–418;
arXiv:1804.02082, lines 395–401). -/
theorem KogutSusskind.bondTerm_linkHopping {𝕜 : Type*} [CommRing 𝕜] {D : G →* Matrix n n 𝕜}
    {𝒜 : Type*} [∀ e, Algebra 𝕜 (AL e)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
    {S : GaugeSystem Λ D AL AM 𝒜} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {P : Type*}
    [Fintype E] [DecidableEq E] (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → 𝕜) (t t' : E → 𝕜) (e : E) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').bondTerm τ Prod.fst e =
      S.gaugeMatterTerm τ (t e) (t' e) e := by
  rw [bondTerm, ← fermionicTerm_linkHopping_add τ electric electric_mem mass mass_mem plaquette β
    t t' e]
  have h : (Finset.univ.filter fun h : E × Bool ↦ h.1 = e) = {(e, false), (e, true)} := by
    ext ⟨e', b⟩
    cases b <;> simp [eq_comm]
  rw [h, Finset.sum_pair (by simp)]
  rfl

end GaugeSystem

/-! ### The group-element basis -/

namespace Digital

open GaugeSystem
open scoped Matrix.Norms.L2Operator

section GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e}

variable (G E M) in
/-- **The algebra of functions of the link configuration**: the diagonal matrices
`diag(f(g))` on the configurations `(g, m)` of the links and the matter whose entries depend on
the links only. In the group-element basis it contains the entries of the link variables and is
an algebra of coefficients for the fermions (`isCoefficientAlgebra_linkDiagonalAlgebra`), so
that the link operators move through the fermions as in arXiv:1804.02082, lines 1104–1118. -/
def linkDiagonalAlgebra : StarSubalgebra ℂ (Matrix ((E → G) × M) ((E → G) × M) ℂ) where
  carrier := {X | ∃ f : (E → G) → ℂ, X = diagonal fun q ↦ f q.1}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, by rw [diagonal_mul_diagonal]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, by rw [diagonal_add]; rfl⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, by rw [algebraMap_eq_diagonal]; rfl⟩
  star_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨star f, by rw [star_eq_conjTranspose, diagonal_conjTranspose]; rfl⟩

omit [Group G] in
/-- A matrix commuting with the projections `|g⟩⟨g|_e` of every link commutes with every function
of the link configuration. -/
theorem commute_diagonal_of_forall {Y : Matrix ((E → G) × M) ((E → G) × M) ℂ}
    (hY : ∀ e g, Commute (diagonal fun q : (E → G) × M ↦ if q.1 e = g then (1 : ℂ) else 0) Y)
    (f : (E → G) → ℂ) : Commute (diagonal fun q : (E → G) × M ↦ f q.1) Y := by
  have h0 : ∀ q q' : (E → G) × M, q.1 ≠ q'.1 → Y q q' = 0 := by
    intro q q' hne
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    have := congrFun (congrFun (hY e (q.1 e)).eq q) q'
    simpa [diagonal_mul, mul_diagonal, Ne.symm he] using this
  refine Matrix.ext fun q q' ↦ ?_
  simp only [diagonal_mul, mul_diagonal]
  by_cases h : q.1 = q'.1
  · rw [h, mul_comm]
  · rw [h0 q q' h, mul_zero, zero_mul]

variable (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (hdiag : IsLinkDiagonal S Q)
  (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
include hQ hdiag

/-- In the group-element basis the entries of a link variable are functions of the link
configuration. -/
theorem U_apply_mem_linkDiagonalAlgebra (e : E) (a b : n) :
    S.U e a b ∈ linkDiagonalAlgebra G E M :=
  ⟨fun g ↦ D (g e) a b, U_apply_eq_diagonal hQ hdiag e a b⟩

include hD

/-- `U_e† = U_e^{rev}` in the group-element basis, for a unitary representation. -/
theorem conjTranspose_U (e : E) : (S.U e)ᴴ = S.Urev e :=
  Matrix.ext fun a b ↦ by rw [conjTranspose_apply, star_eq_conjTranspose,
    conjTranspose_U_apply hQ hdiag hD e b a]

variable (Λ) in
/-- **The unitary bond of a link**, `t ψ†_x U_e ψ_y + h.c.`, in the group-element basis with
coefficients the functions of the link configuration. -/
def linkBond (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ) (e : E) :
    UnitaryBond V n (linkDiagonalAlgebra G E M) where
  src := Λ.src e
  dst := Λ.dst e
  coupling := t e
  mat := S.U e
  src_ne_dst := hloop e
  mat_mem := U_apply_mem_linkDiagonalAlgebra hQ hdiag e
  conjTranspose_mul_self := by
    rw [conjTranspose_U hQ hdiag hD, S.Urev_mul_U e (hQ e).isInvertible]
  mul_conjTranspose_self := by
    rw [conjTranspose_U hQ hdiag hD, S.U_mul_Urev e (hQ e).isInvertible]

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}

omit hQ hD in
/-- **The functions of the link configuration are an algebra of coefficients** for the fermions,
in the group-element basis: they commute with one another and, being combinations of the link
projections, with the fermions. arXiv:1804.02082, lines 1104–1118. -/
theorem isCoefficientAlgebra_linkDiagonalAlgebra :
    S.IsCoefficientAlgebra τ (linkDiagonalAlgebra G E M).toSubalgebra where
  commute := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  commute_jwCreation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwCreation (τ := τ) e _ z c) f
  commute_jwAnnihilation := by
    rintro _ ⟨f, rfl⟩ z c
    exact commute_diagonal_of_forall (fun e g ↦ by
      rw [← hdiag e g]; exact S.commute_linkEmb_jwAnnihilation (τ := τ) e _ z c) f

/-- **The gauge–matter term of a link is the term of its unitary bond**:
`t ψ†_x U_e ψ_y + t̄ ψ†_y U_e^{rev} ψ_x`, with `U_e^{rev} = U_e†`. arXiv:1607.08121,
lines 410–418. -/
theorem gaugeMatterTerm_eq_unitaryBondTerm (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (t : E → ℂ)
    (e : E) :
    S.gaugeMatterTerm τ (t e) (star (t e)) e =
      S.unitaryBondTerm τ (linkBond Λ hQ hdiag hD hloop t e) := by
  rw [gaugeMatterTerm_eq_dressedBond, unitaryBondTerm]
  change _ = S.dressedBond τ (t e) (star (t e)) (Λ.src e) (S.U e) (S.U e)ᴴ (Λ.dst e)
  rw [conjTranspose_U hQ hdiag hD]

end GroupElement

end Digital

end LGT
