/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.GaugeMatter
import LGTLean.Reduction.Digital.TrotterNested
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Sharp constants of the Trotter errors with fermionic matter

The commutator bounds of `TrotterMatter` and `TrotterNested` bound every commutator of local
terms by twice the product of their norms. This file obtains the sharper local constants of the
appendix of arXiv:1804.02082 from the algebra of the terms:

* **`[H_B, H_{GM}] = 0` for commuting link entries.** If the entries of all link variables
  commute (`LGT.GaugeSystem.LinkEntriesCommute`), as in the group-element basis
  (`LGT.GaugeSystem.linkEntriesCommute_of_isGroupElementBasis`), the entries of all Wilson lines
  commute, every Wilson loop commutes with every hopping term, and the magnetic term commutes
  with every gauge–matter part. The source omits this commutator from `firstordertrott`
  (lines 567–573) for this reason.
* **The mass constant for several components.** For mass operators `μ_v N_v` with the number
  operator `N = Σ_a ψ†_a ψ_a` of all components and fermions satisfying the canonical
  anticommutation relations, `[N_v, ψ†_x W ψ_y] = (δ_{vx} - δ_{vy}) ψ†_x W ψ_y`, so
  `[H_M, H_{GM,i}]` is exactly the sum of the bonds with couplings multiplied by the mass
  differences `μ_x - μ_y`, and `[[H_M, H_{GM}], H_M]` the sum with the squared differences. For
  the staggered mass `±M` these are `±2M` and `4M²` times the tunnelling terms
  (lines 1125–1136 and 1164), with no factor `d_U` from a shift of the mass terms.
* **The gauge–matter constant `λ²_{GM} d_U`.** The commutator of two dressed hops
  `ψ†_x W ψ_y` with coefficients in a commutative algebra commuting with the fermions is the
  one-body commutator `δ_{y x'} ψ†_x W W' ψ_{y'} - δ_{y' x} ψ†_{x'} W' W ψ_y`
  (`LGT.GaugeSystem.lie_dressedHop_dressedHop`); two bonds meeting at one vertex have as
  commutator a single tunnelling term along the path through it and its adjoint, as in
  lines 1104–1118. In a C*-algebra, for `W† W = 1`, the modes `φ_b = Σ_a W̄_{ab} ψ_{y a}`
  again satisfy the canonical anticommutation relations, `ψ†_y W ψ_z = Σ_b φ†_b ψ_{z b}`, and
  each `φ†_b ψ_{z b} + h.c.` has norm at most one, its square being a projection; so a
  tunnelling term has norm at most `d_U` (lines 1120–1122), a gauge–matter term at most
  `λ_{GM} d_U`, and the commutator of two meeting gauge–matter terms at most `λ_{GM}² d_U`.
* The first-order error of the fermionic Kogut–Susskind Hamiltonian with these local
  commutators (`norm_exp_sub_trotter_fermionic_le_sharp`), and the second-order
  error with the magnetic–bond pairs removed from the count of overlapping triples
  (`norm_exp_sub_symmetricTrotter_fermionic_le_of_linkEntriesCommute`).

**Local fix (rewriting by `𝒰_W`):** the source reduces the gauge–matter terms to pure
fermionic tunnelling by conjugation with the unitaries `𝒰_W` (lines 1104–1118). Here the same
reduction is the unitary change of modes `φ_b = Σ_a W̄_{ab} ψ_a` with the link variable as
coefficient matrix, which needs only that the link entries commute with one another, with
their adjoints and with the fermions, and that the link variable is unitary; these are
hypotheses (`IsCoefficientAlgebra`, `W† W = 1`, `ψ_x† = ψ†_x`), as are the canonical
anticommutation relations. The nested commutators of the gauge–matter terms with three factors
(line 1171) and with `H_E` (lines 1160–1162), and `[[H_M, H_{GM}], H_{GM}]` (line 1163), keep
the overlap counts of `TrotterNested`. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

The identities of fermion bilinears and the norm bounds in a C*-algebra
(`LGT.mul_mul_sub_mul_mul_of_anticomm`, `LGT.norm_star_mul_le_one_of_anticomm`,
`LGT.norm_star_dotProduct_mulVec_add_star_le` and their helpers) mention no gauge theory and
move to QICLean with the product formulas of `Trotter.lean`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: `firstordertrott`
(lines 567–573), `secondordertrott` (lines 579–586) and Appendix `App:error`
(lines 1099–1182).

## Main definitions

* `LGT.Matter.number` — the number operator of a matter site, summed over the components.
* `LGT.GaugeSystem.LinkEntriesCommute` — the entries of all link variables commute.
* `LGT.GaugeSystem.dressedHop`, `LGT.GaugeSystem.dressedBond` — `ψ†_x W ψ_y` with an arbitrary
  matrix of operators, and a hop with its reverse.
* `LGT.GaugeSystem.IsCoefficientAlgebra` — a commutative algebra of coefficients commuting
  with the fermions.
* `LGT.GaugeSystem.KogutSusskind.weightedBondTerm`, `LGT.GaugeSystem.KogutSusskind.hopShift`
  — bonds with rescaled couplings, and the mass difference along a hop.
* `LGT.GaugeSystem.KogutSusskind.TermsInteract` — meeting local terms other than a magnetic and
  a bond term.

## Main results

* `LGT.GaugeSystem.KogutSusskind.commute_magnetic_gaugeMatter` — `[H_B, H_{GM,i}] = 0`.
* `LGT.GaugeSystem.lie_mass_dressedHop`,
  `LGT.GaugeSystem.KogutSusskind.lie_mass_gaugeMatter`,
  `LGT.GaugeSystem.KogutSusskind.lie_lie_mass_gaugeMatter_mass` — the exact commutators with the
  mass Hamiltonian.
* `LGT.GaugeSystem.lie_dressedHop_dressedHop`, `LGT.GaugeSystem.lie_dressedBond_dressedBond` —
  the one-body commutator.
* `LGT.norm_star_mul_le_one_of_anticomm`, `LGT.norm_star_dotProduct_mulVec_add_star_le`,
  `LGT.GaugeSystem.norm_smul_dressedHop_add_star_le` — the norm `d_U` of a tunnelling term.
* `LGT.GaugeSystem.norm_dressedBond_le` — the norm `λ_{GM} d_U` of a gauge–matter term.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_sharp`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_of_linkEntriesCommute`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

/-! ### Algebraic identities of fermion operators -/

namespace LGT

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The commutator of two fermion bilinears**: if `a₁` and `c₂` anticommute to `s`, `a₂` and
`c₁` to `s'`, the creation operators `c₁, c₂` anticommute and so do the annihilation operators
`a₁, a₂`, then `[c₁ a₁, c₂ a₂] = c₁ s a₂ - c₂ s' a₁`. This is the step from the four-fermion
products to the tunnelling terms in arXiv:1804.02082, lines 1104–1118. -/
theorem mul_mul_sub_mul_mul_of_anticomm {R : Type*} [Ring R] {c₁ a₁ c₂ a₂ s s' : R}
    (h₁ : a₁ * c₂ + c₂ * a₁ = s) (h₂ : a₂ * c₁ + c₁ * a₂ = s') (hc : c₁ * c₂ + c₂ * c₁ = 0)
    (ha : a₁ * a₂ + a₂ * a₁ = 0) :
    c₁ * a₁ * (c₂ * a₂) - c₂ * a₂ * (c₁ * a₁) = c₁ * s * a₂ - c₂ * s' * a₁ := by
  have hc' : c₂ * c₁ = -(c₁ * c₂) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hc
  have ha' : a₂ * a₁ = -(a₁ * a₂) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha
  have key : c₂ * c₁ * (a₂ * a₁) = c₁ * c₂ * (a₁ * a₂) := by rw [hc', ha', neg_mul_neg]
  rw [← h₁, ← h₂]
  calc c₁ * a₁ * (c₂ * a₂) - c₂ * a₂ * (c₁ * a₁)
      = c₁ * (a₁ * c₂ + c₂ * a₁) * a₂ - c₂ * (a₂ * c₁ + c₁ * a₂) * a₁ -
          (c₁ * c₂ * (a₁ * a₂) - c₂ * c₁ * (a₂ * a₁)) := by noncomm_ring
    _ = _ := by rw [key, sub_self, sub_zero]

/-- The anticommutator of a combination `∑_a k_a X_a` with an element `Z` commuting with the
coefficients. -/
theorem sum_mul_add_mul_sum {R ι : Type*} [Ring R] [Fintype ι] (k X : ι → R) (Z : R)
    (hk : ∀ a, Commute (k a) Z) :
    (∑ a, k a * X a) * Z + Z * ∑ a, k a * X a = ∑ a, k a * (X a * Z + Z * X a) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc Z, ← (hk a).eq]
  noncomm_ring

/-- The anticommutator of two combinations `∑_a k_a X_a` and `∑_b k'_b Y_b` whose coefficients
commute with each other and with the operators of the other combination. -/
theorem sum_mul_sum_add_sum_mul_sum {R ι : Type*} [Ring R] [Fintype ι] (k X k' Y : ι → R)
    (hkk : ∀ a b, Commute (k a) (k' b)) (hk'X : ∀ a b, Commute (k' b) (X a))
    (hkY : ∀ a b, Commute (k a) (Y b)) :
    (∑ a, k a * X a) * (∑ b, k' b * Y b) + (∑ b, k' b * Y b) * (∑ a, k a * X a) =
      ∑ a, ∑ b, k a * k' b * (X a * Y b + Y b * X a) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have e₁ : k a * X a * (k' b * Y b) = k a * k' b * (X a * Y b) := by
    rw [mul_assoc, ← mul_assoc (X a), ← (hk'X a b).eq]; noncomm_ring
  have e₂ : k' b * Y b * (k a * X a) = k a * k' b * (Y b * X a) := by
    rw [mul_assoc, ← mul_assoc (Y b), ← (hkY a b).eq, (hkk a b).eq]; noncomm_ring
  rw [e₁, e₂, ← mul_add]

/-- `[N, c w d] = [N, c] w d + c w [N, d]` when `N` commutes with `w`. -/
theorem lie_mul_mul_eq {R : Type*} [Ring R] {N c w d : R} (hw : Commute N w) :
    ⁅N, c * (w * d)⁆ = ⁅N, c⁆ * (w * d) + c * (w * ⁅N, d⁆) := by
  have h0 : N * w - w * N = 0 := sub_eq_zero.mpr hw.eq
  rw [← sub_eq_zero]
  calc _ = c * ((N * w - w * N) * d) := by simp only [Ring.lie_def]; noncomm_ring
    _ = 0 := by rw [h0, zero_mul, mul_zero]

/-! ### The number operator of a matter site -/

namespace Matter

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (m : Matter D A)

/-- **The number operator** `N = Σ_a ψ†_a ψ_a` of a matter site, summed over the components of
the multiplet. The mass term of arXiv:1804.02082 is `M (-1)^x N(x)` (line 1131). -/
def number : A :=
  ∑ a, m.ψdag a * m.ψ a

variable {m}

/-- `[N, ψ†_a] = ψ†_a` under the canonical anticommutation relations. -/
theorem IsCAR.lie_number_ψdag (h : m.IsCAR) (a : n) : ⁅m.number, m.ψdag a⁆ = m.ψdag a := by
  have key (b) : m.ψdag b * m.ψ b * m.ψdag a - m.ψdag a * (m.ψdag b * m.ψ b) =
      if b = a then m.ψdag b else 0 := by
    calc _ = m.ψdag b * (m.ψ b * m.ψdag a + m.ψdag a * m.ψ b) -
            (m.ψdag a * m.ψdag b + m.ψdag b * m.ψdag a) * m.ψ b := by noncomm_ring
      _ = _ := by rw [h.ψ_ψdag, h.ψdag_ψdag, zero_mul, sub_zero, mul_ite, mul_one, mul_zero]
  simp [Ring.lie_def, number, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, key]

/-- `[N, ψ_a] = -ψ_a` under the canonical anticommutation relations. -/
theorem IsCAR.lie_number_ψ (h : m.IsCAR) (a : n) : ⁅m.number, m.ψ a⁆ = -m.ψ a := by
  have key (b) : m.ψdag b * m.ψ b * m.ψ a - m.ψ a * (m.ψdag b * m.ψ b) =
      -(if a = b then m.ψ b else 0) := by
    calc _ = m.ψdag b * (m.ψ b * m.ψ a + m.ψ a * m.ψ b) -
            (m.ψ a * m.ψdag b + m.ψdag b * m.ψ a) * m.ψ b := by noncomm_ring
      _ = _ := by rw [h.ψ_ψ, h.ψ_ψdag, mul_zero, zero_sub, ite_mul, one_mul, zero_mul]
  simp [Ring.lie_def, number, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, key]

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

/-! ### Commuting link entries -/

section LinkEntries

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- **Commuting link entries**: the entries of all link variables and of all reverse link
variables commute with one another, as in the group-element basis, where they are diagonal.
Under this hypothesis the magnetic and gauge–matter terms commute, the reason why
arXiv:1804.02082 does not list `[H_B, H_{GM}]` in `firstordertrott` (lines 567–573). -/
structure LinkEntriesCommute : Prop where
  /-- Entries of link variables commute. -/
  U_U : ∀ e e' (a b c d : n), Commute (S.U e a b) (S.U e' c d)
  /-- Entries of link variables and reverse link variables commute. -/
  U_Urev : ∀ e e' (a b c d : n), Commute (S.U e a b) (S.Urev e' c d)
  /-- Entries of reverse link variables commute. -/
  Urev_Urev : ∀ e e' (a b c d : n), Commute (S.Urev e a b) (S.Urev e' c d)

/-- An element commuting with the entries of every link variable and every reverse link
variable commutes with the entries of every Wilson line. -/
theorem commute_wilsonLine_apply_of_forall {Z : 𝒜} (hU : ∀ e a b, Commute Z (S.U e a b))
    (hUr : ∀ e a b, Commute Z (S.Urev e a b)) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), Commute Z (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil, one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hU e i c).mul_right (commute_wilsonLine_apply_of_forall hU hUr p c j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hUr e i c).mul_right (commute_wilsonLine_apply_of_forall hU hUr p c j)

namespace LinkEntriesCommute

variable {S}

/-- With commuting link entries, the entries of Wilson lines commute. -/
theorem commute_wilsonLine (h : S.LinkEntriesCommute) {x y x' y' : V} (p : Λ.Path x y)
    (q : Λ.Path x' y') (i j k l : n) : Commute (S.wilsonLine p i j) (S.wilsonLine q k l) := by
  have hU : ∀ e a b, Commute (S.U e a b) (S.wilsonLine p i j) := fun e a b ↦
    S.commute_wilsonLine_apply_of_forall (fun e' c d ↦ h.U_U e e' a b c d)
      (fun e' c d ↦ h.U_Urev e e' a b c d) p i j
  have hUr : ∀ e a b, Commute (S.Urev e a b) (S.wilsonLine p i j) := fun e a b ↦
    S.commute_wilsonLine_apply_of_forall (fun e' c d ↦ (h.U_Urev e' e c d a b).symm)
      (fun e' c d ↦ h.Urev_Urev e e' a b c d) p i j
  exact S.commute_wilsonLine_apply_of_forall (fun e a b ↦ (hU e a b).symm)
    (fun e a b ↦ (hUr e a b).symm) q k l

variable [LinearOrder V] [Fintype V]

/-- **With commuting link entries, Wilson loops commute with fermionic hopping terms**, whether
or not they share links. -/
theorem commute_wilsonLoop_fermionHopping (h : S.LinkEntriesCommute) (τ : ∀ v, AM v) {z : V}
    (l : Λ.Path z z) {x y : V} (p : Λ.Path x y) :
    Commute (S.wilsonLoop l) (S.fermionHopping τ p) :=
  S.commute_wilsonLoop_fermionHopping_of_forall τ fun i ↦ h.commute_wilsonLine l p i i

omit [LinearOrder V] [Fintype V] in
/-- With commuting link entries, Wilson loops commute. -/
theorem commute_wilsonLoop (h : S.LinkEntriesCommute) {x y : V} (p : Λ.Path x x) (q : Λ.Path y y) :
    Commute (S.wilsonLoop p) (S.wilsonLoop q) :=
  S.commute_wilsonLoop_of_forall fun i ↦ (S.commute_wilsonLoop_of_forall fun j ↦
    (h.commute_wilsonLine p q i i j j).symm).symm

end LinkEntriesCommute

/-- **Group-element projections give commuting link entries**: if every link has projections
onto the group elements in which its link variables are diagonal (arXiv:1607.08121,
`Ujmndef`, lines 227–231), the entries of all link variables commute. -/
theorem linkEntriesCommute_of_isGroupElementBasis [Fintype G] {Q : ∀ e, G → AL e}
    (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) : S.LinkEntriesCommute := by
  have key {e e'} (X Y : ∀ e, AL e) (h : ∀ e, Commute (X e) (Y e)) :
      Commute (S.linkEmb e (X e)) (S.linkEmb e' (Y e')) := by
    by_cases he : e = e'
    · subst he
      exact (h e).map (S.linkEmb e)
    · exact S.link_commute he _ _
  refine ⟨fun _ _ a b c d ↦ key (fun e ↦ (S.link e).U a b) (fun e ↦ (S.link e).U c d) fun e ↦ ?_,
    fun _ _ a b c d ↦ key (fun e ↦ (S.link e).U a b) (fun e ↦ (S.link e).Urev c d) fun e ↦ ?_,
    fun _ _ a b c d ↦ key (fun e ↦ (S.link e).Urev a b) (fun e ↦ (S.link e).Urev c d) fun e ↦ ?_⟩
  · rw [(hQ e).U_eq a b]
    exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_U g c d).smul_left _
  · rw [(hQ e).U_eq a b]
    exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _
  · rw [(hQ e).Urev_eq a b]
    exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _

end LinkEntries

/-! ### Number operators and hopping terms -/

section Number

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

/-- `[N_v, ψ†_{x a}] = δ_{vx} ψ†_{x a}` for the global creation operators. -/
theorem lie_number_jwCreation (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v x : V) (a : n) :
    ⁅S.matterEmb v (S.matter v).number, S.jwCreation τ x a⁆ =
      if v = x then S.jwCreation τ x a else 0 := by
  split_ifs with hvx
  · subst hvx
    have hs : Commute (S.matterEmb v (S.matter v).number) (S.jwString τ v) :=
      (S.commute_jwString_matterEmb τ le_rfl _).symm
    simp only [Ring.lie_def, jwCreation, creation, Function.comp_apply]
    rw [← mul_assoc, hs.eq, mul_assoc, mul_assoc, ← mul_sub, ← map_mul, ← map_mul, ← map_sub,
      ← Ring.lie_def, (hc v).lie_number_ψdag]
  · exact (S.commute_matterEmb_jwCreation τ (N := fun v ↦ (S.matter v).number)
      (fun v ↦ (hτ v).commute_number) hvx a).lie_eq

/-- `[N_v, ψ_{y a}] = -δ_{vy} ψ_{y a}` for the global annihilation operators. -/
theorem lie_number_jwAnnihilation (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v y : V) (a : n) :
    ⁅S.matterEmb v (S.matter v).number, S.jwAnnihilation τ y a⁆ =
      if v = y then -S.jwAnnihilation τ y a else 0 := by
  split_ifs with hvy
  · subst hvy
    have hs : Commute (S.matterEmb v (S.matter v).number) (S.jwString τ v) :=
      (S.commute_jwString_matterEmb τ le_rfl _).symm
    simp only [Ring.lie_def, jwAnnihilation, annihilation, Function.comp_apply]
    rw [← mul_assoc, hs.eq, mul_assoc, mul_assoc, ← mul_sub, ← map_mul, ← map_mul, ← map_sub,
      ← Ring.lie_def, (hc v).lie_number_ψ, map_neg, mul_neg]
  · exact (S.commute_matterEmb_jwAnnihilation τ (N := fun v ↦ (S.matter v).number)
      (fun v ↦ (hτ v).commute_number) hvy a).lie_eq

/-- **The number operator of a vertex and a dressed hop**:
`[N_v, ψ†_x W ψ_y] = (δ_{vx} - δ_{vy}) ψ†_x W ψ_y` when `N_v` commutes with the entries of `W`.
arXiv:1804.02082, lines 1125–1133. -/
theorem lie_number_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v x y : V) {W : Matrix n n 𝒜}
    (hW : ∀ a b, Commute (S.matterEmb v (S.matter v).number) (W a b)) :
    ⁅S.matterEmb v (S.matter v).number, S.dressedHop τ x W y⁆ =
      (if v = x then S.dressedHop τ x W y else 0) -
        (if v = y then S.dressedHop τ x W y else 0) := by
  simp only [dressedHop, dotProduct, mulVec, Finset.mul_sum, lie_sum, lie_mul_mul_eq (hW _ _),
    S.lie_number_jwCreation τ hτ hc, S.lie_number_jwAnnihilation τ hτ hc]
  rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;>
    simp [*]

/-- **The mass Hamiltonian and a dressed hop**: for `H_M = Σ_v μ_v N_v`,
`[H_M, ψ†_x W ψ_y] = (μ_x - μ_y) ψ†_x W ψ_y` when the number operators commute with the
entries of `W`. For the staggered mass `μ_v = ±M` of neighbours this is `±2M` times the hop,
the computation of arXiv:1804.02082, lines 1125–1133. -/
theorem lie_mass_dressedHop (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (μ : V → 𝕜) (x y : V) {W : Matrix n n 𝒜}
    (hW : ∀ v a b, Commute (S.matterEmb v (S.matter v).number) (W a b)) :
    ⁅∑ v, μ v • S.matterEmb v (S.matter v).number, S.dressedHop τ x W y⁆ =
      (μ x - μ y) • S.dressedHop τ x W y := by
  simp only [sum_lie, smul_lie, S.lie_number_dressedHop τ hτ hc _ x y (hW _), smul_sub, smul_ite,
    smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul]

end Number

/-! ### The commutator of two dressed hops -/

section OneBody

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  (τ : ∀ v, AM v) [LinearOrder V] [Fintype V]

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
  rw [mul_apply]
  exact sum_mem fun c _ ↦ mul_mem (hW a c) (hW' c b)

variable {S τ}

theorem sum_mul_ite_anticomm_eq {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A) (x y x' y' : V) :
    ∑ a, ∑ b, ∑ c, ∑ d, W a b * W' c d *
        (if y = x' ∧ b = c then S.jwCreation τ x a * S.jwAnnihilation τ y' d else 0) =
      if y = x' then S.dressedHop τ x (W * W') y' else 0 := by
  split_ifs with h
  · rw [S.dressedHop_eq_sum τ fun a b ↦ hA.commute_jwCreation _ (mul_apply_mem hW hW' a b) x a]
    simp only [mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Eq.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
      Finset.sum_comm
    rw [Finset.sum_comm]
    simp [h]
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
  have swap (F : n → n → n → n → 𝒜) :
      ∑ c, ∑ d, ∑ a, ∑ b, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d := by
    simpa only [Fintype.sum_prod_type] using Finset.sum_comm (s := Finset.univ)
      (t := Finset.univ) (f := fun (x y : n × n) ↦ F y.1 y.2 x.1 x.2)
  simp only [sum_lie, lie_sum, term, Finset.sum_sub_distrib]
  rw [swap, sum_mul_ite_anticomm_eq hA hW hW', sum_mul_ite_anticomm_eq hA hW' hW]

/-- `[t a + t' a', s b + s' b']` expanded by bilinearity. -/
theorem lie_smul_add_smul (t t' s s' : 𝕜) (a a' b b' : 𝒜) :
    ⁅t • a + t' • a', s • b + s' • b'⁆ = (t * s) • ⁅a, b⁆ + (t * s') • ⁅a, b'⁆ +
      (t' * s) • ⁅a', b⁆ + (t' * s') • ⁅a', b'⁆ := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul, mul_comm s,
    mul_comm s']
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
`[t A + t' A', s B + s' B'] = t' s ψ†_y W' X ψ_z - t s' ψ†_z X' W ψ_y`, a dressed bond
from `y` to `z` along the path through `v`. arXiv:1804.02082, lines 1104–1118;
the bonds `H_{GM,i}` and `H_{GM,j}` meeting at `x` give `ψ†_n(x + k_i) U† U ψ_n(x + k_j) - h.c.`.
-/
theorem lie_dressedBond_dressedBond (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {A : Subalgebra 𝕜 𝒜} (hA : S.IsCoefficientAlgebra τ A)
    {W W' X X' : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hW' : ∀ a b, W' a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hX' : ∀ a b, X' a b ∈ A) {v y z : V} (hvy : v ≠ y) (hvz : v ≠ z)
    (hyz : y ≠ z) (t t' s s' : 𝕜) :
    ⁅S.dressedBond τ t t' v W W' y, S.dressedBond τ s s' v X X' z⁆ =
      S.dressedBond τ (t' * s) (-(t * s')) y (W' * X) (X' * W) z := by
  rw [dressedBond, dressedBond, dressedBond, lie_smul_add_smul,
    lie_dressedHop_dressedHop hτ hc hA hW hX, lie_dressedHop_dressedHop hτ hc hA hW hX',
    lie_dressedHop_dressedHop hτ hc hA hW' hX, lie_dressedHop_dressedHop hτ hc hA hW' hX']
  simp only [hvy.symm, hvz.symm, hyz, hyz.symm, hvy, hvz, ite_true, ite_false, sub_zero,
    zero_sub, smul_zero, smul_neg, neg_smul, zero_add, add_zero]
  abel

variable (S τ) in
/-- The gauge–matter term of a link is the dressed bond of its link variable and reverse link
variable: `H_GM(e) = t ψ†_x U_e ψ_y + t' ψ†_y U_e^{rev} ψ_x` (arXiv:1607.08121, lines 410–418). -/
theorem gaugeMatterTerm_eq_dressedBond (t t' : 𝕜) (e : E) :
    S.gaugeMatterTerm τ t t' e =
      S.dressedBond τ t t' (Λ.src e) (S.U e) (S.Urev e) (Λ.dst e) := by
  simp only [gaugeMatterTerm, dressedBond, fermionHopping_eq_dressedHop, wilsonLine_forward,
    wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]

end OneBody

end GaugeSystem

/-! ### Norms of tunnelling terms in a C*-algebra -/

section CStar

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]

/-- **The tunnelling term and the difference of the occupation numbers of two fermion modes have
norm at most one**: if `f` and `g` are annihilation operators of two modes satisfying the canonical
anticommutation relations in a C*-algebra, then `‖f† g + g† f‖ ≤ 1` and `‖f† f - g† g‖ ≤ 1`: the
square of either is the projection `n_f + n_g - 2 n_f n_g`. The first is the bound
`‖ψ†_n ψ_n' + h.c.‖ ≤ 1` for each component behind the factor `d_U` of arXiv:1804.02082,
lines 1120–1122; the second is the commutator `[f† g, g† f]` behind the factor `d_U` of
`[[H_M, H_{GM}], H_{GM}]`, line 1163. -/
theorem norm_star_mul_le_one_of_anticomm {f g : 𝒜} (hff : f * f = 0) (hgg : g * g = 0)
    (hf : f * star f + star f * f = 1) (hg : g * star g + star g * g = 1)
    (hfg : f * g + g * f = 0) (hfg' : f * star g + star g * f = 0) :
    ‖star f * g + star g * f‖ ≤ 1 ∧ ‖star f * f - star g * g‖ ≤ 1 := by
  have hs : star f * g + g * star f = 0 := by simpa [add_comm] using congrArg star hfg'
  have hss : star f * star g + star g * star f = 0 := by
    simpa [add_comm] using congrArg star hfg
  -- the relations as rules for normal ordering, `f†, g†` before `f, g`
  have assoc {x y z : 𝒜} (h : x * y = z) (w : 𝒜) : x * (y * w) = z * w := by rw [← mul_assoc, h]
  have r₁ := eq_sub_of_add_eq hf
  have r₂ := eq_sub_of_add_eq hg
  have r₃ := eq_neg_of_add_eq_zero_left hfg'
  have r₄ := eq_neg_of_add_eq_zero_right hs
  have r₅ := eq_neg_of_add_eq_zero_right hfg
  have r₆ := eq_neg_of_add_eq_zero_right hss
  have key (T : 𝒜) (hT : star T = T) (h : T * T * (T * T) = T * T) : ‖T‖ ≤ 1 := by
    have h := (⟨h, by simp [IsSelfAdjoint, hT]⟩ : IsStarProjection (T * T)).norm_le
    nth_rewrite 1 [← hT] at h
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg T]
  constructor <;> refine key _ (by simp [add_comm]) ?_ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul, mul_neg, one_mul, r₅,
      assoc r₁, assoc r₂, assoc r₃, assoc r₄, assoc r₅, assoc r₆, hff, hgg, assoc hff, mul_zero,
      zero_mul, neg_neg, sub_zero, neg_zero, add_zero, zero_add]
    abel

/-- `2 x = 0` gives `x = 0` in a complex algebra. -/
theorem eq_zero_of_add_self_eq_zero {B : Type*} [Ring B] [Algebra ℂ B] {x : B}
    (h : x + x = 0) : x = 0 := by
  calc x = (2 : ℂ)⁻¹ • ((2 : ℂ) • x) := (inv_smul_smul₀ two_ne_zero x).symm
    _ = 0 := by rw [two_smul, h, smul_zero]

variable [NormedAlgebra ℂ 𝒜] [StarModule ℂ 𝒜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The tunnelling term between two sets of modes, dressed by a unitary matrix of commuting
coefficients, has norm at most the number of components**: let `ψ` and `χ` be the
annihilation operators of `n` modes each, jointly satisfying the canonical anticommutation
relations, and let `W` have entries in a commutative star algebra commuting with them and
satisfy `W† W = 1`. Then `Y = Σ_{ab} ψ†_a W_{ab} χ_b` satisfies `‖Y + Y†‖ ≤ #n`. The modes
`φ_b = Σ_a W̄_{ab} ψ_a` again satisfy the canonical anticommutation relations, and
`Y = Σ_b φ†_b χ_b`. This is the bound `d_U` of arXiv:1804.02082, lines 1120–1122: after the
rewriting by the unitaries `𝒰_W`, a gauge–matter term is a fermionic tunnelling term, whose
norm is the dimension `d_U` of the representation. -/
theorem norm_star_dotProduct_mulVec_add_star_le {A : StarSubalgebra ℂ 𝒜}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {ψ χ : n → 𝒜} (hAψ : ∀ a ∈ A, ∀ c, Commute a (ψ c))
    (hAχ : ∀ a ∈ A, ∀ c, Commute a (χ c)) (hψψ : ∀ a b, ψ a * ψ b + ψ b * ψ a = 0)
    (hψψs : ∀ a b, ψ a * star (ψ b) + star (ψ b) * ψ a = if a = b then 1 else 0)
    (hχχ : ∀ a b, χ a * χ b + χ b * χ a = 0)
    (hχχs : ∀ a b, χ a * star (χ b) + star (χ b) * χ a = if a = b then 1 else 0)
    (hψχ : ∀ a b, ψ a * χ b + χ b * ψ a = 0) (hψχs : ∀ a b, ψ a * star (χ b) + star (χ b) * ψ a = 0)
    {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hWu : Wᴴ * W = 1) :
    ‖(fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) + star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ))‖ ≤
      Fintype.card n := by
  have hWψs : ∀ a b c, Commute (W a b) (star (ψ c)) := fun a b c ↦ by
    simpa only [star_star] using (hAψ _ (star_mem (hW a b)) c).star_star
  have hWχs : ∀ a b c, Commute (W a b) (star (χ c)) := fun a b c ↦ by
    simpa only [star_star] using (hAχ _ (star_mem (hW a b)) c).star_star
  have hsWχs : ∀ a b c, Commute (star (W a b)) (star (χ c)) := fun a b c ↦
    (hAχ _ (hW a b) c).star_star
  set φ : n → 𝒜 := fun b ↦ ∑ a, star (W a b) * ψ a with hφ
  have hφs : ∀ b, star (φ b) = ∑ a, W a b * star (ψ a) := fun b ↦ by
    simp only [hφ, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun a _ ↦ (hWψs a b a).eq.symm
  have hY : (fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) = ∑ b, star (φ b) * χ b := by
    simp only [hφs, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, ← (hWψs a b a).eq]
  have hYs : star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ)) = ∑ b, star (χ b) * φ b := by
    rw [hY, star_sum]
    simp only [star_mul, star_star]
  have key (b) : ‖star (φ b) * χ b + star (χ b) * φ b‖ ≤ 1 := by
    refine (norm_star_mul_le_one_of_anticomm ?_ ?_ ?_ ?_ ?_ ?_).1
    · refine eq_zero_of_add_self_eq_zero ?_
      rw [hφ]
      dsimp only
      rw [sum_mul_sum_add_sum_mul_sum _ _ _ _ (fun a a' ↦ hA _ (star_mem (hW a b)) _
          (star_mem (hW a' b))) (fun a a' ↦ hAψ _ (star_mem (hW a' b)) a)
        (fun a a' ↦ hAψ _ (star_mem (hW a b)) a')]
      simp only [hψψ, mul_zero, Finset.sum_const_zero]
    · exact eq_zero_of_add_self_eq_zero (hχχ b b)
    · rw [hφs, hφ]
      dsimp only
      rw [sum_mul_sum_add_sum_mul_sum _ _ _ _ (fun a a' ↦ hA _ (star_mem (hW a b)) _ (hW a' b))
        (fun a a' ↦ hAψ _ (hW a' b) a) (fun a a' ↦ (hAψ _ (hW a b) a').star_star)]
      simp only [hψψs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have := congrFun (congrFun hWu b) b
      simpa only [mul_apply, conjTranspose_apply, one_apply_eq] using this
    · simpa only [ite_true] using hχχs b b
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hAχ _ (star_mem (hW a b)) b]
      simp only [hψχ, mul_zero, Finset.sum_const_zero]
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hsWχs a b b]
      simp only [hψχs, mul_zero, Finset.sum_const_zero]
  rw [hYs, hY, ← Finset.sum_add_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ key b).trans_eq (by simp))

end CStar

namespace GaugeSystem

/-! ### Norms of dressed hops in a C*-algebra -/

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

/-- **A dressed hop between two vertices has norm at most `d_U`**: for fermions with
`ψ_x† = ψ†_x` satisfying the canonical anticommutation relations in a C*-algebra and a matrix
`W` with `W† W = 1` and entries in a commutative star algebra of coefficients, the tunnelling
term `Y = ψ†_y W ψ_z`, `y ≠ z`, satisfies `‖c Y + (c Y)†‖ ≤ |c| d_U`, `d_U = #n` the dimension of
the representation. This is the norm `d_U` of the tunnelling term in arXiv:1804.02082,
lines 1120–1136, obtained there by the rewriting through the unitaries `𝒰_W`. The phase of `c`
is absorbed into `W`. -/
theorem norm_smul_dressedHop_add_star_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {y z : V} (hyz : y ≠ z) (c : ℂ) :
    ‖c • S.dressedHop τ y W z + star (c • S.dressedHop τ y W z)‖ ≤ ‖c‖ * Fintype.card n := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  set u : ℂ := c / (‖c‖ : ℂ) with hudef
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc0
  have hu : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hudef, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hc0)]
    norm_num
  have hY : c • S.dressedHop τ y W z =
      (‖c‖ : ℂ) • ((fun a ↦ star (S.jwAnnihilation τ y a)) ⬝ᵥ
        ((u • W) *ᵥ S.jwAnnihilation τ z)) := by
    simp only [hstar]
    change _ = (‖c‖ : ℂ) • S.dressedHop τ y (u • W) z
    rw [dressedHop_smul, smul_smul, hudef, mul_div_cancel₀ _ hn]
  rw [hY, star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, norm_smul,
    Complex.norm_real, norm_norm]
  refine mul_le_mul_of_nonneg_left (norm_star_dotProduct_mulVec_add_star_le hA.commute
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha y c)
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha z c)
    (S.jwAnnihilation_anticomm hτ hc y y) ?_ (S.jwAnnihilation_anticomm hτ hc z z) ?_
    (S.jwAnnihilation_anticomm hτ hc y z) ?_ (fun a b ↦ A.smul_mem (hW a b) u) ?_) (norm_nonneg _)
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc]
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc]
  · simp [hstar, S.jwAnnihilation_jwCreation hτ hc, hyz]
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, hWu, one_smul]

/-- **The norm of a dressed bond**: `‖t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x‖ ≤ |t| d_U` for `W† W = 1`. For
the gauge–matter term of a link this is `‖H_GM(e)‖ ≤ λ_{GM} d_U`, the norm of the tunnelling term of
arXiv:1804.02082, line 1122. -/
theorem norm_dressedBond_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {x y : V} (hxy : x ≠ y) (t : ℂ) :
    ‖S.dressedBond τ t (star t) x W Wᴴ y‖ ≤ ‖t‖ * Fintype.card n := by
  rw [dressedBond, ← star_dressedHop hstar hA hW, ← star_smul]
  exact norm_smul_dressedHop_add_star_le hτ hc hstar hA hW hWu hxy t

end CStarGauge

namespace KogutSusskind

/-! ### The mass and magnetic terms in the Kogut–Susskind Hamiltonian -/

section Sharp

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- The hopping term of a bond with the coupling of every hop `h` multiplied by `w h`. -/
def weightedBondTerm (w : H → 𝕜) (l : L) : 𝒜 :=
  ∑ h with grp h = l, (w h * K.hopCoupling h) • S.fermionHopping τ (K.hop h).2.2

omit [LinearOrder V] [Fintype V] [Fintype H] [DecidableEq L] in
/-- The mass difference `μ_x - μ_y` between the end points of a hop from `x` to `y`. -/
def hopShift (μ : V → 𝕜) (h : H) : 𝕜 :=
  μ (K.hop h).1 - μ (K.hop h).2.1

theorem weightedBondTerm_one (l : L) : K.weightedBondTerm τ grp 1 l = K.bondTerm τ grp l := by
  simp only [weightedBondTerm, bondTerm, Pi.one_apply, one_mul]

variable {K τ grp}

/-- **The mass Hamiltonian and a bond**: for mass operators `M_v = μ_v N_v` with the number
operators of all components, `[H_M, Σ_h w_h t_h ψ†_{x_h} W_h ψ_{y_h}] =
Σ_h (μ_{x_h} - μ_{y_h}) w_h t_h ψ†_{x_h} W_h ψ_{y_h}`, exactly. arXiv:1804.02082,
lines 1125–1133. -/
theorem lie_mass_weightedBondTerm (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {μ : V → 𝕜}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (w : H → 𝕜) (l : L) :
    ⁅∑ v, S.matterEmb v (K.mass v), K.weightedBondTerm τ grp w l⁆ =
      K.weightedBondTerm τ grp (K.hopShift μ * w) l := by
  simp only [hmass, map_smul, weightedBondTerm, lie_sum, lie_smul, fermionHopping_eq_dressedHop]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [S.lie_mass_dressedHop τ hτ hc μ _ _ fun v a b ↦ S.commute_matterEmb_wilsonLine v _ _ a b,
    smul_smul, Pi.mul_apply, hopShift]
  congr 1
  ring

/-- **The commutator of the mass and a gauge–matter Hamiltonian, exactly**:
`[H_M, H_{GM,i}] = Σ_l Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}` over the bonds
of the class `i`. For the staggered mass `±M` of arXiv:1804.02082 the mass difference along
every hop is `±2M`, and this is `2 M λ_{GM} (ψ† U ψ - h.c.)` summed over the links of the
class (lines 1125–1133). For a unitary link its norm is at most `2 M λ_{GM} d_U` per bond
(`norm_weightedBondTerm_hopShift_le`), the constant of line 1136 for any number `d_U` of
components. -/
theorem lie_mass_gaugeMatter [Fintype L] {ι : Type*} [DecidableEq ι] (cls : L → ι)
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR) {μ : V → 𝕜}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (i : ι) :
    ⁅∑ v, S.matterEmb v (K.mass v), K.gaugeMatter τ grp cls i⁆ =
      ∑ l with cls l = i, K.weightedBondTerm τ grp (K.hopShift μ) l := by
  simp only [gaugeMatter, lie_sum, ← weightedBondTerm_one, lie_mass_weightedBondTerm hτ hc hmass,
    mul_one]

/-- **The nested commutator `[[H_M, H_{GM}], H_M]`, exactly**: it is minus the sum of the bond
terms with couplings multiplied by `(μ_x - μ_y)²`; for the staggered mass `±M` it is
`-4M² H_{GM}`, whose norm is at most `4 λ_{GM} M² d_U` per link, the bound of
arXiv:1804.02082, line 1164. -/
theorem lie_lie_mass_gaugeMatter_mass [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cls : L → ι) (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {μ : V → 𝕜} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) :
    ⁅⁅∑ v, S.matterEmb v (K.mass v), ∑ i, K.gaugeMatter τ grp cls i⁆,
        ∑ v, S.matterEmb v (K.mass v)⁆ =
      -∑ l, K.weightedBondTerm τ grp (K.hopShift μ * K.hopShift μ) l := by
  rw [← lie_skew, lie_sum Finset.univ (K.gaugeMatter τ grp cls)]
  simp only [lie_mass_gaugeMatter cls hτ hc hmass, Finset.sum_fiberwise]
  simp only [lie_sum _ (K.weightedBondTerm τ grp _), lie_mass_weightedBondTerm hτ hc hmass]

/-- With commuting link entries, a magnetic term commutes with every bond term. -/
theorem commute_magnetic_bondTerm (hU : S.LinkEntriesCommute) (p : P) (l : L) :
    Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) (K.bondTerm τ grp l) :=
  (commute_bondTerm_of_forall fun _ _ ↦
    hU.commute_wilsonLoop_fermionHopping τ _ _).smul_left _

/-- **`[H_B, H_{GM,i}] = 0` for commuting link entries**, as for link operators in the group
element basis: the commutator that arXiv:1804.02082 omits from `firstordertrott`
(lines 567–573) vanishes. -/
theorem commute_magnetic_gaugeMatter [Fintype P] [Fintype L] {ι : Type*} [DecidableEq ι]
    (hU : S.LinkEntriesCommute) (cls : L → ι) (i : ι) :
    Commute (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
      (K.gaugeMatter τ grp cls i) :=
  Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun l _ ↦
    commute_magnetic_bondTerm hU p l

end Sharp

section SplitSharp

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- `true` for a magnetic and a bond term of the splitting, in either order. -/
def isMagneticBond {P E V L : Type*} : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Bool
  | .inl _, .inr (.inr (.inr _)) => true
  | .inr (.inr (.inr _)), .inl _ => true
  | _, _ => false

/-- Two local terms of the splitting **interact** when they meet and are not a magnetic and a
bond term. With commuting link entries, terms that do not interact commute
(`commute_splitTerm_of_linkEntriesCommute`): the magnetic and gauge–matter terms commute, as in
arXiv:1804.02082, lines 1153–1182, where no nested commutator contains both. -/
def TermsInteract [DecidableEq E] (a b : P ⊕ E ⊕ V ⊕ L) : Prop :=
  K.TermsMeet grp a b ∧ isMagneticBond a b = false

instance [DecidableEq E] : DecidableRel (K.TermsInteract grp) := fun _ _ ↦ by
  unfold TermsInteract
  infer_instance

/-- **Local terms that do not interact commute**, for commuting link entries. -/
theorem commute_splitTerm_of_linkEntriesCommute [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hU : S.LinkEntriesCommute) {a b : P ⊕ E ⊕ V ⊕ L} (h : ¬K.TermsInteract grp a b) :
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) := by
  by_cases hm : K.TermsMeet grp a b
  · have hmb : isMagneticBond a b = true := by
      simpa [TermsInteract, hm] using h
    rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
      first
        | exact commute_magnetic_bondTerm hU _ _
        | exact (commute_magnetic_bondTerm hU _ _).symm
        | simp [isMagneticBond] at hmb
  · exact K.commute_splitTerm τ grp hτ hM hm

end SplitSharp

section MatrixSharp

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {m : Type*} [Fintype m] [DecidableEq m] {S : GaugeSystem Λ D AL AM (Matrix m m ℂ)}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] [Fintype E] [Fintype P] [DecidableEq E] {L : Type*} {grp : H → L} [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q)

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian, with the
local commutators of the source.** As `norm_exp_sub_trotter_fermionic_le`, for mass operators
`μ_v N_v` with the number operators of all components, fermions satisfying the canonical
anticommutation relations and commuting link entries: the magnetic and gauge–matter terms
commute and drop out, the commutator `[H_M, H_{GM,i}]` is the exact sum of the bonds with
couplings multiplied by the mass differences, and the commutators of the gauge–matter terms
enter through the exact commutators `[h_l, h_{l'}]` of the meeting bonds. With
`‖Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}‖ ≤ κ` for every bond and
`‖[h_l, h_{l'}]‖ ≤ ζ` for every meeting pair, the error is at most `t²/(2N)` times
`2εβ #(link, plaquette) + 2ηε #(bond, link) + κ #bonds + ζ #(meeting pairs of different
classes)`. For the staggered mass, unitary links and `|t_h| = λ_{GM}`, the local bounds
`κ = 2 M λ_{GM} d_U`, `ζ = λ_{GM}² d_U` and `η = λ_{GM} d_U` hold
(`norm_exp_sub_trotter_fermionic_le_unitaryBond`): the constants of arXiv:1804.02082,
lines 1120, 1136 and 1143, which `firstordertrott` (lines 567–573) sums. -/
theorem norm_exp_sub_trotter_fermionic_le_sharp (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hH : ∀ k, (K.splitting τ grp cls k).IsHermitian) {ε β η κ ζ : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η)
    (hκ : ∀ l, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ ≤ κ)
    (hζ : ∀ l l', K.BondsMeet grp l l' → ‖⁅K.bondTerm τ grp l, K.bondTerm τ grp l'⁆‖ ≤ ζ)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.lieEvolution (K.splitting τ grp cls) (List.finRange _).reverse t N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) + κ * Fintype.card L +
          ζ * ∑ l, ((Finset.univ.filter fun l' ↦ cls l < cls l' ∧
            K.BondsMeet grp l l').card : ℝ)) := by
  have h := norm_exp_sub_trotter_fermionic_le_of_sum_le cls hτ hH hE hB hη hζ (a := 0)
    (b := κ * Fintype.card L) (by simp [(commute_magnetic_gaugeMatter hU cls _).lie_eq]) ?_ t hN
  · simpa only [add_zero] using h
  · refine (Finset.sum_le_sum fun i _ ↦ (congrArg norm
      (lie_mass_gaugeMatter cls hτ hc hmass i)).trans_le (norm_sum_le _ _)).trans ?_
    rw [Finset.sum_fiberwise]
    exact (Finset.sum_le_card_nsmul _ _ κ fun l _ ↦ hκ l).trans_eq
      (by rw [nsmul_eq_mul, mul_comm, Finset.card_univ])

/-- **The second-order Trotter error with commuting link entries**: as
`norm_exp_sub_symmetricTrotter_fermionic_le`, with the overlapping triples counted for the
relation `TermsInteract`, which leaves out the pairs of a magnetic and a bond term. The triples
containing such a pair, absent from the nested commutators of arXiv:1804.02082,
lines 1153–1182, no longer enter. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_of_linkEntriesCommute
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hU : S.LinkEntriesCommute) (hH : ∀ k, (K.splitting τ grp cls k).IsHermitian) (c : V → ℂ)
    {ε β μ η : ℝ} (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        ProductFormula.strangEvolution (K.splitting τ grp cls) (List.finRange _) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (splitGroup cls) (K.TermsInteract grp)
          fun a b c ↦ 4 * splitWeight β ε μ η a * splitWeight β ε μ η b * splitWeight β ε μ η c :=
  norm_exp_sub_symmetricTrotter_fermionic_le_nestedCommutatorSum cls _
    (fun _ _ ↦ K.commute_splitTerm_of_linkEntriesCommute τ grp hτ hM hU) hH
    (fun a b c' _ _ _ _ ↦ norm_lie_lie_splitTerm_le c hE hB hμ hη a b c') t hN

end MatrixSharp

end KogutSusskind

end GaugeSystem

end LGT
