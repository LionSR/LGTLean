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
  each `φ†_b ψ_{z b} ∓ h.c.` has norm at most one, its square being a projection; so a
  tunnelling term has norm at most `d_U` (lines 1120–1122), a gauge–matter term at most
  `λ_{GM} d_U`, and the commutator of two meeting gauge–matter terms at most `λ_{GM}² d_U`.
* The first-order error of the fermionic Kogut–Susskind Hamiltonian with these local
  commutators (`norm_exp_sub_trotter_fermionic_le_sharp` and `_of_le`), and the second-order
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
(`LGT.mul_mul_sub_mul_mul_of_anticomm`, `LGT.norm_star_mul_sub_star_mul_le_one`,
`LGT.norm_star_dotProduct_mulVec_sub_star_le` and their helpers) mention no gauge theory and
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
* `LGT.GaugeSystem.mass_mul_dressedHop_sub`,
  `LGT.GaugeSystem.KogutSusskind.mass_mul_gaugeMatter_sub_eq`,
  `LGT.GaugeSystem.KogutSusskind.lie_lie_mass_gaugeMatter_mass` — the exact commutators with the
  mass Hamiltonian.
* `LGT.GaugeSystem.lie_dressedHop_dressedHop`, `LGT.GaugeSystem.lie_dressedBond_dressedBond` —
  the one-body commutator.
* `LGT.norm_star_mul_sub_star_mul_le_one`, `LGT.norm_star_dotProduct_mulVec_sub_star_le`,
  `LGT.GaugeSystem.norm_dressedHop_sub_star_le` — the norm `d_U` of a tunnelling term.
* `LGT.GaugeSystem.norm_dressedBond_le`, `LGT.GaugeSystem.norm_lie_dressedBond_le`,
  `LGT.GaugeSystem.norm_gaugeMatterTerm_le`, `LGT.GaugeSystem.norm_lie_gaugeMatterTerm_le` —
  `λ_{GM} d_U`, `2Mλ_{GM} d_U` and `λ_{GM}² d_U`.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_sharp`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le_sharp_of_le`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_of_linkEntriesCommute`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

/-- **The commutator of two sums of local terms by the commutators of the terms**: if `f a` and
`g b` commute unless `r a b`, then
`‖[∑_a f a, ∑_b g b]‖ ≤ ∑_a ∑_{b, r a b} ‖[f a, g b]‖`. Unlike
`ProductFormula.norm_sum_mul_sum_sub_le`, the local commutators enter exactly, so that sharp
bounds on them, as in arXiv:1804.02082, lines 1104–1122, can be used. -/
theorem norm_sum_mul_sum_sub_le_sum_norm {R : Type*} [NormedRing R] {α β : Type*} (s : Finset α)
    (s' : Finset β) (f : α → R) (g : β → R) (r : α → β → Prop) [∀ a b, Decidable (r a b)]
    (hc : ∀ a ∈ s, ∀ b ∈ s', ¬r a b → Commute (f a) (g b)) :
    ‖(∑ a ∈ s, f a) * ∑ b ∈ s', g b - (∑ b ∈ s', g b) * ∑ a ∈ s, f a‖ ≤
      ∑ a ∈ s, ∑ b ∈ s' with r a b, ‖f a * g b - g b * f a‖ := by
  have e : (∑ a ∈ s, f a) * ∑ b ∈ s', g b - (∑ b ∈ s', g b) * ∑ a ∈ s, f a =
      ∑ a ∈ s, ∑ b ∈ s' with r a b, (f a * g b - g b * f a) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := s'),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_filter_of_ne fun b hb hne ↦ ?_).symm
    by_contra h
    exact hne (sub_eq_zero.mpr (hc a ha b hb h).eq)
  rw [e]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)

end ProductFormula

/-! ### Algebraic identities of fermion operators -/

namespace LGT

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

/-- Reordering a fourfold sum: the pairs `(c, d)` outside the pairs `(a, b)`. -/
theorem sum_sum_sum_sum_comm {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (F : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- `[N, c w d] = [N, c] w d + c w [N, d]` when `N` commutes with `w`. -/
theorem lie_mul_mul_eq {R : Type*} [Ring R] {N c w d : R} (hw : Commute N w) :
    N * (c * (w * d)) - c * (w * d) * N =
      (N * c - c * N) * (w * d) + c * (w * (N * d - d * N)) := by
  rw [← sub_eq_zero]
  have h0 : N * w - w * N = 0 := sub_eq_zero.mpr hw.eq
  calc _ = c * ((N * w - w * N) * d) := by noncomm_ring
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
theorem IsCAR.number_mul_ψdag_sub (h : m.IsCAR) (a : n) :
    m.number * m.ψdag a - m.ψdag a * m.number = m.ψdag a := by
  have key : ∀ b, m.ψdag b * m.ψ b * m.ψdag a - m.ψdag a * (m.ψdag b * m.ψ b) =
      if b = a then m.ψdag b else 0 := fun b ↦ by
    calc m.ψdag b * m.ψ b * m.ψdag a - m.ψdag a * (m.ψdag b * m.ψ b)
        = m.ψdag b * (m.ψ b * m.ψdag a + m.ψdag a * m.ψ b) -
            (m.ψdag a * m.ψdag b + m.ψdag b * m.ψdag a) * m.ψ b := by noncomm_ring
      _ = if b = a then m.ψdag b else 0 := by
          rw [h.ψ_ψdag, h.ψdag_ψdag, zero_mul, sub_zero, mul_ite, mul_one, mul_zero]
  rw [number, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `[N, ψ_a] = -ψ_a` under the canonical anticommutation relations. -/
theorem IsCAR.number_mul_ψ_sub (h : m.IsCAR) (a : n) :
    m.number * m.ψ a - m.ψ a * m.number = -m.ψ a := by
  have key : ∀ b, m.ψdag b * m.ψ b * m.ψ a - m.ψ a * (m.ψdag b * m.ψ b) =
      -(if a = b then m.ψ b else 0) := fun b ↦ by
    calc m.ψdag b * m.ψ b * m.ψ a - m.ψ a * (m.ψdag b * m.ψ b)
        = m.ψdag b * (m.ψ b * m.ψ a + m.ψ a * m.ψ b) -
            (m.ψ a * m.ψdag b + m.ψdag b * m.ψ a) * m.ψ b := by noncomm_ring
      _ = -(if a = b then m.ψ b else 0) := by
          rw [h.ψ_ψ, h.ψ_ψdag, mul_zero, zero_sub, ite_mul, one_mul, zero_mul]
  rw [number, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [key, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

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
    rw [wilsonLine_nil, Matrix.one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hU e i c).mul_right (commute_wilsonLine_apply_of_forall hU hUr p c j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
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
    Commute (S.wilsonLoop l) (S.fermionHopping τ p) := by
  unfold wilsonLoop Matrix.trace
  exact S.commute_fermionHopping_of_forall τ
    (fun a ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwCreation τ l i i x a)
    (fun a b ↦ Commute.sum_left _ _ _ fun i _ ↦ h.commute_wilsonLine l p i i a b)
    (fun b ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwAnnihilation τ l i i y b)

end LinkEntriesCommute

/-- The entries of the link variable of `e` are images of the link algebra. -/
theorem U_apply_eq_linkEmb (e : E) (a b : n) : S.U e a b = S.linkEmb e ((S.link e).U a b) :=
  rfl

/-- The entries of the reverse link variable of `e` are images of the link algebra. -/
theorem Urev_apply_eq_linkEmb (e : E) (a b : n) :
    S.Urev e a b = S.linkEmb e ((S.link e).Urev a b) :=
  rfl

/-- **Group-element projections give commuting link entries**: if every link has projections
onto the group elements in which its link variables are diagonal (arXiv:1607.08121,
`Ujmndef`, lines 227–231), the entries of all link variables commute. -/
theorem linkEntriesCommute_of_isGroupElementBasis [Fintype G] {Q : ∀ e, G → AL e}
    (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) : S.LinkEntriesCommute := by
  have key : ∀ e e' (x : AL e) (y : AL e'),
      (∀ (he : e = e'), Commute (he ▸ x) y) → Commute (S.linkEmb e x) (S.linkEmb e' y) := by
    intro e e' x y h
    by_cases he : e = e'
    · subst he
      exact (h rfl).map (S.linkEmb e)
    · exact S.link_commute he _ _
  have hUQ : ∀ e (a b c d : n), Commute ((S.link e).U a b) ((S.link e).U c d) := fun e a b c d ↦ by
    rw [(hQ e).U_eq a b]
    exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_U g c d).smul_left _
  have hUrQ : ∀ e (a b c d : n), Commute ((S.link e).U a b) ((S.link e).Urev c d) :=
    fun e a b c d ↦ by
      rw [(hQ e).U_eq a b]
      exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _
  have hUrrQ : ∀ e (a b c d : n), Commute ((S.link e).Urev a b) ((S.link e).Urev c d) :=
    fun e a b c d ↦ by
      rw [(hQ e).Urev_eq a b]
      exact Commute.sum_left _ _ _ fun g _ ↦ ((hQ e).commute_Urev g c d).smul_left _
  exact ⟨fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUQ e a b c d,
    fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUrQ e a b c d,
    fun e e' a b c d ↦ key e e' _ _ fun he ↦ by subst he; exact hUrrQ e a b c d⟩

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
theorem number_mul_jwCreation_sub (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v x : V) (a : n) :
    S.matterEmb v (S.matter v).number * S.jwCreation τ x a -
        S.jwCreation τ x a * S.matterEmb v (S.matter v).number =
      if v = x then S.jwCreation τ x a else 0 := by
  by_cases hvx : v = x
  · subst hvx
    have hs : Commute (S.matterEmb v (S.matter v).number) (S.jwString τ v) :=
      (S.commute_jwString_matterEmb τ le_rfl _).symm
    simp only [ite_true, jwCreation, creation, Function.comp_apply]
    rw [← mul_assoc, hs.eq, mul_assoc, mul_assoc, ← mul_sub, ← map_mul, ← map_mul, ← map_sub,
      (hc v).number_mul_ψdag_sub]
  · simp only [hvx, ↓reduceIte, sub_eq_zero]
    exact S.commute_matterEmb_jwCreation τ (N := fun v ↦ (S.matter v).number)
      (fun v ↦ (hτ v).commute_number) hvx a

/-- `[N_v, ψ_{y a}] = -δ_{vy} ψ_{y a}` for the global annihilation operators. -/
theorem number_mul_jwAnnihilation_sub (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v y : V) (a : n) :
    S.matterEmb v (S.matter v).number * S.jwAnnihilation τ y a -
        S.jwAnnihilation τ y a * S.matterEmb v (S.matter v).number =
      if v = y then -S.jwAnnihilation τ y a else 0 := by
  by_cases hvy : v = y
  · subst hvy
    have hs : Commute (S.matterEmb v (S.matter v).number) (S.jwString τ v) :=
      (S.commute_jwString_matterEmb τ le_rfl _).symm
    simp only [ite_true, jwAnnihilation, annihilation, Function.comp_apply]
    rw [← mul_assoc, hs.eq, mul_assoc, mul_assoc, ← mul_sub, ← map_mul, ← map_mul, ← map_sub,
      (hc v).number_mul_ψ_sub, map_neg, mul_neg]
  · simp only [hvy, ↓reduceIte, sub_eq_zero]
    exact S.commute_matterEmb_jwAnnihilation τ (N := fun v ↦ (S.matter v).number)
      (fun v ↦ (hτ v).commute_number) hvy a

/-- **The number operator of a vertex and a dressed hop**:
`[N_v, ψ†_x W ψ_y] = (δ_{vx} - δ_{vy}) ψ†_x W ψ_y` when `N_v` commutes with the entries of `W`.
arXiv:1804.02082, lines 1125–1133. -/
theorem number_mul_dressedHop_sub (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (v x y : V) {W : Matrix n n 𝒜}
    (hW : ∀ a b, Commute (S.matterEmb v (S.matter v).number) (W a b)) :
    S.matterEmb v (S.matter v).number * S.dressedHop τ x W y -
        S.dressedHop τ x W y * S.matterEmb v (S.matter v).number =
      (if v = x then S.dressedHop τ x W y else 0) -
        (if v = y then S.dressedHop τ x W y else 0) := by
  have key := fun a b ↦ lie_mul_mul_eq (c := S.jwCreation τ x a)
    (d := S.jwAnnihilation τ y b) (hW a b)
  simp only [dressedHop, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, key, S.number_mul_jwCreation_sub τ hτ hc,
    S.number_mul_jwAnnihilation_sub τ hτ hc]
  rcases eq_or_ne v x with rfl | hx <;> rcases eq_or_ne v y with rfl | hy <;>
    simp [*]

/-- **The mass Hamiltonian and a dressed hop**: for `H_M = Σ_v μ_v N_v`,
`[H_M, ψ†_x W ψ_y] = (μ_x - μ_y) ψ†_x W ψ_y` when the number operators commute with the
entries of `W`. For the staggered mass `μ_v = ±M` of neighbours this is `±2M` times the hop,
the computation of arXiv:1804.02082, lines 1125–1133. -/
theorem mass_mul_dressedHop_sub (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) (μ : V → 𝕜) (x y : V) {W : Matrix n n 𝒜}
    (hW : ∀ v a b, Commute (S.matterEmb v (S.matter v).number) (W a b)) :
    (∑ v, μ v • S.matterEmb v (S.matter v).number) * S.dressedHop τ x W y -
        S.dressedHop τ x W y * ∑ v, μ v • S.matterEmb v (S.matter v).number =
      (μ x - μ y) • S.dressedHop τ x W y := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  simp only [S.number_mul_dressedHop_sub τ hτ hc _ x y (hW _), smul_sub, smul_ite, smul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul]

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

end OneBody

end GaugeSystem

/-! ### Norms of tunnelling terms in a C*-algebra -/

section CStar

/-- **A projection from a pair of fermion modes**: `n_f + n_g - n_f n_g - n_g n_f` is a star
projection, `n_f = f† f` and `n_g = g† g`. -/
theorem isIdempotentElem_add_sub_mul_sub_mul {R : Type*} [Ring R] {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : Commute p q) :
    IsIdempotentElem (p + q - p * q - q * p) := by
  unfold IsIdempotentElem
  rw [← hpq.eq]
  have h₁ : p * (p * q) = p * q := by rw [← mul_assoc, hp.eq]
  have h₂ : p * q * p = p * q := by rw [mul_assoc, ← hpq.eq, ← mul_assoc, hp.eq]
  have h₃ : p * q * q = p * q := by rw [mul_assoc, hq.eq]
  have h₄ : q * (p * q) = p * q := by rw [← mul_assoc, ← hpq.eq, mul_assoc, hq.eq]
  have h₅ : p * q * (p * q) = p * q := by rw [← mul_assoc, h₂, h₃]
  calc (p + q - p * q - p * q) * (p + q - p * q - p * q)
      = p * p + p * q - p * (p * q) - p * (p * q) + (q * p + q * q - q * (p * q) - q * (p * q)) -
          (p * q * p + p * q * q - p * q * (p * q) - p * q * (p * q)) -
          (p * q * p + p * q * q - p * q * (p * q) - p * q * (p * q)) := by noncomm_ring
    _ = p + q - p * q - p * q := by
        rw [hp.eq, hq.eq, h₁, h₂, h₃, h₄, h₅, ← hpq.eq]; abel

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]

/-- **The tunnelling term of one pair of fermion modes has norm at most one**: if `f` and `g`
are annihilation operators of two modes satisfying the canonical anticommutation relations
in a C*-algebra, then `‖f† g - g† f‖ ≤ 1` and `‖f† g + g† f‖ ≤ 1`. The square of either is
`±(n_f + n_g - 2 n_f n_g)`, a projection. This is the bound `‖ψ†_n ψ_n' ± h.c.‖ ≤ 1` for each
component behind the factor `d_U` of arXiv:1804.02082, lines 1120–1122. -/
theorem norm_star_mul_sub_star_mul_le_one {f g : 𝒜} (hff : f * f = 0) (hgg : g * g = 0)
    (hf : f * star f + star f * f = 1) (hg : g * star g + star g * g = 1)
    (hfg : f * g + g * f = 0) (hfg' : f * star g + star g * f = 0) :
    ‖star f * g - star g * f‖ ≤ 1 ∧ ‖star f * g + star g * f‖ ≤ 1 := by
  have r₁ : f * star f = 1 - star f * f := eq_sub_of_add_eq hf
  have r₂ : g * star g = 1 - star g * g := eq_sub_of_add_eq hg
  have r₃ : f * star g = -(star g * f) := by rw [eq_neg_iff_add_eq_zero]; exact hfg'
  have r₃' : star g * f = -(f * star g) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hfg'
  have hs : g * star f + star f * g = 0 := by
    have := congrArg star hfg'
    simpa only [star_add, star_mul, star_star, star_zero] using this
  have r₄ : g * star f = -(star f * g) := by rw [eq_neg_iff_add_eq_zero]; exact hs
  have r₄' : star f * g = -(g * star f) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
  have r₅ : f * g = -(g * f) := by rw [eq_neg_iff_add_eq_zero]; exact hfg
  have r₅' : g * f = -(f * g) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hfg
  have hss : star g * star f + star f * star g = 0 := by
    have := congrArg star hfg
    simpa only [star_add, star_mul, star_zero] using this
  have r₆ : star f * star g = -(star g * star f) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hss
  have cf₁ : star f * f * g = g * (star f * f) := by
    calc star f * f * g = -(star f * (g * f)) := by rw [mul_assoc, r₅]; noncomm_ring
      _ = g * (star f * f) := by rw [← mul_assoc, r₄']; noncomm_ring
  have cf₂ : star f * f * star g = star g * (star f * f) := by
    calc star f * f * star g = -(star f * (star g * f)) := by rw [mul_assoc, r₃]; noncomm_ring
      _ = star g * (star f * f) := by rw [← mul_assoc, r₆]; noncomm_ring
  have cg₁ : star g * g * f = f * (star g * g) := by
    calc star g * g * f = -(star g * (f * g)) := by rw [mul_assoc, r₅']; noncomm_ring
      _ = f * (star g * g) := by rw [← mul_assoc, r₃']; noncomm_ring
  have hpq : Commute (star f * f) (star g * g) := by
    unfold Commute SemiconjBy
    calc star f * f * (star g * g) = star f * f * star g * g := by noncomm_ring
      _ = star g * (star f * f * g) := by rw [cf₂]; noncomm_ring
      _ = star g * g * (star f * f) := by rw [cf₁]; noncomm_ring
  have hp : IsIdempotentElem (star f * f) := by
    unfold IsIdempotentElem
    calc star f * f * (star f * f) = star f * (f * star f) * f := by noncomm_ring
      _ = star f * f - star f * star f * (f * f) := by rw [r₁]; noncomm_ring
      _ = star f * f := by rw [hff, mul_zero, sub_zero]
  have hq : IsIdempotentElem (star g * g) := by
    unfold IsIdempotentElem
    calc star g * g * (star g * g) = star g * (g * star g) * g := by noncomm_ring
      _ = star g * g - star g * star g * (g * g) := by rw [r₂]; noncomm_ring
      _ = star g * g := by rw [hgg, mul_zero, sub_zero]
  set Q := star f * f + star g * g - star f * f * (star g * g) - star g * g * (star f * f)
  have hQ : IsStarProjection Q := by
    refine ⟨isIdempotentElem_add_sub_mul_sub_mul hp hq hpq, ?_⟩
    simp only [Q, IsSelfAdjoint, star_sub, star_add, star_mul, star_star]
    abel
  have tA : star g * f * (star f * g) = star g * g - star g * g * (star f * f) := by
    calc star g * f * (star f * g) = star g * (1 - star f * f) * g := by rw [← r₁]; noncomm_ring
      _ = star g * g - star g * (star f * f * g) := by noncomm_ring
      _ = _ := by rw [cf₁]; noncomm_ring
  have tB : star g * f * (star g * f) = 0 := by
    calc star g * f * (star g * f) = star g * (f * star g) * f := by noncomm_ring
      _ = -(star g * star g * (f * f)) := by rw [r₃]; noncomm_ring
      _ = 0 := by rw [hff, mul_zero, neg_zero]
  have tC : star f * g * (star f * g) = 0 := by
    calc star f * g * (star f * g) = star f * (g * star f) * g := by noncomm_ring
      _ = -(star f * star f * (g * g)) := by rw [r₄]; noncomm_ring
      _ = 0 := by rw [hgg, mul_zero, neg_zero]
  have tD : star f * g * (star g * f) = star f * f - star f * f * (star g * g) := by
    calc star f * g * (star g * f) = star f * (1 - star g * g) * f := by rw [← r₂]; noncomm_ring
      _ = star f * f - star f * (star g * g * f) := by noncomm_ring
      _ = _ := by rw [cg₁]; noncomm_ring
  have hnorm : ∀ T : 𝒜, star T * T = Q → ‖T‖ ≤ 1 := fun T hT ↦ by
    have h := hQ.norm_le
    rw [← hT, CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg T]
  constructor
  · refine hnorm _ ?_
    rw [star_sub, star_mul, star_mul, star_star, star_star, sub_mul, mul_sub, mul_sub, tA, tB,
      tC, tD]
    simp only [Q]
    abel
  · refine hnorm _ ?_
    rw [star_add, star_mul, star_mul, star_star, star_star, add_mul, mul_add, mul_add, tA, tB,
      tC, tD]
    simp only [Q]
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
satisfy `W† W = 1`. Then `Y = Σ_{ab} ψ†_a W_{ab} χ_b` satisfies `‖Y ∓ Y†‖ ≤ #n`. The modes
`φ_b = Σ_a W̄_{ab} ψ_a` again satisfy the canonical anticommutation relations, and
`Y = Σ_b φ†_b χ_b`. This is the bound `d_U` of arXiv:1804.02082, lines 1120–1122: after the
rewriting by the unitaries `𝒰_W`, a gauge–matter term is a fermionic tunnelling term, whose
norm is the dimension `d_U` of the representation. -/
theorem norm_star_dotProduct_mulVec_sub_star_le {A : StarSubalgebra ℂ 𝒜}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {ψ χ : n → 𝒜} (hAψ : ∀ a ∈ A, ∀ c, Commute a (ψ c))
    (hAχ : ∀ a ∈ A, ∀ c, Commute a (χ c)) (hψψ : ∀ a b, ψ a * ψ b + ψ b * ψ a = 0)
    (hψψs : ∀ a b, ψ a * star (ψ b) + star (ψ b) * ψ a = if a = b then 1 else 0)
    (hχχ : ∀ a b, χ a * χ b + χ b * χ a = 0)
    (hχχs : ∀ a b, χ a * star (χ b) + star (χ b) * χ a = if a = b then 1 else 0)
    (hψχ : ∀ a b, ψ a * χ b + χ b * ψ a = 0) (hψχs : ∀ a b, ψ a * star (χ b) + star (χ b) * ψ a = 0)
    {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hWu : Wᴴ * W = 1) :
    ‖(fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) - star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ))‖ ≤
        Fintype.card n ∧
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
  have key : ∀ b, ‖star (φ b) * χ b - star (χ b) * φ b‖ ≤ 1 ∧
      ‖star (φ b) * χ b + star (χ b) * φ b‖ ≤ 1 := fun b ↦ by
    refine norm_star_mul_sub_star_mul_le_one ?_ ?_ ?_ ?_ ?_ ?_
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
      simpa only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] using this
    · simpa only [ite_true] using hχχs b b
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hAχ _ (star_mem (hW a b)) b]
      simp only [hψχ, mul_zero, Finset.sum_const_zero]
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hsWχs a b b]
      simp only [hψχs, mul_zero, Finset.sum_const_zero]
  rw [hYs, hY, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ ↦ (key b).1).trans ?_
    simp
  · refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ ↦ (key b).2).trans ?_
    simp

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
term `Y = ψ†_y W ψ_z`, `y ≠ z`, satisfies `‖Y ∓ Y†‖ ≤ d_U`, `d_U = #n` the dimension of the
representation. This is the norm `d_U` of the tunnelling term in arXiv:1804.02082,
lines 1120–1122, obtained there by the rewriting through the unitaries `𝒰_W`. -/
theorem norm_dressedHop_sub_star_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {y z : V} (hyz : y ≠ z) :
    ‖S.dressedHop τ y W z - star (S.dressedHop τ y W z)‖ ≤ Fintype.card n ∧
      ‖S.dressedHop τ y W z + star (S.dressedHop τ y W z)‖ ≤ Fintype.card n := by
  have e : S.dressedHop τ y W z =
      (fun a ↦ star (S.jwAnnihilation τ y a)) ⬝ᵥ (W *ᵥ S.jwAnnihilation τ z) := by
    simp only [hstar]
    rfl
  rw [e]
  refine norm_star_dotProduct_mulVec_sub_star_le hA.commute
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha y c)
    (fun a ha c ↦ hA.commute_jwAnnihilation a ha z c)
    (fun a b ↦ S.jwAnnihilation_anticomm hτ hc y y a b) (fun a b ↦ ?_)
    (fun a b ↦ S.jwAnnihilation_anticomm hτ hc z z a b) (fun a b ↦ ?_)
    (fun a b ↦ S.jwAnnihilation_anticomm hτ hc y z a b) (fun a b ↦ ?_) hW hWu
  · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]
    simp
  · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]
    simp
  · rw [hstar, S.jwAnnihilation_jwCreation hτ hc]
    simp [hyz]

/-- **A scaled dressed hop**: `‖c Y ∓ (c Y)†‖ ≤ |c| d_U` for `Y = ψ†_y W ψ_z` as in
`norm_dressedHop_sub_star_le`. arXiv:1804.02082, lines 1120–1136. -/
theorem norm_smul_dressedHop_sub_star_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {y z : V} (hyz : y ≠ z) (c : ℂ) :
    ‖c • S.dressedHop τ y W z - star (c • S.dressedHop τ y W z)‖ ≤ ‖c‖ * Fintype.card n ∧
      ‖c • S.dressedHop τ y W z + star (c • S.dressedHop τ y W z)‖ ≤
        ‖c‖ * Fintype.card n := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  set u : ℂ := c / (‖c‖ : ℂ) with hudef
  have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc0
  have hcu : c = (‖c‖ : ℂ) * u := by rw [hudef]; field_simp
  have hun : ‖u‖ = 1 := by
    rw [hudef, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc0)]
  have hu : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hun]
    norm_num
  have hW' : ∀ a b, (u • W) a b ∈ A := fun a b ↦ A.smul_mem (hW a b) u
  have hWu' : (u • W)ᴴ * (u • W) = 1 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, hWu, one_smul]
  have hY : c • S.dressedHop τ y W z = (‖c‖ : ℂ) • S.dressedHop τ y (u • W) z := by
    rw [dressedHop_smul, smul_smul, ← hcu]
  have hs : star ((‖c‖ : ℂ) • S.dressedHop τ y (u • W) z) =
      (‖c‖ : ℂ) • star (S.dressedHop τ y (u • W) z) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨h₁, h₂⟩ := norm_dressedHop_sub_star_le hτ hc hstar hA hW' hWu' hyz
  rw [hY, hs, ← smul_sub, ← smul_add, norm_smul, norm_smul, Complex.norm_real, norm_norm]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (norm_nonneg _),
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)⟩

/-- **The norm of a dressed bond**: `‖t ψ†_x W ψ_y + t̄ ψ†_y W† ψ_x‖ ≤ |t| d_U` and
`‖t ψ†_x W ψ_y - t̄ ψ†_y W† ψ_x‖ ≤ |t| d_U` for `W† W = 1`. For the gauge–matter term of a link
this is `‖H_GM(e)‖ ≤ λ_{GM} d_U`, the norm of the tunnelling term of arXiv:1804.02082,
line 1122; the second form, multiplied by the mass difference `±2M` of the end points, is the
commutator `[H_M, H_GM(e)]` of lines 1125–1136. -/
theorem norm_dressedBond_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hWu : Wᴴ * W = 1) {x y : V} (hxy : x ≠ y) (t : ℂ) :
    ‖S.dressedBond τ t (star t) x W Wᴴ y‖ ≤ ‖t‖ * Fintype.card n ∧
      ‖S.dressedBond τ t (-star t) x W Wᴴ y‖ ≤ ‖t‖ * Fintype.card n := by
  have hs : star (t • S.dressedHop τ x W y) = star t • S.dressedHop τ y Wᴴ x := by
    rw [star_smul, star_dressedHop hstar hA hW]
  obtain ⟨h₁, h₂⟩ := norm_smul_dressedHop_sub_star_le hτ hc hstar hA hW hWu hxy t
  rw [hs] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [dressedBond]
    exact h₂
  · rw [dressedBond, neg_smul, ← sub_eq_add_neg]
    exact h₁

/-- **The commutator of two gauge–matter bonds meeting at a vertex has norm at most
`|t| |s| d_U`**: for bonds `t ψ†_v W ψ_y + h.c.` and `s ψ†_v X ψ_z + h.c.` with `v, y, z`
distinct, `W W† = 1` and `X† X = 1`, the commutator is the anti-Hermitian part of the single
tunnelling term `t̄ s ψ†_y W† X ψ_z` (`lie_dressedBond_dressedBond`), and
`‖[t A + h.c., s B + h.c.]‖ ≤ |t| |s| d_U`. This is the constant `λ_{GM}² d_U` for each pair of
bonds meeting at a vertex of arXiv:1804.02082, lines 1104–1122, against the
`2 λ_{GM}² d_U²` of the naive bound `2 ‖h‖ ‖h'‖`. Bonds meeting at other end points are covered
by `dressedBond_comm`. -/
theorem norm_lie_dressedBond_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {W X : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A)
    (hX : ∀ a b, X a b ∈ A) (hWu : W * Wᴴ = 1) (hXu : Xᴴ * X = 1) {v y z : V} (hvy : v ≠ y)
    (hvz : v ≠ z) (hyz : y ≠ z) (t s : ℂ) :
    ‖⁅S.dressedBond τ t (star t) v W Wᴴ y, S.dressedBond τ s (star s) v X Xᴴ z⁆‖ ≤
      ‖t‖ * ‖s‖ * Fintype.card n := by
  have hWs : ∀ a b, Wᴴ a b ∈ A := fun a b ↦ star_mem (hW b a)
  have hXs : ∀ a b, Xᴴ a b ∈ A := fun a b ↦ star_mem (hX b a)
  rw [lie_dressedBond_dressedBond hτ hc hA hW hWs hX hXs hvy hvz hyz]
  have hM : ∀ a b, (Wᴴ * X) a b ∈ A := fun a b ↦ mul_apply_mem (A := A.toSubalgebra) hWs hX a b
  have hMu : (Wᴴ * X)ᴴ * (Wᴴ * X) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      hWu, Matrix.one_mul, hXu]
  have hs : star ((star t * s) • S.dressedHop τ y (Wᴴ * X) z) =
      (t * star s) • S.dressedHop τ z (Xᴴ * W) y := by
    rw [star_smul, star_dressedHop hstar hA hM, conjTranspose_mul, conjTranspose_conjTranspose,
      star_mul', star_star]
  have h := (norm_smul_dressedHop_sub_star_le hτ hc hstar hA hM hMu hyz (star t * s)).1
  rwa [hs, norm_mul, norm_star] at h

/-- **The norm of the gauge–matter term of a link**, `‖H_GM(e)‖ ≤ λ_{GM} d_U` for the coupling
`t ψ†_x U ψ_y + t̄ ψ†_y U† ψ_x` with a unitary link variable whose entries lie in a commutative
star algebra of coefficients (arXiv:1804.02082, line 1122). -/
theorem norm_gaugeMatterTerm_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) {e : E} (hU : ∀ a b, S.U e a b ∈ A)
    (hUu : (S.U e)ᴴ * S.U e = 1) (hUrev : S.Urev e = (S.U e)ᴴ) (he : Λ.src e ≠ Λ.dst e)
    (t : ℂ) : ‖S.gaugeMatterTerm τ t (star t) e‖ ≤ ‖t‖ * Fintype.card n := by
  rw [gaugeMatterTerm_eq_dressedBond, hUrev]
  exact (norm_dressedBond_le hτ hc hstar hA hU hUu he t).1

/-- **The commutator of the gauge–matter terms of two links leaving the same vertex** has norm
at most `|t| |s| d_U` for unitary link variables whose entries lie in a commutative star
algebra of coefficients, as in the group-element basis: the constant `λ_{GM}² d_U` of
arXiv:1804.02082, line 1120, for each pair of meeting bonds. -/
theorem norm_lie_gaugeMatterTerm_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR)
    (hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a)
    (hA : S.IsCoefficientAlgebra τ A.toSubalgebra) (hU : ∀ e a b, S.U e a b ∈ A)
    (hUu : ∀ e, (S.U e)ᴴ * S.U e = 1) (hUu' : ∀ e, S.U e * (S.U e)ᴴ = 1)
    (hUrev : ∀ e, S.Urev e = (S.U e)ᴴ) {e e' : E} (hsrc : Λ.src e' = Λ.src e)
    (he : Λ.src e ≠ Λ.dst e) (he' : Λ.src e ≠ Λ.dst e') (hdst : Λ.dst e ≠ Λ.dst e') (t s : ℂ) :
    ‖⁅S.gaugeMatterTerm τ t (star t) e, S.gaugeMatterTerm τ s (star s) e'⁆‖ ≤
      ‖t‖ * ‖s‖ * Fintype.card n := by
  rw [gaugeMatterTerm_eq_dressedBond, gaugeMatterTerm_eq_dressedBond, hUrev, hUrev, hsrc]
  exact norm_lie_dressedBond_le hτ hc hstar hA (hU e) (hU e') (hUu' e) (hUu e') he he' hdst t s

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

omit [DecidableEq L] in
/-- The gauge–matter Hamiltonians add up to the sum of the bond terms. -/
theorem sum_gaugeMatter_eq_sum_bondTerm [DecidableEq L] [Fintype L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (cls : L → ι) :
    ∑ i, K.gaugeMatter τ grp cls i = ∑ l, K.bondTerm τ grp l := by
  simp only [gaugeMatter]
  exact Finset.sum_fiberwise _ _ _

variable {K τ grp}

/-- **The mass Hamiltonian and a bond**: for mass operators `M_v = μ_v N_v` with the number
operators of all components, `[H_M, Σ_h w_h t_h ψ†_{x_h} W_h ψ_{y_h}] =
Σ_h (μ_{x_h} - μ_{y_h}) w_h t_h ψ†_{x_h} W_h ψ_{y_h}`, exactly. arXiv:1804.02082,
lines 1125–1133. -/
theorem mass_mul_weightedBondTerm_sub (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {μ : V → 𝕜}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (w : H → 𝕜) (l : L) :
    (∑ v, S.matterEmb v (K.mass v)) * K.weightedBondTerm τ grp w l -
        K.weightedBondTerm τ grp w l * ∑ v, S.matterEmb v (K.mass v) =
      K.weightedBondTerm τ grp (K.hopShift μ * w) l := by
  simp only [hmass, map_smul]
  rw [weightedBondTerm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    weightedBondTerm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have key := S.mass_mul_dressedHop_sub τ hτ hc μ (K.hop h).1 (K.hop h).2.1
    (W := S.wilsonLine (K.hop h).2.2) fun v a b ↦ S.commute_matterEmb_wilsonLine v _ _ a b
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, fermionHopping_eq_dressedHop, key, smul_smul,
    Pi.mul_apply, hopShift]
  congr 1
  ring

/-- **The commutator of the mass and a gauge–matter Hamiltonian, exactly**:
`[H_M, H_{GM,i}] = Σ_l Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}` over the bonds
of the class `i`. For the staggered mass `±M` of arXiv:1804.02082 the mass difference along
every hop is `±2M`, and this is `2 M λ_{GM} (ψ† U ψ - h.c.)` summed over the links of the
class (lines 1125–1133). -/
theorem mass_mul_gaugeMatter_sub_eq [Fintype L] {ι : Type*} [DecidableEq ι] (cls : L → ι)
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR) {μ : V → 𝕜}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (i : ι) :
    (∑ v, S.matterEmb v (K.mass v)) * K.gaugeMatter τ grp cls i -
        K.gaugeMatter τ grp cls i * ∑ v, S.matterEmb v (K.mass v) =
      ∑ l with cls l = i, K.weightedBondTerm τ grp (K.hopShift μ) l := by
  rw [gaugeMatter, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← weightedBondTerm_one, mass_mul_weightedBondTerm_sub hτ hc hmass, mul_one]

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
  have h₁ : ∀ w l, ⁅∑ v, S.matterEmb v (K.mass v), K.weightedBondTerm τ grp w l⁆ =
      K.weightedBondTerm τ grp (K.hopShift μ * w) l := fun w l ↦ by
    rw [Ring.lie_def]
    exact mass_mul_weightedBondTerm_sub hτ hc hmass w l
  have h₂ : ∀ w l, ⁅K.weightedBondTerm τ grp w l, ∑ v, S.matterEmb v (K.mass v)⁆ =
      -K.weightedBondTerm τ grp (K.hopShift μ * w) l := fun w l ↦ by
    rw [← h₁, Ring.lie_def, Ring.lie_def, neg_sub]
  have hin : ⁅∑ v, S.matterEmb v (K.mass v), ∑ l, K.bondTerm τ grp l⁆ =
      ∑ l, K.weightedBondTerm τ grp (K.hopShift μ) l := by
    rw [ProductFormula.lie_finset_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← weightedBondTerm_one, h₁, mul_one]
  rw [K.sum_gaugeMatter_eq_sum_bondTerm τ grp cls, hin, ProductFormula.finset_sum_lie]
  simp only [h₂, Finset.sum_neg_distrib]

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

section NormedSharp

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [NormedRing 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} {K : S.KogutSusskind P H} [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
  [Fintype H] {L : Type*} {grp : H → L} [DecidableEq L] [Fintype L]

/-- **The sharp bound on `[H_M, H_{GM,i}]`**: `‖[H_M, H_{GM,i}]‖ ≤ Σ_l ‖Σ_{h ∈ l} (μ_{x_h} -
μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}‖` over the bonds of the class `i`. For the staggered mass
and a unitary link this is `2 M λ_{GM} d_U` per bond (`norm_dressedBond_le`), the constant of
arXiv:1804.02082, line 1136, for any number `d_U` of components; the shift of
`norm_mass_mul_gaugeMatter_sub_le` gives `2 M λ_{GM} d_U²` for `d_U` components. -/
theorem norm_mass_mul_gaugeMatter_sub_le_sum {ι : Type*} [DecidableEq ι] (cls : L → ι)
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR) {μ : V → 𝕜}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (i : ι) :
    ‖(∑ v, S.matterEmb v (K.mass v)) * K.gaugeMatter τ grp cls i -
        K.gaugeMatter τ grp cls i * ∑ v, S.matterEmb v (K.mass v)‖ ≤
      ∑ l with cls l = i, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ := by
  rw [mass_mul_gaugeMatter_sub_eq cls hτ hc hmass]
  exact norm_sum_le _ _

/-- **The sharp bound on `[[H_M, H_{GM}], H_M]`**: at most
`Σ_l ‖Σ_{h ∈ l} (μ_{x_h} - μ_{y_h})² t_h ψ†_{x_h} W_h ψ_{y_h}‖`, which is `4 M² λ_{GM} d_U` per
bond for the staggered mass, the constant of arXiv:1804.02082, line 1164. -/
theorem norm_lie_lie_mass_gaugeMatter_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cls : L → ι) (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
    {μ : V → 𝕜} (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) :
    ‖⁅⁅∑ v, S.matterEmb v (K.mass v), ∑ i, K.gaugeMatter τ grp cls i⁆,
        ∑ v, S.matterEmb v (K.mass v)⁆‖ ≤
      ∑ l, ‖K.weightedBondTerm τ grp (K.hopShift μ * K.hopShift μ) l‖ := by
  rw [lie_lie_mass_gaugeMatter_mass cls hτ hc hmass, norm_neg]
  exact norm_sum_le _ _

end NormedSharp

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
enter through the exact commutators `[h_l, h_{l'}]` of the meeting bonds. The error is at most
`t²/(2N)` times
`2εβ #(link, plaquette) + 2ηε #(bond, link) + Σ_l ‖[H_M, h_l]‖ +
Σ_{i<j} Σ_{l ∈ i} Σ_{l' ∈ j meeting l} ‖[h_l, h_{l'}]‖`. With `norm_dressedBond_le` and
`norm_lie_dressedBond_le` the last two are `2 M λ_{GM} d_U` per bond and `λ_{GM}² d_U` per
meeting pair, the constants of arXiv:1804.02082, lines 1120 and 1136, and `η = λ_{GM} d_U`
gives the constant of line 1143. -/
theorem norm_exp_sub_trotter_fermionic_le_sharp (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian) {ε β η : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / N : ℝ)) • S.electric K.electric) *
          exp ((-Complex.I * (t / N : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • K.gaugeMatter τ grp cls i)).prod) ^
            N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) +
          ∑ l, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ +
          ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ∑ l' with cls l' = j ∧ (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
                ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')),
              ‖K.bondTerm τ grp l * K.bondTerm τ grp l' -
                K.bondTerm τ grp l' * K.bondTerm τ grp l‖) := by
  set HB := ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2
  set HM := ∑ v, S.matterEmb v (K.mass v)
  have hH : K.fermionicHamiltonian τ =
      HB + S.electric K.electric + HM + ∑ i, K.gaugeMatter τ grp cls i := by
    rw [fermionicHamiltonian_eq, K.sum_gaugeMatter τ grp cls, GaugeSystem.electric]
    abel
  rw [hH]
  refine (ProductFormula.norm_exp_sub_trotter_lgt_le _ _ _ _ hHB hHE hHM hHG t hN).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hBM : ⁅HB, HM⁆ = 0 := by
    refine commute_iff_lie_eq.mp (Commute.sum_left _ _ _ fun p _ ↦
      Commute.sum_right _ _ _ fun v _ ↦ Commute.smul_left ?_ _)
    unfold wilsonLoop Matrix.trace
    exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_matterEmb_wilsonLine v _ _ i i).symm
  have hEM : ⁅S.electric K.electric, HM⁆ = 0 :=
    commute_iff_lie_eq.mp (Commute.sum_left _ _ _ fun e _ ↦
      Commute.sum_right _ _ _ fun v _ ↦ S.link_matter_commute e v _ _)
  have hBG : ∀ i, ⁅HB, K.gaugeMatter τ grp cls i⁆ = 0 := fun i ↦
    commute_iff_lie_eq.mp (commute_magnetic_gaugeMatter hU cls i)
  have k₁ : ‖⁅HB, S.electric K.electric⁆‖ ≤
      2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) := by
    rw [Ring.lie_def, norm_sub_rev]
    exact K.norm_electric_mul_magnetic_sub_le hE hB
  have k₅ : ∑ i, ‖⁅S.electric K.electric, K.gaugeMatter τ grp cls i⁆‖ ≤
      2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls])
    rw [Ring.lie_def, norm_sub_rev]
    exact norm_gaugeMatter_mul_electric_sub_le cls hE hη i
  have k₆ : ∑ i, ‖⁅HM, K.gaugeMatter τ grp cls i⁆‖ ≤
      ∑ l, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_fiberwise Finset.univ cls _)
    rw [Ring.lie_def]
    exact norm_mass_mul_gaugeMatter_sub_le_sum cls hτ hc hmass i
  have k₇ : ∑ i, ∑ j with i < j, ‖⁅K.gaugeMatter τ grp cls i, K.gaugeMatter τ grp cls j⁆‖ ≤
      ∑ i, ∑ j with i < j, ∑ l with cls l = i,
        ∑ l' with cls l' = j ∧ (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
            ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')),
          ‖K.bondTerm τ grp l * K.bondTerm τ grp l' -
            K.bondTerm τ grp l' * K.bondTerm τ grp l‖ := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [Ring.lie_def]
    refine (ProductFormula.norm_sum_mul_sum_sub_le_sum_norm _ _ _ _ (fun l l' ↦
      ¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
        ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) fun l _ l' _ h ↦ ?_).trans_eq ?_
    · rw [not_or, not_not, not_not] at h
      exact commute_bondTerm_bondTerm hτ h.1 h.2
    · simp only [Finset.filter_filter]
  simp only [hBM, hEM, hBG, norm_zero, Finset.sum_const_zero] at *
  linarith

/-- **The sharp first-order bound with uniform local constants**: with
`‖Σ_{h ∈ l} (μ_{x_h} - μ_{y_h}) t_h ψ†_{x_h} W_h ψ_{y_h}‖ ≤ κ` for every bond and
`‖[h_l, h_{l'}]‖ ≤ ζ` for every meeting pair, the error is at most `t²/(2N)` times
`2εβ #(link, plaquette) + 2ηε #(bond, link) + κ #bonds + ζ #(meeting pairs of classes
i < j)`. For the staggered mass, unitary links and `|t_h| = λ_{GM}`, the local bounds
`κ = 2 M λ_{GM} d_U`, `ζ = λ_{GM}² d_U` and `η = λ_{GM} d_U` hold
(`GaugeSystem.norm_dressedBond_le`, `GaugeSystem.norm_lie_dressedBond_le`): the constants of
arXiv:1804.02082, lines 1120, 1136 and 1143, which `firstordertrott` (lines 567–573) sums. -/
theorem norm_exp_sub_trotter_fermionic_le_sharp_of_le (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hc : ∀ v, (S.matter v).IsCAR) {μ : V → ℂ}
    (hmass : ∀ v, K.mass v = μ v • (S.matter v).number) (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian) {ε β η κ ζ : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η)
    (hκ : ∀ l, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ ≤ κ)
    (hζ : ∀ l l', (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
      ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) →
        ‖K.bondTerm τ grp l * K.bondTerm τ grp l' - K.bondTerm τ grp l' * K.bondTerm τ grp l‖ ≤
          ζ)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / N : ℝ)) • S.electric K.electric) *
          exp ((-Complex.I * (t / N : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • K.gaugeMatter τ grp cls i)).prod) ^
            N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * ε * β * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ (K.plaquette p).2.links).card : ℝ) +
          2 * η * ε * ∑ l, ((K.bondLinks grp l).card : ℝ) + κ * Fintype.card L +
          ζ * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ((Finset.univ.filter fun l' ↦ cls l' = j ∧
              (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
                ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ)) := by
  refine (norm_exp_sub_trotter_fermionic_le_sharp cls hτ hc hmass hU hHB hHE hHM hHG hE hB hη t
    hN).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₁ : ∑ l, ‖K.weightedBondTerm τ grp (K.hopShift μ) l‖ ≤ κ * Fintype.card L := by
    calc _ ≤ ∑ _l : L, κ := Finset.sum_le_sum fun l _ ↦ hκ l
      _ = κ * Fintype.card L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h₂ : ∑ i, ∑ j with i < j, ∑ l with cls l = i,
        ∑ l' with cls l' = j ∧ (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
            ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l')),
          ‖K.bondTerm τ grp l * K.bondTerm τ grp l' -
            K.bondTerm τ grp l' * K.bondTerm τ grp l‖ ≤
      ζ * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
        ((Finset.univ.filter fun l' ↦ cls l' = j ∧
          (¬Disjoint (K.bondVertices grp l) (K.bondVertices grp l') ∨
            ¬Disjoint (K.bondLinks grp l) (K.bondLinks grp l'))).card : ℝ) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    exact ProductFormula.sum_sum_filter_le_mul_sum_card _ _ _ _ fun l _ l' _ h ↦ hζ l l' h.2
  linarith

/-- **The second-order Trotter error with commuting link entries**: as
`norm_exp_sub_symmetricTrotter_fermionic_le`, with the overlapping triples counted for the
relation `TermsInteract`, which leaves out the pairs of a magnetic and a bond term. The triples
containing such a pair, absent from the nested commutators of arXiv:1804.02082,
lines 1153–1182, no longer enter. -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le_of_linkEntriesCommute
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hM : ∀ v, Commute (K.mass v) (τ v))
    (hU : S.LinkEntriesCommute)
    (hHB : (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2).IsHermitian)
    (hHE : (S.electric K.electric).IsHermitian)
    (hHM : (∑ v, S.matterEmb v (K.mass v)).IsHermitian)
    (hHG : ∀ i, (K.gaugeMatter τ grp cls i).IsHermitian) (c : V → ℂ) {ε β μ η : ℝ}
    (hE : ∀ e, ‖S.linkEmb e (K.electric e)‖ ≤ ε)
    (hB : ∀ p, ‖K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2‖ ≤ β)
    (hμ : ∀ v, ‖S.matterEmb v (K.mass v) - algebraMap ℂ (Matrix m m ℂ) (c v)‖ ≤ μ)
    (hη : ∀ l, ‖K.bondTerm τ grp l‖ ≤ η) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              (List.ofFn fun i ↦
                exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).prod *
          ((List.ofFn fun i ↦
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • K.gaugeMatter τ grp cls i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, S.matterEmb v (K.mass v)) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • S.electric K.electric) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedOverlapSum (splitGroup cls) (K.TermsInteract grp)
          (Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ μ) fun _ ↦ η))) := by
  set z : P ⊕ E ⊕ V ⊕ L → Matrix m m ℂ :=
    Sum.elim 0 (Sum.elim 0 (Sum.elim (fun v ↦ algebraMap ℂ (Matrix m m ℂ) (c v)) 0)) with hzdef
  have hz : ∀ a x, Commute (z a) x := by
    rintro (p | e | v | l) x
    · exact Commute.zero_left x
    · exact Commute.zero_left x
    · exact Algebra.commute_algebraMap_left _ _
    · exact Commute.zero_left x
  have hw : ∀ a, ‖K.splitTerm τ grp a - z a‖ ≤
      Sum.elim (fun _ ↦ β) (Sum.elim (fun _ ↦ ε) (Sum.elim (fun _ ↦ μ) fun _ ↦ η)) a := by
    rintro (p | e | v | l)
    · simpa [z, splitTerm] using hB p
    · simpa [z, splitTerm] using hE e
    · simpa [z, splitTerm] using hμ v
    · simpa [z, splitTerm] using hη l
  have hH : ∀ k, (∑ a with splitGroup cls a = k, K.splitTerm τ grp a).IsHermitian := fun k ↦ by
    rw [K.sum_filter_splitGroup τ grp cls k]
    exact Fin.cases hHB (Fin.cases hHE (Fin.cases hHM hHG)) k
  have hsum : ∑ a, K.splitTerm τ grp a = K.fermionicHamiltonian τ := by
    rw [fermionicHamiltonian_eq, ← K.sum_gaugeMatter τ grp cls]
    simp only [Fintype.sum_sum_type, splitTerm, gaugeMatter]
    rw [Finset.sum_fiberwise Finset.univ cls]
    abel
  have key := ProductFormula.norm_exp_sub_symmetricTrotter_le_nestedOverlapSum (K.splitTerm τ grp)
    z hz (splitGroup cls) (K.TermsInteract grp)
    (fun a b h ↦ K.commute_splitTerm_of_linkEntriesCommute τ grp hτ hM hU h) hH hw t hN
  rw [hsum] at key
  simp only [K.sum_filter_splitGroup τ grp cls, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one] at key
  simpa only [mul_assoc] using key

end MatrixSharp

end KogutSusskind

end GaugeSystem

end LGT
