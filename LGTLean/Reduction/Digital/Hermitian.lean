/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.FullStep
import QICLean.Analysis.Exponential.HermitianProductFormula

/-!
# The Hermiticity of the parts of the Hamiltonian

The Hamiltonian of the digital simulation is Hermitian, and so is each of its eight parts: every
term that is not self-adjoint appears together with its Hermitian conjugate in the same part.

* **Jordan–Wigner fermions.** If the matter operators satisfy `(ψ_a)† = ψ†_a` and the string
  elements are self-adjoint, then the strings are self-adjoint and the global multiplets are
  adjoint, `(ψ_y)† = ψ†_y` (`LGT.GaugeSystem.star_jwAnnihilation`).
* **The hop back is the adjoint of the hop forward.** If the Wilson line of a path `q` from `y`
  to `x` is entrywise the adjoint of that of a path `p` from `x` to `y`, then
  `(ψ†_x W(p) ψ_y)† = ψ†_y W(q) ψ_x` (`LGT.GaugeSystem.star_fermionHopping`). On the matrices of
  the configurations with the links in the group-element basis and a unitary representation,
  `(U_{ab})† = (U†)_{ba}` (`LGT.Digital.conjTranspose_U_apply`), so
  `(ψ†_x U ψ_y)† = ψ†_y U† ψ_x` along every link
  (`LGT.Digital.conjTranspose_fermionHopping_link`).
* **The parts.** If an involution of the terms preserves the classes and sends every term to its
  adjoint, every part is self-adjoint
  (`LGT.GaugeSystem.KogutSusskind.isSelfAdjoint_partHamiltonian`).
  For hopping along every link and back with conjugate couplings, the involution exchanging the two
  directions of a link and the two orientations of a plaquette does this
  (`LGT.GaugeSystem.KogutSusskind.fermionicTerm_linkHoppingSwap`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the
Hamiltonian, with `H_B` and `H_GM` written as a term plus its Hermitian conjugate (lines 389–425),
and its parts (lines 430–446).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.linkHoppingSwap` — the involution of the terms.
* `LGT.Digital.IsPlaquetteReversal` — plaquettes listed in both orientations.

## Main results

* `LGT.GaugeSystem.star_fermionHopping` — `(ψ†_x W(p) ψ_y)† = ψ†_y W(q) ψ_x`.
* `LGT.Digital.conjTranspose_fermionHopping_link` — the hop back is the adjoint of the hop forward.
* `LGT.Digital.conjTranspose_wilsonLoop` — in the group-element basis `W_□† = W_□̄`.
* `LGT.Digital.IsPlaquetteReversal.isHermitian_magnetic`,
  `LGT.Digital.IsPlaquetteReversal.fermionicTerm_linkHoppingSwap` — the magnetic term is Hermitian
  and every term is sent to its adjoint, for plaquettes listed in both orientations.
* `LGT.GaugeSystem.KogutSusskind.isSelfAdjoint_partHamiltonian`,
  `LGT.GaugeSystem.KogutSusskind.isSelfAdjoint_fermionicHamiltonian`.
-/

open Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

/-! ### Jordan–Wigner fermions and the adjoint -/

section Star

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [Ring 𝒜]
  [Algebra ℂ 𝒜] [StarRing 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- The string elements are self-adjoint as observables. -/
def IsSelfAdjointString : Prop :=
  ∀ v, star (S.matterEmb v (τ v)) = S.matterEmb v (τ v)

/-- The annihilation and creation operators of every vertex are adjoint as observables:
`(ψ_a)† = ψ†_a`. -/
def IsAdjointMatter : Prop :=
  ∀ v a, star (S.matterEmb v ((S.matter v).ψ a)) = S.matterEmb v ((S.matter v).ψdag a)

variable {S τ}

/-- **A string is self-adjoint.** -/
theorem star_jwStringOn (hτ : IsSelfAdjointString S τ) (s : Finset V) :
    star (S.jwStringOn τ s) = S.jwStringOn τ s := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty, star_one]
  | insert a s ha ih =>
    have hs : insert a s = {a} ∪ s := rfl
    rw [hs, S.jwStringOn_union τ (Finset.disjoint_singleton_left.mpr ha), jwStringOn_singleton,
      star_mul, ih, hτ a]
    exact (S.commute_jwStringOn_matterEmb τ ha (τ a)).eq

theorem star_jwString [LinearOrder V] [Fintype V] (hτ : IsSelfAdjointString S τ) (x : V) :
    star (S.jwString τ x) = S.jwString τ x :=
  star_jwStringOn hτ _

/-- **The global multiplets are adjoint**: `(ψ_y)† = ψ†_y` for the Jordan–Wigner fermions. -/
theorem star_jwAnnihilation [LinearOrder V] [Fintype V] (hτ : IsSelfAdjointString S τ)
    (hψ : IsAdjointMatter S) (y : V) (a : n) :
    star (S.jwAnnihilation τ y a) = S.jwCreation τ y a := by
  change star (S.jwString τ y * S.matterEmb y ((S.matter y).ψ a)) =
    S.jwString τ y * S.matterEmb y ((S.matter y).ψdag a)
  rw [star_mul, hψ, star_jwString hτ]
  exact (S.commute_jwString_matterEmb τ le_rfl _).eq.symm

theorem star_jwCreation [LinearOrder V] [Fintype V] (hτ : IsSelfAdjointString S τ)
    (hψ : IsAdjointMatter S) (x : V) (a : n) :
    star (S.jwCreation τ x a) = S.jwAnnihilation τ x a := by
  rw [← star_jwAnnihilation hτ hψ, star_star]

/-- **The hop back is the adjoint of the hop forward**: if the Wilson line of a path `q` from `y`
to `x` is entrywise the adjoint of that of a path `p` from `x` to `y`,
`W(q)_{ba} = (W(p)_{ab})†`, then `(ψ†_x W(p) ψ_y)† = ψ†_y W(q) ψ_x`. Source: arXiv:1607.08121,
`H_GM`, lines 410–418. -/
theorem star_fermionHopping [LinearOrder V] [Fintype V] (hτ : IsSelfAdjointString S τ)
    (hψ : IsAdjointMatter S) {x y : V} (p : Λ.Path x y) (q : Λ.Path y x)
    (hW : ∀ a b, star (S.wilsonLine p a b) = S.wilsonLine q b a) :
    star (S.fermionHopping τ p) = S.fermionHopping τ q := by
  simp only [fermionHopping, dotProduct, mulVec, star_sum, Finset.mul_sum, star_mul,
    star_jwAnnihilation hτ hψ, star_jwCreation hτ hψ, hW, mul_assoc]
  exact Finset.sum_comm

end Star

/-! ### Self-adjoint parts -/

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [Ring 𝒜]
  [Algebra ℂ 𝒜] [StarRing 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} (τ : ∀ v, AM v) {P H : Type*}

/-- **The involution of the terms of hopping along every link and back**: the electric and mass
terms are fixed, the plaquettes are moved along an involution `ρ` (for the torus, the reversal of
the orientation), and the two directions `(e, false)`, `(e, true)` of a link are exchanged. -/
def linkHoppingSwap (ρ : P → P) : E ⊕ V ⊕ P ⊕ (E × Bool) → E ⊕ V ⊕ P ⊕ (E × Bool)
  | .inl e => .inl e
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr (.inl p)) => .inr (.inr (.inl (ρ p)))
  | .inr (.inr (.inr h)) => .inr (.inr (.inr (h.1, !h.2)))

theorem linkHoppingSwap_involutive {ρ : P → P} (hρ : Function.Involutive ρ) :
    Function.Involutive (linkHoppingSwap (E := E) (V := V) ρ) := by
  rintro (e | v | p | ⟨e, b⟩)
  · rfl
  · rfl
  · simp [linkHoppingSwap, hρ p]
  · simp [linkHoppingSwap]

variable [LinearOrder V] [Fintype V]

/-- **A part is self-adjoint** when an involution `σ` of the terms preserves the classes and
sends every term to its adjoint. -/
theorem isSelfAdjoint_partHamiltonian [Fintype E] [Fintype P] [Fintype H]
    (K : S.KogutSusskind P H) {κ : Type*} [DecidableEq κ] (cls : E ⊕ V ⊕ P ⊕ H → κ)
    {σ : E ⊕ V ⊕ P ⊕ H → E ⊕ V ⊕ P ⊕ H} (hσ : Function.Involutive σ)
    (hcls : ∀ i, cls (σ i) = cls i)
    (hterm : ∀ i, K.fermionicTerm τ (σ i) = star (K.fermionicTerm τ i))
    (k : κ) : IsSelfAdjoint (K.partHamiltonian τ cls k) := by
  rw [IsSelfAdjoint, partHamiltonian, star_sum]
  simp only [← hterm]
  exact Finset.sum_nbij' σ σ (by simp [hcls]) (by simp [hcls]) (fun i _ ↦ hσ i)
    (fun i _ ↦ hσ i) fun _ _ ↦ rfl

/-- **The Hamiltonian is self-adjoint** when an involution of the terms sends every term to its
adjoint. -/
theorem isSelfAdjoint_fermionicHamiltonian [Fintype E] [Fintype P] [Fintype H]
    (K : S.KogutSusskind P H) {σ : E ⊕ V ⊕ P ⊕ H → E ⊕ V ⊕ P ⊕ H} (hσ : Function.Involutive σ)
    (hterm : ∀ i, K.fermionicTerm τ (σ i) = star (K.fermionicTerm τ i)) :
    IsSelfAdjoint (K.fermionicHamiltonian τ) := by
  rw [IsSelfAdjoint, fermionicHamiltonian, star_sum]
  simp only [← hterm]
  exact Fintype.sum_bijective σ hσ.bijective _ _ fun _ ↦ rfl

/-- **Every term of hopping along every link and back is sent to its adjoint** by
`linkHoppingSwap`, when the electric and mass terms are self-adjoint, the plaquette couplings and
Wilson loops along `ρ` are the conjugates, the coupling back is the conjugate of the coupling
forward, `t'_e = t̄_e`, and the hop back is the adjoint of the hop forward. Source:
arXiv:1607.08121, lines 389–425. -/
theorem fermionicTerm_linkHoppingSwap [StarModule ℂ 𝒜] (electric : ∀ e, AL e)
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) (mass : ∀ v, AM v)
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (plaquette : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (t t' : E → ℂ)
    (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (electric e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) {ρ : P → P}
    (hβ : ∀ p, β (ρ p) = star (β p))
    (hW : ∀ p, S.wilsonLoop (plaquette (ρ p)).2 = star (S.wilsonLoop (plaquette p).2))
    (ht : ∀ e, t' e = star (t e))
    (hop : ∀ e, star (S.fermionHopping τ (.forward e (.nil (Λ.dst e)))) =
      S.fermionHopping τ (.backward e (.nil (Λ.src e))))
    (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (linkHopping S electric electric_mem mass mass_mem plaquette β t t').fermionicTerm τ
        (linkHoppingSwap ρ i) =
      star ((linkHopping S electric electric_mem mass mass_mem plaquette β t t').fermionicTerm τ
        i) := by
  rcases i with e | v | p | ⟨e, _ | _⟩
  · exact (hel e).symm
  · exact (hma v).symm
  · change β (ρ p) • _ = star (β p • _)
    rw [star_smul, hβ]
    exact congrArg _ (hW p)
  · change t' e • _ = star (t e • _)
    rw [star_smul, ht]
    exact congrArg _ (hop e).symm
  · change t e • _ = star (t' e • _)
    rw [star_smul, ht, star_star]
    exact congrArg _ ((star_star _).symm.trans (congrArg star (hop e)))

end KogutSusskind

end GaugeSystem

/-! ### The adjoint on the configuration matrices -/

namespace Digital

open GaugeSystem

/-- **Plaquettes listed in both orientations**: an involution `ρ` of the plaquettes conjugates the
couplings and inverts the holonomies, so that the magnetic term is
`H_B = Σ (λ_B Tr U_□ + h.c.)`. Source: arXiv:1607.08121, lines 389–397. -/
structure IsPlaquetteReversal {V E : Type*} {Λ : Lattice V E} {P : Type*} (G : Type*)
    [Group G] (plaquette : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (ρ : P → P) : Prop where
  involutive : Function.Involutive ρ
  coupling : ∀ p, β (ρ p) = star (β p)
  holonomy : ∀ p (g : E → G), (plaquette (ρ p)).2.holonomy g = ((plaquette p).2.holonomy g)⁻¹

section Link

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q) (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

omit [Fintype G] [DecidableEq G] in
/-- For a unitary representation, `D(g⁻¹)_{ba} = D(g)_{ab}*`. -/
theorem apply_inv_eq_star (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (g : G) (a b : n) :
    D g⁻¹ b a = star (D g a b) := by
  have h1 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : star (D g) = D g⁻¹ :=
    calc star (D g) = star (D g) * (D g * D g⁻¹) := by rw [h1, Matrix.mul_one]
      _ = D g⁻¹ := by rw [← Matrix.mul_assoc, (Matrix.mem_unitaryGroup_iff').1 (hD g),
          Matrix.one_mul]
  rw [← h2, Matrix.star_apply]

include hQ hdiag hD in
/-- **The link variables are unitary**: in the group-element basis, for a unitary
representation, `(U_{ab})† = (U†)_{ba}`. Source: arXiv:1607.08121, lines 227–231. -/
theorem conjTranspose_U_apply (e : E) (a b : n) : (S.U e a b)ᴴ = S.Urev e b a := by
  rw [U_apply_eq_diagonal hQ hdiag, Urev_apply_eq_diagonal hQ hdiag, diagonal_conjTranspose]
  congr 1
  funext q
  rw [Pi.star_apply, apply_inv_eq_star hD]

include hQ hdiag hD in
/-- **The hop back along a link is the adjoint of the hop forward**:
`(ψ†_x U ψ_y)† = ψ†_y U† ψ_x` on the configuration matrices, for the links in the group-element
basis, a unitary representation, and matter whose annihilation and creation operators are
adjoint, with self-adjoint string elements. Source: arXiv:1607.08121, `H_GM`, lines 410–418. -/
theorem conjTranspose_fermionHopping_link [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
    (hτ : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S) (e : E) :
    (S.fermionHopping τ (.forward e (.nil (Λ.dst e))))ᴴ =
      S.fermionHopping τ (.backward e (.nil (Λ.src e))) := by
  refine star_fermionHopping hτ hψ _ _ fun a b ↦ ?_
  rw [wilsonLine_forward, wilsonLine_backward, wilsonLine_nil, wilsonLine_nil, Matrix.mul_one,
    Matrix.mul_one]
  exact conjTranspose_U_apply hQ hdiag hD e a b

include hQ hdiag hD in
/-- **Loops with inverse holonomies have adjoint Wilson loops**, in the group-element basis and
for a unitary representation. Source: arXiv:1607.08121, lines 389–397 and 527–531. -/
theorem wilsonLoop_eq_star_of_holonomy {x y : V} {p : Λ.Path x x} {q : Λ.Path y y}
    (h : ∀ g : E → G, q.holonomy g = (p.holonomy g)⁻¹) :
    S.wilsonLoop q = star (S.wilsonLoop p) := by
  rw [star_eq_conjTranspose, wilsonLoop_eq_diagonal hQ hdiag, wilsonLoop_eq_diagonal hQ hdiag,
    diagonal_conjTranspose]
  congr 1
  funext r
  simp only [Pi.star_apply, h, Matrix.trace, Matrix.diag, star_sum, apply_inv_eq_star hD]

include hQ hdiag hD in
/-- **The Hermitian conjugate of a Wilson loop is the Wilson loop of the reversed loop**, in the
group-element basis and for a unitary representation: `Tr U_□† = Tr U_□̄`. Source:
arXiv:1607.08121, lines 389–397 and 527–531. -/
theorem conjTranspose_wilsonLoop {x : V} (p : Λ.Path x x) :
    (S.wilsonLoop p)ᴴ = S.wilsonLoop p.reverse :=
  (wilsonLoop_eq_star_of_holonomy hQ hdiag hD fun g ↦ Lattice.Path.holonomy_reverse g p).symm

namespace IsPlaquetteReversal

variable {P : Type*} {plaquette : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {ρ : P → P}
  (h : IsPlaquetteReversal G plaquette β ρ)

include h hQ hdiag hD in
/-- **The magnetic term is Hermitian** when the plaquettes are listed in both orientations.
Source: arXiv:1607.08121, lines 389–397. -/
theorem isHermitian_magnetic [Fintype P] :
    (∑ p, β p • S.wilsonLoop (plaquette p).2).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, IsSelfAdjoint, star_sum]
  exact Fintype.sum_bijective ρ h.involutive.bijective _ _ fun p ↦ by
    rw [star_smul, h.coupling, wilsonLoop_eq_star_of_holonomy hQ hdiag hD (h.holonomy p)]

include h hQ hdiag hD in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the involution exchanging the two
directions of every link and the two orientations of every plaquette: on the configuration
matrices, for a unitary representation, self-adjoint electric and mass terms, and the coupling
back the conjugate of the coupling forward. Source: arXiv:1607.08121, lines 389–425. -/
theorem fermionicTerm_linkHoppingSwap [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
    (hτ : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S) {electric : ∀ e, AL e}
    (electric_mem : ∀ e, electric e ∈ (S.link e).invariants) {mass : ∀ v, AM v}
    (mass_mem : ∀ v, mass v ∈ (S.matter v).invariants) (t : E → ℂ)
    (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (electric e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t
        fun e ↦ star (t e)).fermionicTerm τ (KogutSusskind.linkHoppingSwap ρ i) =
      star ((KogutSusskind.linkHopping S electric electric_mem mass mass_mem plaquette β t
        fun e ↦ star (t e)).fermionicTerm τ i) :=
  KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ hel hma h.coupling
    (fun p ↦ wilsonLoop_eq_star_of_holonomy hQ hdiag hD (h.holonomy p)) (fun _ ↦ rfl)
    (conjTranspose_fermionHopping_link hQ hdiag hD hτ hψ) i

end IsPlaquetteReversal

end Link

section Torus

open DigitalPart ProductFormula
open scoped Matrix.Norms.L2Operator

/-- **For Hermitian parts and real time the exponentials are unitary**: the bound hypothesis of
the product formula holds with `M = 1` at `z = -ir`, `r` real. -/
theorem expBound_neg_I_mul_one {N κ : Type*} [Fintype N] [DecidableEq N]
    {A : κ → Matrix N N ℂ} (hA : ∀ k, (A k).IsHermitian) (order : List κ) (r : ℝ) :
    ExpBound A order (-Complex.I * r) 1 := by
  intro l hl s hs
  have h := expBound_smul_I_one hA order (-r) l hl s hs
  rw [gen_smul, smul_smul] at h
  convert h using 4
  simp [mul_comm]

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {M : Type*} [Fintype M] [DecidableEq M]
  {L : ℕ} [NeZero L] (hL : 2 ∣ L) {AL : (ZMod L × ZMod L) × Bool → Type*}
  {AM : ZMod L × ZMod L → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [LinearOrder (ZMod L × ZMod L)]
  {S : GaugeSystem (squareTorus L) D AL AM (Matrix (TorusConfig L G M) (TorusConfig L G M) ℂ)}
  (sgn : ∀ v, AM v)
  (K : S.KogutSusskind ((ZMod L × ZMod L) × Bool) (((ZMod L × ZMod L) × Bool) × Bool))
  {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q) (hrev : HasReversedPlaquettes K)

include hdiag hrev in
/-- **The Trotter error of the digital simulation for a Hermitian Hamiltonian**: if the eight
parts `H_k` are Hermitian, then `n` digital steps of time `r/n` act on `|ψ⟩ ⊗ |e, …, e⟩` as
`e^{-iHr} ⊗ |e, …, e⟩` up to `r²/(2n) Σ_{i<j} ‖[H_i, H_j]‖`, the commutators taken in the order of
`EqSeq`. This is the bound `EqSuzuki1` of the source (lines 1478–1484) without its exponential
factor, which is `1` for unitary steps. Source: arXiv:1607.08121, lines 449–452, 703–709
and 1478–1484. -/
theorem norm_digitalStep_pow_mul_attachKet_sub_le_of_isHermitian
    (hτ : ∀ v, sgn v ∈ (S.matter v).invariants) (t t' : (ZMod L × ZMod L) × Bool → ℂ)
    (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass K.mass_mem
      K.plaquette K.plaquetteCoupling t t')
    (hH : ∀ k, (K.partHamiltonian sgn (torusPart hL) k).IsHermitian) (r : ℝ) {m : ℕ}
    (hm : 0 < m) :
    ‖digitalStep hL sgn K hQ t t' ((-Complex.I * r) / m) ^ m *
          attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) -
        attachKet (Pi.single (1 : EvenPlaquette hL → G) (1 : ℂ)) *
          NormedSpace.exp ((-Complex.I * r) • K.fermionicHamiltonian sgn)‖ ≤
      r ^ 2 / (2 * m) * commSum (K.partHamiltonian sgn (torusPart hL)) digitalOrder := by
  have hz : (-Complex.I * r) / m = -Complex.I * ((r / m : ℝ) : ℂ) := by
    push_cast
    ring
  have hM := expBound_neg_I_mul_one hH digitalOrder (r / m)
  rw [← hz] at hM
  refine (norm_digitalStep_pow_mul_attachKet_sub_le hL sgn K hQ hdiag hrev hτ t t' hK hm hM
    le_rfl).trans_eq ?_
  rw [one_pow, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
    sq_abs]
  ring

end Torus

end Digital

end LGT
