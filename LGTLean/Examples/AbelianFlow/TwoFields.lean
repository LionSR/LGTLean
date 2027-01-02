/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Fidelity
import LGTLean.Examples.AbelianFlow.LocalMatrices
import LGTLean.Examples.AbelianLocalOrder

/-!
# Macroscopic topological order in two fields for all finite abelian groups

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. The Hamiltonian is `twoFieldMatrix G L a b J h =
a ∑ e, (1 - P_e) + b ∑ v, (1 - Q_v) + J ∑ v, (1 - R_v) + h ∑ e, (1 - S_e)`. Here `P_e` averages over
the group element on the link `e`, `Q_v` projects onto trivial flux through the plaquette at `v`,
`R_v` averages over the gauge transformations at the vertex `v`, and `S_e` projects onto `g e = 1`.

Let `λ > 0` be the critical ratio at `h = 0`: for `a, b > 0` there is topological order on the
gauge-invariant states for `a < λ b`, and none for `a > λ b` (`AbelianPotts.HasTopologicalOrder`).
Let `b, J > 0` and `0 < a' < λ b`. We prove that there are `h₀, C, c, g > 0` and `L₀` such that for
all `L ≥ L₀`, `0 ≤ a ≤ a'` and `0 ≤ h ≤ h₀`:

* the Hamiltonian has `|G| ^ 2` eigenvalues within `C e^{-c L}` of some number `e`, and all others
  are at least `e + g`;
* the span `W` of any `|G| ^ 2` orthonormal low eigenfunctions satisfies
  `HasDressedCode W a b J h g M` with `M = a' + |b| + |J| + h₀`. In particular operators on squares
  of side `(1 - η) L` act on `W` as scalars, up to errors almost exponentially small in `L`, and
  states of `W` cannot be prepared by circuits of small depth.

The spectral input for `0 < a ≤ a'` is `exists_twoFieldOrder` from
`LGTLean/Examples/AbelianLocalOrder.lean`. The axis `a = 0` is reached by continuity of the
eigenvalues, and the other statements follow by spectral flow along the rays from `(0, b, J, 0)`.
The threshold `h₀` is not explicit, and nothing is claimed at the critical ratio or for negative
fields. The questions for the group with two elements are formulated in
`docs/conjectures/z2_two_fields.md`, §§9–10.

## Main definitions

* `LGT.AbelianFields.HasCodeLevels`: low eigenfunctions exist, and every choice of them spans a
  code.

## Main results

* `LGT.AbelianFields.exists_twoFieldWindows`: the spectral statement, including both axes.
* `LGT.AbelianFields.exists_twoFieldCodes`: the codes.
* `LGT.AbelianFields.HasCodeLevels.macroscopic`: the matrix elements of operators on large squares.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {a b J h C c g e M : ℝ} {E : Fin (Fintype.card G ^ 2) → ℝ}
  {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}

/-- The matrix `twoFieldMatrix G L a b J h` acts on functions of the configurations as
`twoFieldOperator G L a b J h`. -/
theorem twoFieldMatrix_mulVec_eq_operator (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    twoFieldMatrix G L a b J h *ᵥ f = twoFieldOperator G L a b J h f :=
  funext (twoFieldMatrix_mulVec a b J h f)

/-- Orthonormal low levels in the sense of `AreLowLevels` form a low family of the matrix
`twoFieldMatrix G L a b J h`, with the splitting `C e^{-c L}` and the gap `g`. -/
theorem AreLowLevels.isLowFamily (hl : AreLowLevels G L a b J h C c g e E ψ)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) :
    IsLowFamily (twoFieldMatrix G L a b J h) ψ e (C * Real.exp (-(c * L))) g := by
  refine ⟨ho, ⟨E, fun i ↦ ?_⟩, ?_⟩
  · rw [twoFieldMatrix_mulVec_eq_operator]
    exact hl.2.1 i
  · simp only [twoFieldMatrix_mulVec_eq_operator]
    exact hl.2.2

/-- If the Hamiltonian has ordered levels with the constants `C`, `c`, `g`, and `C e^{-c L} < g`,
then it has `|G| ^ 2` eigenvalues within `C e^{-c L}` of some `e`, and all others are at least
`e + g`. -/
theorem HasOrderedLevels.window (hl : HasOrderedLevels G L a b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) :
    HasFieldWindow G L a b J h (C * Real.exp (-(c * L))) g := by
  obtain ⟨_, _, _, ho, h1, _⟩ := hl
  exact (h1.isLowFamily ho).window (twoFieldMatrix_hermitian G L ..) hsmall

variable (G) in
/-- **Low-energy bands in a closed rectangle of fields.** Let `G` be nontrivial. There is a `λ > 0`,
the critical ratio of the topological order at `h = 0`, with the following property. For all
`b, J > 0` and `0 < a' < λ b` there are `h₀, C, c, g > 0` and `L₀` such that for all `L ≥ L₀`,
`a ∈ [0, a']` and `h ∈ [0, h₀]` the Hamiltonian has `|G| ^ 2` eigenvalues within
`C e^{-c L} ≤ g / 8` of some `e`, all others being at least `e + g`. For `a > 0` it also has ordered
levels (`HasOrderedLevels`) with the same constants. -/
theorem exists_twoFieldWindows [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧
      0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
        ∀ a ∈ Set.Icc 0 a', ∀ h ∈ Set.Icc 0 h₀,
          HasFieldWindow G L a b J h (C * Real.exp (-(c * L))) g ∧
          (0 < a → HasOrderedLevels G L a b J h C c g) := by
  obtain ⟨lam, hlam, H⟩ := exists_twoFieldOrder G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, h0⟩ := (H b hb).2 J a' hJ ha' hlt
  obtain ⟨L₁, h1⟩ := exists_mul_exp_lt (C := 8 * C) hc hg
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, max L₀ L₁, fun L _ hL ↦ ?_⟩
  have h2 := h0 L ((le_max_left ..).trans hL)
  refine ⟨by rw [← mul_assoc]; exact (h1 L ((le_max_right ..).trans hL)).le,
    fun a ha h hh ↦ ⟨?_, fun hpos ↦ h2.2 a ⟨hpos, ha.2⟩ h hh⟩⟩
  exact HasFieldWindow.close_left ha' (fun u hu ↦ (h2.2 u hu h hh).window h2.1) _ ha

variable (G L) in
/-- The Hamiltonian has `|G| ^ 2` orthonormal low eigenfunctions with the splitting `C e^{-c L}` and
the gap `g`, and the span of every such family satisfies `HasDressedCode` with `g` and `M`. -/
def HasCodeLevels (a b J h C c g M : ℝ) : Prop :=
  (∃ e E ψ, (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) ∧
    AreLowLevels G L a b J h C c g e E ψ) ∧
  ∀ e E ψ, (∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0) →
    AreLowLevels G L a b J h C c g e E ψ →
      HasDressedCode (Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (ψ i))) a b J h g M

variable (G) in
/-- **Codes in a closed rectangle of fields.** Let `G` be nontrivial, and let `λ > 0` be the
critical ratio of the topological order at `h = 0`. For all `b, J > 0` and `0 < a' < λ b` there are
`h₀, C, c, g > 0` and `L₀` such that for all `L ≥ L₀`, `a ∈ [0, a']` and `h ∈ [0, h₀]`, orthonormal
low eigenfunctions exist, and the span of every such family satisfies `HasDressedCode` with the gap
`g` and `M = a' + |b| + |J| + h₀`. For `a > 0` the Hamiltonian also has ordered levels
(`HasOrderedLevels`) with the same constants. -/
theorem exists_twoFieldCodes [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ b : ℝ, 0 < b →
    (∀ a, 0 < a → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ J a' : ℝ, 0 < J → 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧
      0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 8 * (C * Real.exp (-(c * L))) ≤ g ∧
        ∀ a ∈ Set.Icc 0 a', ∀ h ∈ Set.Icc 0 h₀,
          HasCodeLevels G L a b J h C c g (a' + |b| + |J| + h₀) ∧
          (0 < a → HasOrderedLevels G L a b J h C c g) := by
  obtain ⟨lam, hlam, H⟩ := exists_twoFieldWindows G
  refine ⟨lam, hlam, fun b hb ↦ ⟨(H b hb).1, fun J a' hJ ha' hlt ↦ ?_⟩⟩
  obtain ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, h0⟩ := (H b hb).2 J a' hJ ha' hlt
  refine ⟨h₀, C, c, g, hh₀, hC, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨hsmall, hw⟩ := h0 L hL
  refine ⟨hsmall, fun a ha h hh ↦ ⟨⟨?_, ?_⟩, (hw a ha h hh).2⟩⟩
  · obtain ⟨e, ψ, hf⟩ := HasLowWindow.exists_family (hw a ha h hh).1
    have hi := hf.linearIndependent
    obtain ⟨ho, ⟨E, hE⟩, he⟩ := hf
    simp only [twoFieldMatrix_mulVec_eq_operator] at hE he
    exact ⟨e, E, ψ, ho, hi, hE, he⟩
  · intro e E ψ ho hl
    exact dressedCode_of_rectangle (hl.isLowFamily ho) (by positivity) hsmall hg
      (fun u hu v hv ↦ (hw u hu v hv).1) ha hh

/-- **Operators on large squares do not distinguish the low levels.** Let the Hamiltonian satisfy
`HasCodeLevels`, and let the `ψ i` be orthonormal low eigenfunctions. Let `0 < η ≤ 1`, `η L ≥ 8`,
`k + η L ≤ L`, and let the links of `R` have base points in `v + {0, …, k}²`. For every matrix `A`
on the configurations of `R` there is a number `m` such that the matrix elements of
`localOperator R A` between `ψ i` and `ψ j` differ from `m δ_{ij}` by at most
`regionCost (g / 4) M η * exp (-regionRate (g / 4) M η * L / (1 + log (1 + L))) * ‖A‖`. -/
theorem HasCodeLevels.macroscopic (H : HasCodeLevels G L a b J h C c g M)
    (hl : AreLowLevels G L a b J h C c g e E ψ)
    (ho : ∀ i j, dot (ψ i) (ψ j) = if i = j then 1 else 0)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hL : 8 ≤ η * L) (v : ZMod L × ZMod L)
    {k : ℕ} (hk : (k : ℝ) + η * L ≤ L) {R : Finset (TorusLink L L)}
    (hR : ∀ e ∈ R, ∃ i j : ℕ, i ≤ k ∧ j ≤ k ∧ e.1 = (v.1 + (i : ZMod L), v.2 + (j : ZMod L)))
    (A : Matrix (R → G) (R → G) ℂ) :
    ∃ m : ℂ, ∀ i j,
      ‖dot (ψ i) (localOperator R A (ψ j)) - if i = j then m else 0‖ ≤
        regionCost (g / 4) M η * Real.exp (-(regionRate (g / 4) M η * nearLinear L)) * ‖A‖ :=
  (H.2 e E ψ ho hl).toHasUniformCodeBounds.localOperator ho hη hη' hL v hk hR A

end LGT.AbelianFields

end
