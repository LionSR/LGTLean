/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PureGaugeSymmetry

/-!
# Matrix product states of matter and gauge field with a local symmetry

A matrix product state of matter and gauge field alternates matter tensors `A^i` (matrices
`D₁ × D₂`) and gauge-field tensors `B^j` (matrices `D₂ × D₁`):
`ψ_{AB}(i₁ j₁ ⋯ i_N j_N) = tr(A^{i₁} B^{j₁} ⋯ A^{i_N} B^{j_N})`, the matrix product vector of
the tensor `(AB)^{(i,j)} = A^i B^j` on the pair alphabet. A gauge transformation at a matter
site acts by `𝓡(g)` on the gauge field to its left, `𝓒(g)` on the matter and `𝓛(g)` on the
gauge field to its right (`def:BABSymm`). When `AB` and `BA` are normal and the state is
invariant, the three physical actions become virtual ones:

* `𝓡(g) · B = B X(g)`, `𝓛(g) · B = Y(g)⁻¹ B`, `𝓒(g) · A = X(g)⁻¹ A Y(g)`,

with `X(g)` a projective representation with the multiplier of `𝓡` and `Y(g)` one with the
inverse of the multiplier of `𝓛`; both are unitary when `𝓡` and `𝓒` are unitary and the
transfer maps of `AB` and `BA` are trace preserving. The converse is
`LGT.MPS.trace_triple_invariant` of `LGTLean.States.GaussLaw`.

The proof is the source's: the identity `(𝓡 · B)(𝓒 · A)(𝓛 · B) = B A B` of three consecutive
matrices follows from the trace pairing against the words of `AB`, and splitting it as a
two-site identity of `AB` and of `BA` (`LGT.MPS.exists_gl_of_mul_eq_mul`) gives `X` and `Y`.
Only the invariance at one matter site of the chain of `N₁ + 2` pairs is used, where `N₁ + 1`
is a length at which the words of `AB` span all matrices.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Definition `def:BABSymm`
(lines 666–672) and Theorem `thm:VirtualGroupTrans` (line 1121, `eq:BRightGroupTrans`,
`eq:AGroupTrans`, proof at lines 2151–2225).

The hypotheses are those of the source or weaker: normality of `AB` and `BA` is used only as
block injectivity, canonical form II only as trace preservation (up to the weight of the single
block), the invariance at one site and one length, and neither the representation property of
`𝓒` nor the relation between the multipliers of `𝓡` and `𝓛`.

## Main results

* `LGT.MPS.triple_eq_of_local_invariant` — the local symmetry on three consecutive matrices.
* `LGT.MPS.exists_virtual_of_local_invariant` — the virtual actions of single operators.
* `LGT.MPS.exists_projective_of_matter_gauge_invariant` — Theorem `thm:VirtualGroupTrans`
  without unitarity: the multipliers of `X` and `Y`.
* `LGT.MPS.virtual_mem_unitaryGroup` — unitarity of `X` and `Y`.
* `LGT.MPS.exists_unitary_projectiveRepresentation_of_matter_gauge_invariant` — Theorem
  `thm:VirtualGroupTrans`, with `X` and `Y` unitary `ProjectiveRepresentation`s.
-/

open Matrix

namespace LGT

namespace MPS

open MPTensor

/-- The sum `Σ_{i,i'} (F^i F'^{i'})† S F^i F'^{i'}` over a pair alphabet, as the sum over the
second letter of the sum over the first. -/
theorem sum_prod_conjTranspose_mul_mul {ι ι' m n p : Type*} [Fintype ι] [Fintype ι']
    [Fintype m] [Fintype n] (F : ι → Matrix m n ℂ) (F' : ι' → Matrix n p ℂ)
    (S : Matrix m m ℂ) :
    ∑ q : ι × ι', (F q.1 * F' q.2)ᴴ * S * (F q.1 * F' q.2) =
      ∑ i', (F' i')ᴴ * (∑ i, (F i)ᴴ * S * F i) * F' i' := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

section General

variable {α κ β₁ β₂ : Type*} [Fintype α] [Fintype κ] [Fintype β₁] [DecidableEq β₁]
  [Fintype β₂] [DecidableEq β₂] {A : α → Matrix β₁ β₂ ℂ} {B : κ → Matrix β₂ β₁ ℂ}
  {N₁ N₂ : ℕ}

/-- **The local symmetry on three consecutive matrices.** If `𝓡 ⊗ 𝓒 ⊗ 𝓛`, acting on the gauge
field of the first pair and the matter and gauge field of the second, fixes the matrix product
vector `ψ_{AB}` of the chain of `N₁ + 2` pairs, and the words of length `N₁ + 1` of `AB` and of
length `N₂ + 1` of `BA` span all matrices, then `(𝓡 · B)^j (𝓒 · A)^i (𝓛 · B)^k = B^j A^i B^k`.
Source: arXiv:1708.00362v2, `def:BABSymm` (line 666) with `K = 1`; the proof of
`thm:VirtualGroupTrans` reaches the same identity through Theorem 1 (lines 2151–2178). -/
theorem triple_eq_of_local_invariant
    (hAB : Kraus.IsNBlkInjective (fun q : α × κ ↦ A q.1 * B q.2) (N₁ + 1))
    (hBA : Kraus.IsNBlkInjective (fun q : κ × α ↦ B q.1 * A q.2) (N₂ + 1))
    (R L : Matrix κ κ ℂ) (Θ : Matrix α α ℂ)
    (h : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : Fin (N₁ + 1) → α × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w)))
    (b₀ : κ) (a₁ : α) (b₁ : κ) :
    (∑ j, R b₀ j • B j) * (∑ i, Θ a₁ i • A i) * (∑ k, L b₁ k • B k) = B b₀ * A a₁ * B b₁ := by
  have hinj : Kraus.IsInjective (Kraus.block (fun q : α × κ ↦ A q.1 * B q.2) (N₁ + 1)) := hAB
  have hA : ∀ a, A a * ((∑ j, R b₀ j • B j) * (∑ i, Θ a₁ i • A i) * (∑ k, L b₁ k • B k) -
      B b₀ * A a₁ * B b₁) = 0 := fun a ↦ by
    refine hinj.eq_zero_of_forall_trace_mul_eq_zero fun w ↦ ?_
    have hw := h a b₀ a₁ b₁ w
    simp only [mpv_eq, coeff_eq, List.ofFn_cons, Kraus.evalWord_cons] at hw
    rw [Kraus.block_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_eq_zero]
    generalize Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) (List.ofFn w) = W at hw ⊢
    have e : A a * (B b₀ * A a₁ * B b₁) * W = A a * B b₀ * (A a₁ * B b₁ * W) := by
      simp only [Matrix.mul_assoc]
    rw [e, ← hw]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← sub_eq_zero]
  refine eq_of_forall_letter_mul_eq hBA (W := 0) fun q ↦ ?_
  rw [Matrix.mul_zero, Matrix.mul_assoc, hA, Matrix.mul_zero]

/-- **Theorem `thm:VirtualGroupTrans` for single operators.** Under the hypotheses of
`triple_eq_of_local_invariant`, there are invertible `X` on `ℂ^{D₁}` and `Y` on `ℂ^{D₂}` with
`𝓡 · B = B X`, `𝓛 · B = Y⁻¹ B` and `𝓒 · A = X⁻¹ A Y`. Source: arXiv:1708.00362v2,
`eq:BRightGroupTrans` and `eq:AGroupTrans` (lines 1126–1156), proof at lines 2151–2225. -/
theorem exists_virtual_of_local_invariant
    (hAB : Kraus.IsNBlkInjective (fun q : α × κ ↦ A q.1 * B q.2) (N₁ + 1))
    (hBA : Kraus.IsNBlkInjective (fun q : κ × α ↦ B q.1 * A q.2) (N₂ + 1))
    (R L : Matrix κ κ ℂ) (Θ : Matrix α α ℂ)
    (h : ∀ (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : Fin (N₁ + 1) → α × κ),
      ∑ j, ∑ i, ∑ k, R b₀ j * Θ a₁ i * L b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w))) :
    ∃ (X : GL β₁ ℂ) (Y : GL β₂ ℂ), (∀ b, ∑ j, R b j • B j = B b * (X : Matrix β₁ β₁ ℂ)) ∧
      (∀ b, ∑ k, L b k • B k = (↑Y⁻¹ : Matrix β₂ β₂ ℂ) * B b) ∧
      ∀ a, ∑ i, Θ a i • A i = (↑X⁻¹ : Matrix β₁ β₁ ℂ) * A a * (Y : Matrix β₂ β₂ ℂ) := by
  have hT := triple_eq_of_local_invariant hAB hBA R L Θ h
  have hT' : ∀ b₀ a₁ b₁, (∑ j, R b₀ j • B j) * ((∑ i, Θ a₁ i • A i) * ∑ k, L b₁ k • B k) =
      B b₀ * (A a₁ * B b₁) := fun b₀ a₁ b₁ ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  obtain ⟨X, hX₁, -⟩ := exists_gl_of_mul_eq_mul hAB
    (P := fun q ↦ A q.1 * ∑ j, R q.2 j • B j)
    (Q := fun q ↦ (∑ i, Θ q.1 i • A i) * ∑ k, L q.2 k • B k) fun q q' ↦ by
      simp only [Matrix.mul_assoc]
      rw [hT']
  obtain ⟨Y, hY₁, hY₂⟩ := exists_gl_of_mul_eq_mul hBA
    (P := fun q ↦ (∑ j, R q.1 j • B j) * ∑ i, Θ q.2 i • A i)
    (Q := fun q ↦ (∑ k, L q.1 k • B k) * A q.2) fun q q' ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  have hB : ∀ b, ∑ j, R b j • B j = B b * (X : Matrix β₁ β₁ ℂ) := fun b ↦
    eq_of_forall_letter_mul_eq hBA fun q ↦ by
      have := hX₁ (q.2, b)
      dsimp only at this
      rw [Matrix.mul_assoc, Matrix.mul_assoc, this, Matrix.mul_assoc]
  have hL : ∀ b, ∑ k, L b k • B k = (↑Y⁻¹ : Matrix β₂ β₂ ℂ) * B b := fun b ↦
    eq_of_forall_mul_letter_eq hAB fun q ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact congrArg (· * B q.2) ((hY₂ (b, q.1)).trans (Matrix.mul_assoc _ _ _).symm)
  refine ⟨X, Y, hB, hL, fun a ↦ ?_⟩
  have hXA : (X : Matrix β₁ β₁ ℂ) * ∑ i, Θ a i • A i = A a * (Y : Matrix β₂ β₂ ℂ) :=
    eq_of_forall_letter_mul_eq hAB fun q ↦ by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (B q.2), ← hB, ← Matrix.mul_assoc (B q.2), hY₁ (q.2, a)]
  rw [Matrix.mul_assoc, ← hXA, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- **Theorem `thm:VirtualGroupTrans` without unitarity.** Let `𝓡(g) 𝓡(h) = γ_R(g, h) 𝓡(gh)`
and `𝓛(g) 𝓛(h) = γ_L(g, h) 𝓛(gh)`, and let `𝓡(g) ⊗ 𝓒(g) ⊗ 𝓛(g)` at one matter site fix `ψ_{AB}`
for every `g`, with `AB` and `BA` block-injective. Then `𝓡(g) · B = B X(g)`,
`𝓛(g) · B = Y(g)⁻¹ B`, `𝓒(g) · A = X(g)⁻¹ A Y(g)`, with `X(g) X(h) = γ_R(g, h) X(gh)` and
`γ_L(g, h) Y(g) Y(h) = Y(gh)`. Source: arXiv:1708.00362v2, `thm:VirtualGroupTrans`,
line 1121. -/
theorem exists_projective_of_matter_gauge_invariant {G : Type*} [Group G]
    (γR γL : G × G → ℂ) (R L : G → Matrix κ κ ℂ) (Θ : G → Matrix α α ℂ)
    (hR : ∀ g h, R g * R h = γR (g, h) • R (g * h))
    (hL : ∀ g h, L g * L h = γL (g, h) • L (g * h))
    (hAB : Kraus.IsNBlkInjective (fun q : α × κ ↦ A q.1 * B q.2) (N₁ + 1))
    (hBA : Kraus.IsNBlkInjective (fun q : κ × α ↦ B q.1 * A q.2) (N₂ + 1))
    (hsym : ∀ (g : G) (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : Fin (N₁ + 1) → α × κ),
      ∑ j, ∑ i, ∑ k, R g b₀ j * Θ g a₁ i * L g b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w))) :
    ∃ (X : G → GL β₁ ℂ) (Y : G → GL β₂ ℂ),
      (∀ g b, ∑ j, R g b j • B j = B b * (X g : Matrix β₁ β₁ ℂ)) ∧
      (∀ g b, ∑ k, L g b k • B k = (↑(Y g)⁻¹ : Matrix β₂ β₂ ℂ) * B b) ∧
      (∀ g a, ∑ i, Θ g a i • A i =
        (↑(X g)⁻¹ : Matrix β₁ β₁ ℂ) * A a * (Y g : Matrix β₂ β₂ ℂ)) ∧
      (∀ g h, (X g : Matrix β₁ β₁ ℂ) * X h = γR (g, h) • (X (g * h) : Matrix β₁ β₁ ℂ)) ∧
      ∀ g h, γL (g, h) • ((Y g : Matrix β₂ β₂ ℂ) * Y h) = (Y (g * h) : Matrix β₂ β₂ ℂ) := by
  choose X Y hXR hYL hΘ using fun g ↦
    exists_virtual_of_local_invariant hAB hBA (R g) (L g) (Θ g) (hsym g)
  refine ⟨X, Y, hXR, hYL, hΘ, fun g h ↦ ?_, fun g h ↦ ?_⟩
  · refine eq_of_forall_letter_mul_eq hAB fun q ↦ ?_
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← hXR, Matrix.mul_smul, ← hXR, Matrix.sum_mul]
    simp only [Matrix.smul_mul, ← hXR, Matrix.sum_smul_sum_smul, hR, Matrix.smul_apply, smul_eq_mul,
      ← smul_smul, ← Finset.smul_sum]
  · have hinv : (↑(Y h)⁻¹ : Matrix β₂ β₂ ℂ) * (↑(Y g)⁻¹ : Matrix β₂ β₂ ℂ) =
        γL (g, h) • (↑(Y (g * h))⁻¹ : Matrix β₂ β₂ ℂ) := by
      refine eq_of_forall_mul_letter_eq hBA fun q ↦ ?_
      simp only [← Matrix.mul_assoc]
      congr 1
      rw [Matrix.mul_assoc, ← hYL, Matrix.mul_sum, Matrix.smul_mul, ← hYL]
      simp only [Matrix.mul_smul, ← hYL, Matrix.sum_smul_sum_smul, hL, Matrix.smul_apply,
        smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
    calc γL (g, h) • ((Y g : Matrix β₂ β₂ ℂ) * Y h)
        = (Y (g * h) : Matrix β₂ β₂ ℂ) * (γL (g, h) • (↑(Y (g * h))⁻¹ : Matrix β₂ β₂ ℂ)) *
            ((Y g : Matrix β₂ β₂ ℂ) * Y h) := by
          rw [Matrix.mul_smul, Units.mul_inv, Matrix.smul_mul, Matrix.one_mul]
      _ = (Y (g * h) : Matrix β₂ β₂ ℂ) := by
          rw [← hinv]
          simp [Matrix.mul_assoc]

/-- **Unitarity of the virtual actions.** If `𝓡` and `𝓒` are unitary, the transfer maps of `AB`
and `BA` are trace preserving up to nonzero weights, `𝓡 · B = B X` and `𝓒 · A = X⁻¹ A Y`, then
`X` and `Y` are unitary. Source: arXiv:1708.00362v2, `thm:VirtualGroupTrans` (line 1121), with
`AB` and `BA` in canonical form II (`def:CFII`, line 404). -/
theorem virtual_mem_unitaryGroup [DecidableEq α] [DecidableEq κ] {R : Matrix κ κ ℂ}
    {Θ : Matrix α α ℂ}
    (hR : R ∈ Matrix.unitaryGroup κ ℂ) (hΘ : Θ ∈ Matrix.unitaryGroup α ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hAB : ∑ q : α × κ, (A q.1 * B q.2)ᴴ * (A q.1 * B q.2) = c₁ • 1)
    (hBA : ∑ q : κ × α, (B q.1 * A q.2)ᴴ * (B q.1 * A q.2) = c₂ • 1)
    {X : GL β₁ ℂ} {Y : GL β₂ ℂ} (hB : ∀ b, ∑ j, R b j • B j = B b * (X : Matrix β₁ β₁ ℂ))
    (hA : ∀ a, ∑ i, Θ a i • A i = (↑X⁻¹ : Matrix β₁ β₁ ℂ) * A a * (Y : Matrix β₂ β₂ ℂ)) :
    (X : Matrix β₁ β₁ ℂ) ∈ Matrix.unitaryGroup β₁ ℂ ∧
      (Y : Matrix β₂ β₂ ℂ) ∈ Matrix.unitaryGroup β₂ ℂ := by
  have hsAB := sum_prod_conjTranspose_mul_mul A B 1
  have hsBA := sum_prod_conjTranspose_mul_mul B A 1
  simp only [Matrix.mul_one] at hsAB hsBA
  rw [hsAB] at hAB
  rw [hsBA] at hBA
  refine ⟨mem_unitaryGroup_of_twist_eq hR hc₁ hAB hB, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  have hBA' : ∑ q : κ × α, (B q.1 * A q.2)ᴴ * 1 * (B q.1 * A q.2) = c₂ • 1 := by
    simp only [Matrix.mul_one]; rw [hsBA, hBA]
  refine conjTranspose_mul_self_eq_one hc₂ hBA' ?_
  have hBAY : ∀ q : κ × α, B q.1 * A q.2 * (Y : Matrix β₂ β₂ ℂ) =
      (∑ j, R q.1 j • B j) * ∑ i, Θ q.2 i • A i := fun q ↦ by
    rw [hB, hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X : Matrix β₁ β₁ ℂ), Units.mul_inv, Matrix.one_mul]
  simp only [hBAY, Matrix.mul_one]
  have hs := sum_prod_conjTranspose_mul_mul (fun b ↦ ∑ j, R b j • B j)
    (fun a ↦ ∑ i, Θ a i • A i) 1
  simp only [Matrix.mul_one] at hs
  rw [hs]
  have hR' := sum_conjTranspose_twist_mul_twist B (Matrix.mem_unitaryGroup_iff'.mp hR) 1
  simp only [Matrix.mul_one] at hR'
  rw [hR', sum_conjTranspose_twist_mul_twist A (Matrix.mem_unitaryGroup_iff'.mp hΘ), hBA]

end General

section Projective

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] {G : Type}
  [Group G] {D₁ D₂ N₁ N₂ : ℕ} {A : α → Matrix (Fin D₁) (Fin D₂) ℂ}
  {B : κ → Matrix (Fin D₂) (Fin D₁) ℂ}

/-- **Theorem `thm:VirtualGroupTrans` (matter and gauge field MPV with a local symmetry).** Let `AB`
and `BA` be normal, with trace-preserving transfer maps up to nonzero weights, let `𝓒` be
unitary and `𝓡`, `𝓛` unitary projective representations with multipliers `γ_R` and `γ_L`, and
let `𝓡(g) ⊗ 𝓒(g) ⊗ 𝓛(g)` at one matter site fix `ψ_{AB}`. Then there are unitary projective
representations `X` on `ℂ^{D₁}` with multiplier `γ_R` and `Y` on `ℂ^{D₂}` with multiplier
`γ_L⁻¹` such that `𝓡(g) · B = B X(g)`, `𝓛(g) · B = Y(g)⁻¹ B` and
`𝓒(g) · A = X(g)⁻¹ A Y(g)`. Source: arXiv:1708.00362v2, `thm:VirtualGroupTrans`, line 1121. -/
theorem exists_unitary_projectiveRepresentation_of_matter_gauge_invariant
    (γR γL : ScalarCocycle G) (R L : G → Matrix κ κ ℂ) (Θ : G → Matrix α α ℂ)
    (hR : ∀ g h, R g * R h = (γR (g, h) : ℂ) • R (g * h))
    (hL : ∀ g h, L g * L h = (γL (g, h) : ℂ) • L (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup κ ℂ) (hΘu : ∀ g, Θ g ∈ Matrix.unitaryGroup α ℂ)
    (hAB : Kraus.IsNBlkInjective (fun q : α × κ ↦ A q.1 * B q.2) (N₁ + 1))
    (hBA : Kraus.IsNBlkInjective (fun q : κ × α ↦ B q.1 * A q.2) (N₂ + 1)) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hTP₁ : ∑ q : α × κ, (A q.1 * B q.2)ᴴ * (A q.1 * B q.2) = c₁ • 1)
    (hTP₂ : ∑ q : κ × α, (B q.1 * A q.2)ᴴ * (B q.1 * A q.2) = c₂ • 1)
    (hsym : ∀ (g : G) (a₀ : α) (b₀ : κ) (a₁ : α) (b₁ : κ) (w : Fin (N₁ + 1) → α × κ),
      ∑ j, ∑ i, ∑ k, R g b₀ j * Θ g a₁ i * L g b₁ k *
          mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, j) (Fin.cons (i, k) w)) =
        mpv (fun q : α × κ ↦ A q.1 * B q.2) (Fin.cons (a₀, b₀) (Fin.cons (a₁, b₁) w))) :
    ∃ (X : ProjectiveRepresentation (D := D₁) γR) (Y : ProjectiveRepresentation (D := D₂) γL⁻¹),
      (∀ g b, ∑ j, R g b j • B j = B b * (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ)) ∧
      (∀ g b, ∑ k, L g b k • B k = (↑(Y.X g)⁻¹ : Matrix (Fin D₂) (Fin D₂) ℂ) * B b) ∧
      (∀ g a, ∑ i, Θ g a i • A i = (↑(X.X g)⁻¹ : Matrix (Fin D₁) (Fin D₁) ℂ) * A a *
        (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ)) ∧
      ∀ g, (X.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup (Fin D₁) ℂ ∧
        (Y.X g : Matrix (Fin D₂) (Fin D₂) ℂ) ∈ Matrix.unitaryGroup (Fin D₂) ℂ := by
  obtain ⟨X, Y, hXR, hYL, hΘ, hX, hY⟩ := exists_projective_of_matter_gauge_invariant
    (fun p ↦ (γR p : ℂ)) (fun p ↦ (γL p : ℂ)) R L Θ hR hL hAB hBA hsym
  have hY' : ∀ g h, (Y g : Matrix (Fin D₂) (Fin D₂) ℂ) * Y h =
      ((γL⁻¹ (g, h) : ℂˣ) : ℂ) • (Y (g * h) : Matrix (Fin D₂) (Fin D₂) ℂ) := fun g h ↦ by
    rw [← hY, smul_smul, Pi.inv_apply, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  exact ⟨⟨X, hX⟩, ⟨Y, hY'⟩, hXR, hYL, hΘ, fun g ↦
    virtual_mem_unitaryGroup (hRu g) (hΘu g) hc₁ hc₂ hTP₁ hTP₂ (hXR g) (hΘ g)⟩

end Projective

end MPS

end LGT
