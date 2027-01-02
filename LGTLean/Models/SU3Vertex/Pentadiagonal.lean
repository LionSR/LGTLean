/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RationalOverlaps
import LGTLean.Net.Pentadiagonal.Product

/-!
# A sufficient condition for simple spectrum by two real pentadiagonal matrices

For six labels `w = (p_I, q_I)`, the numbers of triplet and antitriplet bosons on the three legs,
the sector `sector w` is the span of the naive kets with these labels in the Fock space of a
trivalent `SU(3)` vertex. It is finite-dimensional and represents the space of intertwiners (the
multiplicity space) of three irreducible representations. The seventh Casimir operator is
`C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`), where `T_A`, `T_B` are the determinants of the
annihilation operators of the two species.

The kets of a nonzero sector form a chain `ket_0, …, ket_{n+1}` (`chainKet s t a b c d e f i`:
powers `a + i, b + i, c + i, d - i, e - i, f - i` of the six links, `a b c = 0`, and `t` unpaired
determinants of the species `s`). Consider the signed sums of neighbours

  `q_i = (-1)^i (ket_{σ i} + ket_{σ i + 1})`,   `i = 0, …, n`   (`signedPairs`),

in an order given by a permutation `σ`. A vector of the sector is in the kernel of `C_T` if and
only if it is orthogonal to all `q_i`. So on an eigenspace for a nonzero eigenvalue the overlaps
with the `q_i` determine the vector.

**Conditional theorem.** Suppose that there are `g > 0` and two real pentadiagonal matrices `P`,
`P'` with

  `g • C_T q_i = ∑ j, (P' P)_{ij} q_j`   (`PairAction`),

and that `P`, `P'` satisfy the inequalities `ManyBody.Pentadiagonal.ProductBounds` on their rows:
for a positive vector `w` the absolute row sums weighted with `w` are bounded by numbers `B`, `B'`
with `B B' ≤ M²`, and local inequalities (`IntervalBounds`) hold at every position for the spectral
interval given by `M`. Then every eigenspace of `C_T` in the sector has dimension at most one.

The two conditions are hypotheses; they are not proved here. The unconditional result is in
`SeventhSpectrum.lean`. That proof uses a different criterion on a shorter chain and does not
require the row inequalities. The question on the multiplicities of `C_T` is that of
arXiv:2407.19181v2, lines 883–885. The kets are not orthogonal, and no orthogonality is used.

## Main definitions

* `LGT.SU3Vertex.signedPairs` — the vectors `q_i`.
* `LGT.SU3Vertex.PairAction` — the hypothesis on the action of `C_T`.

## Main results

* `LGT.SU3Vertex.signedPairs_kernel` — the kernel of `C_T` in terms of the `q_i`.
* `LGT.SU3Vertex.finrank_sector_inf_eigenspace_of_pairAction` — the conditional theorem.
-/

open scoped MvPolynomial.Fock InnerProductSpace
open Module ManyBody.Pentadiagonal

noncomputable section

namespace LGT.SU3Vertex

variable {s : Bool} {t a b c d e f n : ℕ}

/-- The vector `q_i = (-1)^i (ket_{σ i} + ket_{σ i + 1})`, a signed sum of two neighbouring kets
of a chain. The permutation `σ` of the indices allows to choose the direction of the chain. -/
def signedPairs (s : Bool) (t a b c d e f : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : Fock :=
  (-1 : ℂ) ^ (i : ℕ) • (chainKet s t a b c d e f (σ i) +
    chainKet s t a b c d e f ((σ i).val + 1))

theorem signedPairs_mem_harmonic (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    signedPairs s t a b c d e f σ i ∈ harmonic :=
  harmonic.smul_mem _ (harmonic.add_mem (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _)
    (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _))

/-- A vector `v` of the sector satisfies `C_T v = 0` if and only if it is orthogonal to
`q_0, …, q_n`, for a chain of `n + 2` kets. -/
theorem signedPairs_kernel (h0 : a * b * c = 0) (hn : chainLength d e f = n + 1)
    (σ : Equiv.Perm (Fin (n + 1))) {v : Fock}
    (hv : v ∈ sector (label (quanta a b c d e f) s t)) :
    seventhCasimir v = 0 ↔ ∀ i, ⟪signedPairs s t a b c d e f σ i, v⟫_ℂ = 0 := by
  rw [seventhCasimir_eq_zero_iff_inner h0 hv]
  have h (i) : ⟪signedPairs s t a b c d e f σ i, v⟫_ℂ = 0 ↔
      ⟪chainKet s t a b c d e f (σ i), v⟫_ℂ +
        ⟪chainKet s t a b c d e f ((σ i).val + 1), v⟫_ℂ = 0 := by
    rw [signedPairs, inner_smul_left, inner_add_left, mul_eq_zero]
    simp
  constructor
  · intro he i
    apply (h i).mpr
    rw [he (σ i) (by omega), he ((σ i).val + 1) (by omega), pow_succ]
    ring
  · intro he i hi
    induction i with
    | zero => simp
    | succ i ih =>
      let j : Fin (n + 1) := ⟨i, by omega⟩
      have hh := (h (σ.symm j)).mp (he _)
      rw [Equiv.apply_symm_apply] at hh
      change ⟪chainKet s t a b c d e f i, v⟫_ℂ +
        ⟪chainKet s t a b c d e f (i + 1), v⟫_ℂ = 0 at hh
      rw [ih (by omega)] at hh
      rw [pow_succ, show ⟪chainKet s t a b c d e f (i + 1), v⟫_ℂ =
        -((-1) ^ i * ⟪chainKet s t a b c d e f 0, v⟫_ℂ) from eq_neg_of_add_eq_zero_right hh]
      ring

/-- The seventh Casimir operator acts on the vectors `q_i` by
`g • C_T q_i = ∑ j, (P' P)_{ij} q_j`, where `P = operator n (P false)` and
`P' = operator n (P true)` are two real pentadiagonal matrices. -/
def PairAction (q : Fin (n + 1) → Fock) (g : ℝ) (P : Bool → Rows) : Prop :=
  ∀ i, (g : ℂ) • seventhCasimir (q i) =
    ∑ j, ((LinearMap.toMatrix' (operator n (P true) * operator n (P false)) i j : ℝ) : ℂ) • q j

variable {P : Bool → Rows} {q : Fin (n + 1) → Fock} {g u : ℝ}

private theorem symmetric {x y : Fock} (hx : x ∈ harmonic) (hy : y ∈ harmonic) :
    ⟪seventhCasimir x, y⟫_ℂ = ⟪x, seventhCasimir y⟫_ℂ := by
  rw [← inner_conj_symm x (seventhCasimir y), inner_seventhCasimir x hy,
    inner_seventhCasimir y hx, inner_conj_symm]

/-- Under `PairAction`, the overlaps `⟨q_i, v⟩` of a harmonic eigenvector `v` of `C_T` for the
real number `u` are an eigenvector of `P' P` for `g u`, or zero. -/
theorem PairAction.mem_eigenspace (h : PairAction q g P) (hq : ∀ i, q i ∈ harmonic)
    {v : Fock} (hv : v ∈ harmonic) (he : seventhCasimir v = (u : ℂ) • v) :
    (fun i ↦ ⟪q i, v⟫_ℂ) ∈ End.eigenspace
      ((LinearMap.toMatrix' (operator n (P true) * operator n (P false))).map (↑)).mulVecLin
        ((g * u : ℝ) : ℂ) := by
  rw [End.mem_eigenspace_iff]
  funext i
  have H := congrArg (fun x ↦ ⟪x, v⟫_ℂ) (h i)
  simp only [inner_smul_left, Complex.conj_ofReal, symmetric (hq i) hv, he,
    inner_smul_right, sum_inner] at H
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] using H.symm

/-- Assume `PairAction` and that a vector of the sector orthogonal to all `q_i` is in the kernel
of `C_T`. Then for `u > 0` the dimension of the eigenspace of `C_T` in the sector is at most that
of the eigenspace of `P' P` for `g u`. -/
theorem PairAction.finrank_le {w : Bool × Fin 3 → ℕ} (h : PairAction q g P)
    (hq : ∀ i, q i ∈ harmonic)
    (hk : ∀ x ∈ sector w, (∀ i, ⟪q i, x⟫_ℂ = 0) → seventhCasimir x = 0) (hu : 0 < u) :
    finrank ℂ ↥(sector w ⊓ End.eigenspace seventhCasimir (u : ℂ)) ≤
      finrank ℂ (End.eigenspace
        ((LinearMap.toMatrix' (operator n (P true) * operator n (P false))).map (↑)).mulVecLin
          ((g * u : ℝ) : ℂ)) := by
  let V := sector w ⊓ End.eigenspace seventhCasimir (u : ℂ)
  let W := End.eigenspace
    ((LinearMap.toMatrix' (operator n (P true) * operator n (P false))).map (↑)).mulVecLin
      ((g * u : ℝ) : ℂ)
  let l : V →ₗ[ℂ] W := LinearMap.codRestrict W
    (LinearMap.pi fun i ↦ (innerₛₗ ℂ (q i)).comp V.subtype)
    (fun x ↦ h.mem_eigenspace hq (sector_le_harmonic _ x.property.1)
      (End.mem_eigenspace_iff.mp x.property.2))
  have hl : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hc := hk x x.property.1 fun i ↦ congrArg (fun z : W ↦ (z : Fin (n + 1) → ℂ) i) hx
    rw [End.mem_eigenspace_iff.mp x.property.2] at hc
    exact Subtype.ext ((smul_eq_zero.mp hc).resolve_left (by exact_mod_cast hu.ne'))
  exact LinearMap.finrank_le_finrank_of_injective hl

/-- **Conditional simplicity.** If `g • C_T q_i = ∑ j, (P' P)_{ij} q_j` with `g > 0` and the
pentadiagonal matrices satisfy the inequalities `ProductBounds`, then every eigenspace of `C_T` in
the sector has dimension at most one. Both conditions are hypotheses on the problem of
arXiv:2407.19181v2, lines 883–885, and are not proved here. -/
theorem finrank_sector_inf_eigenspace_of_pairAction
    (h0 : a * b * c = 0) (hn : chainLength d e f = n + 1)
    (σ : Equiv.Perm (Fin (n + 1))) (hg : 0 < g)
    (ha : PairAction (signedPairs s t a b c d e f σ) g P)
    {w : ManyBody.Pentadiagonal.Seq n} {B : Bool → ℝ} {M : ℝ}
    (hb : ProductBounds n P w B M) (z : ℂ) :
    finrank ℂ ↥(sector (label (quanta a b c d e f) s t) ⊓ End.eigenspace seventhCasimir z) ≤ 1 := by
  let W := sector (label (quanta a b c d e f) s t)
  by_cases hv : W ⊓ End.eigenspace seventhCasimir z = ⊥
  · rw [show sector _ = W from rfl, hv, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨x, hx, hx'⟩ := (Submodule.ne_bot_iff _).mp hv
  obtain ⟨r, hr, rfl⟩ := nonneg_of_seventhCasimir_eq_smul (sector_le_harmonic _ hx.1) hx'
    (End.mem_eigenspace_iff.mp hx.2)
  rcases hr.eq_or_lt with rfl | hr
  · have hw : W ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x, hx.1, hx'⟩
    rw [Complex.ofReal_zero, End.eigenspace_zero]
    exact (finrank_sector_inf_ker hw).le
  refine (ha.finrank_le (signedPairs_mem_harmonic σ)
    (fun _ hx h ↦ (signedPairs_kernel h0 hn σ hx).mpr h) hr).trans ?_
  refine (finrank_eigenspace_ofReal_le _ _).trans ?_
  rw [LinearMap.mulVecLin_toMatrix']
  exact hb.finrank_eigenspace_le_one (mul_pos hg hr)

end LGT.SU3Vertex
