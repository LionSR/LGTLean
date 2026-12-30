/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RationalOverlaps
import LGTLean.Net.Pentadiagonal.Product

/-!
# A conditional reduction of the seventh Casimir problem to two real matrices

Kadam, Naskar, Raychowdhury and Stryker ask about the multiplicities of `C_T` in
arXiv:2407.19181v2, lines 883–885. We give sufficient conditions for simplicity
on a sector. For the unconditional result see `SeventhSpectrum.lean`. That proof
uses a different criterion on a shorter chain and does not require the
row inequalities below.

The sum of two consecutive kets tests the departure from the alternating
overlap condition for the kernel. On a nonzero eigenspace the list of such
overlaps is injective. This avoids any assumption of orthogonality of the kets.
-/

open scoped MvPolynomial.Fock InnerProductSpace
open Module ManyBody.Pentadiagonal

noncomputable section

namespace LGT.SU3Vertex

variable {s : Bool} {t a b c d e f n : ℕ}

/-- Sums of adjacent kets with alternating signs. A permutation allows the
orientation of the chain to be chosen before imposing the coefficient bounds. -/
def signedPairs (s : Bool) (t a b c d e f : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : Fock :=
  (-1 : ℂ) ^ (i : ℕ) • (chainKet s t a b c d e f (σ i) +
    chainKet s t a b c d e f ((σ i).val + 1))

theorem signedPairs_mem_harmonic (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    signedPairs s t a b c d e f σ i ∈ harmonic :=
  harmonic.smul_mem _ (harmonic.add_mem (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _)
    (chainKet_mem_harmonic _ _ _ _ _ _ _ _ _))

/-- Testing against the signed pairs detects every nonzero vector of a positive
eigenspace. The assertion here identifies the full annihilator inside the sector. -/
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

/-- A real action on test kets, with a common normalization `g`. -/
def PairAction (q : Fin (n + 1) → Fock) (g : ℝ) (P : Bool → Rows) : Prop :=
  ∀ i, (g : ℂ) • seventhCasimir (q i) =
    ∑ j, ((LinearMap.toMatrix' (operator n (P true) * operator n (P false)) i j : ℝ) : ℂ) • q j

variable {P : Bool → Rows} {q : Fin (n + 1) → Fock} {g u : ℝ}

private theorem symmetric {x y : Fock} (hx : x ∈ harmonic) (hy : y ∈ harmonic) :
    ⟪seventhCasimir x, y⟫_ℂ = ⟪x, seventhCasimir y⟫_ℂ := by
  rw [← inner_conj_symm x (seventhCasimir y), inner_seventhCasimir x hy,
    inner_seventhCasimir y hx, inner_conj_symm]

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

/-- A sufficient condition for simplicity of every eigenvalue in the indicated
sector. The hypotheses on the action and the bounds are additional mathematical
obligations in the problem of arXiv:2407.19181v2, lines 883–885. -/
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
