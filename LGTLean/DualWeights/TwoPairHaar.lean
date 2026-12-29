/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.SpecialUnitaryHaar
import LGTLean.Rep.UnitaryTensorInvariants

/-!
# Two forward and two conjugate strands

For the double links of a cubical surface we use a different orthogonal basis of
invariants from the symmetric and antisymmetric tensors. Let `A` and `B` be the two
matchings of the forward to the conjugate strands. Use `A` and `N B - A`. They are
orthogonal with squared lengths `N²` and `N²(N² - 1)`. The two-copy Haar integral
is a sum of the corresponding two rank-one projections.

This is the balanced four-entry case of arXiv:1812.06069,
equations `sunintegr_fin` and `Wgn_SUN`. We derive it directly from Schur–Weyl duality.
-/

open MeasureTheory Matrix Finset

noncomputable section

namespace LGT.DualWeights

variable {N : ℕ}

/-- Action on ordered pairs of colors. -/
def squareRep (U : SU N) : Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) ℂ :=
  piKronecker (fun _ : Fin 2 ↦ (U : Matrix (Fin N) (Fin N) ℂ))

theorem squareRep_mul (U V : SU N) :
    squareRep (U * V) = squareRep U * squareRep V := by
  rw [squareRep, squareRep, squareRep, piKronecker_mul]
  rfl

theorem squareRep_inv (U : SU N) : squareRep U⁻¹ = (squareRep U)ᴴ := by
  rw [squareRep, squareRep, conjTranspose_piKronecker]
  rfl

theorem continuous_squareRep (a b : Fin 2 → Fin N) :
    Continuous fun U : SU N ↦ squareRep U a b :=
  continuous_finsetProd univ fun i _ ↦ continuous_entry (a i) (b i)

private def twoMoment (p q : Fin 2 → Fin N) :
    Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) ℂ :=
  Matrix.of fun r s ↦ ∫ U, squareRep U r p * squareRep U⁻¹ q s ∂haar N

private theorem twoMoment_commute (p q : Fin 2 → Fin N) (V : SU N) :
    squareRep V * twoMoment p q = twoMoment p q * squareRep V := by
  ext r s
  have hi (i j) : Continuous fun U : SU N ↦ squareRep U i p * squareRep U⁻¹ q j :=
    (continuous_squareRep _ _).mul ((continuous_squareRep _ _).comp continuous_inv)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [twoMoment, Matrix.of_apply, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _, ← integral_finsetSum _]
  · conv_rhs => rw [← integral_mul_left_eq_self _ V]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [← mul_assoc, ← sum_mul, ← Matrix.mul_apply, ← squareRep_mul]
    simp only [mul_assoc, ← mul_sum, ← Matrix.mul_apply, ← squareRep_mul, _root_.mul_inv_rev,
      inv_mul_cancel, mul_one]
  all_goals
    intro i _
    apply integrable_of_continuous
    first | exact continuous_const.mul (hi i s) | exact (hi r i).mul continuous_const

/-- Kronecker delta on colors. -/
def colorDelta (i j : Fin N) : ℂ := if i = j then 1 else 0

/-- A matrix commuting with the two-fold tensor representation is a
linear combination of the identity and the transposition. -/
theorem squareRep_span (X : Matrix (Fin 2 → Fin N) (Fin 2 → Fin N) ℂ)
    (hc : ∀ V : SU N, squareRep V * X = X * squareRep V) :
    ∃ α β : ℂ, ∀ a b c d, X ![a, b] ![c, d] =
      α * (colorDelta a c * colorDelta b d) + β * (colorDelta a d * colorDelta b c) := by
  have hm := Matrix.mem_span_matching rfl (X := X) (fun V hV ↦ hc ⟨V, hV⟩)
  clear hc
  induction hm using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨σ, rfl⟩ := hM
    have h : ∀ π : Equiv.Perm (Fin 2), π = Equiv.refl _ ∨ π = Equiv.swap 0 1 := by
      decide +kernel
    rcases h σ with rfl | rfl
    · refine ⟨1, 0, fun a b c d ↦ ?_⟩
      simp [matching, Fin.forall_fin_two, colorDelta, and_comm, ← ite_and]
    · refine ⟨0, 1, fun a b c d ↦ ?_⟩
      simp [matching, Fin.forall_fin_two, colorDelta, and_comm, ← ite_and]
  | zero => exact ⟨0, 0, fun _ _ _ _ ↦ by simp⟩
  | add A B _ _ hA hB =>
    obtain ⟨α, β, hα⟩ := hA
    obtain ⟨γ, δ, hγ⟩ := hB
    refine ⟨α + γ, β + δ, fun a b c d ↦ ?_⟩
    rw [Matrix.add_apply, hα, hγ]
    ring
  | smul k M _ hM =>
    obtain ⟨α, β, hα⟩ := hM
    refine ⟨k * α, k * β, fun a b c d ↦ ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, hα]
    ring

private theorem twoMoment_entries (a b c d i j k l : Fin N) :
    twoMoment ![i, j] ![k, l] ![a, b] ![c, d] =
    ∫ U, (entry U a i * star (entry U c k)) * (entry U b j * star (entry U d l)) ∂haar N := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [squareRep_inv, conjTranspose_apply]
  simp only [squareRep, piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val, star_mul, entry]
  ring

private theorem twoMoment_diag (i j k l : Fin N) :
    ∑ a, ∑ b, twoMoment ![i, j] ![k, l] ![a, b] ![a, b] =
      colorDelta i k * colorDelta j l := by
  have hi (a b) : Integrable (fun U : SU N ↦ (entry U a i * star (entry U a k)) *
      (entry U b j * star (entry U b l))) (haar N) := integrable_of_continuous
    ((continuous_entry_conj _ _ _ _).mul (continuous_entry_conj _ _ _ _))
  simp only [twoMoment_entries]
  simp_rw [← integral_finsetSum _ fun b _ ↦ hi _ b]
  rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp only [← mul_sum, ← sum_mul, Complex.star_def, sum_conj_mul, integral_const,
    probReal_univ, one_smul, colorDelta]

private theorem twoMoment_flip (i j k l : Fin N) :
    ∑ a, ∑ b, twoMoment ![i, j] ![k, l] ![a, b] ![b, a] =
      colorDelta i l * colorDelta j k := by
  refine Eq.trans ?_ (twoMoment_diag i j l k)
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [twoMoment_entries, twoMoment_entries]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by dsimp; ring)

theorem sum_diag_delta (α β : ℂ) (N : ℕ) :
    ∑ a : Fin N, ∑ b : Fin N,
      (α * (colorDelta a a * colorDelta b b) + β * (colorDelta a b * colorDelta b a)) =
      α * N ^ 2 + β * N := by
  simp [colorDelta, eq_comm, sum_add_distrib]
  ring

/-- **The two-pair Haar integral** in an orthogonal matching basis. The `i,j` strands
are forward and the `k,l` strands are conjugate. The two terms are rank one between
the row and column ends of the link. -/
theorem integral_two_pairs (hN : 2 ≤ N) (a b c d i j k l : Fin N) :
    ∫ U, (entry U a i * star (entry U c k)) * (entry U b j * star (entry U d l)) ∂haar N =
      let A := colorDelta a c * colorDelta b d
      let B := colorDelta a d * colorDelta b c
      let A' := colorDelta i k * colorDelta j l
      let B' := colorDelta i l * colorDelta j k
      (A * A' + (N * B - A) * (N * B' - A') / ((N : ℂ) ^ 2 - 1)) / (N : ℂ) ^ 2 := by
  obtain ⟨α, β, h⟩ := squareRep_span _ (twoMoment_commute ![i, j] ![k, l])
  have h₁ := twoMoment_diag i j k l
  have h₂ := twoMoment_flip i j k l
  simp only [h, sum_diag_delta] at h₁
  simp only [h, add_comm (α * _) (β * _), sum_diag_delta] at h₂
  rw [← twoMoment_entries, h]
  dsimp
  rw [← h₁, ← h₂]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn' : (N : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show N ^ 2 ≠ 1 by nlinarith))
  field_simp
  ring

end LGT.DualWeights
