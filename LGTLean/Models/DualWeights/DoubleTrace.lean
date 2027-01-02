/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.TwoPairHaar
import LGTLean.Models.DualWeights.Gluing

/-!
# Haar integrals with the square of a trace and the trace of a square

For the normalized Haar measure of `SU(N)`, `N ≥ 2`, this file computes

* `∫ (tr U)² (tr U⁻¹)² dU = 2` and `∫ tr(U²) (tr U⁻¹)² dU = 0`;
* `∫ ∫ tr(A B A B) (tr A⁻¹)² (tr B⁻¹)² dA dB = -4 / (N (N² - 1))`.

The second line is `1/d_s - 1/d_a`, with `d_s = N(N+1)/2` and `d_a = N(N-1)/2` the dimensions of
the symmetric and alternating tensors in `ℂ^N ⊗ ℂ^N`. It is the integral of a disc whose boundary
runs twice around two adjacent plaquettes with the holonomies `A` and `B`, filled by two copies of
each plaquette.

The last theorem reduces an integral over many link variables to this one: if each of two words
contains a link variable that occurs in it once, and the one of the second word does not occur in
the first word, then the values of the two words are independent and have Haar law.

## Main results

* `LGT.DualWeights.integral_double_trace`, `LGT.DualWeights.integral_two_free`
-/

open Finset MeasureTheory Matrix

noncomputable section

namespace LGT.DualWeights

variable {N : ℕ}

private def direct (N : ℕ) : ℂ := 2 / ((N : ℂ) ^ 2 - 1)
private def exchanged (N : ℕ) : ℂ := -direct N / N

private theorem pair_coeff (hN : 2 ≤ N) (a b c d i j : Fin N) :
    ∫ U, (entry U a i * star (entry U c c)) * (entry U b j * star (entry U d d)) ∂haar N =
      (colorDelta a c * colorDelta b d) *
          ((direct N / 2) * (colorDelta i c * colorDelta j d) +
           (exchanged N / 2) * (colorDelta i d * colorDelta j c)) +
      (colorDelta a d * colorDelta b c) *
          ((direct N / 2) * (colorDelta i d * colorDelta j c) +
           (exchanged N / 2) * (colorDelta i c * colorDelta j d)) := by
  rw [integral_two_pairs hN]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn' : (N : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show N ^ 2 ≠ 1 by nlinarith))
  unfold exchanged direct
  dsimp
  field_simp
  ring

private theorem pair_trace (hN : 2 ≤ N) (a b i j : Fin N) :
    ∫ U, entry U a i * entry U b j * tr U⁻¹ ^ 2 ∂haar N =
      direct N * (colorDelta i a * colorDelta j b) +
      exchanged N * (colorDelta i b * colorDelta j a) := by
  have hi (c d) : Integrable (fun U : SU N ↦ (entry U a i * star (entry U c c)) *
      (entry U b j * star (entry U d d))) (haar N) := integrable_of_continuous
    ((continuous_entry_conj _ _ _ _).mul (continuous_entry_conj _ _ _ _))
  have ht (U : SU N) : tr U⁻¹ = ∑ c, star (entry U c c) := rfl
  have hx (U : SU N) : entry U a i * entry U b j * tr U⁻¹ ^ 2 =
      ∑ c, ∑ d, (entry U a i * star (entry U c c)) * (entry U b j * star (entry U d d)) := by
    simp only [ht, ← mul_sum, ← sum_mul]
    ring
  simp only [hx]
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ (fun d _ ↦ hi c d)]
  simp_rw [integral_finsetSum _ (fun d _ ↦ hi _ d), pair_coeff hN]
  simp only [sum_add_distrib]
  have hc (x y : Fin N) (f : Fin N → Fin N → ℂ) :
      ∑ c, ∑ d, (colorDelta x c * colorDelta y d) * f c d = f x y := by
    simp [colorDelta, ite_mul]
  have hd (x y : Fin N) (f : Fin N → Fin N → ℂ) :
      ∑ c, ∑ d, (colorDelta x d * colorDelta y c) * f c d = f y x := by
    rw [sum_comm, hc]
  rw [hc, hd]
  ring

private theorem pair_mul (hN : 2 ≤ N) (B : SU N) (a b x y : Fin N) :
    ∫ U, entry (U * B) a x * entry (U * B) b y * tr U⁻¹ ^ 2 ∂haar N =
      direct N * (entry B a x * entry B b y) +
        exchanged N * (entry B b x * entry B a y) := by
  have he (U : SU N) (i j : Fin N) : entry (U * B) i j = ∑ k, entry U i k * entry B k j := rfl
  have hx (U : SU N) : entry (U * B) a x * entry (U * B) b y * tr U⁻¹ ^ 2 =
      ∑ i, ∑ j, (entry U a i * entry U b j * tr U⁻¹ ^ 2) *
        (entry B i x * entry B j y) := by
    rw [he, he, sum_mul_sum]
    simp only [sum_mul]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have hi (i j) : Integrable (fun U : SU N ↦
      entry U a i * entry U b j * tr U⁻¹ ^ 2 * (entry B i x * entry B j y)) (haar N) :=
    integrable_of_continuous
    ((((continuous_entry a i).mul (continuous_entry b j)).mul
      ((continuous_tr.comp continuous_inv).pow 2)).mul
      (continuous_const (y := entry B i x * entry B j y)))
  simp only [hx]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j), integral_mul_const, pair_trace hN]
  simp [colorDelta, add_mul, sum_add_distrib, mul_ite, ite_mul]

private theorem trace_mul_squared (hN : 2 ≤ N) (B : SU N) :
    ∫ U, tr (U * B * (U * B)) * tr U⁻¹ ^ 2 ∂haar N =
      direct N * tr (B * B) + exchanged N * tr B ^ 2 := by
  have ht (U : SU N) : tr (U * U) = ∑ a, ∑ b, entry U a b * entry U b a := rfl
  have hi (a b) : Integrable (fun U : SU N ↦
      entry (U * B) a b * entry (U * B) b a * tr U⁻¹ ^ 2) (haar N) :=
    integrable_of_continuous
    ((((continuous_entry a b).comp (continuous_id.mul (continuous_const (y := B)))).mul
       ((continuous_entry b a).comp (continuous_id.mul (continuous_const (y := B))))).mul
         ((continuous_tr.comp continuous_inv).pow 2))
  simp only [ht, sum_mul]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp_rw [integral_finsetSum _ (fun b _ ↦ hi _ b), pair_mul hN]
  have hB : tr B = ∑ a, entry B a a := rfl
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hB, sq]

/-- `∫ (tr U)² (tr U⁻¹)² dU = 2` on `SU(N)`, for `N ≥ 2`. -/
theorem trace_fourth (hN : 2 ≤ N) :
    ∫ U, tr U ^ 2 * tr U⁻¹ ^ 2 ∂haar N = 2 := by
  have hx (U : SU N) : tr U ^ 2 * tr U⁻¹ ^ 2 =
      ∑ a, ∑ b, entry U a a * entry U b b * tr U⁻¹ ^ 2 := by
    have : tr U = ∑ a, entry U a a := rfl
    rw [this, sq, sum_mul_sum]
    simp only [sum_mul]
  have hi (a b) : Integrable (fun U : SU N ↦
      entry U a a * entry U b b * tr U⁻¹ ^ 2) (haar N) :=
    integrable_of_continuous (((continuous_entry _ _).mul (continuous_entry _ _)).mul
      ((continuous_tr.comp continuous_inv).pow 2))
  simp only [hx]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ (fun b _ ↦ hi a b)]
  simp_rw [integral_finsetSum _ (fun b _ ↦ hi _ b), pair_trace hN]
  rw [sum_diag_delta]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn' : (N : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show N ^ 2 ≠ 1 by nlinarith))
  unfold exchanged direct
  field_simp
  ring

/-- `∫ tr(U²) (tr U⁻¹)² dU = 0` on `SU(N)`, for `N ≥ 2`: the symmetric and the alternating tensors
contribute with opposite signs. -/
theorem integral_crossed_trace (hN : 2 ≤ N) :
    ∫ U, tr (U * U) * tr U⁻¹ ^ 2 ∂haar N = 0 := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h1 : tr (1 : SU N) = (N : ℂ) := by
    change (1 : Matrix (Fin N) (Fin N) ℂ).trace = _
    simp
  have h := trace_mul_squared hN (1 : SU N)
  simp only [mul_one, h1] at h
  rw [h, exchanged]
  field_simp
  ring

/-- **The integral over two plaquettes**:
`∫ ∫ tr(A B A B) (tr A⁻¹)² (tr B⁻¹)² dA dB = -4 / (N (N² - 1))` on `SU(N)`, for `N ≥ 2`. -/
theorem integral_double_trace (hN : 2 ≤ N) :
    (∫ B, ∫ A, tr (A * B * (A * B)) * tr A⁻¹ ^ 2 * tr B⁻¹ ^ 2 ∂haar N ∂haar N) =
      -(4 / ((N : ℂ) * (N ^ 2 - 1))) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h0 := integral_crossed_trace hN
  have hi : Continuous (fun U : SU N ↦ tr U⁻¹ ^ 2) :=
    (continuous_tr.comp continuous_inv).pow 2
  simp only [integral_mul_const, trace_mul_squared hN, add_mul, mul_assoc (direct N),
    mul_assoc (exchanged N)]
  rw [integral_add, integral_const_mul, integral_const_mul, h0, trace_fourth hN]
  · have hn' : (N : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show N ^ 2 ≠ 1 by nlinarith))
    unfold exchanged direct
    field_simp
    ring
  · exact integrable_of_continuous (continuous_const.mul
      ((continuous_tr.comp (continuous_id.mul continuous_id)).mul hi))
  · exact integrable_of_continuous (continuous_const.mul ((continuous_tr.pow 2).mul hi))

variable {E α : Type*} [Fintype E] [DecidableEq α] {φ : α → E}

/-- **Two independent holonomies.** Let `A` and `B` be continuous functions of the variables `V`.
Suppose that as a function of the variable `a` the first has the form `g ↦ X g Y`, that as a
function of the variable `b` the second has this form, and that `A` does not depend on `b`. Then
`∫ F(A, B) = ∫ ∫ F(X, Y) dX dY` for every continuous `F`, with the Haar measure on both sides. The
map `φ` is an injective labelling of links by the variables. -/
theorem integral_two_free (hφ : φ.Injective) (a b : α) {A B : (α → SU N) → SU N}
    (hA : Continuous A) (hB : Continuous B)
    (ha : ∀ V, ∃ X Y, ∀ g, A (Function.update V a g) = X * g * Y)
    (hb : ∀ V, ∃ X Y, ∀ g, B (Function.update V b g) = X * g * Y)
    (hab : ∀ V g, A (Function.update V b g) = A V)
    {F : SU N → SU N → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ U, F (A (U ∘ φ)) (B (U ∘ φ)) ∂linkMeasure N E) =
      ∫ Y, ∫ X, F X Y ∂haar N ∂haar N := by
  classical
  have hc : Continuous (fun U : E → SU N ↦ U ∘ φ) :=
    continuous_pi fun i ↦ continuous_apply (φ i)
  have h (G : SU N → ℂ) (X Y : SU N) :
      ∫ g, G (X * g * Y) ∂haar N = ∫ g, G g ∂haar N := by
    rw [integral_mul_left_eq_self (fun g ↦ G (g * Y)) X, integral_mul_right_eq_self]
  have hi : Integrable (Function.uncurry (fun (U : E → SU N) Y ↦ F (A (U ∘ φ)) Y))
      ((linkMeasure N E).prod (haar N)) :=
    (hF.comp (((hA.comp hc).comp continuous_fst).prodMk
      continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_link (F := fun U ↦ F (A (U ∘ φ)) (B (U ∘ φ)))
    (hF.comp ((hA.comp hc).prodMk (hB.comp hc))) (φ b)]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    obtain ⟨X, Y, hy⟩ := hb (U ∘ φ)
    simp only [Function.update_comp_eq_of_injective _ hφ, hab, hy]
    exact h (F (A (U ∘ φ))) X Y
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y ↦ ?_)
  dsimp only
  rw [integral_link (F := fun U ↦ F (A (U ∘ φ)) Y)
    (hF.comp ((hA.comp hc).prodMk continuous_const)) (φ a)]
  have hx (U : E → SU N) :
      ∫ g, F (A (Function.update U (φ a) g ∘ φ)) Y ∂haar N =
        ∫ g, F g Y ∂haar N := by
    obtain ⟨X, Z, hg⟩ := ha (U ∘ φ)
    simp only [Function.update_comp_eq_of_injective _ hφ, hg]
    exact h (fun g ↦ F g Y) X Z
  simp only [hx, integral_const, probReal_univ, one_smul]

end LGT.DualWeights
