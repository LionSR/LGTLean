/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PacketFrame
import Mathlib.LinearAlgebra.Lagrange

/-!
# Wave packets with prescribed momentum and energy weights

At each momentum, prescribe a nonnegative integrable weight for
each ordered energy. Repeated copies of an energy must receive the
same weight. In the measurable eigenframe take the square roots as
amplitudes. The packet has the requested weights in the intrinsic
description by energy spaces.
-/

open Filter ManyBody Matrix MeasureTheory UnitAddTorus
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LGT.OneParticleBand

variable {D : ℕ} {Q K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [Fintype Q] [DecidableEq Q] {H : UnitaryFlow K} {M : Submodule ℂ K}
  {s : (Fin D → ℤ) × Q → K} {e δ γ c C : ℝ} {A : (Fin D → ℝ) → Matrix Q Q ℂ}
  (R : OneParticleBand H M s e δ γ c C (A ∘ physicalMomentum))
  {E : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}

private theorem eq_of_moments {ι : Type*} [Fintype ι] (L v w : ι → ℝ)
    (hv : ∀ i j, L i = L j → v i = v j) (hw : ∀ i j, L i = L j → w i = w j)
    (h : ∀ n : ℕ, ∑ i, (v i : ℂ) * (L i : ℂ) ^ n = ∑ i, (w i : ℂ) * (L i : ℂ) ^ n) :
    v = w := by
  classical
  have hp (p : Polynomial ℂ) :
      ∑ i, (v i : ℂ) * p.eval (L i : ℂ) = ∑ i, (w i : ℂ) * p.eval (L i : ℂ) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hf, hg]
    | monomial n a =>
      simp only [Polynomial.eval_monomial, mul_left_comm _ a, ← Finset.mul_sum, h n]
  funext j
  let S := Finset.univ.image (fun i ↦ (L i : ℂ))
  let p := Lagrange.interpolate S id (fun z ↦ if z = (L j : ℂ) then 1 else 0)
  have he (i) : p.eval (L i : ℂ) = if L i = L j then 1 else 0 := by
    have hi : (L i : ℂ) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa [p] using Lagrange.eval_interpolate_at_node (s := S) (v := id)
      (fun z ↦ if z = (L j : ℂ) then (1 : ℂ) else 0) (Set.injOn_id _) hi
  have hm (r : ι → ℝ) (hr : ∀ i j, L i = L j → r i = r j) :
      ∑ i, (r i : ℂ) * p.eval (L i : ℂ) =
        (r j : ℂ) * ((Finset.univ.filter fun i ↦ L i = L j).card : ℂ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : L i = L j
    · simp [he, hi, hr i j hi]
    simp [he, hi]
  have hc : 0 < (Finset.univ.filter fun i ↦ L i = L j).card :=
    Finset.card_pos.mpr ⟨j, by simp⟩
  have hh := hp p
  rw [hm v hv, hm w hw] at hh
  exact Complex.ofReal_injective (mul_right_cancel₀ (by exact_mod_cast hc.ne') hh)

private theorem frame_moment {B : Matrix Q Q ℂ} {U : unitaryGroup Q ℂ} {L : Q → ℝ}
    (hu : B * U.val = U.val * diagonal (fun i ↦ (L i : ℂ)))
    (w : Q → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    let v := U.val *ᵥ fun i ↦ (Real.sqrt (w i) : ℂ)
    star v ⬝ᵥ (B ^ n *ᵥ v) = ∑ i, (w i : ℂ) * (L i : ℂ) ^ n := by
  let F := diagonal (fun i ↦ (L i : ℂ))
  have he : B ^ n * U.val = U.val * F ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hu, Matrix.mul_assoc, ← pow_succ']
  have hh : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.prop
  dsimp only
  rw [mulVec_mulVec, he, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, vecMul_vecMul,
    hh, vecMul_one]
  simp only [F, diagonal_pow, dotProduct, mulVec_diagonal, Pi.pow_apply, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← sq, ← Complex.ofReal_pow _ 2, Real.sq_sqrt (hw i), mul_comm]

/-- Every integrable nonnegative weight on the ordered levels, constant on
each block of repeated levels, is the weight of an actual packet. -/
theorem exists_packetWeight (hE : IsOrderedBlochSpectrum A E)
    (w : UnitAddTorus (Fin D) → Fin (Fintype.card Q) → ℝ)
    (hm : ∀ i, Measurable fun t ↦ w t i)
    (hi : ∀ i, Integrable (fun t ↦ w t i) (momentumMeasure D))
    (hw : ∀ t i, 0 ≤ w t i)
    (he : ∀ t i j, E (physicalMomentum t) i = E (physicalMomentum t) j → w t i = w t j) :
    ∃ x : R.space, ∀ᵐ t ∂momentumMeasure D, R.packetWeight E x t = w t := by
  obtain ⟨U, hU, h⟩ := R.exists_packet_frame hE
  let v (t) (j : Q) : ℂ := Real.sqrt (w t (levelIndex Q j))
  let f (t) : EuclideanSpace ℂ Q := WithLp.toLp 2 ((U t).val *ᵥ v t)
  have hv : Measurable v := Measurable.of_eval fun j ↦
    Complex.continuous_ofReal.measurable.comp (hm _).sqrt
  have hf : Measurable f := by
    have hmat : Measurable fun t ↦ (U t).val :=
      (continuous_subtypeVal (p := (· ∈ unitaryGroup Q ℂ))).measurable.comp hU
    have hc : Continuous (fun p : Matrix Q Q ℂ × (Q → ℂ) ↦ p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hmul : Measurable fun t ↦ (U t).val *ᵥ v t :=
      hc.measurable.comp (hmat.prodMk hv)
    exact (WithLp.measurable_toLp 2 (Q → ℂ)).comp hmul
  have hp (t) (ht : R.matrix t * (U t).val =
        (U t).val * diagonal (fun i ↦ (E (physicalMomentum t) (levelIndex Q i) : ℂ))) (n : ℕ) :
      star (f t).ofLp ⬝ᵥ (R.matrix t ^ n *ᵥ (f t).ofLp) =
        ∑ i, (w t i : ℂ) * (E (physicalMomentum t) i : ℂ) ^ n := by
    rw [← Equiv.sum_comp (levelIndex Q)]
    exact frame_moment ht (fun j ↦ w t (levelIndex Q j)) (fun _ ↦ hw _ _) n
  have hf₂ : MemLp f 2 (momentumMeasure D) := by
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ hi i).congr ?_
    filter_upwards [h] with t ht
    have hz := hp t ht 0
    simp only [pow_zero, one_mulVec, mul_one, dotProduct_comm (star _),
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K] at hz
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_pow]
    exact hz.symm
  let x := R.fourier.symm (hf₂.toLp f)
  have hx : ∀ᵐ t ∂momentumMeasure D, R.fourier x t = f t := by
    rw [show R.fourier x = hf₂.toLp f from R.fourier.apply_symm_apply _]
    exact hf₂.coeFn_toLp
  refine ⟨x, ?_⟩
  filter_upwards [h, hx, ae_all_iff.2 (R.packetWeight_moment hE x),
    ae_all_iff.2 (R.matrix_energy_pow x)] with t ht hxt hm' hpow
  refine eq_of_moments (E (physicalMomentum t)) _ _ ?_ (he t) ?_
  · intro i j hij
    simp only [packetWeight, levelWeight, hij]
  intro n
  rw [hm' n, EuclideanSpace.inner_eq_star_dotProduct, hpow n, hxt, dotProduct_comm]
  exact hp t ht n

end LGT.OneParticleBand
