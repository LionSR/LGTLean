/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SU2ClebschGordanVertex
import LGTLean.TauCeti.RepresentationTheory.SU2.ClebschGordan.Orthogonality

/-!
# The norm of the `SU(2)` Clebsch–Gordan vertex tensor

For fixed spins on the four legs and on the matter, the sum of the squared moduli of the entries of
the vertex tensor `CGtensor` of Zohar and Burrello over all magnetic numbers is

`Σ_{m_l m_d m_r m_u m_p} |A^{j_p m_p}_{l r u d}|² = Σ_{j₁ j₂} (2 j₂ + 1) |α^{j_p j₁ j₂}|²`,

the sum over the intermediate spins allowed by the triangle rules of the three couplings
`(j_l, j_d, j₁)`, `(j₁, j_p, j₂)` and `(j_r, j_u, j₂)` (`LGT.PEPS.SU2CG.sum_norm_sq_cgTensor`). It
follows from the orthogonality of the Clebsch–Gordan coefficients, applied at each of the
three couplings. The coefficients `TauCeti.SU2.clebschGordan` are the normalized ones: for allowed
spins the vectors `Σ_{m₁ m₂} ⟨j₁ m₁ j₂ m₂ | j m⟩ |m₁ m₂⟩` are orthonormal
(`TauCeti.SU2.sum_clebschGordan_mul_clebschGordan`).

For weights `|α| ≤ C` the sum is at most `C² (2j_p + 1)(2j_r + 1)(2j_u + 1)`
(`LGT.PEPS.SU2CG.vertexNormSq_le`).

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331). The norm is not in the
source; it is used in `LGTLean/Examples/PEPS/SU2Normalizable.lean`.
-/

open Matrix TauCeti.SU2
open TNLean.Network.DependentBondNetwork

noncomputable section

namespace LGT

namespace PEPS

namespace SU2CG

/-! ### Orthogonality of the Clebsch–Gordan coefficients as a Parseval identity -/

/-- **The orthogonality of the Clebsch–Gordan coefficients** at fixed `j₁`, `j₂`, for all pairs of
coupled states: `Σ_{m₁ m₂} ⟨m₁ m₂ | j m⟩ ⟨m₁ m₂ | j' m'⟩ = δ_{jj'} δ_{mm'}` if `j` is allowed by the
triangle rule, and zero otherwise. -/
theorem sum_clebschGordan_mul_clebschGordan_ite (d₁ d₂ : ℕ) (d d' : ℕ) (i : Fin (d + 1))
    (i' : Fin (d' + 1)) :
    ∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1),
        clebschGordan d₁ d₂ d i₁ i₂ i * clebschGordan d₁ d₂ d' i₁ i₂ i' =
      if IsTriad d₁ d₂ d ∧ d = d' ∧ (i : ℕ) = i' then 1 else 0 := by
  by_cases h : IsTriad d₁ d₂ d
  · have := sum_clebschGordan_mul_clebschGordan (d' := d') (i' := i') h i.is_le
    simp only [Finset.sum_range] at this
    rw [this]
    simp only [h, true_and]
  · simp [clebschGordan_eq_zero_of_not_isTriad h, h]

/-- The coupled states `|j m⟩` with doubled spin `j < N`. -/
private abbrev Coupled (N : ℕ) : Type :=
  Σ J : Fin N, Fin ((J : ℕ) + 1)

/-- **Parseval's identity for the Clebsch–Gordan coefficients**: the squared norm of the vector
`Σ_{j m} f_{jm} Σ_{m₁ m₂} ⟨m₁ m₂ | j m⟩ |m₁ m₂⟩` is the sum of `|f_{jm}|²` over the allowed `j`. -/
private theorem sum_norm_sq_couple (d₁ d₂ N : ℕ) (f : Coupled N → ℂ) :
    ∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1),
        ‖∑ s : Coupled N, (clebschGordan d₁ d₂ s.1 i₁ i₂ s.2 : ℂ) * f s‖ ^ 2 =
      ∑ s : Coupled N, if IsTriad d₁ d₂ s.1 then ‖f s‖ ^ 2 else 0 := by
  have hexp : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)),
      ((‖∑ s : Coupled N, (clebschGordan d₁ d₂ s.1 i₁ i₂ s.2 : ℂ) * f s‖ ^ 2 : ℝ) : ℂ) =
        ∑ s : Coupled N, ∑ s' : Coupled N, (star (f s) * f s') *
          ((clebschGordan d₁ d₂ s.1 i₁ i₂ s.2 * clebschGordan d₁ d₂ s'.1 i₁ i₂ s'.2 : ℝ) : ℂ) := by
    intro i₁ i₂
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, starRingEnd_apply]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, hexp]
  calc _ = ∑ s : Coupled N, ∑ s' : Coupled N, (star (f s) * f s') *
        ((∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1),
          clebschGordan d₁ d₂ s.1 i₁ i₂ s.2 * clebschGordan d₁ d₂ s'.1 i₁ i₂ s'.2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · rw [sum_clebschGordan_mul_clebschGordan_ite]
          simp only [and_true]
          split_ifs
          · rw [Complex.ofReal_one, mul_one, Complex.ofReal_pow, ← Complex.conj_mul']
            rfl
          · simp
        · intro s' _ hs
          rw [sum_clebschGordan_mul_clebschGordan_ite, ite_eq_right, Complex.ofReal_zero, mul_zero]
          rintro ⟨-, h1, h2⟩
          obtain ⟨J, m⟩ := s
          obtain ⟨J', m'⟩ := s'
          obtain rfl : J = J' := Fin.ext h1
          exact hs (congrArg (Sigma.mk J) (Fin.ext h2.symm))
        · simp

/-! ### The norm of the vertex tensor -/

/-- **The squared norm of the vertex tensor at fixed spins** `l, d` (incoming legs), `r, u`
(outgoing legs) and `p` (matter), all doubled, for the weights `a J₁ J₂` of the intermediate spins:
`Σ_{J₁ J₂} (J₂ + 1) |a J₁ J₂|²` over the spins allowed by the triangle rules. -/
def vertexNormSq (a : ℕ → ℕ → ℂ) (l d r u p : ℕ) : ℝ :=
  ∑ J₁ ∈ Finset.range (l + d + 1), ∑ J₂ ∈ Finset.range (r + u + 1),
    if IsTriad l d J₁ ∧ IsTriad J₁ p J₂ ∧ IsTriad r u J₂ then (J₂ + 1) * ‖a J₁ J₂‖ ^ 2 else 0

theorem vertexNormSq_nonneg (a : ℕ → ℕ → ℂ) (l d r u p : ℕ) : 0 ≤ vertexNormSq a l d r u p :=
  Finset.sum_nonneg fun J₁ _ ↦ Finset.sum_nonneg fun J₂ _ ↦ by split_ifs <;> positivity

/-- The sum over the intermediate spins may run over all doubled spins less than `N`, for `N` above
the sums of the spins of `l`, `d` and of `r`, `u`. -/
private theorem vertexNormSq_eq_sum_fin (a : ℕ → ℕ → ℂ) {l d r u p N : ℕ} (h1 : l + d + 1 ≤ N)
    (h2 : r + u + 1 ≤ N) :
    vertexNormSq a l d r u p = ∑ J₁ : Fin N, ∑ J₂ : Fin N,
      if IsTriad l d J₁ ∧ IsTriad J₁ p J₂ ∧ IsTriad r u J₂ then
        ((J₂ : ℕ) + 1 : ℝ) * ‖a J₁ J₂‖ ^ 2 else 0 := by
  rw [vertexNormSq, Finset.sum_subset (Finset.range_mono h1), Finset.sum_range]
  · refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
    rw [Finset.sum_subset (Finset.range_mono h2), Finset.sum_range]
    intro J₂ _ hJ
    refine ite_eq_right fun h ↦ hJ (Finset.mem_range.mpr ?_)
    have := h.2.2.le_add
    omega
  · intro J₁ _ hJ
    refine Finset.sum_eq_zero fun J₂ _ ↦ ite_eq_right fun h ↦ hJ (Finset.mem_range.mpr ?_)
    have := h.1.le_add
    omega

/-- **A bound of the vertex norm**: for weights of modulus at most `C`, the squared norm at fixed
spins is at most `C² (p + 1)(r + 1)(u + 1)`, in doubled spins. -/
theorem vertexNormSq_le {a : ℕ → ℕ → ℂ} {C : ℝ} (ha : ∀ J₁ J₂, ‖a J₁ J₂‖ ≤ C) (l d r u p : ℕ) :
    vertexNormSq a l d r u p ≤ C ^ 2 * (p + 1) * ((r + 1) * (u + 1)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0 0)
  -- at most `p + 1` spins `J₁` couple with `p` to `J₂`
  have hcard : ∀ J₂ : ℕ, (((Finset.range (l + d + 1)).filter fun J₁ ↦ IsTriad J₁ p J₂).card : ℝ) ≤
      p + 1 := fun J₂ ↦ by
    have hsub : (Finset.range (l + d + 1)).filter (fun J₁ ↦ IsTriad J₁ p J₂) ⊆
        (Finset.range (p + 1)).image fun k ↦ p + J₂ - 2 * k := fun J₁ hJ ↦ by
      obtain ⟨k, hk⟩ := (isTriad_rotate _ _ _).mp (Finset.mem_filter.mp hJ).2
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk⟩
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)
  have hsum : (∑ J₂ ∈ Finset.range (r + u + 1), if IsTriad r u J₂ then ((J₂ : ℝ) + 1) else 0) =
      (r + 1) * (u + 1) := by
    rw [← Finset.sum_filter]
    exact_mod_cast sum_isTriad_succ r u
  unfold vertexNormSq
  rw [Finset.sum_comm]
  calc _ ≤ ∑ J₂ ∈ Finset.range (r + u + 1), (if IsTriad r u J₂ then ((J₂ : ℝ) + 1) else 0) *
        (C ^ 2 * (p + 1)) := by
        refine Finset.sum_le_sum fun J₂ _ ↦ ?_
        by_cases h : IsTriad r u J₂
        · calc _ ≤ ∑ J₁ ∈ Finset.range (l + d + 1),
                if IsTriad J₁ p J₂ then ((J₂ : ℝ) + 1) * C ^ 2 else 0 := by
                refine Finset.sum_le_sum fun J₁ _ ↦ ?_
                split_ifs with h1 h2 h2
                · gcongr
                  exact ha _ _
                · exact absurd h1.2.1 h2
                · positivity
                · exact le_rfl
            _ = ((Finset.range (l + d + 1)).filter fun J₁ ↦ IsTriad J₁ p J₂).card *
                  (((J₂ : ℝ) + 1) * C ^ 2) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (p + 1) * (((J₂ : ℝ) + 1) * C ^ 2) := by
                gcongr
                exact hcard J₂
            _ = _ := by
                rw [ite_eq_left h]
                ring
        · simp [h]
    _ = _ := by
        rw [← Finset.sum_mul, hsum]
        ring

section Vertex

variable {V E : Type*} {Λ : Lattice V E} (o : LegOrder Λ) {ι : Type*} (s : ι → ℕ) {ιP : Type*}
  (sP : ιP → ℕ) (α : V → ι → ι → ι → ι → ιP → ℕ → ℕ → ℂ) (v : V)

/-- The configuration of the legs at a vertex with the labels `|l m_l⟩`, `|d m_d⟩` on the incoming
legs and `|r m_r⟩`, `|u m_u⟩` on the outgoing ones determines the entry of the vertex tensor. -/
private theorem cgTensor_eq_sum_coupled
    (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v) (p : SpinBasis sP) {l d r u : ι}
    {ml : Fin (s l + 1)} {md : Fin (s d + 1)} {mr : Fin (s r + 1)} {mu : Fin (s u + 1)}
    (hl : η (o.inLeg v 0).val = ⟨l, ml⟩) (hd : η (o.inLeg v 1).val = ⟨d, md⟩)
    (hr : η (o.outLeg v 0).val = ⟨r, mr⟩) (hu : η (o.outLeg v 1).val = ⟨u, mu⟩) {N : ℕ}
    (h1 : s l + s d < N) (h2 : s r + s u < N) :
    cgTensor o s sP α v η p =
      ∑ t₁ : Coupled N, (clebschGordan (s l) (s d) t₁.1 ml md t₁.2 : ℂ) *
        ∑ t₂ : Coupled N, (clebschGordan (s r) (s u) t₂.1 mr mu t₂.2 : ℂ) *
          (α v l r u d p.1 t₁.1 t₂.1 *
            (clebschGordan t₁.1 (sP p.1) t₂.1 t₁.2 p.2 t₂.2 : ℂ)) := by
  rw [cgTensor_eq_sum (N := N) (by rw [hl, hd]; exact h1) (by rw [hr, hu]; exact h2)]
  have hl' : ((η (o.inLeg v 0).val).2 : ℕ) = ml := by rw [hl]
  have hd' : ((η (o.inLeg v 1).val).2 : ℕ) = md := by rw [hd]
  have hr' : ((η (o.outLeg v 0).val).2 : ℕ) = mr := by rw [hr]
  have hu' : ((η (o.outLeg v 1).val).2 : ℕ) = mu := by rw [hu]
  simp only [cgTerm, hl', hd', hr', hu']
  simp only [hl, hd, hr, hu, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun J₂ _ ↦
    Finset.sum_congr rfl fun m₂ _ ↦ by ring

/-- **The norm of the vertex tensor at fixed spins**: the sum of the squared moduli of its entries
over the magnetic numbers of the four legs and of the matter is
`Σ_{J₁ J₂} (J₂ + 1) |α^{p J₁ J₂}_{l r u d}|²`, over the intermediate spins allowed by the triangle
rules. The family `η` gives the configuration of the legs with given magnetic numbers. -/
theorem sum_norm_sq_cgTensor (l d r u : ι) (p : ιP)
    {η : Fin (s l + 1) → Fin (s d + 1) → Fin (s r + 1) → Fin (s u + 1) →
      LocalConfig Λ.src Λ.dst (fun _ : E ↦ SpinBasis s) v}
    (hl : ∀ a b c e, η a b c e (o.inLeg v 0).val = ⟨l, a⟩)
    (hd : ∀ a b c e, η a b c e (o.inLeg v 1).val = ⟨d, b⟩)
    (hr : ∀ a b c e, η a b c e (o.outLeg v 0).val = ⟨r, c⟩)
    (hu : ∀ a b c e, η a b c e (o.outLeg v 1).val = ⟨u, e⟩) :
    ∑ mp : Fin (sP p + 1), ∑ a, ∑ b, ∑ c, ∑ e, ‖cgTensor o s sP α v (η a b c e) ⟨p, mp⟩‖ ^ 2 =
      vertexNormSq (α v l r u d p) (s l) (s d) (s r) (s u) (sP p) := by
  obtain ⟨N, h1, h2⟩ : ∃ N, s l + s d + 1 ≤ N ∧ s r + s u + 1 ≤ N :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  have hE : ∀ mp a b c e, cgTensor o s sP α v (η a b c e) ⟨p, mp⟩ = _ := fun mp a b c e ↦
    cgTensor_eq_sum_coupled o s sP α v (η a b c e) ⟨p, mp⟩ (hl a b c e) (hd a b c e)
      (hr a b c e) (hu a b c e) h1 h2
  -- the sum over the magnetic numbers of the legs, by the orthogonality at the outer couplings
  have hlegs : ∀ mp : Fin (sP p + 1), (∑ a, ∑ b, ∑ c, ∑ e,
      ‖cgTensor o s sP α v (η a b c e) ⟨p, mp⟩‖ ^ 2) =
      ∑ t₁ : Coupled N, if IsTriad (s l) (s d) t₁.1 then ∑ t₂ : Coupled N,
        if IsTriad (s r) (s u) t₂.1 then ‖α v l r u d p t₁.1 t₂.1‖ ^ 2 *
          (clebschGordan t₁.1 (sP p) t₂.1 t₁.2 mp t₂.2 *
            clebschGordan t₁.1 (sP p) t₂.1 t₁.2 mp t₂.2) else 0 else 0 := fun mp ↦ by
    simp only [hE]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun c _ ↦ (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm).trans
      Finset.sum_comm]
    simp only [sum_norm_sq_couple]
    rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    split_ifs
    · rw [sum_norm_sq_couple]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq (clebschGordan ..)]
    · simp
  simp only [hlegs, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  -- the sum over the magnetic numbers of the matter and of the first intermediate spin
  have hmid : ∀ J₁ J₂ : Fin N, (∑ mp : Fin (sP p + 1), ∑ m₁ : Fin ((J₁ : ℕ) + 1),
      ∑ m₂ : Fin ((J₂ : ℕ) + 1), clebschGordan J₁ (sP p) J₂ m₁ mp m₂ *
        clebschGordan J₁ (sP p) J₂ m₁ mp m₂) = if IsTriad J₁ (sP p) J₂ then (J₂ : ℝ) + 1 else 0 :=
    fun J₁ J₂ ↦ by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
      simp only [sum_clebschGordan_mul_clebschGordan_ite, and_true]
      split_ifs <;> simp
  rw [vertexNormSq_eq_sum_fin _ h1 h2]
  refine Finset.sum_congr rfl fun J₁ _ ↦ ?_
  by_cases hT : IsTriad (s l) (s d) J₁
  · simp only [hT, ite_true, true_and]
    rw [Finset.sum_congr rfl fun mp _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun J₂ _ ↦ ?_
    by_cases hT' : IsTriad (s r) (s u) J₂
    · simp only [hT', ite_true, and_true, ← Finset.mul_sum]
      rw [hmid]
      split_ifs <;> ring
    · simp [hT']
  · simp [hT]

end Vertex

end SU2CG

end PEPS

end LGT

end
