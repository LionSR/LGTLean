/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.SecondOrderTransform

/-!
# The Hamiltonian of a band to the second order

Let `k₁` be the Hamiltonian of a band above one pattern, without the energies of the ground state
and of the band, as in `LGT.exists_band_frame`. Between two states `φ`, `ψ` of the unperturbed band
it is

`⟨φ, B ψ⟩ - ⟨p, B p⟩ ⟨φ, ψ⟩ - ⟨B φ, (H₀ - ε₀)⁻¹ B ψ⟩ + ⟨B p, H₀⁻¹ B p⟩ ⟨φ, ψ⟩`

(`LGT.PatternGap.secondForm`), up to an error of the third order in the size of the interaction `B`
(`LGT.PatternGap.norm_expConj_sub_second_le`). The error decays with the distance of the states in
the same way as the matrix elements.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- The matrix element `⟨φ, (d - ε)⁻¹ ψ⟩`, without the points where `d = ε`. -/
def resolventForm {X : Type*} (d : X → ℝ) (ε : ℝ) (φ ψ : ℓ²(X, ℂ)) : ℂ :=
  ∑' x, ((d x - ε)⁻¹ : ℝ) * (starRingEnd ℂ (φ x) * ψ x)

/-- **The first order of the energy above the ground state** between two states: the matrix element
of the interaction `B`, without its value in the state `1_p`. -/
def firstForm {X : Type*} (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (p : X) (φ ψ : ℓ²(X, ℂ)) : ℂ :=
  ⟪φ, B ψ⟫_ℂ - ⟪(ketL2 p : ℓ²(X, ℂ)), B (ketL2 p)⟫_ℂ * ⟪φ, ψ⟫_ℂ

/-- **The second order of the energy above the ground state** between two states of the energy
`ε₀`: the first and the second order of the interaction `B`, without the values in the state `1_p`
of the energy zero. -/
def secondForm {X : Type*} (d : X → ℝ) (ε₀ : ℝ) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (p : X)
    (φ ψ : ℓ²(X, ℂ)) : ℂ :=
  ⟪φ, B ψ⟫_ℂ - ⟪(ketL2 p : ℓ²(X, ℂ)), B (ketL2 p)⟫_ℂ * ⟪φ, ψ⟫_ℂ +
    (-resolventForm d ε₀ (B φ) (B ψ) +
      resolventForm d 0 (B (ketL2 p)) (B (ketL2 p)) * ⟪φ, ψ⟫_ℂ)

theorem inner_bandInverse {X : Type*} {d : X → ℝ} {ε₀ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (φ ψ : ℓ²(X, ℂ)) :
    ⟪φ, bandInverse d ε₀ δ hδ hd ψ⟫_ℂ = resolventForm d ε₀ φ ψ := by
  rw [lp.inner_eq_tsum, resolventForm]
  refine tsum_congr fun x ↦ ?_
  rw [bandInverse_apply, RCLike.inner_apply]
  ring

/-- **The resolvent from a solution of the equation** `(d - ε) χ = ψ`. -/
theorem resolventForm_eq_inner {X : Type*} {d : X → ℝ} {ε : ℝ} {ψ χ : ℓ²(X, ℂ)}
    (hχ : ∀ x, ψ x = ((d x - ε : ℝ) : ℂ) * χ x) (hε : ∀ x, d x = ε → χ x = 0) (φ : ℓ²(X, ℂ)) :
    resolventForm d ε φ ψ = ⟪φ, χ⟫_ℂ := by
  rw [lp.inner_eq_tsum, resolventForm]
  refine tsum_congr fun x ↦ ?_
  rw [RCLike.inner_apply, hχ]
  by_cases h : d x = ε
  · rw [hε x h, h, sub_self]
    simp
  · have h1 : ((d x - ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h)
    push_cast at h1 ⊢
    field_simp

/-- **The first order and the second order** of `LGT.PatternGap.secondForm` are linear and quadratic
in the interaction. -/
theorem secondForm_smul {X : Type*} {d : X → ℝ} {ε₀ : ℝ} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {p : X}
    {φ ψ : ℓ²(X, ℂ)} (s : ℝ) : secondForm d ε₀ ((s : ℂ) • B) p φ ψ =
      (s : ℂ) * firstForm B p φ ψ +
        (s : ℂ) ^ 2 * (secondForm d ε₀ B p φ ψ - firstForm B p φ ψ) := by
  have h3 : ∀ (ε : ℝ) (χ χ' : ℓ²(X, ℂ)), resolventForm d ε ((s : ℂ) • χ) ((s : ℂ) • χ') =
      (s : ℂ) ^ 2 * resolventForm d ε χ χ' := fun ε χ χ' ↦ by
    rw [resolventForm, resolventForm, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, Complex.conj_ofReal]
    ring
  simp only [secondForm, firstForm, _root_.smul_apply, inner_smul_right, h3]
  ring

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ}

/-- The conjugate of a family that vanishes on the patterns, relative to the energy. -/
theorem HasNormalSize.norm_expConj_le {c r : ℝ} (hV : HasNormalSize h I J 𝒞 c V r) (hr : 0 ≤ r)
    (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hloc : ∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0)
    {F : (𝔼 → κ) → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (hFX : ∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |F x - F y| ≤ c * X.card)
    (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (hd : ∀ x, 0 ≤ ∑ b, h b x) :
    ‖expConj F M hF (rootOp (fun x ↦ ∑ b, h b x) J hJ hd * (∑ X, V X + W) *
      rootOp (fun x ↦ ∑ b, h b x) J hJ hd)‖ ≤ r + Real.exp (2 * M) * ‖W‖ / J := by
  obtain ⟨⟨v, hv, hvw⟩, hVs, hVP⟩ := hV
  exact norm_relative_expConj_le hv hVs hVP (fun X x y hxy ↦ hloc X _ (hv.mem X) x y hxy) hh hJ hI
    le_rfl hvw hr hF (fun X hX ↦ hFX X _ (hv.mem X) hX) W hd

/-- **The matrix elements of the second order** between two states of the band. -/
theorem inner_second_order_eq (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hn₀ : Fintype.card 𝔼 < n₀) {p : 𝔼 → κ} (hp : ∀ b, h b p = 0)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) {ε₀ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, ∑ b, h b x = ε₀ ∨ δ ≤ |∑ b, h b x - ε₀|) {φ ψ : ConfigL2 𝔼 κ}
    (hφ : ∀ x, φ x ≠ 0 → ∑ b, h b x = ε₀) (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε₀) :
    ⟪φ, (bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, normalPart h I p X (V X)) *
          bandCut (fun x ↦ ∑ b, h b x) ε₀ +
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, secondPart h I hJ hh p
          (fun X ↦ normalPart h I p X (V X)) (fun X ↦ creatorPart h I X (V X)) X) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀ -
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, normalPart h I p X (V X)) *
          bandInverse (fun x ↦ ∑ b, h b x) ε₀ δ hδ hd * (∑ X, normalPart h I p X (V X)) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀) ψ⟫_ℂ =
      secondForm (fun x ↦ ∑ b, h b x) ε₀ (∑ X, V X) p φ ψ := by
  have hd0 : ∀ x, ∑ b, h b x = 0 ∨ J ≤ |∑ b, h b x - 0| := fun x ↦ by
    rw [sub_zero]
    by_cases h1 : ∀ b, h b x = 0
    · exact .inl (Finset.sum_eq_zero fun b _ ↦ h1 b)
    · obtain ⟨b, hb⟩ := not_forall.1 h1
      have h2 : ∀ b, 0 ≤ h b x := fun b ↦ by
        rcases hh b x with h0 | h0
        exacts [h0.ge, hJ.le.trans h0]
      exact .inr ((((hh b x).resolve_left hb).trans (Finset.single_le_sum
        (f := fun b ↦ h b x) (fun b _ ↦ h2 b) (Finset.mem_univ b))).trans (le_abs_self _))
  have hcut : ∀ {χ : ConfigL2 𝔼 κ}, (∀ x, χ x ≠ 0 → ∑ b, h b x = ε₀) →
      bandCut (fun x ↦ ∑ b, h b x) ε₀ χ = χ := fun {χ} hχ ↦ lp.ext (funext fun x ↦ by
    rw [bandCut_apply]
    split_ifs with h1
    · rfl
    · by_contra h2
      exact h1 (hχ x (Ne.symm h2)))
  have hφQ : ∀ χ, ⟪φ, bandCut (fun x ↦ ∑ b, h b x) ε₀ χ⟫_ℂ = ⟪φ, χ⟫_ℂ := fun χ ↦ by
    have h1 : IsSelfAdjoint (bandCut (fun x ↦ ∑ b, h b x) ε₀) := isSelfAdjoint_bandCut
    rw [← h1.star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, hcut hφ]
  have hNs : IsSelfAdjoint (∑ X, normalPart h I p X (V X)) :=
    isSelfAdjoint_sum _ fun X _ ↦ (h𝒞.normalPart_family hJ hp hn₀ hV hVs).2.1 X
  set N := ∑ X, normalPart h I p X (V X) with hN
  set G := bandInverse (fun x ↦ ∑ b, h b x) ε₀ δ hδ hd with hG
  set Q := bandCut (fun x ↦ ∑ b, h b x) ε₀ with hQ
  set N₁ := ∑ X, secondPart h I hJ hh p (fun X ↦ normalPart h I p X (V X))
    (fun X ↦ creatorPart h I X (V X)) X with hN₁
  have h1 := inner_sum_normalPart h𝒞 hJ hh hV.mem p hφ hψ
  have h2 := inner_secondPart_sub h𝒞 hJ hh hn₀ hp hI hV hVs (R := G)
    (R₀ := bandInverse (fun x ↦ ∑ b, h b x) 0 J hJ hd0) (fun ψ x ↦ rfl) (fun ψ x ↦ by
      rw [bandInverse_apply, sub_zero]) hφ hψ
  change ⟪φ, Q (N (Q ψ)) + Q (N₁ (Q ψ)) - Q (N (G (N (Q ψ))))⟫_ℂ = _
  have h3 : ⟪φ, N (G (N ψ))⟫_ℂ = ⟪N φ, G (N ψ)⟫_ℂ := by
    conv_lhs => rw [← hNs.star_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hNs.star_eq]
  rw [inner_sub_right, inner_add_right, hφQ, hφQ, hφQ, hcut hψ, h3, h1, add_sub_assoc, h2,
    inner_bandInverse, inner_bandInverse]
  rfl

theorem norm_expConj_sub_le {X : Type*} {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    {A A' A'' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {r r' : ℝ} (h : ‖expConj F M hF (A - A')‖ ≤ r)
    (h' : ‖expConj F M hF (A' - A'')‖ ≤ r') : ‖expConj F M hF (A - A'')‖ ≤ r + r' := by
  rw [← sub_add_sub_cancel A A' A'', map_add]
  exact (norm_add_le _ _).trans (add_le_add h h')

/-- **The Hamiltonian of the band to the second order.** The transformed interaction is
`∑_X (N₀_X + N₁_X + Y_X) + W`, with families that vanish on the patterns. If `k₁` is the second
order `Q K Q - Q K G K Q` of this interaction `K` up to `r`, then it is `Q N₀ Q + Q N₁ Q - Q N₀ G N₀
Q` up to an error of the third order. Both statements are on the conjugates with `e^F`. -/
theorem norm_expConj_sub_second_le {N₀ N₁ Y V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {W k₁ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c r r₀ r₁ r₂ r₃ s ε₀ δ : ℝ} (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hloc : ∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0)
    (h₀ : HasNormalSize h I J 𝒞 c N₀ r₀) (h₁ : HasNormalSize h I J 𝒞 c N₁ r₁)
    (h₂ : HasNormalSize h I J 𝒞 c Y r₂) (hV' : ∀ X, V' X = N₀ X + N₁ X + Y X) (hr₀ : 0 ≤ r₀)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {F : (𝔼 → κ) → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (hFX : ∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |F x - F y| ≤ c * X.card) (hd0 : ∀ x, 0 ≤ ∑ b, h b x)
    (hW : Real.exp (2 * M) * ‖W‖ / J ≤ r₃) (hs₀ : r₀ ≤ s) (hs₁ : r₁ + (r₂ + r₃) ≤ s)
    (hε : 0 ≤ ε₀) (hδ : 0 < δ) (hd : ∀ x, ∑ b, h b x = ε₀ ∨ δ ≤ |∑ b, h b x - ε₀|)
    (hk : ‖expConj F M hF (k₁ - (bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, V' X + W) *
        bandCut (fun x ↦ ∑ b, h b x) ε₀ - bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, V' X + W) *
          bandInverse (fun x ↦ ∑ b, h b x) ε₀ δ hδ hd * (∑ X, V' X + W) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀))‖ ≤ r) :
    ‖expConj F M hF (k₁ - (bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, N₀ X) *
          bandCut (fun x ↦ ∑ b, h b x) ε₀ + bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, N₁ X) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀ -
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, N₀ X) *
          bandInverse (fun x ↦ ∑ b, h b x) ε₀ δ hδ hd * (∑ X, N₀ X) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀))‖ ≤
      r + (ε₀ + J) * (r₂ + r₃ + 3 * ((1 + (ε₀ + J) / δ) * (s * (r₁ + (r₂ + r₃))))) := by
  have hK : ∑ X, V' X + W = ∑ X, N₀ X + (∑ X, N₁ X + (∑ X, Y X + W)) := by
    simp only [hV', Finset.sum_add_distrib]
    abel
  have e₀ := h₀.norm_expConj_le hr₀ hJ hh hI hloc hF hFX 0 hd0
  have e₁ := h₁.norm_expConj_le hr₁ hJ hh hI hloc hF hFX 0 hd0
  have e₂ := (h₂.norm_expConj_le hr₂ hJ hh hI hloc hF hFX W hd0).trans (add_le_add le_rfl hW)
  rw [norm_zero, mul_zero, zero_div, add_zero, add_zero] at e₀ e₁
  rw [hK] at hk
  exact norm_expConj_sub_le hF hk
    (norm_second_order_sub_le hJ hd0 hε hδ hd hF (e₀.trans hs₀) e₁ e₂ hs₁)

theorem norm_inner_sub_le_of_expConj {X : Type*} {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    {A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {r : ℝ}
    (h : ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) (A - A')‖ ≤ r) {φ ψ : ℓ²(X, ℂ)} {w w' : ℝ}
    (hφ : ∀ x, φ x ≠ 0 → F x = w) (hψ : ∀ x, ψ x ≠ 0 → F x = w') {z : ℂ} (hz : ⟪φ, A' ψ⟫_ℂ = z) :
    ‖⟪φ, A ψ⟫_ℂ - z‖ ≤ Real.exp (w - w') * r * ‖φ‖ * ‖ψ‖ := by
  rw [← hz, ← inner_sub_right]
  refine (norm_inner_le_of_expConj hF (A - A') hφ hψ).trans ?_
  gcongr

/-- **The matrix elements of the Hamiltonian of a band to the second order.** With a weight `F` that
has the value `w` on the support of `φ` and `w'` on that of `ψ`, the error is smaller by the factor
`e^{w - w'}`. -/
theorem norm_inner_sub_secondForm_le (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hn₀ : Fintype.card 𝔼 < n₀) {p : 𝔼 → κ} (hp : ∀ b, h b p = 0)
    (hV : IsBoundedFamily h I J 𝒞 V v) (hVs : ∀ X, IsSelfAdjoint (V X)) {ε₀ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, ∑ b, h b x = ε₀ ∨ δ ≤ |∑ b, h b x - ε₀|)
    {F : (𝔼 → κ) → ℝ} {M w w' r : ℝ}
    (hF : ∀ x, |F x| ≤ M) {k₁ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hk : ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) (k₁ -
      (bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, normalPart h I p X (V X)) *
          bandCut (fun x ↦ ∑ b, h b x) ε₀ +
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, secondPart h I hJ hh p
          (fun X ↦ normalPart h I p X (V X)) (fun X ↦ creatorPart h I X (V X)) X) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀ -
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * (∑ X, normalPart h I p X (V X)) *
          bandInverse (fun x ↦ ∑ b, h b x) ε₀ δ hδ hd * (∑ X, normalPart h I p X (V X)) *
            bandCut (fun x ↦ ∑ b, h b x) ε₀))‖ ≤ r) {φ ψ : ConfigL2 𝔼 κ}
    (hφ : ∀ x, φ x ≠ 0 → ∑ b, h b x = ε₀) (hψ : ∀ x, ψ x ≠ 0 → ∑ b, h b x = ε₀)
    (hφF : ∀ x, φ x ≠ 0 → F x = w) (hψF : ∀ x, ψ x ≠ 0 → F x = w') :
    ‖⟪φ, k₁ ψ⟫_ℂ - secondForm (fun x ↦ ∑ b, h b x) ε₀ (∑ X, V X) p φ ψ‖ ≤
      Real.exp (w - w') * r * ‖φ‖ * ‖ψ‖ := by
  exact norm_inner_sub_le_of_expConj hF hk hφF hψF
    (inner_second_order_eq h𝒞 hJ hh hI hn₀ hp hV hVs hδ hd hφ hψ)

end PatternGap

end LGT

end
