/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.InfiniteSites
import LGTLean.Reduction.ProductVacuum.RelativeGap

/-!
# The energy of a charge above a product vacuum with several scales

Let `H = Σ_e ε_e + Σ_i A_i` act on the finite combinations of configurations of finitely many sites,
each with any number of states. The energy `ε_e` vanishes on the vacuum state of the site `e` and is
at least `g_e ≥ Δ > 0` on the others; the gaps `g_e` may be of very different sizes. The terms are
local on at most `k` sites, at most `d` of them act at a site, their operator norms are at most `v`,
and

`e (2^{k/2} v / Δ) d (3 k + 4) ≤ 1`.

Let `q` be a charge that is additive over disjoint excitations and preserved by the terms, and let
`P` be a set of charges without the charge zero, such that every configuration with a charge in `P`
has the energy `Σ_{x_e ≠ o_e} g_e ≥ m`. Then

`⟨x, H x⟩ ≥ (E₀ + (1 - 4 e (2^{k/2} v / Δ) d) m) ‖x‖²`

for all `x` in the span of these configurations, where `E₀` is the lowest energy
(`LGT.ProductVacuum.IsRelativePerturbationOn.add_mul_le_re_basisInner`). The constants do not depend
on the number of sites, of their states or of the terms, nor on the largest gap. So one estimate
covers charges that are carried by many light excitations and those carried by a few heavy ones.

*Proof.* As in `LGTLean/Reduction/ProductVacuum/InfiniteSites.lean`: a vector involves finitely many
states of every site, and on these the theorem on several scales
(`LGT.ProductVacuum.IsRelativelyWeak.exists_isDressedVacuum`) applies. The lowest eigenvalue of the
finite matrix is a trial energy, so at least `E₀`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis (Config X) ℂ M} {o : Config X}
  {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {A : ι → Module.End ℂ M} {g : E → ℝ} {Δ v : ℝ} {k d : ℕ}

variable (b σ ε S A g Δ v k d) in
/-- **A perturbation of a product vacuum with gaps `g_e` of different sizes**, by operators on a
space with a basis of configurations: the terms are small compared with the least gap `Δ`. -/
structure IsRelativePerturbationOn : Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states of the site `e` have energy at least `g e`. -/
  le_energy : ∀ e a, a ≠ o e → g e ≤ ε e a
  /-- The least gap is positive. -/
  gap_pos : 0 < Δ
  /-- The gap of every site is at least `Δ`. -/
  le_gap : ∀ e, Δ ≤ g e
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ d
  /-- The bound of the norms is not negative. -/
  nonneg : 0 ≤ v
  /-- The terms are weak. -/
  weak : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) ≤ 1
  /-- The terms are local. -/
  mem_localAlgebra : ∀ i, A i ∈ localAlgebra b σ (S i)
  /-- The terms have norm at most `v`. -/
  bounded : ∀ i, IsL2Bounded b (A i) v
  /-- The sum of the terms is symmetric. -/
  isAdjoint : IsAdjoint b (∑ i, A i) (∑ i, A i)

namespace IsRelativePerturbationOn

variable (h : IsRelativePerturbationOn b σ ε S A g Δ v k d)

include h

/-- For the gap `Δ` alone the perturbation is weak. -/
theorem isWeakPerturbationOn : IsWeakPerturbationOn b σ ε S A Δ v k d where
  energy_vacuum := h.energy_vacuum
  le_energy e a ha := (h.le_gap e).trans (h.le_energy e a ha)
  gap_pos := h.gap_pos
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := mul_nonneg (by positivity) h.nonneg
  weak := by
    have h1 := h.weak
    have h0 := h.gap_pos
    have h2 : 0 ≤ Real.exp 1 * (√2 ^ k * v) * d := by have := h.nonneg; positivity
    have h3 : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) =
        Real.exp 1 * (√2 ^ k * v) * d * (3 * k + 4) / Δ := by ring
    rw [h3, div_le_one h0] at h1
    nlinarith [mul_nonneg h2 (Nat.cast_nonneg (α := ℝ) k)]
  mem_localAlgebra := h.mem_localAlgebra
  bounded := h.bounded
  isAdjoint := h.isAdjoint

/-- The matrices of the terms on finitely many states of every site are small compared with the
energy on their support. -/
theorem isRelativelyWeak_siteMatrix (s : ∀ e, Finset (X e)) {o' : Config fun e ↦ s e}
    (ho : incl s o' = o) :
    IsRelativelyWeak (σ.restrict s ho) 2 (fun e (a : s e) ↦ ε e a) S
      (fun i ↦ siteMatrix b s (A i)) g Δ (√2 ^ k * v / Δ) k d where
  energy_vacuum e := by
    have h1 := h.energy_vacuum e
    rwa [← ho] at h1
  le_energy e a ha := h.le_energy e a fun h' ↦ ha (Subtype.ext (by rw [h', ← ho]; rfl))
  gap_pos := h.gap_pos
  le_gap := h.le_gap
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := by have := h.nonneg; have := h.gap_pos; positivity
  weak := h.weak
  isLocal i := isLocal_siteMatrix ho (h.mem_localAlgebra i)
  term_le i f := by
    have hΔ := h.gap_pos
    have h1 : ‖siteMatrix b s (A i)‖ ≤ v := norm_siteMatrix_le s h.nonneg fun m ↦ by
      rw [re_basisInner_self, re_basisInner_self, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.bounded i m) 2
    have h2 := blockNorm_two_mulVec_le o' (isLocal_siteMatrix ho (h.mem_localAlgebra i)).excited_iff
      (h.card_support_le i) h1 f
    have h3 : Δ * blockNorm 2 o' f ≤
        blockNorm 2 o' (weigh o' (fun I ↦ Δ + ∑ e ∈ S i ∩ I, g e) f) := by
      have h4 := blockNorm_weigh_mono (p := 2) o' (w := fun _ ↦ Δ)
        (w' := fun I ↦ Δ + ∑ e ∈ S i ∩ I, g e) (fun _ ↦ hΔ.le) (fun I ↦
          le_add_of_nonneg_right (Finset.sum_nonneg fun e _ ↦ hΔ.le.trans (h.le_gap e))) f
      have h5 := blockNorm_weigh_mul (p := 2) o' (w := fun _ ↦ 1) hΔ.le f
      have h6 : weigh o' (fun _ ↦ 1) f = f := by
        funext x
        simp [weigh]
      simp only [mul_one] at h5
      rwa [h5, h6] at h4
    refine h2.trans ?_
    have hc : 0 ≤ √2 ^ k * v / Δ := by have := h.nonneg; positivity
    calc √2 ^ k * v * blockNorm 2 o' f = √2 ^ k * v / Δ * (Δ * blockNorm 2 o' f) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc

/-- **The energy of a charge above a product vacuum with several scales**: see the module docstring.
`P` is the set of the charges. -/
theorem add_mul_le_re_basisInner {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x)
    (hA : ∀ i x y, b.repr (A i (b y)) x ≠ 0 → q x = q y) {P : Set Q} (hP0 : (0 : Q) ∉ P) {m : ℝ}
    (hm : ∀ x, q x ∈ P → m ≤ ∑ e with x e ≠ o e, g e) {x : M}
    (hx : ∀ y, b.repr x y ≠ 0 → q y ∈ P) :
    (minMaxValueOn b (energyEnd b ε + ∑ i, A i) ⊤ 0 +
      (1 - 4 * Real.exp 1 * (√2 ^ k * v / Δ) * d) * m) * (basisInner b x x).re ≤
        (basisInner b x ((energyEnd b ε + ∑ i, A i) x)).re := by
  classical
  set H := energyEnd b ε + ∑ i, A i with hH
  by_cases hx0 : x = 0
  · simp [hx0]
  have hW' := h.isWeakPerturbationOn
  -- The states of the sites that occur in the vector.
  obtain ⟨s, o', ho, hrange⟩ : ∃ (s : ∀ e, Finset (X e)) (o' : Config fun e ↦ s e),
      incl s o' = o ∧ x ∈ LinearMap.range (siteEmb b s) := by
    refine ⟨fun e ↦ insert (o e) ((b.repr x).support.image (· e)),
      fun e ↦ ⟨o e, Finset.mem_insert_self _ _⟩, rfl, ?_⟩
    have h1 : x = ∑ y ∈ (b.repr x).support, b.repr x y • b y := by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
      rfl
    rw [h1]
    refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ ?_
    exact ⟨Pi.single (fun e ↦ ⟨y e, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (h1 ▸ hy))⟩) 1, siteEmb_single _ _⟩
  obtain ⟨f, rfl⟩ := hrange
  let ε' : ∀ e, s e → ℝ := fun e a ↦ ε e a
  have hf0 : f ≠ 0 := fun h0 ↦ hx0 (by rw [h0, map_zero])
  -- The matrix of the Hamiltonian on them.
  have hmat : siteMatrix b s H = Matrix.diagonal (fun x ↦ (energy ε' x : ℂ)) +
      ∑ i, siteMatrix b s (A i) := by
    ext z y
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [siteMatrix, Matrix.of_apply, hH, LinearMap.add_apply, LinearMap.sum_apply, map_add,
      map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, energyEnd_basis, map_smul, b.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, (incl_injective s).eq_iff]
    congr 1
    rw [Matrix.diagonal_apply]
    by_cases hzy : z = y
    · subst hzy
      simp [energy, ε', incl]
    · simp [hzy, Ne.symm hzy]
  obtain ⟨E₀, ψ, hψ⟩ := (h.isRelativelyWeak_siteMatrix s ho).exists_isDressedVacuum
    (q := fun x ↦ q (incl s x))
    { join_eq := fun x y hxy ↦ by rw [incl_join ho, hq _ _ ((apart_incl ho x y).2 hxy)]
      eq_of_ne_zero := fun i x y hxy ↦ hA i _ _ hxy
      isCentral := fun x hx y hxy ↦ hσ _ hx _ ((apart_incl ho x y).2 hxy) }
  rw [← hmat] at hψ
  -- The matrix is Hermitian.
  have hHsymm : IsAdjoint b H H := by
    refine IsAdjoint.add (isAdjoint_iff.2 fun y z ↦ ?_) h.isAdjoint
    rw [energyEnd_basis, energyEnd_basis, map_smul, map_smul, b.repr_self, b.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hzy : y = z
    · subst hzy
      simp
    · simp [hzy, Ne.symm hzy]
  have hform : ∀ f f', basisInner b (siteEmb b s f) (H (siteEmb b s f')) =
      basisInner (Pi.basisFun ℂ (Config fun e ↦ s e)) f ((siteMatrix b s H).mulVecLin f') :=
    fun f f' ↦ by rw [basisInner_siteEmb, Matrix.mulVecLin_apply, siteMatrix_mulVec]
  have hsymm : IsAdjoint (Pi.basisFun ℂ (Config fun e ↦ s e)) (siteMatrix b s H).mulVecLin
      (siteMatrix b s H).mulVecLin := fun f f' ↦ by
    rw [← hform, ← star_basisInner, ← hform, star_basisInner, hHsymm]
  -- The matrix preserves the charge.
  have hcharge : ∀ z y, siteMatrix b s H z y ≠ 0 → q (incl s z) = q (incl s y) := by
    intro z y hzy
    rw [hmat, Matrix.add_apply, Matrix.sum_apply] at hzy
    by_contra hne
    have h1 : z ≠ y := fun h' ↦ hne (by rw [h'])
    rw [Matrix.diagonal_apply_ne _ h1, zero_add] at hzy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzy
    exact hne (hA i _ _ hi)
  -- The lowest eigenvector with charges in `P`.
  let L : Submodule ℂ (Config (fun e ↦ s e) → ℂ) :=
    { carrier := {φ | ∀ y, φ y ≠ 0 → q (incl s y) ∈ P}
      add_mem' := fun {φ φ'} h1 h2 y hy ↦ by
        by_cases h3 : φ y = 0
        · exact h2 y fun h4 ↦ hy (by rw [Pi.add_apply, h3, h4, add_zero])
        · exact h1 y h3
      zero_mem' := fun y hy ↦ absurd rfl hy
      smul_mem' := fun c φ h1 y hy ↦ h1 y (right_ne_zero_of_mul hy) }
  have hfL : f ∈ L := fun y hy ↦ hx _ (by
    rwa [← siteCoord_apply, siteCoord_siteEmb])
  have hN : 0 < (basisInner b (siteEmb b s f) (siteEmb b s f)).re := re_basisInner_self_pos hx0
  set e := (basisInner b (siteEmb b s f) (H (siteEmb b s f))).re /
    (basisInner b (siteEmb b s f) (siteEmb b s f)).re with he
  have he' : e ∈ minMaxBoundsOn (Pi.basisFun ℂ (Config fun e ↦ s e))
      (siteMatrix b s H).mulVecLin L 0 := by
    refine mem_minMaxBoundsOn_zero_of_le hfL hf0 (le_of_eq ?_)
    have h1 : basisInner (Pi.basisFun ℂ (Config fun e ↦ s e)) f f =
        basisInner b (siteEmb b s f) (siteEmb b s f) := by
      rw [basisInner_siteEmb, siteCoord_siteEmb]
    rw [← hform, h1, he, div_mul_cancel₀ _ hN.ne']
  obtain ⟨φ, hφ, hφe⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hsymm
    (fun φ hφ y hy ↦ by
      rw [Matrix.mulVecLin_apply] at hy
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      rw [hcharge y z (left_ne_zero_of_mul hz)]
      exact hφ z (right_ne_zero_of_mul hz)) he'
  obtain ⟨hφL, μ, hμ, hμe⟩ := hφe 0
  rw [Matrix.mulVecLin_apply] at hμ
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 (hφ.ne_zero 0)
  -- Its component of one charge.
  set c := q (incl s y₀) with hc
  have hcP : c ∈ P := hφL y₀ hy₀
  have hqo : q o = 0 := by
    have h1 := hq o o fun e ↦ Or.inl rfl
    have h2 : join o o o = o := by
      funext e
      simp [join]
    rwa [h2, left_eq_add] at h1
  have hc0 : c ≠ 0 := fun h0 ↦ hP0 (h0 ▸ hcP)
  set φ' : Config (fun e ↦ s e) → ℂ := fun y ↦ if q (incl s y) = c then φ 0 y else 0 with hφ'
  have hφ'0 : φ' ≠ 0 := fun h0 ↦ hy₀ (by
    have h1 := congrFun h0 y₀
    exact (ite_eq_left hc.symm).symm.trans h1)
  have hφ'μ : siteMatrix b s H *ᵥ φ' = (μ : ℂ) • φ' := by
    funext z
    rw [Pi.smul_apply]
    by_cases hz : q (incl s z) = c
    · have h1 := congrFun hμ z
      rw [hφ']
      dsimp only
      rw [ite_eq_left hz]
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      beta_reduce
      by_cases h2 : siteMatrix b s H z y = 0
      · rw [h2, zero_mul, zero_mul]
      · rw [ite_eq_left ((hcharge z y h2).symm.trans hz)]
    · rw [hφ']
      dsimp only
      rw [ite_eq_right hz, smul_zero]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      beta_reduce
      by_cases h2 : siteMatrix b s H z y = 0
      · rw [h2, zero_mul]
      · rw [ite_eq_right fun h3 ↦ hz ((hcharge z y h2).trans h3), mul_zero]
  have hne : (μ : ℂ) ≠ E₀ := fun h0 ↦ hφ'0 (by
    have h1 := hψ.eq_smul φ' (by rw [← h0]; exact hφ'μ)
    have h2 : φ' o' = 0 := by
      rw [hφ']
      exact ite_eq_right (by rw [ho, hqo]; exact hc0.symm)
    rw [h1, h2, zero_smul])
  have hgap := hψ.energy_gap c m (fun y hy _ ↦ by
    refine (hm (incl s y) (hy ▸ hcP)).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl))
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_excited]
    have h2 : o e = o' e := (congrFun ho e).symm
    rw [h2]
    exact not_congr ⟨fun h1 ↦ Subtype.ext h1, fun h1 ↦ congrArg Subtype.val h1⟩)
    μ φ' hφ'0 hφ'μ (fun y hy ↦ ite_eq_right hy) hne
  rw [Complex.ofReal_re] at hgap
  -- The lowest eigenvalue of the matrix is a trial energy.
  have hψ0 : ψ ≠ 0 := fun h0 ↦ by
    have := hψ.apply_vacuum
    rw [h0] at this
    simp at this
  have hle : minMaxValueOn b H ⊤ 0 ≤ E₀.re := by
    refine csInf_le ⟨_, fun e he ↦ le_of_mem_minMaxBoundsOn
      (fun x _ ↦ hW'.neg_le_re_basisInner x) he⟩ (mem_minMaxBoundsOn_zero_of_le
        (Submodule.mem_top (x := siteEmb b s ψ))
        ((map_ne_zero_iff _ (siteEmb_injective s)).2 hψ0) (le_of_eq ?_))
    have h1 : basisInner b (siteEmb b s ψ) (siteEmb b s ψ) =
        ((basisInner b (siteEmb b s ψ) (siteEmb b s ψ)).re : ℂ) :=
      (Complex.conj_eq_iff_re.1 (star_basisInner _ _)).symm
    have h2 : basisInner b (siteEmb b s ψ) (H (siteEmb b s ψ)) =
        E₀ * basisInner b (siteEmb b s ψ) (siteEmb b s ψ) := by
      rw [hform, Matrix.mulVecLin_apply, hψ.mulVec_eq, map_smul, smul_eq_mul, basisInner_siteEmb,
        siteCoord_siteEmb]
    rw [h2, h1, Complex.re_mul_ofReal, Complex.ofReal_re]
  rw [← le_div_iff₀ hN, ← he]
  linarith

end IsRelativePerturbationOn

end ProductVacuum

end LGT

end
