/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.NearProductState
import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.AmplificationProofSteps

/-!
# The last step of the amplification without the dimension of the sites

In the amplification step of the area law for spins a unitary on the sites near `X`, with two copies
of `X` as ancillas, takes a vector `φ` that contains `Ω` with `X` moved to a copy to a vector `η`,
in which the copy is not correlated with the lattice. In TNLean
(`TNLean.PEPS.AreaLaw.mutualInformation_le_of_ancilla_unitary`) the conclusion is a bound of the
mutual information of `Ω` that contains the number `q` of states of a site. Here the conclusion is
that **the state of `Ω` on `X ∪ J` is close to a product state**, with an error that does not
contain `q` (`LGT.AreaLawInterface.isNearProduct_of_ancilla_unitary`). The proof is that of TNLean
for states in place of entropies.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, proof of
  Proposition 10.2, as formalized in TNLean. The manuscript was not consulted for this file.
-/

open Matrix QuantumCircuit ManyBody TNLean.PEPS.AreaLaw
open scoped Kronecker ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {q : ℕ}

/-- The vector with `X` moved to a copy is `Ω ⊗ g` up to a permutation of the sites. -/
theorem ancillaCopy_eq_relabelVector {X Y : Finset ↥Λ} (hXY : Disjoint X Y)
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (a b : RegionalConfiguration q X → ℂ) :
    WithLp.toLp 2 ((fun c : (↥Λ → Fin q) × (RegionalConfiguration q X ×
      RegionalConfiguration q X) => a c.2.1 * b (restoringSplit q X Y hXY c.1).1.1 *
        Ω ((restoringSplit q X Y hXY).symm ((c.2.2, (restoringSplit q X Y hXY c.1).1.2),
          (restoringSplit q X Y hXY c.1).2))) ∘ ancillaSplit q X) =
      relabelVector (ancillaSwap X).symm (fun _ ↦ Equiv.refl (Fin q))
        (sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) Ω
          (WithLp.toLp 2 fun d => a (d ∘ Sum.inl) * b (d ∘ Sum.inr))) := by
  have hσ : ∀ x, (ancillaSwap X).symm x = ancillaSwapFun X x := fun x => rfl
  rw [relabelVector]
  congr 1
  funext c
  have h0 : (siteConfigurationEquiv (ancillaSwap X).symm
      fun _ ↦ Equiv.refl (Fin q)).symm c = c ∘ (ancillaSwap X).symm :=
    funext fun v ↦ siteConfigurationEquiv_symm_apply _ _ c v
  simp only [h0, Function.comp_apply, ancillaSplit_apply, restoringSplit_symm_replace,
    sumSitesProduct, PiLp.toLp_apply]
  have h1 : (fun v => c ((ancillaSwap X).symm (Sum.inl v))) =
      fun v => if hv : v ∈ X then c (Sum.inr (Sum.inr ⟨v, hv⟩)) else c (Sum.inl v) := by
    funext v
    simp only [hσ, ancillaSwapFun]
    split_ifs <;> rfl
  have h2 : (fun b => c ((ancillaSwap X).symm (Sum.inr b))) ∘ Sum.inl =
      c ∘ Sum.inr ∘ Sum.inl := rfl
  have h3 : (fun b => c ((ancillaSwap X).symm (Sum.inr b))) ∘ Sum.inr =
      fun x : ↥X => c (Sum.inl x.val) := rfl
  rw [h1, h2, h3]
  have h4 : (restoringSplit q X Y hXY (c ∘ Sum.inl)).1.1 = fun x : ↥X => c (Sum.inl x.val) :=
    rfl
  rw [h4]
  ring

/-- The copy `e'` of the target, as a set of ancillary sites. -/
def copySites (X : Finset ↥Λ) : Finset (↥X ⊕ ↥X) := (∅ : Finset ↥X).disjSum Finset.univ

theorem mem_target_iff_swap (X : Finset ↥Λ) (v : AncillaSites Λ X) :
    v ∈ X.disjSum (∅ : Finset (↥X ⊕ ↥X)) ↔
      (ancillaSwap X).symm v ∈ (∅ : Finset ↥Λ).disjSum (copySites X) := by
  change _ ↔ ancillaSwapFun X v ∈ _
  rcases v with v | x | x
  · by_cases hv : v ∈ X
    · rw [ancillaSwapFun, dite_eq_left hv]
      simp only [Finset.inl_mem_disjSum, hv, copySites, Finset.inr_mem_disjSum, Finset.mem_univ]
    · simp [ancillaSwapFun, hv]
  · simp [ancillaSwapFun, copySites]
  · simp [ancillaSwapFun]

theorem mem_physical_iff_swap {X J : Finset ↥Λ} (hJ : Disjoint J X) (v : AncillaSites Λ X) :
    v ∈ J.disjSum (∅ : Finset (↥X ⊕ ↥X)) ↔
      (ancillaSwap X).symm v ∈ J.disjSum (∅ : Finset (↥X ⊕ ↥X)) := by
  change _ ↔ ancillaSwapFun X v ∈ _
  rcases v with v | x | x
  · by_cases hv : v ∈ X
    · have hvJ : v ∉ J := fun h ↦ Finset.disjoint_left.1 hJ h hv
      simp [ancillaSwapFun, hv, hvJ]
    · simp [ancillaSwapFun, hv]
  · simp [ancillaSwapFun]
  · have hvJ : x.val ∉ J := fun h ↦ Finset.disjoint_left.1 hJ h x.property
    simp [ancillaSwapFun, hvJ]

theorem mem_union_iff_swap {X J : Finset ↥Λ} (hJ : Disjoint J X) (v : AncillaSites Λ X) :
    v ∈ (X ∪ J).disjSum (∅ : Finset (↥X ⊕ ↥X)) ↔
      (ancillaSwap X).symm v ∈ J.disjSum (copySites X) := by
  have e1 : v ∈ (X ∪ J).disjSum (∅ : Finset (↥X ⊕ ↥X)) ↔
      v ∈ X.disjSum (∅ : Finset (↥X ⊕ ↥X)) ∨ v ∈ J.disjSum (∅ : Finset (↥X ⊕ ↥X)) := by
    rcases v with v | v <;> simp
  have e2 : ∀ w : AncillaSites Λ X, w ∈ J.disjSum (copySites X) ↔
      w ∈ (∅ : Finset ↥Λ).disjSum (copySites X) ∨ w ∈ J.disjSum (∅ : Finset (↥X ⊕ ↥X)) := by
    rintro (w | w) <;> simp
  rw [e1, e2, mem_target_iff_swap, mem_physical_iff_swap hJ]

/-- From the vector with `X` moved to a copy back to `Ω`. -/
theorem isNearProduct_of_ancillaCopy {X Y J : Finset ↥Λ} (hXY : Disjoint X Y)
    (hJ : Disjoint J X) {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} {a b : RegionalConfiguration q X → ℂ}
    (ha : ‖WithLp.toLp 2 a‖ = 1) (hb : ‖WithLp.toLp 2 b‖ = 1) {δ : ℝ}
    (h : IsNearProduct (β := fun _ : AncillaSites Λ X => Fin q)
      (WithLp.toLp 2 ((fun c : (↥Λ → Fin q) × (RegionalConfiguration q X ×
        RegionalConfiguration q X) => a c.2.1 * b (restoringSplit q X Y hXY c.1).1.1 *
          Ω ((restoringSplit q X Y hXY).symm ((c.2.2, (restoringSplit q X Y hXY c.1).1.2),
            (restoringSplit q X Y hXY c.1).2))) ∘ ancillaSplit q X))
      (J.disjSum (copySites X)) ((∅ : Finset ↥Λ).disjSum (copySites X)) (J.disjSum ∅) δ) :
    IsNearProduct (β := fun _ ↦ Fin q) Ω (X ∪ J) X J δ := by
  have hg : ‖(WithLp.toLp 2 fun d : ↥X ⊕ ↥X → Fin q => a (d ∘ Sum.inl) * b (d ∘ Sum.inr) :
      EuclideanSpace ℂ (↥X ⊕ ↥X → Fin q))‖ = 1 := by
    have h1 := EuclideanSpace.norm_vecKron (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    rw [ha, hb, mul_one] at h1
    rw [← h1]
    exact EuclideanSpace.norm_toLp_comp_equiv (Equiv.sumArrowEquivProdArrow ↥X ↥X (Fin q))
      (fun p : RegionalConfiguration q X × RegionalConfiguration q X => a p.1 * b p.2)
  rw [ancillaCopy_eq_relabelVector] at h
  have h2 := IsNearProduct.of_relabel (X := fun _ : AncillaSites Λ X => Fin q)
    (X' := fun _ : AncillaSites Λ X => Fin q) (ancillaSwap X).symm (fun _ ↦ Equiv.refl (Fin q))
    (mem_union_iff_swap hJ) (mem_target_iff_swap X) (mem_physical_iff_swap hJ) h
  exact IsNearProduct.of_sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) hg h2

/-- The state of a restored vector `Ω ⊗ χ` on the copy and a set of sites of the lattice is a
product. -/
theorem regionState_ancillaProduct {X : Finset ↥Λ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)}
    (hΩ : ‖Ω‖ = 1) {χ : RegionalConfiguration q X × RegionalConfiguration q X → ℂ}
    (hχ : ‖WithLp.toLp 2 χ‖ = 1) (J : Finset ↥Λ) (T : Finset (↥X ⊕ ↥X)) :
    ∃ (hX : (∅ : Finset ↥Λ).disjSum T ⊆ J.disjSum T)
      (hJ : J.disjSum (∅ : Finset (↥X ⊕ ↥X)) ⊆ J.disjSum T),
      regionState (X := fun _ : AncillaSites Λ X => Fin q)
          (WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X)) (J.disjSum T) =
        productMatrix (β := fun _ : AncillaSites Λ X => Fin q) hX hJ
          (regionState (WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X))
            ((∅ : Finset ↥Λ).disjSum T))
          (regionState (WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X))
            (J.disjSum ∅)) := by
  set g : EuclideanSpace ℂ (↥X ⊕ ↥X → Fin q) :=
    WithLp.toLp 2 fun d => χ (d ∘ Sum.inl, d ∘ Sum.inr)
  have hg : ‖g‖ = 1 := by
    rw [← hχ]
    exact EuclideanSpace.norm_toLp_comp_equiv (Equiv.sumArrowEquivProdArrow _ _ _) χ
  have hvec : WithLp.toLp 2 ((fun c => Ω c.1 * χ c.2) ∘ ancillaSplit q X) =
      sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) Ω g := rfl
  rw [hvec]
  exact isNearProduct_sumSitesProduct (X := fun _ : AncillaSites Λ X => Fin q) hΩ hg J T

/-- **The state of `Ω` on `X ∪ J` is close to a product state**, if a unitary on `N ⊔ s'`, with
`X ⊆ N`, moves the vector `φ` in which `X` is copied to within `δ` of a restored vector `η`. No
dimension enters. -/
theorem isNearProduct_of_ancilla_unitary {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    {X Y N J : Finset ↥Λ} (hXY : Disjoint X Y) (hXN : X ⊆ N) (hJ : Disjoint J N)
    {sBlank xBlank : RegionalConfiguration q X → ℂ} (hs : ‖WithLp.toLp 2 sBlank‖ = 1)
    (hx : ‖WithLp.toLp 2 xBlank‖ = 1) {p : RegionalConfiguration q X → ℝ}
    (hφ : ‖WithLp.toLp 2 (restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringCopy sBlank xBlank (restoringVector Ω X Y hXY)).ofLp)‖ = 1)
    (hη : ‖WithLp.toLp 2 (restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp)‖ = 1)
    {U : Matrix (AncillaSites Λ X → Fin q) (AncillaSites Λ X → Fin q) ℂ}
    (hU : U ∈ supportedOperators (fun _ ↦ Fin q)
        (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X))) (hUu : Uᴴ * U = 1)
    {δ : ℝ} (hδ : ‖WithLp.toLp 2 (U *ᵥ ((restoringTransport Ω X Y hXY *ᵥ
        (Entropy.restoringCopy sBlank xBlank (restoringVector Ω X Y hXY)).ofLp) ∘
          ancillaSplit q X)) -
      WithLp.toLp 2 ((restoringTransport Ω X Y hXY *ᵥ
        (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp) ∘ ancillaSplit q X)‖ ≤ δ) :
    IsNearProduct (β := fun _ ↦ Fin q) Ω (X ∪ J) X J δ := by
  set sp := ancillaSplit q X with hspdef
  have hJX : Disjoint J X := Finset.disjoint_of_subset_right hXN hJ
  have hTn (v : (↥Λ → Fin q) × (RegionalConfiguration q X ×
      RegionalConfiguration q X) → ℂ) : ‖WithLp.toLp 2 (v ∘ sp)‖ = ‖WithLp.toLp 2 v‖ :=
    EuclideanSpace.norm_toLp_comp_equiv sp v
  rw [restoringTransport_copy] at hφ hδ
  rw [restoringTransport_restored] at hη hδ
  set χ := ((1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ) ⊗ₖ
    restoringEigenbasis Ω X) *ᵥ
      (fun a => if a.1 = a.2 then (Real.sqrt (p a.1) : ℂ) else 0 :
        RegionalConfiguration q X × RegionalConfiguration q X → ℂ)
  have hUx : ‖WithLp.toLp 2 (restoringEigenbasis Ω X *ᵥ xBlank)‖ = 1 := by
    rw [norm_toLp_mulVec_of_conjTranspose_mul_self (restoringEigenbasis_unitary Ω X).2, hx]
  have hχ : ‖WithLp.toLp 2 χ‖ = 1 := by
    have h := EuclideanSpace.norm_vecKron Ω (WithLp.toLp 2 χ)
    rw [hΩ, one_mul] at h
    exact h.symm.trans hη
  have hdisj : Disjoint (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X))
      (J.disjSum (copySites X)) := by
    refine (disjoint_disjSum_ancillaCopyRegion_union hJ (Finset.univ : Finset ↥X)).mono_right ?_
    rintro (v | x | x) h
    · simpa [ancillaCopyRegion, ancillaPhysicalRegion] using h
    · simp [copySites] at h
    · simp [ancillaCopyRegion]
  have h1 := isNearProduct_of_supported_unitary (β := fun _ : AncillaSites Λ X => Fin q)
    (by rw [hTn]; exact hφ) (by rw [hTn]; exact hη) hdisj hU hUu
    (regionState_ancillaProduct hΩ hχ J (copySites X))
  exact isNearProduct_of_ancillaCopy hXY hJX hs hUx (h1.mono hδ)

/-- **The mutual information at the scale of the amplification.** If the state on `X ∪ J` is within
`9 n^{-K/2}` of a product state, `K = 4 (M + 2)`, and `∑_{v ∈ X} log q_v ≤ C₂ n²`, then every part
of `X` has mutual information at most `24 (1 + C₂) n^{-M}` with `J`. -/
theorem _root_.ManyBody.IsNearProduct.regionMutualInformation_le_inv_pow {V : Type*} [Fintype V]
    [DecidableEq V] {q : V → ℕ} {Ω : EuclideanSpace ℂ (∀ v, Fin (q v))} (hΩ : ‖Ω‖ = 1)
    {X J : Finset V} (hXJ : Disjoint X J) {M n : ℕ} (hn : 1 ≤ n)
    (h : IsNearProduct (β := fun v ↦ Fin (q v)) Ω (X ∪ J) X J
      (9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2))) {C₂ : ℝ}
    (hdim : ∑ v ∈ X, Real.log (q v) ≤ C₂ * (n : ℝ) ^ 2) :
    ∀ X' ⊆ X, regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X' J ≤
      24 * (1 + C₂) * ((n : ℝ) ^ M)⁻¹ := by
  intro X' hX'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (regionMutualInformation_mono_left (fun v ↦ Fin (q v)) Ω X' X J hX' hXJ).trans ?_
  refine (h.regionMutualInformation_le hΩ hXJ).trans ?_
  have hne : Nonempty (RegionConfig (fun v ↦ Fin (q v)) X) := by
    obtain ⟨-, -, α, -, -, -, hα1, -⟩ := h
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at hα1
    exact zero_ne_one hα1
  have hq : ∀ v ∈ X, (q v : ℝ) ≠ 0 := fun v hv h0 ↦ by
    have h1 : q v = 0 := by exact_mod_cast h0
    have h2 := hne.some ⟨v, hv⟩
    exact (Fin.cast h1 h2).elim0
  have hcard : Real.log (Fintype.card (RegionConfig (fun v ↦ Fin (q v)) X)) =
      ∑ v ∈ X, Real.log (q v) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    rw [Real.log_prod fun v _ ↦ hq v.val v.property]
    exact Finset.sum_coe_sort X fun v ↦ Real.log (q v)
  have hsqrt : √(9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2)) = 3 * ((n : ℝ) ^ (M + 2))⁻¹ := by
    have e1 : (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2) = (((n : ℝ) ^ (M + 2))⁻¹) ^ 2 := by
      rw [show -((4 * (M + 2) : ℕ) : ℝ) / 2 = -(((M + 2) * 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hn0.le, Real.rpow_natCast, pow_mul, inv_pow]
    rw [e1, show (9 : ℝ) = 3 ^ 2 by norm_num, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hsqrt, Real.log_mul (Real.exp_pos 1).ne' (by exact_mod_cast Fintype.card_ne_zero),
    Real.log_exp, hcard]
  have h5 : 1 + ∑ v ∈ X, Real.log (q v) ≤ (1 + C₂) * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    linarith
  calc _ ≤ 8 * (3 * ((n : ℝ) ^ (M + 2))⁻¹) * ((1 + C₂) * (n : ℝ) ^ 2) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring

end AreaLawInterface

end LGT

end
