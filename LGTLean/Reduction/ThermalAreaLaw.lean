/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntropyZeroRows
import LGTLean.Net.ThermalEntropy

/-!
# The thermal area law for a finite set of sites with any number of states

The sites `e ∈ E` of a finite system have any set `κ` of states, and `H = ∑_e u_e + ∑_p T_p` with
energies `u_e ≥ 0` of the sites, not bounded, and bounded operators `T_p`. Let `ρ` be the Gibbs
state at the inverse temperature `β` (`LGT.IsThermalFamily`), let `B` be a set of sites, and let
`C` contain every `p` for which `T_p` is not an operator on `B` or on `Bᶜ`. Then

`S(ρ_B) + S(ρ_{Bᶜ}) ≤ S(ρ) + 2 β ∑_{p ∈ C} ‖T_p‖`

(`LGT.IsThermalFamily.siteEntropy_add_le`), at every temperature and for every size of the `T_p`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

/-! ### Changes of the labels of the two factors -/

section Relabel

variable {X X' Y Y' Z η : Type*} (e : Z ≃ Y × X) (h : Y ≃ Y') (g : X ≃ X')

/-- An operator on `ℓ²(X)` after a change of the labels. -/
def relabelOp (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ) :=
  (embedL2 g.toEmbedding).toContinuousLinearMap ∘L O ∘L
    ContinuousLinearMap.adjoint (embedL2 g.toEmbedding).toContinuousLinearMap

theorem ampliation_relabelOp (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ampliation (e.trans (h.prodCongr g)) (relabelOp g O) = ampliation e O := by
  ext f z
  obtain ⟨⟨y, x⟩, rfl⟩ := e.symm.surjective z
  have h1 : e.symm (y, x) = (e.trans (h.prodCongr g)).symm (h y, g x) := by simp
  rw [ampliation_apply, h1, ampliation_apply, relabelOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  have h2 : ContinuousLinearMap.adjoint (embedL2 g.toEmbedding).toContinuousLinearMap
      (sliceL2 (e.trans (h.prodCongr g)) (h y) f) = sliceL2 e y f := by
    ext x'
    rw [inner_embedL2_ketL2, sliceL2_apply, sliceL2_apply]
    simp
  rw [h2]
  exact embedL2_apply_map g.toEmbedding _ x

theorem marginalEntropy_relabel (ψ : η → ℓ²(Z, ℂ)) (p : η → ℝ) :
    marginalEntropy (e.trans (h.prodCongr g)) ψ p = marginalEntropy e ψ p := by
  have h1 := SiteEntropy.entanglementEntropy_comp
    (fun x' (q : Y' × η) ↦ marginalFamily (e.trans (h.prodCongr g)) ψ p q x') (i := g)
    (j := h.prodCongr (Equiv.refl η)) g.injective (Equiv.injective _)
    (fun x' hx ↦ absurd (g.surjective x') hx)
    (fun q hq ↦ absurd ((h.prodCongr (Equiv.refl η)).surjective q) hq)
  rw [marginalEntropy, ← h1, marginalEntropy]
  congr 1
  funext x q
  change _ * ψ q.2 _ = _ * ψ q.2 _
  simp

end Relabel

/-! ### The statement for sites -/

section Sites

variable {E κ η P : Type*} [Fintype E] [DecidableEq E]

/-- **The entropy of the sites in `B`** in the state `∑_k p_k |ψ_k⟩⟨ψ_k|`, in `[0, ∞]`. -/
def siteEntropy (ψ : η → ConfigL2 E κ) (p : η → ℝ) (B : Finset E) : ℝ≥0∞ :=
  marginalEntropy (configSplit κ B) ψ p

omit [Fintype E] in
theorem configSplit_swap [Fintype E] (B : Finset E) :
    ∃ (h : ({e // e ∉ Bᶜ} → κ) ≃ ({e // e ∈ B} → κ)) (g : ({e // e ∈ Bᶜ} → κ) ≃ ({e // e ∉ B} → κ)),
      (configSplit κ B).trans (Equiv.prodComm _ _) = (configSplit κ Bᶜ).trans (h.prodCongr g) :=
  ⟨(Equiv.subtypeEquivRight fun e ↦ by simp).arrowCongr (Equiv.refl κ),
    (Equiv.subtypeEquivRight fun e ↦ by simp).arrowCongr (Equiv.refl κ), by
      refine Equiv.ext fun k ↦ Prod.ext ?_ ?_ <;> rfl⟩

variable [Fintype P] [DecidableEq P] {u : E → κ → ℝ} {T : P → ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
  {β : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}

/-- The energy of the sites is that of `B` and that of the other sites. -/
theorem sum_energy_configSplit (u : E → κ → ℝ) (B : Finset E) :
    (fun k : E → κ ↦ ∑ i, u i (k i)) = fun k ↦ (∑ i, u i.val ((configSplit κ B k).2 i) : ℝ) +
      ∑ i, u i.val ((configSplit κ B k).1 i) := by
  classical
  funext k
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ B) fun i ↦ u i (k i)]
  refine congrArg₂ _ (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)
    (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl)

/-- **The terms on the two sides of a cut.** -/
theorem exists_split_terms [Nonempty (E → κ)] (B : Finset E) {C : Finset P}
    (hC : ∀ i ∉ C, T i ∈ (configNet E κ).region B ∨ T i ∈ (configNet E κ).region Bᶜ) :
    ∃ SX SY, ∑ i, T i = ampliation (configSplit κ B) SX +
      ampliation ((configSplit κ B).trans (Equiv.prodComm _ _)) SY + ∑ i ∈ C, T i := by
  classical
  set F := Cᶜ.filter fun i ↦ T i ∈ (configNet E κ).region B with hF
  set F' := Cᶜ.filter fun i ↦ T i ∉ (configNet E κ).region B with hF'
  have hsum : ∑ i, T i = ∑ i ∈ F, T i + ∑ i ∈ F', T i + ∑ i ∈ C, T i := by
    rw [hF, hF', Finset.sum_filter_add_sum_filter_not, Finset.sum_compl_add_sum]
  obtain ⟨SX, hSX⟩ := exists_ampliation_eq (Subalgebra.sum_mem _ fun i hi ↦
    (Finset.mem_filter.1 hi).2 : ∑ i ∈ F, T i ∈ (configNet E κ).region B)
  obtain ⟨SY, hSY⟩ := exists_ampliation_eq (Subalgebra.sum_mem _ fun i hi ↦
    (hC i (Finset.mem_compl.1 (Finset.mem_filter.1 hi).1)).resolve_left (Finset.mem_filter.1 hi).2 :
      ∑ i ∈ F', T i ∈ (configNet E κ).region Bᶜ)
  obtain ⟨f, g, hfg⟩ := configSplit_swap (κ := κ) B
  refine ⟨SX, relabelOp g SY, ?_⟩
  rw [hfg, ampliation_relabelOp, hSX, hSY, hsum]

/-- **The thermal area law for the mutual information of a finite set of sites**, with any number of
states of a site, energies `u_e ≥ 0` of the sites that are not bounded, and bounded terms `T_p`. The
terms outside `C` are operators on `B` or on `Bᶜ`. There is no condition on the temperature, on the
size of the terms, or on the number of sites. -/
theorem IsThermalFamily.siteEntropy_add_le
    (h : IsThermalFamily (fun k ↦ ∑ e, u e (k e)) (∑ i, T i) β ψ lam p z)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (hu : ∀ e k, 0 ≤ u e k)
    (hT : ∀ i, IsSelfAdjoint (T i)) (hβ : 0 < β) (B : Finset E) {C : Finset P}
    (hC : ∀ i ∉ C, T i ∈ (configNet E κ).region B ∨ T i ∈ (configNet E κ).region Bᶜ) :
    siteEntropy ψ p B + siteEntropy ψ p Bᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) +
        ENNReal.ofReal (2 * β * ∑ i ∈ C, ‖T i‖) := by
  classical
  have hne : Nonempty (E → κ) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : IsEmpty η := ⟨fun k ↦ by
      have h2 := h.orthonormal.1 k
      rw [show ψ k = 0 from lp.ext (funext fun x ↦ h0.elim x), norm_zero] at h2
      exact zero_ne_one h2⟩
    exact zero_ne_one (hasSum_empty.unique h.hasSum)
  obtain ⟨SX, SY, hTs⟩ := exists_split_terms B hC
  obtain ⟨f, g, hfg⟩ := configSplit_swap (κ := κ) B
  have hsa : IsSelfAdjoint (∑ i, T i) := isSelfAdjoint_sum _ fun i _ ↦ hT i
  rw [sum_energy_configSplit u B, hTs] at h
  rw [hTs] at hsa
  have h1 := h.marginalEntropy_add_le (configSplit κ B) (uX := fun x ↦ ∑ i, u i.val (x i))
    (uY := fun y ↦ ∑ i, u i.val (y i)) hψ (fun x ↦ Finset.sum_nonneg fun i _ ↦ hu _ _)
    (fun y ↦ Finset.sum_nonneg fun i _ ↦ hu _ _) hsa hβ
  rw [hfg, marginalEntropy_relabel] at h1
  refine h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  gcongr
  exact norm_sum_le _ _

end Sites

end LGT

end
