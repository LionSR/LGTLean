/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Models.YangMills.SignStates

/-!
# The parity sectors for a group with a parity element

If a central element `z` of the gauge group acts as the parity of the fermions, up to a sign `c_v`
at every vertex, **the Gauss law fixes the parity sector**: every physical state lies in the sector
of the signs `c_v` (`LGT.YangMills.MatterSites.physicalSubspace_le_paritySector`). So a gap on the
physical states of the sector of a nonzero state is one on all physical states
(`LGT.YangMills.MatterSites.physicalSubspace_inf_paritySector`), and the two conditions on the gap
in `LGTLean/Examples/CompactGroupSignFermionAreaLaw.lean` agree for these groups. For a group
without a parity element, such as `SU(3)`, physical states of both parities exist.
-/

open ManyBody LGT.LocalCutoff
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {z : G} {c σ : V → ℂ} {s : κ → ℂ} {q : V → m → ℂ} {o : κ} {μ₀ : m}

/-- **The gauge transformation by the parity element at a vertex** multiplies by the parities of the
links at the vertex and by the sign `c_v` times the parity of the fermions. -/
theorem gauge_parity_basis (hF : IsFermionic bm matter τ z c)
    (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν) (v : V)
    (K : E ⊕ V → κ × m) :
    ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v z)).val (configBasisL2 (E ⊕ V) (κ × m) K) =
      ((∏ e, (if Λ.src e = v then s (K (.inl e)).1 else 1) *
        if Λ.dst e = v then s (K (.inl e)).1 else 1) * (c v * q v (K (.inr v)).2)) •
        configBasisL2 (E ⊕ V) (κ × m) K := by
  have hrl : rightHom D z = leftHom D z := by
    refine LinearMap.ext fun f ↦ RepFunctions.ext fun x ↦ ?_
    change f.val (x * z) = f.val (z⁻¹ * x)
    rw [inv_eq_of_mul_eq_one_right hF.mul_self, Subgroup.mem_center_iff.1 hF.mem_center x]
  have h1 := (isSiteProduct_gauge (b := b) (bm := bm) (Λ := Λ) (matter := matter)
    (Pi.mulSingle v z)).apply_of_eigen (k := K)
    (r := Sum.elim (fun e ↦ (if Λ.src e = v then s (K (.inl e)).1 else 1) *
      if Λ.dst e = v then s (K (.inl e)).1 else 1)
      fun w ↦ if w = v then c v * q v (K (.inr v)).2 else 1) fun t ↦ by
    rcases t with e | w
    · have h2 : ∀ w : V, leftHom D ((Pi.mulSingle v z : V → G) w) (b (K (.inl e)).1) =
          (if w = v then s (K (.inl e)).1 else 1) • b (K (.inl e)).1 := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [Pi.mulSingle_eq_same, ite_eq_left rfl, hs]
        · rw [Pi.mulSingle_eq_of_ne hw, map_one, ite_eq_right hw, one_smul]
          rfl
      have h3 : ∀ w : V, rightHom D ((Pi.mulSingle v z : V → G) w) =
          leftHom D ((Pi.mulSingle v z : V → G) w) := by
        intro w
        by_cases hw : w = v
        · subst hw
          rw [Pi.mulSingle_eq_same, hrl]
        · rw [Pi.mulSingle_eq_of_ne hw, map_one, map_one]
      change (leftHom D _ * rightHom D _).rTensor Mm _ = _
      rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, mul_apply_eq_comp, h3, h2,
        map_smul, h2, smul_smul, Sum.elim_inl, TensorProduct.smul_tmul',
        mul_comm (if Λ.dst e = v then _ else _)]
    · change ((matter w).charge _).val.lTensor _ _ = _
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, Sum.elim_inr]
      by_cases hw : w = v
      · subst hw
        rw [Pi.mulSingle_eq_same, hF.charge, LinearMap.smul_apply, hq, smul_smul,
          TensorProduct.tmul_smul, ite_eq_left rfl]
      · rw [Pi.mulSingle_eq_of_ne hw, map_one, Units.val_one, ite_eq_right hw, one_smul]
        rfl
  rw [h1, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- **For a group with a parity element the Gauss law fixes the parity sector.** -/
theorem physicalSubspace_le_paritySector (hF : IsFermionic bm matter τ z c)
    (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) :
    physicalSubspace b bm Λ matter o μ₀ ≤ paritySector κ Λ c q := by
  classical
  intro ψ hψ k hk
  by_contra h0
  have hs2 : ∀ k, s k = 1 ∨ s k = -1 := fun k ↦
    mul_self_eq_one_iff.1 (parity_mul_self hF.mul_self hs k)
  refine hk (fun e ↦ decide (s (k (.inl e)).1 = -1)) fun v ↦ ?_
  have hbit : ∀ e, bitSign (decide (s (k (.inl e)).1 = -1)) = s (k (.inl e)).1 := fun e ↦ by
    rcases hs2 (k (.inl e)).1 with h | h
    · have h1 : (1 : ℂ) ≠ -1 := by norm_num
      simp [bitSign, h, h1]
    · simp [bitSign, h]
  have h1 := extendL2_apply_of_eigen
    (isL2Bounded_gauge (Λ := Λ) hl hr hM (Pi.mulSingle v z)) (gauge_parity_basis hF hs hq v) ψ k
  have h2 := congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × m) ↦ φ k) (hψ.1 (Pi.mulSingle v z))
  have h3 := mul_right_cancel₀ h0 ((h1.symm.trans h2).trans (one_mul _).symm)
  have h4 : c v * q v (k (.inr v)).2 * (c v * q v (k (.inr v)).2) = 1 := by
    have h5 := string_value_mul_self hq (fun v ↦ (hF.string v).mul_self) v (k (.inr v)).2
    linear_combination (q v (k (.inr v)).2 * q v (k (.inr v)).2) * hF.sign_mul_self v + h5
  rw [vertexSign]
  simp only [hbit]
  linear_combination (c v * q v (k (.inr v)).2) * h3 - (∏ e,
    (if Λ.src e = v then s (k (.inl e)).1 else 1) *
      if Λ.dst e = v then s (k (.inl e)).1 else 1) * h4

omit [DecidableEq E] [Fintype V] in
/-- Two parity sectors with a common nonzero function are the same. -/
theorem paritySector_le_of_mem {σ' : V → ℂ} {ψ : ConfigL2 (E ⊕ V) (κ × m)} (h0 : ψ ≠ 0)
    (h : ψ ∈ paritySector κ Λ σ q)
    (h' : ψ ∈ paritySector κ Λ σ' q) : paritySector κ Λ σ q ≤ paritySector κ Λ σ' q := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, ψ k ≠ 0 := by
    by_contra h1
    push Not at h1
    exact h0 (lp.ext (funext h1))
  obtain ⟨ε, hε⟩ : ∃ ε, IsCompatible Λ σ q ε k₀ := by
    by_contra h1
    exact hk₀ (h k₀ (not_exists.1 h1))
  obtain ⟨ε', hε'⟩ : ∃ ε, IsCompatible Λ σ' q ε k₀ := by
    by_contra h1
    exact hk₀ (h' k₀ (not_exists.1 h1))
  intro φ hφ k hk
  refine hφ k fun δ hδ ↦ hk (addBits δ (addBits ε ε')) fun v ↦ ?_
  have h1 := hδ v
  have h2 := vertexSign_mul_self (Λ := Λ) ε v
  rw [vertexSign_addBits, vertexSign_addBits, hε v, hε' v, h1]
  rw [hε v] at h2
  linear_combination (σ' v * q v (k (.inr v)).2) * h2

/-- **For a group with a parity element the physical states of the sector of a nonzero physical
state are all physical states.** -/
theorem physicalSubspace_inf_paritySector (hF : IsFermionic bm matter τ z c)
    (hs : ∀ k, leftHom D z (b k) = s k • b k) (hq : ∀ v ν, τ v (bm ν) = q v ν • bm ν)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) {ψ : ConfigL2 (E ⊕ V) (κ × m)} (h0 : ψ ≠ 0)
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀ ⊓ paritySector κ Λ σ q) :
    physicalSubspace b bm Λ matter o μ₀ ⊓ paritySector κ Λ σ q =
      physicalSubspace b bm Λ matter o μ₀ := by
  have h1 := physicalSubspace_le_paritySector (Λ := Λ) (o := o) (μ₀ := μ₀) hF hs hq hl hr hM
  exact inf_eq_left.2 (h1.trans (paritySector_le_of_mem h0 (h1 hψ.1) hψ.2))

end MatterSites

end YangMills

end LGT

end
