/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PseudoSpin
import LGTLean.Models.YangMills.GaugeThermal

/-!
# The enlarged symmetry of a gauge theory with two colours

For the gauge group `SU(2)`, or any group of `2 × 2` matrices of determinant one, massless fermions
on a lattice whose vertices have signs `ε_v` that alternate along the links, and real hopping
amplitudes, the Kogut–Susskind Hamiltonian has a symmetry larger than the number of the fermions, at
every value of the electric and magnetic couplings: the operator

`P = Σ_v ε_v ψ†_{v,0} ψ†_{v,1}`

commutes with every hopping term, with the plaquette terms and with the electric energy, and
preserves the gauge-invariant states. Together with its adjoint and the number of the fermions it
generates an `SU(2)`.

* `LGT.YangMills.MatterSites.pairSum`: the operator `P`.
* `LGT.YangMills.MatterSites.IsFermionMatter.commute_pairSum`: it commutes with the plaquette and
  hopping terms.
* `LGT.YangMills.MatterSites.pairSum_mem_physicalSubspace`: it preserves the gauge-invariant states,
  and so does its adjoint.
* `LGT.YangMills.MatterSites.fst_eq_of_pairSum_ne_zero`: it does not change the links.

The masses are excluded: the staggered mass `Σ_v ε_v n_v` is a component of a triplet.
-/

open Finset ManyBody Matrix LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

/-- **The pair operator is gauge invariant** for matrices of determinant one. -/
theorem Matter.pair_mem_invariants {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    {A : Type*} [Ring A] [Algebra ℂ A] {M : Matter D A} (hc : M.IsCAR)
    (hdet : ∀ g, (D g).det = 1) : M.ψdag 0 * M.ψdag 1 ∈ M.invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ) ?_
  have h1 : ∀ a, conjAlgEquiv ℂ (M.charge g) (M.ψdag a) =
      D g 0 a • M.ψdag 0 + D g 1 a • M.ψdag 1 := fun a ↦ by
    have h2 := congrFun (M.charge_ψdag g) a
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      liftMatrix_apply] at h2
    rw [h2, ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
  have hsq : ∀ a, M.ψdag a * M.ψdag a = 0 := fun a ↦ by
    have h2 := hc.ψdag_ψdag a a
    rw [← two_smul ℂ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h10 : M.ψdag 1 * M.ψdag 0 = -(M.ψdag 0 * M.ψdag 1) :=
    eq_neg_of_add_eq_zero_left (hc.ψdag_ψdag 1 0)
  have hd := hdet g
  rw [Matrix.det_fin_two] at hd
  rw [map_mul, h1, h1, add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, hsq, h10, smul_zero, zero_add, add_zero, smul_neg]
  rw [← sub_eq_add_neg, ← sub_smul, mul_comm (D g 1 0), hd, one_smul]

namespace YangMills

namespace MatterSites

open GaugeSystem

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (b : Module.Basis κ ℂ (Space D))
  (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))
  {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

omit [Fintype V] [Fintype E] in
/-- The link variables of matrices of determinant one. -/
theorem isUnimodular_siteSystem (hdet : ∀ g, (D g).det = 1) : (𝐒).IsUnimodular := by
  have key : ∀ g, D g⁻¹ = !![D g 1 1, -D g 0 1; -D g 1 0, D g 0 0] := fun g ↦ by
    have h1 : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [← Matrix.adjugate_fin_two]
    calc D g⁻¹ = D g⁻¹ * (D g * (D g).adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hs : ∀ (e : E) {i j k l : Fin 2} {s : ℂ}, (∀ g, D g⁻¹ i j = s * D g k l) →
      (𝐒).Urev e i j = s • (𝐒).U e k l := fun e {i j k l s} h ↦ by
    change linkAlg V b bm e (linkUrev D i j) = s • linkAlg V b bm e (linkU D k l)
    rw [← map_smul]
    congr 1
    ext x : 1
    rw [linkUrev_apply, LinearMap.smul_apply, linkU_apply, ← smul_mul_assoc]
    congr 1
    exact Subtype.ext (funext fun g ↦ h g)
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · exact (hs e (s := 1) fun g ↦ by simp [key]).trans (one_smul _ _)
  · exact (hs e (s := -1) fun g ↦ by simp [key]).trans (neg_one_smul _ _)
  · exact (hs e (s := -1) fun g ↦ by simp [key]).trans (neg_one_smul _ _)
  · exact (hs e (s := 1) fun g ↦ by simp [key]).trans (one_smul _ _)

/-- **The operator** `Σ_v ε_v ψ†_{v,0} ψ†_{v,1}` on the finitely supported functions. -/
def pairSum (ε : V → ℂ) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  ∑ v, ε v • (𝐒).pairCreation v

variable {b bm Λ matter} (hF : IsFermionMatter bm matter τ par)

include hF

omit [Fintype V] [Fintype E] in
theorem isL2Bounded_pairCreation (v : V) :
    IsL2Bounded 𝐁 ((𝐒).pairCreation v) 1 ∧ IsL2Bounded 𝐁 ((𝐒).pairAnnihilation v) 1 ∧
      IsAdjoint 𝐁 ((𝐒).pairCreation v) ((𝐒).pairAnnihilation v) := by
  have h1 := fun a ↦ ((hF.unitary v).creation a).map (b' := 𝐁)
    (matterAlg E b bm v) (isAdjoint_matterAlg v)
  have h2 := fun a ↦ ((hF.unitary v).annihilation a).map (b' := 𝐁)
    (matterAlg E b bm v) (isAdjoint_matterAlg v)
  refine ⟨?_, ?_, ?_⟩
  · change IsL2Bounded 𝐁 (matterAlg E b bm v (_ * _)) 1
    rw [map_mul]
    exact ((h1 0).isL2Bounded.mul zero_le_one (h1 1).isL2Bounded).mono (one_mul 1).le
  · change IsL2Bounded 𝐁 (matterAlg E b bm v (_ * _)) 1
    rw [map_mul]
    exact ((h2 1).isL2Bounded.mul zero_le_one (h2 0).isL2Bounded).mono (one_mul 1).le
  · exact isAdjoint_matterAlg v (((hF.unitary v).creation 0).isAdjoint.mul
      ((hF.unitary v).creation 1).isAdjoint)

omit [Fintype E] in
theorem exists_isL2Bounded_pairSum (ε : V → ℂ) :
    ∃ C, 0 ≤ C ∧ IsL2Bounded 𝐁 (pairSum b bm Λ matter ε) C := by
  classical
  rw [pairSum]
  induction (univ : Finset V) using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp [IsL2Bounded]⟩
  | insert v s hv ih =>
    obtain ⟨C, hC, h⟩ := ih
    rw [sum_insert hv]
    exact ⟨_, by positivity, ((isL2Bounded_pairCreation (b := b) (Λ := Λ) hF v).1.smul (ε v)).add h⟩

/-- **The enlarged symmetry of two colours**: the operator `Σ_v ε_v ψ†_{v,0} ψ†_{v,1}` commutes with
the plaquette terms and the hopping terms, for matrices of determinant one, real hopping amplitudes
and signs that alternate along the links. -/
theorem IsFermionMatter.commute_pairSum
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (hdet : ∀ g, (D g).det = 1)
    {ε : V → ℂ} (hε : ∀ e, ε (Λ.dst e) = -ε (Λ.src e)) (ht : ∀ e, star (t e) = t e) (i : P ⊕ E) :
    Commute (extendL2 𝐁 (pairSum b bm Λ matter ε)) (fermionCoupling b bm Λ matter τ r plaq β t i) :=
      by
  let _ := rankOrder r
  obtain ⟨C, -, hC⟩ := exists_isL2Bounded_pairSum (b := b) (Λ := Λ) hF ε
  refine commute_extendL2 hC (hF.isL2Bounded_smul_add hU r _ i) ?_
  rcases i with p | e
  · have h1 : ∀ {x : V} (l : Λ.Path x x), Commute (pairSum b bm Λ matter ε) ((𝐒).wilsonLoop l) :=
      fun {x} l ↦ Commute.sum_left _ _ _ fun v _ ↦ (Commute.sum_right _ _ _ fun j _ ↦
        (𝐒).commute_matterEmb_wilsonLine v _ l j j).smul_left _
    exact ((h1 _).smul_right _).add_right ((h1 _).smul_right _)
  · have h1 := (𝐒).commute_pairSum_fermionHopping hF.string hF.car
      (isUnimodular_siteSystem b bm Λ matter hdet) e (hε e)
    change Commute _ (t e • _ + star (t e) • _)
    rw [ht, ← smul_add]
    exact h1.smul_right _

omit [Fintype E] in
/-- **The links are not changed.** -/
theorem fst_eq_of_pairSum_ne_zero (ε : V → ℂ) {x y : E ⊕ V → κ × m}
    (hxy : extendL2 𝐁 (pairSum b bm Λ matter ε) (ketL2 y) x ≠ 0) (s : E ⊕ V) :
    (x s).1 = (y s).1 := by
  classical
  obtain ⟨C, -, hC⟩ := exists_isL2Bounded_pairSum (b := b) (Λ := Λ) hF ε
  rw [LocalCutoff.extendL2_ketL2_apply hC, pairSum, LinearMap.sum_apply, map_sum,
    Finsupp.finsetSum_apply] at hxy
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero hxy
  rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply] at hv
  have h1 := raisesBy_matterAlg (E := E) (b := b) (bm := bm)
    (f := fun k ↦ if k = (y s).1 then 0 else 1) v _ s y x (right_ne_zero_of_smul hv)
  by_contra hne
  simp [hne] at h1

/-- **The gauge-invariant states** are preserved by the operator and by its adjoint. -/
theorem commute_pairSum_symmetries (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hdet : ∀ g, (D g).det = 1)
    (ε : V → ℂ) (o : κ) (μ₀ : m) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, Commute (extendL2 𝐁 (pairSum b bm Λ matter ε)) U :=
      by
  obtain ⟨C, -, hC⟩ := exists_isL2Bounded_pairSum (b := b) (Λ := Λ) hF ε
  rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
  · refine commute_extendL2 hC (isL2Bounded_gauge hl hr hF.unitary _) ?_
    exact Commute.sum_left _ _ _ fun w _ ↦ (Commute.symm (commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      ((𝐒).conj_gauge_matterEmb_of_mem_invariants _ w
        (Matter.pair_mem_invariants (hF.car w) hdet)))).smul_left _
  · refine commute_extendL2 hC (isL2Bounded_idleSign o μ₀ s) ?_
    exact Commute.sum_left _ _ _ fun w _ ↦
      (((commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s).2 w _).symm).smul_left _

theorem pairSum_mem_physicalSubspace (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hdet : ∀ g, (D g).det = 1)
    (ε : V → ℂ) (o : κ) (μ₀ : m) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    extendL2 𝐁 (pairSum b bm Λ matter ε) ψ ∈ physicalSubspace b bm Λ matter o μ₀ ∧
      star (extendL2 𝐁 (pairSum b bm Λ matter ε)) ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  have h1 := commute_pairSum_symmetries (Λ := Λ) hF hl hr hdet ε o μ₀
  have h2 := star_mem_physicalSymmetries (Λ := Λ) hl hr hF.unitary o μ₀
  simp only [mem_physicalSubspace_iff_symmetries hl hr hF.unitary] at hψ ⊢
  constructor <;> intro U hU
  · have h3 := DFunLike.congr_fun (h1 U hU).eq ψ
    exact h3.symm.trans (congrArg (extendL2 𝐁 (pairSum b bm Λ matter ε)) (hψ U hU))
  · have h3 := DFunLike.congr_fun ((h1 _ (h2 U hU)).star_star).eq ψ
    rw [star_star] at h3
    generalize star (extendL2 𝐁 (pairSum b bm Λ matter ε)) = Y at h3 ⊢
    exact h3.symm.trans (congrArg Y (hψ U hU))

end MatterSites

end YangMills

end LGT
