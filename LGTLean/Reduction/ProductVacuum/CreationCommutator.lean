/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Reduction.ProductVacuum.Gap

/-!
# How a term changes the excited sites after dressing

The contribution of a magnetic term to the conjugated Hamiltonian, with the
vacuum energy subtracted, is a commutator on the vacuum. Creation can only add
excited sites. Consequently this commutator preserves every excitation outside
the support of the term, even though the dressing can have arbitrarily long
range. We also control the difference from the bare commutator.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT.ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} (σ : ExchangeFactor o)

local notation "𝓐" => L1 (Config X) →L[ℂ] L1 (Config X)

/-- The commutator with creation by `f`, applied to the vacuum. -/
def creationCommutator (A : 𝓐) (f : Config X → ℂ) : Config X → ℂ :=
  WithLp.ofLp ((A * creation σ f - creation σ f * A) (ket o))

theorem creationCommutator_sub (A B : 𝓐) (f : Config X → ℂ) :
    creationCommutator σ (A - B) f =
      creationCommutator σ A f - creationCommutator σ B f := by
  rw [creationCommutator, sub_mul, mul_sub, sub_sub_sub_comm]
  rfl

theorem creationCommutator_sum {ι : Type*} (A : 𝓐) (s : Finset ι) (f : ι → Config X → ℂ) :
    creationCommutator σ A (∑ i ∈ s, f i) = ∑ i ∈ s, creationCommutator σ A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [creationCommutator, creation_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [creationCommutator, creation_add, mul_add, add_mul, add_sub_add_comm]
    rfl

variable {σ} {s J : Finset E} {T f : Config X → ℂ} {A : Matrix (Config X) (Config X) ℂ}
  {z : Config X}

private theorem excited_subset_of_creation {g : L1 (Config X)}
    (hf : ∀ y, f y ≠ 0 → J ⊆ excited o y) (hz : creation σ f g z ≠ 0) :
    J ⊆ excited o z := by
  rw [creation_apply] at hz
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨⟨_, rfl⟩, h⟩ := ite_ne_right_iff.mp hy
  intro e he
  have hx' := (mem_excited o).mp (hf x (left_ne_zero_of_mul (left_ne_zero_of_mul h)) he)
  simp [join, hx']

private theorem excited_subset_of_commute_creation {B : 𝓐} {g : L1 (Config X)}
    (hB : ∀ a, Commute B (creation σ a)) (hg : ∀ y, g y ≠ 0 → J ⊆ excited o y)
    (hz : B g z ≠ 0) : J ⊆ excited o z := by
  have h : creation σ (WithLp.ofLp g) (ket o) = g := by
    ext x
    exact creation_vacuum_apply σ _ x
  refine excited_subset_of_creation (σ := σ) (f := WithLp.ofLp g) (g := B (ket o)) hg ?_
  rwa [← mul_apply_eq_comp, ← (hB _).eq, mul_apply_eq_comp, h]

/-- A conjugated local term cannot remove excitations outside its support. -/
theorem IsLocal.excited_subset_of_creationCommutator (ha : IsLocal σ s A)
    (hT : σ.IsCentralFun T) (hf : ∀ y, f y ≠ 0 → J ⊆ excited o y)
    (hz : creationCommutator σ (conjExp (creation σ T) (ofMatrix A)) f z ≠ 0) :
    J \ s ⊆ excited o z := by
  let B := conjExp (creation σ T) (ofMatrix A)
  change (B (creation σ f (ket o)) z - creation σ f (B (ket o)) z) ≠ 0 at hz
  by_cases h : B (creation σ f (ket o)) z = 0
  · exact Finset.sdiff_subset.trans (excited_subset_of_creation hf (g := B (ket o))
      (σ := σ) (fun he ↦ hz (by rw [h, he, sub_zero])))
  unfold B conjExp at h
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
  refine excited_subset_of_commute_creation
    (fun a ↦ (ProductVacuum.commute_creation hT a).neg_left.exp_left)
    (fun y hy ↦ ?_) h
  rw [ofMatrix_apply, Matrix.mulVec, dotProduct] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hg : J ⊆ excited o x := excited_subset_of_commute_creation
    (fun a ↦ (ProductVacuum.commute_creation hT a).exp_left)
    (fun _ h' ↦ excited_subset_of_creation hf h') (right_ne_zero_of_mul hx)
  intro e he
  obtain ⟨heJ, hes⟩ := Finset.mem_sdiff.mp he
  exact (mem_excited o).mpr (fun hey ↦ (mem_excited o).mp (hg heJ)
    ((ha.excited_iff y x (left_ne_zero_of_mul hx) e hes).mp hey))

/-- If a bare term excites a marked subset from any contributing input and
its whole support from the vacuum, the commutator excites that subset too. -/
theorem excited_subset_of_creationCommutator (σ : ExchangeFactor o)
    {m : Finset E} (hm : m ⊆ s)
    (hf : ∀ y, f y ≠ 0 → excited o y = J)
    (ha : ∀ x y, f y ≠ 0 → A x y ≠ 0 → m ⊆ excited o x)
    (hv : ∀ x, A x o ≠ 0 → excited o x = s)
    (hz : creationCommutator σ (ofMatrix A) f z ≠ 0) :
    m ⊆ excited o z := by
  change ofMatrix A (creation σ f (ket o)) z - creation σ f (ofMatrix A (ket o)) z ≠ 0 at hz
  by_cases h : ofMatrix A (creation σ f (ket o)) z = 0
  · have h' : creation σ f (ofMatrix A (ket o)) z ≠ 0 :=
      fun he ↦ hz (by rw [h, he, sub_zero])
    rw [excited_of_creation_ne_zero σ hf
      (fun x hx ↦ hv x (by simpa only [ofMatrix_ket_apply] using hx)) h']
    exact hm.trans Finset.subset_union_right
  rw [ofMatrix_apply, Matrix.mulVec, dotProduct] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ha z y (by simpa only [creation_vacuum_apply] using right_ne_zero_of_mul hy)
    (left_ne_zero_of_mul hy)

/-- Disjoint terms make no contribution to the commutator, also after dressing. -/
theorem IsLocal.creationCommutator_eq_zero (ha : IsLocal σ s A) (hT : σ.IsCentralFun T)
    (hf : ∀ y, f y ≠ 0 → ∀ e ∈ s, y e = o e) :
    creationCommutator σ (conjExp (creation σ T) (ofMatrix A)) f = 0 := by
  simp [creationCommutator, (commute_conjExp (ProductVacuum.commute_creation hT _)
    (ha.commute_creation hf).symm).eq]

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (o)

/-- Norm estimate for one commutator. -/
theorem blockNorm_creationCommutator_le (σ : ExchangeFactor o) (B : 𝓐) (f : Config X → ℂ) :
    blockNorm p o (creationCommutator σ B f) ≤ 2 * blockOpNorm p o B * blockNorm p o f := by
  have := blockOpNorm_nonneg p o B
  have h := blockOpNorm_creation_le p σ f
  refine (blockNorm_apply_vacuum_le p o _).trans ((blockOpNorm_sub_le p o _ _).trans ?_)
  refine (add_le_add (blockOpNorm_mul_le p o _ _) (blockOpNorm_mul_le p o _ _)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left h this]

/-- The conjugation costs one extra power of the cluster amplitude on `s`. -/
theorem blockOpNorm_conjExp_creation_sub_le (ha : IsLocal σ s A)
    {v : ℝ} (hv : blockOpNorm p o (ofMatrix A) ≤ v) (hT : σ.IsCentralFun T)
    (hs : blockNorm p o (near o s T) ≤ 1 / 2) :
    blockOpNorm p o (conjExp (creation σ T) (ofMatrix A) - ofMatrix A) ≤
      2 * blockNorm p o (near o s T) * v * Real.exp 1 := by
  rw [conjExp_creation_eq ha hT]
  have h := blockOpNorm_conjExp_sub_le p o
    (Commute.zero_right (creation σ (near o s T))) (ofMatrix A)
  simp only [add_zero, show blockOpNorm p o 0 = 0 by simp [blockOpNorm],
    show conjExp 0 (ofMatrix A) = ofMatrix A by simp [conjExp]] at h
  have h' := blockOpNorm_creation_le p σ (near o s T)
  refine h.trans ?_
  have ha₀ := blockOpNorm_nonneg p o (creation σ (near o s T))
  have ha₁ := blockOpNorm_nonneg p o (ofMatrix A)
  have hv₀ := ha₁.trans hv
  have hn := ha₀.trans h'
  gcongr
  linarith only [h', hs]

variable {o p}
  {ι : Type*} [Fintype ι] {S : ι → Finset E} {ε : ∀ e, X e → ℝ}
  {A : ι → Matrix (Config X) (Config X) ℂ}
  {Δ v c : ℝ} {k d : ℕ}

/-- The local cluster amplitude is proportional to the coupling. Apply one
cluster step with the site energies rescaled to the edge of the invariant ball. -/
theorem IsWeakPerturbationIn.blockNorm_near_le_of_cluster
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hTc : σ.IsCentralFun T) (hT0 : T o = 0) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x))
    (hc : 0 < c) (hle : 2 * Real.exp 1 * v * d * (k + 1) ≤ c * Δ) (i : ι) :
    blockNorm p o (near o (S i) T) ≤ c / 2 := by
  let ε' : ∀ e, X e → ℝ := fun e a ↦ c * ε e a
  have h' : IsWeakPerturbationIn σ p ε' S A (c * Δ) v k d := {
    h with
    energy_vacuum := fun e ↦ by simp only [ε', h.energy_vacuum, mul_zero]
    le_energy := fun e a ha ↦ mul_le_mul_of_nonneg_left (h.le_energy e a ha) hc.le
    gap_pos := mul_pos hc h.gap_pos
    weak := hle }
  have hstep : T = (c : ℂ) • clusterStep ε' σ A T := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, clusterStep]
    by_cases hx : x = o
    · rw [hx, hT0, h'.energy_eq_zero, Complex.ofReal_zero, div_zero, mul_zero]
    have he : energy ε' x = c * energy ε x := by simp only [energy, ε', Finset.mul_sum]
    have he' := h.energy_pos hx
    rw [he, Complex.ofReal_mul, ← heq x hx]
    field_simp
  have hnear : near o (S i) T = (c : ℂ) • near o (S i) (clusterStep ε' σ A T) := by
    conv_lhs => rw [hstep]
    funext x
    simp only [near_apply, Pi.smul_apply]
    split <;> simp
  rw [hnear, blockNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h'.blockNorm_near_le_half (h'.siteNorm_clusterStep_le hTc hT) i)
    hc.le

end LGT.ProductVacuum
