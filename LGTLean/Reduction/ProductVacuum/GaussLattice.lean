/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThermalCompression
import LGTLean.Reduction.ProductVacuum.FermionMatrixNet
import LGTLean.Reduction.ProductVacuum.ThermalDecay

/-!
# Decay of correlations at high temperature for sites with infinitely many states

Let `H = ∑_s u_s + ∑_k T_k` on `ℓ²(𝔼 → κ)`, with functions `u_s ≥ 0` of the states of the sites, not
bounded, and bounded even operators `T_k` of fermions. Let `P_w` be commuting projections, one for
every *cell* `w`, that commute with the `T_k` and do not change the energies. The sites are links
and matter: a link ends at some cells and has a vacuum, and every cell has one matter site. The
projection `P_w` acts on the matter site of `w` and the links that end there. Let `ρ` be the Gibbs
state of `H` on the vectors that all `P_w` fix (`LGT.IsThermalFamily`).

**The theorem** (`LGT.ProductVacuum.GaussLattice.norm_covariance_le`). If the couplings `β ‖T_k‖`
and the weights `∑_{x ≠ vacuum} e^{-β u_s(x)}` of the excited states of the links are small, then
for even operators `A`, `B` of disjoint regions

`|ρ(A B) - ρ(A) ρ(B)| ≤ C ‖A‖ ‖B‖ e^{-ℓ}`,

with the distance `ℓ` of the regions and `C` independent of the number of sites. The energies of the
matter do not have to be small or large.

*Proof.* On finitely many states of every site this is `ManyBody.IsGaussSystem.norm_covariance_le`;
the constants do not depend on the number of states, and the Gibbs states converge
(`LGT.IsThermalFamily.norm_expectation_sub_trace_le`).

The file mentions no gauge theory and belongs in QICLean.
-/

open Finset ManyBody Matrix Filter
open scoped InnerProductSpace lp Topology Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ W ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Fintype W] [DecidableEq W]
  [Fintype ι] [DecidableEq ι]

/-- **Links, matter and commuting projections**: the assumptions of the module on the energies `u`,
the terms `T` in the regions `S`, the projections `P`, the cells `ends s` of the site `s`, the links
`Lk`, the matter site `matter w` of the cell `w`, and the vacuum `v`. The number `lvl x` is an
energy of a state that no `P w` changes, with finitely many states below every value; it is used for
the cutoff only. -/
structure GaussLattice (p : 𝔼 → κ → ZMod 2) (r : 𝔼 → 𝔼 → Prop) [DecidableRel r] (u : 𝔼 → κ → ℝ)
    (lvl : κ → ℝ) (T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (S : ι → Finset 𝔼)
    (P : W → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ends : 𝔼 → Finset W) (Lk : Finset 𝔼)
    (matter : W → 𝔼) (v : 𝔼 → κ) (β cm e₀ ε : ℝ) : Prop where
  order : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r
  even_link : ∀ s ∈ Lk, ∀ x, p s x = 0
  nonneg : ∀ s x, 0 ≤ u s x
  finite_level : ∀ c, {x | lvl x ≤ c}.Finite
  term_mem : ∀ k, T k ∈ fermionRegion p r (S k)
  isSelfAdjoint_term : ∀ k, IsSelfAdjoint (T k)
  nonempty_term : ∀ k, (S k).Nonempty
  proj_mem : ∀ w, P w ∈ fermionRegion p r (univ.filter fun s ↦ w ∈ ends s)
  isStarProjection : ∀ w, IsStarProjection (P w)
  commute_proj : ∀ w w', Commute (P w) (P w')
  commute_term : ∀ w k, Commute (P w) (T k)
  level_eq : ∀ w x y, P w (ketL2 y) x ≠ 0 → ∀ s, lvl (x s) = lvl (y s)
  energy_eq : ∀ w x y, P w (ketL2 y) x ≠ 0 → ∀ s, u s (x s) = u s (y s)
  vacuum_iff : ∀ w x y, P w (ketL2 y) x ≠ 0 → ∀ s ∈ Lk, (x s = v s ↔ y s = v s)
  beta_pos : 0 < β
  nonempty_ends : ∀ s, (ends s).Nonempty
  /-- The sites that are not links are the matter sites of the cells. -/
  matter_iff : ∀ s w, (w ∈ ends s ∧ s ∉ Lk) ↔ s = matter w
  matter_injective : Function.Injective matter
  vacuum_energy : ∀ s ∈ Lk, u s (v s) = 0
  excited_le : ∀ s ∈ Lk, ∀ F : Finset κ, ∑ x ∈ F.erase (v s), Real.exp (-(β * u s x)) ≤ ε
  excited_nonneg : 0 ≤ ε
  excited_le_one : ε ≤ 1
  matter_le : ∀ w, ∀ F : Finset κ, ∑ x ∈ F, Real.exp (-(β * u (matter w) x)) ≤ cm
  /-- There is a state of the matter in the cell that `P w` fixes, if all links are in the
  vacuum. -/
  exists_fixed : ∀ w, ∃ φ : κ →₀ ℂ, ∑ x ∈ φ.support, ‖φ x‖ ^ 2 = 1 ∧
    (∀ x ∈ φ.support, u (matter w) x ≤ e₀) ∧
      P w (∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)) =
        ∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)

namespace GaussLattice

variable {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r] {u : 𝔼 → κ → ℝ} {lvl : κ → ℝ}
  {T : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : ι → Finset 𝔼}
  {P : W → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ends : 𝔼 → Finset W} {Lk : Finset 𝔼}
  {matter : W → 𝔼} {v : 𝔼 → κ} {β cm e₀ ε : ℝ}
  (h : GaussLattice p r u lvl T S P ends Lk matter v β cm e₀ ε)

omit [Fintype 𝔼] [Fintype W] [DecidableEq W] in
/-- The weight of a projection in the states of one site, if it fixes one of them. -/
theorem one_le_sum_norm_sq {P : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {φ : κ →₀ ℂ} {s : 𝔼} {v : 𝔼 → κ}
    (h1 : ∑ x ∈ φ.support, ‖φ x‖ ^ 2 = 1)
    (h2 : P (∑ x ∈ φ.support, φ x • ketL2 (Function.update v s x)) =
      ∑ x ∈ φ.support, φ x • ketL2 (Function.update v s x)) :
    1 ≤ ∑ x ∈ φ.support, ‖P (ketL2 (Function.update v s x))‖ ^ 2 := by
  classical
  have hon : Orthonormal ℂ fun x : κ ↦ (ketL2 (Function.update v s x) : ConfigL2 𝔼 κ) := by
    rw [orthonormal_iff_ite]
    intro x y
    rw [inner_ketL2, ketL2_apply]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ rfl rfl
    simpa using congrFun h s
  have h3 : ‖∑ x ∈ φ.support, φ x • (ketL2 (Function.update v s x) : ConfigL2 𝔼 κ)‖ ^ 2 = 1 := by
    rw [← h1, @norm_sq_eq_re_inner ℂ, hon.inner_sum]
    simp only [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
    exact Complex.ofReal_re _
  have h4 : ‖P (∑ x ∈ φ.support, φ x • ketL2 (Function.update v s x))‖ ≤
      ∑ x ∈ φ.support, ‖φ x‖ * ‖P (ketL2 (Function.update v s x))‖ := by
    rw [map_sum]
    refine norm_sum_le_of_le _ fun x _ ↦ ?_
    rw [map_smul, norm_smul]
  rw [h2] at h4
  have h5 := sum_mul_sq_le_sq_mul_sq φ.support (fun x ↦ ‖φ x‖)
    fun x ↦ ‖P (ketL2 (Function.update v s x))‖
  rw [h1, one_mul] at h5
  refine le_trans ?_ h5
  rw [← h3]
  exact pow_le_pow_left₀ (norm_nonneg _) h4 2

include h

/-- The constant that compares the weights of the matter with and without the projection. -/
theorem one_le_const (w : W) : 1 ≤ cm * Real.exp (β * e₀) := by
  obtain ⟨φ, h1, h2, -⟩ := h.exists_fixed w
  obtain ⟨x, hx⟩ : φ.support.Nonempty := by
    refine nonempty_of_ne_empty fun h0 ↦ ?_
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  have h3 := h.matter_le w {x}
  rw [sum_singleton] at h3
  calc (1 : ℝ) ≤ Real.exp (-(β * u (matter w) x)) * Real.exp (β * e₀) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left (h2 x hx) h.beta_pos.le
        linarith
    _ ≤ _ := by gcongr

/-- The sites of a cell in the vacuum of all links. -/
theorem cellSites_eq (w : W) : cellSites ends Lk w = {matter w} := by
  ext s
  rw [cellSites, mem_filter, mem_singleton, ← h.matter_iff]
  exact and_iff_right (mem_univ s)

/-- The order on finitely many states. -/
theorem order_box (F : Finset κ) : IsOddOrder (X := fun _ : 𝔼 ↦ F) (fun s x ↦ p s x) r :=
  fun e e' a a' ↦ h.order e e' a a'

/-! ### Finitely many states -/

omit h [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The configurations that differ from the vacuum at one site. -/
theorem sum_regionConfigs_singleton {F : Type*} [Fintype F] [DecidableEq F] (v : 𝔼 → F) (s : 𝔼)
    (f : (𝔼 → F) → ℂ) :
    ∑ x ∈ regionConfigs (X := fun _ : 𝔼 ↦ F) v {s}, f x = ∑ a, f (Function.update v s a) := by
  refine sum_bij' (fun x _ ↦ x s) (fun a _ ↦ Function.update v s a) (fun _ _ ↦ mem_univ _)
    (fun a _ ↦ ?_) (fun x hx ↦ ?_) (fun a _ ↦ Function.update_self _ _ _) fun x hx ↦ ?_
  · exact mem_regionConfigs.2 fun s' hs' ↦ Function.update_of_ne (by simpa using hs') _ _
  · funext s'
    by_cases hs' : s' = s
    · rw [hs', Function.update_self]
    · rw [Function.update_of_ne hs', mem_regionConfigs.1 hx s' (by simpa using hs')]
  · congr 1
    funext s'
    by_cases hs' : s' = s
    · rw [hs', Function.update_self]
    · rw [Function.update_of_ne hs', mem_regionConfigs.1 hx s' (by simpa using hs')]

/-- **The trace over the matter of a cell** with the projection is at least a fixed fraction of the
trace without it. -/
theorem weight_le_box {F : Finset κ} (hv : ∀ s, v s ∈ F) (w : W) {φ : κ →₀ ℂ} (hφF : φ.support ⊆ F)
    (h1 : ∑ x ∈ φ.support, ‖φ x‖ ^ 2 = 1) (h2 : ∀ x ∈ φ.support, u (matter w) x ≤ e₀)
    (h3 : P w (∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)) =
      ∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)) :
    ∏ s ∈ cellSites ends Lk w, ∑ x : F, Real.exp (-(β * u s x)) ≤ cm * Real.exp (β * e₀) *
      ‖regionTrace (X := fun _ : 𝔼 ↦ F) (fun s ↦ ⟨v s, hv s⟩) (cellSites ends Lk w)
        (vacuumPart (fun s ↦ ⟨v s, hv s⟩) (Lk \ ∅) (compressMatrix (stateBox 𝔼 F) (P w)) *
          siteDiagonal (X := fun _ : 𝔼 ↦ F) (gibbsFactor (X := fun _ : 𝔼 ↦ F) (fun s x ↦ u s x) β
            (cellSites ends Lk w)))‖ := by
  set vF : 𝔼 → F := fun s ↦ ⟨v s, hv s⟩ with hvF
  have hm : matter w ∉ Lk := ((h.matter_iff (matter w) w).2 rfl).2
  set N : κ → ℝ := fun a ↦ ‖P w (ketL2 (Function.update v (matter w) a))‖ ^ 2 with hN
  have hval : regionTrace (X := fun _ : 𝔼 ↦ F) vF (cellSites ends Lk w)
        (vacuumPart vF (Lk \ ∅) (compressMatrix (stateBox 𝔼 F) (P w)) *
          siteDiagonal (X := fun _ : 𝔼 ↦ F) (gibbsFactor (X := fun _ : 𝔼 ↦ F) (fun s x ↦ u s x) β
            (cellSites ends Lk w))) =
      ((∑ a : F, N a * Real.exp (-(β * u (matter w) a)) : ℝ) : ℂ) := by
    rw [h.cellSites_eq w, regionTrace, sum_regionConfigs_singleton, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    set x := Function.update vF (matter w) a with hx
    have hvac : withVacuum vF (Lk \ ∅) x = x := funext fun s ↦ by
      by_cases hs : s ∈ Lk \ ∅
      · rw [withVacuum_of_mem hs, hx, Function.update_of_ne]
        rintro rfl
        exact hm (mem_sdiff.1 hs).1
      · rw [withVacuum_of_notMem hs]
    have hbox : stateBox 𝔼 F x = Function.update v (matter w) a := funext fun s ↦ by
      rw [stateBox_apply, hx]
      by_cases hs : s = matter w
      · rw [hs, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hs, Function.update_of_ne hs]
    rw [siteDiagonal, mul_diagonal, vacuumPart, of_apply, ite_eq_left fun _ _ ↦ rfl, hvac,
      compressMatrix_apply, hbox, prod_eq_single (matter w) (fun s _ hs ↦ by
        rw [gibbsFactor, ite_eq_right (by simpa using hs)]) (fun h0 ↦ absurd (mem_univ _) h0),
      gibbsFactor, ite_eq_left (mem_singleton_self _), hx, Function.update_self, Complex.ofReal_mul]
    congr 1
    rw [← inner_ketL2]
    change _ = ((‖P w (ketL2 (Function.update v (matter w) a))‖ ^ 2 : ℝ) : ℂ)
    have hP := h.isStarProjection w
    have h4 : P w (ketL2 (Function.update v (matter w) a)) =
        P w (P w (ketL2 (Function.update v (matter w) a))) :=
      (DFunLike.congr_fun hP.isIdempotentElem.eq _).symm
    rw [h4]
    nth_rw 1 [← hP.isSelfAdjoint.adjoint_eq]
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, ← h4]
    push_cast
    rfl
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun a _ ↦ by positivity),
    h.cellSites_eq w, prod_singleton]
  have h5 : Real.exp (-(β * e₀)) ≤ ∑ a : F, N a * Real.exp (-(β * u (matter w) a)) := by
    calc Real.exp (-(β * e₀)) ≤ (∑ a ∈ φ.support, N a) * Real.exp (-(β * e₀)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (one_le_sum_norm_sq h1 h3)
      _ = ∑ a ∈ φ.support, N a * Real.exp (-(β * e₀)) := sum_mul _ _ _
      _ ≤ ∑ a ∈ φ.support, N a * Real.exp (-(β * u (matter w) a)) := by
          refine sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
          exact neg_le_neg (mul_le_mul_of_nonneg_left (h2 a ha) h.beta_pos.le)
      _ ≤ ∑ a ∈ F, N a * Real.exp (-(β * u (matter w) a)) :=
          sum_le_sum_of_subset_of_nonneg hφF fun a _ _ ↦ by positivity
      _ = _ := (sum_coe_sort F fun a ↦ N a * Real.exp (-(β * u (matter w) a))).symm
  have h6 : ∑ x : F, Real.exp (-(β * u (matter w) x)) ≤ cm :=
    (sum_coe_sort F fun a ↦ Real.exp (-(β * u (matter w) a))).trans_le (h.matter_le w F)
  have hcm : 0 ≤ cm := (sum_nonneg fun x _ ↦ (Real.exp_pos _).le).trans h6
  calc _ ≤ cm := h6
    _ = cm * Real.exp (β * e₀) * Real.exp (-(β * e₀)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by gcongr

/-- **On a finite set of states** the restrictions of the operators satisfy the assumptions
`ManyBody.IsGaussSystem`, with constants that do not depend on this set. The set contains the vacuum
and, with a state, all states with the same energy `lvl`. -/
theorem isGaussSystem {F : Finset κ} (hv : ∀ s, v s ∈ F)
    (hF : ∀ x ∈ F, ∀ y, lvl y = lvl x → y ∈ F)
    (hφ : ∀ w, ∃ φ : κ →₀ ℂ, φ.support ⊆ F ∧ ∑ x ∈ φ.support, ‖φ x‖ ^ 2 = 1 ∧
      (∀ x ∈ φ.support, u (matter w) x ≤ e₀) ∧
        P w (∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)) =
          ∑ x ∈ φ.support, φ x • ketL2 (Function.update v (matter w) x)) (w₀ : W) :
    IsGaussSystem (X := fun _ : 𝔼 ↦ F) (fermionMatrixNet (h.order_box F)) (fun s ↦ ⟨v s, hv s⟩)
      (fun s x ↦ u s x) (fun k ↦ compressMatrix (stateBox 𝔼 F) (T k)) S β ends Lk
      (fun w A ↦ vacuumPart (fun s ↦ ⟨v s, hv s⟩) (Lk \ A) (compressMatrix (stateBox 𝔼 F) (P w)))
      (fun w ↦ regionTrace (X := fun _ : 𝔼 ↦ F) (fun s ↦ ⟨v s, hv s⟩) (cellSites ends Lk w)
        (vacuumPart (fun s ↦ ⟨v s, hv s⟩) (Lk \ ∅) (compressMatrix (stateBox 𝔼 F) (P w)) *
          siteDiagonal (X := fun _ : 𝔼 ↦ F) (gibbsFactor (X := fun _ : 𝔼 ↦ F) (fun s x ↦ u s x) β
            (cellSites ends Lk w))))
      (cm * Real.exp (β * e₀)) ε := by
  set vF : 𝔼 → F := fun s ↦ ⟨v s, hv s⟩ with hvF
  set j := stateBox 𝔼 F with hj
  have hcons : ∀ w a, ∀ x, (∀ b, j b ≠ x) → P w (ketL2 x) (j a) = 0 := fun w a x hx ↦ by
    by_contra hne
    exact hx (fun s ↦ ⟨x s, hF _ (a s).property _ (h.level_eq w _ _ hne s).symm⟩) rfl
  have hkeep : ∀ w (A : Finset 𝔼), KeepsVacuum vF (Lk \ A) (compressMatrix j (P w)) :=
    fun w A x y hxy s hs ↦ by
      have h1 := h.vacuum_iff w (j x) (j y) hxy s (mem_sdiff.1 hs).1
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact h1
  have hPh : ∀ w, (compressMatrix j (P w)).IsHermitian := fun w ↦ by
    rw [IsHermitian, conjTranspose_compressMatrix, (h.isStarProjection w).isSelfAdjoint.adjoint_eq]
  have hP2 : ∀ w, compressMatrix j (P w) * compressMatrix j (P w) = compressMatrix j (P w) :=
    fun w ↦ by
      rw [← compressMatrix_mul_of_conserve j (hcons w), (h.isStarProjection w).isIdempotentElem.eq]
  have heven : ∀ (A : Finset 𝔼), ∀ s ∈ Lk \ A, ∀ a : F, p s a = 0 := fun A s hs a ↦
    h.even_link s (mem_sdiff.1 hs).1 a
  have hPm := fun w ↦ compressMatrix_mem_fermionMatrixNet (h.order_box F) (h.proj_mem w)
  exact
  { isTraceNet := isTraceNet_fermionMatrixNet
    diagonal_mem := fun s g ↦ diagonal_mem_fermionMatrixNet s g
    term_mem := fun k ↦ compressMatrix_mem_fermionMatrixNet (h.order_box F) (h.term_mem k)
    isHermitian_term := fun k ↦ by
      rw [IsHermitian, conjTranspose_compressMatrix, (h.isSelfAdjoint_term k).adjoint_eq]
    nonempty_term := h.nonempty_term
    beta_nonneg := h.beta_pos.le
    nonempty_ends := h.nonempty_ends
    ends_matter := fun s hs ↦ by
      obtain ⟨w, hw⟩ := h.nonempty_ends s
      have h1 := (h.matter_iff s w).1 ⟨hw, hs⟩
      refine ⟨w, ext fun w' ↦ ⟨fun hw' ↦ ?_, fun hw' ↦ ?_⟩⟩
      · exact mem_singleton.2 (h.matter_injective (((h.matter_iff s w').1 ⟨hw', hs⟩).symm.trans h1))
      · rwa [mem_singleton.1 hw']
    gauss_mem := fun w A ↦ by
      have h1 := vacuumPart_mem vF (heven A) (hPm w)
      refine (fermionMatrixNet (h.order_box F)).mono (fun s hs ↦ ?_) h1
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hs
      refine mem_filter.2 ⟨mem_univ s, (mem_filter.1 h2).2, fun h4 ↦ ?_⟩
      by_contra h5
      exact h3 (mem_sdiff.2 ⟨h4, h5⟩)
    gauss_congr := fun w A A' hAA ↦ by
      rw [vacuumPart_inter vF (heven A) (hPm w), vacuumPart_inter vF (heven A') (hPm w)]
      congr 1
      ext s
      rw [mem_inter, mem_inter]
      refine and_congr_left fun h3 ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
        exact mem_sdiff.2 ⟨h1, fun h4 ↦ h2 ((hAA s h1 (mem_filter.1 h3).2).2 h4)⟩
      · obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
        exact mem_sdiff.2 ⟨h1, fun h4 ↦ h2 ((hAA s h1 (mem_filter.1 h3).2).1 h4)⟩
    gauss_vacuum := fun w A ↦ by
      have h0 : Lk \ univ = ∅ := sdiff_eq_empty_iff_subset.2 (subset_univ _)
      have h1 : vacuumPart vF (Lk \ univ) (compressMatrix j (P w)) = compressMatrix j (P w) := by
        rw [h0, vacuumPart_empty]
      exact (congrArg (· * _) h1).trans (mul_siteDiagonal_vacuumFactor vF (hkeep w A))
    gauss_commute := fun w w' A ↦ by
      rw [Commute, SemiconjBy, ← vacuumPart_mul vF (hkeep w A), ← vacuumPart_mul vF (hkeep w' A),
        ← compressMatrix_mul_of_conserve j (hcons w), ← compressMatrix_mul_of_conserve j (hcons w'),
        (h.commute_proj w w').eq]
    norm_gauss_le := fun w A ↦ by
      refine IsStarProjection.norm_le _ ⟨?_, ?_⟩
      · rw [IsIdempotentElem, ← vacuumPart_mul vF (hkeep w A), hP2]
      · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_vacuumPart, (hPh w).eq]
    weight_eq := fun w ↦ rfl
    weight_le := fun w ↦ by
      obtain ⟨φ, hφF, h1, h2, h3⟩ := hφ w
      exact h.weight_le_box hv w hφF h1 h2 h3
    one_le := h.one_le_const w₀
    vacuum_energy := h.vacuum_energy
    excited_le := fun s hs ↦ by
      refine le_trans (le_of_eq ?_) (h.excited_le s hs F)
      refine sum_bij (fun x _ ↦ (x : κ)) (fun x hx ↦ ?_) (fun x _ y _ hxy ↦ Subtype.ext hxy)
        (fun x hx ↦ ?_) fun x _ ↦ rfl
      · exact mem_erase.2 ⟨fun h4 ↦ (mem_erase.1 hx).1 (Subtype.ext h4), x.property⟩
      · obtain ⟨h4, h5⟩ := mem_erase.1 hx
        exact ⟨⟨x, h5⟩, mem_erase.2 ⟨fun h6 ↦ h4 (congrArg Subtype.val h6), mem_univ _⟩, rfl⟩
    excited_le_one := h.excited_le_one }

/-! ### The Gibbs state -/

omit h [DecidableEq κ] in
/-- **The weight outside finitely many states goes to zero.** -/
theorem tendsto_tail {η : Type*} {ψ : η → ConfigL2 𝔼 κ} {q : η → ℝ} (hψ : ∀ k, ‖ψ k‖ = 1)
    (hq0 : ∀ k, 0 ≤ q k) (hq : Summable q) {F : ℕ → Finset κ} (hF : ∀ x, ∀ᶠ c in atTop, x ∈ F c) :
    Tendsto (fun c ↦ ∑' k, q k * (1 - ∑ a, ‖ψ k (stateBox 𝔼 (F c) a)‖ ^ 2)) atTop (𝓝 0) := by
  classical
  have hs : ∀ k, HasSum (fun x ↦ ‖ψ k x‖ ^ 2) 1 := fun k ↦ by
    have h1 := lp.hasSum_norm (p := 2) (by norm_num) (ψ k)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hψ, one_pow] at h1
    exact h1
  have hle : ∀ c k, ∑ a, ‖ψ k (stateBox 𝔼 (F c) a)‖ ^ 2 ≤ 1 := fun c k ↦ by
    rw [← sum_map univ (stateBox 𝔼 (F c)) fun x ↦ ‖ψ k x‖ ^ 2]
    exact sum_le_hasSum _ (fun x _ ↦ sq_nonneg _) (hs k)
  have hnn : ∀ c k, 0 ≤ ∑ a, ‖ψ k (stateBox 𝔼 (F c) a)‖ ^ 2 := fun c k ↦
    sum_nonneg fun a _ ↦ sq_nonneg _
  rw [← tsum_zero (α := ℝ) (β := η)]
  refine tendsto_tsum_of_dominated_convergence (bound := q) hq (fun k ↦ ?_)
    (Eventually.of_forall fun c k ↦ ?_)
  · have h1 : Tendsto (fun c ↦ univ.map (stateBox 𝔼 (F c))) atTop atTop := by
      refine tendsto_atTop.2 fun A ↦ ?_
      have h2 : ∀ᶠ c in atTop, ∀ x ∈ A, ∀ s : 𝔼, x s ∈ F c := by
        rw [eventually_all_finset]
        exact fun x _ ↦ eventually_all.2 fun s ↦ hF (x s)
      filter_upwards [h2] with c hc x hx
      exact mem_map.2 ⟨fun s ↦ ⟨x s, hc x hx s⟩, mem_univ _, rfl⟩
    have h3 : Tendsto (fun c ↦ ∑ a, ‖ψ k (stateBox 𝔼 (F c) a)‖ ^ 2) atTop (𝓝 1) := by
      refine ((hs k).comp h1).congr fun c ↦ ?_
      exact sum_map univ (stateBox 𝔼 (F c)) fun x ↦ ‖ψ k x‖ ^ 2
    have h4 := (tendsto_const_nhds (x := q k)).mul (h3.const_sub 1)
    rwa [sub_self, mul_zero] at h4
  · rw [Real.norm_of_nonneg (mul_nonneg (hq0 k) (sub_nonneg.2 (hle c k)))]
    exact mul_le_of_le_one_right (hq0 k) (by linarith [hnn c k])

omit h [Fintype W] in
/-- The product of the operators of all cells, as a product over a list. -/
theorem cellProduct_univ_eq {X : 𝔼 → Type*} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [Fintype W] {gp : W → Finset 𝔼 → Matrix (∀ s, X s) (∀ s, X s) ℂ}
    (hc : ∀ w w' F, Commute (gp w F) (gp w' F)) (F : Finset 𝔼) :
    IsGaussSystem.cellProduct gp hc univ F =
      ((univ : Finset W).toList.map fun w ↦ gp w F).prod := by
  have h1 : ∀ (m : Multiset W) (L : List W) (hm : m = L) (hc'),
      (m.map fun w ↦ gp w F).noncommProd hc' = (L.map fun w ↦ gp w F).prod := by
    rintro _ L rfl hc'
    exact Multiset.noncommProd_coe _ _
  rw [IsGaussSystem.cellProduct, Finset.noncommProd]
  exact h1 _ _ (coe_toList univ).symm _

variable {η : Type*} {ψ : η → ConfigL2 𝔼 κ} {lam q : η → ℝ} {Z : ℝ}

/-- **Decay of correlations at high temperature.** Let `ρ = ∑_k q_k |ψ_k⟩⟨ψ_k|` be the Gibbs state
of `H = ∑_s u_s + ∑_k T_k` at the inverse temperature `β` on the vectors that all projections fix.
Let the terms and the excited states of the links be small in the sense of `hK` and `hV`, and let
`A i`, `i = 0, 1`, be even operators in the regions `R i`. Then

`|ρ(A₀ A₁) - ρ(A₀) ρ(A₁)| ≤ C ‖A₀‖ ‖A₁‖ e^{-ℓ}`

with `ℓ` the distance of the cells of the regions, and `C` a function of the sizes of the regions
and of the constants of the matter. The function `d` stands for the distance to the cells of the
second region. -/
theorem norm_covariance_le
    (hψ : IsThermalFamily (fun x : 𝔼 → κ ↦ ∑ s, u s (x s)) (∑ k, T k) β ψ lam q Z)
    (hψP : ∀ k w, P w (ψ k) = ψ k)
    (hψc : ∀ x, (∀ w, P w x = x) → HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hK : ∀ w, ∑ k with w ∈ (S k).biUnion ends, (Real.exp (β * ‖T k‖) - 1) * 2 ^ #(S k) *
      (cm * Real.exp (β * e₀)) ^ #((S k).biUnion ends) *
        Real.exp (4 * #((S k).biUnion ends)) ≤ 1 / 64)
    (hV : ∀ w, ∑ s with w ∈ ends s, ε * (cm * Real.exp (β * e₀)) ^ #(ends s) *
      Real.exp (4 * #(ends s)) ≤ 1 / 64)
    {A : Fin 2 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : Fin 2 → Finset 𝔼}
    (hA : ∀ i, A i ∈ fermionRegion p r (R i)) (hR : Disjoint (R 0) (R 1))
    (hR0 : ∀ i, (R i).Nonempty) {d : W → ℕ} {ℓ : ℕ}
    (hd : ∀ γ, IsGapless d (polymerCells ends S R γ))
    (hd0 : ∀ w ∈ (R 1).biUnion ends, d w = 0) (hd1 : ∀ w ∈ (R 0).biUnion ends, ℓ ≤ d w)
    {x₀₁ x₀ x₁ : ℂ} (h₀₁ : HasSum (fun k ↦ (q k : ℂ) * ⟪ψ k, (A 0 * A 1) (ψ k)⟫_ℂ) x₀₁)
    (h₀ : HasSum (fun k ↦ (q k : ℂ) * ⟪ψ k, A 0 (ψ k)⟫_ℂ) x₀)
    (h₁ : HasSum (fun k ↦ (q k : ℂ) * ⟪ψ k, A 1 (ψ k)⟫_ℂ) x₁) :
    ‖x₀₁ - x₀ * x₁‖ ≤ covarianceConst (cm * Real.exp (β * e₀)) #(R 0) #((R 0).biUnion ends) #(R 1)
      #((R 1).biUnion ends) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) := by
  classical
  obtain ⟨w₀, -⟩ : ((R 0).biUnion ends).Nonempty := by
    obtain ⟨s, hs⟩ := hR0 0
    obtain ⟨w, hw⟩ := h.nonempty_ends s
    exact ⟨w, mem_biUnion.2 ⟨s, hs, hw⟩⟩
  -- the states with a bounded energy
  choose φ hφ1 hφ2 hφ3 using h.exists_fixed
  set F : ℕ → Finset κ := fun c ↦ (h.finite_level c).toFinset with hFdef
  have hmemF : ∀ x c, x ∈ F c ↔ lvl x ≤ c := fun x c ↦ by simp [hFdef]
  have hFe : ∀ x, ∀ᶠ c : ℕ in atTop, x ∈ F c := fun x ↦ by
    simp only [hmemF]
    exact tendsto_natCast_atTop_atTop.eventually_ge_atTop (lvl x)
  have hFcl : ∀ c, ∀ x ∈ F c, ∀ y, lvl y = lvl x → y ∈ F c := fun c x hx y hy ↦
    (hmemF y c).2 (hy.trans_le ((hmemF x c).1 hx))
  have hgood : ∀ᶠ c : ℕ in atTop, (∀ s, v s ∈ F c) ∧ ∀ w, (φ w).support ⊆ F c := by
    refine (eventually_all.2 fun s ↦ hFe (v s)).and (eventually_all.2 fun w ↦ ?_)
    have h1 : ∀ᶠ c in atTop, ∀ x ∈ (φ w).support, x ∈ F c :=
      (eventually_all_finset _).2 fun x _ ↦ hFe x
    exact h1
  have htail := tendsto_tail (F := F) hψ.orthonormal.1 (fun k ↦ (hψ.weight_pos k).le)
    hψ.hasSum.summable hFe
  have hu : ∀ x : 𝔼 → κ, 0 ≤ ∑ s, u s (x s) := fun x ↦ sum_nonneg fun s _ ↦ h.nonneg s _
  have hTsum : IsSelfAdjoint (∑ k, T k) := isSelfAdjoint_sum _ fun k _ ↦ h.isSelfAdjoint_term k
  -- the estimate for finitely many states, up to an error
  set K := covarianceConst (cm * Real.exp (β * e₀)) #(R 0) #((R 0).biUnion ends) #(R 1)
      #((R 1).biUnion ends) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) with hKdef
  have key : ∀ δ > 0, ∃ y₀₁ y₀ y₁ : ℂ, ‖y₀₁ - y₀ * y₁‖ ≤ K ∧ ‖x₀₁ - y₀₁‖ ≤ δ ∧ ‖x₀ - y₀‖ ≤ δ ∧
      ‖x₁ - y₁‖ ≤ δ := by
    intro δ hδ
    -- a small weight outside
    set M := ‖A 0 * A 1‖ + ‖A 0‖ + ‖A 1‖ with hM
    have hf : Tendsto (fun t : ℝ ↦ 2 * M * √(2 * t + β * ‖∑ k, T k‖ * √t)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ ↦ 2 * M * √(2 * t + β * ‖∑ k, T k‖ * √t) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [mul_zero, Real.sqrt_zero, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht0, ht1⟩, htδ⟩ : ∃ t : ℝ, (0 < t ∧ t < 1) ∧
        2 * M * √(2 * t + β * ‖∑ k, T k‖ * √t) ≤ δ :=
      ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).and
        (hf.eventually (ge_mem_nhds hδ))).exists
    obtain ⟨c, ⟨hv, hφ⟩, hct⟩ := (hgood.and (htail.eventually (ge_mem_nhds ht0))).exists
    have hsys := h.isGaussSystem hv (hFcl c)
      (fun w ↦ ⟨φ w, hφ w, hφ1 w, hφ2 w, hφ3 w⟩) w₀
    set j := stateBox 𝔼 (F c) with hj
    set vF : 𝔼 → F c := fun s ↦ ⟨v s, hv s⟩ with hvF
    -- the projection
    have hcons : ∀ w a, ∀ x, (∀ b, j b ≠ x) → P w (ketL2 x) (j a) = 0 := fun w a x hx ↦ by
      by_contra hne
      exact hx (fun s ↦ ⟨x s, hFcl c _ (a s).property _ (h.level_eq w _ _ hne s).symm⟩) rfl
    have hPs : ∀ w, IsSelfAdjoint (P w) := fun w ↦ (h.isStarProjection w).isSelfAdjoint
    have hherm : ∀ {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, IsSelfAdjoint X →
        (compressMatrix j X).IsHermitian := fun hX ↦ by
      rw [IsHermitian, conjTranspose_compressMatrix, hX.adjoint_eq]
    set O : W → Matrix (𝔼 → F c) (𝔼 → F c) ℂ := fun w ↦ compressMatrix j (P w) with hO
    have hO2 : ∀ w, O w * O w = O w := fun w ↦ by
      rw [hO]
      dsimp only
      rw [← compressMatrix_mul_of_conserve j (hcons w), (h.isStarProjection w).isIdempotentElem.eq]
    have hOc : ∀ w w', Commute (O w) (O w') := fun w w' ↦
      commute_compressMatrix_of_conserve j (hcons w) (hPs w) (hPs w') (h.commute_proj w w')
    obtain ⟨hPh, hP2, hPl⟩ := list_prod_projections (fun w ↦ hherm (hPs w)) hO2 hOc
      (univ : Finset W).toList
    set PP := ((univ : Finset W).toList.map O).prod with hPP
    have hcell : IsGaussSystem.cellProduct (X := fun _ : 𝔼 ↦ F c)
        (fun w A ↦ vacuumPart vF (Lk \ A) (compressMatrix j (P w))) hsys.gauss_commute univ univ =
          PP := by
      rw [cellProduct_univ_eq (X := fun _ : 𝔼 ↦ F c), hPP]
      congr 1
      refine List.map_congr_left fun w _ ↦ ?_
      have h0 : Lk \ univ = ∅ := sdiff_eq_empty_iff_subset.2 (subset_univ _)
      rw [h0, vacuumPart_empty]
    -- the Hamiltonian
    set H : Matrix (𝔼 → F c) (𝔼 → F c) ℂ :=
      siteEnergyMatrix (X := fun _ : 𝔼 ↦ F c) (fun s x ↦ u s x) univ +
        ∑ k, compressMatrix j (T k) with hH
    have hHe : H = diagonal (fun a ↦ ((∑ s, u s (j a s) : ℝ) : ℂ)) +
        compressMatrix j (∑ k, T k) := by
      rw [hH, compressMatrix_sum]
      rfl
    have hHh : H.IsHermitian := by
      rw [hHe]
      refine IsHermitian.add ?_ (hherm hTsum)
      exact isHermitian_siteEnergyMatrix (X := fun _ : 𝔼 ↦ F c) (u := fun s x ↦ u s x) univ
    have hPcomm : ∀ {X : Matrix (𝔼 → F c) (𝔼 → F c) ℂ}, (∀ w, Commute (O w) X) → Commute PP X :=
      fun {X} hX ↦ Commute.list_prod_left _ _ fun N hN ↦ by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hN
        exact hX w
    have hPH : Commute PP H := by
      rw [hHe]
      refine Commute.add_right (hPcomm fun w ↦ commute_diagonal_of_forall fun x y hxy ↦ ?_)
        (hPcomm fun w ↦ commute_compressMatrix_of_conserve j (hcons w) (hPs w) hTsum
          (Commute.sum_right _ _ _ fun k _ ↦ h.commute_term w k))
      have h1 : ∀ s, u s (j x s) = u s (j y s) := h.energy_eq w (j x) (j y) hxy
      simp only [h1]
    have hfix : ∀ k, PP *ᵥ (fun a ↦ ψ k (j a)) = fun a ↦ ψ k (j a) := fun k ↦
      list_prod_mulVec (fun w ↦ by
        rw [hO]
        dsimp only
        rw [compressMatrix_mulVec_of_conserve j (hcons w), hψP]) _
    have hfix' : ∀ g : (𝔼 → F c) → ℂ, PP *ᵥ g = g → ∀ w, P w (finiteL2 j g) = finiteL2 j g :=
      fun g hg w ↦ apply_finiteL2_of_conserve j (fun a x hx h0 ↦
        hx (fun s ↦ ⟨x s, hFcl c _ (a s).property _ (h.level_eq w _ _ h0 s)⟩) rfl) (by
          rw [← hg, mulVec_mulVec]
          exact congrArg (· *ᵥ g) (hPl w (mem_toList.2 (mem_univ w))))
    obtain ⟨-, hdist⟩ := hψ.norm_expectation_sub_trace_le hu hTsum h.beta_pos j hHe hHh hPh hP2 hPH
      hfix (fun g hg ↦ hψc _ (hfix' g hg)) ht0 ht1 hct
    -- the traces
    have htr : ∀ B : Matrix (𝔼 → F c) (𝔼 → F c) ℂ, hsys.gaussTrace B =
        (PP * NormedSpace.exp (-(β • H)) * B).trace := fun B ↦ by
      rw [IsGaussSystem.gaussTrace, hcell, mul_assoc]
    set Z₀ := (PP * NormedSpace.exp (-(β • H))).trace with hZ₀
    have hZ1 : hsys.gaussTrace 1 = Z₀ := by rw [htr, mul_one]
    have hy : ∀ B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
        (Z₀⁻¹ • (PP * NormedSpace.exp (-(β • H))) * compressMatrix j B).trace =
          Z₀⁻¹ * hsys.gaussTrace (compressMatrix j B) := fun B ↦ by
      rw [htr, smul_mul_assoc, trace_smul, smul_eq_mul]
    have hδB : ∀ B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, ‖B‖ ≤ M →
        2 * ‖B‖ * √(2 * t + β * ‖∑ k, T k‖ * √t) ≤ δ := fun B hB ↦
      le_trans (by gcongr) htδ
    have hn01 := norm_nonneg (A 0 * A 1)
    have hn0 := norm_nonneg (A 0)
    have hn1 := norm_nonneg (A 1)
    refine ⟨Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 0 * A 1)),
      Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 0)),
      Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 1)), ?_, ?_, ?_, ?_⟩
    swap
    · rw [← hy]
      exact (hdist _ h₀₁).trans (hδB _ (by linarith))
    swap
    · rw [← hy]
      exact (hdist _ h₀).trans (hδB _ (by linarith))
    swap
    · rw [← hy]
      exact (hdist _ h₁).trans (hδB _ (by linarith))
    have hmul : compressMatrix j (A 0 * A 1) = compressMatrix j (A 0) * compressMatrix j (A 1) :=
      (FluxTail.isSiteNet_fermionNet h.order).compressMatrix_mul hR (hA 0) (hA 1) fun _ ↦ F c
    have hK' : ∀ w, ∑ k with w ∈ (S k).biUnion ends,
        (Real.exp (β * ‖compressMatrix j (T k)‖) - 1) * 2 ^ #(S k) *
          (cm * Real.exp (β * e₀)) ^ #((S k).biUnion ends) *
            Real.exp (4 * #((S k).biUnion ends)) ≤ 1 / 64 := fun w ↦ by
      refine (sum_le_sum fun k _ ↦ ?_).trans (hK w)
      have h1 : Real.exp (β * ‖compressMatrix j (T k)‖) ≤ Real.exp (β * ‖T k‖) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (norm_compressMatrix_le j _) h.beta_pos.le)
      have h2 := zero_le_one.trans (h.one_le_const w₀)
      gcongr
    obtain ⟨hne, hcov⟩ := hsys.norm_covariance_le (A := fun i ↦ compressMatrix j (A i)) (R := R)
      (fun i ↦ compressMatrix_mem_fermionMatrixNet (h.order_box (F c)) (hA i)) hR hR0
      h.excited_nonneg hK' hV hd hd0 hd1
    rw [hZ1] at hne hcov
    have h1 : Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 0 * A 1)) -
        Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 0)) *
          (Z₀⁻¹ * hsys.gaussTrace (compressMatrix j (A 1))) =
        (hsys.gaussTrace (compressMatrix j (A 0) * compressMatrix j (A 1)) * Z₀ -
          hsys.gaussTrace (compressMatrix j (A 0)) * hsys.gaussTrace (compressMatrix j (A 1))) /
            Z₀ ^ 2 := by
      rw [hmul]
      field_simp
    have hZn : 0 < ‖Z₀‖ := norm_pos_iff.2 hne
    rw [h1, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    refine hcov.trans ?_
    have hc0 : 0 ≤ covarianceConst (cm * Real.exp (β * e₀)) #(R 0) #((R 0).biUnion ends) #(R 1)
        #((R 1).biUnion ends) := by
      have h2 := zero_le_one.trans (h.one_le_const w₀)
      rw [covarianceConst, sourceCost, sourceCost]
      positivity
    rw [hKdef]
    gcongr
    exacts [norm_compressMatrix_le j _, norm_compressMatrix_le j _]
  -- the limit
  choose y₀₁ y₀ y₁ hy1 hy2 hy3 hy4 using fun n : ℕ ↦ key (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim : ∀ {x : ℂ} {y : ℕ → ℂ}, (∀ n : ℕ, ‖x - y n‖ ≤ 1 / ((n : ℝ) + 1)) →
      Tendsto y atTop (𝓝 x) := fun {x y} hxy ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [norm_sub_rev]
    exact hxy n
  exact le_of_tendsto ((hlim hy2).sub ((hlim hy3).mul (hlim hy4))).norm
    (Eventually.of_forall hy1)

end GaussLattice

end ProductVacuum

end LGT

end
