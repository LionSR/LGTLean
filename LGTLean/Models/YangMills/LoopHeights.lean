/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VacuumCorrelation

/-!
# The heights raised by Wilson loops and by functions of the electric fields

The theorems on the correlation functions `ω(A τ_t(B))` of the vacuum on a finite register
(`LGTLean.Models.YangMills.VacuumCorrelation`) assume that the adjoint of `A` raises the heights of
the links by at most a number `j`, here `LGT.RaisesHeights f j A†`. We prove this for the operators
of a gauge theory:

* a product of link variables along a path raises the height of a link by at most the number of its
  visits, and so does a Wilson loop (`LGT.YangMills.IsLinkBasis.raisesHeights_lineOperator`,
  `LGT.YangMills.IsLinkBasis.raisesHeights_star_loopOperator`); the bound `j` is at most the length
  of the path, and `j = 1` for a path that visits no link twice;
* a function of the electric fields, an operator that is diagonal in the configurations, does not
  raise the heights (`LGT.raisesHeights_star_of_diagonal`);
* the numbers add for products, and sums and multiples keep them (`LGT.RaisesHeights.mul`,
  `LGT.RaisesHeights.add`, `LGT.RaisesHeights.smul`).

`LGT.YangMills.IsLinkBasis.exists_register_loopCorrelation` is the theorem for the correlation
functions of two Wilson loops, without an assumption on the heights. Strong coupling is a
hypothesis, and the preparation of the ground vector of the register is not included.
-/

open ManyBody MeasureTheory
open scoped Matrix InnerProductSpace lp

noncomputable section

namespace LGT

section Heights

variable {𝔼 κ : Type*} {f : κ → ℕ} {i j : ℕ} {A B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

variable (f) in
/-- **The operator raises the heights of the links by at most `j`**, on every finite set of
links. -/
def RaisesHeights (j : ℕ) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ (Λ : Finset 𝔼) (M : ℕ), ∀ ψ ∈ registerSpace (fun _ ↦ f) Λ M,
    A ψ ∈ registerSpace (fun _ ↦ f) Λ (M + j)

namespace RaisesHeights

theorem mono (h : RaisesHeights f i A) (hij : i ≤ j) : RaisesHeights f j A := fun Λ M ψ hψ ↦
  registerSpace_mono _ Λ (Nat.add_le_add_left hij M) (h Λ M ψ hψ)

theorem add (h : RaisesHeights f j A) (h' : RaisesHeights f j B) : RaisesHeights f j (A + B) :=
  fun Λ M ψ hψ ↦ Submodule.add_mem _ (h Λ M ψ hψ) (h' Λ M ψ hψ)

theorem smul (h : RaisesHeights f j A) (z : ℂ) : RaisesHeights f j (z • A) :=
  fun Λ M ψ hψ ↦ Submodule.smul_mem _ z (h Λ M ψ hψ)

theorem mul (h : RaisesHeights f i A) (h' : RaisesHeights f j B) :
    RaisesHeights f (i + j) (A * B) := fun Λ M ψ hψ ↦ by
  have h1 := h Λ (M + j) _ (h' Λ M ψ hψ)
  rwa [add_assoc, add_comm j] at h1

theorem sum {ι : Type*} (s : Finset ι) {A : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (h : ∀ i ∈ s, RaisesHeights f j (A i)) : RaisesHeights f j (∑ i ∈ s, A i) := fun Λ M ψ hψ ↦ by
  rw [sum_apply]
  exact Submodule.sum_mem _ fun i hi ↦ h i hi Λ M ψ hψ

/-- An operator that raises the height of every link by at most `j`. -/
theorem of_forall (h : ∀ (x : 𝔼) (M : ℕ), ∀ ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f (k x) ≤ M,
    A ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f (k x) ≤ M + j) : RaisesHeights f j A := fun Λ M ψ hψ ↦ by
  rw [← iInf_cutoffSpace_eq_registerSpace, Submodule.mem_iInf] at hψ ⊢
  exact fun x ↦ h x M ψ (hψ x)

end RaisesHeights

/-- **A function of the electric fields does not raise the heights**, and neither does its adjoint:
this holds for every bounded operator that multiplies the components in the configurations by
numbers `g k`. -/
theorem raisesHeights_star_of_diagonal {g : (𝔼 → κ) → ℂ} (hA : ∀ ψ k, A ψ k = g k * ψ k) :
    RaisesHeights f 0 A ∧ RaisesHeights f 0 (star A) := by
  have hstar : ∀ ψ k, (star A) ψ k = star (g k) * ψ k := fun ψ k ↦ by
    have h1 : A (ketL2 k) = g k • ketL2 k := lp.ext (funext fun k' ↦ by
      classical
      rw [hA, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero])
    rw [← inner_ketL2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      h1, inner_smul_left, inner_ketL2]
    rfl
  have key : ∀ {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : (𝔼 → κ) → ℂ},
      (∀ ψ k, A ψ k = g k * ψ k) → RaisesHeights f 0 A := fun hA Λ M ψ hψ k hk ↦ by
    rw [hA, hψ k hk, mul_zero]
  exact ⟨key hA, key hstar⟩

end Heights

namespace YangMills

open RepFunctions

theorem count_map_fst_reverseSteps {𝔼 : Type*} [DecidableEq 𝔼] (l : List (𝔼 × Bool))
    (x : 𝔼) :
    ((reverseSteps l).map Prod.fst).count x = (l.map Prod.fst).count x := by
  rw [reverseSteps, List.map_reverse, List.count_reverse, List.map_map]
  rfl

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {𝔼 : Type*}
  {f : κ → ℕ} (hb : IsLinkBasis μ hD hU T b ev o c)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))

section Loops

variable [DecidableEq 𝔼]
include h

/-- **A product of link variables** raises the height of a link by at most the number of its visits:
by at most `j` if the path visits no link more than `j` times. -/
theorem IsLinkBasis.raisesHeights_lineOperator {l : List (𝔼 × Bool)} {j : ℕ}
    (hl : ∀ x, (l.map Prod.fst).count x ≤ j) (i i' : n) :
    RaisesHeights f j (hb.lineOperator l i i') := .of_forall fun x M ψ hψ ↦ by
  rw [hb.lineOperator_eq h]
  exact extendL2_mem_cutoffSpace
    (isL2Bounded_entry (h.isAdjoint_loopMatrix l) (h.loopMatrixRev_mul l) i i')
    (fun k hk k' hk' ↦ (((h.raisesBy_loopMatrix l x i i').mono (hl x)) k k' hk').trans
      (Nat.add_le_add_right hk j)) hψ

/-- **A Wilson loop** raises the heights by at most the number of visits of a link. -/
theorem IsLinkBasis.raisesHeights_loopOperator {l : List (𝔼 × Bool)} {j : ℕ}
    (hl : ∀ x, (l.map Prod.fst).count x ≤ j) : RaisesHeights f j (hb.loopOperator l) :=
  .sum _ fun i _ ↦ hb.raisesHeights_lineOperator h hl i i

/-- **The adjoint of a Wilson loop** raises the heights by at most the number of visits of a
link. -/
theorem IsLinkBasis.raisesHeights_star_loopOperator {l : List (𝔼 × Bool)} {j : ℕ}
    (hl : ∀ x, (l.map Prod.fst).count x ≤ j) : RaisesHeights f j (star (hb.loopOperator l)) := by
  rw [hb.star_loopOperator]
  exact hb.raisesHeights_loopOperator h fun x ↦ (count_map_fst_reverseSteps l x).trans_le (hl x)

omit [DecidableEq 𝔼] in
/-- The adjoint of a product of `j` link variables raises the heights by at most `j`. -/
theorem IsLinkBasis.raisesHeights_star_lineOperator (l : List (𝔼 × Bool)) (i i' : n) :
    RaisesHeights f l.length (star (hb.lineOperator l i i')) := by
  classical
  have h1 : star (hb.lineOperator l i i') = hb.lineOperator (reverseSteps l) i' i :=
    congrFun (congrFun (hb.conjTranspose_lineOperator l) i') i
  rw [h1]
  refine hb.raisesHeights_lineOperator h (fun x ↦ ?_) i' i
  rw [count_map_fst_reverseSteps]
  exact (List.count_le_length).trans_eq (List.length_map _)

end Loops

section Correlation

variable {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}

/-- A Wilson loop as an element of the quasi-local algebra. -/
def IsLinkBasis.quasiLocalLoop [DecidableEq 𝔼] (l : List (𝔼 × Bool)) :
    quasiLocalStarAlgebra 𝔼 κ :=
  ⟨hb.loopOperator l, (configNet 𝔼 κ).region_le_quasiLocal (l.map Prod.fst).toFinset
    (hb.loopOperator_mem fun _ ht ↦ List.mem_toFinset.2 (List.mem_map_of_mem ht))⟩

include h in
/-- **Real-time correlation functions of two Wilson loops in the interacting vacuum, on a finite
register.** This is `LGT.YangMills.IsLinkBasis.exists_register_vacuumCorrelation` for the operators
`A = tr U_l` and `B = tr U_{l'}`, for all lists of steps `l`, `l'` on links at distance at most `r`
from the origin of which the first visits no link more than `j` times. There is no assumption on the
heights that the operators raise. -/
theorem IsLinkBasis.exists_register_loopCorrelation {hb : IsLinkBasis μ hD hU T b ev o c}
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) (hfo : f o = 0)
    (hfin : ∀ N, {k | f k ≤ N}.Finite) (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (r j : ℕ) :
    ∃ (L N M : ℕ) (s : LinkCutoff o) (χ : _) (E₀ : ℝ), (∀ k, k ∈ s.val ↔ f k ≤ N) ∧ N + j ≤ M ∧
      IsCutoffVacuum T b a β L s.val χ E₀ ∧
      ∀ l l' : List (IntLink d × Bool), (∀ x ∈ l, linkDistance 0 x.1 ≤ r) →
        (∀ x ∈ l', linkDistance 0 x.1 ≤ r) → (∀ x, (l.map Prod.fst).count x ≤ j) →
          ∀ t : ℝ, |t| ≤ T₀ →
            ‖infiniteVolumeState T b o a β (hb.loopOperator l *
                (hb.infiniteVolumeDynamics d a β t (hb.quasiLocalLoop l')).val) -
              ⟪hb.boxRegisterFlow d a f β L M t ((star (hb.loopOperator l)) (boxVector L s χ)),
                hb.loopOperator l' (hb.boxRegisterFlow d a f β L M t (boxVector L s χ))⟫_ℂ‖ ≤
              ε * (‖hb.loopOperator l‖ * ‖hb.loopOperator l'‖) := by
  obtain ⟨L, N, M, s, χ, E₀, h1, h2, h3, h4⟩ :=
    hb.exists_register_vacuumCorrelation hs h hfo hfin T₀ hε r j
  refine ⟨L, N, M, s, χ, E₀, h1, h2, h3, fun l l' hl hl' hj t ht ↦ ?_⟩
  refine h4 ((l ++ l').map Prod.fst).toFinset (fun x hx ↦ ?_) (hb.quasiLocalLoop l)
    (hb.quasiLocalLoop l') (hb.loopOperator_mem fun x hx ↦ ?_) (hb.loopOperator_mem fun x hx ↦ ?_)
    (fun M ↦ hb.raisesHeights_star_loopOperator h hj _ M) t ht
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact (List.mem_append.1 hy).elim (hl y) (hl' y)
  · exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_append_left _ hx))
  · exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_append_right _ hx))

end Correlation

end YangMills

end LGT

end
