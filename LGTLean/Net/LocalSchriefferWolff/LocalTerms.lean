/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GeneratedNet
import LGTLean.Net.LocalSchriefferWolff.Family
import LGTLean.Net.LocalSchriefferWolff.SeveralCharges
import LGTLean.Net.MatrixNet
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The effective Hamiltonian for a finite family of local terms

Let `N` be a self-adjoint element with `exp (2 π i N) = 1`, so with integer spectrum, that acts on
every region through an element of the region (`ManyBody.IsLocallyGenerated`), and let `h_i` be
finitely many terms with supports `T_i` and
`Σ_{i : x ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every site `x`. With
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, `0 ≤ κ' < κ₀`, `n ≥ 1` and `λ ≥ n λ₁` there is a unitary `Y` with
```
Y (λ N + Σ_i h_i) Y* = λ N + D̂ + V̂,    [N, D̂_Z] = 0,
‖V̂‖_{κ'} ≤ 2^{-n} · 2 J,    ‖D̂ - 𝒟(H)‖_{κ'} ≤ (λ₁ / λ) J,
‖Y X Y* - X‖ ≤ (λ₁ / λ) e^{(κ₀ - κ') |S|} ‖X‖    for X ∈ 𝔄(S),
```
where `𝒟` is the average over the period of `N`, and the dressed charge `N̂ = Y* N Y` satisfies
```
‖N̂ - N‖ ≤ 6 J |V| / λ,    ‖τ_t(N̂) - N̂‖ ≤ 2^{-n} (4 J + 12 J² |t|) |V| / λ
```
(`ManyBody.IsEffectiveHamiltonian`, `ManyBody.exists_isEffectiveHamiltonian`). No bound contains
the norm of `N` or of its local parts. The charge `N` itself changes by at most `2 J |V| / λ` at all
times, by the conservation of the energy (`ManyBody.norm_flow_charge_sub_le_of_terms`).

This is `ManyBody.CommutatorSolution.exists_unitary` with the hypotheses in the form in which they
are checked for a lattice model. For a system with finite-dimensional sites and a leading term that
is diagonal in the product basis, `N = Σ_v m_v(x_v)` with integers `m_v(a)`, the hypotheses on `N`
hold (`ManyBody.exists_isEffectiveHamiltonian_diagonal`), and `𝒟` keeps the matrix elements between
configurations of the same charge and removes all others (`ManyBody.average_intDiagonal`).

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `thm: mainstatic`, lines 785–811, and `thm: conservation d`, line 823. The
bounds on the dressed charge without the norm of `N` are not in the source.

## Main definitions

* `LGT.energyScale` — the energy `λ₁`.
* `ManyBody.IsEffectiveHamiltonian` — `Y`, `D̂`, `V̂` with the properties above.
* `ManyBody.intDiagonal`, `ManyBody.diagonalCharge` — a diagonal matrix with integer entries, and a
  sum of charges of the sites.
* `ManyBody.resonantPart` — the matrix elements between configurations of the same charge.

## Main results

* `ManyBody.isEffectiveHamiltonian_periodic`, `ManyBody.exists_isEffectiveHamiltonian`,
  `ManyBody.exists_isEffectiveHamiltonian_diagonal`.
* `ManyBody.norm_flow_charge_sub_le_of_terms`.
* `ManyBody.average_intDiagonal`, `ManyBody.resonantPart_apply_of_mem`.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage

/-- **The energy scale** `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` of the local Schrieffer–Wolff
transformation for a Hamiltonian with the strength `J` at a site. -/
noncomputable def LGT.energyScale (J κ₀ κ' : ℝ) : ℝ :=
  60 * Real.pi * Real.exp (-κ') * J / (κ₀ - κ')

theorem LGT.energyScale_mono {J J' κ₀ κ' : ℝ} (hJ : J ≤ J') (h : κ' < κ₀) :
    energyScale J κ₀ κ' ≤ energyScale J' κ₀ κ' := by
  have h1 := sub_pos.mpr h
  rw [energyScale, energyScale]
  gcongr

namespace ManyBody

open Potential CommutatorSolution

/-- The rotation in the region `Λ` belongs to the algebra of the region. -/
theorem LocalSplitting.rotationOn_mem {V A : Type*} [DecidableEq V] [CStarAlgebra A]
    {𝔄 : LocalNet ℂ V A} {c M : ℝ} (C : LocalSplitting 𝔄 c M)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → A} (hH : IsLocal 𝔄 H) (lam : ℝ)
    (Λ : Finset V) (n : ℕ) : C.rotationOn lam H Λ n ∈ 𝔄.region Λ := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    have h1 : totalOn Λ (C.genPot lam H n) ∈ 𝔄.region Λ := sum_mem fun Z hZ ↦
      𝔄.mem_region_of_subset (mem_powerset.mp hZ) (C.isLocal_genPot hcl hH n Z)
    refine mul_mem ((hcl Λ).mem_of_tendsto (expSeries_hasSum_exp (𝕂 := ℂ) _)
      (Filter.Eventually.of_forall fun s ↦ sum_mem fun m _ ↦ ?_)) ih
    rw [expSeries_apply_eq]
    exact (𝔄.region Λ).smul_mem (pow_mem h1 m) _

/-- **Symmetries of the splitting.** If `𝒟` and `𝒮` send operators that commute with `g` to such
operators, and all the terms of `H` commute with `g`, then so do the rotation and all the terms of
the pairs `(D_n, V_n)`. -/
theorem LocalSplitting.commute_pairPot {V A : Type*} [DecidableEq V] [CStarAlgebra A]
    {𝔄 : LocalNet ℂ V A} {c M : ℝ} (C : LocalSplitting 𝔄 c M)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → A} (hH : IsLocal 𝔄 H) {g : A}
    (hd : ∀ Z X, Commute g X → Commute g (C.diag Z X))
    (hp : ∀ Z X, Commute g X → Commute g (C.prim Z X)) (hg : ∀ Z, Commute g (H Z)) (lam : ℝ)
    (Λ : Finset V) (n : ℕ) : Commute g (C.rotationOn lam H Λ n) ∧
      ∀ Z, Commute g (C.diagPot lam H n Z) ∧ Commute g (C.offDiagPot lam H n Z) := by
  -- The same maps form a splitting for the net of the operators that commute with `g`.
  have hmem : ∀ {Z X}, X ∈ (𝔄.commutant {g}).region Z ↔ X ∈ 𝔄.region Z ∧ Commute g X :=
    LocalNet.mem_commutant_region.trans (by simp [Commute, SemiconjBy])
  let C' : LocalSplitting (𝔄.commutant {g}) c M :=
    { C with
      diag_mem := fun Z X hX ↦
        hmem.mpr ⟨C.diag_mem (hmem.mp hX).1, hd Z X (hmem.mp hX).2⟩
      prim_mem := fun Z X hX ↦
        hmem.mpr ⟨C.prim_mem (hmem.mp hX).1, hp Z X (hmem.mp hX).2⟩ }
  have hcl' : ∀ Z, IsClosed ((𝔄.commutant {g}).region Z : Set A) := fun Z ↦ by
    have h1 : ((𝔄.commutant {g}).region Z : Set A) =
        (𝔄.region Z : Set A) ∩ {X | g * X = X * g} :=
      Set.ext fun X ↦ hmem
    rw [h1]
    exact (hcl Z).inter (isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
  have hH' : IsLocal (𝔄.commutant {g}) H := fun Z ↦ hmem.mpr ⟨hH Z, hg Z⟩
  have h2 : ∀ n, C'.pairPot lam H n = C.pairPot lam H n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pairPot, pairPot, ih]
      rfl
  have h3 : ∀ n, C'.rotationOn lam H Λ n = C.rotationOn lam H Λ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rotationOn, rotationOn, ih, genPot, genPot, offDiagPot, offDiagPot, h2]
      rfl
  rw [← h3, diagPot, offDiagPot, ← h2]
  exact ⟨(hmem.mp (C'.rotationOn_mem hcl' hH' lam Λ n)).2, fun Z ↦
    ⟨(hmem.mp (C'.isLocal_diagPot hcl' hH' n Z)).2,
      (hmem.mp (C'.isLocal_offDiagPot hcl' hH' n Z)).2⟩⟩

section Terms

variable {V : Type*} {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A}

/-- An element that acts on every region through an element of the region also does so for the
closures of the local algebras. -/
theorem IsLocallyGenerated.closure (h : IsLocallyGenerated 𝔄 N) :
    IsLocallyGenerated 𝔄.closure N := fun Z ↦ by
  obtain ⟨M, hM, h1⟩ := h Z
  refine ⟨M, 𝔄.region_le_closure Z hM, fun X hX ↦ ?_⟩
  exact closure_minimal (s := (𝔄.region Z : Set A)) (t := {X | X * (N - M) = (N - M) * X})
    (fun X hX ↦ h1 X hX)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hX

variable [Fintype V] [DecidableEq V] (hN : IsSelfAdjoint N)
  {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
  (hs : star (gather T h) = gather T h) {κ₀ κ' lam J : ℝ} {n : ℕ} (hl : 0 < lam)

include hN hs hl in
/-- **The charge at all times**: if the terms at every site have norms that add up to at most `J`,
then `‖τ_t(N) - N‖ ≤ 2 J |V| / λ` for all `t` and `λ > 0`, by the conservation of the energy. -/
theorem norm_flow_charge_sub_le_of_terms (hT : ∀ i, (T i).Nonempty) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, ‖h i‖ ≤ J) (t : ℝ) :
    ‖flow (lam • N + ∑ i, h i) t N - N‖ ≤ Fintype.card V * (2 * J / lam) := by
  have h1 : ‖∑ i, h i‖ ≤ Fintype.card V * J := by
    rw [← total_gather T h]
    refine (norm_total_le (gather_empty hT h)).trans ?_
    gcongr
    exact localNorm_gather_le hJ0 fun x ↦ by simpa using hJ x
  have hsa : IsSelfAdjoint (∑ i, h i) := by
    rw [← total_gather T h]
    exact isSelfAdjoint_total hs
  refine (norm_flow_sub_le_of_norm hl (((IsSelfAdjoint.all lam).smul hN).add hsa) t).trans ?_
  calc _ ≤ 2 * (Fintype.card V * J) / lam := by gcongr
    _ = _ := by ring

/-- **An effective Hamiltonian** for `λ N + Σ_i h_i`, with terms `h_i` localized in `T_i`, of order
`n`, for the rates `κ' < κ₀` and the strength `J` at a site: a unitary `Y` and local self-adjoint
potentials `D̂`, `V̂` with the properties below, where `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and
`N̂ = Y* N Y` is the dressed charge. -/
structure IsEffectiveHamiltonian (𝔄 : LocalNet ℂ V A) (N : A) (T : ι → Finset V) (h : ι → A)
    (lam κ₀ κ' J : ℝ) (n : ℕ) (Y : A) (D' V' : Finset V → A) : Prop where
  /-- The transformation is unitary. -/
  mem_unitary : Y ∈ unitary A
  /-- `D̂_Z` is localized in `Z`. -/
  isLocal_diag : IsLocal 𝔄.closure D'
  /-- `V̂_Z` is localized in `Z`. -/
  isLocal_rest : IsLocal 𝔄.closure V'
  /-- `D̂` is self-adjoint. -/
  star_diag : star D' = D'
  /-- `V̂` is self-adjoint. -/
  star_rest : star V' = V'
  /-- `Y (λ N + Σ_i h_i) Y* = λ N + D̂ + V̂`. -/
  conj_eq : Y * (lam • N + ∑ i, h i) * star Y = lam • N + total D' + total V'
  /-- `[N, D̂_Z] = 0`. -/
  commute_diag : ∀ Z, Commute N (D' Z)
  /-- `‖V̂‖_{κ'} ≤ 2^{-n} · 2 J`. -/
  localNorm_rest_le : localNorm κ' V' ≤ (1 / 2) ^ n * (2 * J)
  /-- `D̂` is the average of the terms over the period of `N`, up to `(λ₁ / λ) J`. -/
  localNorm_diag_sub_le :
    localNorm κ' (D' - gather T fun i ↦ average N (h i)) ≤ energyScale J κ₀ κ' / lam * J
  /-- `‖Y X Y* - X‖ ≤ (λ₁ / λ) e^{(κ₀ - κ') |S|} ‖X‖` for `X ∈ 𝔄(S)`. -/
  norm_conj_sub_le : ∀ S : Finset V, S.Nonempty → ∀ X ∈ 𝔄.region S, ‖Y * X * star Y - X‖ ≤
    energyScale J κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S) * ‖X‖)
  /-- `‖N̂ - N‖ ≤ 6 J |V| / λ`. -/
  norm_charge_sub_le : ‖star Y * N * Y - N‖ ≤ Fintype.card V * (6 * J / lam)
  /-- `‖τ_t(N̂) - N̂‖ ≤ 2^{-n} (4 J + 12 J² |t|) |V| / λ`. -/
  norm_flow_charge_sub_le : ∀ t,
    ‖flow (lam • N + ∑ i, h i) t (star Y * N * Y) - star Y * N * Y‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (4 * J + 12 * J ^ 2 * |t|) / lam)
  /-- What commutes with `N` and with every `h_i` commutes with `Y`, `D̂_Z` and `V̂_Z`. -/
  commute : ∀ g, Commute g N → (∀ i, Commute g (h i)) →
    Commute g Y ∧ ∀ Z, Commute g (D' Z) ∧ Commute g (V' Z)

variable (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄.closure N)
  (hh : ∀ i, h i ∈ 𝔄.region (T i)) (hT : ∀ i, (T i).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
  (hn : 0 < n) (hJ0 : 0 ≤ J)
  (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
  (hlam : n * energyScale J κ₀ κ' ≤ lam)
include hN hs hl hper hloc hh hT hκ' hκ hn hJ0 hJ hlam

/-- **The iterated transformation for a finite family of local terms**: under the hypotheses of
`ManyBody.exists_isEffectiveHamiltonian`, the rotation `Y_n` and the potentials `D_n`, `V_n` of the
recursion with the averages over the period of `N` have the properties of an effective Hamiltonian
of order `n`. -/
theorem isEffectiveHamiltonian_periodic :
    IsEffectiveHamiltonian 𝔄 N T h lam κ₀ κ' J n
      ((periodic hN hper hloc 𝔄.isClosed_closure).rotationOn lam (gather T h) univ n)
      ((periodic hN hper hloc 𝔄.isClosed_closure).diagPot lam (gather T h) n)
      ((periodic hN hper hloc 𝔄.isClosed_closure).offDiagPot lam (gather T h) n) := by
  set H := gather T h with hHdef
  have hH : IsLocal 𝔄.closure H := isLocal_gather fun i ↦ 𝔄.region_le_closure _ (hh i)
  have hcl := 𝔄.isClosed_closure
  set C := CommutatorSolution.periodic hN hper hloc hcl with hCdef
  have hC : C.IsStar := isStar_periodic hN hper hloc hcl
  have hHn : localNorm κ₀ H ≤ J := localNorm_gather_le hJ0 hJ
  have hHf : HasFiniteNorm κ₀ H := .of_finite _ _ _
  have hH0 : H ∅ = 0 := gather_empty hT h
  have hP : protectionScale H κ₀ κ' ≤ energyScale J κ₀ κ' := energyScale_mono hHn hκ
  have hsl := scale_div_le_protectionScale one_pos (by ring) C.toLocalSplitting H hκ hl hHf
  rw [one_mul] at hsl
  have hsl' : C.scale H κ₀ κ' / lam ≤ energyScale J κ₀ κ' / lam :=
    hsl.trans (div_le_div_of_nonneg_right hP hl.le)
  have hlam' : n * C.scale H κ₀ κ' ≤ lam :=
    mul_scale_le_of_protectionScale one_pos (by ring) C.toLocalSplitting H hκ
      (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)).trans hlam) hHf
  obtain ⟨hDn, hVn⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H hHf
  have hD : localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) ≤ J := hDn.trans hHn
  have hV : localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * J := by linarith
  have hD0 := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z))
  have hV0 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
  have ht : ∑ i, h i = totalOn univ H := by rw [totalOn_univ, total_gather]
  have hes : 0 ≤ C.scale H κ₀ κ' := C.scale_nonneg hκ
  refine
    { mem_unitary := hC.rotationOn_mem_unitary hs univ n
      isLocal_diag := C.isLocal_diagPot hcl hH n
      isLocal_rest := C.isLocal_offDiagPot hcl hH n
      star_diag := hC.star_diagPot hs n
      star_rest := hC.star_offDiagPot hs n
      conj_eq := ?_
      commute_diag := fun Z ↦ C.commute_diagPot hcl hH n (subset_univ Z)
      localNorm_rest_le := ?_
      localNorm_diag_sub_le := ?_
      norm_conj_sub_le := fun S hS X hX ↦ ?_
      norm_charge_sub_le := ?_
      norm_flow_charge_sub_le := fun t ↦ ?_
      commute := fun g hg hgh ↦ ?_ }
  · rw [ht, LocalBlockSplitting.conj_eq hC hcl hH hs hl n, totalOn_univ, totalOn_univ]
  · refine (C.localNorm_offDiagPot_le_half_pow hl hκ' hκ hn hlam').trans ?_
    gcongr
  · have h1 : (gather T fun i ↦ average N (h i)) = fun Z ↦ C.diag Z (H Z) := funext fun Z ↦
      (map_sum (average N) _ _).symm
    rw [h1]
    refine (C.localNorm_diagPot_sub_le_scale hl hκ' hκ hn hlam').trans ?_
    calc _ ≤ C.scale H κ₀ κ' / (2 * lam) * (2 * J) := by gcongr
      _ = C.scale H κ₀ κ' / lam * J := by field_simp
      _ ≤ _ := by gcongr
  · refine (LocalSplitting.norm_conj_rotation_sub_le hC hcl hH hs hl hκ' hκ hn hlam' hHf hS
      (subset_univ S) (𝔄.region_le_closure S hX)).trans ?_
    gcongr
  · refine (norm_dressed_charge_sub_le hC hcl hH hs hl hκ' hκ hn hlam' hHf hH0
      (Λ := univ)).trans ?_
    rw [card_univ]
    gcongr
    linarith
  · rw [ht]
    refine (norm_flow_dressed_charge_sub_le_of_effective hC hN hcl hH hs hl hκ' hκ hn hlam' hHf
      hH0 (Λ := univ) t).trans ?_
    rw [card_univ, show 4 * J + 12 * J ^ 2 * |t| =
      2 * (2 * J) + 2 * |t| * (J + 2 * J) * (2 * J) by ring]
    gcongr
  · have h1 : ∀ X, Commute g X → Commute g (average N X) := fun X hX ↦ by
      rw [Commute, SemiconjBy, ← average_mul_left (X := X) hg, ← average_mul_right (X := X) hg,
        hX.eq]
    have h2 : ∀ X, Commute g X → Commute g (primitive N X) := fun X hX ↦ by
      rw [Commute, SemiconjBy, ← primitive_mul_left (X := X) hg,
        ← primitive_mul_right (X := X) hg, hX.eq]
    exact C.toLocalSplitting.commute_pairPot hcl hH (fun _ X hX ↦ h1 X hX) (fun _ X hX ↦ h2 X hX)
      (fun Z ↦ Commute.sum_right _ _ _ fun i _ ↦ hgh i) lam univ n

/-- **The effective Hamiltonian for a finite family of local terms.** Let `N` be self-adjoint with
`exp (2 π i N) = 1`, acting on every region through an element of the region, let the terms `h_i`
be localized in nonempty `T_i`, with a self-adjoint potential and
`Σ_{i : x ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every site, `n ≥ 1` and `λ ≥ n λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. Then there is an effective Hamiltonian of order `n`
(`ManyBody.IsEffectiveHamiltonian`). No bound contains the norm of `N`. Source, for the locality of
`D̂` and `V̂`, the conjugation identity and the two norms, with other constants: arXiv:1509.05386,
`thm: mainstatic`, lines 795–811. -/
theorem exists_isEffectiveHamiltonian :
    ∃ Y D' V', IsEffectiveHamiltonian 𝔄 N T h lam κ₀ κ' J n Y D' V' :=
  ⟨_, _, _, isEffectiveHamiltonian_periodic hN hs hl hper hloc hh hT hκ' hκ hn hJ0 hJ hlam⟩

end Terms

/-! ### A leading term that is diagonal with integer entries -/

section Diagonal

open Matrix
open scoped Matrix.Norms.L2Operator

section General

variable {C : Type*} [DecidableEq C]

/-- The diagonal matrix of an integer function of the configurations. -/
def intDiagonal (f : C → ℤ) : Matrix C C ℂ :=
  Matrix.diagonal fun x ↦ (f x : ℂ)

/-- **The resonant part of a matrix** with respect to an integer function `f` of the configurations:
the matrix elements between configurations with the same value of `f`. -/
def resonantPart (f : C → ℤ) (K : Matrix C C ℂ) : Matrix C C ℂ :=
  Matrix.of fun x y ↦ if f x = f y then K x y else 0

variable (f : C → ℤ)

omit [DecidableEq C] in
theorem resonantPart_apply (K : Matrix C C ℂ) (x y : C) :
    resonantPart f K x y = if f x = f y then K x y else 0 := rfl

theorem isSelfAdjoint_intDiagonal : IsSelfAdjoint (intDiagonal f) := by
  rw [IsSelfAdjoint, star_eq_conjTranspose, intDiagonal, diagonal_conjTranspose]
  congr 1
  funext x
  simp

variable [Fintype C]

theorem exp_intDiagonal : exp ((2 * Real.pi) • (Complex.I • intDiagonal f)) = 1 := by
  have h1 : (2 * Real.pi) • (Complex.I • intDiagonal f) =
      Matrix.diagonal fun x ↦ (f x : ℂ) * (2 * Real.pi * Complex.I) := by
    ext x y
    simp only [intDiagonal, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    · simp
  rw [h1, Matrix.exp_diagonal]
  have h2 : (exp fun x : C ↦ (f x : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    funext x
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_int_mul_two_pi_mul_I, Pi.one_apply]
  rw [h2]
  exact Matrix.diagonal_one

/-- **The average over the period of a diagonal matrix with integer entries is the resonant
part.** -/
theorem average_intDiagonal (K : Matrix C C ℂ) :
    average (intDiagonal f) K = resonantPart f K := by
  ext x y
  rw [resonantPart_apply]
  split_ifs with h
  · have h1 := congrFun (congrFun (lie_primitive K (exp_intDiagonal f)) x) y
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.sub_apply, intDiagonal, mul_diagonal,
      diagonal_mul, h, mul_comm, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm)
  · have h1 := congrFun (congrFun (commute_average_self K (exp_intDiagonal f)).eq x) y
    rw [intDiagonal, diagonal_mul, mul_diagonal, mul_comm, ← sub_eq_zero, ← mul_sub] at h1
    refine (mul_eq_zero.mp h1).resolve_right fun h2 ↦ h ?_
    exact_mod_cast sub_eq_zero.mp h2

namespace IsEffectiveHamiltonian

variable {f} {V : Type*} [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V (Matrix C C ℂ)} {ι : Type*}
  [Fintype ι] {T : ι → Finset V} {h : ι → Matrix C C ℂ} {lam κ₀ κ' J : ℝ} {n : ℕ}
  {Y : Matrix C C ℂ} {D' V' : Finset V → Matrix C C ℂ}
  (H : IsEffectiveHamiltonian 𝔄 (intDiagonal f) T h lam κ₀ κ' J n Y D' V')
include H

/-- **The effective Hamiltonian conserves the charge**: its terms have no matrix elements between
configurations of different charge. -/
theorem diag_apply_eq_zero (Z : Finset V) {x y : C} (hxy : f x ≠ f y) : D' Z x y = 0 := by
  have h1 := average_intDiagonal f (D' Z)
  rw [average_of_commute (H.commute_diag Z).symm] at h1
  rw [h1, resonantPart_apply]
  exact ite_eq_right hxy

/-- **The leading term of the effective Hamiltonian is the sum of the resonant parts of the
terms**, up to `(λ₁ / λ) J` in the norm per site. -/
theorem localNorm_diag_sub_resonantPart_le :
    localNorm κ' (D' - gather T fun i ↦ resonantPart f (h i)) ≤
      energyScale J κ₀ κ' / lam * J := by
  simpa only [average_intDiagonal] using H.localNorm_diag_sub_le

end IsEffectiveHamiltonian

end General

/-! ### A sum of charges of the sites -/

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **The charge of a configuration**, `Σ_v m_v(x_v)`, as a diagonal matrix. -/
abbrev diagonalCharge (m : ∀ v, X v → ℤ) : Matrix (Config X) (Config X) ℂ :=
  intDiagonal fun x ↦ ∑ v, m v (x v)

variable (m : ∀ v, X v → ℤ)

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem diagonalCharge_eq_sum : diagonalCharge m = ∑ v, Matrix.diagonal
    fun x : Config X ↦ (m v (x v) : ℂ) := by
  ext x y
  rw [Matrix.sum_apply, diagonalCharge, intDiagonal, diagonal_apply]
  split_ifs with h
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

theorem isLocallyGenerated_diagonalCharge :
    IsLocallyGenerated (matrixNet X) (diagonalCharge m) := by
  rw [diagonalCharge_eq_sum]
  refine isLocallyGenerated_sum fun v ↦ mem_matrixNet_region.mpr
    (diagonal_mem_supportedOperators fun x y hxy ↦ ?_)
  rw [hxy v (mem_singleton_self v)]

/-- **The resonant part of a local operator** is decided by the charges of its support: an operator
supported on `S` keeps the matrix elements with `Σ_{v ∈ S} m_v(x_v) = Σ_{v ∈ S} m_v(y_v)`. -/
theorem resonantPart_apply_of_mem {S : Finset V} {K : Matrix (Config X) (Config X) ℂ}
    (hK : K ∈ supportedOperators X S) (x y : Config X) :
    resonantPart (fun x ↦ ∑ v, m v (x v)) K x y =
      if ∑ v ∈ S, m v (x v) = ∑ v ∈ S, m v (y v) then K x y else 0 := by
  rw [resonantPart_apply]
  by_cases h : ∀ v, v ∉ S → x v = y v
  · have h1 : ∑ v ∈ univ \ S, m v (x v) = ∑ v ∈ univ \ S, m v (y v) :=
      sum_congr rfl fun v hv ↦ by rw [h v (mem_sdiff.mp hv).2]
    have h2 : (∑ v, m v (x v) = ∑ v, m v (y v)) ↔
        ∑ v ∈ S, m v (x v) = ∑ v ∈ S, m v (y v) := by
      rw [← sum_sdiff (subset_univ S), ← sum_sdiff (f := fun v ↦ m v (y v)) (subset_univ S), h1,
        add_right_inj]
    simp only [h2]
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    rw [apply_eq_zero_of_mem_supportedOperators hK hv hne, ite_self, ite_self]

variable {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → Matrix (Config X) (Config X) ℂ}
  {κ₀ κ' lam J : ℝ} {n : ℕ}

/-- The local algebras of a system with finitely many states at every site are closed. -/
theorem closure_matrixNet_region (Z : Finset V) :
    (matrixNet X).closure.region Z = (matrixNet X).region Z :=
  SetLike.coe_injective (Submodule.isClosed_of_finiteDimensional
    (Subalgebra.toSubmodule ((matrixNet X).region Z))).closure_eq

/-- **The effective Hamiltonian for a leading term that is diagonal in the product basis.** Let
`N = Σ_v m_v(x_v)` with integers `m_v(a)` for the states `a` of the site `v`, without any bound, let
`h_i` be Hermitian matrices supported on nonempty sets `T_i` with
`Σ_{i : x ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every site, `n ≥ 1` and `λ ≥ n λ₁`,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. Then there is an effective Hamiltonian of order `n`. Its terms
`D̂_Z` have matrix elements only between configurations of the same charge
(`ManyBody.IsEffectiveHamiltonian.diag_apply_eq_zero`), and its leading term is the sum of the
resonant parts of the `h_i` (`ManyBody.IsEffectiveHamiltonian.localNorm_diag_sub_resonantPart_le`).
-/
theorem exists_isEffectiveHamiltonian_diagonal (hh : ∀ i, h i ∈ supportedOperators X (T i))
    (hs : ∀ i, (h i).IsHermitian) (hT : ∀ i, (T i).Nonempty) (hl : 0 < lam) (hκ' : 0 ≤ κ')
    (hκ : κ' < κ₀) (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) : ∃ Y D' V',
      IsEffectiveHamiltonian (matrixNet X) (diagonalCharge m) T h lam κ₀ κ' J n Y D' V' :=
  exists_isEffectiveHamiltonian (isSelfAdjoint_intDiagonal _)
    (star_gather (Equiv.refl ι) (fun _ ↦ rfl) fun i ↦ (hs i).symm) hl (exp_intDiagonal _)
    (isLocallyGenerated_diagonalCharge m).closure hh hT hκ' hκ hn hJ0 hJ hlam

/-- The terms `D̂_Z` and `V̂_Z` are supported on `Z`. -/
theorem IsEffectiveHamiltonian.mem_supportedOperators {N Y : Matrix (Config X) (Config X) ℂ}
    {D' V' : Finset V → Matrix (Config X) (Config X) ℂ}
    (H : IsEffectiveHamiltonian (matrixNet X) N T h lam κ₀ κ' J n Y D' V') (Z : Finset V) :
    D' Z ∈ supportedOperators X Z ∧ V' Z ∈ supportedOperators X Z :=
  ⟨mem_matrixNet_region.mp (closure_matrixNet_region (X := X) Z ▸ H.isLocal_diag Z),
    mem_matrixNet_region.mp (closure_matrixNet_region (X := X) Z ▸ H.isLocal_rest Z)⟩

end Diagonal

end ManyBody
