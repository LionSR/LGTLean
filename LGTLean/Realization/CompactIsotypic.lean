/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlockSchurTest
import LGTLean.Net.SmearedOperator
import LGTLean.Realization.CompactFourier

/-!
# The isotypic projections of a unitary representation of a compact group

Let `ρ` be a strongly continuous unitary representation of a compact group `G` on a Hilbert space
`K` of any dimension, and `D^J` the irreducible representations of `G`, of dimension `d_J` and with
character `χ_J`. The operators

`E^J_{ab} = d_J ∫ conj D^J_{ab}(h) ρ(h) dμ(h)`

are matrix units: `E^J_{ab} E^J_{cd} = δ_{bc} E^J_{ad}`, `(E^J_{ab})† = E^J_{ba}`, and
`E^J_{ab} E^{J'}_{cd} = 0` for `J ≠ J'`. Hence

`P_J = d_J ∫ conj χ_J(h) ρ(h) dμ(h) = Σ_a E^J_{aa}`

are mutually orthogonal projections, they commute with `ρ`, and by the Peter–Weyl theorem they
separate the vectors of `K`: they are a resolution of the identity
(`LGT.CompactGroup.isProjectionFamily_isotypicProj`), so that `Σ_J P_J x = x` for every `x`. The
projection `P_J` fixes the vectors that transform like a basis of `D^J` and annihilates those that
transform like a basis of `D^{J'}`, `J' ≠ J` (`LGT.CompactGroup.isotypicProj_apply_of_transform`).
If `K` has finite dimension, all but finitely many `P_J` vanish
(`ManyBody.IsProjectionFamily.finite_setOf_ne_zero`).

This file mentions no gauge theory; it belongs in QICLean, with the Peter–Weyl theorem.

## Main definitions

* `LGT.CompactGroup.IsUnitaryRep` — a strongly continuous unitary representation.
* `LGT.CompactGroup.averageOp` — `∫ c(h) ρ(h) dμ(h)` for a continuous function `c`.
* `LGT.CompactGroup.isotypicCoeff` — the function `d_J conj χ_J`.
* `LGT.CompactGroup.isotypicProj` — the projection `P_J`.
-/

open Matrix MeasureTheory ManyBody
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

namespace IsProjectionFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*} {P : κ → E →L[ℂ] E} (hP : IsProjectionFamily P)
include hP

/-- In finite dimension all but finitely many of the projections vanish. -/
theorem finite_setOf_ne_zero [FiniteDimensional ℂ E] : {j | P j ≠ 0}.Finite := by
  have h1 : ∀ j : {j | P j ≠ 0}, ∃ x, P j x ≠ 0 := fun j ↦ by
    by_contra! h
    exact j.property (ContinuousLinearMap.ext h)
  choose x hx using h1
  have h2 : LinearIndependent ℂ fun j : {j | P j ≠ 0} ↦ P j (x j) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero hx fun j k hjk ↦ ?_
    change ⟪P j (x j), P k (x k)⟫_ℂ = 0
    rw [hP.inner_apply, hP.apply_apply_of_ne fun h ↦ hjk (Subtype.ext h), inner_zero_right]
  exact Set.finite_coe_iff.1 (LinearIndependent.finite h2)

/-- The sum of the projections is the identity as a sum over any finite set that contains all the
nonvanishing ones. -/
theorem sum_eq_one {s : Finset κ} (hs : ∀ j, j ∉ s → P j = 0) : ∑ j ∈ s, P j = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [_root_.sum_apply]
  refine (hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_).unique (hP.hasSum x)
  rw [hs j hj, _root_.zero_apply]

end IsProjectionFamily

end ManyBody

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **A strongly continuous unitary representation** on a Hilbert space. For a group it is enough to
ask that every `ρ(h)` is a contraction. -/
structure IsUnitaryRep (ρ : G →* (K →L[ℂ] K)) : Prop where
  /-- The vectors `ρ(h) v` depend continuously on `h`. -/
  continuous_apply (v : K) : Continuous fun h ↦ ρ h v
  /-- Every `ρ(h)` is a contraction. -/
  norm_apply_le (h : G) (v : K) : ‖ρ h v‖ ≤ ‖v‖

namespace IsUnitaryRep

variable {ρ : G →* (K →L[ℂ] K)} (hρ : IsUnitaryRep ρ)
include hρ

omit [TopologicalSpace G] hρ in
theorem mul_apply (h k : G) (v : K) : ρ (h * k) v = ρ h (ρ k v) := by
  rw [map_mul, mul_apply_eq_comp]

theorem norm_apply (h : G) (v : K) : ‖ρ h v‖ = ‖v‖ := by
  refine le_antisymm (hρ.norm_apply_le h v) ?_
  have h1 := hρ.norm_apply_le h⁻¹ (ρ h v)
  rwa [← mul_apply, inv_mul_cancel, map_one, one_apply_eq_self] at h1

/-- `ρ(h)† = ρ(h⁻¹)`. -/
theorem inner_apply (h : G) (u v : K) : ⟪ρ h u, v⟫_ℂ = ⟪u, ρ h⁻¹ v⟫_ℂ := by
  let L : K →ₗᵢ[ℂ] K := ⟨(ρ h : K →ₗ[ℂ] K), hρ.norm_apply h⟩
  have h1 : v = L (ρ h⁻¹ v) := by
    change v = ρ h (ρ h⁻¹ v)
    rw [← mul_apply, mul_inv_cancel, map_one, one_apply_eq_self]
  conv_lhs => rw [h1]
  exact L.inner_map_map u _

end IsUnitaryRep

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] {ρ : G →* (K →L[ℂ] K)}

/-- **The operator `∫ c(h) ρ(h) dμ(h)`** of a continuous function `c` on the group. -/
def averageOp (hρ : IsUnitaryRep ρ) (c : C(G, ℂ)) : K →L[ℂ] K :=
  smearedOp (ν := μ) (fun h ↦ ρ h)
    (fun v ↦ (hρ.continuous_apply v).aestronglyMeasurable_of_compactSpace) hρ.norm_apply_le c
    (c.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

variable (hρ : IsUnitaryRep ρ)

omit [IsTopologicalGroup G] in
theorem averageOp_apply (c : C(G, ℂ)) (v : K) :
    averageOp μ hρ c v = ∫ h, c h • ρ h v ∂μ :=
  rfl

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
include hρ in
theorem integrable_smul_apply [IsFiniteMeasure μ] (c : C(G, ℂ)) (v : K) :
    Integrable (fun h ↦ c h • ρ h v) μ :=
  (c.continuous.smul (hρ.continuous_apply v)).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [IsTopologicalGroup G] in
theorem averageOp_sum {κ : Type*} (s : Finset κ) (c : κ → C(G, ℂ)) :
    averageOp μ hρ (∑ k ∈ s, c k) = ∑ k ∈ s, averageOp μ hρ (c k) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [_root_.sum_apply, averageOp_apply]
  rw [← integral_finsetSum _ fun k _ ↦ integrable_smul_apply μ hρ (c k) v]
  simp only [Finset.sum_smul]

omit [IsTopologicalGroup G] in
theorem averageOp_zero : averageOp μ hρ 0 = 0 :=
  ContinuousLinearMap.ext fun v ↦ by simp [averageOp_apply]

omit [IsTopologicalGroup G] in
theorem averageOp_smul (z : ℂ) (c : C(G, ℂ)) :
    averageOp μ hρ (z • c) = z • averageOp μ hρ c := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change ∫ h, (z * c h) • ρ h v ∂μ = z • ∫ h, c h • ρ h v ∂μ
  simp only [mul_smul, integral_smul]

variable [CompleteSpace K]

omit [IsTopologicalGroup G] in
/-- **An intertwiner of two unitary representations commutes with the averages.** -/
theorem averageOp_apply_of_intertwine {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {ρ' : G →* (K' →L[ℂ] K')} (hρ' : IsUnitaryRep ρ')
    (L : K →L[ℂ] K') (hL : ∀ h v, L (ρ h v) = ρ' h (L v)) (c : C(G, ℂ)) (v : K) :
    averageOp μ hρ' c (L v) = L (averageOp μ hρ c v) := by
  rw [averageOp_apply, averageOp_apply,
    ← L.integral_comp_comm (integrable_smul_apply μ hρ c v)]
  simp only [map_smul, hL]

omit [IsTopologicalGroup G] in
/-- The matrix elements of `∫ c(h) ρ(h) dμ(h)`. -/
theorem inner_averageOp (c : C(G, ℂ)) (u v : K) :
    ⟪u, averageOp μ hρ c v⟫_ℂ = ∫ h, c h * ⟪u, ρ h v⟫_ℂ ∂μ :=
  inner_smearedOp _ _ _ u v

variable [μ.IsMulLeftInvariant]

/-- **The product of two averages** is the average with the convolution
`∫ c(h) c'(h⁻¹ k) dμ(h)`. -/
theorem averageOp_mul {c c' c'' : C(G, ℂ)}
    (h : ∀ k, ∫ h, c h * c' (h⁻¹ * k) ∂μ = c'' k) :
    averageOp μ hρ c * averageOp μ hρ c' = averageOp μ hρ c'' := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : ∀ h, c h • ρ h (averageOp μ hρ c' v) = ∫ k, (c h * c' (h⁻¹ * k)) • ρ k v ∂μ :=
    fun h ↦ by
      rw [averageOp_apply,
        ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_apply μ hρ c' v),
        ← integral_smul,
        ← integral_mul_left_eq_self (fun k ↦ (c h * c' (h⁻¹ * k)) • ρ k v) h]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      simp only [map_smul, inv_mul_cancel_left, IsUnitaryRep.mul_apply, smul_smul]
  rw [mul_apply_eq_comp, averageOp_apply]
  simp only [h1]
  have h2 : Continuous (Function.uncurry fun h k ↦ (c h * c' (h⁻¹ * k)) • ρ k v) :=
    ((c.continuous.comp continuous_fst).mul (c'.continuous.comp
      (continuous_fst.inv.mul continuous_snd))).smul
        ((hρ.continuous_apply v).comp continuous_snd)
  rw [integral_integral_swap_of_hasCompactSupport h2 (.of_compactSpace _), averageOp_apply]
  refine integral_congr_ae (.of_forall fun k ↦ ?_)
  dsimp only
  rw [integral_smul_const, h]

/-- **The adjoint of an average** is the average with `conj c(h⁻¹)`. -/
theorem inner_averageOp_left {c c' : C(G, ℂ)} (h : ∀ g, c' g = star (c g⁻¹)) (u v : K) :
    ⟪averageOp μ hρ c u, v⟫_ℂ = ⟪u, averageOp μ hρ c' v⟫_ℂ := by
  rw [← inner_conj_symm, inner_averageOp, inner_averageOp, ← integral_conj,
    ← integral_inv_eq_self _ μ]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [map_mul, inner_conj_symm, hρ.inner_apply, inv_inv, h]
  rfl

/-- An average commutes with the representation if its function is constant on the conjugacy
classes. -/
theorem commute_averageOp {c : C(G, ℂ)} (h : ∀ g k, c (g * k) = c (k * g)) (k : G) :
    Commute (ρ k) (averageOp μ hρ c) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, averageOp_apply, averageOp_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_apply μ hρ c v),
    ← integral_mul_left_eq_self _ k⁻¹, ← integral_mul_right_eq_self (fun g ↦ c g • ρ g (ρ k v)) k⁻¹]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [map_smul, ← IsUnitaryRep.mul_apply, mul_inv_cancel_left, inv_mul_cancel_right]
  rw [h]

/-! ### The matrix units -/

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (D : IrrepFamily G d)

/-- The function `d_J conj D^J_{ab}`. -/
def unitCoeff (J : ι) (a b : d J) : C(G, ℂ) :=
  ⟨fun h ↦ Fintype.card (d J) * star (D.rep J h a b),
    continuous_const.mul ((D.continuous_rep J).matrix_elem a b).star⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem unitCoeff_apply (J : ι) (a b : d J) (h : G) :
    unitCoeff D J a b h = Fintype.card (d J) * star (D.rep J h a b) :=
  rfl

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
private theorem star_rep_inv_apply (J : ι) (g : G) (m n : d J) :
    star (D.rep J g⁻¹ m n) = D.rep J g n m :=
  D.star_rep_inv J g m n

omit [∀ J, DecidableEq (d J)] in
private theorem card_ne_zero {J : ι} (a : d J) : (Fintype.card (d J) : ℂ) ≠ 0 := by
  have : Nonempty (d J) := ⟨a⟩
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
private theorem unitCoeff_inv_mul (J : ι) (a b : d J) (h k : G) :
    unitCoeff D J a b (h⁻¹ * k) =
      ∑ c, D.rep J h c a * unitCoeff D J c b k := by
  simp only [unitCoeff_apply, map_mul, Matrix.mul_apply, star_sum, star_mul', star_rep_inv_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- The operators `d_J ∫ conj D^J_{ab}(h) ρ(h) dμ(h)` are matrix units for each `J`. -/
theorem averageOp_unitCoeff_mul (J : ι) (a b c e : d J) :
    averageOp μ hρ (unitCoeff D J a b) * averageOp μ hρ (unitCoeff D J c e) =
      if b = c then averageOp μ hρ (unitCoeff D J a e) else 0 := by
  have : (mulVecRepresentation (D.rep J)).IsIrreducible := D.irreducible J
  have h1 : ∀ k, ∫ h, unitCoeff D J a b h * unitCoeff D J c e (h⁻¹ * k) ∂μ =
      if b = c then unitCoeff D J a e k else 0 := fun k ↦ by
    have hc : ∀ x, Integrable (fun h ↦ D.rep J h x c * star (D.rep J h a b)) μ := fun x ↦
      (((D.continuous_rep J).matrix_elem x c).mul
        ((D.continuous_rep J).matrix_elem a b).star).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have h2 : ∀ h, unitCoeff D J a b h * unitCoeff D J c e (h⁻¹ * k) =
        ∑ x, Fintype.card (d J) * unitCoeff D J x e k *
          (D.rep J h x c * star (D.rep J h a b)) := fun h ↦ by
      rw [unitCoeff_inv_mul, unitCoeff_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [h2]
    rw [integral_finsetSum _ fun x _ ↦ (hc x).const_mul _]
    simp only [integral_const_mul,
      integral_mul_star_self (D.continuous_rep J) (D.unitary J)]
    have hd : (Fintype.card (d J) : ℂ) ≠ 0 :=
      card_ne_zero a
    by_cases hbc : b = c
    · rw [ite_eq_left hbc, Finset.sum_eq_single a]
      · rw [ite_eq_left ⟨rfl, hbc.symm⟩]
        field_simp
      · intro x _ hx
        rw [ite_eq_right fun h ↦ hx h.1, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    · rw [ite_eq_right hbc]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right fun h ↦ hbc h.2.symm, mul_zero]
  split_ifs with hbc
  · exact averageOp_mul μ hρ fun k ↦ (h1 k).trans (ite_eq_left hbc)
  · rw [← averageOp_zero μ hρ]
    exact averageOp_mul μ hρ fun k ↦ (h1 k).trans (ite_eq_right hbc)

/-- The matrix units of inequivalent representations have product zero. -/
theorem averageOp_unitCoeff_mul_of_ne {J J' : ι} (hJ : J ≠ J') (a b : d J) (c e : d J') :
    averageOp μ hρ (unitCoeff D J a b) * averageOp μ hρ (unitCoeff D J' c e) = 0 := by
  have := D.irreducible J
  have := D.irreducible J'
  have := D.inequivalent hJ
  rw [← averageOp_zero μ hρ]
  refine averageOp_mul μ hρ fun k ↦ ?_
  have hc : ∀ x, Integrable (fun h ↦ D.rep J' h x c * star (D.rep J h a b)) μ := fun x ↦
    (((D.continuous_rep J').matrix_elem x c).mul
      ((D.continuous_rep J).matrix_elem a b).star).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have h2 : ∀ h, unitCoeff D J a b h * unitCoeff D J' c e (h⁻¹ * k) =
      ∑ x, Fintype.card (d J) * unitCoeff D J' x e k *
        (D.rep J' h x c * star (D.rep J h a b)) := fun h ↦ by
    rw [unitCoeff_inv_mul, unitCoeff_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  simp only [h2]
  rw [integral_finsetSum _ fun x _ ↦ (hc x).const_mul _]
  simp only [integral_const_mul, integral_mul_star_of_isEmpty_equiv (D.continuous_rep J)
    (D.continuous_rep J') (D.unitary J), mul_zero, Finset.sum_const_zero]
  rfl

/-- `(E^J_{ab})† = E^J_{ba}`. -/
theorem inner_averageOp_unitCoeff (J : ι) (a b : d J) (u v : K) :
    ⟪averageOp μ hρ (unitCoeff D J a b) u, v⟫_ℂ =
      ⟪u, averageOp μ hρ (unitCoeff D J b a) v⟫_ℂ := by
  refine inner_averageOp_left μ hρ (fun g ↦ ?_) u v
  rw [unitCoeff_apply, unitCoeff_apply, star_mul', star_rep_inv_apply, star_natCast]

/-! ### The projections -/

/-- **The function `d_J conj χ_J`** of the irreducible representation `J`. -/
def isotypicCoeff (J : ι) : C(G, ℂ) :=
  ∑ a, unitCoeff D J a a

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem isotypicCoeff_apply (J : ι) (h : G) :
    isotypicCoeff D J h = Fintype.card (d J) * star (D.rep J h).trace := by
  rw [isotypicCoeff, _root_.sum_apply, Matrix.trace, star_sum,
    Finset.mul_sum]
  rfl

/-- **The projection `P_J = d_J ∫ conj χ_J(h) ρ(h) dμ(h)`** onto the part of the representation
that is a multiple of `D^J`. -/
def isotypicProj (J : ι) : K →L[ℂ] K :=
  averageOp μ hρ (isotypicCoeff D J)

omit [CompleteSpace K] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
theorem isotypicProj_eq_sum (J : ι) :
    isotypicProj μ hρ D J = ∑ a, averageOp μ hρ (unitCoeff D J a a) :=
  averageOp_sum μ hρ _ _

/-- The projections commute with the representation. -/
theorem commute_isotypicProj (J : ι) (k : G) : Commute (ρ k) (isotypicProj μ hρ D J) :=
  commute_averageOp μ hρ (fun g k ↦ by
    rw [isotypicCoeff_apply, isotypicCoeff_apply, map_mul, map_mul, Matrix.trace_mul_comm]) k

theorem isotypicProj_mul_self (J : ι) :
    isotypicProj μ hρ D J * isotypicProj μ hρ D J = isotypicProj μ hρ D J := by
  simp only [isotypicProj_eq_sum, Finset.sum_mul_sum, averageOp_unitCoeff_mul]
  simp

theorem isotypicProj_mul_of_ne {J J' : ι} (h : J ≠ J') :
    isotypicProj μ hρ D J * isotypicProj μ hρ D J' = 0 := by
  simp only [isotypicProj_eq_sum, Finset.sum_mul_sum, averageOp_unitCoeff_mul_of_ne μ hρ D h,
    Finset.sum_const_zero]

/-- A vector annihilated by every projection is zero, by the Peter–Weyl theorem. -/
theorem eq_zero_of_forall_isotypicProj {v : K} (h : ∀ J, isotypicProj μ hρ D J v = 0) :
    v = 0 := by
  have h1 : ∀ J a b, averageOp μ hρ (unitCoeff D J a b) v = 0 := fun J a b ↦ by
    have h2 : averageOp μ hρ (unitCoeff D J a b) * isotypicProj μ hρ D J =
        averageOp μ hρ (unitCoeff D J a b) := by
      simp only [isotypicProj_eq_sum, Finset.mul_sum, averageOp_unitCoeff_mul]
      simp
    rw [← h2, mul_apply_eq_comp, h, map_zero]
  let F : C(G, ℂ) := ⟨fun g ↦ ⟪v, ρ g v⟫_ℂ, continuous_const.inner (hρ.continuous_apply v)⟩
  have h2 : ContinuousMap.toLp 2 μ ℂ F ∈ (D.coeffSpanL2 μ)ᗮ := by
    rw [← D.span_repState, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨⟨J, a, b⟩, rfl⟩ := hu
      have hd : (Fintype.card (d J) : ℂ) ≠ 0 :=
        card_ne_zero a
      have h3 := inner_averageOp μ hρ (unitCoeff D J a b) v v
      rw [h1, inner_zero_right] at h3
      simp only [unitCoeff_apply, mul_assoc, integral_const_mul] at h3
      rw [D.inner_repState]
      refine mul_eq_zero_of_right _ ?_
      rw [← (mul_eq_zero.1 h3.symm).resolve_left hd]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ F] with g hg
      rw [hg]
      rfl
    | zero => exact inner_zero_left _
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul z u _ hu => rw [inner_smul_left, hu, mul_zero]
  rw [D.orthogonal_coeffSpanL2, Submodule.mem_bot] at h2
  have h3 : F = 0 := ContinuousMap.toLp_injective μ (h2.trans (map_zero _).symm)
  have h4 : F 1 = 0 := by rw [h3]; rfl
  change ⟪v, ρ 1 v⟫_ℂ = 0 at h4
  rwa [map_one, one_apply_eq_self, inner_self_eq_zero] at h4

/-- **The projections `P_J` are a resolution of the identity.** -/
theorem isProjectionFamily_isotypicProj : IsProjectionFamily (isotypicProj μ hρ D) where
  isStarProjection J :=
    { isIdempotentElem := isotypicProj_mul_self μ hρ D J
      isSelfAdjoint := by
        rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro u v
        change ⟪isotypicProj μ hρ D J u, v⟫_ℂ = ⟪u, isotypicProj μ hρ D J v⟫_ℂ
        simp only [isotypicProj_eq_sum, _root_.sum_apply, sum_inner, inner_sum,
          inner_averageOp_unitCoeff] }
  mul_eq_zero := isotypicProj_mul_of_ne μ hρ D
  eq_zero := eq_zero_of_forall_isotypicProj μ hρ D

/-- **Vectors that transform like a basis of `D^{J'}`**, `ρ(h) w_m = Σ_n D^{J'}_{nm}(h) w_n`, are
fixed by `P_J` for `J = J'` and annihilated for `J ≠ J'`. -/
theorem isotypicProj_apply_of_transform [DecidableEq ι] {J' : ι} {w : d J' → K}
    (hw : ∀ h m, ρ h (w m) = ∑ n, D.rep J' h n m • w n) (J : ι) (m : d J') :
    isotypicProj μ hρ D J (w m) = if J = J' then w m else 0 := by
  have h0 : ∀ a : d J, averageOp μ hρ (unitCoeff D J a a) (w m) =
      ∑ n, (Fintype.card (d J) * ∫ h, D.rep J' h n m * star (D.rep J h a a) ∂μ) • w n :=
    fun a ↦ by
      have hc : ∀ n, Integrable (fun h ↦ D.rep J' h n m * star (D.rep J h a a)) μ := fun n ↦
        (((D.continuous_rep J').matrix_elem n m).mul
          ((D.continuous_rep J).matrix_elem a a).star).integrable_of_hasCompactSupport
            (.of_compactSpace _)
      simp only [averageOp_apply, hw, Finset.smul_sum, smul_smul, unitCoeff_apply]
      rw [integral_finsetSum _ fun n _ ↦ ?_]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_smul_const, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall fun h ↦ by ring)
      · exact (((hc n).const_mul (Fintype.card (d J) : ℂ)).congr
          (.of_forall fun h ↦ by ring)).smul_const _
  rw [isotypicProj_eq_sum, _root_.sum_apply]
  simp only [h0]
  have := D.irreducible J
  split_ifs with hJ
  · subst hJ
    have hd : (Fintype.card (d J) : ℂ) ≠ 0 :=
      card_ne_zero m
    simp only [integral_mul_star_self (D.continuous_rep J) (D.unitary J), ite_and, mul_ite,
      mul_zero, ite_smul, zero_smul, mul_inv_cancel₀ hd, one_smul]
    simp
  · have := D.irreducible J'
    have := D.inequivalent hJ
    simp only [integral_mul_star_of_isEmpty_equiv (D.continuous_rep J) (D.continuous_rep J')
      (D.unitary J), mul_zero, zero_smul, Finset.sum_const_zero]

end CompactGroup

end LGT

end
