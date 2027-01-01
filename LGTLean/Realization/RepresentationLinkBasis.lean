/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsFourier
import LGTLean.Realization.RepresentativeFunctionsCutoff
import LGTLean.Realization.FluxRepresentative

/-!
# The basis of the link space adapted to the irreducible representations

Let `D` be a faithful continuous unitary matrix representation of a compact group `G`. The functions
`√d_J conj D^J_{ac}`, for `J` in a complete family of irreducible unitary representations, are a
basis of the representative functions of `D` (`LGT.RepFunctions.repBasis`), orthonormal in `L²(G)`
(`LGT.RepFunctions.haarInner_eq_repBasis`). That they span the space algebraically, without a
closure, follows from the finite-dimensional spaces of representative functions that the
translations preserve (`LGT.RepFunctions.exists_mem_coeffSpan_inv`).

The file mentions no gauge theory.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace RepFunctions

open CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The function `h ↦ φ(ρ(h) v)` of a linear functional `φ` and a vector `v` of a finite-dimensional
invariant subspace is a combination of matrix coefficients. -/
private theorem exists_mem_coeffSpan_functional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H))
    (hρ : ∀ v, ∃ (κ : Type) (_ : Fintype κ) (u : κ → C(G, ℂ)) (w : κ → H),
      ∀ h, ρ h v = ∑ k, u k h • w k)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W] (hW : ∀ h, ∀ v ∈ W, ρ h v ∈ W) (φ : H →ₗ[ℂ] ℂ)
    {v : H} (hv : v ∈ W) : ∃ F ∈ R.coeffSpan, ∀ h, F h = φ (ρ h v) := by
  have hcont : ∀ v, Continuous fun h ↦ ρ h v := fun v ↦ by
    obtain ⟨κ, _, u, w, h⟩ := hρ v
    simp_rw [h]
    exact continuous_finsetSum _ fun k _ ↦ (u k).continuous.smul continuous_const
  let φ' : W →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (φ ∘ₗ W.subtype)
  let u : W := (InnerProductSpace.toDual ℂ W).symm φ'
  obtain ⟨F, hF, h⟩ := R.exists_mem_coeffSpan ρ hcont W hW (u : H) hv
  refine ⟨F, hF, fun x ↦ (h x).trans ?_⟩
  exact InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := (⟨ρ x v, hW x v hv⟩ : W)) (y := φ')

include μ hD in
/-- The function `h ↦ f(h⁻¹)` is a combination of the matrix coefficients of the irreducible
representations. -/
theorem exists_mem_coeffSpan_inv [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (f : Space D) :
    ∃ F ∈ R.coeffSpan, ∀ h, F h = f.val h⁻¹ := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ
    isCompact_univ (by simp)
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : Space D, inner ℂ x y = haarInner μ hD hU x y := fun _ _ ↦ rfl
  let e : G → (Space D ≃ₗ[ℂ] Space D) := fun g ↦
    LinearEquiv.ofLinearMap (leftHom D g) (leftHom D g⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  let ρ : G →* (Space D ≃ₗᵢ[ℂ] Space D) :=
    { toFun := fun g ↦ (e g).isometryOfInner fun x y ↦ haarInner_leftHom μ hD hU g x y
      map_one' := LinearIsometryEquiv.ext fun x ↦ by
        change leftHom D 1 x = x
        rw [map_one]; rfl
      map_mul' := fun g g' ↦ LinearIsometryEquiv.ext fun x ↦ by
        change leftHom D (g * g') x = leftHom D g (leftHom D g' x)
        rw [map_mul]; rfl }
  have hρ : ∀ g x, ρ g x = leftHom D g x := fun _ _ ↦ rfl
  obtain ⟨W, hW, hf⟩ := exists_isCutoff_mem f
  have := hW.finite
  obtain ⟨F, hF, h⟩ := exists_mem_coeffSpan_functional R ρ (fun v ↦ by
    obtain ⟨κ, _, u, w, h⟩ := exists_apply_mul_eq v
    exact ⟨κ, inferInstance, fun k ↦ ⟨fun h ↦ (u k).val h⁻¹,
      (continuous hD (u k)).comp continuous_inv⟩, w, leftHom_eq_sum h⟩)
    W (fun g v hv ↦ hW.leftHom_mem g v hv) (eval 1).toLinearMap hf
  refine ⟨F, hF, fun x ↦ (h x).trans ?_⟩
  change f.val (x⁻¹ * 1) = _
  rw [mul_one]

section Basis

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  (hinj : Function.Injective D)

/-- The normalized function `√d_J conj D^J_{ac}` of the link space. -/
def repFun (k : Σ J, d J × d J) : Space D :=
  (Real.sqrt (Fintype.card (d k.1)) : ℂ) •
    (exists_val_eq_star_rep μ hD R hU hinj k.1 k.2.1 k.2.2).choose

theorem repFun_apply (k : Σ J, d J × d J) (g : G) : (repFun μ hD R hU hinj k).val g =
    (Real.sqrt (Fintype.card (d k.1)) : ℂ) * star (R.rep k.1 g k.2.1 k.2.2) := by
  rw [← (exists_val_eq_star_rep μ hD R hU hinj k.1 k.2.1 k.2.2).choose_spec g]
  rfl

/-- The functions `√d_J conj D^J_{ac}` are orthonormal, by the great orthogonality theorem. -/
theorem haarInner_repFun [DecidableEq ι] (k l : Σ J, d J × d J) :
    haarInner μ hD hU (repFun μ hD R hU hinj k) (repFun μ hD R hU hinj l) =
      if k = l then 1 else 0 := by
  obtain ⟨J, a, b⟩ := k
  obtain ⟨K, a', b'⟩ := l
  have h : haarInner μ hD hU (repFun μ hD R hU hinj ⟨J, a, b⟩) (repFun μ hD R hU hinj ⟨K, a', b'⟩) =
      ((Real.sqrt (Fintype.card (d J)) : ℂ) * (Real.sqrt (Fintype.card (d K)) : ℂ)) *
        ∫ g, R.rep J g a b * star (R.rep K g a' b') ∂μ := by
    rw [haarInner_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [repFun_apply, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  rw [h]
  have := R.irreducible J
  have := R.irreducible K
  by_cases hJK : J = K
  · subst hJK
    rw [integral_mul_star_self (R.continuous_rep J) (R.unitary J)]
    have : Nonempty (d J) := ⟨a⟩
    have h0 : (Fintype.card (d J) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    by_cases h2 : a = a' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h0]
    · rw [ite_eq_right h2, mul_zero, ite_eq_right]
      rintro h3
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h3
      exact h2 h3
  · have := R.inequivalent (Ne.symm hJK)
    rw [integral_mul_star_of_isEmpty_equiv (R.continuous_rep K) (R.continuous_rep J) (R.unitary K),
      mul_zero, ite_eq_right]
    exact fun h3 ↦ hJK (congrArg Sigma.fst h3)

/-- The functions `√d_J conj D^J_{ac}` span the link space. -/
theorem span_repFun : ⊤ ≤ Submodule.span ℂ (Set.range (repFun μ hD R hU hinj)) := by
  intro f _
  obtain ⟨F, hF, hf⟩ := exists_mem_coeffSpan_inv μ hD R hU f
  have key : ∀ F ∈ R.coeffSpan, ∃ f' ∈ Submodule.span ℂ (Set.range (repFun μ hD R hU hinj)),
      ∀ h, f'.val h = F h⁻¹ := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨J, a, b⟩, rfl⟩ := hx
      have : Nonempty (d J) := ⟨a⟩
      have h0 : (Real.sqrt (Fintype.card (d J)) : ℂ) ≠ 0 := by
        have : (0 : ℝ) < Fintype.card (d J) := by exact_mod_cast Fintype.card_pos
        exact_mod_cast (Real.sqrt_pos.2 this).ne'
      refine ⟨(Real.sqrt (Fintype.card (d J)) : ℂ)⁻¹ • repFun μ hD R hU hinj ⟨J, b, a⟩,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun h ↦ ?_⟩
      change _ * (repFun μ hD R hU hinj ⟨J, b, a⟩).val h = _
      rw [repFun_apply, inv_mul_cancel_left₀ h0, IrrepFamily.coeff_apply,
        map_inv_apply_eq_star _ (R.unitary J h)]
    | zero => exact ⟨0, zero_mem _, fun _ ↦ rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', h1⟩ := hx
      obtain ⟨y', hy', h2⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', fun h ↦ congrArg₂ (· + ·) (h1 h) (h2 h)⟩
    | smul r x _ hx =>
      obtain ⟨x', hx', h1⟩ := hx
      exact ⟨r • x', Submodule.smul_mem _ _ hx', fun h ↦ congrArg (r * ·) (h1 h)⟩
  obtain ⟨f', hf', h⟩ := key F hF
  have : f = f' := ext fun g ↦ by rw [h, hf, inv_inv]
  rwa [this]

theorem linearIndependent_repFun : LinearIndependent ℂ (repFun μ hD R hU hinj) := by
  classical
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ
    isCompact_univ (by simp)
  let core := haarCore μ hD hU
  let _ : NormedAddCommGroup (Space D) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D) := InnerProductSpace.ofCore core.toCore
  exact (orthonormal_iff_ite.2 (haarInner_repFun μ hD R hU hinj)).linearIndependent

/-- **The basis `√d_J conj D^J_{ac}` of the link space.** -/
def repBasis : Module.Basis (Σ J, d J × d J) ℂ (Space D) :=
  .mk (linearIndependent_repFun μ hD R hU hinj) (span_repFun μ hD R hU hinj)

@[simp]
theorem repBasis_apply (k : Σ J, d J × d J) :
    repBasis μ hD R hU hinj k = repFun μ hD R hU hinj k :=
  Module.Basis.mk_apply _ _ _

/-- The basis is orthonormal in `L²(G)`. -/
theorem haarInner_eq_repBasis (f f' : Space D) :
    haarInner μ hD hU f f' = basisInner (repBasis μ hD R hU hinj) f f' := by
  classical
  exact haarInner_eq_basisInner_of_basis μ hD hU _
    (fun i j ↦ by rw [repBasis_apply, repBasis_apply, haarInner_repFun]) f f'

end Basis

end RepFunctions

end LGT

end
