/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SectorEntropy
import LGTLean.Net.SymmetrySectors

/-!
# The entropy of the sectors is at most the entropy of a separating part

Let `𝓗 = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` be the sectors of a symmetry `𝒢`, and let `ρ` be a density operator
that commutes with `𝒢` and has the weights `P_k` in the sectors. Let a part `𝓕` of the system be
given by isometries `I_a : 𝓕 → 𝓗` with orthogonal ranges, and let `ρ` live on these ranges:
`ρ_𝓕 = ∑_a I_a† ρ I_a` has the trace one as well. **If `𝒢` acts on the ranges through `𝓕` alone**,
`g I_a = I_a g_𝓕` with `g_𝓕` independent of `a`, then

`∑_k (η(P_k) + P_k log d_k) ≤ S(ρ_𝓕)`, `η t = -t log t`

(`LGT.tsum_sector_le_of_separator`).

*Proof.* `ρ_𝓕` commutes with the operators `g_𝓕`, so its eigenspaces are sums of irreducible
subspaces `W` for them. The subspaces `I_a W` for all `a` are equivalent, so they belong to one
sector `k`, and `dim W = d_k`. Every eigenvalue `r` of `ρ_𝓕` with an eigenvector in the sector
`k` occurs `d_k` times there, `d_k r ≤ P_k`, and
`∑ η(r) ≥ ∑ r log (d_k / P_k) = η(P_k) + P_k log d_k`.

For a lattice gauge theory `𝓕` is the space of the links between two regions: the gauge
transformations of one region act on the other only through these links.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {𝒢 : Set (𝓗 →L[ℂ] 𝓗)} {K : Type*} {d : K → ℕ} {M : K → Type*}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗}

/-! ### The sector of an irreducible subspace -/

section Irreducible

variable (𝒢 J) in
/-- An operator that commutes with `𝒢` has a matrix element between `W` and the sector `k`. -/
def MeetsSector (W : Submodule ℂ 𝓗) (k : K) : Prop :=
  ∃ T : 𝓗 →L[ℂ] 𝓗, (∀ g ∈ 𝒢, Commute g T) ∧
    ∃ w ∈ W, ∃ (m : M k) (α : Fin (d k)), ⟪J ⟨k, α⟩ (ketL2 m), T w⟫_ℂ ≠ 0

variable (J) in
/-- The irreducible subspace of a basis vector of the second factor of a sector. -/
abbrev sectorCopy (k : K) (m : M k) : Submodule ℂ 𝓗 :=
  Submodule.span ℂ (Set.range fun α ↦ J ⟨k, α⟩ (ketL2 m))

instance (k : K) (m : M k) : FiniteDimensional ℂ (sectorCopy J k m) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem mem_sectorCopy (k : K) (m : M k) (α : Fin (d k)) :
    J ⟨k, α⟩ (ketL2 m) ∈ sectorCopy J k m := Submodule.subset_span ⟨α, rfl⟩

theorem finrank_sectorCopy (hJ : IsSectorSum J) (k : K) (m : M k) :
    Module.finrank ℂ (sectorCopy J k m) = d k := by
  classical
  have h1 : Orthonormal ℂ fun α : Fin (d k) ↦ J ⟨k, α⟩ (ketL2 m) := by
    refine ⟨fun α ↦ ?_, fun α β h ↦ hJ.inner_eq_zero _ _ (fun h' ↦ h (by simpa using h')) _ _⟩
    rw [LinearIsometry.norm_map]
    exact orthonormal_ketL2.1 m
  rw [finrank_span_eq_card h1.linearIndependent, Fintype.card_fin]

theorem finrank_le_of_partialIsometry {W W' : Submodule ℂ 𝓗} [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ W'] {V : 𝓗 →L[ℂ] 𝓗} (h1 : star V * V = W.starProjection)
    (h2 : V * star V = W'.starProjection) : Module.finrank ℂ W ≤ Module.finrank ℂ W' := by
  have h3 : ∀ w ∈ W, star V (V w) = w := fun w hw ↦ by
    rw [← mul_apply_eq_comp, h1, Submodule.starProjection_eq_self_iff.2 hw]
  have h4 : ∀ w ∈ W, V w ∈ W' := fun w hw ↦ by
    rw [← Submodule.starProjection_eq_self_iff, ← h2, mul_apply_eq_comp, h3 w hw]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((V : 𝓗 →ₗ[ℂ] 𝓗).restrict h4 : W →ₗ[ℂ] W')) fun w w' h ↦ Subtype.ext ?_
  have h5 : V w = V w' := congrArg Subtype.val h
  rw [← h3 w w.property, h5, h3 w' w'.property]

variable (hJ : IsSymmetrySectors 𝒢 J) (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {W : Submodule ℂ 𝓗}
  [FiniteDimensional ℂ W] (hW : IsIrreducibleSubspace 𝒢 W)

include hJ h𝒢 hW

theorem MeetsSector.exists_partialIsometry {k : K} (h : MeetsSector 𝒢 J W k) :
    ∃ (m : M k) (V : 𝓗 →L[ℂ] 𝓗), (∀ g ∈ 𝒢, Commute g V) ∧ star V * V = W.starProjection ∧
      V * star V = (sectorCopy J k m).starProjection := by
  obtain ⟨T, hT, w, hw, m, α, h0⟩ := h
  refine ⟨m, LGT.exists_partialIsometry h𝒢 hW (hJ.irreducible k m) hT fun h1 ↦ h0 ?_⟩
  have h2 := DFunLike.congr_fun h1 w
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 hw] at h2
  rw [← Submodule.starProjection_eq_self_iff.2 (mem_sectorCopy (J := J) k m α),
    Submodule.inner_starProjection_left_eq_right, h2]
  simp

/-- **The dimension of an irreducible subspace** is that of its sector. -/
theorem MeetsSector.finrank_eq {k : K} (h : MeetsSector 𝒢 J W k) :
    Module.finrank ℂ W = d k := by
  obtain ⟨m, V, -, h1, h2⟩ := h.exists_partialIsometry hJ h𝒢 hW
  rw [← finrank_sectorCopy hJ.toIsSectorSum k m]
  refine le_antisymm (finrank_le_of_partialIsometry h1 h2) (finrank_le_of_partialIsometry
    (V := star V) ?_ ?_)
  · rwa [star_star]
  · rwa [star_star]

/-- **An irreducible subspace has one sector.** -/
theorem MeetsSector.unique {k k' : K} (h : MeetsSector 𝒢 J W k) (h' : MeetsSector 𝒢 J W k') :
    k = k' := by
  by_contra hk
  obtain ⟨m, V, hV, h1, h2⟩ := h.exists_partialIsometry hJ h𝒢 hW
  obtain ⟨m', V', hV', h1', h2'⟩ := h'.exists_partialIsometry hJ h𝒢 hW
  obtain ⟨α⟩ : Nonempty (Fin (d k')) := ⟨⟨0, hJ.pos k'⟩⟩
  set x := J ⟨k', α⟩ (ketL2 m') with hx
  have hx1 : (V' * star V') x = x := by
    rw [h2', Submodule.starProjection_eq_self_iff.2 (mem_sectorCopy (J := J) k' m' α)]
  -- the operator from the sector `k'` to the sector `k` vanishes
  have h3 : (V * star V') x = 0 := by
    have hc : ∀ g ∈ 𝒢, Commute g (V * star V') := fun g hg ↦
      (hV g hg).mul_right (commute_star_of_commute h𝒢 hV' g hg)
    obtain ⟨S, hS⟩ := (hJ.isSectorial_iff _).2 hc k'
    have h4 : (sectorCopy J k m).starProjection ((V * star V') x) = (V * star V') x := by
      rw [← h2]
      calc (V * star V) ((V * star V') x) = (V * (star V * V) * star V') x := by
            simp only [mul_apply_eq_comp]
        _ = (V * (star V' * V') * star V') x := by rw [h1, h1']
        _ = (V * star V') ((V' * star V') x) := by simp only [mul_apply_eq_comp]
        _ = _ := by rw [hx1]
    rw [← h4, Submodule.starProjection_apply_eq_zero_iff, hx, hS]
    refine Submodule.mem_orthogonal _ _ |>.2 fun u hu ↦ ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨β, rfl⟩ := hu
      exact hJ.inner_eq_zero _ _ (fun h ↦ hk (congrArg Sigma.fst h)) _ _
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  have h5 : x = 0 := by
    rw [← hx1]
    calc (V' * star V') x = (V' * star V') ((V' * star V') x) := by rw [hx1, hx1]
      _ = (V' * (star V' * V') * star V') x := by simp only [mul_apply_eq_comp]
      _ = V' (star V ((V * star V') x)) := by rw [h1', ← h1]; simp only [mul_apply_eq_comp]
      _ = 0 := by rw [h3, map_zero, map_zero]
  have h6 : ‖x‖ = 1 := by
    rw [hx, LinearIsometry.norm_map]
    exact orthonormal_ketL2.1 m'
  rw [h5, norm_zero] at h6
  exact zero_ne_one h6

omit h𝒢 [FiniteDimensional ℂ W] in
/-- Every irreducible subspace has a sector. -/
theorem exists_meetsSector : ∃ k, MeetsSector 𝒢 J W k := by
  by_contra! h
  refine hW.ne_bot ((Submodule.eq_bot_iff _).2 fun w hw ↦ ?_)
  refine hJ.eq_zero_of_sectorPart fun ⟨k, α⟩ ↦ ?_
  ext m
  by_contra h0
  refine h k ⟨1, fun g _ ↦ Commute.one_right g, w, hw, m, α, fun h1 ↦ h0 ?_⟩
  rw [← inner_ketL2, inner_sectorPart_mk]
  exact h1

end Irreducible

/-! ### The entropy bound -/

section Separator

variable {𝓕 : Type*} [NormedAddCommGroup 𝓕] [InnerProductSpace ℂ 𝓕] [CompleteSpace 𝓕] {A Q : Type*}
  {I : A → 𝓕 →ₗᵢ[ℂ] 𝓗} {Ψ : Q → 𝓗}

variable (I Ψ) in
/-- The vectors `I_a† Ψ_q`, with the density operator `∑_a I_a† ρ I_a`. -/
def separatorFamily (q : A × Q) : 𝓕 :=
  ContinuousLinearMap.adjoint (I q.1).toContinuousLinearMap (Ψ q.2)

variable (𝒢 I) in
/-- The operators by which `𝒢` acts on `𝓕`. -/
def separatorSymmetry : Set (𝓕 →L[ℂ] 𝓕) := {h | ∃ g ∈ 𝒢, ∀ a x, g (I a x) = I a (h x)}

/-- **An elementary bound**: if the numbers `p_j` of a sector sum to `P` and each is at most
`P / d`, their entropy is at least `η(P) + P log d`. -/
theorem negMulLog_add_le_tsum {ι : Type*} {p : ι → ℝ} {P δ : ℝ} (hp : ∀ i, 0 < p i)
    (hP : HasSum p P) (hP1 : P ≤ 1) (hδ : 1 ≤ δ) (h : ∀ i, δ * p i ≤ P) :
    ENNReal.ofReal (Real.negMulLog P) + ENNReal.ofReal (P * Real.log δ) ≤
      ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) := by
  have hP0 : 0 ≤ P := hP.nonneg fun i ↦ (hp i).le
  rcases hP0.eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 : ∀ i, p i * (Real.log δ - Real.log P) ≤ Real.negMulLog (p i) := fun i ↦ by
    have h2 := Real.log_le_log (mul_pos (by linarith) (hp i)) (h i)
    rw [Real.log_mul (by linarith) (hp i).ne'] at h2
    rw [Real.negMulLog]
    nlinarith [hp i]
  have h2 : 0 ≤ Real.log δ - Real.log P :=
    sub_nonneg.2 ((Real.log_nonpos hP0 hP1).trans (Real.log_nonneg hδ))
  rw [← ENNReal.ofReal_add (Real.negMulLog_nonneg hP0 hP1) (mul_nonneg hP0 (Real.log_nonneg hδ))]
  have h3 := hP.mul_right (Real.log δ - Real.log P)
  calc _ = ENNReal.ofReal (P * (Real.log δ - Real.log P)) := by
        rw [Real.negMulLog]; congr 1; ring
    _ = ∑' i, ENNReal.ofReal (p i * (Real.log δ - Real.log P)) := by
        rw [← h3.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun i ↦ mul_nonneg (hp i).le h2) h3.summable]
    _ ≤ _ := tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal (h1 i)

variable (hJ : IsSymmetrySectors 𝒢 J) (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢)
  (hort : ∀ a a', a ≠ a' → ∀ x y, ⟪I a x, I a' y⟫_ℂ = 0)
  (hact : ∀ g ∈ 𝒢, ∃ h : 𝓕 →L[ℂ] 𝓕, ∀ a x, g (I a x) = I a (h x))

omit [CompleteSpace 𝓗] in
include hact in
theorem commute_transfer [CompleteSpace 𝓗] (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) (a a' : A) :
    ∀ g ∈ 𝒢, Commute g ((I a').toContinuousLinearMap ∘L
      ContinuousLinearMap.adjoint (I a).toContinuousLinearMap) := fun g hg ↦ by
  obtain ⟨h, hh⟩ := hact g hg
  obtain ⟨h', hh'⟩ := hact _ (h𝒢 g hg)
  have h1 : ∀ x, ContinuousLinearMap.adjoint (I a).toContinuousLinearMap (g x) =
      h (ContinuousLinearMap.adjoint (I a).toContinuousLinearMap x) := fun x ↦ by
    refine ext_inner_left ℂ fun y ↦ ?_
    have h2 : ∀ u v, ⟪h' u, v⟫_ℂ = ⟪u, h v⟫_ℂ := fun u v ↦ by
      rw [← (I a).inner_map_map, ← hh', ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, hh, (I a).inner_map_map]
    rw [← h2, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪I a y, g x⟫_ℂ = ⟪I a (h' y), x⟫_ℂ
    rw [← hh', ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change g (I a' _) = I a' (ContinuousLinearMap.adjoint (I a).toContinuousLinearMap (g x))
  rw [h1, hh]
  rfl

omit [CompleteSpace 𝓕] in
theorem separator_adjoint_inner [CompleteSpace 𝓕] (a : A) (x : 𝓕) (y : 𝓗) :
    ⟪x, ContinuousLinearMap.adjoint (I a).toContinuousLinearMap y⟫_ℂ = ⟪I a x, y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

include h𝒢 hact in
theorem star_separator {g : 𝓗 →L[ℂ] 𝓗} (hg : g ∈ 𝒢) {h : 𝓕 →L[ℂ] 𝓕}
    (hh : ∀ a x, g (I a x) = I a (h x)) (a : A) (x : 𝓕) : star g (I a x) = I a (star h x) := by
  obtain ⟨h', hh'⟩ := hact _ (h𝒢 g hg)
  rw [hh']
  refine congrArg _ (ext_inner_right ℂ fun v ↦ ?_)
  rw [← (I a).inner_map_map, ← hh', ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, hh, (I a).inner_map_map,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

include h𝒢 hact in
theorem star_mem_separatorSymmetry : ∀ h ∈ separatorSymmetry 𝒢 I,
    star h ∈ separatorSymmetry 𝒢 I := by
  rintro h ⟨g, hg, hh⟩
  exact ⟨star g, h𝒢 g hg, star_separator h𝒢 hact hg hh⟩

/-- The matrix elements of the partial trace. -/
theorem hasSum_inner_separatorFamily (hΨ : Summable fun q ↦ ‖Ψ q‖ ^ 2)
    (hF : Summable fun q ↦ ‖separatorFamily I Ψ q‖ ^ 2) (x y : 𝓕) :
    HasSum (fun a ↦ ⟪I a x, densityOperator Ψ (I a y)⟫_ℂ)
      ⟪x, densityOperator (separatorFamily I Ψ) y⟫_ℂ := by
  refine (hasSum_densityOperator_inner hF x y).prod_fiberwise fun a ↦ ?_
  refine (hasSum_densityOperator_inner hΨ (I a x) (I a y)).congr_fun fun q ↦ ?_
  rw [separatorFamily, separator_adjoint_inner]
  congr 1
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

include h𝒢 hact in
theorem commute_separatorSymmetry (hΨ : Summable fun q ↦ ‖Ψ q‖ ^ 2)
    (hF : Summable fun q ↦ ‖separatorFamily I Ψ q‖ ^ 2)
    (hρ : ∀ g ∈ 𝒢, Commute g (densityOperator Ψ)) :
    ∀ h ∈ separatorSymmetry 𝒢 I, Commute h (densityOperator (separatorFamily I Ψ)) := by
  rintro h ⟨g, hg, hh⟩
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left]
  refine (hasSum_inner_separatorFamily hΨ hF _ y).unique
    ((hasSum_inner_separatorFamily hΨ hF x (h y)).congr_fun fun a ↦ ?_)
  have h1 := star_separator h𝒢 hact hg hh a x
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_left, ← hh, ← mul_apply_eq_comp, (hρ g hg).eq,
    mul_apply_eq_comp]

/-- The image of an irreducible subspace of `𝓕` is irreducible. -/
theorem isIrreducibleSubspace_map {W : Submodule ℂ 𝓕}
    (hact : ∀ g ∈ 𝒢, ∃ h : 𝓕 →L[ℂ] 𝓕, ∀ a x, g (I a x) = I a (h x))
    (hW : IsIrreducibleSubspace (separatorSymmetry 𝒢 I) W) (a : A) :
    IsIrreducibleSubspace 𝒢 (W.map (I a).toLinearMap) := by
  have hinj : Function.Injective (I a).toLinearMap := (I a).injective
  refine ⟨fun h ↦ hW.ne_bot ((Submodule.eq_bot_iff _).2 fun w hw ↦ hinj ?_), ?_,
    fun W' hW' hinv ↦ ?_⟩
  · rw [map_zero]
    exact (Submodule.eq_bot_iff _).1 h _ ⟨w, hw, rfl⟩
  · rintro g hg _ ⟨w, hw, rfl⟩
    obtain ⟨h, hh⟩ := hact g hg
    exact ⟨h w, hW.invariant h ⟨g, hg, hh⟩ w hw, (hh a w).symm⟩
  · have h1 : (W'.comap (I a).toLinearMap).map (I a).toLinearMap = W' := by
      rw [Submodule.map_comap_eq, inf_eq_right]
      exact hW'.trans (LinearMap.map_le_range)
    have h2 : W'.comap (I a).toLinearMap ≤ W := fun w hw ↦ by
      obtain ⟨w', hw', h3⟩ := hW' hw
      exact hinj h3 ▸ hw'
    have h3 : IsInvariantSubspace (separatorSymmetry 𝒢 I) (W'.comap (I a).toLinearMap) := by
      rintro h ⟨g, hg, hh⟩ w hw
      change I a (h w) ∈ W'
      rw [← hh]
      exact hinv g hg _ hw
    rcases hW.eq_of_le _ h2 h3 with h4 | h4
    · left; rw [← h1, h4, Submodule.map_bot]
    · right; rw [← h1, h4]

include hJ h𝒢 hact in
/-- **All copies of an irreducible subspace of `𝓕` belong to one sector.** -/
theorem exists_sector_of_separator [Nonempty A] {W : Submodule ℂ 𝓕} [FiniteDimensional ℂ W]
    (hW : IsIrreducibleSubspace (separatorSymmetry 𝒢 I) W) :
    ∃ k, Module.finrank ℂ W = d k ∧ ∀ a, ∀ w ∈ W, ∀ k' ≠ k, ∀ α,
      sectorPart J ⟨k', α⟩ (I a w) = 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h0 := isIrreducibleSubspace_map hact hW a₀
  obtain ⟨k, hk⟩ := exists_meetsSector hJ h0
  refine ⟨k, ?_, fun a w hw k' hk' α ↦ ?_⟩
  · rw [← hk.finrank_eq hJ h𝒢 h0]
    exact (Submodule.equivMapOfInjective _ (I a₀).injective W).finrank_eq
  · ext m
    by_contra h1
    refine hk' (MeetsSector.unique hJ h𝒢 h0 (W := W.map (I a₀).toLinearMap)
      ⟨_, commute_transfer hact h𝒢 a₀ a, I a₀ w, ⟨w, hw, rfl⟩, m, α, fun h2 ↦ h1 ?_⟩ hk)
    rw [← inner_ketL2, inner_sectorPart_mk]
    have h3 : ContinuousLinearMap.adjoint (I a₀).toContinuousLinearMap (I a₀ w) = w :=
      ext_inner_left ℂ fun y ↦ by rw [separator_adjoint_inner, (I a₀).inner_map_map]
    rw [ContinuousLinearMap.comp_apply, h3] at h2
    exact h2

include hJ h𝒢 hort hact in
/-- **The entropy of the sectors is at most the entropy of a separating part.** -/
theorem tsum_sector_le_of_separator (hΨ : HasSum (fun q ↦ ‖Ψ q‖ ^ 2) 1)
    (hF : HasSum (fun q ↦ ‖separatorFamily I Ψ q‖ ^ 2) 1)
    (hρ : ∀ g ∈ 𝒢, Commute g (densityOperator Ψ)) :
    ∃ (ι : Type) (u : ι → 𝓕) (p : ι → ℝ), IsEigenfamily (separatorFamily I Ψ) u p ∧
      ∑' k, (ENNReal.ofReal (Real.negMulLog (sectorWeight J Ψ k)) +
        ENNReal.ofReal (sectorWeight J Ψ k * Real.log (d k))) ≤
      ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) := by
  classical
  have hJ' := hJ.toIsSectorSum
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (hF.unique hasSum_empty)
  obtain ⟨ι, W, r, hfin, hr, hW, -, hu, -⟩ := exists_isEigenfamily_irreducible
    (star_mem_separatorSymmetry h𝒢 hact) hF.summable
    (commute_separatorSymmetry h𝒢 hact hΨ.summable hF.summable hρ)
  choose κ hκ hκ0 using fun i ↦ exists_sector_of_separator hJ h𝒢 hact (hW i)
  set 𝔧 := Σ i, Fin (Module.finrank ℂ (W i))
  set u : 𝔧 → 𝓕 := fun q ↦ (stdOrthonormalBasis ℂ (W q.1) q.2 : 𝓕) with hudef
  refine ⟨𝔧, u, fun q ↦ r q.1, hu, ?_⟩
  set P := sectorWeight J Ψ with hP
  have hP1 : HasSum P 1 := hJ'.hasSum_weights hΨ
  have hP0 : ∀ k, 0 ≤ P k := fun k ↦ sectorWeight_nonneg k
  have hr1 : HasSum (fun q : 𝔧 ↦ r q.1) 1 := hu.hasSum_eigenvalues hF
  let F (k : K) := {q : 𝔧 // κ q.1 = k}
  -- the projection onto a sector
  have hproj : ∀ (q : 𝔧) (a : A) (z : 𝓗),
      ⟪I a (u q), z⟫_ℂ = ⟪I a (u q), sectorLift J (κ q.1) 1 z⟫_ℂ := fun q a z ↦ by
    have h1 : sectorLift J (κ q.1) 1 (I a (u q)) = I a (u q) := by
      refine hJ'.ext_sectorPart fun ⟨k', α⟩ ↦ ?_
      by_cases hk : k' = κ q.1
      · subst hk
        rw [hJ'.sectorPart_sectorLift_self]
        rfl
      · rw [hκ0 q.1 a _ (stdOrthonormalBasis ℂ (W q.1) q.2).property k' hk, sectorLift_apply,
          map_sum]
        exact Finset.sum_eq_zero fun β _ ↦
          hJ'.sectorPart_of_ne (fun h ↦ hk (congrArg Sigma.fst h)) _
    conv_lhs => rw [← h1]
    have h2 : star (sectorLift J (κ q.1) 1) = sectorLift J (κ q.1) 1 := by
      rw [IsSectorSum.star_sectorLift, star_one]
    conv_lhs => rw [← h2]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hIu : Orthonormal ℂ fun q : A × 𝔧 ↦ I q.1 (u q.2) := by
    refine ⟨fun q ↦ by rw [LinearIsometry.norm_map]; exact hu.orthonormal.1 _, ?_⟩
    rintro ⟨a, q⟩ ⟨a', q'⟩ h
    by_cases ha : a = a'
    · subst ha
      change ⟪I a (u q), I a (u q')⟫_ℂ = 0
      rw [(I a).inner_map_map]
      exact hu.orthonormal.2 fun h' ↦ h (by rw [h'])
    · exact hort a a' ha _ _
  -- the eigenvalues in a sector sum to at most its weight
  have hle : ∀ k, ∑' q : F k, ENNReal.ofReal (r q.val.1) ≤ ENNReal.ofReal (P k) := fun k ↦ by
    have h1 : ∀ q : F k, ENNReal.ofReal (r q.val.1) = ∑' b : Q, ∑' a : A,
        ENNReal.ofReal (‖⟪I a (u q.val), sectorLift J k 1 (Ψ b)⟫_ℂ‖ ^ 2) := fun ⟨q, hq⟩ ↦ by
      subst hq
      have h2 := hu.hasSum_sq hF.summable q
      rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h2.summable,
        tsum_prod', tsum_comm]
      refine tsum_congr fun b ↦ tsum_congr fun a ↦ ?_
      rw [← hproj, separatorFamily, separator_adjoint_inner]
    have h3 : ENNReal.ofReal (P k) = ∑' b, ENNReal.ofReal (‖sectorLift J k 1 (Ψ b)‖ ^ 2) := by
      have h4 := hJ'.hasSum_sectorWeight hΨ k
      rw [hP, ← h4.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h4.summable,
        tsum_prod', tsum_comm]
      refine tsum_congr fun b ↦ ?_
      rw [hJ'.sq_norm_sectorLift, tsum_fintype, ENNReal.ofReal_sum_of_nonneg
        fun _ _ ↦ sq_nonneg _]
      rfl
    simp only [h1]
    rw [h3, tsum_comm]
    refine tsum_le_tsum fun b ↦ ?_
    have h5 : Orthonormal ℂ fun q : F k × A ↦ I q.2 (u q.1.val) :=
      hIu.comp (fun q : F k × A ↦ (q.2, q.1.val)) fun q q' h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.2) h.1
    have h6 := h5.tsum_inner_products_le (sectorLift J k 1 (Ψ b))
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h6)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (h5.inner_products_summable _), tsum_prod']
  -- so they sum to the weight
  let σ : (Σ k, F k) ≃ 𝔧 := Equiv.sigmaFiberEquiv fun q : 𝔧 ↦ κ q.1
  have hs : HasSum (fun q : Σ k, F k ↦ r q.2.val.1) 1 := σ.hasSum_iff.2 hr1
  have hFs : ∀ k, Summable fun q : F k ↦ r q.val.1 := fun k ↦
    hs.summable.comp_injective (sigma_mk_injective (i := k))
  have hle' : ∀ k, ∑' q : F k, r q.val.1 ≤ P k := fun k ↦ by
    have h1 := hle k
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ (hr _).le) (hFs k)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hP0 k)).1 h1
  have heq : ∀ k, HasSum (fun q : F k ↦ r q.val.1) (P k) := fun k ↦ by
    have h1 := hP1.sub (hs.sigma fun k ↦ (hFs k).hasSum)
    rw [sub_self] at h1
    have h2 := congrFun ((hasSum_zero_iff_of_nonneg fun k ↦ sub_nonneg.2 (hle' k)).1 h1) k
    have h3 : P k = ∑' q : F k, r q.val.1 := sub_eq_zero.1 h2
    rw [h3]
    exact (hFs k).hasSum
  rw [← σ.tsum_eq, tsum_sigma']
  refine tsum_le_tsum fun k ↦ negMulLog_add_le_tsum (fun q ↦ hr _) (heq k)
    (by simpa using sum_le_hasSum {k} (fun i _ ↦ hP0 i) hP1)
    (by exact_mod_cast hJ'.pos k) fun ⟨⟨i, c⟩, hq⟩ ↦ ?_
  let emb : Fin (Module.finrank ℂ (W i)) ↪ F k := ⟨fun c ↦ ⟨⟨i, c⟩, hq⟩, fun c c' h ↦ by
    exact eq_of_heq (Sigma.mk.inj (Subtype.mk.inj h)).2⟩
  have h1 := sum_le_hasSum (Finset.univ.map emb) (fun q _ ↦ (hr _).le) (heq k)
  rw [Finset.sum_map] at h1
  change ∑ _c : Fin (Module.finrank ℂ (W i)), r i ≤ P k at h1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hκ i] at h1
  have h2 : κ i = k := hq
  rwa [h2] at h1

end Separator

end LGT

end
