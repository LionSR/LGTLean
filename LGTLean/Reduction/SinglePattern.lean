/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FiniteTerm
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.TwoPatterns
import LGTLean.Reduction.TwoVacua
import LGTLean.Reduction.VacuumExchangeSpace
import LGTLean.Reduction.VacuumTransport

/-!
# One pattern

The case of `LGT.PatternGap.exists_gap_observable` where the energies vanish in one configuration
`p` only. Then `H = ∑_b h_b + ∑_X V_X` has one ground state with a gap on every closed subspace `F`
that contains `1_p` and is preserved by the local operators, and the ground state lies in every
smaller subspace with the same properties, for example in a sector of a conserved quantity
(`LGT.PatternGap.exists_isGappedGroundStateOn_of_pattern`).

The spaces of local operators with symmetries satisfy the hypothesis on the operators on few sites
for all sets of sites, if every site has an energy that vanishes only in the state of `p`
(`LGT.PatternGap.isPatternSpace_of_single`). The supports may be restricted to a class of sets that
contains the unions of its sets that meet (`LGT.PatternGap.isPatternSpace_of_single_of_class`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.UniformTrotter Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-! ### The spaces of local operators -/

section Space

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {q : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]
  {𝒲 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {p : 𝔼 → κ}

/-- **The local operators above one pattern, with supports in a class `𝒮`** that contains the unions
of its sets that meet, for example the connected sets: for `X ∈ 𝒮` a configuration without energy
inside `X` agrees on `X` with `p`, so that every local operator is a number there. -/
theorem isPatternSpace_of_single_of_class [Fintype B] {𝒮 : Set (Finset 𝔼)}
    (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) q r)
    (hC : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hh : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y)
    (hCh : ∀ U ∈ 𝒲, ∀ b x y, U (ketL2 y) x ≠ 0 → h b x = h b y)
    (hp : ∀ X ∈ 𝒮, ∀ x, (∀ b, I b ⊆ X → h b x = 0) → ∀ e ∈ X, x e = p e) (n₀ : ℕ) :
    IsPatternSpace h I (symmetricSpace h I q r 𝒮 𝒲) n₀ where
  toIsLocalSpace := isLocalSpace_symmetricSpace hr h𝒮 hC
    fun _ hX _ hA ↦ ((mem_symmetricSpace hX).1 hA).2.1
  diagonal_mul _ _ hA _ _ hD := diagonal_mul_mem_symmetricSpace hh hCh hA hD
  scalar X _ A hA hAs := by
    classical
    by_cases hX : X ∈ 𝒮
    swap
    · refine ⟨0, ?_, by simpa using hA⟩
      rw [eq_zero_of_mem_symmetricSpace hX hA]
      simp [patternPart]
    obtain ⟨hA1, hA2, hA3⟩ := (mem_symmetricSpace hX).1 hA
    have hreal : ((A (ketL2 p) p).re : ℂ) = A (ketL2 p) p := by
      refine Complex.conj_eq_iff_re.1 ?_
      have h1 := star_ketL2_apply A p p
      rw [hAs.star_eq] at h1
      exact h1.symm
    refine ⟨(A (ketL2 p) p).re, ?_, ?_⟩
    swap
    · refine Submodule.sub_mem _ hA (Submodule.smul_mem _ _ ((mem_symmetricSpace hX).2
        ⟨one_mem _, fun b _ x y hxy ↦ ?_, fun U _ ↦ Commute.one_right U⟩))
      by_contra h0
      refine hxy ?_
      change ketL2 y x = 0
      rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (by rw [h1])]
    rw [hreal]
    have hcut (x : 𝔼 → κ) : energyLabel h I X x = 0 ↔ ∀ b, I b ⊆ X → h b x = 0 := by
      refine ⟨fun h1 b hb ↦ ?_, fun h1 ↦ funext fun b ↦ ?_⟩
      · have h2 := congrFun h1 b
        rwa [energyLabel, ite_eq_left hb] at h2
      · rw [energyLabel]
        split_ifs with hb
        exacts [h1 b hb, rfl]
    refine ext_ketL2_apply fun x y ↦ ?_
    change patternCut h I X (A (patternCut h I X (ketL2 y))) x =
      A (ketL2 p) p * patternCut h I X (ketL2 y) x
    rw [patternCut, labelCut_ketL2]
    by_cases hy : energyLabel h I X y = 0
    swap
    · rw [ite_eq_right hy, map_zero, map_zero]
      simp
    rw [ite_eq_left hy, labelCut_apply]
    have hyp := hp X hX y ((hcut y).1 hy)
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left hy, ketL2_apply, ite_eq_left rfl, mul_one]
      exact apply_self_congr hA1 hyp
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero]
      split_ifs with hx
      swap
      · rfl
      have hxp := hp X hX x ((hcut x).1 hx)
      by_cases hout : ∃ e ∉ X, x e ≠ y e
      · exact apply_eq_zero_of_mem_fermionRegion hA1 hout
      push Not at hout
      exact (hxy (funext fun e ↦ by
        by_cases he : e ∈ X
        exacts [(hxp e he).trans (hyp e he).symm, hout e he])).elim

/-- **The local operators above one pattern**: a configuration without energy inside `X` agrees on
`X` with `p`, so that every local operator is a number there. -/
theorem isPatternSpace_of_single [Fintype B] (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) q r)
    (hC : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hh : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y)
    (hCh : ∀ U ∈ 𝒲, ∀ b x y, U (ketL2 y) x ≠ 0 → h b x = h b y)
    (hp : ∀ (X : Finset 𝔼) x, (∀ b, I b ⊆ X → h b x = 0) → ∀ e ∈ X, x e = p e) (n₀ : ℕ) :
    IsPatternSpace h I (symmetricSpace h I q r Set.univ 𝒲) n₀ :=
  isPatternSpace_of_single_of_class (fun _ _ _ _ _ ↦ Set.mem_univ _) hr hC hh hCh
    (fun X _ ↦ hp X) n₀

end Space

/-! ### The ground state -/

/-- **One ground state above one pattern.** The hypotheses on `h`, `𝒞`, `V` are those of
`LGT.PatternGap.exists_gap_observable`. Let the energies vanish in the configuration `p` only, let
`F' ≤ F` be closed subspaces that contain `1_p` and are preserved by the local operators, by the
phases of `H₀ = ∑_b h_b` and by the restrictions to finite sets that exhaust the configurations,
and let `Δ₀` be a lower bound of `H₀` on the functions in `F` that vanish at `p`. With
`η = 3 J |𝔼| e^{-κ₀ n₀ / 2}` and `2 η < (1 - C a) Δ₀` there is a normalized ground state in
`F'` with the gap `(1 - C a) Δ₀ - 2 η` on `F`. Moreover, for every configuration `x` there is a
trial state with a mean energy above that of the ground state by at most
`(1 + C a) ∑_b h_b(x) + 2 η`, in every closed subspace that contains `1_x` and is preserved by the
local operators. -/
theorem exists_isGappedGroundStateOn_of_pattern {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 n₀ → IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {p : 𝔼 → κ} {F F' : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      (∀ x, (∀ b, h b x = 0) ↔ x = p) → F' ≤ F →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → IsClosed (F' : Set (ConfigL2 𝔼 κ)) → ketL2 p ∈ F' →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F', T ψ ∈ F') →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F', phase (fun x ↦ ∑ b, h b x) s ψ ∈ F') →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) →
      (∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, χ p = 0 → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ Ω ∈ F', ∃ E : ℝ, IsGappedGroundStateOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ω E
        ((1 - C * a) * Δ₀ - 2 * η) ∧
        ∀ (F₁ : Submodule ℂ (ConfigL2 𝔼 κ)), IsClosed (F₁ : Set (ConfigL2 𝔼 κ)) →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F₁, T ψ ∈ F₁) → ∀ x, ketL2 x ∈ F₁ →
          HasTrialState F₁ (fun x ↦ ∑ b, h b x) (∑ X, V X)
            (E + (1 + C * a) * ∑ b, h b x + 2 * η) := by
  obtain ⟨a₀, C, ha₀, hC, hCa', H⟩ := exists_transform_two_sided hκ
  have hCa : C * a₀ ≤ 1 := hCa'.trans (by norm_num)
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B _ _ _ h I J n₀ 𝒞 V v a hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha p F F' d' S D Δ₀ η hpat
    hFF hFc hFc' hpF hF𝒞 hF𝒞' hphase hphase' hd' hdd hFS hD hDmono hDex hDF hΔ₀ hgap hη hηΔ
  obtain ⟨U, E, hU, hUF, hlow, habs, -, -, A', hA⟩ := H hJ hn₀ hh hI h𝒞 hV hVs hw ha0 ha
  have hstar := hA.exists_star
  rw [← hη] at hlow habs
  have hform : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      Summable (fun x ↦ (∑ b, h b x) * ‖U ψ x‖ ^ 2) ∧
        (1 - C * a) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 ≤
          (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 + η * ‖ψ‖ ^ 2 ∧
        (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re - E * ‖ψ‖ ^ 2 ≤
          (1 + C * a) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 + η * ‖ψ‖ ^ 2 := fun ψ φ hφ ↦ by
    obtain ⟨h1, h2⟩ := habs ψ φ hφ
    have h3 := abs_le.1 h2
    exact ⟨h1, by linarith [h3.1], by linarith [h3.2]⟩
  have hpos : ∀ b x, 0 ≤ h b x := fun b x ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  have hCa1 : 0 ≤ 1 - C * a := by
    linarith [(mul_le_mul_of_nonneg_left ha hC).trans hCa]
  have hUnorm : ∀ ψ, ‖U ψ‖ = ‖ψ‖ := ContinuousLinearMap.norm_map_of_mem_unitary hU
  have hlb : ∀ ψ φ : ConfigL2 𝔼 κ, (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
      (E - η) * ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re := fun ψ φ hφ ↦ by
    have h1 : 0 ≤ (1 - C * a) * ∑' x, (∑ b, h b x) * ‖U ψ x‖ ^ 2 :=
      mul_nonneg hCa1 (tsum_nonneg fun x ↦
        mul_nonneg (Finset.sum_nonneg fun b _ ↦ hpos b x) (sq_nonneg _))
    linarith [(hform ψ φ hφ).2.1]
  have hUgap : ∀ (F : Submodule ℂ (ConfigL2 𝔼 κ)) (Δ₀ : ℝ), IsClosed (F : Set (ConfigL2 𝔼 κ)) →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, (∀ x, (∀ b, h b x = 0) → χ x = 0) →
        Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
          Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      ∀ ψ ∈ F, (∀ x, (∀ b, h b x = 0) → U ψ x = 0) → ∀ φ : ConfigL2 𝔼 κ,
        (∀ x, φ x = (∑ b, h b x : ℝ) * ψ x) →
        (E + (1 - C * a) * Δ₀ - η) * ‖ψ‖ ^ 2 ≤ (⟪ψ, φ + (∑ X, V X) ψ⟫_ℂ).re :=
    fun F Δ₀ hFc hF' _ hgap ψ hψF hψ φ hφ ↦ by
      obtain ⟨h1, h2, -⟩ := hform ψ φ hφ
      have h3 := hgap (U ψ) (hUF F hFc hF' ψ hψF) hψ h1
      rw [hUnorm] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hCa1
      linarith
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU).2
  have hadj : ∀ ψ φ, ⟪star U ψ, φ⟫_ℂ = ⟪ψ, U φ⟫_ℂ := fun ψ φ ↦
    ContinuousLinearMap.adjoint_inner_left U φ ψ
  set w₀ := star U (ketL2 p) with hw₀
  have hw₀0 : w₀ ≠ 0 := fun h0 ↦ by
    have h1 := hU1 (ketL2 p)
    rw [← hw₀, h0, map_zero] at h1
    have h2 := LocalCutoff.norm_ketL2_eq_one p
    rw [← h1, norm_zero] at h2
    exact zero_ne_one h2
  have hTs : IsSelfAdjoint (∑ X, V X) := isSelfAdjoint_sum _ fun X _ ↦ hVs X
  have hdom : ∀ {w z : ConfigL2 𝔼 κ}, (∀ x, z x = (∑ b, h b x : ℝ) * w x + (∑ X, V X) w x) →
      ∀ x, (z - (∑ X, V X) w) x = (∑ b, h b x : ℝ) * w x := fun hz x ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]
  -- the low states on a subspace
  have key : ∀ K : Submodule ℂ (ConfigL2 𝔼 κ), K ≤ F → IsClosed (K : Set (ConfigL2 𝔼 κ)) →
      ketL2 p ∈ K → (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ K, T ψ ∈ K) →
      (∀ s, ∀ ψ ∈ K, phase (fun x ↦ ∑ b, h b x) s ψ ∈ K) →
      ∃ (Ψ : Unit → ConfigL2 𝔼 κ) (E' : Unit → ℝ), IsGappedGroundSpaceOn K
        (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E' (E - η) (E + η - (E - η))
          (E + (1 - C * a) * Δ₀ - η - (E - η)) := fun K hKF hKc hpK hK𝒞 hKph ↦ by
    have : CompleteSpace K := hKc.completeSpace_coe
    have hUK' : ∀ ψ ∈ K, star U ψ ∈ K := star_apply_mem_of_forall h𝒞.star_mem hUF hKc hK𝒞
    have hTK : ∀ ψ ∈ K, (∑ X, V X) ψ ∈ K := fun ψ hψ ↦ by
      rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun X _ ↦ hK𝒞 X _ (hV.mem X) ψ hψ
    refine exists_isGappedGroundSpaceOn_of_trialStates (K := K)
      (d := fun x ↦ ∑ b, h b x) (T := ∑ X, V X) hd' hdd (fun ψ hψ ↦ hFS ψ (hKF hψ)) hTs hTK hKph hD
      hDmono hDex (e := fun _ ↦ w₀) (fun _ ↦ hUK' _ hpK) (LinearIndependent.of_subsingleton () hw₀0)
      (by linarith) (fun w hw ↦ ?_) (fun w _ z hz ↦ by simpa using hlb w _ (hdom hz))
      fun w hwK hwe z hz ↦ ?_
    · have hwp : ∀ x, (∃ b, h b x ≠ 0) → U w x = 0 := fun x hx ↦ by
        rw [Set.range_const, Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        rw [map_smul, hU1, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right, smul_zero]
        rintro rfl
        obtain ⟨b, hb⟩ := hx
        exact hb ((hpat _).2 rfl b)
      obtain ⟨φ, hφ, hφ'⟩ := hlow w hwp
      refine ⟨(E : ℂ) • w + φ, fun x ↦ (hφ' x).symm, ?_⟩
      have h1 : (⟪w, φ⟫_ℂ).re ≤ η * ‖w‖ ^ 2 :=
        (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hφ (norm_nonneg _)).trans (le_of_eq (by ring))))
      rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
        ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [← RCLike.re_eq_complex_re] at h1
      linarith
    · have h1 := hUgap F Δ₀ hFc hF𝒞 hΔ₀ (fun χ hχ hχp ↦
        hgap χ hχ (hχp _ ((hpat _).2 rfl))) w (hKF hwK) (fun x hx ↦ by
          obtain rfl := (hpat x).1 hx
          rw [← inner_ketL2, ← hadj]
          exact hwe ()) _ (hdom hz)
      simpa using h1
  obtain ⟨Ψ, E₁, hΨ⟩ := key F le_rfl hFc (hFF hpF) hF𝒞 hphase
  obtain ⟨Ψ', E₂, hΨ'⟩ := key F' hFF hFc' hpF hF𝒞' hphase'
  -- the ground state of the smaller space is the same one
  have hmem : Ψ' () ∈ Submodule.span ℂ (Set.range Ψ) :=
    hΨ.mem_span_of_eigen hD hDmono hDex hDF (hFF (hΨ'.mem ())) (E₁ := E₂ ())
      (by linarith [hΨ'.energy_le ()]) (hΨ'.eigen ())
  rw [Set.range_unique, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have h1 := hΨ'.orthonormal.1 ()
    rw [← hc, h0, zero_smul, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨Ψ (), ?_, E₁ (), ⟨hΨ.mem (), hΨ.orthonormal.1 (), hΨ.eigen (), fun y hy hfin h0 ↦ ?_⟩,
    fun F₁ hF₁c hF₁ x hx ↦ ?_⟩
  · have h1 : Ψ () = c⁻¹ • Ψ' () := by
      rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (hΨ'.mem ())
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hΨ.gap y hy hfin fun _ ↦ h0)
    linarith [hΨ.energy_le ()]
  · -- a trial state
    classical
    obtain ⟨φ, hφ⟩ := exists_diag_of_finite (d := fun x ↦ ∑ b, h b x) (z := (ketL2 x :
      ConfigL2 𝔼 κ)) ((Set.finite_singleton x).subset fun y hy ↦ by
        by_contra h0
        refine hy ?_
        rw [ketL2_apply]
        exact ite_eq_right fun h1 ↦ h0 h1)
    obtain ⟨φ', hφ'⟩ := hstar _ φ hφ
    have h1 : ‖star U (ketL2 x)‖ = 1 := by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU),
        LocalCutoff.norm_ketL2_eq_one]
    refine ⟨star U (ketL2 x), star_apply_mem_of_forall h𝒞.star_mem hUF hF₁c hF₁ _ hx, h1, φ', hφ',
      ?_⟩
    have h2 := (hform _ φ' hφ').2.2
    have h3 : ∑' y, (∑ b, h b y) * ‖U (star U (ketL2 x)) y‖ ^ 2 = ∑ b, h b x := by
      rw [hU1, tsum_eq_single x fun y hy ↦ by rw [ketL2_apply, ite_eq_right hy]; simp, ketL2_apply,
        ite_eq_left rfl]
      simp
    rw [h1, h3, one_pow, mul_one, mul_one] at h2
    linarith [hΨ.le_energy ()]

end PatternGap

end LGT

end
