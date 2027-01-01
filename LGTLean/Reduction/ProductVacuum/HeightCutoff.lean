/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Subsystem

/-!
# The vacuum of a system with a cutoff of the states of every site

Let `H = Σ_e ε_e + ρ Σ_i V_i` be a Hermitian weak perturbation of a product vacuum, `ρ < 1`, and
let the states of every site have a height, which vanishes in the vacuum state and is raised by at
most one by every `V_i`. The system with a cutoff keeps a part of the states of every site, among
them all states of height at most `N`, and the matrix elements of `H` between them
(`LGT.ProductVacuum.IsHeightCutoff`). The expectation values of an operator `O` on the sites `s` in
the two vacua differ by at most

`4 w e^{|s|/k} ρ^{N+1}`, `w` a bound of the norm of `O`

(`LGT.ProductVacuum.IsHeightCutoff.norm_vacuumExpectation_sub_le`). The constant does not depend on
the number of sites: the norms of the global states play no role.

*Proof.* The iterate `T_n` of the cluster equation has components of height at most `n` only,
because the exponential of a creation operator does not raise the greatest height of its
components. Hence `T_n` is the same in the two systems for `n ≤ N`
(`LGT.ProductVacuum.IsHeightCutoff.restrictL1_clusterIterate`). For real couplings `z` the
expectation values are those of the vectors `e^T |o⟩`, and they differ by `O(z^{N+1})`, with a
constant that may depend on the number of sites. They are analytic in the complex coupling and
bounded uniformly in the number of sites, and the Schwarz lemma of order `N + 1` gives the claim.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Filter Topology Metric Asymptotics
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Two lemmas of analysis -/

section Analysis

/-- The exponential of an operator preserves the closed subspaces that the operator preserves. -/
theorem exp_apply_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {K : Submodule ℂ V} (hK : IsClosed (K : Set V)) {A : V →L[ℂ] V} (h : ∀ f ∈ K, A f ∈ K) {f : V}
    (hf : f ∈ K) : NormedSpace.exp A f ∈ K := by
  have hpow : ∀ n : ℕ, (A ^ n) f ∈ K := fun n ↦ by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact h _ ih
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (ContinuousLinearMap.apply ℂ V f)
  refine hK.mem_of_tendsto h1 (Eventually.of_forall fun s ↦ K.sum_mem fun n _ ↦ ?_)
  exact K.smul_mem _ (hpow n)

/-- An analytic function that vanishes to the order `n` along the real axis vanishes to this
order. -/
theorem isBigO_of_isBigO_real {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {n : ℕ}
    (h : (fun t : ℝ ↦ f t) =O[𝓝[≠] 0] fun t ↦ t ^ n) : f =O[𝓝 0] fun z ↦ z ^ n := by
  by_cases htop : analyticOrderAt f 0 = ⊤
  · rw [analyticOrderAt_eq_top] at htop
    have h1 : f =ᶠ[𝓝 0] fun _ ↦ 0 := htop
    exact h1.trans_isBigO (isBigO_zero _ _)
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_ne_top).1 htop
  set m := analyticOrderNatAt f 0 with hm
  simp only [sub_zero, smul_eq_mul] at hfg
  have hnm : n ≤ m := by
    by_contra hlt
    push Not at hlt
    have hre : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    have h1 : (fun t : ℝ ↦ g t) =O[𝓝[≠] 0] fun t ↦ t ^ (n - m) := by
      obtain ⟨C, hC⟩ := h.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, hre.eventually hfg, self_mem_nhdsWithin] with t ht ht' ht0
      have ht1 : 0 < ‖t‖ := norm_pos_iff.2 ht0
      rw [ht', norm_mul, norm_pow, Complex.norm_real, norm_pow] at ht
      rw [norm_pow]
      have e : ‖t‖ ^ n = ‖t‖ ^ m * ‖t‖ ^ (n - m) := by rw [← pow_add]; congr 1; omega
      rw [e] at ht
      have : ‖t‖ ^ m * ‖g t‖ ≤ ‖t‖ ^ m * (C * ‖t‖ ^ (n - m)) := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have h2 : Tendsto (fun t : ℝ ↦ t ^ (n - m)) (𝓝[≠] 0) (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ ↦ t ^ (n - m)) (𝓝 0) (𝓝 (0 ^ (n - m))) :=
        (continuous_pow _).tendsto 0
      rw [zero_pow (by omega)] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.comp hre) (h1.trans_tendsto h2))
  have h4 : (fun z : ℂ ↦ z ^ m * g z) =O[𝓝 0] fun z ↦ z ^ m * 1 :=
    (isBigO_refl _ _).mul (hg.continuousAt.isBigO_one ℂ)
  refine (hfg.trans_isBigO h4).trans ?_
  simp only [mul_one]
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [norm_pow, norm_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg z) (mem_ball_zero_iff.1 hz).le hnm

end Analysis

/-! ### The restriction of the states of the sites -/

section Restrict

variable {E : Type*} [Fintype E] [DecidableEq E] {X Y : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)] (j : ∀ e, Y e ↪ X e)
  {o : Config X} {o' : Config Y}

/-- The configurations of the restricted states as configurations. -/
def includeConfig (y : Config Y) : Config X := fun e ↦ j e (y e)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)] in
theorem includeConfig_injective : Function.Injective (includeConfig j) := fun _ _ h ↦
  funext fun e ↦ (j e).injective (congrFun h e)

/-- The restriction of the functions of the configurations. -/
def restrictL1 : L1 (Config X) →L[ℂ] L1 (Config Y) :=
  ∑ y, (PiLp.proj 1 (fun _ : Config X ↦ ℂ) (includeConfig j y)).smulRight (ket y)

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
@[simp]
theorem restrictL1_apply (f : L1 (Config X)) (y : Config Y) :
    restrictL1 j f y = f (includeConfig j y) := by
  simp [restrictL1, ket_apply]

/-- **The restriction is multiplicative in the algebra of excitations.** -/
theorem restrictL1_creation (ho : includeConfig j o' = o) (T : Config X → ℂ) (f : L1 (Config X)) :
    restrictL1 j (creation (.trivial o) T f) =
      creation (.trivial o') (fun y ↦ T (includeConfig j y)) (restrictL1 j f) := by
  have hv : ∀ e, j e (o' e) = o e := fun e ↦ congrFun ho e
  have hjv : ∀ (y : Config Y) e, includeConfig j y e = o e ↔ y e = o' e := fun y e ↦ by
    rw [← hv e]
    exact (j e).injective.eq_iff
  have hket : ∀ x : Config X, restrictL1 j
      (creation (.trivial o) T (ket x)) = creation (.trivial o') (fun y ↦ T (includeConfig j y))
        (restrictL1 j (ket x)) := fun x ↦ by
    by_cases hx : ∃ y, includeConfig j y = x
    · obtain ⟨y, rfl⟩ := hx
      have h1 : restrictL1 j (ket (includeConfig j y)) = ket y := by
        ext z
        rw [restrictL1_apply, ket_apply, ket_apply]
        exact if_congr (includeConfig_injective j).eq_iff rfl rfl
      rw [h1, creation_ket, creation_ket, map_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
        (⟨includeConfig j, includeConfig_injective j⟩ : Config Y ↪ Config X)))
        fun u _ hu ↦ ?_, Finset.sum_map]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul, create_trivial_ket, create_trivial_ket]
        have hap : Apart o (includeConfig j u) (includeConfig j y) ↔ Apart o' u y :=
          forall_congr' fun e ↦ or_congr (hjv u e) (hjv y e)
        change T (includeConfig j u) • _ = _
        congr 1
        by_cases h2 : Apart o' u y
        · rw [ite_eq_left h2]
          refine (congrArg _ (ite_eq_left (hap.2 h2))).trans ?_
          have h3 : join o (includeConfig j u) (includeConfig j y) =
              includeConfig j (join o' u y) := funext fun e ↦ by
            have h4 := hjv u e
            by_cases h5 : u e = o' e
            · rw [join, ite_eq_left (h4.2 h5), includeConfig, includeConfig, join, ite_eq_left h5]
            · rw [join, ite_eq_right fun h ↦ h5 (h4.1 h), includeConfig, includeConfig, join,
                ite_eq_right h5]
          refine (congrArg (fun x ↦ restrictL1 j (ket x)) h3).trans ?_
          ext z
          rw [restrictL1_apply, ket_apply, ket_apply]
          exact if_congr (includeConfig_injective j).eq_iff rfl rfl
        · rw [ite_eq_right h2]
          exact (congrArg _ (ite_eq_right fun h ↦ h2 (hap.1 h))).trans (map_zero _)
      · rw [map_smul, create_trivial_ket]
        split_ifs with h2
        · have h3 : restrictL1 j (ket (join o u (includeConfig j y))) = 0 := by
            ext z
            rw [restrictL1_apply, ket_apply, ite_eq_right]
            · rfl
            intro h4
            refine hu (Finset.mem_map.2 ⟨fun e ↦ if u e = o e then o' e else z e,
              Finset.mem_univ _, funext fun e ↦ ?_⟩)
            have h5 := congrFun h4 e
            change j e (if u e = o e then o' e else z e) = u e
            split_ifs with h6
            · rw [hv, h6]
            · simpa [join, h6, includeConfig] using h5
          rw [h3, smul_zero]
        · rw [map_zero, smul_zero]
    · have h1 : restrictL1 j (ket x) = 0 := by
        ext z
        rw [restrictL1_apply, ket_apply, ite_eq_right fun h ↦ hx ⟨z, h⟩]
        rfl
      rw [h1, map_zero, creation_ket, map_sum]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [map_smul, create_trivial_ket]
      split_ifs with h2
      · have h3 : restrictL1 j (ket (join o u x)) = 0 := by
          ext z
          rw [restrictL1_apply, ket_apply, ite_eq_right]
          · rfl
          intro h4
          refine hx ⟨fun e ↦ if x e = o e then o' e else z e, funext fun e ↦ ?_⟩
          have h5 := congrFun h4 e
          change j e (if x e = o e then o' e else z e) = x e
          split_ifs with h6
          · rw [hv, h6]
          · have h7 := (h2 e).resolve_right h6
            simpa [join, h7, includeConfig] using h5
        rw [h3, smul_zero]
      · rw [map_zero, smul_zero]
  rw [apply_eq_sum _ f, map_sum]
  conv_rhs => rw [← sum_smul_ket f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hket, map_smul, map_smul]

end Restrict

/-! ### Functions of bounded height -/

section Height

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} (h : ∀ e, X e → ℕ)

/-- The functions of the configurations with heights at most `m`. -/
def heightSpace (m : ℕ) : Submodule ℂ (L1 (Config X)) where
  carrier := {f | ∀ x, (∃ e, m < h e (x e)) → f x = 0}
  add_mem' hf hg x hx := by rw [PiLp.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by rw [PiLp.smul_apply, hf x hx, smul_zero]

variable {h} {m : ℕ}

omit [(e : E) → DecidableEq (X e)] in
theorem isClosed_heightSpace : IsClosed (heightSpace h m : Set (L1 (Config X))) :=
  Submodule.isClosed_of_finiteDimensional _

omit [DecidableEq E] [(e : E) → Fintype (X e)] in
theorem ket_vacuum_mem_heightSpace (hh : ∀ e, h e (o e) = 0) (m : ℕ) :
    ket o ∈ heightSpace h m := fun x ⟨e, he⟩ ↦ by
  rw [ket_apply, ite_eq_right]
  rintro rfl
  rw [hh] at he
  omega

/-- A creation operator of functions of bounded height does not raise the greatest height. -/
theorem creation_mem_heightSpace {T : Config X → ℂ} (hT : WithLp.toLp 1 T ∈ heightSpace h m)
    {f : L1 (Config X)} (hf : f ∈ heightSpace h m) :
    creation (.trivial o) T f ∈ heightSpace h m := by
  rw [apply_eq_sum]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  by_cases hy : ∃ e, m < h e (y e)
  · rw [hf y hy, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  rw [creation_ket]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx : ∃ e, m < h e (x e)
  · have h1 : T x = 0 := hT x hx
    rw [h1, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  rw [create_trivial_ket]
  split_ifs
  · intro z ⟨e, he⟩
    rw [ket_apply, ite_eq_right]
    rintro rfl
    push Not at hx hy
    simp only [join] at he
    split_ifs at he
    · exact absurd he (not_lt.2 (hy e))
    · exact absurd he (not_lt.2 (hx e))
  · exact Submodule.zero_mem _

omit [Fintype E] [DecidableEq E] [(e : E) → Fintype (X e)] [(e : E) → DecidableEq (X e)] in
theorem heightSpace_mono {m m' : ℕ} (hm : m ≤ m') :
    heightSpace (X := X) h m ≤ heightSpace h m' := fun _ hf x ⟨e, he⟩ ↦ hf x ⟨e, hm.trans_lt he⟩

omit [(e : E) → DecidableEq (X e)] in
/-- A matrix that raises the heights by at most one. -/
theorem ofMatrix_mem_heightSpace {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ x y, A x y ≠ 0 → ∀ e, h e (x e) ≤ h e (y e) + 1) {f : L1 (Config X)}
    (hf : f ∈ heightSpace h m) : ofMatrix A f ∈ heightSpace h (m + 1) := fun x ⟨e, he⟩ ↦ by
  rw [ofMatrix_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hxy : A x y = 0
  · rw [hxy, zero_mul]
  · have := hA x y hxy e
    have h1 : f y = 0 := hf y ⟨e, by omega⟩
    exact mul_eq_zero_of_right _ h1

theorem exp_creation_mem_heightSpace {T : Config X → ℂ} (hT : WithLp.toLp 1 T ∈ heightSpace h m)
    {f : L1 (Config X)} (hf : f ∈ heightSpace h m) :
    NormedSpace.exp (creation (.trivial o) T) f ∈ heightSpace h m :=
  exp_apply_mem isClosed_heightSpace (fun _ ↦ creation_mem_heightSpace hT) hf

theorem exp_neg_creation_mem_heightSpace {T : Config X → ℂ}
    (hT : WithLp.toLp 1 T ∈ heightSpace h m) {f : L1 (Config X)} (hf : f ∈ heightSpace h m) :
    NormedSpace.exp (-creation (.trivial o) T) f ∈ heightSpace h m :=
  exp_apply_mem isClosed_heightSpace (fun g hg ↦ by
    rw [neg_apply]
    exact Submodule.neg_mem _ (creation_mem_heightSpace hT hg)) hf

end Height

/-! ### The iterates of the system with a cutoff -/

variable {E : Type*} [Fintype E] [DecidableEq E] {X Y : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)] {ι : Type*}
  {S : ι → Finset E}

/-- **A system with a cutoff of the states of every site.** The system `Φ'` on the states `Y e`
consists of the matrix elements of the system `Φ` on the states `X e` of a site, `j e` includes
`Y e` in `X e`, every term of `Φ` raises the height `h` of every site by at most one, and all states
of height at most `N` are kept. -/
structure IsHeightCutoff (j : ∀ e, Y e ↪ X e) (h : ∀ e, X e → ℕ) (N : ℕ) (o : Config X)
    (o' : Config Y) (ε : ∀ e, X e → ℝ) (ε' : ∀ e, Y e → ℝ) (Φ : Interaction X S)
    (Φ' : Interaction Y S) : Prop where
  /-- The vacuum is kept. -/
  vacuum : includeConfig j o' = o
  /-- The energies of the sites. -/
  energy : ∀ e a, ε' e a = ε e (j e a)
  /-- The terms are the matrix elements. -/
  term : ∀ i, Φ'.term i = (Φ.term i).submatrix (includeConfig j) (includeConfig j)
  /-- The vacuum has height zero. -/
  height_vacuum : ∀ e, h e (o e) = 0
  /-- The terms raise the heights by at most one. -/
  raises : ∀ i x y, Φ.term i x y ≠ 0 → ∀ e, h e (x e) ≤ h e (y e) + 1
  /-- The states of small height are kept. -/
  exists_eq : ∀ e a, h e a ≤ N → ∃ a', j e a' = a

namespace IsHeightCutoff

variable [Fintype ι] {j : ∀ e, Y e ↪ X e} {h : ∀ e, X e → ℕ} {N : ℕ} {o : Config X} {o' : Config Y}
  {ε : ∀ e, X e → ℝ} {ε' : ∀ e, Y e → ℝ} {Φ : Interaction X S} {Φ' : Interaction Y S}
  (hc : IsHeightCutoff j h N o o' ε ε' Φ Φ')
include hc

omit [Fintype ι] in
theorem exists_includeConfig {x : Config X} (hx : ¬∃ e, N < h e (x e)) :
    ∃ y, includeConfig j y = x := by
  push Not at hx
  choose y hy using fun e ↦ hc.exists_eq e (x e) (hx e)
  exact ⟨y, funext hy⟩

omit [Fintype ι] in
/-- A sum over the configurations of small height is a sum over the kept configurations. -/
theorem sum_eq {F : Config X → ℂ} (hF : ∀ x, (∃ e, N < h e (x e)) → F x = 0) :
    ∑ x, F x = ∑ y, F (includeConfig j y) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
    (⟨includeConfig j, includeConfig_injective j⟩ : Config Y ↪ Config X))) fun x _ hx ↦ ?_,
    Finset.sum_map]
  · rfl
  · refine hF x (by_contra fun h1 ↦ hx ?_)
    obtain ⟨y, hy⟩ := hc.exists_includeConfig h1
    exact Finset.mem_map.2 ⟨y, Finset.mem_univ _, hy⟩

omit [Fintype ι] in
theorem restrictL1_ofMatrix (A : Matrix (Config X) (Config X) ℂ) {f : L1 (Config X)}
    (hf : f ∈ heightSpace h N) : restrictL1 j (ofMatrix A f) =
      ofMatrix (A.submatrix (includeConfig j) (includeConfig j)) (restrictL1 j f) := by
  ext y
  rw [restrictL1_apply, ofMatrix_apply, ofMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mulVec,
    dotProduct, hc.sum_eq fun x hx ↦ mul_eq_zero_of_right _ (hf x hx)]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [Matrix.submatrix_apply, restrictL1_apply]

omit [Fintype ι] in
/-- The matrix elements between functions of small height. -/
theorem dotProduct_eq (A : Matrix (Config X) (Config X) ℂ) {f : L1 (Config X)}
    (hf : f ∈ heightSpace h N) : star (WithLp.ofLp f) ⬝ᵥ (A *ᵥ WithLp.ofLp f) =
      star (WithLp.ofLp (restrictL1 j f)) ⬝ᵥ
        (A.submatrix (includeConfig j) (includeConfig j) *ᵥ WithLp.ofLp (restrictL1 j f)) := by
  have h1 := hc.restrictL1_ofMatrix A hf
  rw [dotProduct, dotProduct, hc.sum_eq fun x hx ↦ by
    rw [Pi.star_apply, hf x hx, star_zero, zero_mul]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h2 := congrArg (fun g : L1 (Config Y) ↦ g y) h1
  simp only [restrictL1_apply, ofMatrix_apply] at h2
  rw [Pi.star_apply, Pi.star_apply, restrictL1_apply, h2]

theorem hamiltonian_coupled (c : ι → ℂ) : (coupled Φ' c).hamiltonian =
    (coupled Φ c).hamiltonian.submatrix (includeConfig j) (includeConfig j) := by
  ext x y
  simp only [LocalInteraction.hamiltonian, coupled_term, hc.term, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.submatrix_apply]

theorem raises_hamiltonian (c : ι → ℂ) (x y : Config X) (hxy : (coupled Φ c).hamiltonian x y ≠ 0)
    (e : E) : h e (x e) ≤ h e (y e) + 1 := by
  rw [LocalInteraction.hamiltonian, Matrix.sum_apply] at hxy
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact hc.raises i x y (fun h0 ↦ hi (by rw [coupled_term, Matrix.smul_apply, h0, smul_zero])) e

omit [Fintype ι] in
theorem energy_includeConfig (y : Config Y) :
    ProductVacuum.energy ε (includeConfig j y) = ProductVacuum.energy ε' y :=
  Finset.sum_congr rfl fun e _ ↦ (hc.energy e (y e)).symm

/-- The iterate `n` has components of height at most `n`. -/
theorem clusterIterate_mem_heightSpace (c : ι → ℂ) (n : ℕ) :
    WithLp.toLp 1 (clusterIterate o ε Φ n c) ∈ heightSpace h n := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    intro x hx
    change clusterIterate o ε Φ (n + 1) c x = 0
    rw [clusterIterate_succ, clusterStep, ← LocalInteraction.hamiltonian]
    have h1 := exp_neg_creation_mem_heightSpace (o := o)
      (fun x hx ↦ ih x (let ⟨e, he⟩ := hx; ⟨e, by omega⟩))
      (ofMatrix_mem_heightSpace (hc.raises_hamiltonian c)
        (exp_creation_mem_heightSpace (o := o) ih (ket_vacuum_mem_heightSpace hc.height_vacuum n)))
      x hx
    have h2 : conjExp (creation (.trivial o) (clusterIterate o ε Φ n c))
        (ofMatrix (coupled Φ c).hamiltonian) (ket o) x = 0 := h1
    rw [h2, neg_zero, zero_div]

omit [Fintype ι] in
theorem restrictL1_ket_vacuum : restrictL1 j (ket o) = ket o' := by
  ext y
  rw [restrictL1_apply, ket_apply, ket_apply]
  refine if_congr ?_ rfl rfl
  rw [← hc.vacuum]
  exact (includeConfig_injective j).eq_iff

omit [Fintype ι] in
theorem restrictL1_exp_creation (T : Config X → ℂ) (f : L1 (Config X)) :
    restrictL1 j (NormedSpace.exp (creation (.trivial o) T) f) =
      NormedSpace.exp (creation (.trivial o') fun y ↦ T (includeConfig j y)) (restrictL1 j f) :=
  exp_intertwine (restrictL1_creation j hc.vacuum T) f

/-- **The iterates of the two systems agree** up to the order `N` of the cutoff. -/
theorem restrictL1_clusterIterate (c : ι → ℂ) {n : ℕ} (hn : n ≤ N) (y : Config Y) :
    clusterIterate o ε Φ n c (includeConfig j y) = clusterIterate o' ε' Φ' n c y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have ih' : (fun y ↦ clusterIterate o ε Φ n c (includeConfig j y)) =
        clusterIterate o' ε' Φ' n c := funext fun y ↦ ih (by omega) y
    rw [clusterIterate_succ, clusterIterate_succ, clusterStep, clusterStep,
      ← LocalInteraction.hamiltonian, ← LocalInteraction.hamiltonian, hc.energy_includeConfig]
    congr 2
    set T := clusterIterate o ε Φ n c
    set f := NormedSpace.exp (creation (.trivial o) T) (ket o) with hf
    have h1 : f ∈ heightSpace h N := heightSpace_mono (by omega : n ≤ N)
      (exp_creation_mem_heightSpace (hc.clusterIterate_mem_heightSpace c n)
        (ket_vacuum_mem_heightSpace hc.height_vacuum n))
    have h2 : restrictL1 j (conjExp (creation (.trivial o) T) (ofMatrix (coupled Φ c).hamiltonian)
        (ket o)) = conjExp (creation (.trivial o') (clusterIterate o' ε' Φ' n c))
          (ofMatrix (coupled Φ' c).hamiltonian) (ket o') := by
      have h3 : ∀ g, restrictL1 j ((-creation (.trivial o) T) g) =
          (-creation (.trivial o') (clusterIterate o' ε' Φ' n c)) (restrictL1 j g) := fun g ↦ by
        rw [neg_apply, neg_apply, map_neg, restrictL1_creation j hc.vacuum, ih']
      change restrictL1 j (NormedSpace.exp (-creation (.trivial o) T)
        (ofMatrix (coupled Φ c).hamiltonian f)) = _
      rw [exp_intertwine h3, hc.restrictL1_ofMatrix _ h1, ← hc.hamiltonian_coupled, hf,
        hc.restrictL1_exp_creation, ih', hc.restrictL1_ket_vacuum]
      rfl
    have h4 := congrArg (fun g : L1 (Config Y) ↦ g y) h2
    simpa only [restrictL1_apply] using h4

end IsHeightCutoff

/-! ### The expectation values -/

/-- Matrix elements between vectors of small norm. -/
private theorem isBigO_dotProduct {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ) {l : Filter ℝ}
    {u v : ℝ → Ω → ℂ} {r r' : ℝ → ℝ} (hu : u =O[l] r) (hv : v =O[l] r') :
    (fun t ↦ star (u t) ⬝ᵥ (A *ᵥ v t)) =O[l] fun t ↦ r t * r' t := by
  simp only [dotProduct, Matrix.mulVec]
  refine IsBigO.fun_sum fun x _ ↦ IsBigO.mul ?_ (IsBigO.fun_sum fun y _ ↦ ?_)
  · refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)) hu
    rw [Pi.star_apply, norm_star, one_mul]
    exact norm_le_pi_norm (u t) x
  · refine IsBigO.trans (IsBigO.of_bound ‖A x y‖ (Eventually.of_forall fun t ↦ ?_)) hv
    rw [norm_mul]
    gcongr
    exact norm_le_pi_norm (v t) y

private theorem isBigO_dotProduct_sub {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ) {l : Filter ℝ}
    {a b : ℝ → Ω → ℂ} {r : ℝ → ℝ} (hab : (fun t ↦ a t - b t) =O[l] r)
    (ha : a =O[l] fun _ ↦ (1 : ℝ)) (hb : b =O[l] fun _ ↦ (1 : ℝ)) :
    (fun t ↦ star (a t) ⬝ᵥ (A *ᵥ a t) - star (b t) ⬝ᵥ (A *ᵥ b t)) =O[l] r := by
  have h0 := isBigO_dotProduct A hb hab
  have h1 := isBigO_dotProduct A hab ha
  simp only [one_mul] at h0
  simp only [mul_one] at h1
  replace h1 := h1.add h0
  refine h1.congr_left fun t ↦ ?_
  rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
  ring

section Vector

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The vector `e^T |o⟩`. -/
private def dressedVector (o : Config X) (T : Config X → ℂ) : Config X → ℂ :=
  WithLp.ofLp (NormedSpace.exp (creation (.trivial o) T) (ket o))

private theorem contDiff_dressedVector : ContDiff ℂ 1 (dressedVector o) := by
  refine contDiff_pi.2 fun x ↦ ?_
  have h1 : ContDiff ℂ 1 (creation (.trivial o)) := by
    unfold creation
    fun_prop
  have h : ContDiff ℂ 1 (NormedSpace.exp : (L1 (Config X) →L[ℂ] L1 (Config X)) → _) :=
    contDiff_iff_contDiffAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt
  exact (((PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).comp
    (ContinuousLinearMap.apply ℂ (L1 (Config X)) (ket o))).contDiff).comp (h.comp h1)

private theorem norm_const_le (z : ℂ) : ‖fun _ : ι ↦ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun _ ↦ le_rfl

private theorem isBigO_dressing_sub (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (n : ℕ) : (fun t : ℝ ↦ dressing o ε Φ (fun _ ↦ (t : ℂ)) -
      clusterIterate o ε Φ n fun _ ↦ (t : ℂ)) =O[𝓝 0] fun t ↦ t ^ (n + 1) := by
  refine IsBigO.of_bound (1 / k * 2) ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  have ht' : ‖t‖ < 1 / 2 := mem_ball_zero_iff.1 ht
  set c : ι → ℂ := fun _ ↦ (t : ℂ) with hc
  have hct : ‖c‖ ≤ ‖t‖ := (norm_const_le _).trans_eq (Complex.norm_real t)
  have h1 := dist_le_of_le_geometric_of_tendsto (r := ‖t‖) (C := 1 / k * ‖t‖)
    (by linarith) (fun m ↦ ?_) (h.tendsto_clusterIterate (c := c) (by linarith)) n
  · rw [dist_eq_norm, norm_sub_rev] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith), norm_pow]
    have h2 : 0 ≤ 1 / (k : ℝ) * ‖t‖ ^ (n + 1) := by positivity
    calc 1 / (k : ℝ) * ‖t‖ * ‖t‖ ^ n = 1 / (k : ℝ) * ‖t‖ ^ (n + 1) := by ring
      _ ≤ 1 / (k : ℝ) * ‖t‖ ^ (n + 1) * (2 * (1 - ‖t‖)) :=
        le_mul_of_one_le_right h2 (by linarith)
      _ = _ := by ring
  · rw [dist_eq_norm, norm_sub_rev]
    refine (h.norm_clusterIterate_succ_sub_le (by linarith) m).trans ?_
    calc _ ≤ 1 / (k : ℝ) * ‖t‖ ^ (m + 1) := by gcongr
      _ = _ := by ring

private theorem isBigO_dressedVector_sub
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) (n : ℕ) :
    (fun t : ℝ ↦ dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ)) -
      dressedVector o (clusterIterate o ε Φ n fun _ ↦ (t : ℂ))) =O[𝓝 0] fun t ↦ t ^ (n + 1) := by
  have h0 : Tendsto (fun t : ℝ ↦ fun _ : ι ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ fun _ : ι ↦ (t : ℂ) := by fun_prop
    exact (this.tendsto 0).trans_eq (congrArg 𝓝 (funext fun _ ↦ Complex.ofReal_zero))
  have hb : Tendsto (fun t : ℝ ↦ clusterIterate o ε Φ n fun _ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    have h1 := (differentiable_clusterIterate (o := o) (ε := ε) (Φ := Φ) n).continuous.tendsto 0
    rw [clusterIterate_couplings_zero] at h1
    exact h1.comp h0
  have ha : Tendsto (fun t : ℝ ↦ dressing o ε Φ fun _ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    have h1 := (isBigO_dressing_sub h 0).trans_tendsto (by
      simpa using (continuous_pow 1).tendsto (0 : ℝ))
    simpa using h1
  have hg := (contDiff_dressedVector (o := o)).contDiffAt (x := 0)
  exact ((hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt
    one_ne_zero).isBigO_sub.comp_tendsto (ha.prodMk_nhds hb)).trans (isBigO_dressing_sub h n)

private theorem tendsto_dressedVector
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) :
    Tendsto (fun t : ℝ ↦ dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ))) (𝓝 0)
      (𝓝 (WithLp.ofLp (ket o))) := by
  have h1 := (isBigO_dressedVector_sub h 0).trans_tendsto (by
    simpa using (continuous_pow 1).tendsto (0 : ℝ))
  have h2 : dressedVector o 0 = WithLp.ofLp (ket o) := by
    have : creation (.trivial o) (0 : Config X → ℂ) = 0 := by simp [creation]
    rw [dressedVector, this, NormedSpace.exp_zero]
    rfl
  simp only [clusterIterate_zero, h2] at h1
  simpa using h1.add_const (WithLp.ofLp (ket o))

private theorem dotProduct_dressedVector
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) (hH : Φ.hamiltonian.IsHermitian)
    {t : ℝ} (ht : ‖t‖ < 1) (O : Matrix (Config X) (Config X) ℂ) :
    star (dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ))) ⬝ᵥ
        (O *ᵥ dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ))) =
      (star (dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ))) ⬝ᵥ
        ((1 : Matrix (Config X) (Config X) ℂ) *ᵥ
          dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ)))) *
          vacuumExpectation o ε Φ (fun _ ↦ (t : ℂ)) O := by
  have hc : ‖fun _ : ι ↦ (t : ℂ)‖ < 1 :=
    (norm_const_le _).trans_lt (by rwa [Complex.norm_real])
  rw [Matrix.one_mulVec]
  refine (h.isClusterSolution_dressing hc).expectation_eq_of_isHermitian
    (h.withCouplings hc.le) ?_ O
  have h1 : (coupled Φ fun _ ↦ (t : ℂ)).hamiltonian = (t : ℂ) • Φ.hamiltonian := by
    simp only [LocalInteraction.hamiltonian, coupled_term, Finset.smul_sum]
  rw [h1]
  refine (Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun x ↦ Complex.conj_ofReal _)).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq, Complex.star_def, Complex.conj_ofReal]

end Vector

namespace IsHeightCutoff

variable {E : Type*} [Fintype E] [DecidableEq E] {X Y : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] [∀ e, Fintype (Y e)] [∀ e, DecidableEq (Y e)] {ι : Type*}
  {S : ι → Finset E} [Fintype ι] {j : ∀ e, Y e ↪ X e} {h : ∀ e, X e → ℕ} {N : ℕ} {o : Config X}
  {o' : Config Y} {ε : ∀ e, X e → ℝ} {ε' : ∀ e, Y e → ℝ} {Φ : Interaction X S}
  {Φ' : Interaction Y S} {Δ v Δ' v' : ℝ} {k d d' : ℕ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ p')]

/-- For real couplings the expectation values differ by `O(z^{N+1})`, with a constant that may
depend on the number of sites. -/
theorem isBigO_vacuumExpectation_sub (hc : IsHeightCutoff j h N o o' ε ε' Φ Φ')
    (hw : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hw' : IsWeakPerturbationIn (.trivial o') p' ε' S Φ'.term Δ' v' k d')
    (hH : Φ.hamiltonian.IsHermitian) (O : Matrix (Config X) (Config X) ℂ) {M : ℝ}
    (hM : ∀ t : ℝ, ‖t‖ < 1 → ‖vacuumExpectation o' ε' Φ' (fun _ ↦ (t : ℂ))
      (O.submatrix (includeConfig j) (includeConfig j))‖ ≤ M) :
    (fun t : ℝ ↦ vacuumExpectation o ε Φ (fun _ ↦ (t : ℂ)) O -
      vacuumExpectation o' ε' Φ' (fun _ ↦ (t : ℂ))
        (O.submatrix (includeConfig j) (includeConfig j))) =O[𝓝 0] fun t ↦ t ^ (N + 1) := by
  set O' := O.submatrix (includeConfig j) (includeConfig j) with hO'
  set a := fun t : ℝ ↦ dressedVector o (dressing o ε Φ fun _ ↦ (t : ℂ)) with ha
  set b := fun t : ℝ ↦ dressedVector o (clusterIterate o ε Φ N fun _ ↦ (t : ℂ)) with hb
  set a' := fun t : ℝ ↦ dressedVector o' (dressing o' ε' Φ' fun _ ↦ (t : ℂ)) with ha'
  set b' := fun t : ℝ ↦ dressedVector o' (clusterIterate o' ε' Φ' N fun _ ↦ (t : ℂ)) with hb'
  have hH' : Φ'.hamiltonian.IsHermitian := by
    have h1 := hc.hamiltonian_coupled fun _ ↦ 1
    have h2 : ∀ {X : E → Type _} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
        (Ψ : Interaction X S), (coupled Ψ fun _ ↦ 1).hamiltonian = Ψ.hamiltonian := fun Ψ ↦ by
      simp only [LocalInteraction.hamiltonian, coupled_term, one_smul]
    rw [h2] at h1
    have h3 : (coupled Φ fun _ ↦ 1).hamiltonian = Φ.hamiltonian := by
      simp only [LocalInteraction.hamiltonian, coupled_term, one_smul]
    rw [h1, h3]
    exact hH.submatrix _
  have hab := isBigO_dressedVector_sub hw N
  have hab' := isBigO_dressedVector_sub hw' N
  have h1a := tendsto_dressedVector hw
  have h1a' := tendsto_dressedVector hw'
  have hOa : a =O[𝓝 0] fun _ ↦ (1 : ℝ) := h1a.isBigO_one ℝ
  have hOa' : a' =O[𝓝 0] fun _ ↦ (1 : ℝ) := h1a'.isBigO_one ℝ
  have hr : (fun t : ℝ ↦ t ^ (N + 1)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((continuous_pow (N + 1)).tendsto (0 : ℝ)).isBigO_one ℝ
  have hOb : b =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine (hOa.sub (hab.trans hr)).congr_left fun t ↦ ?_
    exact sub_sub_cancel _ _
  have hOb' : b' =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine (hOa'.sub (hab'.trans hr)).congr_left fun t ↦ ?_
    exact sub_sub_cancel _ _
  -- the approximate vectors agree
  have hbb : ∀ (A : Matrix (Config X) (Config X) ℂ) t, star (b t) ⬝ᵥ (A *ᵥ b t) =
      star (b' t) ⬝ᵥ (A.submatrix (includeConfig j) (includeConfig j) *ᵥ b' t) := fun A t ↦ by
    have h2 := exp_creation_mem_heightSpace (o := o)
      (hc.clusterIterate_mem_heightSpace (fun _ ↦ (t : ℂ)) N)
      (ket_vacuum_mem_heightSpace hc.height_vacuum N)
    have h3 := hc.dotProduct_eq A h2
    rw [hc.restrictL1_exp_creation, hc.restrictL1_ket_vacuum, show
      (fun y ↦ clusterIterate o ε Φ N (fun _ ↦ (t : ℂ)) (includeConfig j y)) =
        clusterIterate o' ε' Φ' N fun _ ↦ (t : ℂ) from
          funext fun y ↦ hc.restrictL1_clusterIterate _ le_rfl y] at h3
    exact h3
  have hone : (1 : Matrix (Config X) (Config X) ℂ).submatrix (includeConfig j) (includeConfig j) =
      1 := Matrix.submatrix_one _ (includeConfig_injective j)
  -- the difference times the norm
  set e := fun t : ℝ ↦ vacuumExpectation o ε Φ (fun _ ↦ (t : ℂ)) O with he
  set e' := fun t : ℝ ↦ vacuumExpectation o' ε' Φ' (fun _ ↦ (t : ℂ)) O' with he'
  set ν := fun t ↦ star (a t) ⬝ᵥ ((1 : Matrix (Config X) (Config X) ℂ) *ᵥ a t) with hν
  have he'1 : e' =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [norm_one, mul_one]
    exact hM t (mem_ball_zero_iff.1 ht)
  have h5 : (fun t ↦ (e t - e' t) * ν t) =O[𝓝 0] fun t : ℝ ↦ t ^ (N + 1) := by
    have h6 := (isBigO_dotProduct_sub O hab hOa hOb).sub (isBigO_dotProduct_sub O' hab' hOa' hOb')
    have h7 := (isBigO_dotProduct_sub 1 hab' hOa' hOb').sub (isBigO_dotProduct_sub 1 hab hOa hOb)
    have h8 := he'1.mul h7
    simp only [one_mul] at h8
    refine (h6.add h8).congr' ?_ EventuallyEq.rfl
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with t ht
    have h9 := dotProduct_dressedVector hw hH (mem_ball_zero_iff.1 ht) O
    have h10 := dotProduct_dressedVector hw' hH' (mem_ball_zero_iff.1 ht) O'
    have h11 := hbb O t
    have h12 := hbb 1 t
    rw [hone] at h12
    change star (a t) ⬝ᵥ (O *ᵥ a t) = ν t * e t at h9
    change star (a' t) ⬝ᵥ (O' *ᵥ a' t) = (star (a' t) ⬝ᵥ (1 *ᵥ a' t)) * e' t at h10
    change star (a t) ⬝ᵥ (O *ᵥ a t) - star (b t) ⬝ᵥ (O *ᵥ b t) -
      (star (a' t) ⬝ᵥ (O' *ᵥ a' t) - star (b' t) ⬝ᵥ (O' *ᵥ b' t)) +
        e' t * (star (a' t) ⬝ᵥ (1 *ᵥ a' t) - star (b' t) ⬝ᵥ (1 *ᵥ b' t) -
          (ν t - star (b t) ⬝ᵥ (1 *ᵥ b t))) = (e t - e' t) * ν t
    rw [h9, h10, h11, h12]
    ring
  -- the norm tends to one
  have hν1 : Tendsto ν (𝓝 0) (𝓝 1) := by
    have h6 : Continuous fun u : Config X → ℂ ↦
        star u ⬝ᵥ ((1 : Matrix (Config X) (Config X) ℂ) *ᵥ u) := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply]
      fun_prop
    have h7 := (h6.tendsto _).comp h1a
    have h8 : star (WithLp.ofLp (ket o)) ⬝ᵥ ((1 : Matrix (Config X) (Config X) ℂ) *ᵥ
        WithLp.ofLp (ket o)) = 1 := by
      rw [Matrix.one_mulVec, dotProduct, Finset.sum_eq_single o]
      · rw [Pi.star_apply, ket_apply, ite_eq_left rfl, star_one, one_mul]
      · intro x _ hx
        rw [ket_apply, ite_eq_right hx, mul_zero]
      · simp
    rw [h8] at h7
    exact h7
  have h13 : (fun t ↦ (ν t)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    (hν1.inv₀ one_ne_zero).isBigO_one ℝ
  have h14 := h5.mul h13
  simp only [mul_one] at h14
  refine h14.congr' ?_ EventuallyEq.rfl
  filter_upwards [hν1.eventually_ne one_ne_zero] with t ht
  rw [mul_inv_cancel_right₀ ht]

/-- **The vacuum of the system with a cutoff.** Let `Σ_e ε_e + Σ_i V_i` be a weak perturbation of a
product vacuum with the Hermitian interaction `Σ_i V_i`, let the `V_i` raise the heights of the
sites by at most one, and let the cutoff keep all states of height at most `N`. For the couplings
`0 ≤ ρ < 1` the expectation values of an operator `O` on the sites in `s`, of norm at most `w` for
the block norm, in the two vacua differ by at most `4 w e^{|s|/k} ρ^{N+1}`. The constant does not
depend on the number of sites. -/
theorem norm_vacuumExpectation_sub_le (hc : IsHeightCutoff j h N o o' ε ε' Φ Φ')
    (hw : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (hw' : IsWeakPerturbationIn (.trivial o') p' ε' S Φ'.term Δ' v' k d')
    (hH : Φ.hamiltonian.IsHermitian) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    {O : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hO : O ∈ supportedOperators X s) {w : ℝ}
    (hOw : blockOpNorm p o (ofMatrix O) ≤ w)
    (hO' : O.submatrix (includeConfig j) (includeConfig j) ∈ supportedOperators Y s)
    (hOw' : blockOpNorm p' o' (ofMatrix (O.submatrix (includeConfig j) (includeConfig j))) ≤ w) :
    ‖vacuumExpectation o ε Φ (fun _ ↦ (ρ : ℂ)) O - vacuumExpectation o' ε' Φ' (fun _ ↦ (ρ : ℂ))
        (O.submatrix (includeConfig j) (includeConfig j))‖ ≤
      4 * (w * Real.exp (s.card / k)) * ρ ^ (N + 1) := by
  set F : ℂ → ℂ := fun z ↦ vacuumExpectation o ε Φ (fun _ ↦ z) O -
    vacuumExpectation o' ε' Φ' (fun _ ↦ z) (O.submatrix (includeConfig j) (includeConfig j)) with hF
  have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖fun _ : ι ↦ z‖ < 1 := fun z hz ↦
    (norm_const_le z).trans_lt (mem_ball_zero_iff.1 hz)
  have hγ : DifferentiableOn ℂ (fun z : ℂ ↦ fun _ : ι ↦ z) (ball 0 1) := by fun_prop
  have hd : DifferentiableOn ℂ F (ball 0 1) :=
    (hw.differentiableOn_expectation isOpen_ball hγ hlt O).sub
      (hw'.differentiableOn_expectation isOpen_ball hγ hlt _)
  have hb' : ∀ z ∈ ball (0 : ℂ) 1, ‖vacuumExpectation o' ε' Φ' (fun _ ↦ z)
      (O.submatrix (includeConfig j) (includeConfig j))‖ ≤ 2 * (w * Real.exp (s.card / k)) :=
    fun z hz ↦ hw'.norm_vacuumExpectation_le (hlt z hz) hO' hOw'
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 4 * (w * Real.exp (s.card / k)) := fun z hz ↦
    (norm_sub_le_of_le (hw.norm_vacuumExpectation_le (hlt z hz) hO hOw) (hb' z hz)).trans
      (by linarith)
  have hreal := hc.isBigO_vacuumExpectation_sub hw hw' hH O fun t ht ↦
    hb' t (mem_ball_zero_iff.2 (by rwa [Complex.norm_real]))
  have hbig : F =O[𝓝 0] fun z ↦ z ^ (N + 1) :=
    isBigO_of_isBigO_real (hd.analyticAt (ball_mem_nhds 0 one_pos))
      (hreal.mono nhdsWithin_le_nhds)
  have hF0 : F 0 = 0 := by
    obtain ⟨C, hC⟩ := hbig.bound
    have h1 := hC.self_of_nhds
    rwa [zero_pow (Nat.succ_ne_zero N), norm_zero, mul_zero, norm_le_zero_iff] at h1
  have h1 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := N) (R₁ := 1)
    (R₂ := 4 * (w * Real.exp (s.card / k))) (c := (0 : ℂ)) (z := (ρ : ℂ)) (f := F) hd
    (fun z hz ↦ ?_) ?_ (mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0]))
  · rw [hF0, dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ0,
      div_one] at h1
    exact h1
  · rw [hF0, mem_closedBall_zero_iff]
    exact hbound z hz
  · simp only [hF0, sub_zero]
    refine hbig.trans_isLittleO ?_
    have h2 : (fun z : ℂ ↦ ‖z‖ ^ (N + 1)) =o[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ N :=
      isLittleO_norm_pow_norm_pow (Nat.lt_succ_self N)
    simpa only [← norm_pow, isLittleO_norm_left] using h2

end IsHeightCutoff

end ProductVacuum

end LGT

end
