/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.StatesProjection
import LGTLean.Reduction.CompactStates
import LGTLean.Reduction.ProductVacuum.FermionNet
import LGTLean.Reduction.SelectedHeights

/-!
# Limits of states of larger and larger lattices

Let `𝔼` be a countable set of sites with the states `κ` at each site, for example the links and
vertices of `ℤ^d`. The states of a finite lattice, a set of sites `E` with an embedding `η : E → 𝔼`,
are placed on `𝔼` with the state `o` on all other sites (`LGT.FluxTail.placeState`).

* `LGT.FluxTail.isCommutantNet_configNet`: the bounded operators on finitely many sites form a net
  of commutants, so that the closure of their union is a C*-algebra.
* `LGT.FluxTail.IsTightConfig`: for every site and every `ε > 0` there is a finite set of states of
  the site that contains the state with a probability of at least `1 - ε` in all vectors of a
  sequence.
* `LGT.FluxTail.IsTightConfig.exists_tendsto_vectorState`: **a tight sequence has a subsequence that
  converges on every element of the C*-algebra of the local operators**.
* `LGT.FluxTail.IsTightConfig.placeState`: **a bound of the mean energy of every site gives
  tightness**, where the energy has finitely many states below every level, uniformly in the size of
  the lattices.

The counterpart for the fluxes on the links is `LGTLean/Reduction/LimitState.lean`. The file
mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology ManyBody ManyBody.LocalNet LGT.LocalCutoff LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {𝔼 κ : Type*}

/-- **The local operators form a net of commutants.** -/
theorem isCommutantNet_configNet : (configNet 𝔼 κ).IsCommutantNet where
  star_mem _ _ hA := star_mem_configNet_region hA
  mem_of_commute Y A hA := by
    refine Subalgebra.mem_centralizer_iff ℂ |>.2 fun C hC ↦ (hA C fun B hB ↦ ?_).eq
    exact (Subalgebra.mem_centralizer_iff ℂ).1 hB C hC

/-! ### Finitely many states on finitely many sites -/

/-- The configurations with states in the finite sets `β e` on the sites `e ∈ Y`. -/
def configBox (Y : Finset 𝔼) (β : 𝔼 → Finset κ) : Set (𝔼 → κ) :=
  {x | ∀ e ∈ Y, x e ∈ β e}

theorem cut_configBox_mem (Y : Finset 𝔼) (β : 𝔼 → Finset κ) :
    cut (configBox Y β) ∈ (configNet 𝔼 κ).region Y := by
  classical
  refine mulOp_mem_configNet _ fun x y hxy ↦ ?_
  have h : x ∈ configBox Y β ↔ y ∈ configBox Y β :=
    forall₂_congr fun e he ↦ by rw [hxy e he]
  by_cases hx : x ∈ configBox Y β
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.2 hx)]

/-- The weight outside the finite sets is at most the sum of the weights site by site. -/
theorem norm_cut_compl_configBox_sq_le (Y : Finset 𝔼) (β : 𝔼 → Finset κ) (ψ : ConfigL2 𝔼 κ) :
    ‖cut (configBox Y β)ᶜ ψ‖ ^ 2 ≤ ∑ e ∈ Y, ‖cut {x | x e ∉ β e} ψ‖ ^ 2 := by
  rw [← Finset.sum_coe_sort Y]
  refine norm_sq_cut_le_sum (fun x hx ↦ ?_) ψ
  rw [Set.mem_compl_iff, configBox, Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨e, he, h⟩ := hx
  exact ⟨⟨e, he⟩, h⟩

/-- **The compressions `P A P` of the operators localized in `Y` lie in a finite-dimensional
space**, `P` the projection on finitely many states on the sites of `Y`. -/
theorem exists_fg_compressed (Y : Finset 𝔼) (β : 𝔼 → Finset κ) :
    ∃ W : Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ), W.FG ∧
      ∀ A ∈ (configNet 𝔼 κ).region Y, cut (configBox Y β) * A * cut (configBox Y β) ∈ W := by
  classical
  set P := cut (configBox Y β) with hP
  let W : Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
    ((configNet 𝔼 κ).region Y).toSubmodule.map
      ((LinearMap.mulRight ℂ P).comp (LinearMap.mulLeft ℂ P))
  refine ⟨W, ?_, fun A hA ↦ Submodule.mem_map.2 ⟨A, hA, rfl⟩⟩
  rcases isEmpty_or_nonempty (𝔼 → κ) with hem | ⟨⟨x₀⟩⟩
  · have : W = ⊥ := eq_bot_iff.2 fun A _ ↦
      (Submodule.mem_bot ℂ).2 (ext_ketL2 fun y ↦ (hem.false y).elim)
    rw [this]
    exact Submodule.fg_bot
  -- the configurations in the finite sets that agree with `x₀` outside `Y`
  have hfin : {x ∈ configBox Y β | ∀ e ∉ Y, x e = x₀ e}.Finite := by
    refine Set.Finite.of_injOn (f := fun x (e : Y) ↦ x e)
      (t := Set.univ.pi fun e : Y ↦ (β e : Set κ)) (fun x hx e _ ↦ hx.1 e e.property)
      (fun x hx y hy h ↦ funext fun e ↦ ?_) (Set.Finite.pi fun e : Y ↦ (β e).finite_toSet)
    by_cases he : e ∈ Y
    · exact congrFun h ⟨e, he⟩
    · rw [hx.2 e he, hy.2 e he]
  set R := hfin.toFinset with hR
  have hmemR : ∀ x ∈ configBox Y β, Y.piecewise x x₀ ∈ R := fun x hx ↦ by
    rw [hR, Set.Finite.mem_toFinset]
    refine ⟨fun e he ↦ ?_, fun e he ↦ Finset.piecewise_eq_of_notMem _ _ _ he⟩
    rw [Finset.piecewise_eq_of_mem _ _ _ he]
    exact hx e he
  let Θ : W →ₗ[ℂ] (R × R → ℂ) :=
    { toFun := fun A p ↦ (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ketL2 p.2) p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΘ : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).2 ?_
    rintro ⟨M, hM⟩ h0
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hM
    refine Subtype.ext (ext_ketL2 fun z ↦ lp.ext (funext fun x ↦ ?_))
    change (P * A * P) (ketL2 z) x = 0
    have hmem : P * A * P ∈ (configNet 𝔼 κ).region Y :=
      mul_mem (mul_mem (cut_configBox_mem Y β) hA) (cut_configBox_mem Y β)
    rw [mem_configNet_region_iff] at hmem
    by_contra hne
    have hx : x ∈ configBox Y β := by
      by_contra hx
      exact hne (cut_apply_of_notMem hx _)
    have hz : z ∈ configBox Y β := by
      by_contra hz
      refine hne ?_
      change P (A (P (ketL2 z))) x = 0
      rw [hP, cut_ketL2_of_notMem hz, map_zero, map_zero]
      rfl
    have hxz : ∀ e ∉ Y, x e = z e := fun e he ↦ by
      by_contra h1
      exact hne (hmem.1 x z ⟨e, he, h1⟩)
    refine hne ((hmem.2 x z (Y.piecewise x x₀) (Y.piecewise z x₀) (fun e he ↦ ?_)
      (fun e he ↦ ?_) hxz fun e he ↦ ?_).trans
        (congrFun h0 (⟨_, hmemR x hx⟩, ⟨_, hmemR z hz⟩)))
    · rw [Finset.piecewise_eq_of_mem _ _ _ he]
    · rw [Finset.piecewise_eq_of_mem _ _ _ he]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ he, Finset.piecewise_eq_of_notMem _ _ _ he]
  exact Module.Finite.iff_fg.1 (FiniteDimensional.of_injective Θ hΘ)

/-! ### Tight sequences -/

/-- **A tight sequence of states**: for every site `e` and every `ε > 0` there is a finite set of
states of the site such that the weight of the other states of `e` is at most `ε` in all vectors of
the sequence. -/
def IsTightConfig (ψ : ℕ → ConfigL2 𝔼 κ) : Prop :=
  ∀ e, ∀ ε : ℝ, 0 < ε → ∃ β : Finset κ, ∀ n, ‖cut {x | x e ∉ β} (ψ n)‖ ^ 2 ≤ ε

theorem IsTightConfig.comp {ψ : ℕ → ConfigL2 𝔼 κ} (h : IsTightConfig ψ) (φ : ℕ → ℕ) :
    IsTightConfig fun n ↦ ψ (φ n) := fun e ε hε ↦
  (h e ε hε).imp fun _ hβ n ↦ hβ (φ n)

/-- **Compactness.** A tight sequence of normalized states on countably many sites has a subsequence
along which `⟨ψ_n, A ψ_n⟩` converges for every element `A` of the C*-algebra generated by the
bounded operators on finitely many sites. -/
theorem IsTightConfig.exists_tendsto_vectorState [Countable 𝔼] {ψ : ℕ → ConfigL2 𝔼 κ}
    (h : IsTightConfig ψ) (hψ : ∀ n, ‖ψ n‖ = 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : starQuasiLocal (isCommutantNet_configNet (𝔼 := 𝔼) (κ := κ)) →L[ℂ] ℂ,
        ∀ A, Tendsto (fun n ↦ vectorState _ (ψ (φ n)) A) atTop (𝓝 (ω A)) := by
  choose β hβ using fun (k : ℕ) (e : 𝔼) ↦ h e (1 / ((k : ℝ) + 1)) (by positivity)
  refine exists_tendsto_vectorState_of_fg isCommutantNet_configNet
    (B := fun k Y ↦ configBox Y (β k)) (fun k Y ↦ exists_fg_compressed Y (β k)) hψ
    (δ := fun k Y ↦ Y.card * (1 / ((k : ℝ) + 1))) (fun Y ↦ ?_) fun k Y n ↦ ?_
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Y.card : ℝ)
  · refine (norm_cut_compl_configBox_sq_le Y (β k) (ψ n)).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hβ k e n

/-! ### The states of a finite lattice on an infinite one -/

section Place

variable {E : Type*}

/-- The configurations of a lattice as configurations on `𝔼`, with the state `o` on the other
sites. -/
def placeConfig (o : κ) (η : E ↪ 𝔼) : (E → κ) ↪ (𝔼 → κ) :=
  ⟨fun x ↦ Function.extend η x fun _ ↦ o, fun x y h ↦ funext fun e ↦ by
    have h1 := congrFun h (η e)
    simpa only [η.injective.extend_apply] using h1⟩

theorem placeConfig_apply (o : κ) (η : E ↪ 𝔼) (x : E → κ) (e : E) :
    placeConfig o η x (η e) = x e := by
  change Function.extend η x (fun _ ↦ o) (η e) = x e
  exact η.injective.extend_apply _ _ _

theorem placeConfig_of_notMem (o : κ) (η : E ↪ 𝔼) (x : E → κ) {s : 𝔼} (hs : s ∉ Set.range η) :
    placeConfig o η x s = o := by
  change Function.extend η x (fun _ ↦ o) s = o
  exact Function.extend_apply' _ _ _ hs

/-- **The states of a lattice as states on `𝔼`**, with the state `o` on the other sites. -/
def placeState (o : κ) (η : E ↪ 𝔼) : ConfigL2 E κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ :=
  embedL2 (placeConfig o η)

/-- The restriction to a set of configurations, on the lattice. -/
theorem cut_placeState (o : κ) (η : E ↪ 𝔼) (B : Set (𝔼 → κ)) (ψ : ConfigL2 E κ) :
    cut B (placeState o η ψ) = placeState o η (cut (placeConfig o η ⁻¹' B) ψ) := by
  refine lp.ext (funext fun x ↦ ?_)
  by_cases hx : ∃ y, placeConfig o η y = x
  · obtain ⟨y, rfl⟩ := hx
    by_cases hy : placeConfig o η y ∈ B
    · rw [cut_apply_of_mem hy, placeState, embedL2_apply_map, embedL2_apply_map,
        cut_apply_of_mem (show y ∈ placeConfig o η ⁻¹' B from hy)]
    · rw [cut_apply_of_notMem hy, placeState, embedL2_apply_map,
        cut_apply_of_notMem (show y ∉ placeConfig o η ⁻¹' B from hy)]
  · push Not at hx
    rw [placeState, embedL2_apply_of_notMem _ _ hx]
    by_cases h : x ∈ B
    · rw [cut_apply_of_mem h, embedL2_apply_of_notMem _ _ hx]
    · rw [cut_apply_of_notMem h]

/-- The weight of the configurations with an energy above `M` is at most the mean energy divided by
`M`. -/
theorem norm_cut_sq_le_div {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {ψ : ℓ²(X, ℂ)} {ε M : ℝ}
    (hM : 0 < M) (hs : Summable fun x ↦ f x * ‖ψ x‖ ^ 2) (hε : ∑' x, f x * ‖ψ x‖ ^ 2 ≤ ε) :
    ‖cut {x | M < f x} ψ‖ ^ 2 ≤ ε / M := by
  rw [norm_cut_sq, le_div_iff₀ hM, mul_comm, ← tsum_mul_left]
  refine (((summable_norm_sq ψ).indicator _).mul_left M |>.tsum_le_tsum (fun x ↦ ?_) hs).trans hε
  by_cases hx : M < f x
  · rw [Set.indicator_of_mem (show x ∈ {x | M < f x} from hx)]
    exact mul_le_mul_of_nonneg_right hx.le (sq_nonneg _)
  · rw [Set.indicator_of_notMem (show x ∉ {x | M < f x} from hx), mul_zero]
    exact mul_nonneg (hf x) (sq_nonneg _)

/-- **Bounded mean energies give tightness.** Let `f s ≥ 0` be an energy of the states of the site
`s` with finitely many states below every level and `f s o = 0`, and let `φ_n` be states of lattices
`E_n` in `𝔼` in which the mean of the energy of the site `s` is at most `C s` for all `n`. Then the
sequence of the `φ_n`, placed on `𝔼`, is tight. -/
theorem IsTightConfig.placeState {f : 𝔼 → κ → ℝ} (hf : ∀ s k, 0 ≤ f s k)
    (hfin : ∀ s r, {k | f s k ≤ r}.Finite) {o : κ} (ho : ∀ s, f s o = 0) {E : ℕ → Type*}
    (η : ∀ n, E n ↪ 𝔼) {φ : ∀ n, ConfigL2 (E n) κ} {C : 𝔼 → ℝ}
    (hφ : ∀ n e, Summable (fun x ↦ f (η n e) (x e) * ‖φ n x‖ ^ 2) ∧
      ∑' x, f (η n e) (x e) * ‖φ n x‖ ^ 2 ≤ C (η n e)) :
    IsTightConfig fun n ↦ placeState o (η n) (φ n) := by
  intro s ε hε
  set M := (|C s| + 1) / ε with hM
  have hM0 : 0 < M := by positivity
  refine ⟨(hfin s M).toFinset, fun n ↦ ?_⟩
  rw [cut_placeState, LinearIsometry.norm_map]
  by_cases hs : s ∈ Set.range (η n)
  · obtain ⟨e, rfl⟩ := hs
    have h1 : placeConfig o (η n) ⁻¹' {x | x (η n e) ∉ (hfin (η n e) M).toFinset} =
        {x | M < f (η n e) (x e)} := by
      ext x
      simp [placeConfig_apply]
    rw [h1]
    refine (norm_cut_sq_le_div (fun x ↦ hf _ _) hM0 (hφ n e).1 (hφ n e).2).trans ?_
    rw [div_le_iff₀ hM0, hM, mul_div_cancel₀ _ hε.ne']
    linarith [le_abs_self (C (η n e))]
  · have h1 : placeConfig o (η n) ⁻¹' {x | x s ∉ (hfin s M).toFinset} = ∅ := by
      ext x
      simp [placeConfig_of_notMem o (η n) x hs, ho, hM0.le]
    have h2 : cut (∅ : Set (E n → κ)) (φ n) = 0 :=
      lp.ext (funext fun x ↦ cut_apply_of_notMem (Set.notMem_empty x) _)
    rw [h1, h2, norm_zero, zero_pow two_ne_zero]
    exact hε.le

end Place

end FluxTail

end LGT

end
