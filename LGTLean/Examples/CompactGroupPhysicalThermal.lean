/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupThermal
import LGTLean.Examples.TorusMatterAreaLaw
import LGTLean.Models.YangMills.FermionTranslation
import LGTLean.Models.YangMills.GaugeThermal
import LGTLean.Reduction.ThermalMeanEnergy

/-!
# The thermal area law on the gauge-invariant states, for a lattice with translations

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions, and `ρ` its Gibbs state
**on the gauge-invariant states** at the inverse temperature `β₀`, without a cutoff of the electric
field. In `LGTLean/Models/YangMills/GaugeThermal.lean` the mutual information between a region and
its complement is bounded by the boundary terms of `H` and the entropy of the links across the cut.
Here the latter is bounded for lattices with translations.

* **The mean electric energy of a link** in `ρ`
  (`LGT.YangMills.IsLinkBasis.mean_link_energy_le`) is bounded uniformly in the size of the lattice.
  The total energy is bounded because `H` has a gauge-invariant trial state without flux, and all
  images of a link under the translations have the same mean energy, because the Gibbs state is
  unique.
* **The theorem** (`LGT.YangMills.IsLinkBasis.exists_physicalThermalState`). For all bounds of the
  couplings, every `β₀ > 0` and every size of the unit cell there is `C` with
  `I(A : Aᶜ) ≤ C (|∂A| + |F_A|)` for every set `A` of vertices, with the plaquettes and hopping
  terms `∂A` across the cut and the cut links `F_A`. `C` does not depend on the size of the lattice.

The region of `A` consists of the vertices of `A` and all links with an end in `A`. For `SU(N)` on
the torus of any dimension see `LGTLean/Examples/SpecialUnitaryPhysicalThermal.lean`.

**What is not proved.** `C` grows as the temperature goes to zero; nothing is said about ground
states.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice

universe uκ um uV uE

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type uκ} {m : Type um} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **The conclusions of the thermal area law on the gauge-invariant states**, for the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` with the
Jordan–Wigner strings of the order `r` of the vertices, at the inverse temperature `β₀`:
orthonormal vectors `ψ_k`, numbers `λ_k` and weights `p_k`, a partition function `z`. -/
structure IsPhysicalThermalState {V : Type uV} {E : Type uE} {P : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] (b : Module.Basis κ ℂ (Space D))
    (bm : Module.Basis m ℂ Mm) (ev : κ → ℝ) (o : κ) (μ₀ : m) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ)
    (plaq : P → Σ x : V, Λ.Path x x) (a : E → ℝ) (M : V → m → ℝ) (β : P → ℂ) (t : E → ℂ)
    (β₀ C : ℝ) {η : Type*} (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ) : Prop where
  /-- The vectors are gauge invariant. -/
  physical : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀
  /-- They are orthonormal. -/
  orthonormal : Orthonormal ℂ ψ
  /-- They are a basis of the gauge-invariant states. -/
  complete : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)
  /-- They are eigenvectors, `H ψ_k = λ_k ψ_k`. -/
  eigen : ∀ k x, latticeEnergy ev a M x * ψ k x +
    (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) (ψ k) x = lam k * ψ k x
  /-- The weights are the Gibbs weights. -/
  weight_eq : ∀ k, p k = Real.exp (-(β₀ * lam k)) / z
  /-- Their sum is one. -/
  hasSum : HasSum p 1
  /-- The entropy of the Gibbs state is finite. -/
  entropy_ne_top : ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) ≠ ⊤
  /-- **The thermal area law**: `S(ρ_A) + S(ρ_{Aᶜ}) ≤ S(ρ) + C (|∂A| + |F_A|)`. -/
  siteEntropy_add_le : ∀ A : Finset V,
    siteEntropy (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ) p (touchingSites Λ A) +
        siteEntropy (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ) p
          (touchingSites Λ A)ᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) +
        ENNReal.ofReal (C * ((touchingCrossingTerms plaq A).card + (cutLinks Λ A).card))

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m}

/-! ### The energies of the sites -/

/-- **A bound of the partition functions of the sites** that depends only on the least electric
coupling. -/
theorem IsLinkBasis.exists_partition_site_le [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (μ₀ : m) {a₀ β' : ℝ} (ha₀ : 0 < a₀) (hβ' : 0 < β') :
    ∃ z₁ : ℝ, 1 ≤ z₁ ∧ ∀ {V : Type uV} {E : Type uE} {a : E → ℝ} {M : V → m → ℝ},
      (∀ e, a₀ ≤ a e) → (∀ v ν, 0 ≤ M v ν) → ∀ s : E ⊕ V,
        (Summable fun x : κ × m ↦ Real.exp (-(β' * siteWeight ev a a₀ 0 μ₀ M s x))) ∧
          ∑' x : κ × m, Real.exp (-(β' * siteWeight ev a a₀ 0 μ₀ M s x)) ≤ z₁ := by
  have := Fintype.ofFinite m
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT (mul_pos hβ' ha₀)
  have hm : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ₀⟩
  have h1 : 1 ≤ Fintype.card m * max 1 Z := by
    nlinarith [le_max_left 1 Z]
  refine ⟨Fintype.card m * max 1 Z, h1, fun {V E a M} ha hM s ↦ ?_⟩
  have hF : ∀ F : Finset (κ × m), ∑ x ∈ F, Real.exp (-(β' * siteWeight ev a a₀ 0 μ₀ M s x)) ≤
      Fintype.card m * max 1 Z := fun F ↦ by
    classical
    have hle : ∀ x : κ × m, Real.exp (-(β' * siteWeight ev a a₀ 0 μ₀ M s x)) ≤
        Real.exp (-(β' * a₀ * ev x.1)) := fun x ↦ by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h2 : a₀ * ev x.1 ≤ siteWeight ev a a₀ 0 μ₀ M s x := by
        have h3 : 0 ≤ matterWeight 0 μ₀ M s x.2 := by
          rcases s with e | v
          · simp [matterWeight]
          · exact hM v _
        have h4 : a₀ * ev x.1 ≤ electricWeight a a₀ s * ev x.1 := by
          refine mul_le_mul_of_nonneg_right ?_ (hb.ev_nonneg hc _)
          rcases s with e | v
          exacts [ha e, le_rfl]
        rw [siteWeight]
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hβ'.le
    calc _ ≤ ∑ x ∈ F.image Prod.fst ×ˢ (univ : Finset m), Real.exp (-(β' * a₀ * ev x.1)) :=
          (sum_le_sum fun x _ ↦ hle x).trans (sum_le_sum_of_subset_of_nonneg (fun x hx ↦
            mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩) fun _ _ _ ↦ (Real.exp_pos _).le)
      _ = Fintype.card m * ∑ k ∈ F.image Prod.fst, Real.exp (-(β' * a₀ * ev k)) := by
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          change ∑ _y : m, Real.exp (-(β' * a₀ * ev k)) = _
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          exact (hZ hb.haarInner_eq hb.casimir_eq _).trans (le_max_right _ _)
  have hs := summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

section Lattice

variable {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {a : E → ℝ} {M : V → m → ℝ} {a₀ : ℝ}

omit [DecidableEq V] [DecidableEq E] in
/-- The energy of the sites is that of the lattice if the idle factors are in their idle states. -/
theorem sum_siteWeight_eq (hev0 : ev o = 0) {Δ₀ : ℝ} {k : E ⊕ V → κ × m}
    (hk : ∀ s, idleValue o μ₀ s k = 1) :
    ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) = latticeEnergy ev a M k := by
  classical
  rw [Fintype.sum_sum_type, latticeEnergy]
  congr 1
  · refine sum_congr rfl fun e _ ↦ ?_
    have h1 : (k (.inl e)).2 = μ₀ := by
      by_contra h0
      have h2 := hk (.inl e)
      simp only [idleValue, Sum.elim_inl, h0, ite_false] at h2
      norm_num at h2
    simp [siteWeight, electricWeight, matterWeight, h1]
  · refine sum_congr rfl fun v _ ↦ ?_
    have h1 : (k (.inr v)).1 = o := by
      by_contra h0
      have h2 := hk (.inr v)
      simp only [idleValue, Sum.elim_inr, h0, ite_false] at h2
      norm_num at h2
    simp [siteWeight, electricWeight, matterWeight, h1, hev0]

/-- **The energies of the sites are gauge invariant**, if the masses are. -/
theorem siteWeight_eq_of_gaugeMatrices (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (g : V → G) (s : E ⊕ V) (x y : κ × m) (h : gaugeMatrices b bm Λ matter g s x y ≠ 0) :
    siteWeight ev a a₀ 0 μ₀ M s x = siteWeight ev a a₀ 0 μ₀ M s y := by
  obtain ⟨h1, -, h3⟩ := eq_of_gaugeMatrices_ne_zero hT hev h
  rw [siteWeight, siteWeight, h1]
  congr 1
  rcases s with e | v
  · simp [matterWeight]
  · exact_mod_cast h3 v rfl _ (hmass v (g v))

end Lattice

/-! ### The mean electric energy of a link -/

namespace MatterLattice

/-- The inverse of a symmetry of the lattice. -/
theorem IsLatticeSymmetry.symm {V E Pq : Type*} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm Pq}
    (h : IsLatticeSymmetry Λ pl σV σE σP) :
    IsLatticeSymmetry Λ pl σV.symm σE.symm σP.symm where
  src e := by
    rw [Equiv.eq_symm_apply, ← h.src, Equiv.apply_symm_apply]
  dst e := by
    rw [Equiv.eq_symm_apply, ← h.dst, Equiv.apply_symm_apply]
  steps p := by
    have h1 := h.steps (σP.symm p)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, List.map_map]
    have h2 : Prod.map σE.symm id ∘ Prod.map σE id = (id : E × Bool → E × Bool) :=
      funext fun ⟨e, s⟩ ↦ by simp
    rw [h2, List.map_id]

end MatterLattice

section Mean

variable {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {a₀ a₁ B M₁ β₀ z₁ q c' : ℝ}
  {η : Type*} {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ} {z : ℝ}

/-- **The images of a link under a symmetry of the lattice have the same mean energy.** -/
theorem IsLinkBasis.mean_link_energy_symmetry (hb : IsLinkBasis μ hD hU T b ev o c)
    (hc : 0 < c) (hF : IsFermionMatter bm matter τ par)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (ha₀ : 0 < a₀)
    (hae : ∀ e, a₀ ≤ a e)
    (h : IsThermalFamily (fun k ↦ ∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψ1 : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}
    (hσ : IsLatticeSymmetry Λ plaq σV σE σP) (hm : ∀ v, matter (σV v) = matter v)
    (hτσ : ∀ v, τ (σV v) = τ v) (ha : ∀ e, a (σE e) = a e) (hβ : ∀ p, β (σP p) = β p)
    (ht : ∀ e, t (σE e) = t e) (hMσ : ∀ v, M (σV v) = M v) (e : E) :
    ∑' k, ENNReal.ofReal (p k) * potentialEnergy
        (fun x : E ⊕ V → κ × m ↦ siteWeight ev a a₀ 0 μ₀ M (.inl e) (x (.inl e))) (ψ k) =
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy
        (fun x : E ⊕ V → κ × m ↦ siteWeight ev a a₀ 0 μ₀ M (.inl (σE e)) (x (.inl (σE e))))
          (ψ k) := by
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hTs : IsSelfAdjoint (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) :=
    isSelfAdjoint_sum _ fun p _ ↦ hF.isSelfAdjoint hf r p
  set R := reorderL2 b bm Λ matter τ (movedRank r σV) r with hR
  have hR2 : ∀ x, R (R x) = x :=
    reorderL2_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string (movedRank r σV) r
  have hu : ∀ s x, siteWeight ev a a₀ 0 μ₀ M (siteEquiv σV σE s) x =
      siteWeight ev a a₀ 0 μ₀ M s x := fun s x ↦ by
    rcases s with e | v
    · change a (σE e) * ev x.1 + _ = a e * ev x.1 + _
      rw [ha]
      rfl
    · change a₀ * ev x.1 + M (σV v) x.2 = a₀ * ev x.1 + M v x.2
      rw [hMσ]
  have hinv : ∀ x, relabelL2 (siteEquiv σV σE) (relabelL2 (siteEquiv σV.symm σE.symm) x) =
      (x : ConfigL2 (E ⊕ V) (κ × m)) := fun x ↦ lp.ext (funext fun k ↦ by
    rw [relabelL2_apply, relabelL2_apply]
    refine congrArg x (funext fun s ↦ ?_)
    rcases s with e | v
    · exact congrArg (fun e ↦ k (.inl e)) (σE.apply_symm_apply e)
    · exact congrArg (fun v ↦ k (.inr v)) (σV.apply_symm_apply v))
  set U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
    fermionSymmetry b bm Λ matter τ r σV σE with hUdef
  set U' : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
    relabelL2 (siteEquiv σV.symm σE.symm) ∘L R with hU'def
  have hUx : ∀ x, U x = R (relabelL2 (siteEquiv σV σE) x) := fun _ ↦ rfl
  have hUx' : ∀ x, U' x = relabelL2 (siteEquiv σV.symm σE.symm) (R x) := fun _ ↦ rfl
  have k1 : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [hUx, hUx, hR, reorderL2_isometry hF.string_apply hF.mul_self hF.isAdjoint_string,
      inner_relabelL2]
  have k2 : ∀ x, U (U' x) = x := fun x ↦ by rw [hUx, hUx', hinv, hR2]
  have k3 : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      U x ∈ physicalSubspace b bm Λ matter o μ₀ := fun x hx ↦
    reorderL2_mem_physicalSubspace hF hl hr _ _
      (hσ.relabelL2_mem_physicalSubspace hm hl hr hF.unitary hx)
  have hm' : ∀ v, matter (σV.symm v) = matter v := fun v ↦ by
    conv_rhs => rw [← σV.apply_symm_apply v, hm]
  have k4 : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      U' x ∈ physicalSubspace b bm Λ matter o μ₀ := fun x hx ↦
    hσ.symm.relabelL2_mem_physicalSubspace hm' hl hr hF.unitary
      (reorderL2_mem_physicalSubspace hF hl hr _ _ hx)
  have k5 := hσ.fermionSymmetry_sum hm hτσ r hF hf hβ ht
  set sg : (E ⊕ V → κ × m) → ℂ := orderValue par (movedRank r σV) r with hsg
  have k6 : ∀ x k, U x k = sg k * x (configPermutation (κ × m) (siteEquiv σV σE) k) :=
    fun x k ↦ by
      rw [hUx, hR, reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string,
        relabelL2_apply]
      rfl
  have k7 : ∀ k, ‖sg k‖ = 1 := fun k ↦ by
    have h1 := congrArg norm (orderValue_mul_self (E := E) (κ := κ)
      (string_value_mul_self hF.string_apply hF.mul_self) (movedRank r σV) r k)
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (sg k)]
  have k8 : ∀ k : E ⊕ V → κ × m,
      ∑ s, siteWeight ev a a₀ 0 μ₀ M s (configPermutation (κ × m) (siteEquiv σV σE) k s) =
        ∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s) := fun k ↦ by
    rw [← Equiv.sum_comp (siteEquiv σV σE) fun s ↦ siteWeight ev a a₀ 0 μ₀ M s (k s)]
    exact sum_congr rfl fun s _ ↦ (hu s _).symm
  have k9 : ∀ x : E ⊕ V → κ × m,
      0 ≤ siteWeight ev a a₀ 0 μ₀ M (.inl (σE e)) (x (.inl (σE e))) := fun x ↦ by
    refine add_nonneg (mul_nonneg (ha₀.le.trans (hae _)) (hb.ev_nonneg hc _)) ?_
    simp [matterWeight]
  have key := h.mean_comp_eq hTs hψP hψ1 k1 k2 k3 k4 k5 k6 k7 k8 k9
  rw [← key]
  refine tsum_congr fun k ↦ ?_
  congr 2
  funext x
  have h1 : (configPermutation (κ × m) (siteEquiv σV σE)).symm x (.inl (σE e)) = x (.inl e) :=
    congrArg (fun e ↦ x (.inl e)) (σE.symm_apply_apply e)
  rw [h1]
  exact (hu (.inl e) _).symm

/-- **A gauge-invariant trial state without flux**, normalized, with the energy of the masses. -/
theorem IsLinkBasis.exists_trialState (hb : IsLinkBasis μ hD hU T b ev o c)
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) {χ : V → Mm}
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v) :
    ∃ y ∈ physicalSubspace b bm Λ matter o μ₀, ‖y‖ = 1 ∧ ∃ e₀, e₀ ≤ M₁ * Fintype.card V ∧
      HasSum (fun k ↦ (∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s)) * ‖y k‖ ^ 2) e₀ := by
  set y : ConfigL2 (E ⊕ V) (κ × m) := trialState b bm o μ₀ χ with hy
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 (trialState_ne_zero hχ0)
  have hyP : y ∈ physicalSubspace b bm Λ matter o μ₀ :=
    trialState_mem_physicalSubspace (fun g ↦ (hb.isAdjoint_translations g).1)
      (fun g ↦ (hb.isAdjoint_translations g).2) h.unitary hb.vacuum hχ
  set y' : ConfigL2 (E ⊕ V) (κ × m) := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hy'
  have hy1 : ‖y'‖ = 1 := by
    rw [hy', norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hy0]
  have hfin : (Function.support fun k ↦ (∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s)) *
      ‖y' k‖ ^ 2).Finite := by
    refine (finite_support_trialState (b := b) (bm := bm) (o := o) (μ₀ := μ₀) (E := E) χ).subset
      fun k hk h0 ↦ hk ?_
    have h1 : y' k = ((‖y‖⁻¹ : ℝ) : ℂ) * y k := rfl
    have h2 : y' k = 0 := by rw [h1, show y k = 0 from h0, mul_zero]
    change _ * ‖y' k‖ ^ 2 = 0
    rw [h2, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hs1 : Summable fun k ↦ (∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s)) * ‖y' k‖ ^ 2 :=
    summable_of_hasFiniteSupport hfin
  have hs := hs1.hasSum
  refine ⟨y', Submodule.smul_mem _ _ hyP, hy1, _, ?_, hs⟩
  have h2 : ∀ k, (∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s)) * ‖y' k‖ ^ 2 ≤
      M₁ * Fintype.card V * ‖y' k‖ ^ 2 := fun k ↦ by
    by_cases h0 : y k = 0
    · have h1 : y' k = ((‖y‖⁻¹ : ℝ) : ℂ) * y k := rfl
      rw [h1, h0]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨h3, h4⟩ := eq_of_trialState_ne_zero h0
      rw [Fintype.sum_sum_type]
      have h5 : ∑ e, siteWeight ev a a₀ 0 μ₀ M (.inl e) (k (.inl e)) = 0 :=
        sum_eq_zero fun e _ ↦ by simp [siteWeight, matterWeight, h3, hb.ev_vacuum]
      have h6 : ∑ v, siteWeight ev a a₀ 0 μ₀ M (.inr v) (k (.inr v)) ≤ ∑ _v : V, M₁ :=
        sum_le_sum fun v _ ↦ by
          have h7 : siteWeight ev a a₀ 0 μ₀ M (.inr v) (k (.inr v)) = M v (k (.inr v)).2 := by
            simp [siteWeight, matterWeight, h3, hb.ev_vacuum]
          rw [h7]
          exact (le_abs_self _).trans (h.mass_le _ _)
      rw [h5, zero_add]
      refine h6.trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have h3 := hasSum_le h2 hs ((FluxTail.hasSum_norm_sq y').mul_left (M₁ * Fintype.card V))
  rwa [hy1, one_pow, mul_one] at h3

/-- **The mean energy of a link is bounded, uniformly in the size of the lattice.** Let there be a
family of symmetries `w ∈ W` of the lattice and of `H` with `|V| ≤ q |W|`, such that the images of
the link `e` are different, at most `c'` plaquettes and links for every vertex, and a
gauge-invariant vector `χ_v ≠ 0` at every vertex. Let `z₁ ≥ 1` bound the partition functions of the
sites at the inverse temperature `β₀ / 2`. -/
theorem IsLinkBasis.mean_link_energy_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hc : 0 < c) (hF : IsFermionMatter bm matter τ par)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (hβ₀ : 0 < β₀) (hbd : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hM0 : ∀ v ν, 0 ≤ M v ν)
    (h : IsThermalFamily (fun k ↦ ∑ s, siteWeight ev a a₀ 0 μ₀ M s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψ1 : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {W : Type*} [Fintype W] {σV : W → Equiv.Perm V} {σE : W → Equiv.Perm E}
    {σP : W → Equiv.Perm P} (hσ : ∀ w, IsLatticeSymmetry Λ plaq (σV w) (σE w) (σP w))
    (hm : ∀ w v, matter (σV w v) = matter v) (hτσ : ∀ w v, τ (σV w v) = τ v)
    (ha : ∀ w e, a (σE w e) = a e) (hβ : ∀ w p, β (σP w p) = β p)
    (ht : ∀ w e, t (σE w e) = t e) (hMσ : ∀ w v, M (σV w v) = M v)
    (hq : (Fintype.card V : ℝ) ≤ q * Fintype.card W)
    (hc' : (Fintype.card (P ⊕ E) : ℝ) ≤ c' * Fintype.card V) (hz₁ : 1 ≤ z₁)
    (hZ : ∀ s : E ⊕ V,
      (Summable fun x : κ × m ↦ Real.exp (-(β₀ / 2 * siteWeight ev a a₀ 0 μ₀ M s x))) ∧
        ∑' x : κ × m, Real.exp (-(β₀ / 2 * siteWeight ev a a₀ 0 μ₀ M s x)) ≤ z₁)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    ∑' k, ENNReal.ofReal (p k) * potentialEnergy
        (fun x : E ⊕ V → κ × m ↦ siteWeight ev a a₀ 0 μ₀ M (.inl e) (x (.inl e))) (ψ k) ≤
      ENNReal.ofReal (q * (2 / β₀ * ((1 + c') * Real.log z₁) + 2 * M₁ +
        8 * Fintype.card n * B * c')) := by
  classical
  have hN0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨Λ.src e⟩)
  have hc0 : 0 ≤ c' := by
    by_contra h0
    have h1 : (0 : ℝ) ≤ Fintype.card (P ⊕ E) := Nat.cast_nonneg _
    nlinarith
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hbd.mass_le (Λ.src e) μ₀)
  have hW0 : (0 : ℝ) < Fintype.card W := by
    refine (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ ?_
    rw [← h0, mul_zero] at hq
    exact hq.not_gt hN0
  have hlog := Real.log_nonneg hz₁
  set u : E ⊕ V → κ × m → ℝ := siteWeight ev a a₀ 0 μ₀ M with hu
  have hu0 : ∀ s x, 0 ≤ u s x := fun s x ↦ by
    rcases s with e | v
    · refine add_nonneg (mul_nonneg (ha₀.le.trans (hbd.le_electric e)) (hb.ev_nonneg hc _)) ?_
      simp [matterWeight]
    · exact add_nonneg (mul_nonneg ha₀.le (hb.ev_nonneg hc _)) (hM0 v _)
  set Sb := ∑ p, fermionCoupling b bm Λ matter τ r plaq β t p with hSb
  have hTs : IsSelfAdjoint Sb := isSelfAdjoint_sum _ fun p _ ↦ hF.isSelfAdjoint hf r p
  have hSn : ‖Sb‖ ≤ 2 * Fintype.card n * B * c' * Fintype.card V := by
    refine (norm_sum_le_of_le _ fun p _ ↦
      hF.norm_fermionCoupling_le' hf r hbd.plaquette_le hbd.hopping_le p).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_assoc _ c']
    exact mul_le_mul_of_nonneg_left hc' (by positivity)
  -- the total energy
  obtain ⟨y, hyP, hy1, e₀, he₀, hye⟩ := hb.exists_trialState (Λ := Λ) (μ₀ := μ₀) hbd hχ0 hχ
  have hprod : ∏ s, ∑' x, Real.exp (-(β₀ / 2 * u s x)) ≤ z₁ ^ Fintype.card (E ⊕ V) := by
    refine (prod_le_prod₀ (fun s _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
      fun s _ ↦ (hZ s).2).trans_eq ?_
    rw [prod_const, card_univ]
  have hy2 := hψ1 y hyP
  rw [hy1, one_pow] at hy2
  have htot := h.mean_potential_le (fun k ↦ sum_nonneg fun s _ ↦ hu0 s _) hTs hβ₀
    (summable_exp_neg_sum fun s ↦ (hZ s).1)
    ((tsum_exp_neg_sum_le fun s ↦ (hZ s).1).trans hprod) (one_le_pow₀ hz₁) hy1 hy2 hye
  set 𝔪 : E ⊕ V → ℝ≥0∞ := fun s ↦ ∑' k, ENNReal.ofReal (p k) *
    potentialEnergy (fun x : E ⊕ V → κ × m ↦ u s (x s)) (ψ k) with h𝔪
  have hsum : ∑ s, 𝔪 s = ∑' k, ENNReal.ofReal (p k) *
      potentialEnergy (fun x : E ⊕ V → κ × m ↦ ∑ s, u s (x s)) (ψ k) := by
    rw [h𝔪, ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine tsum_congr fun k ↦ ?_
    rw [potentialEnergy_sum (w := fun s (x : E ⊕ V → κ × m) ↦ u s (x s))
      (fun s x ↦ hu0 s (x s)) univ (ψ k), mul_sum]
  -- the average over the symmetries
  have hsym : ∀ w, 𝔪 (.inl (σE w e)) = 𝔪 (.inl e) := fun w ↦
    (hb.mean_link_energy_symmetry hc hF hf r ha₀ hbd.le_electric h hψP hψ1 (hσ w) (hm w) (hτσ w)
      (ha w) (hβ w) (ht w) (hMσ w) e).symm
  have havg : (Fintype.card W : ℝ≥0∞) * 𝔪 (.inl e) ≤ ∑ s, 𝔪 s := by
    calc (Fintype.card W : ℝ≥0∞) * 𝔪 (.inl e) = ∑ w, 𝔪 (.inl (σE w e)) := by
          rw [sum_congr rfl fun w _ ↦ hsym w, sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ s ∈ univ.map ⟨fun w ↦ (.inl (σE w e) : E ⊕ V), Sum.inl_injective.comp he⟩, 𝔪 s := by
          rw [sum_map]
          rfl
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  set K : ℝ := 2 / β₀ * ((1 + c') * Real.log z₁) + 2 * M₁ + 8 * Fintype.card n * B * c' with hK
  have hK0 : 0 ≤ K := by positivity
  have hcard : (Fintype.card (E ⊕ V) : ℝ) ≤ (1 + c') * Fintype.card V := by
    rw [Fintype.card_sum] at hc' ⊢
    push_cast at hc' ⊢
    have h1 : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
    linarith
  have hR : 2 / β₀ * Real.log (z₁ ^ Fintype.card (E ⊕ V)) + 2 * e₀ + 4 * ‖Sb‖ ≤
      Fintype.card W * (q * K) := by
    have h1 : 2 / β₀ * Real.log (z₁ ^ Fintype.card (E ⊕ V)) ≤
        2 / β₀ * (((1 + c') * Fintype.card V) * Real.log z₁) := by
      rw [Real.log_pow]
      gcongr
    calc _ ≤ 2 / β₀ * (((1 + c') * Fintype.card V) * Real.log z₁) +
          2 * (M₁ * Fintype.card V) + 4 * (2 * Fintype.card n * B * c' * Fintype.card V) := by
            gcongr
      _ = Fintype.card V * K := by rw [hK]; ring
      _ ≤ q * Fintype.card W * K := mul_le_mul_of_nonneg_right hq hK0
      _ = _ := by ring
  rw [← hsum] at htot
  have h1 := (havg.trans htot).trans (ENNReal.ofReal_le_ofReal hR)
  rw [ENNReal.ofReal_mul hW0.le, ENNReal.ofReal_natCast] at h1
  have hW1 : (Fintype.card W : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast fun h0 : Fintype.card W = 0 ↦ hW0.ne' (by rw [h0, Nat.cast_zero])
  exact (ENNReal.mul_le_mul_iff_right hW1 (ENNReal.natCast_ne_top _)).1 h1

end Mean

/-- An operator that conserves the energies of the sites commutes with the functions of the total
energy. -/
theorem commute_mulOp_of_conserve {𝔼 X : Type*} [Fintype 𝔼] {u : 𝔼 → X → ℝ}
    {U : ConfigL2 𝔼 X →L[ℂ] ConfigL2 𝔼 X}
    (hU : ∀ x y s, u s (x s) ≠ u s (y s) → U (ketL2 y) x = 0) (g : ℝ → ℝ) (C : ℝ)
    (hC : ∀ x : 𝔼 → X, |g (∑ s, u s (x s))| ≤ C) (φ : ConfigL2 𝔼 X) :
    U (FluxTail.mulOp (fun x : 𝔼 → X ↦ g (∑ s, u s (x s))) C hC φ) =
      FluxTail.mulOp (fun x : 𝔼 → X ↦ g (∑ s, u s (x s))) C hC (U φ) := by
  classical
  set O := FluxTail.mulOp (fun x : 𝔼 → X ↦ g (∑ s, u s (x s))) C hC with hO
  have hOx : ∀ φ x, O φ x = (g (∑ s, u s (x s)) : ℂ) * φ x := fun _ _ ↦ rfl
  have h1 : U * O = O * U := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    have h2 : O (ketL2 y) = (g (∑ s, u s (y s)) : ℂ) • ketL2 y := by
      ext x
      change O (ketL2 y) x = (g (∑ s, u s (y s)) : ℂ) * ketL2 y x
      rw [hOx, ketL2_apply]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hOx, h2, map_smul]
    change (g (∑ s, u s (y s)) : ℂ) * U (ketL2 y) x = _
    by_cases h : ∀ s, u s (x s) = u s (y s)
    · rw [sum_congr rfl fun s _ ↦ h s]
    · push Not at h
      obtain ⟨s, hs⟩ := h
      rw [hU x y s hs, mul_zero, mul_zero]
  exact DFunLike.congr_fun h1 φ

/-! ### The theorem -/

/-- **The thermal area law on the gauge-invariant states for a compact gauge group with fermions, at
every coupling and temperature and without a cutoff.** Given bounds `a₀ > 0` of the electric
couplings from below, `B` of the other couplings and `M₁` of the masses, the inverse temperature
`β₀ > 0`, a number `c'` and a number `q`, there is `C ≥ 0` with the following property. Let the
lattice be finite with at most `c'` plaquettes and links for every vertex, and let it and the
Hamiltonian have a family of symmetries `w ∈ W`, for example translations, with `|V| ≤ q |W|`, that
map every link to different links. Let the energies of the matter be nonnegative, and let there be a
gauge-invariant vector `χ_v ≠ 0` at every vertex, for example the state without fermions. Then the
Gibbs state on the gauge-invariant states exists, has finite entropy, and for every set `A` of
vertices

`S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ) ≤ C (|∂A| + |F_A|)`,

`∂A` the plaquettes and hopping terms and `F_A` the links across the cut. There is no hypothesis on
the state, on a gap, or on the size of the couplings, and `C` does not depend on the lattice. -/
theorem IsLinkBasis.exists_physicalThermalState [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {f : κ → ℕ} (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (bm : Module.Basis m ℂ Mm) (μ₀ : m) {a₀ B M₁ β₀ : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B)
    (hβ₀ : 0 < β₀) (q c' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type uV} {E : Type uE} {P W : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] [Fintype W] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)}
      {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {a : E → ℝ} {M : V → m → ℝ} {β : P → ℂ}
      {t : E → ℂ} {a₁ : ℝ} {χ : V → Mm} {σV : W → Equiv.Perm V} {σE : W → Equiv.Perm E}
      {σP : W → Equiv.Perm P},
      IsFermionMatter bm matter τ par → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      (∀ v ν, 0 ≤ M v ν) → (∀ v, χ v ≠ 0) → (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      (∀ w, IsLatticeSymmetry Λ plaq (σV w) (σE w) (σP w)) →
      (∀ w v, matter (σV w v) = matter v) → (∀ w v, τ (σV w v) = τ v) →
      (∀ w e, a (σE w e) = a e) → (∀ w p, β (σP w p) = β p) → (∀ w e, t (σE w e) = t e) →
      (∀ w v, M (σV w v) = M v) → (∀ e, Function.Injective fun w ↦ σE w e) →
      (Fintype.card V : ℝ) ≤ q * Fintype.card W →
      (Fintype.card (P ⊕ E) : ℝ) ≤ c' * Fintype.card V → ∀ r : V ↪ ℕ,
      ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ),
        IsPhysicalThermalState b bm ev o μ₀ Λ matter τ r plaq a M β t β₀ C ψ lam p z := by
  obtain ⟨z₁, hz₁, hZ⟩ := hb.exists_partition_site_le (m := m) hT hc μ₀ ha₀ (half_pos hβ₀)
  have hlog := Real.log_nonneg hz₁
  set K : ℝ := q * (2 / β₀ * ((1 + c') * Real.log z₁) + 2 * M₁ + 8 * Fintype.card n * B * c')
    with hK
  set C₁ : ℝ := 2 * (β₀ / 2 * max 0 K + Real.log z₁) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max (4 * β₀ * Fintype.card n * B) C₁, le_max_of_le_right hC₁0, ?_⟩
  intro V E P W _ _ _ _ _ _ Λ plaq matter τ par a M β t a₁ χ σV σE σP hF hbd hM0 hχ0 hχ hσ hm hτσ
    ha hβ ht hMσ he hq hc' r
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hZ' := hZ (V := V) hbd.le_electric hM0
  set u : E ⊕ V → κ × m → ℝ := siteWeight ev a a₀ 0 μ₀ M with hu
  have hu0 : ∀ s x, 0 ≤ u s x := fun s x ↦ by
    rcases s with e | v
    · refine add_nonneg (mul_nonneg (ha₀.le.trans (hbd.le_electric e)) (hb.ev_nonneg hc _)) ?_
      simp [matterWeight]
    · exact add_nonneg (mul_nonneg ha₀.le (hb.ev_nonneg hc _)) (hM0 v _)
  have hu' : ∀ k : E ⊕ V → κ × m, 0 ≤ ∑ s, u s (k s) := fun k ↦ sum_nonneg fun s _ ↦ hu0 s _
  have hTs : IsSelfAdjoint (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) :=
    isSelfAdjoint_sum _ fun p _ ↦ hF.isSelfAdjoint hf r p
  have hs : Summable fun k : E ⊕ V → κ × m ↦ Real.exp (-(β₀ * ∑ s, u s (k s))) :=
    summable_exp_neg_sum fun s ↦ hb.summable_exp_siteWeight hT
      (fun e ↦ ha₀.trans_le (hbd.le_electric e)) ha₀ hβ₀ s
  have hs2 : Summable fun k : E ⊕ V → κ × m ↦ Real.exp (-(β₀ / 2 * ∑ s, u s (k s))) :=
    summable_exp_neg_sum fun s ↦ (hZ' s).1
  have hinv := siteWeight_eq_of_gaugeMatrices (Λ := Λ) (matter := matter) (a := a) (a₀ := a₀)
    (μ₀ := μ₀) (bm := bm) hT hb.casimir_eq hbd.mass_invariant
  have hcons := physicalSymmetries_conserve hl hr hF.unitary o μ₀ hinv
  -- the Gibbs state exists
  have h𝓥 : ∀ x, x ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, U x = x := fun x ↦
    mem_physicalSubspace_iff_symmetries hl hr hF.unitary o μ₀
  have hclosed : IsClosed (physicalSubspace b bm Λ matter o μ₀ :
      Set (ConfigL2 (E ⊕ V) (κ × m))) := by
    have h1 : (physicalSubspace b bm Λ matter o μ₀ : Set (ConfigL2 (E ⊕ V) (κ × m))) =
        ⋂ U ∈ physicalSymmetries b bm Λ matter o μ₀, {x | U x = x} := by
      ext x
      simp only [SetLike.mem_coe, h𝓥, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [h1]
    exact isClosed_biInter fun U _ ↦ isClosed_eq U.continuous continuous_id
  obtain ⟨y, hyP, hy1, -⟩ := hb.exists_trialState (Λ := Λ) (μ₀ := μ₀) hbd hχ0 hχ
  have hne : physicalSubspace b bm Λ matter o μ₀ ≠ ⊥ := fun h0 ↦ by
    rw [h0, Submodule.mem_bot] at hyP
    rw [hyP, norm_zero] at hy1
    exact zero_ne_one hy1
  have hTP : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) x ∈
        physicalSubspace b bm Λ matter o μ₀ := fun x hx ↦ by
    refine (h𝓥 _).2 fun U hU ↦ ?_
    have h1 : Commute U (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) := by
      refine Commute.sum_right _ _ _ fun p _ ↦ ?_
      rcases hU with ⟨v, g, rfl⟩ | ⟨s, rfl⟩
      · exact hF.commute_gaugeL2 hf r hl hr _ p
      · exact hF.commute_idleSign hf r o μ₀ s p
    rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, (h𝓥 x).1 hx U hU]
  obtain ⟨η, ψ, lam, p, z, h1, h2, h3, -⟩ := exists_isThermalFamily hu' hβ₀ hs hTs
    (physicalSubspace b bm Λ matter o μ₀) hclosed hne hTP fun g C hC x hx ↦ by
      refine (h𝓥 _).2 fun U hU ↦ ?_
      rw [commute_mulOp_of_conserve (hcons U hU) g C hC, (h𝓥 x).1 hx U hU]
  refine ⟨η, ψ, lam, p, z,
    { physical := h2
      orthonormal := h1.orthonormal
      complete := h3
      eigen := fun k x ↦ ?_
      weight_eq := h1.weight_eq
      hasSum := h1.hasSum
      entropy_ne_top := h1.entropy_ne_top hu' hβ₀ hs2
      siteEntropy_add_le := fun A ↦ ?_ }⟩
  · by_cases hx : ∀ s, idleValue o μ₀ s x = 1
    · rw [← sum_siteWeight_eq (a₀ := a₀) (Δ₀ := 0) (a := a) (M := M) hb.ev_vacuum hx]
      have h4 := h1.eigen k x
      push_cast at h4 ⊢
      exact h4
    · push Not at hx
      obtain ⟨s, hs⟩ := hx
      rw [(h2 k).2 x s hs, (hTP _ (h2 k)).2 x s hs]
      simp
  -- the area law
  have h4 := hF.thermal_physical_siteEntropy_add_le hf r hl hr o μ₀ h1 h2 h3 hu0
    (fun s E₀ ↦ ?_) hinv hβ₀ hbd.plaquette_le hbd.hopping_le A
  · refine h4.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    set F := (cutLinks Λ A).map (Function.Embedding.inl : E ↪ E ⊕ V) with hFdef
    have h5 := hF.isThermalFamily_reorder hf r A h1
    have h6 := siteEntropy_le_of_energy (fun k ↦ (h5.weight_pos k).le) h5.orthonormal.1 h5.hasSum
      (w := fun s x ↦ β₀ / 2 * u s x) (fun s x ↦ mul_nonneg (by positivity) (hu0 s x)) hz₁ F
      (fun s _ ↦ by simpa only [one_mul] using (hZ' s).1)
      fun s _ ↦ by simpa only [one_mul] using (hZ' s).2
    have h7 : ∀ s ∈ F, ∑' k, ENNReal.ofReal (p k) * potentialEnergy
        (fun x : E ⊕ V → κ × m ↦ β₀ / 2 * u s (x s))
          (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ k) ≤
        ENNReal.ofReal (β₀ / 2 * max 0 K) := fun s hs ↦ by
      obtain ⟨e, -, rfl⟩ := mem_map.1 hs
      have h8 := hb.mean_link_energy_le hc hF hf r ha₀ hB hβ₀ hbd hM0 h1 h2 h3 hχ0 hχ hσ hm hτσ ha
        hβ ht hMσ hq hc' hz₁ hZ' e (he e)
      have h9 : ∀ k, potentialEnergy (fun x : E ⊕ V → κ × m ↦ β₀ / 2 * u (.inl e) (x (.inl e)))
          (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ k) = ENNReal.ofReal (β₀ / 2) *
            potentialEnergy (fun x : E ⊕ V → κ × m ↦ u (.inl e) (x (.inl e))) (ψ k) := fun k ↦ by
        rw [potentialEnergy, potentialEnergy, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), IsFermionMatter.reorderedFamily,
          norm_reorderL2_apply hF, mul_assoc]
      change ∑' k, ENNReal.ofReal (p k) * potentialEnergy
        (fun x : E ⊕ V → κ × m ↦ β₀ / 2 * u (.inl e) (x (.inl e))) _ ≤ _
      simp only [h9, mul_left_comm _ (ENNReal.ofReal (β₀ / 2))]
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (h8.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) _
    have h8 : siteEntropy (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ) p F ≤
        ENNReal.ofReal (F.card * (β₀ / 2 * max 0 K + Real.log z₁)) := by
      refine h6.trans ((add_le_add (sum_le_sum h7) le_rfl).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
    have h9 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have h10 := add_le_add (le_refl (ENNReal.ofReal (4 * β₀ * Fintype.card n * B *
      (touchingCrossingTerms plaq A).card))) (mul_le_mul_right h8 2)
    refine h10.trans ?_
    rw [h9, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h11 : 2 * ((F.card : ℝ) * (β₀ / 2 * max 0 K + Real.log z₁)) =
        C₁ * (cutLinks Λ A).card := by
      rw [hFdef, card_map, hC₁]
      ring
    rw [h11, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  · refine ((hb.finite (E₀ / a₀)).prod (Set.finite_univ (α := m))).subset fun x hx ↦
      ⟨?_, Set.mem_univ _⟩
    change ev x.1 ≤ E₀ / a₀
    rw [le_div_iff₀ ha₀]
    have h5 : u s x ≤ E₀ := hx
    refine le_trans ?_ h5
    rcases s with e | v
    · have h6 := mul_le_mul_of_nonneg_right (hbd.le_electric e) (hb.ev_nonneg hc x.1)
      change _ ≤ a e * ev x.1 + matterWeight 0 μ₀ M (.inl e) x.2
      simp only [matterWeight, Sum.elim_inl, ite_self, add_zero]
      linarith
    · have h6 := hM0 v x.2
      change _ ≤ a₀ * ev x.1 + M v x.2
      linarith

end YangMills

end LGT

end
