/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkMatterStaircase
import LGTLean.Examples.QuarkWall.MassiveBridge

/-!
# The energies with a given number of quarks in the two models

The lowest energy with `N₁` quarks is defined in the tensor product of the matter and the links, as
the min–max value on `LGT.YangMills.numberSector`, for example `LGT.YangMills.quarkEnergy`. In the
site picture there is the set `LGT.YangMills.quarkEnergies` of the mean energies of the normalized
gauge-invariant states with `N₁` quarks. The first is the infimum of the second
(`LGT.YangMills.minMaxValueOn_numberSector_eq_sInf`).

The map `LGT.YangMills.MatterSites.modelL2` takes the vectors of the sector to finitely supported
gauge-invariant functions with the same energy. The restrictions of a gauge-invariant function to
the configurations with bounded electric energies are gauge invariant and finitely supported, and
their energies converge.
-/

open Matrix ManyBody Filter Topology LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

/-- Every linear order of a finite set is given by a rank. -/
theorem exists_rankOrder_eq {V : Type*} [Finite V] [DecidableEq V] (i : LinearOrder V) :
    ∃ r : V ↪ ℕ, rankOrder r = i := by
  have := Fintype.ofFinite V
  let φ := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine ⟨⟨fun v ↦ (φ v).val, fun v w h ↦ φ.injective (Fin.ext h)⟩, LinearOrder.ext fun v w ↦ ?_⟩
  exact φ.le_iff_le

/-- Two sets of numbers that approximate each other from below have the same infimum. -/
theorem sInf_eq_sInf_of_approx {S T : Set ℝ} (h1 : ∀ e ∈ S, ∃ e' ∈ T, e' ≤ e)
    (h2 : ∀ e ∈ T, ∀ ε > 0, ∃ e' ∈ S, e' ≤ e + ε) : sInf S = sInf T := by
  have hlb : lowerBounds S = lowerBounds T := Set.ext fun c ↦
    ⟨fun hc e he ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨e', he', h3⟩ := h2 e he ε hε
      exact (hc he').trans h3, fun hc e he ↦ by
      obtain ⟨e', he', h3⟩ := h1 e he
      exact (hc he').trans h3⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hT : T = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
      obtain ⟨e', he', -⟩ := h2 e he 1 one_pos
      exact he'
    rw [hT]
  · have hT : T.Nonempty := by
      obtain ⟨e, he⟩ := hS
      obtain ⟨e', he', -⟩ := h1 e he
      exact ⟨e', he'⟩
    by_cases hb : BddBelow S
    · have hb' : BddBelow T := by rwa [BddBelow, ← hlb]
      refine (isGLB_csInf hS hb).unique ?_
      rw [IsGLB, hlb]
      exact isGLB_csInf hT hb'
    · have hb' : ¬BddBelow T := by rwa [BddBelow, ← hlb]
      rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow hb']

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {o : κ} {Λ : Lattice V E} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {a₀ : ℝ} {m : V → ℝ}

local notation "𝐁" => productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b
local notation "𝐉" => modelL2 (V := V) (E := E) b (basis n) o ∅

omit [LinearOrder n] [Fintype n] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The configurations with idle factors in their idle states. -/
theorem mem_range_modelConfig {k : E ⊕ V → κ × Finset n} (hk : ∀ c, idleValue o ∅ c k = 1) :
    k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n)) :=
  ⟨(fun v ↦ (k (.inr v)).2, fun e ↦ (k (.inl e)).1), funext fun c ↦ by
    rcases c with e | v
    · exact Prod.ext rfl (idleValue_inl_eq_one.1 (hk _)).symm
    · exact Prod.ext (idleValue_inr_eq_one.1 (hk _)).symm rfl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem modelL2_injective : Function.Injective 𝐉 := fun x y h ↦
  (𝐁).repr.injective (Finsupp.ext fun q ↦ by
    rw [← modelL2_apply_modelConfig b (basis n) o ∅, ← modelL2_apply_modelConfig b (basis n) o ∅]
    exact congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × Finset n) ↦ φ (modelConfig o ∅ q)) h)

/-- **The gauge-invariant states correspond.** -/
theorem mem_physical_iff_modelL2 (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1) (m : V → ℝ)
    {x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    x ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical ↔
      𝐉 x ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := by
  have hm : (fun v ↦ massiveMatter D (m v)) = fun _ : V ↦ FermionFock.matter D :=
    funext fun v ↦ massiveMatter_eq_matter D hdet (m v)
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  rw [hm, GaugeSystem.mem_physical_iff]
  constructor
  · refine fun h ↦ ⟨fun g ↦ ?_, fun k c hk ↦ modelL2_apply_of_notMem b (basis n) o ∅ x ?_⟩
    · rw [gaugeL2_modelL2 hl hr hM]
      exact congrArg _ (h g)
    · rintro ⟨q, rfl⟩
      refine hk ?_
      rcases c with e | v
      exacts [idleValue_inl_eq_one.2 rfl, idleValue_inr_eq_one.2 rfl]
  · intro h g
    have h2 := h.1 g
    rw [gaugeL2_modelL2 hl hr hM] at h2
    exact modelL2_injective h2

/-- **The sectors correspond.** -/
theorem mem_numberSector_iff (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1) (m : V → ℝ)
    (r : V ↪ ℕ) {N₁ : ℕ} {x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    letI := rankOrder r
    x ∈ numberSector D Λ m N₁ ↔
      𝐉 x ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card N₁ := by
  let _ := rankOrder r
  have h1 := mem_physical_iff_modelL2 (Λ := Λ) (o := o) hl hr hU hdet m (x := x)
  have h2 : x ∈ LinearMap.ker (fermionNumber D Λ m - (N₁ : ℂ) • 1) ↔
      𝐉 x ∈ numberSubspace κ V E Finset.card N₁ := by
    have h3 : x ∈ LinearMap.ker (fermionNumber D Λ m - (N₁ : ℂ) • 1) ↔
        numberProj D b N₁ x = x := by
      rw [fermionNumber_apply_of_numberProj (Λ := Λ) (m := m), LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
    rw [h3, ← (𝐁).repr.injective.eq_iff, Finsupp.ext_iff]
    constructor
    · intro h k hk
      by_cases hkr : k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n))
      · obtain ⟨q, rfl⟩ := hkr
        have h4 := h q
        rw [numberProj, repr_diagonalEnd, ite_eq_right (show ¬∑ v, (q.1 v).card = N₁ from hk),
          zero_mul] at h4
        rw [modelL2_apply_modelConfig]
        exact h4.symm
      · exact modelL2_apply_of_notMem b (basis n) o ∅ x hkr
    · intro h q
      rw [numberProj, repr_diagonalEnd]
      by_cases hq : ∑ v, (q.1 v).card = N₁
      · rw [ite_eq_left hq, one_mul]
      · rw [ite_eq_right hq, zero_mul, ← modelL2_apply_modelConfig b (basis n) o ∅]
        exact (h (modelConfig o ∅ q) hq).symm
  exact and_congr h1 h2

omit [DecidableEq V] [DecidableEq E] in
/-- A finitely supported function with idle factors in their idle states comes from the tensor
product. -/
theorem exists_modelL2_eq {y : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hy : (Function.support y).Finite) (hi : ∀ k c, idleValue o ∅ c k ≠ 1 → y k = 0) :
    ∃ x, 𝐉 x = y := by
  classical
  let F := hy.toFinset.preimage (modelConfig (V := V) (E := E) o (∅ : Finset n))
    (modelConfig_injective o ∅).injOn
  refine ⟨(𝐁).repr.symm (Finsupp.onFinset F (fun q ↦ y (modelConfig o ∅ q)) fun q hq ↦
    Finset.mem_preimage.2 (hy.mem_toFinset.2 hq)), lp.ext (funext fun k ↦ ?_)⟩
  by_cases hk : k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n))
  · obtain ⟨q, rfl⟩ := hk
    rw [modelL2_apply_modelConfig, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
  · rw [modelL2_apply_of_notMem b (basis n) o ∅ _ hk]
    by_contra h0
    exact hk (mem_range_modelConfig fun c ↦ by
      by_contra h
      exact h0 (hi k c h).symm)

/-- **The bounds of the energy with `N₁` quarks in the tensor product and the mean energies in the
site picture** approximate each other from below, for the order of the vertices given by a rank
`r`. -/
theorem approx_quarkEnergies (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ c, {k | ev k ≤ c}.Finite) (r : V ↪ ℕ) (N₁ : ℕ) :
    letI := rankOrder r
    (∀ e ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (numberSector D Λ m N₁) 0,
      ∃ e' ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁, e' ≤ e) ∧
    ∀ e ∈ quarkEnergies b ev o Λ plaq β t a₀ m r N₁, ∀ ε > 0,
      ∃ e' ∈ minMaxBoundsOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
        (numberSector D Λ m N₁) 0,
        e' ≤ e + ε := by
  let _ := rankOrder r
  set H := massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m with hH
  set d := MatterLattice.latticeEnergy (E := E) ev (fun _ ↦ a₀)
    (fun (v : V) (S : Finset n) ↦ m v * S.card) with hd
  set A := ∑ i, quarkTerm b Λ plaq β t r i with hA
  have hform : ∀ x, energyForm d A (𝐉 x) = (basisInner 𝐁 x (H x)).re := fun x ↦
    energyForm_modelL2_massive hT hdet hU hUl hev r x
  have hsec := fun x ↦ mem_numberSector_iff (Λ := Λ) (o := o) hl hr hU hdet m r (N₁ := N₁) (x := x)
  refine ⟨fun e he ↦ ?_, fun e he ε hε ↦ ?_⟩
  · -- a vector of the tensor product
    obtain ⟨W, hWL, hW, hWe⟩ := he
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : W)
    have h0 : 𝐉 x ≠ 0 := fun h ↦ hne (Subtype.ext (modelL2_injective (h.trans (map_zero _).symm)))
    have hn : ‖𝐉 x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set z : ℂ := ((‖𝐉 x‖⁻¹ : ℝ) : ℂ) with hz
    have hy : 𝐉 (z • x) = z • 𝐉 x := map_smul _ _ _
    have hy1 : ‖𝐉 (z • x)‖ = 1 := by
      rw [hy, norm_smul, hz, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hsupp : (Function.support (𝐉 (z • x))).Finite :=
      (((𝐁).repr (z • x)).support.finite_toSet.image (modelConfig o ∅)).subset fun k hk ↦ by
        by_cases hkr : k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n))
        · obtain ⟨q, rfl⟩ := hkr
          refine ⟨q, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_), rfl⟩
          rwa [← modelL2_apply_modelConfig b (basis n) o ∅]
        · exact absurd (modelL2_apply_of_notMem b (basis n) o ∅ _ hkr) hk
    let φ : ConfigL2 (E ⊕ V) (κ × Finset n) := ⟨fun k ↦ (d k : ℂ) * 𝐉 (z • x) k,
      memℓp_two_of_finite (hsupp.subset fun k hk h ↦ hk (by simp only [h, mul_zero]))⟩
    refine ⟨_, ⟨𝐉 (z • x), (hsec _).1 (Submodule.smul_mem _ z (hWL hx)), hy1, φ, fun k ↦ rfl, rfl⟩,
      ?_⟩
    have h1 : (⟪𝐉 (z • x), φ + A (𝐉 (z • x))⟫_ℂ).re = energyForm d A (𝐉 (z • x)) := by
      rw [inner_add_right, Complex.add_re, energyForm]
      congr 1
      refine ((Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) _ φ)).congr_fun fun k ↦ ?_).tsum_eq.symm
      change _ = (⟪𝐉 (z • x) k, (d k : ℂ) * 𝐉 (z • x) k⟫_ℂ).re
      rw [RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 := hWe (z • x) (Submodule.smul_mem _ z hx)
    rw [← hform, ← norm_modelL2_sq b (basis n) o ∅, hy1, one_pow, mul_one] at h2
    exact h1.trans_le h2
  · -- the restrictions to finite sets of configurations
    obtain ⟨ψ, hψ, hψ1, φ, hφ, rfl⟩ := he
    have hin : HasSum (fun k ↦ d k * ‖ψ k‖ ^ 2) (⟪ψ, φ⟫_ℂ).re := by
      refine (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) ψ φ)).congr_fun fun k ↦ ?_
      rw [RCLike.inner_apply, hφ, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have he : energyForm d A ψ = (⟪ψ, φ + A ψ⟫_ℂ).re := by
      rw [energyForm, hin.tsum_eq, inner_add_right, Complex.add_re]
    let F : ℕ → Finset (E ⊕ V → κ × Finset n) := fun j ↦
      (MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hfin j).toFinset
    have hFt : Tendsto F atTop atTop := tendsto_atTop_finset_of_monotone
      (fun i j hij k hk ↦ (Set.Finite.mem_toFinset _).2
        (MatterLattice.monotone_energyBox hij ((Set.Finite.mem_toFinset _).1 hk))) fun k ↦ by
          obtain ⟨j, hj⟩ := MatterLattice.exists_mem_energyBox hev0 k
          exact ⟨j, (Set.Finite.mem_toFinset _).2 hj⟩
    have h1 : Tendsto (fun j ↦ energyForm d A (cut (F j : Set (E ⊕ V → κ × Finset n)) ψ)) atTop
        (𝓝 (energyForm d A ψ)) := (tendsto_energy_cut hin.summable).comp hFt
    have h2 : Tendsto (fun j ↦ ‖cut (F j : Set (E ⊕ V → κ × Finset n)) ψ‖ ^ 2) atTop (𝓝 1) := by
      have h3 := (((tendsto_cut ψ).comp hFt).norm).pow 2
      rwa [hψ1, one_pow] at h3
    have h3 := h1.div h2 one_ne_zero
    rw [div_one, he] at h3
    obtain ⟨j, hj1, hj2⟩ := ((h3.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
      (h2.eventually (lt_mem_nhds one_pos))).exists
    set y := cut (F j : Set (E ⊕ V → κ × Finset n)) ψ with hy
    have hyK : y ∈ physicalSubspace b (basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
        numberSubspace κ V E Finset.card N₁ := by
      have h4 := MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
        (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hev j hψ.1
      refine ⟨by rw [hy, Set.Finite.coe_toFinset]; exact h4, fun k hk ↦ ?_⟩
      by_cases hkF : k ∈ (F j : Set (E ⊕ V → κ × Finset n))
      · rw [hy, cut_apply_of_mem hkF, hψ.2 k hk]
      · rw [hy, cut_apply_of_notMem hkF]
    obtain ⟨x, hx⟩ := exists_modelL2_eq (b := b) (o := o) (y := y)
      ((F j).finite_toSet.subset fun k hk ↦ by
        by_contra h
        exact hk (by rw [hy, cut_apply_of_notMem h])) hyK.1.2
    have hx0 : x ≠ 0 := fun h ↦ by
      rw [← hx, h, map_zero, norm_zero] at hj2
      simp at hj2
    refine ⟨_, mem_minMaxBoundsOn_zero_of_le (e := energyForm d A y / ‖y‖ ^ 2)
      ((hsec x).2 (hx ▸ hyK)) hx0 ?_, hj1.le⟩
    rw [← hform, ← norm_modelL2_sq b (basis n) o ∅, hx, div_mul_cancel₀ _ hj2.ne']

/-- **The lowest energy with `N₁` quarks is the infimum of the mean energies in the site picture**,
and there are gauge-invariant states with `N₁` quarks in one picture if and only if there are some
in the other one. -/
theorem minMaxValueOn_numberSector_eq_sInf (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hev0 : ∀ k, 0 ≤ ev k)
    (hfin : ∀ c, {k | ev k ≤ c}.Finite) (r : V ↪ ℕ) (N₁ : ℕ) :
    letI := rankOrder r
    minMaxValueOn 𝐁 (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m) (numberSector D Λ m N₁) 0 =
        sInf (quarkEnergies b ev o Λ plaq β t a₀ m r N₁) ∧
      (numberSector D Λ m N₁ ≠ ⊥ ↔ (quarkEnergies b ev o Λ plaq β t a₀ m r N₁).Nonempty) := by
  let _ := rankOrder r
  obtain ⟨h1, h2⟩ := approx_quarkEnergies (o := o) (Λ := Λ) (plaq := plaq) (β := β) (t := t)
    (a₀ := a₀) (m := m) hT hdet hl hr hU hUl hev hev0 hfin r N₁
  refine ⟨sInf_eq_sInf_of_approx h1 h2, fun h ↦ ?_, fun ⟨e, he⟩ h ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨e, he⟩ := minMaxBoundsOn_nonempty (b := 𝐁)
      (T := massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (finrank_span_singleton hx0)
    obtain ⟨e', he', -⟩ := h1 e he
    exact ⟨e', he'⟩
  · obtain ⟨e', ⟨W, hW, hW1, -⟩, -⟩ := h2 e he 1 one_pos
    rw [h, le_bot_iff] at hW
    rw [hW, finrank_bot] at hW1
    omega

end YangMills

end LGT

end
