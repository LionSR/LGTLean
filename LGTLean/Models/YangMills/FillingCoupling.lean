/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StrongCouplingGroundVector
import LGTLean.Models.YangMills.VacuumLink
import LGTLean.Reduction.ProductVacuum.FillingGap

/-!
# The gap at strong coupling from the vacuum links of the plaquettes

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of the pure theory of a
compact matrix group, without a cutoff, on a finite lattice without loops, double links and
triangles. Let every plaquette have four different links, let a link belong to at most `d`
plaquettes, and let `Δ ≤ a_e c` for the gap `c` of the electric energy of a link, `|β_p| ≤ B`. Let
the representation, of dimension `N ≥ 2`, have scalar commutant, as the defining representation of
`SU(N)`. If

`10 d N B ≤ Δ`,

then there is a normalized gauge-invariant ground vector `Ω` with the gap `Δ - (18/5) d N B`, at
least `(16/25) Δ`, on all states
(`LGT.YangMills.IsLinkBasis.exists_groundVector_of_vacuumLinks`). On the square lattice
`d = 2`, and the condition is `20 N B ≤ Δ`. The general theory of
`LGTLean/Models/YangMills/StrongCouplingGroundVector.lean` asks for `80 e d N B < Δ`, without a
condition on the representation or on the lattice.

*Proof.* The argument is that of `docs/conjectures/compact_group_gap.md`. A plaquette has the norm
`2 B` as soon as one of its links is without flux, and it excites the links without flux
(`LGTLean/Models/YangMills/VacuumLink.lean`). So it is a filling term
(`LGTLean/Reduction/ProductVacuum/FillingBound.lean`), and the expansion is done among the
gauge-invariant functions, whose excitations have at least four links. This is done for the
Hamiltonian between the states of the links with `E² ≤ r`, with constants that do not depend on `r`,
and the gap passes to the limit `r → ∞`.

These are statements at strong coupling, at a fixed lattice spacing. The condition is sufficient and
not sharp.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### The numbers -/

/-- Bounds for the powers of the weight `θ = ν √(1 + (1 + u)²)`, `ν⁴ = N ≥ 2`, `0 ≤ u ≤ 3/40`. -/
private theorem weight_bounds {N ν u : ℝ} (hN2 : 2 ≤ N) (hν : 0 ≤ ν) (hνN : ν ^ 4 = N)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 40) : ∃ θ : ℝ, θ = ν * √(1 + (1 + u) ^ 2) ∧ 1.681 ≤ θ ∧
      θ ≤ 0.874 * N ∧ θ ^ 2 ≤ 1.5256 * N ∧ θ ^ 4 ≤ 4.6468 * N := by
  set t : ℝ := √(1 + (1 + u) ^ 2) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 + (1 + u) ^ 2 := Real.sq_sqrt (by positivity)
  have ht2' : t ^ 2 ≤ 2.155625 := by rw [ht2]; nlinarith
  have ht2'' : 2 ≤ t ^ 2 := by rw [ht2]; nlinarith
  have ht1 : t ≤ 1.4683 := abs_le_of_sq_le_sq' (by norm_num; linarith) (by norm_num) |>.2
  have ht1' : 1.414 ≤ t := abs_le_of_sq_le_sq' (by norm_num; linarith) ht0 |>.2
  have ht4 : t ^ 4 ≤ 4.6468 := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this]
    exact (pow_le_pow_left₀ (by positivity) ht2' 2).trans (by norm_num)
  have hν1 : 1.189 ≤ ν := by
    by_contra! h
    have h1 : ν ^ 4 < 1.189 ^ 4 := pow_lt_pow_left₀ h hν (by norm_num)
    rw [hνN] at h1
    norm_num at h1
    linarith
  have hν3 : 1.68 ≤ ν ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hν1 3)
  have hν2 : 1.413 ≤ ν ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hν1 2)
  have hνle : ν * 1.68 ≤ N := by
    rw [← hνN, show ν ^ 4 = ν * ν ^ 3 by ring]
    exact mul_le_mul_of_nonneg_left hν3 hν
  have hν2le : ν ^ 2 * 1.413 ≤ N := by
    rw [← hνN, show ν ^ 4 = ν ^ 2 * ν ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hν2 (by positivity)
  refine ⟨ν * t, rfl, ?_, ?_, ?_, ?_⟩
  · calc (1.681 : ℝ) ≤ 1.189 * 1.414 := by norm_num
      _ ≤ ν * t := by gcongr
  · calc ν * t ≤ ν * 1.4683 := by gcongr
      _ ≤ _ := by linarith
  · rw [mul_pow]
    calc ν ^ 2 * t ^ 2 ≤ ν ^ 2 * 2.155625 := by gcongr
      _ ≤ _ := by linarith
  · rw [mul_pow, hνN]
    calc N * t ^ 4 ≤ N * 4.6468 := by gcongr
      _ = _ := mul_comm _ _

/-- **The numbers of the expansion for a plaquette**: `k = m = 4`, `r = 3/(5N)`, `N = ν⁴ ≥ 2`,
`θ = ν √(1 + (1 + r/4)²)`, `μ = (9/5) N`, and `q⁴ + μ r ≤ 3`. -/
theorem exists_isFillingBounds_plaquette {N : ℕ} (hN : 2 ≤ N) {ν : ℝ} (hν : 0 ≤ ν)
    (hνN : ν ^ 4 = N) : ∃ Y Q : ℝ,
      IsFillingBounds (ν * √(1 + (1 + 3 / (5 * N) / (4 : ℕ)) ^ 2)) (3 / (5 * N)) Y Q (9 / 5 * N)
        4 4 ∧
      (1 + 3 / (5 * N) / (4 : ℕ) * Y) ^ 4 + 9 / 5 * N * (3 / (5 * N)) ≤ 3 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set u : ℝ := 3 / (5 * N) / (4 : ℕ) with hu
  have huN : u * N = 3 / 20 := by
    rw [hu]
    push_cast
    field_simp
    norm_num
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 3 / 40 := by
    have : u * 2 ≤ u * N := by gcongr
    linarith
  obtain ⟨θ, hθ, hθ1, hθN, hθ2, hθ4⟩ := weight_bounds hN2 hν hνN hu0.le hu1
  rw [← hθ]
  have hθ0 : 0 ≤ θ := by linarith
  have h2 : 2.8 ≤ θ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hθ1 2)
  have h3 : 4.7 ≤ θ ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hθ1 3)
  have h43 : 1.681 * θ ^ 3 ≤ θ ^ 4 := by
    rw [show θ ^ 4 = θ * θ ^ 3 by ring]
    gcongr
  have h42 : 2.8 * θ ^ 2 ≤ θ ^ 4 := by
    rw [show θ ^ 4 = θ ^ 2 * θ ^ 2 by ring]
    gcongr
  have h41 : 4.7 * θ ≤ θ ^ 4 := by
    rw [show θ ^ 4 = θ ^ 3 * θ by ring]
    gcongr
  have huθ : u * θ ^ 4 ≤ 0.69702 := by
    calc u * θ ^ 4 ≤ u * (4.6468 * N) := by gcongr
      _ = 4.6468 * (u * N) := by ring
      _ = _ := by rw [huN]; norm_num
  have huQ0 : 0 ≤ u * θ ^ 4 := by positivity
  set q : ℝ := 1 + u * (θ ^ 4 / 4) with hq
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hq0 : 0 ≤ q := by linarith
  have hq2 : q ≤ 1.17426 := by
    rw [hq, ← mul_div_assoc]
    linarith
  have hqq : q ^ 2 ≤ 1.3789 := (pow_le_pow_left₀ hq0 hq2 2).trans (by norm_num)
  have hqqq : q ^ 3 ≤ 1.6192 := (pow_le_pow_left₀ hq0 hq2 3).trans (by norm_num)
  have hq4 : q ^ 4 ≤ 1.9014 := (pow_le_pow_left₀ hq0 hq2 4).trans (by norm_num)
  have huQ : u * θ ^ 4 / (1 + u) ≤ 0.34851 * N :=
    (div_le_self huQ0 (by linarith)).trans (by linarith)
  have hp1 : θ * q ^ 3 ≤ 0.874 * N * 1.6192 := by gcongr
  have hp2 : θ ^ 2 * q ^ 2 ≤ 1.5256 * N * 1.3789 := by gcongr
  have hp3 : θ ^ 3 * q ≤ 2.765 * N * 1.17426 := by
    have : θ ^ 3 ≤ 2.765 * N := by linarith
    gcongr
  refine ⟨θ ^ 4 / 4, θ ^ 4, ⟨by positivity, by norm_num, by positivity, fun j h1 h4 ↦ ?_,
    fun j h1 h4 ↦ ?_, by positivity, fun j h1 h4 ↦ ?_⟩, ?_⟩
  · interval_cases j <;> norm_num <;> linarith
  · change θ ^ j * q ^ (4 - j) ≤ θ ^ 4
    have hqθ : q ≤ θ := by linarith
    calc θ ^ j * q ^ (4 - j) ≤ θ ^ j * θ ^ (4 - j) := by gcongr
      _ = θ ^ 4 := by rw [← pow_add, Nat.add_sub_cancel' h4]
  · change θ ^ j * q ^ (4 - j) + u * θ ^ 4 / (1 + u) ≤ 9 / 5 * N * j
    interval_cases j <;> norm_num <;> linarith
  · change q ^ 4 + 9 / 5 * N * (3 / (5 * N)) ≤ 3
    have h5 : 9 / 5 * (N : ℝ) * (3 / (5 * N)) = 27 / 25 := by
      field_simp
      norm_num
    rw [h5]
    linarith

/-! ### The magnetic term at a cutoff -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

variable (E) in
/-- The configurations of the links in the states of `s` as configurations. -/
def linkStates (s : Finset κ) : Config (fun _ : E ↦ s) ↪ (E → κ) :=
  ⟨fun y e ↦ y e, fun _ _ h ↦ funext fun e ↦ Subtype.ext (congrFun h e)⟩

omit [Fintype P] [Fintype V] [DecidableEq V] in
/-- **The magnetic term at a cutoff is the matrix of the bounded operator.** -/
theorem IsLinkBasis.cutoffInteraction_term [Finite V] [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (s : Finset κ) (p : P) : (cutoffInteraction Λ b s plaq β).term p =
      compressMatrix (linkStates E s) (hb.magneticOperator (β p) (plaq p).2.steps) := by
  classical
  cases nonempty_fintype V
  have key : ∀ {x : V} (q : Λ.Path x x), cutoffLoop Λ b s q =
      compressMatrix (linkStates E s) (hb.loopOperator q.steps) := fun {x} q ↦ by
    ext z y
    have h1 : ∀ y : E → κ, placeLinks o V (Function.Embedding.refl E) (fun _ ↦ (), y) = y :=
      fun y ↦ funext fun e ↦ ProductVacuum.extend_apply (X := fun _ ↦ κ) (fun _ ↦ o)
        (Function.Embedding.refl E) y e
    have h2 := hb.loopOperator_stateEmb (η := Function.Embedding.refl E) q
      (pureBasis b V E (fun _ ↦ (), linkStates E s y))
    rw [stateEmb_pureBasis, h1] at h2
    have h3 : q.steps.map (Prod.map (Function.Embedding.refl E) id) = q.steps :=
      List.map_id'' (fun _ ↦ rfl) _
    rw [h3] at h2
    rw [compressMatrix_apply, h2, cutoffLoop_apply Λ b s (noMatter V D) (noMatterBasis V) q
      (fun _ ↦ ())]
    have h4 := embedL2_apply_map (placeLinks o V (Function.Embedding.refl E))
      (toL2 (pureBasis b V E) ((system Λ (noMatter V D)).wilsonLoop q
        (pureBasis b V E (fun _ ↦ (), linkStates E s y)))) (fun _ ↦ (), linkStates E s z)
    rw [h1] at h4
    exact h4.symm
  have h5 : reverseSteps (plaq p).2.steps = (plaq p).2.reverse.steps := by
    rw [reverseSteps, Lattice.Path.steps_reverse]
  change β p • cutoffLoop Λ b s (plaq p).2 + star (β p) • cutoffLoop Λ b s (plaq p).2.reverse = _
  rw [key, key]
  ext z y
  simp only [Matrix.add_apply, Matrix.smul_apply, compressMatrix_apply, smul_eq_mul,
    IsLinkBasis.magneticOperator, h5]
  rfl

omit [Fintype P] [Fintype V] [DecidableEq V] in
/-- **The magnetic term of a plaquette with four different links is a filling term** at every
cutoff, with the norm `2 B` for `|β_p| ≤ B`, `N = ν⁴`. -/
theorem IsLinkBasis.isFilling_cutoffInteraction [Finite V] [DecidableEq κ] [Nonempty n]
    [μ.IsMulLeftInvariant] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {p : P}
    (hp : (plaq p).2.linkList.Nodup) (h4 : (plaq p).2.links.card = 4) {B ν u : ℝ}
    (hβ : ‖β p‖ ≤ B) (hν : 1 ≤ ν) (hνN : ν ^ 4 = Fintype.card n) (hu : 0 ≤ u) {s : Finset κ}
    (ho : o ∈ s) :
    IsFilling 2 (.trivial fun _ : E ↦ (⟨o, ho⟩ : s)) (plaq p).2.links
      ((cutoffInteraction Λ b s plaq β).term p) (ν * √(1 + (1 + u) ^ 2)) u (2 * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hβ
  have hmem : ∀ e, e ∈ (plaq p).2.links → e ∈ (plaq p).2.steps.map Prod.fst := fun e he ↦
    (Lattice.Path.mem_links_iff _).1 he
  refine isFilling_two (isLocal_of_mem_supportedOperators
    ((cutoffInteraction Λ b s plaq β).mem p)) (fun x y hxy e he hy hx ↦ hxy ?_)
    (by positivity) hν hu fun J g hg ↦ ?_
  · rw [hb.cutoffInteraction_term]
    exact hb.magneticOperator_apply_eq_zero_of_vacuum hinv (β p) hp (hmem e he)
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  rw [hb.cutoffInteraction_term]
  set O := hb.magneticOperator (β p) (plaq p).2.steps with hO
  have h1 : ‖WithLp.toLp 2 (compressMatrix (linkStates E s) O *ᵥ g)‖ ≤
      ‖O (finiteL2 (linkStates E s) g)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [EuclideanSpace.norm_sq_eq, ← tsum_norm_sq]
    have h2 : ∀ x, ‖(compressMatrix (linkStates E s) O *ᵥ g) x‖ ^ 2 =
        ‖O (finiteL2 (linkStates E s) g) (linkStates E s x)‖ ^ 2 := fun x ↦ by
      rw [apply_finiteL2]
    change ∑ x, ‖(compressMatrix (linkStates E s) O *ᵥ g) x‖ ^ 2 ≤ _
    rw [Finset.sum_congr rfl fun x _ ↦ h2 x,
      ← Finset.sum_map Finset.univ (linkStates E s) fun k ↦
        ‖O (finiteL2 (linkStates E s) g) k‖ ^ 2]
    exact (summable_norm_sq _).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  refine h1.trans ?_
  rw [← norm_finiteL2 (linkStates E s) g]
  by_cases hJ : (plaq p).2.links ⊆ J
  · have h2 : ‖O‖ ≤ 2 * B * Fintype.card n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_star]
      have h3 := hb.norm_loopOperator_le (plaq p).2.steps
      have h5 := hb.norm_loopOperator_le (reverseSteps (plaq p).2.steps)
      calc _ ≤ B * Fintype.card n + B * Fintype.card n := by gcongr
        _ = _ := by ring
    rw [Finset.inter_eq_right.2 hJ, h4, hνN]
    exact (O.le_opNorm _).trans (by gcongr)
  · obtain ⟨e, he, heJ⟩ := Finset.not_subset.1 hJ
    have h2 := hb.norm_magneticOperator_of_vacuum_le hcomm (β p) hp (hmem e he)
      (x := finiteL2 (linkStates E s) g) fun y hy ↦ by
        by_contra hne
        obtain ⟨x, rfl⟩ : ∃ x, linkStates E s x = y := by
          by_contra! h
          exact hy (finiteL2_apply_of_notMem _ _ h)
        rw [finiteL2_apply] at hy
        refine heJ (hg x hy ▸ (mem_excited _).2 fun h ↦ hne ?_)
        exact congrArg Subtype.val h
    refine h2.trans ?_
    have h3 : 1 ≤ ν ^ (J ∩ (plaq p).2.links).card := one_le_pow₀ hν
    calc _ ≤ 2 * B * 1 * ‖finiteL2 (linkStates E s) g‖ := by rw [mul_one]; gcongr
      _ ≤ _ := by gcongr

/-! ### The gauge-invariant functions at a cutoff -/

variable (Λ b) in
/-- The functions on the configurations at a cutoff that are fixed by the gauge transformations. -/
def cutoffInvariants (s : Finset κ) : Submodule ℂ (Config (fun _ : E ↦ s) → ℂ) where
  carrier := {f | ∀ g : V → G, Matrix.piKronecker (cutoffGauge Λ b s g) *ᵥ f = f}
  add_mem' h1 h2 g := by rw [Matrix.mulVec_add, h1 g, h2 g]
  zero_mem' _ := Matrix.mulVec_zero _
  smul_mem' c f h g := by rw [Matrix.mulVec_smul, h g]

omit [Fintype V] [DecidableEq V] in
/-- **The excitations of a gauge-invariant function have at least four links**, on a lattice without
loops, double links and triangles. -/
theorem IsLinkBasis.four_le_card_of_mem_cutoffInvariants [Finite V] [DecidableEq ι] [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hΛ : Λ.IsTriangleFree) {s : Finset κ} (ho : o ∈ s) {F : Submodule ℂ (Space D)}
    (hs : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F)
    {f : Config (fun _ : E ↦ s) → ℂ} (hf : f ∈ cutoffInvariants b Λ s)
    {x : Config fun _ : E ↦ s} (hx : x ≠ fun _ ↦ ⟨o, ho⟩) (hfx : f x ≠ 0) :
    4 ≤ (excited (fun _ : E ↦ (⟨o, ho⟩ : s)) x).card := by
  classical
  cases nonempty_fintype V
  have hev0 : ∀ j, ev j = 0 ↔ j = o := fun j ↦
    ⟨fun h ↦ by_contra fun hj ↦ hc.not_ge (h ▸ hb.le_ev j hj), fun h ↦ h ▸ hb.ev_vacuum⟩
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hcas := hb.casimir_eq
  rw [← casimir_eq_casimir hT hT'] at hcas
  set m₀ := Basis.piTensorProduct (noMatterBasis V) fun _ ↦ ()
  set Ψ := (cutoffState E b s).lTensor (⨂[ℂ] _ : V, ℂ) (m₀ ⊗ₜ[ℂ] f) with hΨ
  have hphys : Ψ ∈ (system Λ (noMatter V D)).physical := by
    refine (GaugeSystem.mem_physical_iff _ _).2 fun g ↦ ?_
    rw [hΨ, system, GaugeSystem.gauge_lTensor_configEmb (fun _ ↦ gaugeLink D) (noMatter V D)
      (leftRight_eq_sum_cutoffGauge Λ hs hF) g, TensorProduct.map_tmul, map_noMatter_charge,
      Matrix.mulVecLin_apply, hf g]
  have hrepr : (productBasis (noMatterBasis V) fun _ : E ↦ b).repr Ψ
      (fun _ ↦ (), fun e ↦ (x e : κ)) ≠ 0 := by
    rw [hΨ, LinearMap.lTensor_tmul, productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      repr_configEmb (fun _ : E ↦ b) (fun _ ↦ Subtype.val_injective)]
    exact hfx
  rw [excited_eq_excitedLinks fun k ↦ hev0 k]
  refine hΛ.four_le_card (Lattice.isLeafless_iff_linkDegree_ne_one.2 fun v ↦
    linkDegree_excitedLinks_ne_one Λ (noMatter V D) (noMatterBasis V) hT' hcas
      (fun k hk ↦ (hev0 k).1 hk ▸ hb.vacuum) (Q := 0) rfl (fun i ↦
        gauss_noMatter_eq_zero_of_mem_physical Λ
          (exists_isOneParameter hD hU (T' i).property (hTh i)) hphys v) hrepr) ?_
  rw [← excited_eq_excitedLinks (o := (⟨o, ho⟩ : s)) fun k ↦ hev0 k]
  exact Finset.ne_empty_iff_nonempty.1 fun h ↦ hx ((excited_eq_empty_iff _).1 h)

/-- A gauge transformation of the lattice at a cutoff. -/
theorem IsLinkBasis.compressMatrix_gaugeL2 [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (s : Finset κ) (g : V → G) :
    compressMatrix (cutoffIndex V s) (gaugeL2 b Λ g) =
      Matrix.piKronecker (cutoffGauge Λ b s g) := by
  classical
  ext x y
  rw [compressMatrix_apply, ← toL2_basis_eq_ketL2 (b := pureBasis b V E), hb.gaugeL2_toL2,
    toL2_apply, repr_gauge_pureBasis, Matrix.piKronecker_apply]
  rfl

/-! ### The ground vector -/

variable [μ.IsMulLeftInvariant]

omit [Fintype V] [DecidableEq V] in
/-- **The dressing at a cutoff**: the plaquettes are a perturbation of the vacuum by filling terms,
with constants that do not depend on the cutoff. -/
theorem IsLinkBasis.isFillingPerturbation_cutoff [Finite V] [DecidableEq κ] [DecidableEq ι]
    [Nontrivial n] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hΛ : Λ.IsTriangleFree) (hp : ∀ p, (plaq p).2.linkList.Nodup)
    (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {Δ B : ℝ} (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B)
    (hstrong : 10 * d * Fintype.card n * B ≤ Δ) {s : Finset κ} (ho : o ∈ s)
    {F : Submodule ℂ (Space D)} (hs : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F) :
    ∃ θ Y Q : ℝ, IsFillingPerturbation (.trivial fun _ : E ↦ (⟨o, ho⟩ : s)) 2
      (cutoffEnergy s ev a) (fun p ↦ (plaq p).2.links) (cutoffInteraction Λ b s plaq β).term
      (cutoffInvariants b Λ s) Δ (2 * B) θ (3 / (5 * Fintype.card n)) Y Q
      (9 / 5 * Fintype.card n) 4 d 4 := by
  classical
  cases nonempty_fintype V
  have hN2 : 2 ≤ Fintype.card n := Fintype.one_lt_card
  have hN : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN2
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  have hev0 : ∀ j, ev j = 0 ↔ j = o := fun j ↦
    ⟨fun h ↦ by_contra fun hj ↦ hc.not_ge (h ▸ hb.le_ev j hj), fun h ↦ h ▸ hb.ev_vacuum⟩
  obtain ⟨ν, hν, hνN⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ ν ^ 4 = N :=
    ⟨N ^ ((4 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hN0.le (by norm_num)⟩
  have hν1 : 1 ≤ ν := by
    by_contra! h
    have := pow_lt_one₀ hν h (n := 4) (by norm_num)
    linarith
  obtain ⟨Y, Q, hQ, hQ3⟩ := exists_isFillingBounds_plaquette hN2 hν hνN
  have hdB : 10 * (d * N * B) ≤ Δ := by linarith
  refine ⟨_, Y, Q, ⟨⟨fun e ↦ ?_, fun e j hj ↦ ?_, hΔ, fun p ↦ (h4 p).le, by norm_num, hd, le_rfl,
    ?_⟩, hQ, by positivity, fun p ↦ hb.isFilling_cutoffInteraction hcomm
      (fun v hv ↦ eq_zero_of_invariant hU hcomm hv) (hp p) (h4 p) (hβ p) hν1 hνN (by positivity) ho,
    fun f _ ↦ ExchangeFactor.isCentralFun_trivial f, fun f hf g ↦ ?_,
    fun f hf x hx hfx ↦ hb.four_le_card_of_mem_cutoffInvariants hT hc hΛ ho hs hF hf hx hfx,
    ?_, ?_⟩⟩
  · change a e * ev o = 0
    rw [hb.ev_vacuum, mul_zero]
  · exact (ha e).trans (mul_le_mul_of_nonneg_left (hb.le_ev j fun h ↦ hj (Subtype.ext h))
      (pos_of_mul_pos_left (hΔ.trans_le (ha e)) hc.le).le)
  · simpa using hΔ.le
  · exact mulVec_clusterStep (fixesVacuum_cutoffGauge Λ hs hT (o := ⟨o, ho⟩)
      (fun k hk ↦ (hev0 k).1 hk ▸ hb.vacuum) hev0 g) ExchangeFactor.isPreservedBy_trivial
      (fun e j j' hjj ↦ congrArg (a e * ·) (ev_eq_of_cutoffGauge_ne_zero Λ hs hT hjj))
      (Commute.sum_right _ _ _ fun p _ ↦
        ((commute_cutoffGauge_cutoffLoop Λ hs hF g _).smul_right _).add_right
          ((commute_cutoffGauge_cutoffLoop Λ hs hF g _).smul_right _)) (hf g)
  · calc _ ≤ 2 * B * d * 3 := by gcongr
      _ = 10 * (d * N * B) * (3 / (5 * N)) := by field_simp; ring
      _ ≤ _ := by gcongr
  · nlinarith

/-- **The ground vector at a cutoff**: a unit eigenvector that is gauge invariant, with a gap that
does not depend on the cutoff. -/
theorem IsLinkBasis.exists_cutoff_groundVector_of_vacuumLinks [DecidableEq ι]
    [Nontrivial n] [μ.IsMulRightInvariant]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hΛ : Λ.IsTriangleFree) (hp : ∀ p, (plaq p).2.linkList.Nodup)
    (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {Δ B : ℝ} (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B)
    (hstrong : 10 * d * Fintype.card n * B ≤ Δ) {s : Finset κ} (ho : o ∈ s)
    {F : Submodule ℂ (Space D)} (hs : IsAdaptedBasis μ hD hU T F b ev s) (hF : IsCutoff F) :
    ∃ (E₀ : ℝ) (χ : Config (fun _ : E ↦ s) → ℂ), ‖WithLp.toLp 2 χ‖ = 1 ∧
      (Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
        (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ χ = (E₀ : ℂ) • χ ∧
      (∀ g : V → G, Matrix.piKronecker (cutoffGauge Λ b s g) *ᵥ χ = χ) ∧
      ∀ φ : Config (fun _ : E ↦ s) → ℂ, E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 +
          (Δ - 2 * B * d * (9 / 5 * Fintype.card n)) *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ ((Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
          (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ φ)).re := by
  classical
  have hev0 : ∀ j, ev j = 0 ↔ j = o := fun j ↦
    ⟨fun h ↦ by_contra fun hj ↦ hc.not_ge (h ▸ hb.le_ev j hj), fun h ↦ h ▸ hb.ev_vacuum⟩
  obtain ⟨θ, Y, Q, h⟩ := hb.isFillingPerturbation_cutoff hT hc hcomm hΛ hp h4 hd hΔ ha hB hβ
    hstrong ho hs hF
  obtain ⟨f, hf, E₁, hdress⟩ := h.exists_isDressing
  have hH := isHermitian_cutoffHamiltonian Λ s μ hD hU hb.haarInner_eq ev a plaq β
  obtain ⟨r, hn, heq, hgap⟩ := hdress.isDressedVacuum.exists_unit_groundVector hH
  rw [← cutoffHamiltonian_eq_of (Λ := Λ) (a := a) (plaq := plaq) (β := β) hb.casimir_eq s]
  refine ⟨E₁.re, _, hn, heq, fun g ↦ ?_, hgap⟩
  have hw := fixesVacuum_cutoffGauge Λ hs hT (o := ⟨o, ho⟩)
    (fun k hk ↦ (hev0 k).1 hk ▸ hb.vacuum) hev0 g
  rw [Matrix.mulVec_smul]
  congr 1
  have h1 := (commute_ofMatrix_piKronecker_creation hw ExchangeFactor.isPreservedBy_trivial
    (hf g)).exp_right
  have h2 := congrArg (fun A : L1 (Config fun _ : E ↦ s) →L[ℂ] L1 (Config fun _ : E ↦ s) ↦
    A (ket fun _ : E ↦ (⟨o, ho⟩ : s))) h1.eq
  simp only [mul_apply_eq_comp, ofMatrix_piKronecker_vacuum hw] at h2
  have h3 := congrArg WithLp.ofLp h2
  refine Eq.trans (funext fun x ↦ ?_) h3
  exact (ofMatrix_apply _ _ x).symm

omit [μ.IsMulLeftInvariant] in
/-- **The states of a link with `E² ≤ r`** are a gauge-invariant cutoff. -/
theorem IsLinkBasis.isAdaptedBasis_finite [DecidableEq ι] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (r : ℝ) :
    IsAdaptedBasis μ hD hU T (casimirCutoff T r) b ev (hb.finite r).toFinset ∧
      IsCutoff (casimirCutoff T r) := by
  refine ⟨⟨hb.haarInner_eq, hb.casimir_eq, ?_⟩, isCutoff_casimirCutoff hD hU hT r⟩
  rw [casimirCutoff_eq_cutoffSpan hb.casimir_eq]
  refine Submodule.ext fun f ↦ Iff.trans ?_ mem_cutoffSpan.symm
  rw [b.mem_span_image]
  exact ⟨fun h j hj ↦ (Set.Finite.mem_toFinset _).1 (h (Finsupp.mem_support_iff.2 hj)),
    fun h j hj ↦ (Set.Finite.mem_toFinset _).2 (h j (Finsupp.mem_support_iff.1 hj))⟩

/-- **The ground vector at strong coupling from the vacuum links of the plaquettes.** Let the
lattice have no loops, double links and triangles, let every plaquette have four different links,
and let a link belong to at most `d` plaquettes. Let `0 < Δ ≤ a_e c` and `|β_p| ≤ B`. If
`10 d N B ≤ Δ`, there is a normalized gauge-invariant vector `Ω` with `H Ω = E₀ Ω` and
`E₀ ‖y‖² + δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for all algebraic states `y`, with
`δ = Δ - (18/5) d N B ≥ (16/25) Δ`. The numbers do not
depend on the size of the lattice. -/
theorem IsLinkBasis.exists_groundVector_of_vacuumLinks [DecidableEq ι] [Nontrivial n]
    [μ.IsOpenPosMeasure] (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hc : 0 < c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hΛ : Λ.IsTriangleFree) (hp : ∀ p, (plaq p).2.linkList.Nodup)
    (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {Δ B : ℝ} (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B)
    (hstrong : 10 * d * Fintype.card n * B ≤ Δ) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧ (∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) ∧
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k) ∧
      ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 +
          (Δ - 18 / 5 * (d * Fintype.card n * B)) *
          (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
        energyForm (fun k ↦ ∑ e, a e * ev (k e))
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y) := by
  classical
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have ha0 : ∀ e, 0 < a e := fun e ↦ pos_of_mul_pos_left (hΔ.trans_le (ha e)) hc.le
  refine hb.exists_groundVector_of_gap hc ha0 fun E₀ Ω hΩ ↦ ?_
  -- the cutoffs of the electric energy exhaust the states of the links
  set s : ℕ → Finset κ := fun r ↦ (hb.finite r).toFinset with hs
  have hos : ∀ r, o ∈ s r := fun r ↦ by simp [hs, hb.ev_vacuum]
  have hcut : ∀ q, ∀ᶠ r in atTop, q ∈ Set.range (cutoffIndex V (E := E) (s r)) := fun q ↦ by
    obtain ⟨R, hR⟩ := (Set.finite_range fun e ↦ ev (q.2 e)).bddAbove
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with r hr
    refine ⟨fun e ↦ ⟨q.2 e, (Set.Finite.mem_toFinset _).2 ?_⟩,
      Prod.ext (Subsingleton.elim _ _) rfl⟩
    exact (hR ⟨e, rfl⟩).trans ((Nat.le_ceil R).trans (Nat.cast_le.2 hr))
  choose Es χ hχ hE hinv hgap using fun r : ℕ ↦
    hb.exists_cutoff_groundVector_of_vacuumLinks hT hc hcomm hΛ hp h4 hd hΔ ha hB hβ hstrong
      (hos r) (hb.isAdaptedBasis_finite hT r).1 (hb.isAdaptedBasis_finite hT r).2
  set δ := Δ - 2 * B * d * (9 / 5 * Fintype.card n) with hδdef
  have hδ : Δ - 18 / 5 * (d * Fintype.card n * B) = δ := by
    rw [hδdef]
    ring
  have hδ0 : 0 < δ := by linarith
  rw [hδ]
  refine ⟨mem_gaugeFixedL2.2 fun g ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hΩ.tendsto_dotProduct_compressMatrix (l := atTop)
      (fun r ↦ cutoffIndex V (E := E) (s r)) hcut hχ hE hδ0 hgap (gaugeL2 b Λ g)
    have h2 : ∀ r, star (χ r) ⬝ᵥ (compressMatrix (cutoffIndex V (s r)) (gaugeL2 b Λ g) *ᵥ χ r) =
        1 := fun r ↦ by
      rw [hb.compressMatrix_gaugeL2, hinv r g, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hχ]
      simp
    simp only [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℂ) hΩ.norm_eq_one
      ((hb.norm_gaugeL2 g Ω).trans hΩ.norm_eq_one)).1 h3).symm
  · have h1 := eventually_gap_of_truncation (b := pureBasis b V E)
      (H := pureHamiltonian T Λ a plaq β) (l := atTop) (fun r ↦ cutoffIndex V (E := E) (s r))
      hcut (χ := χ) (E := Es) (δ := δ) hgap
    exact hΩ.gap_of_eventually (fun r ↦ (norm_finiteL2 _ _).trans (hχ r))
      (fun r ↦ hΩ.le_truncated_energy _ (hχ r) (hE r)) hδ0 h1 x

end YangMills

end LGT

end
