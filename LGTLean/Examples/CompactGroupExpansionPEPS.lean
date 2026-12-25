/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupExpansionAreaLaw
import LGTLean.Models.YangMills.DegreeBasis
import LGTLean.Models.YangMills.DressingHeights
import LGTLean.Reduction.ProductVacuum.TruncationSymmetry
import LGTLean.States.PEPS.ExpansionNetwork

/-!
# Tensor networks at strong coupling for a compact gauge group in any dimension

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)` be the Hamiltonian of the pure theory of a
compact group of `N × N` matrices, without a cutoff, on a finite lattice with `K` links. Let every
plaquette have four different links, let a link belong to at most `d ≥ 1` plaquettes, let
`Δ ≤ a_e c` for the gap `c` of the electric energy of a link, and `|β_p| ≤ B`. If

`400 e d (3 d + 1) N B λ ≤ Δ`, `e = exp 1`, `λ > 1`,

then for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of the ground vector is a multiple of
the state of a network with tensors on the vertices and the links of the lattice
(`LGT.PEPS.gpeps`), of bond dimension at most `1 + 2 (K/ε)^w`, `w = log b / log λ`
(`LGT.YangMills.IsLinkBasis.exists_groundVector_network`). Here `b = 4 e d (Z/z)⁴`, with
`Σ_k z^{f k} ≤ Z` for a height `f` of the states of a link that a link variable raises by at most
one. **There is no assumption on the geometry of the lattice**, in particular none on the dimension
of space, and the accuracy is arbitrary.

* `LGT.YangMills.exists_groundVector_network_specialUnitary` — `SU(N)` with the Kogut–Susskind
  couplings; the condition is `400 e d (3 d + 1) N λ ≤ g⁴ C_F`, and `b = 64 e⁵ d (N² + 1)⁴`, from
  the degree of the functions of a link in the matrix elements
  (`LGTLean/Models/YangMills/DegreeBasis.lean`).
* `LGT.YangMills.exists_groundVector_network_hypercubic` — the open and the periodic hypercubic
  lattice of dimension `D ≥ 2`.
* `LGT.YangMills.exists_groundVector_network_su2` — `SU(2)` in three dimensions: for
  `g⁴ ≥ 1.3 · 10⁶` the bond dimension is at most `1 + 2 (3 L³/ε)⁸`.

**Scope.** The theorem is about strong coupling at a fixed lattice spacing, and the condition is
sufficient, not sharp. The planar theorem
`LGT.YangMills.exists_hasInvariantPEPS_specialUnitary` has the weaker condition `20 N ≤ g⁴ C_F`, in
two dimensions, with an accuracy `3/(2 L)`.

*Proof.* The argument is that of `docs/conjectures/peps_from_expansion.md`. Between finitely many
states of the links the ground vector is a dressed vacuum, a sum over sets of polymers. The sets
whose connected parts have order at most `M` give a vector with a small relative error
(`LGTLean/Reduction/ProductVacuum/PolymerExpansion.lean`), which is gauge invariant
(`LGTLean/Reduction/ProductVacuum/TruncationSymmetry.lean`) and the state of a network whose bond
dimension does not depend on the cutoff (`LGTLean/States/PEPS/ExpansionNetwork.lean`). For a large
cutoff the ground vector at the cutoff is near `Ω`, by the gap.

For Gibbs operators of local spin Hamiltonians, truncated cluster expansions as tensor networks are
in arXiv:1406.2973, `Intro_v4.tex`, lines 464–568.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.FluxTail
  LGT.LocalCutoff LGT.StrongCoupling
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions PEPS

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {f : κ → ℕ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {μ : Measure G} [IsProbabilityMeasure μ]

/-! ### Gauge invariance of vectors on finitely many states -/

omit [DecidableEq ι] [DecidableEq V] [DecidableEq E] in
/-- An isometry that fixes a vector after the compression to finitely many components fixes it. -/
theorem eq_of_compressMatrix_mulVec_eq {A B : Type*} [Fintype A] {j : A ↪ B}
    {U : ℓ²(B, ℂ) →L[ℂ] ℓ²(B, ℂ)} (hU : ∀ x, ‖U x‖ ≤ ‖x‖) {φ : A → ℂ}
    (h : compressMatrix j U *ᵥ φ = φ) : U (finiteL2 j φ) = finiteL2 j φ := by
  have h1 : ⟪finiteL2 j φ, U (finiteL2 j φ)⟫_ℂ = ⟪finiteL2 j φ, finiteL2 j φ⟫_ℂ := by
    rw [inner_finiteL2_left, inner_finiteL2_left]
    congr 1
    funext x
    rw [apply_finiteL2, h, finiteL2_apply]
  have h2 : ‖U (finiteL2 j φ) - finiteL2 j φ‖ ^ 2 ≤ 0 := by
    have h3 := norm_sub_sq (𝕜 := ℂ) (U (finiteL2 j φ)) (finiteL2 j φ)
    have h4 : RCLike.re ⟪U (finiteL2 j φ), finiteL2 j φ⟫_ℂ = ‖finiteL2 j φ‖ ^ 2 := by
      rw [← inner_conj_symm, h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hU (finiteL2 j φ)) 2
    rw [h4] at h3
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h2 (sq_nonneg _))))

/-! ### The ground vector and its truncation at a cutoff -/

/-- The bound of the number of links in a common plaquette with a given link. -/
theorem card_neighbours_le (h4 : ∀ p, (plaq p).2.links.card = 4) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) (e : E)
    [DecidablePred fun e' ↦ ∃ p, e ∈ (plaq p).2.links ∧ e' ∈ (plaq p).2.links] :
    (Finset.univ.filter fun e' ↦ ∃ p, e ∈ (plaq p).2.links ∧ e' ∈ (plaq p).2.links).card ≤
      3 * d + 1 := by
  classical
  calc _ ≤ (insert e ((Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).biUnion
        fun p ↦ (plaq p).2.links.erase e)).card := Finset.card_le_card fun e' he' ↦ by
          obtain ⟨p, h1, h2⟩ := (Finset.mem_filter.1 he').2
          by_cases h3 : e' = e
          · exact h3 ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
              ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩, Finset.mem_erase.2 ⟨h3, h2⟩⟩)
    _ ≤ (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card * 3 + 1 := by
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_biUnion_le_card_mul _ _ _ fun p hp ↦ ?_) 1)
        rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hp).2, h4 p]
    _ ≤ d * 3 + 1 := by gcongr; exact hd e
    _ = 3 * d + 1 := by ring

open Classical in
/-- **The ground vector at a cutoff is near the state of a tensor network**, with a bond dimension
that does not depend on the cutoff. -/
theorem IsLinkBasis.exists_cutoff_network [DecidableEq κ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (hb : IsLinkBasis μ hD hU T b ev o c)
    (h : IsUnitaryLink b f (linkU D) (linkUrev D)) (hfo : f o = 0) (hT : IsColourBasis T)
    (hc : 0 < c) (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4)
    {ρ lam : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hlam : 1 ≤ lam) {Δ v : ℝ} {d : ℕ} (hd1 : 1 ≤ d)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v 4 d)
    (hq : lam * ρ * (3 * d + 1 : ℕ) * Real.exp (1 / 2) ≤ 1 / 3) {z Z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hZ : ∀ t : Finset κ, ∑ k ∈ t, z ^ f k ≤ Z) (r : ℝ) (M : ℕ) :
    let s := (hb.finite (max r 0)).toFinset
    ∃ (E₀ : ℝ) (χ φ : Config (fun _ : E ↦ s) → ℂ) (𝓛 : Finset (ClusterLabel E s))
      (B : (e : E) → s → Matrix (ClusterBond 𝓛 e) (ClusterBond 𝓛 e) ℂ) (w : ℂ),
      ‖WithLp.toLp 2 χ‖ = 1 ∧
      (Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
        (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ χ = (E₀ : ℂ) • χ ∧
      (∀ φ : Config (fun _ : E ↦ s) → ℂ, E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 + linkGap Δ v 4 d *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ ((Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
          (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ φ)).re) ∧
      (∀ x, φ x = w * gpeps Λ (ClusterBond 𝓛) (P := fun _ ↦ Unit) (clusterVertex Λ 𝓛) B
        (fun _ ↦ ()) x) ∧
      (∀ e, (Fintype.card (ClusterBond 𝓛 e) : ℝ) ≤
        1 + 2 * (4 * Real.exp 1 * d * (Z / z) ^ 4) ^ M) ∧
      (∀ g : V → G, Matrix.piKronecker (cutoffGauge Λ b s g) *ᵥ φ = φ) ∧
      (∀ x, φ x ≠ 0 → ∀ e, f (x e) ≤ 4 * M) ∧
      ‖WithLp.toLp 2 (φ - χ)‖ ≤
        Real.exp (Fintype.card E * ((Real.exp (1 / 8) - 1) / lam ^ (M + 1))) - 1 := by
  intro s
  have hev0 : ∀ j, ev j = 0 ↔ j = o := fun j ↦
    ⟨fun h ↦ by_contra fun hj ↦ hc.not_ge (h ▸ hb.le_ev j hj), fun h ↦ h ▸ hb.ev_vacuum⟩
  have ho : o ∈ s := (Set.Finite.mem_toFinset _).2 (by
    rw [Set.mem_ofPred_eq, hb.ev_vacuum]
    exact le_max_right _ _)
  obtain ⟨hcut, hF⟩ := hb.isAdaptedBasis_finite hT (max r 0)
  have hw := (hb.isWeakPerturbationL2 hs hc s ho).isWeakPerturbationIn
  set Φ := cutoffInteraction Λ b s plaq fun p ↦ (ρ : ℂ)⁻¹ * β p with hΦ
  set oE : Config fun _ : E ↦ s := fun _ ↦ ⟨o, ho⟩ with hoE
  set c₁ : P → ℂ := fun _ ↦ 1 with hc₁
  have hc₁1 : ‖c₁‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp [hc₁]
  have hcρ : (ρ : ℂ) • c₁ = fun _ : P ↦ (ρ : ℂ) := funext fun _ ↦ by simp [hc₁]
  have hcρ1 : ‖fun _ : P ↦ (ρ : ℂ)‖ < 1 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ ?_) hρ
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  -- The ground vector.
  have hDv := ((hw.isClusterSolution_dressing hcρ1).isDressing
    (hw.withCouplings hcρ1.le)).isDressedVacuum
  rw [← cutoffHamiltonian_eq_of (Λ := Λ) (a := a) (plaq := plaq) (β := β) hb.casimir_eq s,
    cutoffHamiltonian, ← coupled_cutoffInteraction (β := β) s hρ0.ne']
  obtain ⟨u, hr1, hr2, hr3⟩ := hDv.exists_unit_groundVector (by
    rw [coupled_cutoffInteraction s hρ0.ne']
    exact isHermitian_cutoffHamiltonian Λ s μ hD hU hb.haarInner_eq ev a plaq β)
  -- The network.
  obtain ⟨𝓛, K, hK, hcard, hheight⟩ :=
    exists_gpeps_eq_truncatedVacuum (o := (⟨o, ho⟩ : s)) Λ hw hc₁1
    hρ0.le hρ hd1 (fun p ↦ (isConnectedFamily_links (plaq p).2 (by
      rw [← Finset.card_pos, h4 p]
      norm_num)).1) (f := fun k : s ↦ f k) (r := 4) hfo
    (fun j x hx ↦ hb.sum_height_le_of_dressingCoeff_ne_zero h hfo hp h4 hw hc₁1 hx) hz hz1
    (Z := Z) (by
      have h5 := hZ s
      rwa [← Finset.sum_coe_sort] at h5) M
  set Ω₀ := WithLp.ofLp (NormedSpace.exp (creation (.trivial oE)
    (dressing oE (cutoffEnergy s ev a) Φ fun _ : P ↦ (ρ : ℂ))) (ket oE)) with hΩ₀
  refine ⟨_, u • Ω₀, u • truncatedVacuum (fun p ↦ (plaq p).2.links) (.trivial oE)
    (cutoffEnergy s ev a) Φ.term c₁ ρ M, 𝓛,
    clusterLink ⟨o, ho⟩ 𝓛 K, u, hr1, hr2, hr3, fun x ↦ ?_,
    fun e ↦ (hcard e).trans (le_of_eq ?_), fun g ↦ ?_,
    fun x hx ↦ hheight x fun h0 ↦ hx (by rw [Pi.smul_apply, h0, smul_zero]), ?_⟩
  · rw [hK, Pi.smul_apply, smul_eq_mul]
  · push_cast
    rw [div_pow]
    ring
  · rw [Matrix.mulVec_smul]
    congr 1
    refine hw.mulVec_truncatedVacuum (fixesVacuum_cutoffGauge Λ hcut hT
      (fun k hk ↦ (hev0 k).1 hk ▸ hb.vacuum) hev0 g) (fun e k k' hk ↦ ?_) (fun p ↦ ?_)
      hc₁1 hρ0.le hρ
    · rw [cutoffEnergy, cutoffEnergy, ev_eq_of_cutoffGauge_ne_zero Λ hcut hT hk]
    · exact ((commute_cutoffGauge_cutoffLoop Λ hcut hF g _).smul_right _).add_right
        ((commute_cutoffGauge_cutoffLoop Λ hcut hF g _).smul_right _)
  · have h5 := norm_truncatedVacuum_sub_le (M := M) hw (isCentralCharge_trivial _) hc₁1
      (Nat.le_add_left 1 (3 * d))
      (fun e ↦ by convert card_neighbours_le h4 hs.card_le e) hρ0.le hlam hq
    rw [hcρ] at h5
    change ‖WithLp.toLp 2 (_ - Ω₀)‖ ≤ _ * ‖WithLp.toLp 2 Ω₀‖ at h5
    rw [← smul_sub, WithLp.toLp_smul, norm_smul]
    have h6 : ‖u‖ * ‖WithLp.toLp 2 Ω₀‖ = 1 := by
      rwa [WithLp.toLp_smul, norm_smul] at hr1
    have h7 : (1 : ℝ) / (2 * (4 : ℕ)) = 1 / 8 := by norm_num
    rw [h7] at h5
    refine (mul_le_mul_of_nonneg_left h5 (norm_nonneg u)).trans (le_of_eq ?_)
    rw [mul_left_comm, h6, mul_one]

/-! ### The theorem -/

/-- **`Ω` is within `ε` of a gauge-invariant tensor network of bond dimension at most `χ`**: there
is a vector `φ` on finitely many states `s` of the links, within `ε` of `Ω` and fixed by the gauge
transformations at the vertices, that is a multiple of the state of tensors on the vertices and the
links of the lattice (`LGT.PEPS.gpeps`), with at most `χ` labels at every link. -/
def HasGaugeNetwork (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (χ ε : ℝ)
    (Ω : ConfigL2 E κ) : Prop :=
  ∃ (s : Finset κ) (φ : Config (fun _ : E ↦ s) → ℂ) (𝓛 : Finset (ClusterLabel E s))
    (A : (v : V) → TNLean.Network.DependentBondNetwork.LocalConfig Λ.src Λ.dst (ClusterBond 𝓛) v →
      Unit → ℂ)
    (B : (e : E) → s → Matrix (ClusterBond 𝓛 e) (ClusterBond 𝓛 e) ℂ) (w : ℂ),
    (∀ x, φ x = w * gpeps Λ (ClusterBond 𝓛) A B (fun _ ↦ ()) x) ∧
    (∀ e, (Fintype.card (ClusterBond 𝓛 e) : ℝ) ≤ χ) ∧
    (∀ v g, vertexGaugeL2 b Λ v g (finiteL2 (linkStates E s) φ) = finiteL2 (linkStates E s) φ) ∧
    ‖finiteL2 (linkStates E s) φ - Ω‖ ≤ ε

/-- **A gauge-invariant tensor network on states of height at most `H`**: as
`LGT.YangMills.HasGaugeNetwork`, with a vector that vanishes unless all links have a height `f` at
most `H`. -/
def HasHeightNetwork (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) (f : κ → ℕ) (H : ℕ)
    (χ ε : ℝ) (Ω : ConfigL2 E κ) : Prop :=
  ∃ (s : Finset κ) (φ : Config (fun _ : E ↦ s) → ℂ) (𝓛 : Finset (ClusterLabel E s))
    (A : (v : V) → TNLean.Network.DependentBondNetwork.LocalConfig Λ.src Λ.dst (ClusterBond 𝓛) v →
      Unit → ℂ)
    (B : (e : E) → s → Matrix (ClusterBond 𝓛 e) (ClusterBond 𝓛 e) ℂ) (w : ℂ),
    (∀ x, φ x = w * gpeps Λ (ClusterBond 𝓛) A B (fun _ ↦ ()) x) ∧
    (∀ e, (Fintype.card (ClusterBond 𝓛 e) : ℝ) ≤ χ) ∧
    (∀ v g, vertexGaugeL2 b Λ v g (finiteL2 (linkStates E s) φ) = finiteL2 (linkStates E s) φ) ∧
    (∀ x, φ x ≠ 0 → ∀ e, f (x e) ≤ H) ∧ ‖finiteL2 (linkStates E s) φ - Ω‖ ≤ ε

/-- The error of the truncation at the order for which `K / ε ≤ lam ^ (M + 1)`. -/
theorem exp_error_le {K ε L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L)
    (h : K / ε ≤ L) : Real.exp (K * ((Real.exp (1 / 8) - 1) / L)) - 1 ≤ ε / 2 := by
  have h1 : ∀ x : ℝ, x < 1 → Real.exp x ≤ 1 / (1 - x) := fun x hx ↦ by
    have h2 := Real.add_one_le_exp (-x)
    rw [le_div_iff₀ (by linarith)]
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := by
          gcongr
          linarith
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (1 / 8) - 1 ≤ 1 / 7 := by
    have := h1 (1 / 8) (by norm_num)
    norm_num at this ⊢
    linarith
  have h3 : K / L ≤ ε := by
    rw [div_le_iff₀ hε] at h
    rw [div_le_iff₀ hL]
    linarith
  have h4 : K * ((Real.exp (1 / 8) - 1) / L) ≤ ε / 7 := by
    calc K * ((Real.exp (1 / 8) - 1) / L) = K / L * (Real.exp (1 / 8) - 1) := by ring
      _ ≤ ε * (1 / 7) := mul_le_mul h3 h2 (sub_nonneg.2 (Real.one_le_exp (by norm_num))) hε.le
      _ = ε / 7 := by ring
  have h5 := (Real.exp_le_exp.2 h4).trans (h1 (ε / 7) (by linarith))
  have h6 : 1 / (1 - ε / 7) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The bond dimension at that order. -/
theorem pow_order_le {K ε lam B : ℝ} (hKε : 1 ≤ K / ε) (hlam : 1 < lam) (hB : 1 ≤ B) :
    B ^ (⌈Real.log (K / ε) / Real.log lam⌉₊ - 1) ≤ (K / ε) ^ (Real.log B / Real.log lam) := by
  have h0 : 0 < K / ε := zero_lt_one.trans_le hKε
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have hx : 0 ≤ Real.log (K / ε) / Real.log lam := div_nonneg (Real.log_nonneg hKε) hl.le
  have h1 : ((⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 : ℕ) : ℝ) ≤
      Real.log (K / ε) / Real.log lam := by
    have h2 := Nat.ceil_lt_add_one hx
    obtain h3 | h3 := Nat.eq_zero_or_pos ⌈Real.log (K / ε) / Real.log lam⌉₊
    · rw [h3]
      simpa using hx
    · rw [Nat.cast_sub h3]
      push_cast
      linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans_le hB),
    Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.2 ?_
  calc _ ≤ Real.log B * (Real.log (K / ε) / Real.log lam) :=
        mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hB)
    _ = _ := by ring

/-- That order is large enough. -/
theorem le_pow_order {K ε lam : ℝ} (h0 : 0 < K / ε) (hlam : 1 < lam) :
    K / ε ≤ lam ^ (⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 + 1) := by
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have h1 : Real.log (K / ε) / Real.log lam ≤
      ((⌈Real.log (K / ε) / Real.log lam⌉₊ - 1 + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  rw [div_le_iff₀ hl, ← Real.log_pow] at h1
  exact (Real.log_le_log_iff h0 (by positivity)).1 h1

/-- A unit vector near `Ω` up to a phase. -/
theorem exists_phase_norm_sub_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {Ω χ : 𝓗} (hΩ : ‖Ω‖ = 1) (hχ : ‖χ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (h : 1 - ε ^ 2 / 8 ≤ ‖⟪Ω, χ⟫_ℂ‖ ^ 2) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u • χ - Ω‖ ≤ ε / 2 := by
  set t := ⟪Ω, χ⟫_ℂ with ht
  obtain ⟨u, hu, hut⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * t = ‖t‖ := by
    by_cases h0 : t = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · have h1 : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨star t / ‖t‖, ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, div_eq_iff h1]
        have := Complex.conj_mul' t
        rw [← sq]
        exact this
  refine ⟨u, hu, ?_⟩
  have h1 : ‖t‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) Ω χ
    rwa [hΩ, hχ, mul_one] at this
  have h2 : ‖u • χ - Ω‖ ^ 2 = 2 - 2 * ‖t‖ := by
    rw [@norm_sub_sq ℂ, norm_smul, hu, hχ, hΩ, inner_re_symm, inner_smul_right, ← ht, hut]
    norm_num
    ring
  have h3 : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  refine abs_le_of_sq_le_sq' (a := ‖u • χ - Ω‖) ?_ (by positivity) |>.2
  rw [h2]
  nlinarith

/-- **The conclusions of the theorem on tensor networks at strong coupling**, for the Hamiltonian
`H = Σ_e a_e E_e² + Σ_p (β_p tr W_p + β̄_p tr W_p†)`, a normalized vector `Ω`, a number `E₀`, an
energy `Δ` and a bound `χ ε` of the bond dimension for the accuracy `ε`. -/
structure IsLinkBasis.IsNetworkGroundVector (hb : IsLinkBasis μ hD hU T b ev o c)
    (Λ : Lattice V E) (a : E → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (Δ : ℝ) (χ : ℝ → ℝ)
    (Ω : ConfigL2 E κ) (E₀ : ℝ) : Prop where
  /-- `Ω` is normalized. -/
  norm_eq_one : ‖Ω‖ = 1
  /-- `Ω` is gauge invariant. -/
  gauge_invariant : ∀ v g, vertexGaugeL2 b Λ v g Ω = Ω
  /-- `H Ω = E₀ Ω`. -/
  eigen : ∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
    (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω k = E₀ * Ω k
  /-- `E₀` is the lowest energy on all states, with or without static charges, with the gap
  `(4/5) Δ` above it. -/
  gap : ∀ y, E₀ * ‖toL2 (configBasis b V E) y‖ ^ 2 + 4 / 5 * Δ *
      (‖toL2 (configBasis b V E) y‖ ^ 2 - ‖⟪Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2) ≤
    energyForm (fun k ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (toL2 (configBasis b V E) y)
  /-- For every accuracy there is a gauge-invariant tensor network near `Ω`. -/
  network : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → HasGaugeNetwork b Λ (χ ε) ε Ω

omit [DecidableEq ι] in
open Classical in
/-- **Tensor networks at strong coupling for a compact gauge group on any finite lattice, to any
accuracy and without a cutoff.** Let every plaquette have four different links, let a link belong to
at most `d ≥ 1` plaquettes, let `0 < Δ ≤ a_e c` and `|β_p| ≤ B`. Let `f` be a height of the states
of a link that a link variable raises by at most one, `f = 0` for the constant function, with
`Σ_k z^{f k} ≤ Z` for a number `0 < z ≤ 1`. Let `lam > 1` and

`400 e d (3 d + 1) N B lam ≤ Δ`, `e = exp 1`.

Then there are a normalized gauge-invariant ground vector `Ω`, with the energy `E₀` and the gap
`(4/5) Δ` on all states, such that for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of `Ω`
is a multiple of the state of a network with tensors on the vertices and the links of the lattice,
of bond dimension at most

`1 + 2 (K/ε)^w`, `w = log (4 e d (Z/z)⁴) / log lam`, `K` the number of the links.

The network lives on the states of height at most `4 (⌈log (K/ε) / log lam⌉ - 1)`. The exponent does
not depend on the lattice other than through `d`, and it is small for large `lam`,
that is for strong coupling. The condition is one of strong coupling at a fixed lattice spacing. -/
theorem IsLinkBasis.exists_groundVector_heightNetwork [DecidableEq ι] [Nonempty n]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hb : IsLinkBasis μ hD hU T b ev o c)
    (h : IsUnitaryLink b f (linkU D) (linkUrev D)) (hfo : f o = 0) (hT : IsColourBasis T)
    (hc : 0 < c) (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {Δ B : ℝ} (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B) {z Z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hZ : ∀ t : Finset κ, ∑ k ∈ t, z ^ f k ≤ Z) {lam : ℝ} (hlam : 1 < lam)
    (hstrong : 400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * B * lam ≤ Δ) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsNetworkGroundVector Λ a plaq β Δ
      (fun ε ↦ 1 + 2 * (Fintype.card E / ε) ^
        (Real.log (4 * Real.exp 1 * d * (Z / z) ^ 4) / Real.log lam)) Ω E₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → HasHeightNetwork b Λ f
        (4 * (⌈Real.log (Fintype.card E / ε) / Real.log lam⌉₊ - 1))
        (1 + 2 * (Fintype.card E / ε) ^
          (Real.log (4 * Real.exp 1 * d * (Z / z) ^ 4) / Real.log lam)) ε Ω := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos (α := n)
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hexp : Real.exp (1 / 2) ≤ 5 / 3 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    refine abs_le_of_sq_le_sq' (?_ : Real.exp (1 / 2) ^ 2 ≤ (5 / 3) ^ 2) (by norm_num) |>.2
    rw [h1]
    norm_num
    linarith
  -- The ratio of the couplings to those of the convergence condition.
  set ρ : ℝ := 1 / (5 * lam * (3 * d + 1)) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : ρ < 1 := by
    rw [hρdef, div_lt_one (by positivity)]
    nlinarith
  have hq : lam * ρ * (3 * d + 1 : ℕ) * Real.exp (1 / 2) ≤ 1 / 3 := by
    have h1 : lam * ρ * (3 * d + 1 : ℕ) = 1 / 5 := by
      rw [hρdef]
      push_cast
      field_simp
    rw [h1]
    linarith
  have hρB : ∀ p, ‖(ρ : ℂ)⁻¹ * β p‖ ≤ B / ρ := fun p ↦ by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hβ p) hρ0.le
  have hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ
      (2 * N * (B / ρ)) 4 d :=
    { pos := hΔ
      le_link := ha
      nonneg := by positivity
      plaquette_le := fun p ↦ by
        calc 2 * ‖(ρ : ℂ)⁻¹ * β p‖ * N ≤ 2 * (B / ρ) * N := by gcongr; exact hρB p
          _ = _ := by ring
      one_le := by norm_num
      length_le := fun p ↦ by
        have h2 := List.toFinset_card_of_nodup (hp p)
        rw [← Lattice.Path.links_eq_toFinset_linkList, h4 p, Lattice.Path.linkList,
          List.length_map, Lattice.Path.length_steps] at h2
        exact h2.ge
      card_le := hd
      weak := by
        have h1 : √2 ^ 4 = (4 : ℝ) := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt zero_le_two]
          norm_num
        rw [h1]
        refine le_trans (le_of_eq ?_) hstrong
        rw [hρdef]
        push_cast
        field_simp
        ring }
  have ha' : ∀ e, 0 < a e := fun e ↦ pos_of_mul_pos_left (hΔ.trans_le (ha e)) hc.le
  obtain ⟨E₀, Ω, hΩ⟩ := hb.exists_isGroundVector (V := V) (E := E) (Λ := Λ) (a := a) (plaq := plaq)
    (β := β) hc.le ha'
  obtain ⟨I, hI⟩ := exists_isometry_configBasis (V := V) (E := E) b
  obtain ⟨h1, h2, h3, h5⟩ := hb.groundVector_of_gap hΩ (hb.gaugeL2_groundVector hT hc hρ0 hρ hs hΩ)
    (hb.gap_groundVector hc hρ0 hρ hs hΩ) hI
  have hgap : 4 / 5 * Δ ≤ linkGap Δ (2 * N * (B / ρ)) 4 d := by
    refine le_trans (le_of_eq ?_) hs.le_linkGap
    norm_num
    ring
  suffices hnetwork : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → HasHeightNetwork b Λ f
      (4 * (⌈Real.log (Fintype.card E / ε) / Real.log lam⌉₊ - 1))
      (1 + 2 * (Fintype.card E / ε) ^
        (Real.log (4 * Real.exp 1 * d * (Z / z) ^ 4) / Real.log lam)) ε (I Ω) by
    refine ⟨I Ω, E₀, ⟨h1, h2, h3, fun y ↦ le_trans ?_ (h5 y), fun ε hε hε1 ↦ ?_⟩, hnetwork⟩
    · have h6 : 0 ≤ ‖toL2 (configBasis b V E) y‖ ^ 2 -
          ‖⟪I Ω, toL2 (configBasis b V E) y⟫_ℂ‖ ^ 2 := by
        have h7 := norm_inner_le_norm (𝕜 := ℂ) (I Ω) (toL2 (configBasis b V E) y)
        rw [h1, one_mul] at h7
        exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h7 2)
      gcongr
    · obtain ⟨s, φ, 𝓛, A, W, w, h6, h7, h8, -, h9⟩ := hnetwork ε hε hε1
      exact ⟨s, φ, 𝓛, A, W, w, h6, h7, h8, h9⟩
  intro ε hε hε1
  -- The cutoffs of the electric energy.
  set M : ℕ := ⌈Real.log (Fintype.card E / ε) / Real.log lam⌉₊ - 1 with hM
  choose Es χ φ 𝓛 W w hχ hE hgapχ hnet hcard hinv hheight herr using fun r : ℕ ↦
    hb.exists_cutoff_network h hfo hT hc hp h4 hρ0 hρ hlam.le hd1 hs hq hz hz1 hZ r M
  set s : ℕ → Finset κ := fun r ↦ (hb.finite (max (r : ℝ) 0)).toFinset with hsdef
  have hrange : ∀ q, ∀ᶠ r : ℕ in atTop, q ∈ Set.range (cutoffIndex V (E := E) (s r)) := fun q ↦ by
    obtain ⟨R, hR⟩ := (Set.finite_range fun e ↦ ev (q.2 e)).bddAbove
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with r hr
    refine ⟨fun e ↦ ⟨q.2 e, (Set.Finite.mem_toFinset _).2 ?_⟩, ?_⟩
    · exact (hR ⟨e, rfl⟩).trans
        ((Nat.le_ceil R).trans ((Nat.cast_le.2 hr).trans (le_max_left _ _)))
    · exact Prod.ext (Subsingleton.elim _ _) rfl
  have hδ : 0 < linkGap Δ (2 * N * (B / ρ)) 4 d := lt_of_lt_of_le (by positivity) hgap
  have hev := eventually_gap_of_truncation (b := pureBasis b V E)
    (H := pureHamiltonian T Λ a plaq β) (l := atTop) (fun r : ℕ ↦ cutoffIndex V (s r))
    hrange (χ := χ) (E := Es) (δ := linkGap Δ (2 * N * (B / ρ)) 4 d) hgapχ
  have hlim := hΩ.tendsto_norm_inner
    (fun r ↦ (norm_finiteL2 (cutoffIndex V (s r)) (χ r)).trans (hχ r))
    (fun r ↦ hΩ.le_truncated_energy _ (hχ r) (hE r)) hδ hev
  obtain ⟨r, hr⟩ := (hlim.eventually_const_lt
    (show 1 - ε ^ 2 / 8 < 1 by have := pow_pos hε 2; linarith)).exists
  obtain ⟨u, hu, huχ⟩ := exists_phase_norm_sub_le hΩ.norm_eq_one
    ((norm_finiteL2 (cutoffIndex V (s r)) (χ r)).trans (hχ r)) hε hr.le
  -- The vectors on the configurations of the links.
  have hket : ∀ q, I (ketL2 q) = ketL2 q.2 := fun q ↦ by
    have h2 : pureBasis b V E q = configBasis b V E q.2 := by
      rw [configBasis_apply]
      congr 1
    rw [← toL2_basis_eq_ketL2 (b := pureBasis b V E), hI, h2, toL2_basis_eq_ketL2]
  have hfin : ∀ ψ : Config (fun _ : E ↦ s r) → ℂ, I (finiteL2 (cutoffIndex V (s r)) ψ) =
      finiteL2 (linkStates E (s r)) ψ := fun ψ ↦ by
    simp only [finiteL2, map_sum, map_smul, hket]
    rfl
  refine ⟨s r, u • φ r, 𝓛 r, clusterVertex Λ (𝓛 r), W r, u * w r, fun x ↦ ?_, fun e ↦ ?_,
    fun v g ↦ ?_, fun x hx ↦ hheight r x fun h0 ↦ hx (by
      rw [Pi.smul_apply, h0, smul_zero]), ?_⟩
  · rw [Pi.smul_apply, hnet, smul_eq_mul, mul_assoc]
  · have hK1 : 1 ≤ (Fintype.card E : ℝ) / ε := by
      rw [le_div_iff₀ hε, one_mul]
      have : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos_iff.2 ⟨e⟩
      linarith
    have hZz : 1 ≤ Z / z := by
      rw [le_div_iff₀ hz, one_mul]
      have := hZ {o}
      rw [Finset.sum_singleton, hfo, pow_zero] at this
      linarith
    have hb1 : 1 ≤ 4 * Real.exp 1 * d * (Z / z) ^ 4 := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have h6 : (1 : ℝ) ≤ (Z / z) ^ 4 := one_le_pow₀ hZz
      have h7 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h7 hd0) h6
    have h6 := pow_order_le hK1 hlam hb1
    refine (hcard r e).trans ?_
    gcongr
  · have h6 : ∀ g' : V → G, gaugeL2 b Λ g' (finiteL2 (cutoffIndex V (s r)) (u • φ r)) =
        finiteL2 (cutoffIndex V (s r)) (u • φ r) := fun g' ↦
      eq_of_compressMatrix_mulVec_eq (fun x ↦ (hb.norm_gaugeL2 g' x).le) (by
        rw [hb.compressMatrix_gaugeL2, Matrix.mulVec_smul, hinv])
    rw [← hfin, hb.vertexGaugeL2_isometry hI, h6]
  · rw [← hfin, ← map_sub, I.norm_map]
    have h6 : finiteL2 (cutoffIndex V (s r)) (u • φ r) - Ω =
        u • finiteL2 (cutoffIndex V (s r)) (φ r - χ r) +
          (u • finiteL2 (cutoffIndex V (s r)) (χ r) - Ω) := by
      have h7 : finiteL2 (cutoffIndex V (s r)) (u • φ r) =
          u • finiteL2 (cutoffIndex V (s r)) (φ r) := by
        simp only [finiteL2, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      have h8 : finiteL2 (cutoffIndex V (s r)) (φ r - χ r) =
          finiteL2 (cutoffIndex V (s r)) (φ r) - finiteL2 (cutoffIndex V (s r)) (χ r) := by
        simp only [finiteL2, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [h7, h8, smul_sub]
      abel
    rw [h6]
    have h9 : ‖u • finiteL2 (cutoffIndex V (s r)) (φ r - χ r)‖ ≤ ε / 2 := by
      rw [norm_smul, hu, one_mul, norm_finiteL2]
      refine (herr r).trans (exp_error_le hε hε1 (by positivity) ?_)
      obtain h0 | h0 := (Nat.cast_nonneg (α := ℝ) (Fintype.card E)).eq_or_lt
      · rw [← h0, zero_div]
        positivity
      · exact le_pow_order (div_pos h0 hε) hlam
    calc _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h9 huχ)
      _ = ε := add_halves ε

omit [DecidableEq ι] in
open Classical in
/-- **Tensor networks at strong coupling for a compact gauge group on any finite lattice**: the
statement of `LGT.YangMills.IsLinkBasis.exists_groundVector_heightNetwork` without the heights. -/
theorem IsLinkBasis.exists_groundVector_network [DecidableEq ι] [Nonempty n]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hb : IsLinkBasis μ hD hU T b ev o c)
    (h : IsUnitaryLink b f (linkU D) (linkUrev D)) (hfo : f o = 0) (hT : IsColourBasis T)
    (hc : 0 < c) (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4)
    {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {Δ B : ℝ} (hΔ : 0 < Δ)
    (ha : ∀ e, Δ ≤ a e * c) (hB : 0 ≤ B) (hβ : ∀ p, ‖β p‖ ≤ B) {z Z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hZ : ∀ t : Finset κ, ∑ k ∈ t, z ^ f k ≤ Z) {lam : ℝ} (hlam : 1 < lam)
    (hstrong : 400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * B * lam ≤ Δ) :
    ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsNetworkGroundVector Λ a plaq β Δ
      (fun ε ↦ 1 + 2 * (Fintype.card E / ε) ^
        (Real.log (4 * Real.exp 1 * d * (Z / z) ^ 4) / Real.log lam)) Ω E₀ := by
  obtain ⟨Ω, E₀, h1, -⟩ := hb.exists_groundVector_heightNetwork h hfo hT hc hp h4 hd1 hd hΔ ha hB hβ
    hz hz1 hZ hlam hstrong
  exact ⟨Ω, E₀, h1⟩

/-- A larger bound of the bond dimension. -/
theorem HasGaugeNetwork.mono {χ χ' ε : ℝ} {Ω : ConfigL2 E κ} (h : HasGaugeNetwork b Λ χ ε Ω)
    (hχ : χ ≤ χ') : HasGaugeNetwork b Λ χ' ε Ω := by
  obtain ⟨s, φ, 𝓛, A, B, w, h1, h2, h3, h4⟩ := h
  exact ⟨s, φ, 𝓛, A, B, w, h1, fun e ↦ (h2 e).trans hχ, h3, h4⟩

theorem IsLinkBasis.IsNetworkGroundVector.mono {hb : IsLinkBasis μ hD hU T b ev o c} {Δ E₀ : ℝ}
    {χ χ' : ℝ → ℝ} {Ω : ConfigL2 E κ} (h : hb.IsNetworkGroundVector Λ a plaq β Δ χ Ω E₀)
    (hχ : ∀ ε, 0 < ε → ε ≤ 1 → χ ε ≤ χ' ε) : hb.IsNetworkGroundVector Λ a plaq β Δ χ' Ω E₀ where
  norm_eq_one := h.norm_eq_one
  gauge_invariant := h.gauge_invariant
  eigen := h.eigen
  gap := h.gap
  network ε hε hε1 := (h.network ε hε hε1).mono (hχ ε hε hε1)

/-! ### `SU(N)` -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The exponent of the bond dimension** for `SU(N)`, `N` the size of the matrices, at most `d`
plaquettes at a link and the ratio `lam` of the couplings: `log (64 e⁵ d (N² + 1)⁴) / log lam`. -/
def networkExponent (n : Type*) [Fintype n] (d : ℕ) (lam : ℝ) : ℝ :=
  Real.log (64 * Real.exp 5 * d * ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4) / Real.log lam

/-- The statement of `LGT.YangMills.exists_groundVector_network_specialUnitary`, with the degree of
the states of the links in the network. -/
theorem exists_groundVector_heightNetwork_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)), IsLinkDegree b o f ∧
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {d : ℕ} {g lam : ℝ},
        (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.links.card = 4) → 1 ≤ d →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) → 1 < lam →
        400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * lam ≤
          g ^ 4 * fundamentalCasimir n →
        ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsNetworkGroundVector Λ (fun _ ↦ g ^ 2 / 2) plaq
          (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (g ^ 2 / 2 * fundamentalCasimir n)
          (fun ε ↦ 1 + 2 * (Fintype.card E / ε) ^ networkExponent n d lam) Ω E₀ ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → HasHeightNetwork b Λ f
            (4 * (⌈Real.log (Fintype.card E / ε) / Real.log lam⌉₊ - 1))
            (1 + 2 * (Fintype.card E / ε) ^ networkExponent n d lam) ε Ω := by
  classical
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  have hz : (0 : ℝ) < 1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2) := by positivity
  have hz1 : (1 : ℝ) / ((2 * Fintype.card n ^ 2 : ℕ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ((2 * Fintype.card n ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨κ, b, ev, o, f, hb, hf, fun {V E P} _ _ _ _ _ {Λ plaq d g lam} hp h4 hd1 hd hlam hg ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hg0 : g ≠ 0 := by
    rintro rfl
    have h1 : 0 < 400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * lam := by positivity
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  have hbase : 64 * Real.exp 5 * d * ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4 = 4 * Real.exp 1 * d *
      (Real.exp 1 / (1 / ((2 * Fintype.card n ^ 2 : ℕ) + 2))) ^ 4 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h5, div_div_eq_mul_div, div_one]
    push_cast
    ring
  simp only [networkExponent, hbase]
  refine hb.exists_groundVector_heightNetwork hf.unitary hf.vacuum hT hF hp h4 hd1 hd
    (B := 1 / (2 * g ^ 2)) (by positivity) (fun _ ↦ le_rfl) (by positivity)
    (fun _ ↦ le_of_eq ?_) hz hz1 hf.sum_pow_le hlam ?_
  · rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, sq_abs]
  · rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ g ^ 4 * fundamentalCasimir n := hg
      _ = _ := by ring

/-- **Tensor networks for `SU(N)` at strong coupling on any finite lattice, to any accuracy and
without a cutoff.** Let `N ≥ 2`. There is an orthonormal eigenbasis of the electric energy of a
link, which depends on the group only, such that the following holds for
`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)` on every finite lattice in which every
plaquette has four different links and every link belongs to at most `d ≥ 1` plaquettes. If

`400 e d (3 d + 1) N lam ≤ g⁴ C_F`, `lam > 1`, `C_F = (N² - 1)/(2 N)`,

then there is a normalized gauge-invariant ground vector `Ω` with the gap `(2/5) g² C_F` on all
states, and for every `0 < ε ≤ 1` a gauge-invariant vector within `ε` of `Ω` is a multiple of the
state of a tensor network on the vertices and links of the lattice of bond dimension at most
`1 + 2 (K/ε)^w`, `w = log (64 e⁵ d (N² + 1)⁴) / log lam`, `K` the number of the links.

Since `lam` may be a multiple of `g⁴`, the exponent `w` tends to zero as `g → ∞`. The theorem is
about strong coupling at a fixed lattice spacing; nothing is said about smaller `g` or about a
continuum limit. -/
theorem exists_groundVector_network_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {d : ℕ} {g lam : ℝ},
        (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.links.card = 4) → 1 ≤ d →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) → 1 < lam →
        400 * Real.exp 1 * d * (3 * d + 1) * Fintype.card n * lam ≤
          g ^ 4 * fundamentalCasimir n →
        ∃ (Ω : ConfigL2 E κ) (E₀ : ℝ), hb.IsNetworkGroundVector Λ (fun _ ↦ g ^ 2 / 2) plaq
          (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) (g ^ 2 / 2 * fundamentalCasimir n)
          (fun ε ↦ 1 + 2 * (Fintype.card E / ε) ^ networkExponent n d lam) Ω E₀ := by
  obtain ⟨κ, b, ev, o, f, hb, -, H⟩ := exists_groundVector_heightNetwork_specialUnitary μ hT
  refine ⟨κ, b, ev, o, hb, fun {V E P} _ _ _ _ _ {Λ plaq d g lam} hp h4 hd1 hd hlam hg ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, -⟩ := H hp h4 hd1 hd hlam hg
  exact ⟨Ω, E₀, h1⟩

/-- **Tensor networks for `SU(N)` at strong coupling on the hypercubic lattices of dimension
`D ≥ 2`**, open for every `L` and periodic for `L ≥ 2`. If
`800 e (D - 1) (6 D - 5) N lam ≤ g⁴ C_F`, `lam > 1`, the ground vector of the Kogut–Susskind
Hamiltonian has, for every `0 < ε ≤ 1`, a gauge-invariant tensor network within `ε` of bond
dimension at most `1 + 2 (D L^D / ε)^w`, `w = log (128 e⁵ (D - 1) (N² + 1)⁴) / log lam`: a power of
the volume over the accuracy. The case `D = 3` is included. -/
theorem exists_groundVector_network_hypercubic (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {D : ℕ} {g lam : ℝ}, 2 ≤ D → 1 < lam →
        800 * Real.exp 1 * ((D : ℝ) - 1) * (6 * D - 5) * Fintype.card n * lam ≤
          g ^ 4 * fundamentalCasimir n →
        (∀ L : ℕ, ∃ (Ω : ConfigL2 (HypercubicOpenLink L D) κ) (E₀ : ℝ),
          hb.IsNetworkGroundVector (hypercubicOpen L D) (fun _ ↦ g ^ 2 / 2)
            (hypercubicOpenSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
            (g ^ 2 / 2 * fundamentalCasimir n) (fun ε ↦ 1 + 2 * ((D * L ^ D : ℕ) / ε) ^
              networkExponent n (2 * (D - 1)) lam) Ω E₀) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∃ (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E₀ : ℝ),
            hb.IsNetworkGroundVector (hypercubicTorus L D) (fun _ ↦ g ^ 2 / 2)
              (hypercubicSquares L D) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
              (g ^ 2 / 2 * fundamentalCasimir n) (fun ε ↦ 1 + 2 * ((D * L ^ D : ℕ) / ε) ^
                networkExponent n (2 * (D - 1)) lam) Ω E₀ := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_groundVector_network_specialUnitary μ hT
  refine ⟨κ, b, ev, o, hb, fun {D g lam} hD hlam hg ↦ ?_⟩
  have hg' : 400 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * (3 * ((2 * (D - 1) : ℕ) : ℝ) + 1) *
      Fintype.card n * lam ≤ g ^ 4 * fundamentalCasimir n := by
    refine le_trans (le_of_eq ?_) hg
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  -- A bound of the number of the links.
  have hw : 0 ≤ networkExponent n (2 * (D - 1)) lam := by
    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos hlam).le
    have h1 : (1 : ℝ) ≤ ((2 * (D - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (D - 1))
    have h2 : (1 : ℝ) ≤ 64 * Real.exp 5 := by
      have := Real.one_le_exp (show (0 : ℝ) ≤ 5 by norm_num)
      linarith
    have h3 : (1 : ℝ) ≤ ((Fintype.card n : ℝ) ^ 2 + 1) ^ 4 :=
      one_le_pow₀ (by have := sq_nonneg (Fintype.card n : ℝ); linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) h3
  have hmono : ∀ {K K' : ℕ}, K ≤ K' → ∀ ε : ℝ, 0 < ε →
      1 + 2 * ((K : ℝ) / ε) ^ networkExponent n (2 * (D - 1)) lam ≤
        1 + 2 * ((K' : ℝ) / ε) ^ networkExponent n (2 * (D - 1)) lam :=
    fun {K K'} h ε hε ↦ by
      have h1 : (K : ℝ) / ε ≤ K' / ε := by gcongr
      have h2 := Real.rpow_le_rpow (by positivity) h1 hw
      linarith
  refine ⟨fun L ↦ ?_, fun L _ hL ↦ ?_⟩
  · obtain ⟨Ω, E₀, h⟩ := H (Λ := hypercubicOpen L D) (plaq := hypercubicOpenSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicOpenPlaquette p.val).trans
        (by simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length])))
      (fun p ↦ card_links_hypercubicOpenPlaquette p.val) (by omega)
      card_filter_mem_links_hypercubicOpenSquares_le hlam hg'
    refine ⟨Ω, E₀, h.mono fun ε hε _ ↦ hmono ?_ ε hε⟩
    calc _ ≤ Fintype.card ((Fin D → Fin L) × Fin D) := Fintype.card_subtype_le _
      _ = D * L ^ D := by simp [mul_comm]
  · have _ : Fact (1 < L) := ⟨hL⟩
    obtain ⟨Ω, E₀, h⟩ := H (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D)
      (fun p ↦ Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans
        (by simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length])))
      card_links_hypercubicSquares (by omega) card_filter_mem_links_hypercubicSquares_le hlam hg'
    refine ⟨Ω, E₀, h.mono fun ε hε _ ↦ hmono ?_ ε hε⟩
    simp [ZMod.card, mul_comm]

/-- The exponent for `SU(2)` in three dimensions at `lam = 42/5`. -/
theorem networkExponent_su2_le : networkExponent (Fin 2) (2 * (3 - 1)) (42 / 5) ≤ 8 := by
  have h2 : (0 : ℝ) < Real.log (42 / 5) := Real.log_pos (by norm_num)
  rw [networkExponent, div_le_iff₀ h2]
  have h3 : Real.exp 5 ≤ 149 := by
    have h4 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5
      _ ≤ 149 := by norm_num
  have h5 : 8 * Real.log (42 / 5) = Real.log ((42 / 5) ^ 8) := by
    rw [Real.log_pow]
    norm_num
  rw [h5]
  refine Real.log_le_log (by positivity) ?_
  rw [Fintype.card_fin]
  norm_num
  linarith

/-- A real power with an exponent at most `m`. -/
theorem rpow_le_pow_of_le {x w : ℝ} {m : ℕ} (hx : 1 ≤ x) (hw : w ≤ m) : x ^ w ≤ x ^ m :=
  (Real.rpow_le_rpow_of_exponent_le hx hw).trans_eq (Real.rpow_natCast x m)

/-- The bound of the bond dimension for `SU(2)` in three dimensions at `lam = 42/5`. -/
theorem bond_su2_le {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 + 2 * (((3 * L ^ 3 : ℕ) : ℝ) / ε) ^ networkExponent (Fin 2) (2 * (3 - 1)) (42 / 5) ≤
      1 + 2 * (3 * (L : ℝ) ^ 3 / ε) ^ 8 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ((3 * L ^ 3 : ℕ) : ℝ) = 3 * (L : ℝ) ^ 3 := by push_cast; rfl
  have h2 : (1 : ℝ) ≤ 3 * (L : ℝ) ^ 3 / ε := by
    rw [le_div_iff₀ hε, one_mul]
    have := one_le_pow₀ (n := 3) hL1
    linarith
  have h3 := rpow_le_pow_of_le (m := 8) h2 (networkExponent_su2_le.trans_eq (by norm_num))
  rw [h1]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h3 zero_le_two) 1

/-- **`SU(2)` in three dimensions of space**: if `g⁴ ≥ 1.3 · 10⁶`, the ground vector of the
Kogut–Susskind Hamiltonian on the open cubic lattice `{0, …, L - 1}³`, `L ≥ 1`, and on the periodic
one, `L ≥ 2`, has for every `0 < ε ≤ 1` a gauge-invariant tensor network within `ε` of bond
dimension at most `1 + 2 (3 L³/ε)⁸`. The gap above it is `(3/10) g²` on all states. -/
theorem exists_groundVector_network_su2 (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin 2))), ∀ {g : ℝ}, 1300000 ≤ g ^ 4 →
        (∀ L : ℕ, 1 ≤ L → ∃ (Ω : ConfigL2 (HypercubicOpenLink L 3) κ) (E₀ : ℝ),
          hb.IsNetworkGroundVector (hypercubicOpen L 3) (fun _ ↦ g ^ 2 / 2)
            (hypercubicOpenSquares L 3) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
            (3 / 8 * g ^ 2) (fun ε ↦ 1 + 2 * (3 * L ^ 3 / ε) ^ 8) Ω E₀) ∧
        ∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∃ (Ω : ConfigL2 ((Fin 3 → ZMod L) × Fin 3) κ) (E₀ : ℝ),
            hb.IsNetworkGroundVector (hypercubicTorus L 3) (fun _ ↦ g ^ 2 / 2)
              (hypercubicSquares L 3) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
              (3 / 8 * g ^ 2) (fun ε ↦ 1 + 2 * (3 * L ^ 3 / ε) ^ 8) Ω E₀ := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_groundVector_network_hypercubic μ hT
  refine ⟨κ, b, ev, o, hb, fun {g} hg ↦ ?_⟩
  have hF : fundamentalCasimir (Fin 2) = 3 / 4 := by
    rw [fundamentalCasimir, Fintype.card_fin]
    norm_num
  have he := Real.exp_one_lt_d9
  have h1 : 800 * Real.exp 1 * (((3 : ℕ) : ℝ) - 1) * (6 * ((3 : ℕ) : ℝ) - 5) *
      Fintype.card (Fin 2) * (42 / 5) ≤ g ^ 4 * fundamentalCasimir (Fin 2) := by
    rw [hF, Fintype.card_fin]
    push_cast
    linarith
  obtain ⟨h2, h3⟩ := H (D := 3) (g := g) (lam := 42 / 5) (by norm_num) (by norm_num) h1
  have hΔ : g ^ 2 / 2 * fundamentalCasimir (Fin 2) = 3 / 8 * g ^ 2 := by rw [hF]; ring
  rw [hΔ] at h2 h3
  refine ⟨fun L hL ↦ ?_, fun L _ hL ↦ ?_⟩
  · obtain ⟨Ω, E₀, h⟩ := h2 L
    exact ⟨Ω, E₀, h.mono (bond_su2_le hL)⟩
  · obtain ⟨Ω, E₀, h⟩ := h3 L hL
    exact ⟨Ω, E₀, h.mono (bond_su2_le (one_le_two.trans hL))⟩

end SpecialUnitary

end YangMills

end LGT

end
