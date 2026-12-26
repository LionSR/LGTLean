/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.NearVacuumGauge
import LGTLean.Examples.SelectedVacuumTorus
import LGTLean.Reduction.VacuumCombination

/-!
# The area law for all states of a space of nearly degenerate vacua, on the torus

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with canonical fermions on the
`L × L` torus, on the untruncated link spaces, with a gap on the gauge-invariant states above
finitely many nearly degenerate states with the span `W`. If a local order parameter distinguishes
the states of a basis of `W`, then **every normalized state of `W` satisfies the area law**.

* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus`: the order parameter is diagonal
  in an orthonormal basis of `W` with separate values.
* `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus_pair`: **two vacua.** The order
  parameter has expectation values that differ by at least `ε` in two normalized states of `W`.

*Proof.* For every vacuum `v_j` there is a bounded local term `h_j` such that `H + h_j` has a unique
gauge-invariant ground state `χ_j` near `v_j`, with a gap, and `χ_j` satisfies the area law
(`LGTLean/Examples/SelectedVacuumTorus.lean`). The filtered vector
`u_j = ∫ f(t) e^{it(H - E₀)} χ_j dt` lies in `W`, is near `v_j`, and its entropy is at most a
constant times that of `χ_j`, plus a constant (`LGTLean/Examples/NearVacuumGauge.lean`). Every state
of `W` is a combination of the `u_j` with bounded coefficients
(`LGTLean/Reduction/VacuumCombination.lean`).

**Hypotheses.** The gap above the low states, a bound of their mean electric energies, and the order
parameter. None of them is proved here for a gauge theory. The first two have the form of the
conclusions of `LGT.PatternGap.exists_isGappedGroundSpaceOn`.
-/

open ManyBody MeasureTheory SpectralFilter LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
  LGT.TorusFolding LGT.BoxEntropy LGT.ProductVacuum LGT.UniformTrotter
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions MatterSites MatterLattice

/-! ### The number of the sites near a region -/

section Growth

variable {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ : ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem MatterLattice.IsPlacement.edist_le_length (h : IsPlacement Λ pos b₀) {x y : V}
    (p : Λ.Path x y) :
    (planeDomainGraph Λ').edist (pos (.inr x)) (pos (.inr y)) ≤ p.length := by
  have hstep : ∀ e, (planeDomainGraph Λ').edist (pos (.inr (Λ.src e))) (pos (.inr (Λ.dst e))) ≤ 1 :=
    fun e ↦ by
      rw [SimpleGraph.edist_comm, ← h.pos_link]
      exact h.edist_dst_le e
  induction p with
  | nil v => exact (SimpleGraph.edist_self).trans_le zero_le
  | forward e p ih =>
    refine SimpleGraph.edist_triangle.trans ((add_le_add (hstep e) ih).trans (le_of_eq ?_))
    rw [Lattice.Path.length, Nat.cast_succ, add_comm]
  | backward e p ih =>
    have h1 := hstep e
    rw [SimpleGraph.edist_comm] at h1
    refine SimpleGraph.edist_triangle.trans ((add_le_add h1 ih).trans (le_of_eq ?_))
    rw [Lattice.Path.length, Nat.cast_succ, add_comm]

/-- The number of the sites that are connected to a vertex by short paths. -/
theorem MatterLattice.IsPlacement.card_le_of_path (h : IsPlacement Λ pos b₀) {S : Finset (E ⊕ V)}
    {v : V} {l : ℕ} (hS : ∀ s ∈ S, ∃ p : Λ.Path v (siteVertex Λ s), p.length ≤ l) :
    (S.card : ℝ) ≤ b₀ * (2 * ((l : ℝ) + 1) ^ 2) := by
  classical
  have hpos : ∀ s, pos s = pos (.inr (siteVertex Λ s)) := fun s ↦ by
    rcases s with e | v
    · exact h.pos_link e
    · rfl
  have h1 : S.card ≤ (graphBall (planeDomainGraph Λ') (pos (.inr v)) l).card * b₀ := by
    refine (Finset.card_le_card (t := (graphBall (planeDomainGraph Λ') (pos (.inr v)) l).biUnion
      fun x ↦ Finset.univ.filter fun s ↦ pos s = x) fun s hs ↦ ?_).trans
        (Finset.card_biUnion_le_card_mul _ _ b₀ fun x _ ↦ h.card_pos_le x)
    obtain ⟨p, hp⟩ := hS s hs
    refine Finset.mem_biUnion.2 ⟨pos s, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    rw [mem_graphBall, hpos s]
    exact (h.edist_le_length p).trans (by exact_mod_cast hp)
  have h2 := card_graphBall_planeDomainGraph_le (pos (.inr v)) l
  calc (S.card : ℝ) ≤ (graphBall (planeDomainGraph Λ') (pos (.inr v)) l).card * b₀ := by
        exact_mod_cast h1
    _ ≤ 2 * ((l : ℝ) + 1) ^ 2 * b₀ := by gcongr
    _ = _ := mul_comm _ _

variable [Fintype Pq] [DecidableEq Pq] {pl : Pq → Σ x : V, Λ.Path x x}

/-- **The balls grow like the square of the radius** on a placed lattice. -/
theorem MatterLattice.IsPlacement.card_union_ball_le (h : IsPlacement Λ pos b₀)
    (hΛ : IsSquareLattice Λ pl) {Y : Finset (E ⊕ V)} {R₀ : ℕ}
    (hY : ∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ R₀)
    (R : ℕ) : ((Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl)).card : ℝ) ≤
      b₀ * (2 * (17 + R₀) ^ 2) * ((R : ℝ) + 1) ^ 2 := by
  set U := Y ∪ (ball (fermionSites pl) Y R).biUnion (fermionSites pl) with hU
  rcases U.eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  · refine (h.card_le_of_path fun s hs ↦ exists_path_of_mem_ball hΛ hY R hs₀ hs).trans ?_
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hR₀ : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    have h1 : ((8 * R + (R₀ + 8 * R) : ℕ) : ℝ) + 1 ≤ (17 + R₀) * (R + 1) := by
      push_cast
      nlinarith [mul_nonneg hR hR₀]
    calc _ ≤ (b₀ : ℝ) * (2 * ((17 + R₀) * (R + 1)) ^ 2) := by gcongr
      _ = _ := by ring

end Growth

/-! ### The filtered vectors are low states -/

section Low

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The filtered vector of a gauge-invariant state is a low state** of the gauge theory, if there
is a gap above the low states. The coupling terms are self-adjoint. -/
theorem IsLinkBasis.filterVec_mem_span (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {V E Pq J : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Pq] [Finite J]
    {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {matter : V → Matter D (Module.End ℂ Mm)}
    {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ} {a₀ a₁ β₀ M₁ : ℝ}
    {τ : V → Module.End ℂ Mm}
    {q : V → m → ℂ} {Ψ : J → ConfigL2 (E ⊕ V) (κ × m)} {En : J → ℝ} {E₀ δ Δ : ℝ}
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁) (hF : IsFermionMatter bm matter τ q)
    (r : V ↪ ℕ)
    (hΨ : IsGappedGroundSpaceOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t i) Ψ En E₀ δ Δ) :
    ∃ hTs : IsSelfAdjoint (∑ i, couplingTerm (fermionTerm b bm Λ matter τ r pl)
        (fermionTermAdjoint b bm Λ matter τ r pl) β t i), ∀ {s : ℝ}, 0 < s → s < Δ →
      ∀ χ ∈ physicalSubspace b bm Λ matter o μ₀,
        (diagonalAddFlow (latticeEnergy ev a M) hTs).filterVec (spectralKernel 1 s) E₀ χ ∈
          Submodule.span ℂ (Set.range Ψ) := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  have hTi (i) : IsPhysicalOperator b bm Λ matter o μ₀
      (fermionCoupling b bm Λ matter τ r pl β t i) :=
    ⟨fun g ↦ hF.commute_gaugeL2 hf r hl hr g i, fun x ↦ hF.commute_idleSign hf r o μ₀ x i⟩
  have hTs : IsSelfAdjoint (∑ i, fermionCoupling b bm Λ matter τ r pl β t i) :=
    isSelfAdjoint_sum _ fun i _ ↦ hF.isSelfAdjoint hf r i
  have hTp : IsPhysicalOperator b bm Λ matter o μ₀
      (∑ i, fermionCoupling b bm Λ matter τ r pl β t i) :=
    ⟨fun g ↦ Commute.sum_right _ _ _ fun i _ ↦ (hTi i).gauge g,
      fun x ↦ Commute.sum_right _ _ _ fun i _ ↦ (hTi i).idle x⟩
  refine ⟨hTs, fun {s} hs hsΔ χ hχ ↦ ?_⟩
  exact hΨ.filterVec_mem (finite_energyBox (E := E) (V := V) (m := m) hb.finite) monotone_energyBox
    (exists_mem_energyBox hev) (fun j ψ hψ ↦
      cut_energyBox_mem_physicalSubspace hl hr h.unitary hT hb.casimir_eq j hψ) hTs
    (fun ψ hψ ↦ hTp.apply_mem hψ) (fun x ψ hψ ↦
      (isPhysicalOperator_phase hl hr h.unitary hT hb.casimir_eq a h.mass_invariant x).apply_mem hψ)
    le_rfl hs (by linarith) hχ

end Low

/-! ### The area law -/

/-- The entropy of a region in a combination of at most `q` vectors of norm at most two. -/
theorem MatterSites.fermionEntropy_sum_smul_le {κ m V E J : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype J] {qf : V → m → ℂ} (Λ : Lattice V E)
    (hq : ∀ v ν, qf v ν * qf v ν = 1) (μ₀ : m) (r : V ↪ ℕ) {q : ℕ} (hJ : Fintype.card J ≤ q)
    {z : J → ℂ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ 4) (y : J → ConfigL2 (E ⊕ V) (κ × m))
    (hy : ∀ j, ‖y j‖ ≤ 2) (A : Finset V) :
    fermionEntropy Λ qf r (∑ j, z j • y j : ConfigL2 (E ⊕ V) (κ × m)) A ≤
      ENNReal.ofReal (4 * q) * ∑ j, fermionEntropy Λ qf r (y j) A +
        ENNReal.ofReal (2 * (q * (16 * q)) + (q * (16 * q)) ^ 2) := by
  simp only [fermionEntropy_eq_signedEntropy Λ hq μ₀, signedEntropy_eq, map_sum, map_smul]
  exact configEntropy_sum_smul_le_of_norm_le hJ hz _
    (fun j ↦ (norm_signOp_apply _ (y j)).trans_le (hy j)) _

section Torus

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
  (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
  {a₀ a₁ B M₁ Δ ε : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (hε : 0 < ε)
  (n₀ R₀ : ℕ) (εE : ℝ)

/-- The links and vertices of the torus. -/
local notation "𝐄" L => (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L

include hb hT hTh ha₀ ha₁ hB hΔ hε

/-- **The area law for all states of a space of nearly degenerate vacua on the torus.** For all
bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, `Δ > 0`, `q`, `n₀`, `R₀`, `ε > 0` and `ε_E` there are `C ≥ 0` and
`δ₀ > 0` with the following property. Let `L ≥ 2`, and let the couplings and the matter be as in
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus`. Let

* `H` have a gap `Δ` on the gauge-invariant states above at most `q` states `Ψ_j` with energies in
  `[E₀, E₀ + δ]`, `δ ≤ δ₀`, and let `W` be their span;
* the mean of the energy `ev(k_e)` of every link be at most `ε_E ‖w‖²` for every `w` in `W`;
* `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and vertices `Y` that
  paths of at most `R₀` links connect, and diagonal in an orthonormal basis `v_j` of `W`, with
  values at mutual distances of at least `ε`.

Then in **every normalized state of `W`**, and for every `a' × b'` rectangle, `1 ≤ a', b' ≤ L`, the
entropy of the fermions at its vertices and of the links that begin there is at most `C (a' + b')`.

**The gap, the bound of the electric energies and the order parameter are hypotheses.** -/
theorem IsLinkBasis.exists_fermionEntropy_le_vacua_torus (q : ℕ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {J : Type} [Fintype J] [DecidableEq J]
      {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {qf : ZMod L × ZMod L → m → ℂ}
      {Ψ : J → ConfigL2 (𝐄 L) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ qf →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ i, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t i)
        Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J ≤ q →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
        Summable (fun x : (𝐄 L) → κ × m ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
          ∑' x : (𝐄 L) → κ × m, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ εE * ‖w‖ ^ 2) →
      ∀ {Y : Finset (𝐄 L)}
        {A : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m)},
        Y.card = n₀ → (∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s)
          (siteVertex (squareTorus L) s'), p.length ≤ R₀) →
        A ∈ (evenNet κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm (squareTorus L) matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {v : J → ConfigL2 (𝐄 L) (κ × m)} {mv : J → ℝ}, Orthonormal ℂ v →
        Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range Ψ) →
        (∀ i j, ⟪v i, A (v j)⟫_ℂ = if i = j then (mv j : ℂ) else 0) →
        (∀ i j, i ≠ j → ε ≤ |mv i - mv j|) →
        ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
          ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
            fermionEntropy (squareTorus L) qf r w (torusRectangle s a' b') ≤
              ENNReal.ofReal (C * (a' + b')) := by
  classical
  have hev (x : κ) : 0 ≤ ev x :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq x
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ εE ≤ ε' :=
    ⟨max εE 1, lt_max_of_lt_right one_pos, le_max_left _ _⟩
  -- the choice of the constants
  set θ : ℝ := 1 / (32 * (q + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨δ₁, hδ₁, hcut⟩ := exists_abs_spectralCutoff_sub_one_le (half_pos hΔ)
    (Real.sqrt_pos.2 hθ0)
  obtain ⟨R, N, J₀, ε₁, ε₂, δ₀, hδ₀, H⟩ := hb.exists_selected_vacuum hT hTh bm μ₀ 4 hB hΔ
    ha₀ hε hθ0 q n₀ (4 * ε')
  obtain ⟨C, hC, HA⟩ := hb.exists_fermionEntropy_le_add_torus (M₁ := M₁) hT hTh bm μ₀
    ha₀ ha₁ hB (half_pos hΔ) ε₂ J₀ ε₁ N 1 (8 * R + (R₀ + 8 * R))
  obtain ⟨C₁, hC₁, HF⟩ := hb.exists_fermionEntropy_filterVec_le hT hTh bm μ₀ 4 hB (half_pos hΔ)
    (half_pos hΔ) (le_max_right J₀ 0)
    (g := (12 : ℕ) * (2 * (17 + (8 * R + (R₀ + 8 * R) : ℕ)) ^ 2)) (by positivity) N 2 ε₁ ε₂
  set C₂ : ℝ := 2 * (q * (16 * q)) + (q * (16 * q)) ^ 2 with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨4 * q * (q * (C₁ * (C + 1))) + C₂, min δ₀ δ₁, by positivity, lt_min hδ₀ hδ₁, ?_⟩
  intro L _ hL J _ _ matter a β t M τ qf Ψ En E₀ δ h hF r hΨ hδ hJ hM Y A hY hYp hA hAp hAs hA1 v mv
    hv hvΨ hdiag hsep w hw hw1 s a' b' ha haL hb' hbL
  have hΛ := MatterLattice.isSquareLattice_squareTorus hL
  -- a bound of the mean is a bound of the probabilities
  have hM' : ∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
      ‖cut {x : (𝐄 L) → κ × m | 4 * ε' < ev (x (.inl e)).1} w‖ ^ 2 ≤ 1 / 4 := fun e w hw hw1 ↦ by
    obtain ⟨h1, h2⟩ := hM e w hw
    rw [hw1, one_pow, mul_one] at h2
    have h3 := norm_cut_sq_le_of_mean_energy (Ω := w) (w := fun x : κ × m ↦ ev x.1) (ε := ε') hε'0
      (fun x ↦ hev _) (.inl e) h1 (h2.trans hε') (B := {x | 4 * ε' < ev x.1})
      fun x hx ↦ le_of_lt hx
    exact h3
  -- the selected ground states
  have key := H h hF (fun i ↦ card_loopSites_le hΛ i)
    (fun x ↦ card_filter_fermionSites_squareTorus_le x) hΛ.nodup r hΨ (hδ.trans (min_le_left _ _))
    hJ hM' hY hA hAp hAs hA1 hv hvΨ hdiag hsep
  set Z := Y ∪ (ball (fermionSites (squareTorusPlaquettes L)) Y R).biUnion
    (fermionSites (squareTorusPlaquettes L)) with hZdef
  have hZp : ∀ s ∈ Z, ∀ s' ∈ Z, ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s)
      (siteVertex (squareTorus L) s'), p.length ≤ 8 * R + (R₀ + 8 * R) :=
    fun s hs s' hs' ↦ exists_path_of_mem_ball hΛ hYp R hs hs'
  choose hZ hop ch χ E₁ hh hχ hov hen using key
  obtain ⟨hTs, hlow⟩ := hb.filterVec_mem_span hT hTh h hF r hΨ
  -- the area law for the filtered vectors
  have hSχ : ∀ j, fermionEntropy (squareTorus L) qf r (χ j) (torusRectangle s a' b') ≤
      ENNReal.ofReal (C * (a' + b')) := fun j ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh j
    refine HA hL (I := Unit) (E₀ := E₁ j) (hh := fun _ ↦ hop j) (ch := fun _ ↦ ch j)
      (S := fun _ ↦ Z) h hF r
      { mem := fun _ ↦ h1
        isSelfAdjoint := fun _ ↦ h2
        norm_le := fun _ ↦ h4
        physical := fun _ ↦ h3
        card_le := fun _ ↦ hZ j
        card_filter_le := fun _ ↦ (Finset.card_filter_le _ _).trans (by simp)
        exists_path := fun _ s hs s' hs' ↦ hZp s hs s' hs'
        constant_le := fun _ ↦ h5
        energy_le := fun _ x y hxy e he ↦ ⟨(h6 x y hxy).1 _ he, (h6 x y hxy).2 _ he⟩ } ?_ (hen j)
      s a' b' ha haL hb' hbL
    have h7 : ∑ _i : Unit, hop j = hop j := Fintype.sum_unique _
    rw [h7]
    exact hχ j
  have hSu : ∀ j, fermionEntropy (squareTorus L) qf r
      ((diagonalAddFlow (latticeEnergy ev a M) hTs).filterVec (spectralKernel 1 (Δ / 2)) E₀ (χ j) :
        ConfigL2 (𝐄 L) (κ × m)) (torusRectangle s a' b') ≤
      ENNReal.ofReal (C₁ * (C * (a' + b') + 1)) := fun j ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh j
    refine (HF h hF (fun i ↦ card_loopSites_le hΛ i)
      (fun x ↦ card_filter_fermionSites_squareTorus_le x) hΛ.nodup r h1 h2 (h4.trans
        (le_max_left _ _)) (hZ j) h6 (fun R' ↦ ?_) (hχ j) (hen j) hTs E₀ _).trans ?_
    · exact (isPlacedLattice_squareTorus hL (r := (0, 0)) ⟨zero_le_one, zero_le_one⟩
        0).toIsPlacement.card_union_ball_le hΛ hZp R'
    · rw [ENNReal.ofReal_mul hC₁, ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_one]
      exact mul_le_mul_right (add_le_add (hSχ j) le_rfl) _
  -- every state is a combination
  obtain ⟨hu2, hcomb⟩ := hΨ.exists_eq_sum_smul_filterVec hTs (half_pos hΔ) (κ₀ := √θ) (θ := θ)
    (fun j ↦ hcut _ (abs_le.2 ⟨by linarith [hΨ.le_energy j], by
      linarith [hΨ.energy_le j, hδ.trans (min_le_right δ₀ δ₁)]⟩)) hJ
    (Real.sq_sqrt hθ0.le).le le_rfl (fun j ↦ (hχ j).norm_eq_one) hv hvΨ hov
    (fun j ↦ hlow (half_pos hΔ) (half_lt_self hΔ) _ (hχ j).mem)
  obtain ⟨z, hz, hwz⟩ := hcomb w hw hw1
  rw [hwz]
  refine (fermionEntropy_sum_smul_le (squareTorus L)
    (string_value_mul_self hF.string_apply hF.mul_self) μ₀ r hJ hz _ hu2 _).trans ?_
  have hab : (1 : ℝ) ≤ a' + b' := by
    have h1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ b' := Nat.cast_nonneg _
    linarith
  have hJq : (Fintype.card J : ℝ) ≤ q := by exact_mod_cast hJ
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hSu j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  refine (add_le_add (mul_le_mul_right h1 _) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hC₂0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : C * (a' + b') + 1 ≤ (C + 1) * ((a' : ℝ) + b') := by linarith
  calc _ ≤ 4 * (q : ℝ) * (q * (C₁ * ((C + 1) * ((a' : ℝ) + b')))) + C₂ * (a' + b') := by
        gcongr
        exact le_mul_of_one_le_right hC₂0 hab
    _ = _ := by ring

/-- **The area law for all states of a pair of nearly degenerate vacua on the torus.** Let the
couplings, the matter, the low states `Ψ_1`, `Ψ_2`, their span `W` and the bound of the mean
electric energies be as in `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus`. Let the
order parameter `A`, `‖A‖ ≤ 1`, be self-adjoint, gauge invariant and even on `n₀` links and vertices
that paths of at most `R₀` links connect, and let `⟨w₁, A w₁⟩ - ⟨w₂, A w₂⟩ ≥ ε` for two normalized
vectors `w₁`, `w₂` of `W`. Then every normalized state of `W` satisfies the area law for all
rectangles. -/
theorem IsLinkBasis.exists_fermionEntropy_le_vacua_torus_pair :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {J : Type} [Fintype J] [DecidableEq J]
      {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {qf : ZMod L × ZMod L → m → ℂ}
      {Ψ : J → ConfigL2 (𝐄 L) (κ × m)} {En : J → ℝ} {E₀ δ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ qf →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundSpaceOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ i, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t i)
        Ψ En E₀ δ Δ →
      δ ≤ δ₀ → Fintype.card J = 2 →
      (∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
        Summable (fun x : (𝐄 L) → κ × m ↦ ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
          ∑' x : (𝐄 L) → κ × m, ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ εE * ‖w‖ ^ 2) →
      ∀ {Y : Finset (𝐄 L)}
        {A : ConfigL2 (𝐄 L) (κ × m) →L[ℂ] ConfigL2 (𝐄 L) (κ × m)},
        Y.card = n₀ → (∀ s ∈ Y, ∀ s' ∈ Y, ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s)
          (siteVertex (squareTorus L) s'), p.length ≤ R₀) →
        A ∈ (evenNet κ qf μ₀ r).region Y →
        IsPhysicalOperator b bm (squareTorus L) matter o μ₀ A → IsSelfAdjoint A → ‖A‖ ≤ 1 →
      ∀ {w₁ w₂ : ConfigL2 (𝐄 L) (κ × m)}, w₁ ∈ Submodule.span ℂ (Set.range Ψ) →
        w₂ ∈ Submodule.span ℂ (Set.range Ψ) → ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        ε ≤ (⟪w₁, A w₁⟫_ℂ).re - (⟪w₂, A w₂⟫_ℂ).re →
        ∀ w ∈ Submodule.span ℂ (Set.range Ψ), ‖w‖ = 1 →
          ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
            fermionEntropy (squareTorus L) qf r w (torusRectangle s a' b') ≤
              ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, δ₀, hC, hδ₀, H⟩ := hb.exists_fermionEntropy_le_vacua_torus (M₁ := M₁) hT hTh bm μ₀
    ha₀ ha₁ hB hΔ hε n₀ R₀ εE 2
  refine ⟨C, δ₀, hC, hδ₀, ?_⟩
  intro L _ hL J _ _ matter a β t M τ qf Ψ En E₀ δ h hF r hΨ hδ hJ hM Y A hY hYp hA hAp hAs hA1 w₁
    w₂ h₁ h₂ hn₁ hn₂ hw
  obtain ⟨v, mv, hv, hvΨ, hdiag, hsep⟩ := FluxTail.exists_separated_basis hJ hΨ.orthonormal hAs h₁
    h₂ hn₁ hn₂ hw
  exact H hL h hF r hΨ hδ hJ.le hM hY hYp hA hAp hAs hA1 hv hvΨ hdiag hsep

end Torus

end YangMills

end LGT

end
