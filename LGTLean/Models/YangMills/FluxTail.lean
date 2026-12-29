/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkTail
import LGTLean.Models.YangMills.CutoffSpectrum
import LGTLean.Net.UniformCutoff

/-!
# The electric flux of a link for a compact gauge group: tails that do not depend on the volume

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e ≥ a₀ > 0`, be the Hamiltonian of a
lattice gauge theory with a compact gauge group `G` on a finite lattice, with arbitrary matter at
the vertices, for example static charges. Let `C > 0` be the Casimir number of the representation
of the link variable, let `E₀` be the least energy on *all* states, including those that are not
gauge invariant, let `w` be a bound for `Σ_{p ∋ e} 2 N |β_p|` over the plaquettes that contain a
given link, and

  `Δ_j(t) = a₀ C j² - 2 w - (t - E₀)`,  `θ_n(t) = ∏_{m ≤ j < n} w / Δ_j(t)`,

with `m` such that `Δ_j(t) > 0` for `j ≥ m`. No plaquette uses a link twice. At every coupling:

* The distance of an eigenvector `Ψ` with eigenvalue `t` from the states with `E_e² ≤ C n²` on a
  given link `e` is at most `θ_{n+1}(t) ‖Ψ‖` (`LGT.YangMills.infDist_link_le`).
* The square of its distance from the states with `E_e² ≤ C n²` on every link is at most
  `|E| θ_{n+1}(t)² ‖Ψ‖²` (`LGT.YangMills.infDist_cutoffStates_sq_le`).
* The `k`-th eigenvalue `μ_k(n)` on the gauge-invariant states of this cutoff is at most
  `μ_k + |E| ((μ_k - E₀) θ_{n+1}² + 2 w θ_n θ_{n+1}) / (1 - |E| θ_{n+1}²)`
  (`LGT.YangMills.minMaxValue_cutoff_le_card`).
* For given `a₀`, `C`, `w`, a bound on the excitation energy `t - E₀` and `ε > 0`, the cutoff
  `n ≥ log |E| / log log |E|` leaves the weight `ε` outside and changes the eigenvalues by at most
  `ε`, on every lattice with sufficiently many links (`LGT.YangMills.exists_card_cutoff_le`).

The norm `Σ_p 2 N |β_p|` of the whole magnetic term, which enters the bounds of
`LGTLean/Models/YangMills/CutoffSpectrum.lean`, does not enter here. The excitation energy `t - E₀`
is measured from the least energy on all states: with static charges it contains their energy.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699). The bounds are ours.
-/

open Matrix ManyBody MeasureTheory Filter Real
open scoped TensorProduct Topology InnerProductSpace lp

universe u v w' x y

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

section Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-! ### Spaces of states preserved by the Hamiltonian -/

variable (Λ T) in
/-- The space `L` of states is preserved by the electric energy of every link and by the magnetic
term, as are the space of all states and that of the gauge-invariant states. -/
structure IsStable (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) : Prop where
  /-- The electric energy of a link preserves `L`. -/
  link : ∀ e, ∀ ψ ∈ L, (system Λ matter).linkEmb e (casimir T) ψ ∈ L
  /-- The magnetic term preserves `L`. -/
  magnetic : ∀ ψ ∈ L, magnetic Λ matter β plaq ψ ∈ L

omit [Fintype E] in
theorem isStable_top : IsStable Λ T matter β plaq ⊤ :=
  ⟨fun _ _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩

variable {matter β plaq} in
theorem IsStable.electric {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h : IsStable Λ T matter β plaq L) (a : E → ℝ) : ∀ ψ ∈ L,
      (system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈ L := fun ψ hψ ↦ by
  rw [GaugeSystem.electric, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply]
  exact L.smul_mem _ (h.link e ψ hψ)

variable {matter β plaq} in
theorem IsStable.hamiltonian {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (h : IsStable Λ T matter β plaq L) (a : E → ℝ) :
    ∀ ψ ∈ L, couplingHamiltonian Λ matter T a β plaq ψ ∈ L :=
  couplingHamiltonian_mem (h.electric a) h.magnetic

/-- The gauge-invariant states are preserved. -/
theorem isStable_physical [Fintype V] [DecidableEq ι] (hT : IsColourBasis T) :
    IsStable Λ T matter β plaq (system Λ matter).physical where
  link e ψ hψ := by
    have h := electric_mem_physical matter hT (Pi.single e 1) hψ
    rw [GaugeSystem.electric, LinearMap.sum_apply, Finset.sum_eq_single e] at h
    · simpa using h
    · intro e' _ he'
      simp [Pi.single_eq_of_ne he']
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  magnetic _ hψ := magnetic_mem_physical matter β plaq hψ

section Helpers

variable {matter β plaq} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {C : ℝ}

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The states with `E_e² ≤ C n²` on every link, in terms of the heights. -/
theorem cutoffStates_eq_height [Finite V] [Finite E] (hC0 : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (N : ℕ) :
    cutoffStates E MM (casimirCutoff T (C * N ^ 2)) =
      cutoffSpan (productBasis bM fun _ : E ↦ b) fun q ↦ ∀ e, casimirHeight C (ev (q.2 e)) ≤ N := by
  simp only [cutoffStates_casimirCutoff_eq bM hev, casimirHeight_le_iff hC0]

omit [Fintype E] in
/-- The cutoff on every link preserves a stable space of states. -/
theorem cutoffEnd_height_mem [Finite V] [Finite E] (hC0 : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hL : IsStable Λ T matter β plaq L) (N : ℕ)
    [DecidablePred fun q : (∀ v, κM v) × (E → κ) ↦ ∀ e, casimirHeight C (ev (q.2 e)) ≤ N] :
    ∀ x ∈ L, cutoffEnd (productBasis bM fun _ : E ↦ b)
      (fun q ↦ ∀ e, casimirHeight C (ev (q.2 e)) ≤ N) x ∈ L := fun x hx ↦ by
  classical
  have h := cutoffEnd_forall_mem_of_diagonal (L := L) (b := productBasis bM fun _ : E ↦ b)
    (D := fun e ↦ (system Λ matter).linkEmb e (casimir T)) (ω := fun e q ↦ ev (q.2 e))
    (fun e q ↦ linkEmb_casimir_productBasis Λ matter bM hev e q) hL.link
    (fun _ t ↦ t ≤ C * N ^ 2) x hx
  rwa [LinearMap.congr_fun (cutoffEnd_congr fun q ↦ forall_congr' fun e ↦
    (casimirHeight_le_iff hC0).symm) x] at h

/-- Every finite set of basis states lies in a finite cutoff that preserves the space. -/
theorem exists_finite_cutoff [Finite V] (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hL : IsStable Λ T matter β plaq L)
    (hfin : ∀ s : Finset ((∀ v, κM v) × (E → κ)), ∃ r : ℝ,
      {q : (∀ v, κM v) × (E → κ) | ∑ e, a e * ev (q.2 e) ≤ r}.Finite ∧
        ∀ q ∈ s, ∑ e, a e * ev (q.2 e) ≤ r) (s : Finset ((∀ v, κM v) × (E → κ))) :
    ∃ q : (∀ v, κM v) × (E → κ) → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
      ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd (productBasis bM fun _ : E ↦ b) q x ∈ L := by
  obtain ⟨r, hr, hrs⟩ := hfin s
  exact ⟨_, hr, hrs, fun {_} ↦ cutoffEnd_mem_of_diagonal
    (electric_link_productBasis bM Λ matter hev a) (hL.electric a) (· ≤ r)⟩

end Helpers

end Algebra

/-! ### The Hilbert space and the tails -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} (hU : ∀ g, D g ∈ unitaryGroup n ℂ) [DecidableEq ι]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The least energy on all states, including those that are not gauge invariant. -/
def leastEnergy (H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) : ℝ :=
  minMaxValue bM μ H ⊤ 0

variable {matter β plaq} in
include hU in
/-- The Hilbert space of `L` in `L²(G^E; ℂ^m)` and in the coefficients of an orthonormal eigenbasis
of the electric energy. -/
theorem exists_unitary_coefficients (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hL : IsStable Λ T matter β plaq L) :
    ∃ W : L2Closure (productBasis bM fun _ : E ↦ b) L ≃ₗᵢ[ℂ] StateSpace bM μ hD L,
      (∀ x, W (toL2Closure (productBasis bM fun _ : E ↦ b) L x) = toStateSpace bM μ hD L x) ∧
      ∀ u v, (W u, W v) ∈ (closedOperator bM μ hD _ (hL.hamiltonian a)).graph ↔
        (u, v) ∈ (operatorOn (M := L) (toL2Closure (productBasis bM fun _ : E ↦ b) L)
          ((couplingHamiltonian Λ matter T a β plaq).restrict (hL.hamiltonian a))).closure.graph :=
    by
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian bM μ (hD := hD) matter hU hT ha
    β plaq (hL.electric a) hL.magnetic
  exact exists_unitary_l2Closure (hL.hamiltonian a) (denseRange_toStateSpace bM μ hD L)
    (fun x y ↦ (inner_toStateSpace bM μ hD L x y).trans
      (latticeInner_eq_basisInner bM μ hD hU hb _ _)) h

/-- `Δ_j(x) = A j² - 2 w - x`, the energy that a flux with `E_e² > C j²` on one link costs, where
`A = a₀ C`, compared with the excitation energy `x`. -/
def linkCost (A w x : ℝ) (j : ℕ) : ℝ :=
  A * j ^ 2 - 2 * w - x

section Tail

variable {C a₀ w : ℝ} (hT : IsColourBasis T) (hC0 : 0 < C)
  (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (ha₀ : 0 < a₀) (ha : ∀ e, a₀ ≤ a e)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup)
  (hw : ∀ e, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w)

include hD hU hT hC0 hC ha₀ ha hplaq hw in
/-- **The energy of the tails of the flux of a link.** In an orthonormal eigenbasis of the electric
energy, a state with `E_e² > C n²` on the link `e` has energy at least
`E₀ + a₀ C n² - 2 w`, where `w` bounds the terms of the plaquettes at the link and `E₀` is the least
energy of the whole lattice. -/
theorem exists_basis_hasTailEnergy :
    let H := couplingHamiltonian Λ matter T a β plaq
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧
      (∀ s : Finset ((∀ v, κM v) × (E → κ)), ∃ r : ℝ,
        {q : (∀ v, κM v) × (E → κ) | ∑ e, a e * ev (q.2 e) ≤ r}.Finite ∧
          ∀ q ∈ s, ∑ e, a e * ev (q.2 e) ≤ r) ∧
      (∀ x, leastEnergy bM μ H * ‖toL2 (productBasis bM fun _ : E ↦ b) x‖ ^ 2 ≤
        (basisInner (productBasis bM fun _ : E ↦ b) x (H x)).re) ∧
      ∀ e, HasTailEnergy (productBasis bM fun _ : E ↦ b) H
        (fun q ↦ casimirHeight C (ev (q.2 e))) w
        fun j ↦ leastEnergy bM μ H + (a₀ * C * j ^ 2 - 2 * w) := by
  classical
  intro H
  obtain ⟨κ, b, ev, hb, hev, hev0, hevfin, h⟩ :=
    exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
  have ha' : ∀ e, 0 < a e := fun e ↦ ha₀.trans_le (ha e)
  have hE₀ : ∀ x, leastEnergy bM μ H * ‖toL2 (productBasis bM fun _ : E ↦ b) x‖ ^ 2 ≤
      (basisInner (productBasis bM fun _ : E ↦ b) x (H x)).re := by
    have h1 := bddBelow_rayleighBounds_of_nonneg (bM := bM) (μ := μ) (matter := matter) (β := β)
      (plaq := plaq) hD hU hT (fun e ↦ (ha' e).le) ⊤ 0
    rw [rayleighBounds_eq bM μ hD hU hb] at h1
    rw [leastEnergy, minMaxValue, rayleighBounds_eq bM μ hD hU hb]
    exact minMaxValueOn_top_mul_le h1
  -- a label without electric energy
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ev k₀ = 0 := by
    have h1 : (1 : Space D) ≠ 0 := one_ne_zero
    obtain ⟨k₀, hk₀⟩ : ∃ k, b.repr (1 : Space D) k ≠ 0 := by
      by_contra! h2
      exact h1 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h2))
    refine ⟨k₀, le_antisymm ?_ (hev0 _)⟩
    have h2 := one_mem_casimirCutoff (T := T) (le_refl (0 : ℝ))
    rw [casimirCutoff_eq_cutoffSpan hev] at h2
    exact mem_cutoffSpan.1 h2 k₀ hk₀
  have hf : (system Λ matter).IsFluxHeight (productBasis bM fun _ : E ↦ b)
      fun e q ↦ casimirHeight C (ev (q.2 e)) :=
    GaugeSystem.isFluxHeight_tensor Λ (fun _ : E ↦ gaugeLink D) matter bM (fun _ ↦ b)
      (f := fun _ k ↦ casimirHeight C (ev k))
      (fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeff_mem_casimirCutoff hC i j))
      fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeffInv_mem_casimirCutoff hC i j)
  refine ⟨κ, b, ev, hb, hev, fun s ↦ ?_, hE₀, fun e ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (s.finite_toSet.image fun q ↦ ∑ e, a e * ev (q.2 e)).bddAbove
    exact ⟨r, finite_sum_mul_le hev0 hevfin ha' r, fun q hq ↦ hr ⟨q, hq, rfl⟩⟩
  · refine (GaugeSystem.hasTailEnergy_link (Λ := Λ) (link := fun _ : E ↦ gaugeLink D)
      (matter := matter) bM (fun _ : E ↦ b) plaq (u := fun e k ↦ a e * ev k) (h a)
      (fun p e he K ↦ ?_) hE₀ e k₀ (hw e) (η := fun k ↦ casimirHeight C (ev k))
      (fun p _ ↦ ?_) (Λ' := fun j ↦ a₀ * C * j ^ 2) fun j k hj ↦ ?_).mono le_rfl fun j ↦ ?_
    · refine ((GaugeSystem.commute_linkEmb_wilsonLoop (Λ := Λ)
        (link := fun _ : E ↦ gaugeLink D) (matter := matter) K (plaq p).2
          he).smul_right _).add_right
        ((GaugeSystem.commute_linkEmb_wilsonLoop (Λ := Λ) (link := fun _ : E ↦ gaugeLink D)
          (matter := matter) K (plaq p).2.reverse ?_).smul_right _)
      rwa [Lattice.Path.links_reverse]
    · exact (((hf.raisesBy_wilsonLoop e _).mono
        (List.nodup_iff_count_le_one.1 (hplaq p) e)).smul _).add
        (((hf.raisesBy_wilsonLoop e _).mono (List.nodup_iff_count_le_one.1 (by
          rw [Lattice.Path.linkList_reverse]
          exact List.nodup_reverse.2 (hplaq p)) e)).smul _)
    · have h1 := (casimirHeight_le_iff hC0).not.1 (not_le.2 hj)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (not_le.1 h1).le ha₀.le).trans
        (mul_le_mul_of_nonneg_right (ha e) (hev0 _))
    · rw [hk₀]
      exact le_of_eq (by ring)

section Bounds

variable {matter β plaq}
  {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
  (hL : IsStable Λ T matter β plaq L)

local notation "𝓗" => couplingHamiltonian Λ matter T a β plaq

local notation "E₀" => leastEnergy bM μ 𝓗

include hU hT hC0 hC ha₀ ha hplaq hw hL

/-- **The flux of a link in an eigenvector**, at every coupling and for every compact gauge group:
the distance of `Ψ` from the states with `E_e² ≤ C n²` on the link `e` is at most
`∏_{m ≤ j ≤ n} w / Δ_j(t - E₀) ‖Ψ‖`. The constants are the couplings at the link and the excitation
energy `t - E₀`; the size of the lattice does not enter. -/
theorem infDist_link_le {Ψ : StateSpace bM μ hD L} {t : ℝ}
    (hΨ : (Ψ, (t : ℂ) • Ψ) ∈ (closedOperator bM μ hD _ (hL.hamiltonian a)).graph) (e : E)
    {m : ℕ} (N : ℕ) (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < linkCost (a₀ * C) w (t - E₀) j) :
    Metric.infDist Ψ (toStateSpace bM μ hD L '' {x : L | x.val ∈
        energyCutoff ((system Λ matter).linkEmb e (casimir T)) (C * N ^ 2)}) ≤
      (∏ j ∈ Finset.Ico m (N + 1), w / linkCost (a₀ * C) w (t - E₀) j) * ‖Ψ‖ := by
  classical
  obtain ⟨κ, b, ev, hb, hev, -, -, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  obtain ⟨W, hW, hgr⟩ := exists_unitary_coefficients bM μ (hD := hD) hU hT
    (fun e ↦ ha₀.trans_le (ha e)) hb hL
  obtain ⟨Φ, rfl⟩ := W.surjective Ψ
  rw [← map_smul, hgr] at hΨ
  have hlink := linkEmb_casimir_productBasis Λ matter bM hev e
  have hp : ∀ q : (∀ v, κM v) × (E → κ), ev (q.2 e) ≤ C * N ^ 2 ↔
      casimirHeight C (ev (q.2 e)) ≤ N := fun q ↦ (casimirHeight_le_iff hC0).symm
  have hcost : ∀ j : ℕ, E₀ + (a₀ * C * j ^ 2 - 2 * w) - t = linkCost (a₀ * C) w (t - E₀) j :=
    fun j ↦ by rw [linkCost]; ring
  have h1 := (h e).norm_sub_starProjection_le hΨ (m := m) N fun j hj ↦ by
    have := hm j hj
    rw [← hcost] at this
    linarith
  simp only [hcost] at h1
  rw [energyCutoff_eq_cutoffSpan (b := productBasis bM fun _ : E ↦ b)
    (ω := fun q ↦ ev (q.2 e)) hlink, W.norm_map]
  simp only [hp]
  refine (infDist_le_norm_sub_starProjection (fun x hx ↦ ?_) W hW Φ).trans h1
  have h2 := cutoffEnd_mem_of_diagonal (L := L) (b := productBasis bM fun _ : E ↦ b)
    (ω := fun q ↦ ev (q.2 e)) hlink (hL.link e) (· ≤ C * N ^ 2) x hx
  rwa [LinearMap.congr_fun (cutoffEnd_congr hp) x] at h2

/-- **The weight of an eigenvector outside a cutoff on all links**: the square of the distance of
`Ψ` from the states with `E_e² ≤ C n²` for every `e` is at most the number of links times the square
of the bound for one link. -/
theorem infDist_cutoffStates_sq_le {Ψ : StateSpace bM μ hD L} {t : ℝ}
    (hΨ : (Ψ, (t : ℂ) • Ψ) ∈ (closedOperator bM μ hD _ (hL.hamiltonian a)).graph)
    {m : ℕ} (N : ℕ) (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < linkCost (a₀ * C) w (t - E₀) j) :
    Metric.infDist Ψ (toStateSpace bM μ hD L '' {x : L | x.val ∈
        cutoffStates E MM (casimirCutoff T (C * N ^ 2))}) ^ 2 ≤
      Fintype.card E *
        ((∏ j ∈ Finset.Ico m (N + 1), w / linkCost (a₀ * C) w (t - E₀) j) * ‖Ψ‖) ^ 2 := by
  classical
  obtain ⟨κ, b, ev, hb, hev, -, -, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  obtain ⟨W, hW, hgr⟩ := exists_unitary_coefficients bM μ (hD := hD) hU hT
    (fun e ↦ ha₀.trans_le (ha e)) hb hL
  obtain ⟨Φ, rfl⟩ := W.surjective Ψ
  rw [← map_smul, hgr] at hΨ
  have hcost : ∀ j : ℕ, E₀ + (a₀ * C * j ^ 2 - 2 * w) - t = linkCost (a₀ * C) w (t - E₀) j :=
    fun j ↦ by rw [linkCost]; ring
  have h1 := HasTailEnergy.norm_sub_starProjection_forall_sq_le h hΨ (m := m) N fun j hj ↦ by
    have := hm j hj
    rw [← hcost] at this
    linarith
  simp only [hcost] at h1
  rw [cutoffStates_eq_height bM hC0 hev, W.norm_map]
  exact (pow_le_pow_left₀ Metric.infDist_nonneg (infDist_le_norm_sub_starProjection
    (cutoffEnd_height_mem bM hC0 hev hL N) W hW Φ) 2).trans h1

/-- A product estimate that keeps the lost weight below one guarantees
the existence of the truncated level, together with a two-sided bound on it. -/
theorem minMaxValue_cutoff_mem_card (hD : Continuous D) {m N k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 L k).Nonempty)
    (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < linkCost (a₀ * C) w (minMaxValue bM μ 𝓗 L k - E₀) j) :
    let t := minMaxValue bM μ 𝓗 L k
    let θ := fun N : ℕ ↦ ∏ j ∈ Finset.Ico m N, w / linkCost (a₀ * C) w (t - E₀) j
    Fintype.card E * θ (N + 1) ^ 2 < 1 →
    (rayleighBounds bM μ 𝓗 (L ⊓ cutoffStates E MM (casimirCutoff T (C * N ^ 2))) k).Nonempty ∧
      minMaxValue bM μ 𝓗 (L ⊓ cutoffStates E MM (casimirCutoff T (C * N ^ 2))) k ∈
        Set.Icc t (t + Fintype.card E * ((t - E₀) * θ (N + 1) ^ 2 + 2 * w * θ N * θ (N + 1)) /
        (1 - Fintype.card E * θ (N + 1) ^ 2)) := by
  classical
  intro t θ hN
  obtain ⟨κ, b, ev, hb, hev, hfin, hE, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  have hcost : ∀ j : ℕ, E₀ + (a₀ * C * j ^ 2 - 2 * w) - t = linkCost (a₀ * C) w (t - E₀) j :=
    fun j ↦ by rw [linkCost]; ring
  have hval : ∀ L', minMaxValue bM μ 𝓗 L' k =
      minMaxValueOn (productBasis bM fun _ : E ↦ b) 𝓗 L' k := fun L' ↦ by
    rw [minMaxValue, rayleighBounds_eq bM μ hD hU hb, minMaxValueOn]
  have ht : t = minMaxValueOn (productBasis bM fun _ : E ↦ b) 𝓗 L k := hval L
  have h1 := HasTailEnergy.minMaxValueOn_cutoff_forall_mem h hE (hL.hamiltonian a)
    (exists_finite_cutoff bM hev hL hfin) (k := k) (m := m) (n := N)
    (cutoffEnd_height_mem bM hC0 hev hL N) (rayleighBounds_eq bM μ hD hU hb _ L k ▸ hne)
    fun j hj ↦ by
      have := hm j hj
      rw [← ht]
      change 0 < linkCost (a₀ * C) w (t - E₀) j at this
      rw [← hcost] at this
      linarith
  rw [← ht] at h1
  simp only [hcost] at h1
  rw [rayleighBounds_eq bM μ hD hU hb, hval, cutoffStates_eq_height bM hC0 hev]
  exact h1 hN

/-- **The error of the cutoff `E_e² ≤ C n²` is proportional to the number of links**, with a factor
that does not depend on the lattice: with `θ_n = ∏_{m ≤ j < n} w / Δ_j(μ_k - E₀)`, if
`|E| θ_{n+1}² < 1`, the `k`-th eigenvalue at the cutoff is at most
`μ_k + |E| ((μ_k - E₀) θ_{n+1}² + 2 w θ_n θ_{n+1}) / (1 - |E| θ_{n+1}²)`. -/
theorem minMaxValue_cutoff_le_card (hD : Continuous D) {m N k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 L k).Nonempty)
    (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < linkCost (a₀ * C) w (minMaxValue bM μ 𝓗 L k - E₀) j) :
    let t := minMaxValue bM μ 𝓗 L k
    let θ := fun N : ℕ ↦ ∏ j ∈ Finset.Ico m N, w / linkCost (a₀ * C) w (t - E₀) j
    Fintype.card E * θ (N + 1) ^ 2 < 1 →
    minMaxValue bM μ 𝓗 (L ⊓ cutoffStates E MM (casimirCutoff T (C * N ^ 2))) k ≤
      t + Fintype.card E * ((t - E₀) * θ (N + 1) ^ 2 + 2 * w * θ N * θ (N + 1)) /
        (1 - Fintype.card E * θ (N + 1) ^ 2) := by
  intro t θ hN
  exact (minMaxValue_cutoff_mem_card bM μ hU hT hC0 hC ha₀ ha hplaq hw hL hD hne hm hN).2.2

/-- The eigenvalue of a nonzero eigenvector is at least the least energy on all states. -/
theorem leastEnergy_le_of_mem_graph {Ψ : StateSpace bM μ hD L} {t : ℝ}
    (hΨ : (Ψ, (t : ℂ) • Ψ) ∈ (closedOperator bM μ hD _ (hL.hamiltonian a)).graph) (h0 : Ψ ≠ 0) :
    E₀ ≤ t := by
  obtain ⟨κ, b, ev, hb, hev, -, hE, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  obtain ⟨W, hW, hgr⟩ := exists_unitary_coefficients bM μ (hD := hD) hU hT
    (fun e ↦ ha₀.trans_le (ha e)) hb hL
  obtain ⟨Φ, rfl⟩ := W.surjective Ψ
  rw [← map_smul, hgr] at hΨ
  exact le_of_mem_closure_graph hE hΨ fun h ↦ h0 (by rw [h, map_zero])

omit hL in
/-- The least energy on all states is at most every eigenvalue on a space of states. -/
theorem leastEnergy_le_minMaxValue (hD : Continuous D)
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) {k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 L k).Nonempty) : E₀ ≤ minMaxValue bM μ 𝓗 L k := by
  obtain ⟨κ, b, ev, hb, hev, -, hE, h⟩ :=
    exists_basis_hasTailEnergy bM μ (hD := hD) hU matter β plaq hT hC0 hC ha₀ ha hplaq hw
  rw [minMaxValue]
  rw [rayleighBounds_eq bM μ hD hU hb] at hne ⊢
  exact le_csInf hne fun e he ↦ le_of_mem_minMaxBoundsOn_of_forall hE he

end Bounds

end Tail

/-- **A cutoff that grows like `log |E| / log log |E|` suffices**, for every compact gauge group and
at every coupling. Let the group, its representation `D`, a lower bound `a₀ > 0` of the electric
couplings, a bound `w` for `Σ_{p ∋ e} 2 N |β_p|`, a bound `B` for the excitation energy and `ε > 0`
be given. There is an `N₀` such that on every finite lattice with at least `N₀` links, with
arbitrary matter at the vertices, on every space `L` of states preserved by the electric energies of
the links and the magnetic term, for example the gauge-invariant states, and for every cutoff
`E_e² ≤ C n²` with `n ≥ log |E| / log log |E|`:

* the square of the distance of an eigenvector `Ψ` with energy at most `E₀ + B` from the states of
  the cutoff is at most `ε ‖Ψ‖²`;
* the eigenvalues `μ_k ≤ E₀ + B` satisfy `μ_k(n) ≤ μ_k + ε`. -/
theorem exists_card_cutoff_le {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {C : ℝ} (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {a₀ w B ε : ℝ} (ha₀ : 0 < a₀) (hw0 : 0 ≤ w)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ (V : Type u) (E : Type v) (P : Type w') [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
      (MM : V → Type x) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] (κM : V → Type y)
      [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
      (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (a : E → ℝ) (β : P → ℂ)
      (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)))
      (hL : IsStable Λ T matter β plaq L),
      (∀ e, a₀ ≤ a e) → (∀ p, (plaq p).2.linkList.Nodup) →
      (∀ e, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w) →
      N₀ ≤ Fintype.card E →
      ∀ N : ℕ, log (Fintype.card E) / log (log (Fintype.card E)) ≤ N →
        let H := couplingHamiltonian Λ matter T a β plaq
        (∀ (Ψ : StateSpace bM μ hD L) (t : ℝ),
          (Ψ, (t : ℂ) • Ψ) ∈ (closedOperator bM μ hD H (hL.hamiltonian a)).graph →
          t ≤ leastEnergy bM μ H + B →
          Metric.infDist Ψ (toStateSpace bM μ hD L '' {x : L | x.val ∈
            cutoffStates E MM (casimirCutoff T (C * N ^ 2))}) ^ 2 ≤ ε * ‖Ψ‖ ^ 2) ∧
        ∀ k, (rayleighBounds bM μ H L k).Nonempty →
          minMaxValue bM μ H L k ≤ leastEnergy bM μ H + B →
          minMaxValue bM μ H (L ⊓ cutoffStates E MM (casimirCutoff T (C * N ^ 2))) k ≤
            minMaxValue bM μ H L k + ε := by
  have hA : 0 < a₀ * C := by positivity
  -- the energy of a flux grows at least linearly
  have hgrow : ∀ᶠ j : ℕ in atTop, a₀ * C * ((j : ℝ) + 1) + B ≤ a₀ * C * (j : ℝ) ^ 2 - 2 * w := by
    have h1 : Tendsto (fun j : ℕ ↦ a₀ * C * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hA
    filter_upwards [h1.eventually_ge_atTop (a₀ * C + B + 2 * w),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with j hj hj2
    nlinarith [mul_nonneg (mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ j)) (sub_nonneg.2 hj2)]
  obtain ⟨m, hm, h⟩ := exists_eventually_cutoffError_le hw0 hB hA hgrow hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨N₀, fun V E P _ _ _ _ _ Λ plaq MM _ _ κM _ bM matter a β L hL ha hplaq hw hN N hn ↦
    ⟨fun Ψ t hΨ h2 ↦ ?_, fun k hne h2 ↦ ?_⟩⟩
  · by_cases h0 : Ψ = 0
    · have h3 : (0 : StateSpace bM μ hD L) ∈ toStateSpace bM μ hD L '' {x : L | x.val ∈
          cutoffStates E MM (casimirCutoff T (C * N ^ 2))} :=
        ⟨0, Submodule.zero_mem (cutoffStates E MM (casimirCutoff T (C * N ^ 2))), map_zero _⟩
      rw [h0, Metric.infDist_zero_of_mem h3]
      simp
    have h1 := leastEnergy_le_of_mem_graph bM μ hU hT hC0 hC ha₀ ha hplaq hw hL hΨ h0
    obtain ⟨-, h3, -⟩ := hN₀ _ hN N hn _ (sub_nonneg.2 h1) (by linarith)
    refine (infDist_cutoffStates_sq_le bM μ hU hT hC0 hC ha₀ ha hplaq hw hL hΨ (m := m) N
      fun j hj ↦ ?_).trans ?_
    · have := hm j (Finset.mem_Ico.1 hj).1
      rw [linkCost]; linarith
    · rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  · have h1 := leastEnergy_le_minMaxValue bM μ hU hT hC0 hC ha₀ ha hplaq hw hD L hne
    obtain ⟨h3, -, h4⟩ := hN₀ _ hN N hn _ (sub_nonneg.2 h1) (by linarith)
    refine (minMaxValue_cutoff_le_card bM μ hU hT hC0 hC ha₀ ha hplaq hw hL hD (m := m) hne
      (fun j hj ↦ ?_) h3).trans (add_le_add_right h4 _)
    have := hm j (Finset.mem_Ico.1 hj).1
    rw [linkCost]; linarith

end YangMills

end LGT

end
