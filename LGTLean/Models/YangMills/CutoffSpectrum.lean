/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StrongCoupling
import LGTLean.Models.YangMills.HilbertSpace
import LGTLean.Models.YangMills.PhysicalSpace
import LGTLean.Net.CutoffHeight
import LGTLean.Realization.CasimirCutoff
import LGTLean.Rep.CutoffPhysical

/-!
# The spectrum of a truncated lattice gauge theory with a compact gauge group

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e > 0`, be the Hamiltonian of a lattice
gauge theory with a compact gauge group on a finite lattice, with arbitrary matter at the vertices,
for example static charges. The states with `E_e² ≤ r` on every link form the space
`LGT.YangMills.cutoffStates E MM (casimirCutoff T r)` of finite dimension. Let `μ_k` be the `k`-th
min–max value of `H` on the gauge-invariant states, `μ_k(r)` its value on the gauge-invariant states
of the cutoff, which is the `k`-th eigenvalue of a Hermitian matrix, and `v = Σ_p 2 N |β_p|`.

* `μ_k ≤ μ_k(r')` and `μ_k(r') ≤ μ_k(r)` for `r ≤ r'`
  (`LGT.YangMills.minMaxValue_le_cutoff`, `LGT.YangMills.minMaxValue_cutoff_anti`).
* `μ_k(r) → μ_k` for `r → ∞`, and the gap of the truncated theory converges to the gap of the theory
  without a truncation, at every coupling (`LGT.YangMills.tendsto_minMaxValue_cutoff`,
  `LGT.YangMills.tendsto_gap_cutoff`).
* If `a_e ≥ a₀ ≥ 0` and `a₀ r > v + μ_k`, then `μ_k(r) ≤ μ_k + v² / (a₀ r - v - μ_k)`
  (`LGT.YangMills.minMaxValue_cutoff_le`).
* If no plaquette uses a link twice and the matrix entries of `U` have the electric energy `C`, the
  gap at the cutoff `E_e² ≤ C N²` converges faster than every geometric sequence in `N`
  (`LGT.YangMills.tendsto_pow_mul_gap_cutoff`). The reason is that a link variable raises `√(E²)`
  by at most `√C`, for every compact group (`LGT.RepFunctions.mul_mem_casimirCutoff`).

At strong coupling the mass gap and linear confinement hold with the same constants at every
gauge-invariant cutoff: `LGTLean/Models/YangMills/CutoffStrongCoupling.lean`.

The statements are about a finite lattice of fixed spacing, not about the continuum theory.

Source of the Hamiltonian: arXiv:1503.02312v2, `eq:KS_Ham` (line 699); of the truncation by the
electric energy: arXiv:1409.3085v2, lines 569–573. The convergence and the errors are ours.
-/

open Matrix ManyBody MeasureTheory Filter
open scoped TensorProduct Topology

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-! ### The cutoff in an eigenbasis -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [∀ v, Fintype (κM v)] in
/-- In the product basis of an eigenbasis of the electric energy of a link, the states of the cutoff
are the combinations of the basis states with `E_e² ≤ r` on every link. -/
theorem cutoffStates_casimirCutoff_eq [Finite V] [Finite E] {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (r : ℝ) :
    cutoffStates E MM (casimirCutoff T r) =
      cutoffSpan (productBasis bM fun _ : E ↦ b) fun q ↦ ∀ e, ev (q.2 e) ≤ r := by
  classical
  have := Fintype.ofFinite E
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · refine cutoffStates_induction (fun _ _ ↦ add_mem) (fun m f hf ↦ ?_) hx
    refine mem_cutoffSpan.2 fun q hq e ↦ ?_
    have h1 : (productBasis bM fun _ : E ↦ b).repr (m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f) q =
        (Basis.piTensorProduct bM).repr m q.1 * ∏ e, b.repr (f e) (q.2 e) := by
      obtain ⟨q1, q2⟩ := q
      rw [productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
        Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, mul_comm]
    rw [h1] at hq
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hq) e (Finset.mem_univ e)
    have h3 := hf e
    rw [casimirCutoff_eq_cutoffSpan hev] at h3
    exact mem_cutoffSpan.1 h3 _ h2
  · rw [← (productBasis bM fun _ : E ↦ b).linearCombination_repr x,
      Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
    rw [productBasis_apply]
    exact tmul_tprod_mem_cutoffStates _ fun e ↦ mem_casimirCutoff_of_eq
      (mem_cutoffSpan.1 hx q (Finsupp.mem_support_iff.1 hq) e) (hev _)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) [DecidableEq ι]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The term of a plaquette in the magnetic Hamiltonian. -/
def loopTerm (p : P) : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  β p • (system Λ matter).wilsonLoop (plaq p).2 +
    star (β p) • (system Λ matter).wilsonLoop (plaq p).2.reverse

omit [DecidableEq E] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
theorem norm_toL2_productBasis {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ‖toL2 (productBasis bM fun _ : E ↦ b) x‖ = ‖stateL2 bM μ hD x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← re_basisInner_self, ← latticeInner_eq_basisInner bM μ hD hU hb, ← inner_stateL2 bM μ hD,
    inner_self_eq_norm_sq_to_K]
  norm_cast

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
/-- **The Hamiltonian is diagonal up to the bounded symmetric terms of the plaquettes** in every
orthonormal eigenbasis of the electric energy of a link. -/
theorem isDiagonalAddTerms_couplingHamiltonian {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    {ev : κ → ℝ} (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (a : E → ℝ) :
    IsDiagonalAddTerms (productBasis bM fun _ : E ↦ b) (couplingHamiltonian Λ matter T a β plaq)
      (fun q ↦ ∑ e, a e * ev (q.2 e)) (loopTerm matter β plaq)
      fun p ↦ 2 * ‖β p‖ * Fintype.card n := by
  refine ⟨fun q ↦ ?_, fun p ↦ by positivity, fun p x ↦ ?_, fun p x y ↦ ?_⟩
  · rw [couplingHamiltonian, LinearMap.add_apply, LinearMap.sum_apply,
      electric_link_productBasis bM Λ matter hev a]
    rfl
  · rw [norm_toL2_productBasis bM μ hD hU hb, norm_toL2_productBasis bM μ hD hU hb]
    have h := norm_stateL2_magnetic_le bM μ hD matter hU (P := Unit) (fun _ ↦ β p)
      (fun _ ↦ plaq p) x
    simpa [magnetic, loopTerm] using h
  · exact ((isAdjoint_wilsonLoop bM μ hD hU Λ matter hb (plaq p).2).smul (β p)).add_self x y

omit [MeasurableSpace G] [BorelSpace G] in
include hD hU in
/-- Finitely many vectors of an eigenbasis have an electric energy below a given level. -/
theorem finite_setOf_casimir_le {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    (hT : IsColourBasis T) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (r : ℝ) :
    {k | ev k ≤ r}.Finite := by
  obtain ⟨W, hW, hWr⟩ := exists_finiteDimensional_casimir_le hD hU hT r
  have hli : LinearIndependent ℂ fun k : {k | ev k ≤ r} ↦
      (⟨b k, hWr _ _ k.property (hev k)⟩ : W) :=
    LinearIndependent.of_comp W.subtype (b.linearIndependent.comp _ Subtype.val_injective)
  exact Set.finite_coe_iff.1 hli.finite

omit [Fintype V] [∀ v, Fintype (κM v)] in
include hU in
/-- **An orthonormal eigenbasis of the electric energy** in which the Hamiltonian is diagonal up to
the bounded symmetric terms of the plaquettes. -/
theorem exists_basis_isDiagonalAddTerms [Finite V] [∀ v, Finite (κM v)] (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) ∧ (∀ k, 0 ≤ ev k) ∧
      (∀ r, {k | ev k ≤ r}.Finite) ∧ ∀ a : E → ℝ,
      IsDiagonalAddTerms (productBasis bM fun _ : E ↦ b)
        (couplingHamiltonian Λ matter T a β plaq) (fun q ↦ ∑ e, a e * ev (q.2 e))
        (loopTerm matter β plaq) fun p ↦ 2 * ‖β p‖ * Fintype.card n := by
  classical
  have := Fintype.ofFinite V
  have := fun v ↦ Fintype.ofFinite (κM v)
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨κ, b, ev, hb, hev⟩ := exists_haar_eigenbasis μ hD hU hTh
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
    rw [hb, hev, map_smul, basisInner_basis] at h1
    simpa using h1
  rw [casimir_eq_casimir hT hT'] at hev
  exact ⟨κ, b, ev, hb, hev, hev0, finite_setOf_casimir_le hD hU hT hev,
    isDiagonalAddTerms_couplingHamiltonian bM μ hD hU matter β plaq hb hev⟩

omit [DecidableEq V] [DecidableEq E] [Fintype V] [∀ v, Fintype (κM v)] in
/-- Finitely many basis states have an electric energy below a given level. -/
theorem finite_sum_mul_le [Finite V] [∀ v, Finite (κM v)] {κ : Type*} {ev : κ → ℝ}
    (hev0 : ∀ k, 0 ≤ ev k) (hfin : ∀ r, {k | ev k ≤ r}.Finite) (ha : ∀ e, 0 < a e) (r : ℝ) :
    {q : (∀ v, κM v) × (E → κ) | ∑ e, a e * ev (q.2 e) ≤ r}.Finite := by
  refine (Set.finite_univ.prod (Set.Finite.pi' fun e ↦ hfin (r / a e))).subset fun q hq ↦ ?_
  refine ⟨Set.mem_univ _, fun e ↦ ?_⟩
  have h1 : a e * ev (q.2 e) ≤ ∑ e, a e * ev (q.2 e) :=
    Finset.single_le_sum (f := fun e ↦ a e * ev (q.2 e))
      (fun e _ ↦ mul_nonneg (ha e).le (hev0 _)) (Finset.mem_univ e)
  change ev (q.2 e) ≤ r / a e
  rw [le_div_iff₀ (ha e), mul_comm]
  exact h1.trans hq

/-! ### Monotonicity, convergence and the error -/

section Convergence

variable {μ matter β plaq} (hT : IsColourBasis T)

local notation "𝓗" => couplingHamiltonian Λ matter T a β plaq

local notation "𝓢" => GaugeSystem.physical (system Λ matter)

local notation "𝓢[" r "]" => 𝓢 ⊓ cutoffStates E MM (casimirCutoff T r)

variable {bM}

include hD hU hT

/-- The Rayleigh bounds are bounded below, on every space of states. -/
theorem bddBelow_rayleighBounds_of_nonneg (ha : ∀ e, 0 ≤ a e)
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (k : ℕ) :
    BddBelow (rayleighBounds bM μ 𝓗 L k) := by
  obtain ⟨κ, b, ev, hb, -, hev0, -, h⟩ :=
    exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
  rw [rayleighBounds_eq bM μ hD hU hb]
  exact (h a).bddBelow_minMaxBoundsOn (m := 0)
    (fun q ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev0 _)) L k

/-- **The truncated eigenvalues are at least the eigenvalues.** -/
theorem minMaxValue_le_cutoff (ha : ∀ e, 0 ≤ a e) {r : ℝ} {k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 𝓢[r] k).Nonempty) :
    minMaxValue bM μ 𝓗 𝓢 k ≤ minMaxValue bM μ 𝓗 𝓢[r] k :=
  csInf_le_csInf (bddBelow_rayleighBounds_of_nonneg hD hU hT ha _ k) hne
    (rayleighBounds_mono inf_le_left)

/-- **The truncated eigenvalues decrease when the cutoff is raised.** -/
theorem minMaxValue_cutoff_anti (ha : ∀ e, 0 ≤ a e) {r r' : ℝ} (hr : r ≤ r') {k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 𝓢[r] k).Nonempty) :
    minMaxValue bM μ 𝓗 𝓢[r'] k ≤ minMaxValue bM μ 𝓗 𝓢[r] k :=
  csInf_le_csInf (bddBelow_rayleighBounds_of_nonneg hD hU hT ha _ k) hne
    (rayleighBounds_mono (inf_le_inf_left _ (cutoffStates_mono (casimirCutoff_mono T hr))))

variable (bM μ matter β plaq) in
/-- **The spectrum of the truncated theory converges to that of the theory without a truncation**,
for every compact gauge group, at every coupling, on the gauge-invariant states with arbitrary
matter at the vertices. -/
theorem tendsto_minMaxValue_cutoff (ha : ∀ e, 0 ≤ a e) (k : ℕ) :
    Tendsto (fun r : ℝ ↦ minMaxValue bM μ 𝓗 𝓢[r] k) atTop (𝓝 (minMaxValue bM μ 𝓗 𝓢 k)) := by
  obtain ⟨κ, b, ev, hb, hev, hev0, -, h⟩ :=
    exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
  simp only [minMaxValue, rayleighBounds_eq bM μ hD hU hb, cutoffStates_casimirCutoff_eq bM hev]
  refine tendsto_minMaxValueOn_cutoff ((h a).bddBelow_minMaxBoundsOn (m := 0)
    (fun q ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e) (hev0 _)) _ k) fun q ↦ ?_
  exact eventually_all.2 fun e ↦ eventually_ge_atTop (ev (q.2 e))

variable (bM μ matter β plaq) in
/-- **The gap of the truncated theory converges to the gap of the theory without a truncation**, for
every compact gauge group and at every coupling. -/
theorem tendsto_gap_cutoff (ha : ∀ e, 0 ≤ a e) :
    Tendsto (fun r : ℝ ↦ minMaxValue bM μ 𝓗 𝓢[r] 1 - minMaxValue bM μ 𝓗 𝓢[r] 0) atTop
      (𝓝 (minMaxValue bM μ 𝓗 𝓢 1 - minMaxValue bM μ 𝓗 𝓢 0)) :=
  (tendsto_minMaxValue_cutoff bM μ hD hU matter β plaq hT ha 1).sub
    (tendsto_minMaxValue_cutoff bM μ hD hU matter β plaq hT ha 0)

/-- **The error of the cutoff `E_e² ≤ r`**: let `v = Σ_p 2 N |β_p|` and `a_e ≥ a₀ ≥ 0`. If
`a₀ r > v + μ_k`, the `k`-th eigenvalue of the truncated theory is at most
`μ_k + v² / (a₀ r - v - μ_k)`. -/
theorem minMaxValue_cutoff_le {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha : ∀ e, a₀ ≤ a e) {r : ℝ} {k : ℕ}
    (hne : (rayleighBounds bM μ 𝓗 𝓢 k).Nonempty)
    (hr : ∑ p, 2 * ‖β p‖ * Fintype.card n + minMaxValue bM μ 𝓗 𝓢 k < a₀ * r) :
    minMaxValue bM μ 𝓗 𝓢[r] k ≤ minMaxValue bM μ 𝓗 𝓢 k +
      (∑ p, 2 * ‖β p‖ * Fintype.card n) ^ 2 /
        (a₀ * r - ∑ p, 2 * ‖β p‖ * Fintype.card n - minMaxValue bM μ 𝓗 𝓢 k) := by
  classical
  obtain ⟨κ, b, ev, hb, hev, hev0, -, h⟩ :=
    exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
  simp only [minMaxValue, rayleighBounds_eq bM μ hD hU hb, cutoffStates_casimirCutoff_eq bM hev]
    at hne hr ⊢
  have hnn : ∀ (q : (∀ v, κM v) × (E → κ)) (e : E), 0 ≤ a e * ev (q.2 e) := fun q e ↦
    mul_nonneg (ha₀.trans (ha e)) (hev0 _)
  refine (h a).minMaxValueOn_cutoff_le (m := 0) (fun q ↦ Finset.sum_nonneg fun e _ ↦ hnn q e)
    (p := fun q ↦ ∀ e, ev (q.2 e) ≤ r) (fun q hq ↦ ?_) ?_ hne hr
  · obtain ⟨e, he⟩ := not_forall.1 hq
    refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦ a e * ev (q.2 e))
      (fun e _ ↦ hnn q e) (Finset.mem_univ e))
    exact (mul_le_mul_of_nonneg_left (not_le.1 he).le ha₀).trans
      (mul_le_mul_of_nonneg_right (ha e) (hev0 _))
  · exact GaugeSystem.cutoffEnd_mem_physical Λ (fun _ : E ↦ gaugeLink D) matter bM (fun _ ↦ b)
      (A := fun _ ↦ casimir T) (fun _ ↦ casimir_mem_invariants hT) (ev := fun _ ↦ ev)
      (fun _ ↦ hev) (fun _ t ↦ t ≤ r)

end Convergence

/-! ### Decay faster than every geometric sequence -/

section Decay

variable {C : ℝ} (hT : IsColourBasis T)

/-- The largest height `⌈√(E_e²/C)⌉` of the links. -/
def maxHeight {κ : Type*} (C : ℝ) (ev : κ → ℝ) (q : (∀ v, κM v) × (E → κ)) : ℕ :=
  Finset.univ.sup fun e ↦ casimirHeight C (ev (q.2 e))

omit [DecidableEq V] [DecidableEq E] [Fintype V] [∀ v, Fintype (κM v)] in
theorem maxHeight_le_iff {κ : Type*} (hC : 0 < C) {ev : κ → ℝ} {q : (∀ v, κM v) × (E → κ)}
    {N : ℕ} : maxHeight C ev q ≤ N ↔ ∀ e, ev (q.2 e) ≤ C * N ^ 2 := by
  simp [maxHeight, Finset.sup_le_iff, casimirHeight_le_iff hC]

omit [Fintype V] [∀ v, Fintype (κM v)] [MeasurableSpace G] [BorelSpace G] in
include hD hU hT in
/-- **A Wilson loop raises the largest height by at most one**, if it uses no link twice. -/
theorem raisesBy_wilsonLoop_maxHeight [Finite V] (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {x : V} {p : Λ.Path x x}
    (hp : p.linkList.Nodup) :
    RaisesBy (productBasis bM fun _ : E ↦ b) (maxHeight C ev) 1
      ((system Λ matter).wilsonLoop p) := fun k j hj ↦ by
  have hf : (system Λ matter).IsFluxHeight (productBasis bM fun _ : E ↦ b)
      fun e q ↦ casimirHeight C (ev (q.2 e)) :=
    GaugeSystem.isFluxHeight_tensor Λ (fun _ : E ↦ gaugeLink D) matter bM (fun _ ↦ b)
      (f := fun _ k ↦ casimirHeight C (ev k))
      (fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeff_mem_casimirCutoff hC i j))
      fun _ i j ↦ raisesBy_mul hD hU hT hC0 hev (coeffInv_mem_casimirCutoff hC i j)
  refine Finset.sup_le fun e _ ↦ (((hf.raisesBy_wilsonLoop e p).mono
    (List.nodup_iff_count_le_one.1 hp e)) k j hj).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.le_sup (f := fun e ↦ casimirHeight C (ev (k.2 e))) (Finset.mem_univ e)

include hD hU hT in
/-- **The gap at the cutoff `E_e² ≤ C N²` converges faster than every geometric sequence in `N`**,
for every compact gauge group and at every coupling, if no plaquette uses a link twice. Here
`C > 0` is the Casimir number of the representation of the link variable. -/
theorem tendsto_pow_mul_gap_cutoff (hC0 : 0 < C)
    (hC : ∑ a, (T a).val * (T a).val = (C : ℂ) • 1) (ha : ∀ e, 0 < a e)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (ρ : ℝ) :
    let H := couplingHamiltonian Λ matter T a β plaq
    let S := (system Λ matter).physical
    let W := fun N : ℕ ↦ S ⊓ cutoffStates E MM (casimirCutoff T (C * N ^ 2))
    Tendsto (fun N : ℕ ↦ ρ ^ N *
      ((minMaxValue bM μ H (W N) 1 - minMaxValue bM μ H (W N) 0) -
        (minMaxValue bM μ H S 1 - minMaxValue bM μ H S 0))) atTop (𝓝 0) := by
  classical
  intro H S W
  obtain ⟨κ, b, ev, hb, hev, hev0, hevfin, h⟩ :=
    exists_basis_isDiagonalAddTerms bM μ hD hU matter β plaq hT
  simp only [W, minMaxValue, rayleighBounds_eq bM μ hD hU hb, cutoffStates_casimirCutoff_eq bM hev,
    ← maxHeight_le_iff hC0]
  -- a positive lower bound of the couplings
  obtain ⟨a₀, ha₀, haa⟩ : ∃ a₀ > 0, ∀ e, a₀ ≤ a e := by
    rcases isEmpty_or_nonempty E with hE | hE
    · exact ⟨1, one_pos, fun e ↦ hE.elim e⟩
    · obtain ⟨e, he⟩ := Finite.exists_min a
      exact ⟨a e, ha e, he⟩
  have hnn : ∀ (q : (∀ v, κM v) × (E → κ)) (e : E), 0 ≤ a e * ev (q.2 e) := fun q e ↦
    mul_nonneg (ha e).le (hev0 _)
  refine (h a).tendsto_pow_mul_gap_sub (f := maxHeight C ev) (s := Finset.univ)
    ⟨fun p hp ↦ absurd (Finset.mem_univ p) hp, fun p _ ↦ ?_⟩ (finite_sum_mul_le hev0 hevfin ha)
    (couplingHamiltonian_mem_physical matter hT a β plaq) ?_
    (Λ := fun N : ℕ ↦ a₀ * C * N ^ 2) (fun N q hq ↦ ?_) ?_ (fun N ↦ ?_) 0 1 ρ
  · exact ((raisesBy_wilsonLoop_maxHeight bM hD hU matter hT hC0 hC hev (hplaq p)).smul _).add
      ((raisesBy_wilsonLoop_maxHeight bM hD hU matter hT hC0 hC hev (by
        rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hplaq p))).smul _)
  · exact fun x hx ↦ magnetic_mem_physical matter β plaq hx
  · have h1 := (maxHeight_le_iff hC0).not.1 (not_le.2 hq)
    obtain ⟨e, he⟩ := not_forall.1 h1
    refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦ a e * ev (q.2 e))
      (fun e _ ↦ hnn q e) (Finset.mem_univ e))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (not_le.1 he).le ha₀.le).trans
      (mul_le_mul_of_nonneg_right (haa e) (hev0 _))
  · exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  · intro x hx
    have h2 := GaugeSystem.cutoffEnd_mem_physical Λ (fun _ : E ↦ gaugeLink D) matter bM
      (fun _ ↦ b) (A := fun _ ↦ casimir T) (fun _ ↦ casimir_mem_invariants hT) (ev := fun _ ↦ ev)
      (fun _ ↦ hev) (fun _ t ↦ t ≤ C * N ^ 2) x hx
    rwa [LinearMap.congr_fun (cutoffEnd_congr fun q ↦ (maxHeight_le_iff hC0).symm) x] at h2

end Decay

end YangMills

end LGT

end
