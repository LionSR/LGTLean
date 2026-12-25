/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionExpansion
import LGTLean.Models.YangMills.DegreeBasis
import LGTLean.Models.YangMills.FermionThermal
import LGTLean.Realization.CasimirCounting
import LGTLean.Reduction.ThermalState

/-!
# The thermal area law for a compact gauge group with fermions, without a cutoff

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions at the vertices of any
finite lattice, on all states, without a cutoff of the electric field.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_thermalState`). For all `a_e > 0`, `M_v ≥ 0`,
`β_p`, `t_e` and every inverse temperature `β₀ > 0` the Gibbs state of `H` exists, its entropy is
finite, and for every set `A` of vertices the mutual information between the region of `A` and its
complement satisfies

`I(A : Aᶜ) = S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ) ≤ 4 β₀ N B |∂A|`, `|β_p|, |t_e| ≤ B`,

`∂A` the plaquettes and hopping terms that act on both parts. For `SU(N)`
(`LGT.YangMills.exists_thermalState_specialUnitary`) this holds for every `g ≠ 0` and for masses of
either sign and any size, zero included, with `B = max (1/(2 g²), t₀)`.

**What is meant by the entropies.** The states are those of the links and the vertices, not only the
gauge-invariant ones, and the Gibbs state is that of `H` on this space. Every site carries an idle
factor (`LGTLean/Models/YangMills/MatterSites.lean`) with the energies `a₀ E²` and `Δ₀`, on which
the terms do not act; it is on one side of the cut. The region of `A` consists of the vertices of
`A` and the links that begin there, with the Jordan–Wigner order in which `A` comes first.

**What is not proved.** The bound grows as the temperature goes to zero; nothing is said about
ground states. For the Gibbs state on the gauge-invariant functions see
`LGTLean/Examples/CompactGroupPhysicalThermal.lean`.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

universe uκ um uV uE

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type uκ} {m : Type um} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P]

/-- **The conclusions of the thermal area law**, for the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` with the
Jordan–Wigner strings of the order `r` of the vertices, an inverse temperature `β₀` and a bound `B`
of the couplings: orthonormal vectors `ψ_k`, numbers `λ_k` and weights `p_k`, a partition function
`z`. -/
structure IsThermalFermionState (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (ev : κ → ℝ) (μ₀ : m) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))
    (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ) (plaq : P → Σ x : V, Λ.Path x x) (a : E → ℝ)
    (M : V → m → ℝ) (β : P → ℂ) (t : E → ℂ) (a₀ Δ₀ β₀ B : ℝ) {η : Type*}
    (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ) : Prop where
  /-- The vectors are orthonormal eigenvectors `H ψ_k = λ_k ψ_k` with the Gibbs weights
  `p_k = e^{-β₀ λ_k} / z`, `Σ_k p_k = 1`. -/
  thermal : IsThermalFamily (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
    (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam p z
  /-- They are complete. -/
  complete : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)
  /-- The entropy of the Gibbs state is finite. -/
  entropy_ne_top : ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) ≠ ⊤
  /-- **The thermal area law**: `S(ρ_A) + S(ρ_{Aᶜ}) ≤ S(ρ) + 4 β₀ N B |∂A|`. -/
  siteEntropy_add_le : ∀ A : Finset V,
    siteEntropy (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ) p (regionSites Λ A) +
        siteEntropy (IsFermionMatter.reorderedFamily b bm Λ matter τ r A ψ) p (regionSites Λ A)ᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) +
        ENNReal.ofReal (4 * β₀ * Fintype.card n * B * (crossingTerms plaq A).card)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}
  {μ₀ : m} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The partition function of a site is finite** at every inverse temperature. -/
theorem IsLinkBasis.summable_exp_siteWeight [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {a₀ Δ₀ β₀ : ℝ} (ha : ∀ e, 0 < a e) (ha₀ : 0 < a₀) (hβ₀ : 0 < β₀)
    (s : E ⊕ V) :
    Summable fun x : κ × m ↦ Real.exp (-(β₀ * siteWeight ev a a₀ Δ₀ μ₀ M s x)) := by
  have hw : 0 < electricWeight (V := V) a a₀ s := by
    rcases s with e | v
    exacts [ha e, ha₀]
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT (mul_pos hβ₀ hw)
  have h1 : Summable fun k ↦ Real.exp (-(β₀ * electricWeight (V := V) a a₀ s * ev k)) :=
    summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (hZ hb.haarInner_eq hb.casimir_eq)
  have h2 : Summable fun ν ↦ Real.exp (-(β₀ * matterWeight Δ₀ μ₀ M s ν)) :=
    Summable.of_finite
  refine (h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ (Real.exp_pos _).le).congr
    fun x ↦ ?_
  rw [← Real.exp_add, siteWeight]
  congr 1
  ring

/-- **The thermal area law for a compact gauge group with fermions on any finite lattice, at every
coupling and temperature and without a cutoff.** Let `a_e > 0`, let the energies `M_v` of the matter
be nonnegative, as they are after the addition of a constant, and let `|β_p|, |t_e| ≤ B`. For every
inverse temperature `β₀ > 0` the Gibbs state exists and has the properties of
`LGT.YangMills.IsThermalFermionState`: its entropy is finite, and the mutual information between the
region of any set `A` of vertices and its complement is at most `4 β₀ N B |∂A|`. There is no
hypothesis on a gap, on the size of the couplings or on the lattice. -/
theorem IsLinkBasis.exists_thermalState [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (hF : IsFermionMatter bm matter τ q)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {a₀ Δ₀ β₀ B : ℝ} (ha : ∀ e, 0 < a e)
    (ha₀ : 0 < a₀) (hΔ₀ : 0 ≤ Δ₀) (hM : ∀ v ν, 0 ≤ M v ν) (hβ₀ : 0 < β₀) (hβ : ∀ p, ‖β p‖ ≤ B)
    (ht : ∀ e, ‖t e‖ ≤ B) (r : V ↪ ℕ) :
    ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ),
      IsThermalFermionState b bm ev μ₀ Λ matter τ r plaq a M β t a₀ Δ₀ β₀ B ψ lam p z := by
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.le.trans (hb.le_ev k hk)
  have hu : ∀ (s : E ⊕ V) (x : κ × m), 0 ≤ siteWeight ev a a₀ Δ₀ μ₀ M s x := fun s x ↦ by
    refine add_nonneg (mul_nonneg ?_ (hev _)) ?_
    · rcases s with e | v
      exacts [(ha e).le, ha₀.le]
    · rcases s with e | v
      · simp only [matterWeight, Sum.elim_inl]
        split_ifs
        exacts [le_rfl, hΔ₀]
      · exact hM v _
  have hu' : ∀ k : E ⊕ V → κ × m, 0 ≤ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) := fun k ↦
    sum_nonneg fun s _ ↦ hu s _
  have hs : ∀ {β' : ℝ}, 0 < β' → Summable fun k : E ⊕ V → κ × m ↦
      Real.exp (-(β' * ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))) := fun hβ' ↦
    summable_exp_neg_sum fun s ↦ hb.summable_exp_siteWeight hT ha ha₀ hβ' s
  have hTs : IsSelfAdjoint (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) :=
    isSelfAdjoint_sum _ fun p _ ↦ hF.isSelfAdjoint hf r p
  have h0 : (⊤ : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))) ≠ ⊥ := by
    intro h1
    have h2 : (ketL2 fun _ ↦ (o, μ₀) : ConfigL2 (E ⊕ V) (κ × m)) ∈
        (⊥ : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))) := h1 ▸ Submodule.mem_top
    have h3 := orthonormal_ketL2.1 (fun _ : E ⊕ V ↦ (o, μ₀))
    rw [(Submodule.mem_bot ℂ).1 h2, norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨η, ψ, lam, p, z, h1, -, h2, -⟩ := exists_isThermalFamily hu' hβ₀ (hs hβ₀) hTs ⊤
    isClosed_univ h0 (fun _ _ ↦ Submodule.mem_top) fun _ _ _ _ _ ↦ Submodule.mem_top
  have h3 : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := fun x ↦ h2 x Submodule.mem_top
  exact ⟨η, ψ, lam, p, z,
    { thermal := h1
      complete := h3
      entropy_ne_top := h1.entropy_ne_top hu' hβ₀ (hs (half_pos hβ₀))
      siteEntropy_add_le := fun A ↦
        hF.thermal_siteEntropy_add_le hf r h1 h3 hu hβ₀ hβ ht A }⟩

end General

/-! ### `SU(N)` -/

section SpecialUnitary

variable {n : Type um} [Fintype n] [LinearOrder n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **The thermal area law for `SU(N)` with fermions on any finite lattice, at every coupling, mass
and temperature**, for every `N ≥ 2`. Let `g ≠ 0`, let the masses `m_v` be real numbers of either
sign, zero included, for example staggered ones, and let `|t_e| ≤ t₀`. For every inverse temperature
`β₀ > 0` the Hamiltonian `H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.) +
Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, up to a constant, has a Gibbs state with finite entropy, and the
mutual information between the region of any set `A` of vertices and its complement is at most
`4 β₀ N max (1/(2 g²), t₀) |∂A|`, with `∂A` the plaquettes and hopping terms across the cut. The
dimension of the lattice is arbitrary, and the bound does not depend on its size. -/
theorem exists_thermalState_specialUnitary (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)),
      ∀ {V : Type uV} {E : Type uE} {P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
        [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g t₀ β₀ : ℝ} {t : E → ℂ} {m : V → ℝ},
        g ≠ 0 → (∀ e, ‖t e‖ ≤ t₀) → 0 < β₀ → ∀ r : V ↪ ℕ,
        ∃ (η : Type (max um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ)
          (z : ℝ),
          IsThermalFermionState b (FermionFock.basis n) ev ∅ Λ
            (fun v ↦ holeMatter (specialUnitaryHom n) (m v)) (fun v ↦ holeParity n (m v)) r plaq
            (fun _ ↦ g ^ 2 / 2) (fun v s ↦ |m v| * s.card) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t
            (g ^ 2 / 2) 0 β₀ (max (1 / (2 * g ^ 2)) t₀) ψ lam p z := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT
    (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {V E P} _ _ _ _ _ {Λ plaq g t₀ β₀ t m} hg ht hβ₀ r ↦ ?_⟩
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  exact hb.exists_thermalState hT fundamentalCasimir_pos
    (isFermionMatter_hole specialUnitaryHom_mem_unitaryGroup m) hf.unitary (fun _ ↦ hg2) hg2 le_rfl
    (fun v s ↦ by positivity) hβ₀ (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) r

end SpecialUnitary

end YangMills

end LGT

end
