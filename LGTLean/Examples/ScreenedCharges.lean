/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.MassiveBridge

/-!
# States with two screened charges on the sites of the lattice

`LGT.YangMills.exists_isCovariant_le_broken` constructs states with two static charges, each of them
screened by a dynamical fermion or hole, in the tensor product of the matter and the links. Here
they are transferred to the square-summable functions of the configurations of the sites
(`LGT.YangMills.MatterSites.exists_screened_family`): on any finite lattice at weak coupling of the
plaquettes and the hopping there are a lower bound `E₀` of the energies of all states with idle
factors in their idle states, and states with the transformation law of the two static charges and
an energy of at most `E₀` plus a number that does not depend on the distance of the charges.
-/

open Matrix ManyBody MeasureTheory Finset LGT.FluxTail LGT.LocalCutoff LGT.SiteVacuum
open scoped TensorProduct InnerProductSpace lp Kronecker

noncomputable section

universe u

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {m : V → ℝ}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type u} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  {o : κ} {f : κ → ℕ}

/-- The functions of the configurations with the idle factors in their idle states. -/
def idleStates (V E n : Type*) [Fintype n] (o : κ) : Set (ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  {y | ∀ k, y k ≠ 0 → k ∈ Set.range (modelConfig (V := V) (E := E) o (∅ : Finset n))}

/-- **States with two screened static charges**, on any finite lattice, with plaquettes. Let the
electric energy `a₀ c` of a link and the masses `|m_v|` be at least `Δ`, and let the hopping
amplitudes and the couplings of the plaquettes be small, `80 e z v ≤ Δ`. There is a lower bound `E₀`
of the energies of the states with idle factors in their idle states, such that for all static
charges at `x` and `y`, every vertex `x'` with a negative and `y'` with a positive mass, paths `p₁`
from `x` to `x'` and `p₂` from `y'` to `y`, and every `δ > 0` there is a family `Ψ_{ij}`, not all
zero, with the transformation law of a static quark at `x` and a static antiquark at `y` and

`∑ ⟨Ψ_{ij}, H Ψ_{ij}⟩ ≤ (E₀ + |m_{x'}| + |m_{y'}| + a₀ C (|p₁| + |p₂|) + 4 N τ + δ)
∑ ‖Ψ_{ij}‖²`,

with the sum `τ` of the hopping amplitudes at `x'` and `y'`. -/
theorem exists_screened_family [Nonempty n] (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    {a₀ C c Δ v : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) (hc : HasLinkGap T c)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (hΔ : 0 < Δ)
    (ha : Δ ≤ a₀ * c) (hm : ∀ x, Δ ≤ |m x|) (hv : 0 ≤ v)
    (hβ : ∀ p, Fintype.card n * ‖β p‖ ≤ v) (ht : ∀ e, Fintype.card n * ‖t e‖ ≤ v) {q z : ℕ}
    (hlen : ∀ p, (plaq p).2.length ≤ 4) (hq : ∀ e, #{p | e ∈ (plaq p).2.links} ≤ q)
    (hz : ∀ x, #{e | x = Λ.src e ∨ x = Λ.dst e} ≤ z) (hqz : q + 1 ≤ z)
    (hweak : 80 * Real.exp 1 * z * v ≤ Δ)
    (hC : ∑ i, (T i).val * (T i).val = (C : ℂ) • 1) (htr : ∀ i, (T i).val.trace = 0)
    (r : V ↪ ℕ) :
    ∃ E₀ : ℝ, IsFormBound (idleStates V E n o)
        (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v ν ↦ m v * ν.card)
        (∑ i, quarkTerm b Λ plaq β t r i) E₀ ∧
      ∀ {x y x' y' : V}, m x' < 0 → 0 < m y' → ∀ p₁ : Λ.Path x x', p₁.links.card = p₁.length →
        ∀ p₂ : Λ.Path y' y, p₂.links.card = p₂.length → ∀ {δ : ℝ}, 0 < δ →
        ∃ Ψ : n × n → ConfigL2 (E ⊕ V) (κ × Finset n),
          (∀ g k, gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) g (Ψ k) =
            ∑ j, ((D (g x)⁻¹)ᵀ ⊗ₖ D (g y)) j k • Ψ j) ∧
          (∀ k, Ψ k ∈ idleStates V E n o) ∧ (∀ k, (Function.support (Ψ k)).Finite) ∧
          0 < ∑ k, ‖Ψ k‖ ^ 2 ∧
          ∑ k, energyForm (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v ν ↦ m v * ν.card)
              (∑ i, quarkTerm b Λ plaq β t r i) (Ψ k) ≤
            (E₀ + (|m x'| + |m y'| + a₀ * C * (p₁.length + p₂.length) +
              2 * (2 * Fintype.card n * ∑ e with Λ.src e = x' ∨ Λ.dst e = x' ∨ Λ.src e = y' ∨
                Λ.dst e = y', ‖t e‖)) + δ) * ∑ k, ‖Ψ k‖ ^ 2 := by
  classical
  let _ := rankOrder r
  have hmat : (fun v ↦ massiveMatter D (m v)) = fun _ : V ↦ FermionFock.matter D :=
    funext fun v ↦ massiveMatter_eq_matter D hdet (m v)
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have henergy := energyForm_modelL2_massive (o := o) (Λ := Λ) (plaq := plaq) (β := β) (t := t)
    (a := fun _ ↦ a₀) (m := m) hT hdet hU hUl hb.casimir_eq r
  have hnorm := norm_modelL2_sq (V := V) (E := E) b (FermionFock.basis n) o ∅
  set E₀ := minMaxValue (fun _ ↦ FermionFock.basis n) μ
    (massiveHamiltonian hT β plaq t (fun _ ↦ a₀) m)
      (system Λ fun v ↦ massiveMatter D (m v)).physical 0 with hE₀
  have hK := isWeaklyCoupled_massive (hT := hT) (a := fun _ : E ↦ a₀) hc hΔ (fun _ ↦ ha) hm hv hβ ht
    hlen hq hz hqz hweak
  have ha₀ : 0 ≤ a₀ := (pos_of_mul_pos_left (hΔ.trans_le ha) hc.pos.le).le
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.pos.le.trans (hb.le_ev k hk)
  refine ⟨E₀, isFormBound_of_modelL2 (b := b) (bm := FermionFock.basis n) fun x ↦ ?_, ?_⟩
  · -- the lowest energy of the tensor product is a lower bound
    rw [henergy, hnorm, hE₀, (hK.minMaxValue_gap μ hD hU hT).1, minMaxValue,
      rayleighBounds_eq _ μ hD hU hb.haarInner_eq]
    obtain ⟨c₀, hc₀⟩ := exists_mul_le_fermionicHamiltonian (Λ := Λ)
      (K := massiveCouplings Λ hT (fun _ ↦ a₀) β plaq m t) μ hb.haarInner_eq hb.casimir_eq hev0
      (fun _ ↦ rfl) (fun _ ↦ ha₀) fun v ↦ isFermionSite_massiveMatter D (m v)
    exact minMaxValueOn_zero_mul_le (fun Ψ _ ↦ hc₀ Ψ) (Submodule.mem_top (x := x))
  · intro x y x' y' hx' hy' p₁ hp₁ p₂ hp₂ δ hδ
    obtain ⟨Φ, hΦ, hΦ0, hΦE⟩ := exists_isCovariant_le_broken (x := x) (y := y) (hT := hT) hb hc hΔ
      ha hm hv hβ ht hlen hq hz hqz hweak hC htr hx' hy' p₁ hp₁ p₂ hp₂ hδ
    refine ⟨fun k ↦ modelL2 b (FermionFock.basis n) o ∅ (Φ k), fun g k ↦ ?_, fun k k' hk' ↦ ?_,
      fun k ↦ ?_, ?_, ?_⟩
    · rw [gaugeL2_modelL2 hl hr hF.unitary]
      have h1 := hΦ g k
      rw [hmat] at h1
      rw [h1, map_sum]
      simp only [map_smul]
    · by_contra h0
      exact hk' (modelL2_apply_of_notMem b _ o ∅ _ h0)
    · exact (Finset.finite_toSet (modelMap b (FermionFock.basis n) o ∅ (Φ k)).support).subset
        fun z hz ↦ Finsupp.mem_support_iff.2 hz
    · simpa only [hnorm] using hΦ0
    · simpa only [hnorm, henergy, hoppingCost] using hΦE

end MatterSites

end YangMills

end LGT

end
