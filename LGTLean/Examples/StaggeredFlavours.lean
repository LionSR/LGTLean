/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpecialUnitaryPhysicalThermal
import LGTLean.Examples.TorusEveryGroup
import LGTLean.Realization.FlavourRepresentation

/-!
# `SU(N)` with several flavours of staggered quarks and a chemical potential

Let `H` be the Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, on a torus, without a cutoff of the
electric field, with the flavours `f ∈ F` of canonical fermions in the fundamental representation:

`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_v Σ_f ((-1)^v M_f - μ_f) ψ†_{vf} ψ_{vf} + Σ_e Σ_f (t_e ψ†_{xf} U_e ψ_{yf} + h.c.)`.

`M_f` is the staggered mass and `μ_f` the chemical potential of the flavour `f`; both may be
different for different flavours. A chemical potential is a shift of the masses, so the theorems for
masses with a period apply, with the period two. The amplitudes `t_e` have the period two, as the
staggered signs have.

* `LGT.YangMills.exists_fermionEntropy_le_torus_staggered`: the area law on the `L × L` torus, `L`
  even, for a gauge-invariant ground state **with a gap `Δ` on the gauge-invariant states. The gap
  is a hypothesis.** The gauge-invariant states have any number of fermions, so for a chemical
  potential inside a band of baryon states one expects no gap, and then the theorem is empty.
* `LGT.YangMills.exists_physicalThermalState_staggered`: the thermal area law on `(ℤ_L)^d`, `L`
  even, for the Gibbs state on the gauge-invariant states, **without any hypothesis on the state**.
  It is the grand canonical state with the chemical potentials `μ_f`.

Both are special cases of the theorems for masses `m_{vf}` of any period `ℓ`,
`LGT.YangMills.exists_fermionEntropy_le_torus_flavours` and
`LGT.YangMills.exists_physicalThermalState_flavours`.

**How the flavours enter.** The fermions have the modes `n × F`, on which the group acts by `D ⊗ 1`
(`LGTLean/Realization/FlavourRepresentation.lean`), and the theorems for an arbitrary compact matrix
group are applied to `D ⊗ 1`. The states of a link are the same functions on `SU(N)`. In the
normalization `tr(T_a T_b) = δ_{ab}/2` for `D ⊗ 1` the electric energy is `E²/N_f`, and the trace is
`N_f` times the trace, `N_f = |F|`. So the Hamiltonian `H` above has the couplings `N_f g²/2` and
`-1/(2 g² N_f)` in the statements below. `LGT.YangMills.IsLinkBasis.casimir_flavourSpace_symm` says
that `N_f ev k` is the eigenvalue of `E²` on the basis states of a link.

**What is not covered.** The hopping amplitudes do not depend on the flavour, and with a period that
divides `L` they do not contain antiperiodic boundary conditions as signs on one line of links.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FluxTail LGT.LocalCutoff
  LGT.BoxEntropy LGT.PlanarLinks LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem CompactQED

/-! ### The staggered masses -/

/-- The sign `(-1)^p` of a parity. -/
def staggeredSign (p : ZMod 2) : ℝ :=
  if p = 0 then 1 else -1

theorem abs_staggeredSign (p : ZMod 2) : |staggeredSign p| = 1 := by
  rw [staggeredSign]
  split_ifs <;> simp

/-- **The staggered mass with a chemical potential**, `(-1)^p M_f - μ_f` for the flavour `f` at a
vertex of the parity `p`. -/
def staggeredMass {F : Type*} (M μ : F → ℝ) (p : ZMod 2) (f : F) : ℝ :=
  staggeredSign p * M f - μ f

theorem abs_staggeredMass_le {F : Type*} {M μ : F → ℝ} {m₁ μ₁ : ℝ} (hM : ∀ f, |M f| ≤ m₁)
    (hμ : ∀ f, |μ f| ≤ μ₁) (p : ZMod 2) (f : F) : |staggeredMass M μ p f| ≤ m₁ + μ₁ := by
  refine (abs_sub _ _).trans (add_le_add ?_ (hμ f))
  rw [abs_mul, abs_staggeredSign, one_mul]
  exact hM f

/-- The parity `x + y mod 2` of a vertex of the square torus, for `L` even. -/
def squareParity {L : ℕ} (hL : 2 ∣ L) (v : ZMod L × ZMod L) : ZMod 2 :=
  ZMod.castHom hL (ZMod 2) (v.1 + v.2)

/-- The parity has the period two. -/
theorem squareParity_add_two_nsmul {L : ℕ} (hL : 2 ∣ L) (w v : ZMod L × ZMod L) :
    squareParity hL (v + 2 • w) = squareParity hL v := by
  have h2 (a : ZMod 2) : 2 • a = 0 := by revert a; decide
  simp only [squareParity, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
    map_nsmul, h2, add_zero]

/-- The parity of a vertex of `(ℤ_L)^d` has the period two. -/
theorem hypercubicParity_add_two_nsmul {L d : ℕ} (hL : 2 ∣ L) (w v : Fin d → ZMod L) :
    hypercubicParity hL (v + 2 • w) = hypercubicParity hL v := by
  have h2 (a : ZMod 2) : 2 • a = 0 := by revert a; decide
  simp only [hypercubicParity_add, two_nsmul, ← two_nsmul (hypercubicParity hL w), h2, add_zero]

/-! ### The conditions on the matter -/

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {F : Type*} [Fintype F] [LinearOrder F]

omit [LinearOrder n] [LinearOrder F] in
theorem abs_flavourMass_add_le {m : F → ℝ} {m₁ : ℝ} (hm₁ : 0 ≤ m₁) (hm : ∀ f, |m f| ≤ m₁) (K : ℝ)
    (s : Finset (n ×ₗ F)) : |FermionFock.flavourMass m s + K| ≤
      m₁ * Fintype.card (n ×ₗ F) + |K| := by
  have h4 := FermionFock.abs_flavourMass_le hm₁ hm s
  have h5 := abs_add_le (FermionFock.flavourMass m s) K
  linarith

/-- The mass term with a constant is gauge invariant. -/
theorem commute_diagonalEnd_flavourMass (m : F → ℝ) (K : ℝ) (X : Matrix n n ℂ) :
    Commute (FermionFock.secondQ (flavourMatrix F X)) (diagonalEnd (FermionFock.basis (n ×ₗ F))
      fun s ↦ ((FermionFock.flavourMass m s + K : ℝ) : ℂ)) := by
  have h2 : diagonalEnd (FermionFock.basis (n ×ₗ F))
      (fun s ↦ ((FermionFock.flavourMass m s + K : ℝ) : ℂ)) =
      ∑ x : n ×ₗ F, (m (ofLex x).2 : ℂ) • FermionFock.number x + (K : ℂ) • 1 := by
    refine (FermionFock.basis (n ×ₗ F)).ext fun s ↦ ?_
    rw [diagonalEnd_basis, LinearMap.add_apply, FermionFock.sum_number_basis_flavour,
      LinearMap.smul_apply, one_apply_eq_self, ← add_smul, Complex.ofReal_add]
  rw [h2]
  exact (FermionFock.commute_flavourMass_secondQ m X).symm.add_right
    ((Commute.one_right _).smul_right _)

/-- **Fermions with several flavours of bounded masses satisfy the conditions on the matter**, also
after a constant `K` is added to the energy of every vertex. -/
theorem isBoundedLatticeMatter_flavours {V E Pq : Type*}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
    {m : V → F → ℝ} {a₀ a₁ B m₁ : ℝ} (h0 : ∀ e, a₀ ≤ a e) (h1 : ∀ e, a e ≤ a₁)
    (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (hm₁ : 0 ≤ m₁) (hm : ∀ v f, |m v f| ≤ m₁)
    (K : ℝ) :
    IsBoundedLatticeMatter (FermionFock.basis (n ×ₗ F))
      (fun _ : V ↦ FermionFock.matter (flavourHom F D)) a β t
      (fun v s ↦ FermionFock.flavourMass (m v) s + K) a₀ a₁ B
      (m₁ * Fintype.card (n ×ₗ F) + |K|) := by
  have hF := isFermionMatter_fock_lattice (V := V) (D := flavourHom F D)
    (flavourHom_mem_unitaryGroup hU)
  exact ⟨h0, h1, hβ, ht, fun v s ↦ abs_flavourMass_add_le hm₁ (hm v) K s, hF.unitary,
    fun v g ↦ commute_diagonalEnd_flavourMass (m v) K (D g)⟩

/-- **The eigenvalues of `E²`**: if `b` is a link basis for `D ⊗ 1` with the normalized generators,
with the eigenvalues `ev`, then `E²` has the eigenvalue `N_f ev k` on the function `b k`. -/
theorem IsLinkBasis.casimir_flavourSpace_symm [Nonempty F] {ι κ : Type*} [Fintype ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
    {T : ι → lieAlgebra D} {hD : Continuous (flavourHom F D)}
    {hU : ∀ g, flavourHom F D g ∈ Matrix.unitaryGroup (n ×ₗ F) ℂ}
    {b : Module.Basis κ ℂ (Space (flavourHom F D))} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU (flavourColour F T) b ev o c) (k : κ) :
    casimir T ((flavourSpace F D).symm (b k)) =
      ((Fintype.card F * ev k : ℝ) : ℂ) • (flavourSpace F D).symm (b k) := by
  have hN : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := hb.casimir_eq k
  rw [← (flavourSpace F D).apply_symm_apply (b k), casimir_flavourColour,
    ← map_smul (flavourSpace F D), ← map_smul (flavourSpace F D)] at h
  have h1 := (flavourSpace F D).injective h
  rw [inv_smul_eq_iff₀ hN, smul_smul] at h1
  rw [h1]
  push_cast
  rfl

end General

/-- **A constant energy does not change the Gibbs state.** -/
theorem IsPhysicalThermalState.of_add_const {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {ev : κ → ℝ} {o : κ}
    {μ₀ : m} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
    {τ : V → Module.End ℂ Mm} {r : V ↪ ℕ} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
    {M : V → m → ℝ} {β : P → ℂ} {t : E → ℂ} {β₀ C K : ℝ} {η : Type*}
    {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ} {z : ℝ}
    (h : IsPhysicalThermalState b bm ev o μ₀ Λ matter τ r plaq a (fun v ν ↦ M v ν + K) β t β₀ C ψ
      lam p z) :
    IsPhysicalThermalState b bm ev o μ₀ Λ matter τ r plaq a M β t β₀ C ψ
      (fun k ↦ lam k - Fintype.card V * K) p (z * Real.exp (β₀ * (Fintype.card V * K))) where
  physical := h.physical
  orthonormal := h.orthonormal
  complete := h.complete
  eigen k x := by
    have h1 := h.eigen k x
    have h2 : latticeEnergy ev a (fun v ν ↦ M v ν + K) x =
        latticeEnergy ev a M x + Fintype.card V * K := by
      simp only [latticeEnergy, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [h2] at h1
    push_cast at h1 ⊢
    linear_combination h1
  weight_eq k := by
    have h1 : Real.exp (-(β₀ * (lam k - Fintype.card V * K))) =
        Real.exp (-(β₀ * lam k)) * Real.exp (β₀ * (Fintype.card V * K)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1, mul_div_mul_right _ _ (Real.exp_pos _).ne']
    exact h.weight_eq k
  hasSum := h.hasSum
  entropy_ne_top := h.entropy_ne_top
  siteEntropy_add_le := h.siteEntropy_add_le

/-! ### The theorems -/

variable {n F : Type} [Fintype n] [LinearOrder n] [Nontrivial n] [Fintype F] [LinearOrder F]
  [Nonempty F] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

variable (F) in
omit [LinearOrder F] in
/-- The coupling constants of the plaquettes are bounded by `1/(2 g²)`. -/
theorem norm_magnetic_coupling_flavours (g : ℝ) :
    ‖-(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))‖ ≤ 1 / (2 * g ^ 2) := by
  have hF : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have h1 : -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F)) =
      -(1 / (2 * (g : ℂ) ^ 2)) * (Fintype.card F : ℂ)⁻¹ := by
    rw [one_div, one_div, mul_inv, neg_mul]
  rw [h1, norm_mul, norm_magnetic_coupling, norm_inv, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hF)

/-- **The area law for `SU(N)` with several flavours of fermions on the torus, from the gap alone.**
Let `n` be the set of colours, `|n| ≥ 2`, `F` the set of flavours, `N_f = |F| ≥ 1`, `g ≠ 0`, let
`t₀` and `m₁` be bounds of the hopping amplitudes and of the masses, `Δ > 0` and `ℓ` a period. There
are an orthonormal basis `b` of the states of a link, of eigenvectors of the electric energy, and
`C ≥ 0` with the following property, for every multiple `L ≥ 2` of `ℓ`, all amplitudes
`|t_e| ≤ t₀` and masses `|m_{vf}| ≤ m₁` with the period `ℓ`, and every order `r` of the vertices.
Let `Ψ` be a normalized eigenvector of

`(g²/2) Σ_e E_e² + Σ_v Σ_f m_{vf} ψ†_{vf} ψ_{vf} - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e Σ_f (t_e ψ†_{xf} U_e ψ_{yf} + h.c.)`

in the space of the gauge-invariant states, with a gap `Δ` **on the gauge-invariant states**. Then
the entropy of the fermions and the links of every `a' × b'` rectangle is at most `C (a' + b')`.

The couplings `N_f g²/2` and `1/(2 g² N_f)` below are those of this Hamiltonian, because the
electric energy `ev` and the trace are taken in the representation `D ⊗ 1`; see the head of this
file. **The gap is a hypothesis**, the only one on `Ψ`. -/
theorem exists_fermionEntropy_le_torus_flavours (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ m₁ : ℝ} (t₀ : ℝ) (hm₁ : 0 ≤ m₁) (hg : g ≠ 0)
    (hΔ : 0 < Δ) (ℓ : ℕ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {m : ZMod L × ZMod L → F → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v f, |m v f| ≤ m₁) →
        (∀ w v i, t (v + ℓ • w, i) = t (v, i)) → (∀ w v, m (v + ℓ • w) = m v) →
        ∀ (r : ZMod L × ZMod L ↪ ℕ)
          {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (n ×ₗ F))}
          {E₀ : ℝ},
        let matter := fun _ : ZMod L × ZMod L ↦
          FermionFock.matter (flavourHom F (specialUnitaryHom n))
        let parity := fun _ : ZMod L × ZMod L ↦ FermionFock.parity (n := n ×ₗ F)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ Fintype.card F * (g ^ 2 / 2))
            fun v s ↦ FermionFock.flavourMass (m v) s)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fermionTermAdjoint b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t p) Ψ E₀ Δ →
        ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L) (fun _ (s : Finset (n ×ₗ F)) ↦ (-1) ^ s.card) r Ψ
            (torusRectangle v a' b') ≤ ENNReal.ofReal (C * (a' + b')) := by
  have hU := flavourHom_mem_unitaryGroup (F := F) (specialUnitaryHom_mem_unitaryGroup (n := n))
  have hg2 : 0 < Fintype.card F * (g ^ 2 / 2) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (by positivity)
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  have hT' := hT.flavourColour (F := F)
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ
    (continuous_flavourHom (F := F) continuous_specialUnitaryHom) hU hT'
    (hasLinkGap_specialUnitary hT).flavourColour
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_torus_of_isFermionMatter hT'
    (isHermitian_flavourColour hTh) (FermionFock.basis (n ×ₗ F)) ∅
    (M₁ := m₁ * Fintype.card (n ×ₗ F) + |0|) hg2 le_rfl hB hΔ ℓ
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L _} hL hℓ {t m} ht hm htp hmp r Ψ E₀ hΨ v a' b' ↦ ?_⟩
  have hbd := isBoundedLatticeMatter_flavours (F := F) (V := ZMod L × ZMod L)
    (D := specialUnitaryHom n) specialUnitaryHom_mem_unitaryGroup
    (a := fun _ : (ZMod L × ZMod L) × Bool ↦ Fintype.card F * (g ^ 2 / 2))
    (β := fun _ : ZMod L × ZMod L ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling_flavours F g).trans (le_max_left _ t₀))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm₁ hm 0
  simp only [add_zero] at hbd
  exact H hL hℓ (χ := fun _ ↦ FermionFock.basis (n ×ₗ F) ∅) hbd
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, htp, fun w v ↦ by simp only [hmp]⟩
    (isFermionMatter_fock_lattice hU) (fun _ _ ↦ rfl)
    (fun _ ↦ (FermionFock.basis _).ne_zero _) (fun _ g ↦ by
      rw [FermionFock.basis_empty]
      exact FermionFock.secondQ_vacuum _) r hΨ v a' b'

/-- **The area law for `SU(N)` with staggered quarks and a chemical potential, from the gap alone.**
The Hamiltonian is

`(g²/2) Σ_e E_e² + Σ_v Σ_f ((-1)^v M_f - μ_f) ψ†_{vf} ψ_{vf} - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e Σ_f (t_e ψ†_{xf} U_e ψ_{yf} + h.c.)`

on the `L × L` torus, `L` even, `(-1)^v = (-1)^{x + y}`, with staggered masses `|M_f| ≤ m₀` and
chemical potentials `|μ_f| ≤ μ₁` of the flavours and amplitudes `|t_e| ≤ t₀` of the period two. If
`Ψ` is a normalized gauge-invariant eigenvector with a gap `Δ > 0` **on the gauge-invariant states,
of every number of fermions**, then the entropy of every `a' × b'` rectangle is at most
`C (a' + b')`, with `C` that does not depend on `L`, the masses, the chemical potentials and the
amplitudes within the bounds. **The gap is a hypothesis.** Nothing is said about the values of `μ_f`
for which there is a gap. -/
theorem exists_fermionEntropy_le_torus_staggered (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ m₀ μ₁ : ℝ} (t₀ : ℝ) (hm₀ : 0 ≤ m₀) (hμ₁ : 0 ≤ μ₁)
    (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} [NeZero L] (hL : 2 ∣ L) {t : (ZMod L × ZMod L) × Bool → ℂ} {M ν : F → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ f, |M f| ≤ m₀) → (∀ f, |ν f| ≤ μ₁) →
        (∀ w v i, t (v + 2 • w, i) = t (v, i)) →
        ∀ (r : ZMod L × ZMod L ↪ ℕ)
          {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (n ×ₗ F))}
          {E₀ : ℝ},
        let matter := fun _ : ZMod L × ZMod L ↦
          FermionFock.matter (flavourHom F (specialUnitaryHom n))
        let parity := fun _ : ZMod L × ZMod L ↦ FermionFock.parity (n := n ×ₗ F)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ Fintype.card F * (g ^ 2 / 2))
            fun v s ↦ FermionFock.flavourMass (staggeredMass M ν (squareParity hL v)) s)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fermionTermAdjoint b (FermionFock.basis (n ×ₗ F)) (squareTorus L) matter parity r
              (squareTorusPlaquettes L))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t p) Ψ E₀ Δ →
        ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
          fermionEntropy (squareTorus L) (fun _ (s : Finset (n ×ₗ F)) ↦ (-1) ^ s.card) r Ψ
            (torusRectangle v a' b') ≤ ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ := exists_fermionEntropy_le_torus_flavours (F := F) μ hT hTh
    t₀ (add_nonneg hm₀ hμ₁) hg hΔ 2
  exact ⟨κ, b, ev, o, hb, C, hC, fun {L _} hL {t M ν} ht hM hν htp r Ψ E₀ hΨ ↦
    H (Nat.le_of_dvd (NeZero.pos L) hL) hL ht
      (fun v f ↦ abs_staggeredMass_le hM hν (squareParity hL v) f) htp
      (fun w v ↦ by rw [squareParity_add_two_nsmul]) r hΨ⟩

/-- **The thermal area law for `SU(N)` with several flavours of fermions on the torus `(ℤ_L)^d`, on
the gauge-invariant states**, at every coupling, mass and temperature and without a cutoff. There is
an orthonormal basis of eigenvectors of the electric energy of a link with the following property.
For every `g ≠ 0`, `β₀ > 0`, all bounds `m₁` of the masses and `t₀` of the hopping amplitudes, every
dimension `d` and every period `ℓ` there is `C ≥ 0` such that, for every multiple `L` of `ℓ`, every
order `r` of the vertices, and all masses `|m_{vf}| ≤ m₁` and amplitudes `|t_e| ≤ t₀` with the
period `ℓ`, the Gibbs state of

`(g²/2) Σ_e E_e² + Σ_v Σ_f m_{vf} ψ†_{vf} ψ_{vf} - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e Σ_f (t_e ψ†_{xf} U_e ψ_{yf} + h.c.)`

on the gauge-invariant states exists, has finite entropy, and satisfies
`S(ρ_A) + S(ρ_{Aᶜ}) - S(ρ) ≤ C (|∂A| + |F_A|)` for every set `A` of vertices
(`LGT.YangMills.IsPhysicalThermalState`). The couplings `N_f g²/2` and `1/(2 g² N_f)` below are
those of this Hamiltonian, see the head of this file. -/
theorem exists_physicalThermalState_flavours (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)),
      ∀ {g β₀ m₁ t₀ : ℝ}, g ≠ 0 → 0 < β₀ → 0 ≤ m₁ → ∀ d ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] {m : (Fin d → ZMod L) → F → ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ},
          ℓ ∣ L → (∀ v f, |m v f| ≤ m₁) → (∀ e, ‖t e‖ ≤ t₀) → (∀ w v, m (v + ℓ • w) = m v) →
          (∀ w v i, t (v + ℓ • w, i) = t (v, i)) → ∀ r : (Fin d → ZMod L) ↪ ℕ,
          ∃ (η : Type) (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L))
            (κ × Finset (n ×ₗ F))) (lam p : η → ℝ) (z : ℝ),
            IsPhysicalThermalState b (FermionFock.basis (n ×ₗ F)) ev o ∅ (hypercubicTorus L d)
              (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n)))
              (fun _ ↦ FermionFock.parity) r (hypercubicPlaquettes L d)
              (fun _ ↦ Fintype.card F * (g ^ 2 / 2)) (fun v s ↦ FermionFock.flavourMass (m v) s)
              (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t β₀ C ψ lam p z := by
  have hU := flavourHom_mem_unitaryGroup (F := F) (specialUnitaryHom_mem_unitaryGroup (n := n))
  have hT' := hT.flavourColour (F := F)
  have hgap := (hasLinkGap_specialUnitary hT).flavourColour (F := F)
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    (continuous_flavourHom (F := F) continuous_specialUnitaryHom) hU hT' hgap
  refine ⟨κ, b, ev, o, hb, fun {g β₀ m₁ t₀} hg hβ₀ hm₁ d ℓ ↦ ?_⟩
  have hg2 : 0 < Fintype.card F * (g ^ 2 / 2) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (by positivity)
  -- a constant that makes the energies of the matter nonnegative
  set K : ℝ := m₁ * Fintype.card (n ×ₗ F) with hK
  obtain ⟨C, hC, H⟩ := hb.exists_physicalThermalState (B := max (1 / (2 * g ^ 2)) t₀)
    (M₁ := K + |K|) hT' hgap.pos hf.unitary (FermionFock.basis (n ×ₗ F)) ∅ hg2
    (le_max_of_le_left (by positivity)) hβ₀ ((ℓ : ℝ) ^ d) ((d : ℝ) ^ 2)
  refine ⟨C, hC, fun {L _ m t} hℓ hm ht hmp htp r ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos hℓ (NeZero.pos L)
  have hms : ∀ (w : Fin d → Fin (L / ℓ)) v, m (Equiv.addRight (hypercubicCellVector ℓ w) v) = m v :=
    fun w v ↦ hmp _ v
  have hbd := isBoundedLatticeMatter_flavours (F := F) (V := Fin d → ZMod L)
    (D := specialUnitaryHom n) specialUnitaryHom_mem_unitaryGroup
    (a := fun _ : (Fin d → ZMod L) × Fin d ↦ Fintype.card F * (g ^ 2 / 2))
    (β := fun _ : (Fin d → ZMod L) × LatticePlane d ↦
      -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling_flavours F g).trans (le_max_left _ t₀))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm₁ hm K
  obtain ⟨η, ψ, lam, p, z, h⟩ := H (W := Fin d → Fin (L / ℓ))
    (χ := fun _ ↦ FermionFock.basis (n ×ₗ F) ∅) (isFermionMatter_fock_lattice hU) hbd
    (fun v s ↦ by
      have h1 := (abs_le.1 (FermionFock.abs_flavourMass_le hm₁ (hm v) s)).1
      linarith)
    (fun _ ↦ (FermionFock.basis _).ne_zero ∅)
    (fun v g ↦ by
      rw [FermionFock.basis_empty]
      exact FermionFock.secondQ_vacuum _)
    (fun w ↦ isLatticeSymmetry_hypercubicTorus (hypercubicCellVector ℓ w))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun w e ↦ htp _ e.1 e.2) (fun w v ↦ by rw [hms])
    (fun e w w' h0 ↦ injective_hypercubicCellVector hℓ1 (add_left_cancel (congrArg Prod.fst h0)))
    (card_hypercubicTorus_eq_mul_card_cells hℓ).le card_hypercubicTorus_loops_le r
  exact ⟨η, ψ, _, p, _, h.of_add_const⟩

/-- **The thermal area law for `SU(N)` with staggered quarks and a chemical potential** on the torus
`(ℤ_L)^d`, `L` even, on the gauge-invariant states. This is
`LGT.YangMills.exists_physicalThermalState_flavours` for the masses `(-1)^v M_f - μ_f` with
`|M_f| ≤ m₀` and `|μ_f| ≤ μ₁`, `(-1)^v` the parity of `Σ_i v_i`, and amplitudes of the period two:
the state is `exp(-β₀ (H₀ - Σ_f μ_f Q_f)) / Z` on the gauge-invariant states, `Q_f` the number of
the fermions of the flavour `f` and `H₀` the Hamiltonian with the staggered masses. `C` does not
depend on `L`, the masses, the chemical potentials and the amplitudes within the bounds. **There is
no hypothesis on the state.** -/
theorem exists_physicalThermalState_staggered (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (flavourHom F (specialUnitaryHom n)))) (ev : κ → ℝ)
      (o : κ) (_ : IsLinkBasis μ (continuous_flavourHom continuous_specialUnitaryHom)
        (flavourHom_mem_unitaryGroup specialUnitaryHom_mem_unitaryGroup) (flavourColour F T) b ev o
        (fundamentalCasimir n / Fintype.card F)),
      ∀ {g β₀ m₀ μ₁ t₀ : ℝ}, g ≠ 0 → 0 < β₀ → 0 ≤ m₀ → 0 ≤ μ₁ → ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {L : ℕ} [NeZero L] (hL : 2 ∣ L) {M ν : F → ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ},
          (∀ f, |M f| ≤ m₀) → (∀ f, |ν f| ≤ μ₁) → (∀ e, ‖t e‖ ≤ t₀) →
          (∀ w v i, t (v + 2 • w, i) = t (v, i)) → ∀ r : (Fin d → ZMod L) ↪ ℕ,
          ∃ (η : Type) (ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L))
            (κ × Finset (n ×ₗ F))) (lam p : η → ℝ) (z : ℝ),
            IsPhysicalThermalState b (FermionFock.basis (n ×ₗ F)) ev o ∅ (hypercubicTorus L d)
              (fun _ ↦ FermionFock.matter (flavourHom F (specialUnitaryHom n)))
              (fun _ ↦ FermionFock.parity) r (hypercubicPlaquettes L d)
              (fun _ ↦ Fintype.card F * (g ^ 2 / 2))
              (fun v s ↦ FermionFock.flavourMass (staggeredMass M ν (hypercubicParity hL v)) s)
              (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2 * Fintype.card F))) t β₀ C ψ lam p z := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_physicalThermalState_flavours (F := F) μ hT
  refine ⟨κ, b, ev, o, hb, fun {g β₀ m₀ μ₁ t₀} hg hβ₀ hm₀ hμ₁ d ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H (t₀ := t₀) hg hβ₀ (add_nonneg hm₀ hμ₁) d 2
  exact ⟨C, hC, fun {L _} hL {M ν t} hM hν ht htp r ↦ H hL
    (fun v f ↦ abs_staggeredMass_le hM hν (hypercubicParity hL v) f) ht
    (fun w v ↦ by rw [hypercubicParity_add_two_nsmul]) htp r⟩

end YangMills

end LGT

end
