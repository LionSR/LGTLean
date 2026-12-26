/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.LinkSpace
import LGTLean.Models.SU2Lattice.CutoffSpectrum

/-!
# `SU(2)` quantum links without the Kogut–Susskind limit

The `SU(2)` quantum link model has a representation of the Lie algebra of `SO(5)` on every link and
the Hamiltonian `H = g² ∑_e (L_e² + R_e²) + (1/g²) ∑_P Tr (U_P + U_P†)` (Ludwig, Jakobs and Urbach,
arXiv:2602.23213v3, `main.tex`, `eq:KSH` and lines 268–270). The source expects that the
Kogut–Susskind theory is recovered when the representation becomes large (lines 146–151), without
naming a family of representations. This file shows that the family matters.

If the representations on the links are irreducible and `L²` and `R²` differ in them, then the
lowest energies do not converge to those of the Kogut–Susskind Hamiltonian, on any finite lattice
with at least one link, for any sequence of such representations, on any subspaces of
gauge-invariant states different from zero, and **for any magnetic term**
(`LGT.QuantumLinkSU2.not_forall_tendsto_groundEnergy_of_isAsymmetric`). The last point covers every
normalization of the link operators that depends on the representation but not on `g`, and every
additive constant in the magnetic term.

The reason is an inequality at two couplings (`LGT.QuantumLinkSU2.defect_le`). In these
representations `L² + R² ≥ 3/4` on every link, so `g² E(g)` grows with `g⁴` at least with the slope
`3|E|/4`, whatever the magnetic term is; in the Kogut–Susskind theory the state without flux keeps
`g² E(g)` between `-4|P|` and `4|P|`.

An additive constant proportional to `g²` is not covered: the statement is about the Hamiltonian as
it stands in the source.
-/

open scoped InnerProductSpace
open ManyBody Filter Topology

noncomputable section

namespace LGT.QuantumLinkSU2

/-! ### The representations and the Hamiltonian -/

/-- A representation of the link algebra on the link space `ℂ^ι`. -/
structure LinkRep (ι : Type*) [Fintype ι] where
  /-- The electric operators of the left end. -/
  L : Fin 3 → Module.End ℂ (EuclideanSpace ℂ ι)
  /-- The electric operators of the right end. -/
  R : Fin 3 → Module.End ℂ (EuclideanSpace ℂ ι)
  /-- The link operators `U^a`. -/
  U : Fin 3 → Module.End ℂ (EuclideanSpace ℂ ι)
  /-- The link operator `U⁰`. -/
  U0 : Module.End ℂ (EuclideanSpace ℂ ι)
  isLinkAlgebra : IsLinkAlgebra L R U U0

/-- The representation is irreducible and the electric energies of the two ends differ. -/
def LinkRep.IsAsymmetric {ι : Type*} [Fintype ι] (ρ : LinkRep ι) : Prop :=
  IsIrreducible ρ.L ρ.R ρ.U ρ.U0 ∧ casimir ρ.L ≠ casimir ρ.R

/-- No state of the link other than zero is without electric flux. -/
def LinkRep.HasFlux {ι : Type*} [Fintype ι] (ρ : LinkRep ι) : Prop :=
  ∀ v, (∀ a, ρ.L a v = 0) → (∀ a, ρ.R a v = 0) → v = 0

/-- **An irreducible representation with `L² ≠ R²` has no state without flux.** -/
theorem LinkRep.IsAsymmetric.hasFlux {ι : Type*} [Fintype ι] {ρ : LinkRep ι}
    (hρ : ρ.IsAsymmetric) : ρ.HasFlux :=
  fun _ ↦ ρ.isLinkAlgebra.eq_zero_of_singlet hρ.1 hρ.2

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

section Lattice

variable {ι : E → Type*} [∀ e, Fintype (ι e)] (ρ : ∀ e, LinkRep (ι e))

/-- The electric energy of the lattice, `∑_e (L_e² + R_e²)`. -/
def latticeElectric : Module.End ℂ (LatticeSpace ι) :=
  ∑ e, linkOp e (electric (ρ e).L (ρ e).R)

/-- **The Hamiltonian of the quantum link model**, `g² ∑_e (L_e² + R_e²) + (1/g²) B`, with the
magnetic term `B`; in the source `B = ∑_P Tr (U_P + U_P†)`. -/
def quantumLinkHamiltonian (B : Module.End ℂ (LatticeSpace ι)) (g : ℝ) :
    Module.End ℂ (LatticeSpace ι) :=
  ((g ^ 2 : ℝ) : ℂ) • latticeElectric ρ + (((g ^ 2)⁻¹ : ℝ) : ℂ) • B

omit [Fintype V] in
/-- **The gauge-invariant states**: at every vertex the electric operators of the links that begin
there and of the links that end there add up to zero; `eq:Gauss` of the source. -/
def gaussStates (Λ : Lattice V E) : Submodule ℂ (LatticeSpace ι) :=
  ⨅ x : V, ⨅ a : Fin 3, LinearMap.ker (∑ e with Λ.src e = x, linkOp e ((ρ e).L a) +
    ∑ e with Λ.dst e = x, linkOp e ((ρ e).R a))

theorem le_inner_latticeElectric (hρ : ∀ e, (ρ e).HasFlux) (ψ : LatticeSpace ι) :
    3 / 4 * Fintype.card E * ‖ψ‖ ^ 2 ≤ (⟪ψ, latticeElectric ρ ψ⟫_ℂ).re := by
  rw [latticeElectric, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  have h : ∑ _e : E, 3 / 4 * ‖ψ‖ ^ 2 ≤
      ∑ e, (⟪ψ, linkOp e (electric (ρ e).L (ρ e).R) ψ⟫_ℂ).re :=
    Finset.sum_le_sum fun e _ ↦ le_inner_linkOp e
      ((ρ e).isLinkAlgebra.le_inner_electric (hρ e)) ψ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

theorem inner_quantumLinkHamiltonian (B : Module.End ℂ (LatticeSpace ι)) {g : ℝ} (hg : g ≠ 0)
    (ψ : LatticeSpace ι) : g ^ 2 * (⟪ψ, quantumLinkHamiltonian ρ B g ψ⟫_ℂ).re =
      g ^ 4 * (⟪ψ, latticeElectric ρ ψ⟫_ℂ).re + (⟪ψ, B ψ⟫_ℂ).re := by
  rw [quantumLinkHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  field_simp

/-- **`g² E(g)` grows with `g⁴` at least with the slope `3|E|/4`**, for every magnetic term. -/
theorem groundEnergy_add_le (hρ : ∀ e, (ρ e).HasFlux) (B : Module.End ℂ (LatticeSpace ι))
    {K : Submodule ℂ (LatticeSpace ι)} (hK : K ≠ ⊥) {g g' : ℝ} (hg' : 0 < g') (hg : g' ≤ g) :
    g' ^ 2 * groundEnergy (quantumLinkHamiltonian ρ B g') K +
        3 / 4 * Fintype.card E * (g ^ 4 - g' ^ 4) ≤
      g ^ 2 * groundEnergy (quantumLinkHamiltonian ρ B g) K := by
  have hg0 : 0 < g := hg'.trans_le hg
  rw [mul_comm (g ^ 2), ← div_le_iff₀ (by positivity)]
  refine le_groundEnergy hK fun v hv h1 ↦ ?_
  rw [div_le_iff₀ (by positivity), mul_comm _ (g ^ 2), inner_quantumLinkHamiltonian ρ B hg0.ne']
  have h2 := mul_le_mul_of_nonneg_left
    (groundEnergy_le (T := quantumLinkHamiltonian ρ B g') hv h1) (sq_nonneg g')
  rw [inner_quantumLinkHamiltonian ρ B hg'.ne'] at h2
  have h3 := le_inner_latticeElectric ρ hρ v
  rw [h1, one_pow, mul_one] at h3
  have h4 : 0 ≤ g ^ 4 - g' ^ 4 := sub_nonneg.2 (pow_le_pow_left₀ hg'.le hg 4)
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

end Lattice

/-! ### The Kogut–Susskind theory -/

section KogutSusskind

open SU2Lattice SU2Lattice.Untruncated SU2Irreps

variable {P : Type*} [Fintype P] {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hD : ∀ g, (D g).det = 1) {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

/-- **The lowest energy of the Kogut–Susskind Hamiltonian**
`g² ∑_e (L_e² + R_e²) + (1/g²) ∑_P Tr (U_P + U_P†)` on the gauge-invariant states: here
`L² = R² = j (j + 1)`, so that the coupling of `LGT.SU2Lattice.Untruncated.pureHamiltonian` is
`4 g²`. -/
def kogutSusskindEnergy (g : ℝ) : ℝ :=
  minMaxValueOn (M := RepBasis.PureSpace (fun k : ℕ ↦ Fin (k + 1)) V E) (pureBasis V E)
    (pureHamiltonian (normCoupling D hD) Λ plaq (4 * g ^ 2) (g ^ 2)⁻¹)
    (pureTheory D hD Λ).physical 0

/-- **The state without flux keeps `g² E(g)` bounded** in the Kogut–Susskind theory. -/
theorem abs_kogutSusskindEnergy_le [Nonempty E] {g : ℝ} (hg : 0 < g) :
    |g ^ 2 * kogutSusskindEnergy hD plaq g| ≤ 4 * Fintype.card P := by
  classical
  set β : ℝ := (g ^ 2)⁻¹ with hβ
  have hβ0 : 0 ≤ β := by positivity
  let e₀ : E := Classical.arbitrary E
  have hvac : pureVacuum V E ≠ 0 := fun h ↦
    pure_wilsonLoop_vacuum_ne_zero D hD Λ (.nil (Λ.src e₀)) rfl (by rw [h, map_zero])
  have hdiag := isDiagonalAddTerms_gaugeHamiltonian (Λ := Λ) hD plaq (4 * g ^ 2) β
    (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ)))
    fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)
  have hsum : ∑ _p : P, |β| * (2 + 2) = 4 * β * Fintype.card P := by
    rw [sum_spinLoopTerm_norm, abs_of_nonneg hβ0]
  have hmul : g ^ 2 * (4 * β * Fintype.card P) = 4 * Fintype.card P := by
    rw [hβ]; field_simp
  have hω : ∀ q : (V → Unit) × (E → LinkLabel), 0 ≤ ∑ e, spinEnergy (4 * g ^ 2) (q.2 e) :=
    fun q ↦ Finset.sum_nonneg fun e _ ↦ by unfold spinEnergy; positivity
  have hbound : ∀ x, -(4 * β * Fintype.card P) * ‖toL2 (pureBasis V E) x‖ ^ 2 ≤
      (basisInner (pureBasis V E) x
        (pureHamiltonian (normCoupling D hD) Λ plaq (4 * g ^ 2) β x)).re := fun x ↦ by
    have h := hdiag.mul_norm_sq_le (x := x) fun k _ ↦ hω k
    rwa [hsum, zero_sub] at h
  -- the state without flux
  have htrial : 4 * β * Fintype.card P ∈ minMaxBoundsOn (pureBasis V E)
      (pureHamiltonian (normCoupling D hD) Λ plaq (4 * g ^ 2) β)
        (pureTheory D hD Λ).physical 0 := by
    refine ⟨Submodule.span ℂ {pureVacuum V E},
      (Submodule.span_singleton_le_iff_mem _ _).mpr (pureVacuum_mem_physical D hD Λ),
      finrank_span_singleton hvac, fun y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    set y := c • pureVacuum V E with hy
    have h1 : pureHamiltonian (normCoupling D hD) Λ plaq (4 * g ^ 2) β y =
        (∑ p, spinLoopTerm hD plaq β
          (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) p) y := by
      rw [pureHamiltonian, gaugeHamiltonian_eq, LinearMap.add_apply]
      have h2 : (GaugeSystem.tensor Λ (fun _ : E ↦ (normCoupling D hD).gaugeLink)
          fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))).electric
            (fun _ ↦ RepBasis.electric (Untruncated.casimir ((4 * g ^ 2 : ℝ) : ℂ))) y = 0 := by
        rw [hy, map_smul]
        exact (congrArg (c • ·) (pure_electric_vacuum D hD Λ _)).trans (smul_zero c)
      rw [h2, zero_add]
      rfl
    rw [h1, re_basisInner_self]
    have h3 := (le_abs_self _).trans (abs_re_basisInner_le (b := pureBasis V E) y
      ((∑ p, spinLoopTerm hD plaq β
        (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) p) y))
    have h4 : ‖toL2 (pureBasis V E) ((∑ p, spinLoopTerm hD plaq β
        (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) p) y)‖ ≤
        4 * β * Fintype.card P * ‖toL2 (pureBasis V E) y‖ := by
      have h := hdiag.isL2Bounded_sum Finset.univ y
      rwa [hsum] at h
    refine h3.trans ((mul_le_mul_of_nonneg_left h4 (norm_nonneg _)).trans (le_of_eq ?_))
    ring
  have hlow : -(4 * β * Fintype.card P) ∈ lowerBounds (minMaxBoundsOn (pureBasis V E)
      (pureHamiltonian (normCoupling D hD) Λ plaq (4 * g ^ 2) β)
        (pureTheory D hD Λ).physical 0) := by
    rintro e ⟨W, -, hW, he⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by rintro rfl; simp at hW)
    have h1 := (hbound x).trans (he x hx)
    rw [re_basisInner_self] at h1
    have h2 : 0 < ‖toL2 (pureBasis V E) x‖ :=
      norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective _)).2 hx0)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h5 : kogutSusskindEnergy hD plaq g ≤ 4 * β * Fintype.card P := csInf_le ⟨_, hlow⟩ htrial
  have h6 : -(4 * β * Fintype.card P) ≤ kogutSusskindEnergy hD plaq g :=
    le_csInf ⟨_, htrial⟩ hlow
  have hg2 : 0 ≤ g ^ 2 := sq_nonneg g
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left h6 hg2; rw [mul_neg, hmul] at this; exact this
  · have := mul_le_mul_of_nonneg_left h5 hg2; rwa [hmul] at this

variable {ι : E → Type*} [∀ e, Fintype (ι e)] (ρ : ∀ e, LinkRep (ι e))

/-- **The errors at two couplings cannot both be small.** For representations of the link
algebra without a state of zero flux on every link, any magnetic term `B`, and any subspace
`K ≠ 0`, the errors of the lowest energies at the couplings `g' ≤ g` satisfy
`(3/4) |E| (g⁴ - g'⁴) - 8 |P| ≤ g² |E_B(g) - E(g)| + g'² |E_B(g') - E(g')|`. -/
theorem defect_le [Nonempty E] (hρ : ∀ e, (ρ e).HasFlux)
    (B : Module.End ℂ (LatticeSpace ι)) {K : Submodule ℂ (LatticeSpace ι)} (hK : K ≠ ⊥)
    {g g' : ℝ} (hg' : 0 < g') (hg : g' ≤ g) :
    3 / 4 * Fintype.card E * (g ^ 4 - g' ^ 4) - 8 * Fintype.card P ≤
      g ^ 2 * |groundEnergy (quantumLinkHamiltonian ρ B g) K - kogutSusskindEnergy hD plaq g| +
      g' ^ 2 *
        |groundEnergy (quantumLinkHamiltonian ρ B g') K - kogutSusskindEnergy hD plaq g'| := by
  have h1 := groundEnergy_add_le ρ hρ B hK hg' hg
  have h2 := (abs_le.1 (abs_kogutSusskindEnergy_le hD plaq (hg'.trans_le hg))).2
  have h3 := (abs_le.1 (abs_kogutSusskindEnergy_le hD plaq hg')).1
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self
    (groundEnergy (quantumLinkHamiltonian ρ B g) K - kogutSusskindEnergy hD plaq g)) (sq_nonneg g)
  have h5 := mul_le_mul_of_nonneg_left (neg_abs_le
    (groundEnergy (quantumLinkHamiltonian ρ B g') K - kogutSusskindEnergy hD plaq g'))
    (sq_nonneg g')
  linarith

end KogutSusskind

section Limit

variable {P : Type*} [Fintype P] {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hD : ∀ g, (D g).det = 1) {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)
  {α : Type*} {l : Filter α} [l.NeBot] {ι : α → E → Type*} [∀ n e, Fintype (ι n e)]
  (ρ : ∀ n e, LinkRep (ι n e))

/-- **At two couplings that are far enough from each other the lowest energies do not both converge
to those of the Kogut–Susskind Hamiltonian.** -/
theorem not_tendsto_groundEnergy_and [Nonempty E] (hρ : ∀ n e, (ρ n e).HasFlux)
    (B : ∀ n, Module.End ℂ (LatticeSpace (ι n))) {K : ∀ n, Submodule ℂ (LatticeSpace (ι n))}
    (hK : ∀ n, K n ≠ ⊥) {g g' : ℝ} (hg' : 0 < g') (hg : g' ≤ g)
    (hfar : 8 * (Fintype.card P : ℝ) < 3 / 4 * Fintype.card E * (g ^ 4 - g' ^ 4)) :
    ¬(Tendsto (fun n ↦ groundEnergy (quantumLinkHamiltonian (ρ n) (B n) g) (K n)) l
        (𝓝 (kogutSusskindEnergy hD plaq g)) ∧
      Tendsto (fun n ↦ groundEnergy (quantumLinkHamiltonian (ρ n) (B n) g') (K n)) l
        (𝓝 (kogutSusskindEnergy hD plaq g'))) := by
  rintro ⟨h1, h2⟩
  have h3 := ((h1.sub_const (kogutSusskindEnergy hD plaq g)).abs.const_mul (g ^ 2)).add
    ((h2.sub_const (kogutSusskindEnergy hD plaq g')).abs.const_mul (g' ^ 2))
  simp only [sub_self, abs_zero, mul_zero, add_zero] at h3
  have h4 := ge_of_tendsto' h3 fun n ↦ defect_le hD plaq (ρ n) (hρ n) (B n) (hK n) hg' hg
  linarith

/-- **`SU(2)` quantum links without a state of zero flux do not have the Kogut–Susskind limit.** On
a finite lattice with at least one link, for every sequence of such representations of the link
algebra, every sequence of magnetic terms `B n`, so for every
normalization of the link operators that depends on the representation, and all subspaces `K n ≠ 0`,
for example the gauge-invariant states, the lowest energies do not converge at every coupling to
the lowest energy of the Kogut–Susskind Hamiltonian. -/
theorem not_forall_tendsto_groundEnergy [Nonempty E] (hρ : ∀ n e, (ρ n e).HasFlux)
    (B : ∀ n, Module.End ℂ (LatticeSpace (ι n))) {K : ∀ n, Submodule ℂ (LatticeSpace (ι n))}
    (hK : ∀ n, K n ≠ ⊥) :
    ¬∀ g : ℝ, 0 < g →
      Tendsto (fun n ↦ groundEnergy (quantumLinkHamiltonian (ρ n) (B n) g) (K n)) l
        (𝓝 (kogutSusskindEnergy hD plaq g)) := fun h ↦ by
  have hE : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  set p : ℝ := (Fintype.card P : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hg : (1 : ℝ) ≤ 2 + 11 * p := by linarith
  refine not_tendsto_groundEnergy_and hD plaq ρ hρ B hK one_pos hg ?_
    ⟨h _ (one_pos.trans_le hg), h 1 one_pos⟩
  have h1 : 2 + 11 * p ≤ (2 + 11 * p) ^ 4 := le_self_pow₀ hg (by norm_num)
  have h2 : 3 / 4 * (1 + 11 * p) ≤ 3 / 4 * Fintype.card E * ((2 + 11 * p) ^ 4 - 1 ^ 4) := by
    have h3 : 1 + 11 * p ≤ (2 + 11 * p) ^ 4 - 1 ^ 4 := by linarith
    have h4 := mul_le_mul hE h3 (by linarith) (by linarith)
    linarith
  linarith

/-- **`SU(2)` quantum links with `L² ≠ R²` do not have the Kogut–Susskind limit**: the statement for
irreducible representations of the link algebra in which the electric energies of the two ends
differ. -/
theorem not_forall_tendsto_groundEnergy_of_isAsymmetric [Nonempty E]
    (hρ : ∀ n e, (ρ n e).IsAsymmetric) (B : ∀ n, Module.End ℂ (LatticeSpace (ι n)))
    {K : ∀ n, Submodule ℂ (LatticeSpace (ι n))} (hK : ∀ n, K n ≠ ⊥) :
    ¬∀ g : ℝ, 0 < g →
      Tendsto (fun n ↦ groundEnergy (quantumLinkHamiltonian (ρ n) (B n) g) (K n)) l
        (𝓝 (kogutSusskindEnergy hD plaq g)) :=
  not_forall_tendsto_groundEnergy hD plaq ρ (fun n e ↦ (hρ n e).hasFlux) B hK

end Limit

end LGT.QuantumLinkSU2
