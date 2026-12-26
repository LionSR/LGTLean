/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricTransition
import LGTLean.Examples.FiniteGroupPartition
import LGTLean.Net.ClassKernelOrder
import LGTLean.Net.GroupLaplacian
import LGTLean.Realization.FiniteFourier

/-!
# Confinement and deconfinement for a finite gauge group

The pure gauge theory of a **finite** group `G` on the torus `(ℤ/L)^d`, `d ≥ 2`, with the link space
`ℂ[G]`, the Gauss law, and the Hamiltonian `H = a Σ_e h_e`, `a > 0`, **without the magnetic term**.
Here `h = Σ_g c(g) Θ_g` is the electric energy of a link with a real class function `c`. Let `D` be
a unitary representation of dimension `N`. For `x ≠ y` let `ω_j` be the energies of the
gauge-invariant states with a static charge `D` at `x` and the conjugate one at `y`, and `ω'_i`
those without charges, `Z_{xy} = Σ_j e^{-β₀ ω_j}`, `Z = Σ_i e^{-β₀ ω'_i}`.

* **High temperature** (`LGT.GroupElement.exists_deconfinement`). Let
  `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, and let the central
  elements act by numbers in `D`, for example `D` irreducible. For every `ε > 0` there is `s₀ > 0`
  such that `Z_{xy} ≥ N² (1 - ε) Z` for `β₀ a ≤ s₀`, all large `L` with `4 ∣ L`, and ALL `x ≠ y`.
* **Low temperature** (`LGT.GroupElement.exists_confinement`). Let `h` vanish on the constants and
  be at least `γ > 0` on the functions of mean zero, and let a central element act by a number
  `ω ≠ 1` in `D`. There is `C > 0` such that `|Z_{xy}| ≤ 4 N² (C e^{-β₀ a γ})^{|x-y|} Z` for
  `C e^{-β₀ a γ} ≤ 1` and every `L`: linear confinement.
* Both for the same couplings (`LGT.GroupElement.exists_transition`), if the elements with
  `w(g) ≠ 0` generate `G`.

**The electric energies.** The condition `w ≥ 0` of the high-temperature theorem means that
`e^{-s h}` has nonnegative entries in the group-element basis for all `s ≥ 0`. It holds for the
Laplacian of a generating set, `2 - 2 cos (2πk/N)` on `ℤ_N`, and for `1` on every nontrivial
representation. It is not satisfied by every positive energy. In particular `k²`, `|k| ≤ N/2`, on
`ℤ_N`, `N ≥ 4`, is not covered by the high-temperature theorem: its coefficients off the identity
alternate in sign. The low-temperature theorem does not need it.

*The phases at high temperature.* `K_0(x, y)` is the order of the centralizer of `x` if `x` and `y`
are conjugate, and zero otherwise. So every conjugacy class is a phase, and the noncentral ones are
excluded by their weight per vertex, which is at most one half of that of a central element
(`LGTLean/Net/ClassKernelOrder.lean`). The theorems are not
statements of a cited paper.

**Scope.** There is no magnetic term, and nothing is said on the temperatures between the regimes.
-/

open ManyBody Matrix Finset MeasureTheory LGT.YangMills
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### The two partition functions -/

/-- **The energies of the gauge-invariant states** without charges: an orthonormal basis `φ_i` of
eigenvectors of the electric Hamiltonian with the eigenvalues `ω_i`. -/
abbrev IsPureEnergies (Λ : Lattice V E) (D : G →* Matrix n n ℂ) (c : G → ℝ) (a : ℝ) {J : Type*}
    (φ : J → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) (ω : J → ℝ) : Prop :=
  IsFixedEigenbasis (groupBasis (noMatterBasis V)) (gaugeHom Λ (noMatter V D))
    (electricHamiltonian Λ (noMatter V D) c a) φ ω

/-- **The energies of the gauge-invariant states with a static charge** `D` at `x` and the conjugate
one, `g ↦ D(g⁻¹)ᵀ`, at `y ≠ x`. -/
abbrev IsPairEnergies (Λ : Lattice V E) (D : G →* Matrix n n ℂ) (c : G → ℝ) (a : ℝ) (x y : V)
    {J : Type*}
    (φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)))
    (ω : J → ℝ) : Prop :=
  IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
    (gaugeHom Λ (quarkPair D x y)) (electricHamiltonian Λ (quarkPair D x y) c a) φ ω

variable {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {c : G → ℝ} {a β₀ : ℝ} {J : Type*} [Fintype J]
  {ω : J → ℝ}

/-- The weight of the Polyakov loops. -/
def loopWeight (Λ : Lattice V E) (c : G → ℝ) (s : ℝ) (g : V → G) : ℝ :=
  ∏ e, ClassHeat.loop c s (g (Λ.src e)) (g (Λ.dst e))

theorem IsPureEnergies.sum_exp (hc : ClassHeat.IsReal c)
    {φ : J → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} (h : IsPureEnergies Λ D c a φ ω) :
    ∑ j, Real.exp (-(β₀ * ω j)) =
      (Fintype.card (V → G) : ℝ)⁻¹ * ∑ g, loopWeight Λ c (β₀ * a) g := by
  have h1 := sum_exp_eq_sum_loop (matter := noMatter V D) (bM := noMatterBasis V) hc a β₀
    (fun _ _ _ _ ↦ rfl) h
  have h2 : ∀ (v : V) (g : G) (k : Unit), (noMatterBasis V v).repr
      (((noMatter V D v).charge g : Module.End ℂ ℂ) (noMatterBasis V v k)) k = 1 :=
    fun v g k ↦ by
      change (noMatterBasis V v).repr (noMatterBasis V v k) k = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  simp only [h2, univ_unique, sum_const, card_singleton, one_smul, prod_const_one, one_mul] at h1
  apply Complex.ofReal_injective
  push_cast
  push_cast at h1
  rw [h1]
  simp only [loopWeight, Complex.ofReal_prod]

theorem IsPairEnergies.sum_exp (hc : ClassHeat.IsReal c)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x y : V} (hxy : x ≠ y)
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))}
    (h : IsPairEnergies Λ D c a x y φ ω) :
    ((∑ j, Real.exp (-(β₀ * ω j)) : ℝ) : ℂ) = (Fintype.card (V → G) : ℂ)⁻¹ *
      ∑ g : V → G, (D (g x)).trace * star (D (g y)).trace * (loopWeight Λ c (β₀ * a) g : ℂ) := by
  have h1 := sum_exp_eq_sum_loop (matter := quarkPair D x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) hc a β₀
    (fun v g ↦ basisInner_static_charge (fun g ↦ staticColour_hom_mem_unitaryGroup hU g _) g) h
  simp only [prod_trace_quarkPair hU hxy] at h1
  rw [Complex.ofReal_sum]
  exact h1

omit [Fintype G] [DecidableEq G] in
/-- The trace of a unitary matrix is at most the dimension. -/
theorem norm_trace_le (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (g : G) :
    ‖(D g).trace‖ ≤ Fintype.card n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
    entry_norm_bound_of_unitary (hU g) i i).trans ?_)
  simp

omit [Fintype G] [DecidableEq G] in
/-- **Schur's lemma**: a central element acts by a number in an irreducible representation. -/
theorem exists_eq_smul_of_isIrreducible [(Matrix.mulVecRepresentation D).IsIrreducible]
    (z : G) (hz : z ∈ Subgroup.center G) : ∃ ζ : ℂ, D z = ζ • 1 := by
  obtain ⟨ζ, hζ⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible D (X := D z) fun g ↦ by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz g]
  exact ⟨ζ, by rw [← hζ, smul_one_eq_diagonal]; rfl⟩

/-- If two spins are the same central element up to a probability `ε/2`, the mean of
`tr D(g_x) tr D(g_y)‾` is at least `N² (1 - ε)`. -/
theorem le_mul_sum_trace (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1) {q ε : ℝ} (hq : 0 ≤ q)
    {W : (V → G) → ℝ} (hW0 : ∀ g, 0 ≤ W g) {x y : V}
    (h : ∑ g, W g * (open scoped Classical in
      if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) ≤ ε / 2 * ∑ g, W g) :
    (Fintype.card n : ℝ) ^ 2 * (1 - ε) * (q * ∑ g, W g) ≤
      q * ∑ g, ((D (g x)).trace * star (D (g y)).trace).re * W g := by
  classical
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hpt : ∀ g : V → G, N ^ 2 * W g - 2 * N ^ 2 *
      (W g * (if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1)) ≤
        ((D (g x)).trace * star (D (g y)).trace).re * W g := fun g ↦ by
    split_ifs with hg
    · obtain ⟨ζ, hζ⟩ := hcen _ hg.2
      have h5 : (D (g x)).trace * star (D (g x)).trace = ((N ^ 2 : ℝ) : ℂ) := by
        by_cases hn : Nonempty n
        · have h6 := Matrix.mem_unitaryGroup_iff.1 (hU (g x))
          rw [hζ, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm,
            Matrix.one_mul] at h6
          have h7 : ζ * star ζ = 1 := by
            have h8 := congrFun (congrFun h6 hn.some) hn.some
            simpa using h8
          rw [hζ, trace_smul, trace_one, smul_eq_mul, star_mul', mul_mul_mul_comm, h7, one_mul]
          simp [hN, sq]
        · rw [not_nonempty_iff] at hn
          simp [hN, trace]
      rw [← hg.1, h5, Complex.ofReal_re]
      linarith
    · have h5 : |((D (g x)).trace * star (D (g y)).trace).re| ≤ N ^ 2 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_star, sq]
        exact mul_le_mul (norm_trace_le hU _) (norm_trace_le hU _) (norm_nonneg _)
          (Nat.cast_nonneg _)
      nlinarith [(abs_le.1 h5).1, hW0 g]
  have hsum := sum_le_sum fun g (_ : g ∈ univ) ↦ hpt g
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  have h5 : N ^ 2 * (1 - ε) * ∑ g, W g ≤ N ^ 2 * ∑ g, W g - 2 * N ^ 2 * ∑ g, W g *
      (if g x = g y ∧ g x ∈ Subgroup.center G then 0 else 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * N ^ 2)]
  calc _ = q * (N ^ 2 * (1 - ε) * ∑ g, W g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans hsum) hq

/-! ### High temperature -/

/-- **Deconfinement at high temperature for a finite gauge group.** Let `h = Σ_g w(g) (1 - Θ_g)`
with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, let `D` be a unitary representation of dimension
`N` in which the central elements act by numbers, let `d ≥ 2` and `ε > 0`. There is `s₀ > 0` and
`L₀` such that the following holds for `H = a Σ_e h_e` on `(ℤ/L)^d`, `L ≥ L₀`, `4 ∣ L`,
`0 ≤ β₀ a ≤ s₀`, and ALL `x ≠ y`: `Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Σ_i e^{-β₀ ω₀_i}`, and the second
sum is positive, for the energies `ω_j` of the gauge-invariant states with a static charge `D` at
`x` and the conjugate one at `y`, and `ω₀_i` of those without charges. -/
theorem exists_deconfinement {w : G → ℝ} (hw : ClassHeat.IsLaplaceWeight w)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1) {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {a β₀ : ℝ}, 0 ≤ β₀ * a → β₀ * a ≤ s₀ → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsPureEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a φ₀ ω₀ →
        IsPairEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a x y φ ω →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
            ∑ j, Real.exp (-(β₀ * ω j)) := by
  classical
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have hc := ClassHeat.isReal_laplace hw
  have hneg := ClassHeat.laplace_nonpos hw
  obtain ⟨s₀, hs₀, L₀, h⟩ := ClassHeat.exists_loop_order hc hneg hd (half_pos hε)
  refine ⟨s₀, hs₀, L₀, fun L _ hL h4 a β₀ hs hss x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ hφ ↦ ?_⟩
  obtain ⟨col, hcol⟩ := exists_twoColouring (d := d) ((by norm_num : 2 ∣ 4).trans h4)
  have hK := ClassHeat.isLinkKernel_loop hc hneg hs
  have hLe : Even L := (even_iff_two_dvd).2 ((by norm_num : 2 ∣ 4).trans h4)
  obtain ⟨h1, h2⟩ := h (β₀ * a) hs hss L hL h4 (hK.isReflectedLaw (D := d) (L := L) hLe) one_pos
    zero_le_one (by norm_num) (fun g ↦ by rw [one_pow, one_mul])
    (fun g ↦ by rw [one_pow, one_mul]) hcol x y
  set W : ((Fin d → ZMod L) → G) → ℝ :=
    kernelWeight (ClassHeat.loop (ClassHeat.laplace w) (β₀ * a)) torusSrc torusDst with hW
  have hWe : ∀ g, loopWeight (hypercubicTorus L d) (ClassHeat.laplace w) (β₀ * a) g = W g :=
    fun g ↦ rfl
  set q : ℝ := (Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hZ := h₀.sum_exp hc (β₀ := β₀)
  simp only [hWe] at hZ
  have hW0 : ∀ g, 0 ≤ W g := hK.kernelWeight_nonneg _ _
  set N : ℝ := (Fintype.card n : ℝ) with hN
  -- the pair
  have hpair : ∑ j, Real.exp (-(β₀ * ω j)) =
      q * ∑ g, ((D (g x)).trace * star (D (g y)).trace).re * W g := by
    have h3 := congrArg Complex.re (hφ.sum_exp hc hU hxy (β₀ := β₀))
    rw [Complex.ofReal_re] at h3
    rw [h3]
    have h5 : (Fintype.card ((Fin d → ZMod L) → G) : ℂ)⁻¹ = (q : ℂ) := by
      rw [hq]
      push_cast
      rfl
    rw [h5, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_mul_ofReal, hWe]
  rw [hZ, hpair]
  exact ⟨mul_pos hq0 h1, le_mul_sum_trace hU hcen hq0.le hW0 h2⟩

/-! ### Low temperature -/

/-- **Linear confinement at low temperature for a finite gauge group.** Let the electric energy `h`
of a link have the real coefficients `c`, vanish on the constants and be at least `γ > 0` on the
functions of mean zero. Let `D` be a unitary representation of dimension `N ≥ 1` in which a central
element acts by a number `ω ≠ 1`. There is `C > 0` such that for `H = a Σ_e h_e` on `(ℤ/L)^d` with
`β₀ a ≥ 0`, `C e^{-β₀ a γ} ≤ 1`, for every `L` and all `x ≠ y`, the partition function without
charges is positive, and with a static charge `D` at `x` and the conjugate one at `y` it is at most
`4 N² (C e^{-β₀ a γ})^{|x-y|}` times that. -/
theorem exists_confinement [Nonempty n] {γ : ℝ}
    (hgap : IsGappedKernel (fun g ↦ (c g : ℂ)) γ) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {z₀ : G} (hz : z₀ ∈ Subgroup.center G) {ω₁ : ℂ} (hz₀ : D z₀ = ω₁ • 1) (hω : ω₁ ≠ 1) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] {a β₀ : ℝ}, 0 ≤ β₀ * a →
      C * Real.exp (-(β₀ * a * γ)) ≤ 1 → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsPureEnergies (hypercubicTorus L d) D c a φ₀ ω₀ →
        IsPairEnergies (hypercubicTorus L d) D c a x y φ ω →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
          ∑ j, Real.exp (-(β₀ * ω j)) ≤ 4 * (Fintype.card n : ℝ) ^ 2 *
            (C * Real.exp (-(β₀ * a * γ))) ^ latticeDist y x *
              ∑ i, Real.exp (-(β₀ * ω₀ i)) := by
  classical
  let _ : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have hc := ClassHeat.isReal_of_isGappedKernel hgap
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨8 * ((2 * d : ℕ) + 1) * Fintype.card G, by positivity,
    fun L _ a β₀ hs hq1 x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ hφ ↦ ?_⟩
  set δ : ℝ := Fintype.card G * Real.exp (-(β₀ * a * γ)) with hδdef
  have hδ : 0 < δ := by positivity
  have hqδ : 8 * ((2 * d : ℕ) + 1) * Fintype.card G * Real.exp (-(β₀ * a * γ)) =
      8 * ((2 * d : ℕ) + 1) * δ := by rw [hδdef]; ring
  rw [hqδ] at hq1 ⊢
  obtain ⟨hδ1, hδ2, hδ3⟩ := expansion_constants (2 * d) hδ hq1
  set μ : Measure G := ProbabilityTheory.uniformOn (Set.univ : Set G) with hμ
  set K : (Fin d → ZMod L) × Fin d → G → G → ℝ := fun _ ↦ ClassHeat.loop c (β₀ * a) with hKdef
  have hKm : ∀ e, Measurable (Function.uncurry (K e)) := fun e ↦ .of_discrete
  have hK : ∀ e x y, |K e x y - 1| ≤ δ := fun e ↦ ClassHeat.abs_loop_sub_one_le hgap hs
  have hcen : ∀ g, z₀ * g = g * z₀ := fun g ↦ (Subgroup.mem_center_iff.1 hz g).symm
  have hzp : MeasurePreserving (z₀ * ·) μ μ := by
    refine ⟨.of_discrete, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply .of_discrete .of_discrete, hμ, ProbabilityTheory.uniformOn_univ,
      ProbabilityTheory.uniformOn_univ]
    rw [← Set.image_mul_left', Measure.count_injective_image (mul_right_injective z₀⁻¹)]
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hdiv : ∀ w : ℂ, ‖w‖ ≤ N → ‖w / (N : ℂ)‖ ≤ 1 := fun w hw ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN0.le]
    exact (div_le_one hN0).2 hw
  have h1 := norm_integral_mul_prod_le μ (src := (hypercubicTorus L d).src)
    (dst := (hypercubicTorus L d).dst) hKm hK hδ hδ1 (by positivity) hq1 hδ2 hδ3
    (fun v ↦ by
      convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    hzp (fun e x y ↦ ClassHeat.loop_central hcen x y) hω (latticeDist_self y) (latticeDist_link y)
    (φ := fun u ↦ (D u).trace / (N : ℂ)) (ψ := fun u ↦ star (D u).trace / (N : ℂ))
    .of_discrete (fun u ↦ hdiv _ (norm_trace_le hU u))
    (fun u ↦ by rw [map_mul, hz₀, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul, mul_div_assoc])
    .of_discrete (fun u ↦ hdiv _ (by rw [norm_star]; exact norm_trace_le hU u)) x
  set W : ((Fin d → ZMod L) → G) → ℝ := loopWeight (hypercubicTorus L d) c (β₀ * a) with hW
  have hWe : ∀ g, linkWeight K (hypercubicTorus L d).src (hypercubicTorus L d).dst univ g = W g :=
    fun g ↦ rfl
  have hW0 : ∀ g, 0 < W g := fun g ↦ by
    rw [← hWe]
    exact (pow_pos (by linarith) _).trans_le (linkWeight_mem hK hδ1 univ g).2.2
  set q : ℝ := (Fintype.card ((Fin d → ZMod L) → G) : ℝ)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hqe : (Fintype.card G : ℝ)⁻¹ ^ Fintype.card (Fin d → ZMod L) = q := by
    have h2 : Fintype.card ((Fin d → ZMod L) → G) =
        Fintype.card G ^ Fintype.card (Fin d → ZMod L) := Fintype.card_fun
    rw [hq, h2, Nat.cast_pow, inv_pow]
  simp only [hWe] at h1
  rw [hμ, integral_pi_uniform, integral_pi_uniform, hqe, smul_eq_mul] at h1
  have hZ := h₀.sum_exp hc (β₀ := β₀)
  have hP := hφ.sum_exp hc hU hxy (β₀ := β₀)
  rw [← hW] at hZ
  rw [← hZ] at h1
  refine ⟨by
    rw [hZ]
    exact mul_pos hq0 (sum_pos (fun g _ ↦ hW0 g) univ_nonempty), ?_⟩
  have h2 : ((∑ j, Real.exp (-(β₀ * ω j)) : ℝ) : ℂ) = ((N ^ 2 : ℝ) : ℂ) *
      (q • ∑ g : (Fin d → ZMod L) → G, (D (g x)).trace / (N : ℂ) *
        (star (D (g y)).trace / (N : ℂ)) * (W g : ℂ)) := by
    have hN' : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN0.ne'
    have h3 : (Fintype.card ((Fin d → ZMod L) → G) : ℂ)⁻¹ = (q : ℂ) := by
      rw [hq]
      push_cast
      rfl
    rw [hP, h3, Complex.real_smul, mul_left_comm, mul_sum univ _ ((N ^ 2 : ℝ) : ℂ)]
    refine congrArg _ (sum_congr rfl fun g _ ↦ ?_)
    push_cast
    field_simp
    rfl
  have h3 : ∑ j, Real.exp (-(β₀ * ω j)) ≤ ‖((∑ j, Real.exp (-(β₀ * ω j)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
    exact Real.le_norm_self _
  refine h3.trans ?_
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ N ^ 2 * (4 * (8 * ((2 * d : ℕ) + 1) * δ) ^ latticeDist y x *
        ∑ i, Real.exp (-(β₀ * ω₀ i))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-! ### Both phases -/

/-- **The transition for a finite gauge group.** Let `h = Σ_g w(g) (1 - Θ_g)` with a class function
`w ≥ 0`, `w(g⁻¹) = w(g)`, such that the elements with `w(g) ≠ 0` generate the finite group `G`. Let
`D` be a unitary representation of dimension `N ≥ 1` in which the central elements act by numbers,
one of them by a number `≠ 1`, and let `d ≥ 2`. There are `γ, C, s₀ > 0` and `L₀` such that for
`H = a Σ_e h_e`, `a > 0`, on `(ℤ/L)^d`, at the inverse temperature `β₀ > 0`:

1. if `C e^{-β₀ a γ} ≤ 1`, then for every `L` and all `x ≠ y`,
   `Z_{xy} ≤ 4 N² (C e^{-β₀ a γ})^{|x-y|} Z`;
2. if `β₀ a ≤ s₀`, then for `L ≥ L₀`, `4 ∣ L`, and all `x ≠ y`, `Z_{xy} ≥ (N²/2) Z`.

`Z = Σ_i e^{-β₀ ω₀_i}` and `Z_{xy} = Σ_j e^{-β₀ ω_j}` are the sums over the energies of the
gauge-invariant states, without charges and with a static charge `D` at `x` and the conjugate one at
`y`. -/
theorem exists_transition [Nonempty n] {w : G → ℝ} (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1)
    (hne : ∃ z ∈ Subgroup.center G, D z ≠ 1) {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ C s₀ : ℝ, 0 < γ ∧ 0 < C ∧ 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] {a β₀ : ℝ}, 0 < a →
      0 < β₀ → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsPureEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a φ₀ ω₀ →
        IsPairEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a x y φ ω →
          (C * Real.exp (-(β₀ * a * γ)) ≤ 1 →
            ∑ j, Real.exp (-(β₀ * ω j)) ≤ 4 * (Fintype.card n : ℝ) ^ 2 *
              (C * Real.exp (-(β₀ * a * γ))) ^ latticeDist y x *
                ∑ i, Real.exp (-(β₀ * ω₀ i))) ∧
          (β₀ * a ≤ s₀ → L₀ ≤ L → 4 ∣ L →
            (Fintype.card n : ℝ) ^ 2 / 2 * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
              ∑ j, Real.exp (-(β₀ * ω j))) := by
  obtain ⟨γ, hγ⟩ := ClassHeat.exists_isGappedKernel_laplace hw hgen
  obtain ⟨z, hz, hz1⟩ := hne
  obtain ⟨ζ, hζ⟩ := hcen z hz
  obtain ⟨C, hC, h1⟩ := exists_confinement hγ hU hz hζ (fun h ↦ hz1 (by rw [hζ, h, one_smul])) d
  obtain ⟨s₀, hs₀, L₀, h2⟩ := exists_deconfinement hw hU hcen hd (ε := 1 / 2) (by norm_num)
  refine ⟨γ, C, s₀, hγ.pos, hC, hs₀, L₀, fun L _ a β₀ ha hβ₀ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ hφ ↦
    ⟨fun h ↦ (h1 L (mul_pos hβ₀ ha).le h hxy h₀ hφ).2, fun hs hL h4 ↦ ?_⟩⟩
  have h3 := (h2 L hL h4 (mul_pos hβ₀ ha).le hs hxy h₀ hφ).2
  refine le_trans (le_of_eq ?_) h3
  ring

/-- **The transition for an irreducible charge with a nontrivial central character.** The hypothesis
of `LGT.GroupElement.exists_transition` on the centre follows from Schur's lemma. -/
theorem exists_transition_of_isIrreducible {w : G → ℝ} (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    [(Matrix.mulVecRepresentation D).IsIrreducible]
    (hne : ∃ z ∈ Subgroup.center G, D z ≠ 1) {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ C s₀ : ℝ, 0 < γ ∧ 0 < C ∧ 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] {a β₀ : ℝ}, 0 < a →
      0 < β₀ → ∀ {x y : Fin d → ZMod L}, x ≠ y →
      ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsPureEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a φ₀ ω₀ →
        IsPairEnergies (hypercubicTorus L d) D (ClassHeat.laplace w) a x y φ ω →
          (C * Real.exp (-(β₀ * a * γ)) ≤ 1 →
            ∑ j, Real.exp (-(β₀ * ω j)) ≤ 4 * (Fintype.card n : ℝ) ^ 2 *
              (C * Real.exp (-(β₀ * a * γ))) ^ latticeDist y x *
                ∑ i, Real.exp (-(β₀ * ω₀ i))) ∧
          (β₀ * a ≤ s₀ → L₀ ≤ L → 4 ∣ L →
            (Fintype.card n : ℝ) ^ 2 / 2 * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
              ∑ j, Real.exp (-(β₀ * ω j))) := by
  have : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨z, -, hz⟩ := hne
    exact hz (Subsingleton.elim _ _)
  exact exists_transition hw hgen hU (exists_eq_smul_of_isIrreducible (D := D)) hne hd

end GroupElement

end LGT

end
