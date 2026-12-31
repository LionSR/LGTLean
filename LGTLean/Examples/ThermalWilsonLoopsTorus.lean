/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupInstances
import LGTLean.Examples.ThermalWilsonLoops
import LGTLean.Gauge.Lattices.TorusRectangleArea

/-!
# Free static charges and an area law of the spatial Wilson loops, on the torus

Let `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)` be the Hamiltonian of a **finite** gauge group on
`(ℤ/L)^d`, `L ≥ 2`, with `h = Σ_g w(g) (1 - Θ_g)`, `w ≥ 0`, and a unitary representation `D` of
dimension `N` in which a central element acts by a number `ζ ≠ 1`. For every `0 < q ≤ 1` there is
`ε₀ > 0` such that for `|β| / T ≤ ε₀`, **every** `a / T ≥ 0`, `β` of either sign, and every
rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`,

`|⟨W_{R × S}⟩_T| ≤ N 4^{R + S} q^{R S}`

in the Gibbs state on the gauge-invariant states
(`LGT.GroupElement.hasSpatialAreaLaw`). Together with deconfinement at high temperature: for
`a / T ≤ s₀` and `0 ≤ -β / T ≤ s₀` the partition function with two static charges is at least
`N² (1 - ε)` times the one without charges, at every distance, and the spatial Wilson loops of the
same system have an area law (`LGT.GroupElement.exists_deconfinement_and_areaLaw`). So an area law
of the spatial Wilson loops does not imply confinement of static charges at positive temperature.

Examples: `ℤ_N`, `N ≥ 2`, and the quaternion group (`LGT.GroupElement.hasSpatialAreaLaw_zmod`,
`LGT.GroupElement.hasSpatialAreaLaw_quaternion`).

That the spatial Wilson loops of a discrete group with continuous time still have an area law in a
deconfined phase is announced in the abstract of C. Borgs, Commun. Math. Phys. 116, 309 (1988). The
paper itself was not read, and the proof here is not taken from it.

**Scope.** `|β| / T` is small. Nothing is said on the spatial Wilson loops at low temperature with
`β ≠ 0`.
-/

open ManyBody Matrix Finset LGT.YangMills
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

/-- **The area law of the spatial Wilson loops on `(ℤ/L)^d`** for `H = a Σ_e h_e + β Σ_p (tr D(U_p)
+ h.c.)`: for every `0 < q ≤ 1` there is `ε₀ > 0` such that for `|β₀ β| ≤ ε₀`, every `β₀ a ≥ 0`,
every `L ≥ 2` and every rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`, one has
`|Σ_j e^{-β₀ ω_j} ⟨φ_j, W φ_j⟩| ≤ N 2^{2 (R + S)} q^{R S} Σ_j e^{-β₀ ω_j}`, with an orthonormal
basis `φ_j` of the gauge-invariant states, of eigenvectors of `H` with the eigenvalues `ω_j`. -/
def HasSpatialAreaLaw {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
    [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ) (w : G → ℝ) (d : ℕ) : Prop :=
  ∀ q : ℝ, 0 < q → q ≤ 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → |β₀ * β| ≤ ε₀ → ∀ {J : Type} [Fintype J]
      {φ : J → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ},
      IsFixedEigenbasis (groupBasis (noMatterBasis _))
        (gaugeHom (hypercubicTorus L d) (noMatter _ D))
        (ksHamiltonian (hypercubicTorus L d) (noMatter _ D) (ClassHeat.laplace w) a β
          (QuantumDouble.hypercubicPlaquettes L d)) φ ω →
      ∀ (x : Fin d → ZMod L) {μ ν : Fin d}, μ ≠ ν → ∀ {R S : ℕ}, R ≤ L → S ≤ L →
        2 * (R * S) ≤ L ^ 2 →
        ‖∑ j, (Real.exp (-(β₀ * ω j)) : ℂ) * basisInner (groupBasis (noMatterBasis _)) (φ j)
            ((groupSystem (hypercubicTorus L d) (noMatter _ D)).wilsonLoop
              (torusRectangle x μ ν R S) (φ j))‖ ≤
          Fintype.card n * 2 ^ (2 * (R + S)) * q ^ (R * S) * ∑ j, Real.exp (-(β₀ * ω j))

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {n : Type} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {w : G → ℝ}

/-- **The area law of the spatial Wilson loops at every temperature above `|β| / ε₀`**, for a finite
gauge group, an electric energy `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`,
`w(g⁻¹) = w(g)`, and a unitary representation in which the central elements act by numbers that are
not all one. -/
theorem hasSpatialAreaLaw (hw : ClassHeat.IsLaplaceWeight w)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcen : ∀ z ∈ Subgroup.center G, ∃ ζ : ℂ, D z = ζ • 1)
    (hz : ∃ z ∈ Subgroup.center G, D z ≠ 1) (d : ℕ) : HasSpatialAreaLaw D w d := by
  intro q hq0 hq1
  obtain ⟨z₀, hzc, hz1⟩ := hz
  obtain ⟨ζ, hζ⟩ := hcen z₀ hzc
  have hζ1 : ζ ≠ 1 := fun h ↦ hz1 (by rw [hζ, h, one_smul])
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hz1 (Subsingleton.elim _ _)
  have hpow : ζ ^ Fintype.card G = 1 := by
    have h1 : D (z₀ ^ Fintype.card G) = 1 := by rw [pow_card_eq_one, map_one]
    rw [map_pow, hζ, smul_pow, one_pow] at h1
    have h2 := congrFun (congrFun h1 (Classical.arbitrary n)) (Classical.arbitrary n)
    simpa using h2
  have hm0 : 0 < orderOf ζ := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, Fintype.card_pos, hpow⟩)
  have hm1 : orderOf ζ ≠ 1 := fun h ↦ hζ1 (orderOf_eq_one_iff.1 h)
  obtain ⟨ε₀, hε₀, h⟩ := exists_norm_thermal_wilsonLoop_le (Fintype.card n) (orderOf ζ)
    (2 * (d - 1)) 4 hq0 hq1
  refine ⟨ε₀, hε₀, fun L _ hL a β β₀ hs hb J _ φ ω hφ x μ ν hμν R S hR hS hRS ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  refine (h rfl hU hw hm0.ne' (IsPrimitiveRoot.orderOf ζ) hzc hζ
    (fun e ↦ card_filter_mem_links_hypercubicSquares_le e)
    (fun p ↦ (card_links_hypercubicSquares p).le) hs hb hφ (torusRectangle x μ ν R S)
    (A := R * S) fun j hj ↦ le_card_of_boundary_torusRectangle (by omega) hμν x hR hS hRS j
      hj).trans ?_
  have h1 : (2 : ℝ) ^ #(torusRectangle x μ ν R S).links ≤ 2 ^ (2 * (R + S)) :=
    pow_le_pow_right₀ one_le_two (card_links_torusRectangle_le x μ ν R S)
  have h2 : 0 ≤ ∑ j, Real.exp (-(β₀ * ω j)) := sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  gcongr

/-- **At high temperature the static charges are free and the spatial Wilson loops have an area
law.** Let `D` be an irreducible unitary representation of dimension `N` of a finite group, not
trivial on the centre, `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`,
`d ≥ 2`, `ε > 0` and `0 < q ≤ 1`. There are `s₀ > 0` and `L₀` such that for
`H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)` with `0 ≤ β₀ a ≤ s₀`, `0 ≤ -β₀ β ≤ s₀`, on `(ℤ/L)^d`,
`L ≥ L₀`, `4 ∣ L`, with the energies `ω₀_i` of the gauge-invariant states `φ₀_i` and
`Z = Σ_i e^{-β₀ ω₀_i} > 0`:

* `Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Z` for the energies `ω_j` of the gauge-invariant states with a
  static charge `D` at `x` and the conjugate one at `y`, for ALL `x ≠ y`;
* `|Σ_i e^{-β₀ ω₀_i} ⟨φ₀_i, W φ₀_i⟩| ≤ N 2^{2 (R + S)} q^{R S} Z` for the Wilson loop of every
  rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`. -/
theorem exists_deconfinement_and_areaLaw (hw : ClassHeat.IsLaplaceWeight w)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) [(Matrix.mulVecRepresentation D).IsIrreducible]
    (hz : ∃ z ∈ Subgroup.center G, D z ≠ 1) {d : ℕ} (hd : 2 ≤ d) {ε q : ℝ} (hε : 0 < ε)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {a β β₀ : ℝ}, 0 ≤ β₀ * a → β₀ * a ≤ s₀ → β₀ * β ≤ 0 → -(β₀ * β) ≤ s₀ →
      ∀ {J₀ : Type} [Fintype J₀] {φ₀ : J₀ → (⨂[ℂ] _ : Fin d → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω₀ : J₀ → ℝ},
        IsFixedEigenbasis (groupBasis (noMatterBasis _))
          (gaugeHom (hypercubicTorus L d) (noMatter _ D))
          (ksHamiltonian (hypercubicTorus L d) (noMatter _ D) (ClassHeat.laplace w) a β
            (QuantumDouble.hypercubicPlaquettes L d)) φ₀ ω₀ →
        (∀ {x y : Fin d → ZMod L}, x ≠ y → ∀ {J : Type} [Fintype J]
          {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ]
            (⨂[ℂ] _ : (Fin d → ZMod L) × Fin d, (G →₀ ℂ))} {ω : J → ℝ},
          IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
            (gaugeHom (hypercubicTorus L d) (quarkPair D x y))
            (ksHamiltonian (hypercubicTorus L d) (quarkPair D x y) (ClassHeat.laplace w) a β
              (QuantumDouble.hypercubicPlaquettes L d)) φ ω →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
            (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑ i, Real.exp (-(β₀ * ω₀ i)) ≤
              ∑ j, Real.exp (-(β₀ * ω j))) ∧
        ∀ (x : Fin d → ZMod L) {μ ν : Fin d}, μ ≠ ν → ∀ {R S : ℕ}, R ≤ L → S ≤ L →
          2 * (R * S) ≤ L ^ 2 →
          ‖∑ i, (Real.exp (-(β₀ * ω₀ i)) : ℂ) * basisInner (groupBasis (noMatterBasis _)) (φ₀ i)
              ((groupSystem (hypercubicTorus L d) (noMatter _ D)).wilsonLoop
                (torusRectangle x μ ν R S) (φ₀ i))‖ ≤
            Fintype.card n * 2 ^ (2 * (R + S)) * q ^ (R * S) *
              ∑ i, Real.exp (-(β₀ * ω₀ i)) := by
  obtain ⟨s₁, hs₁, L₁, h1⟩ := exists_magnetic_deconfinement_of_isIrreducible hw hU hd hε
  obtain ⟨s₂, hs₂, h2⟩ := hasSpatialAreaLaw hw hU (fun _ hz ↦
    RepBasis.exists_eq_smul_one_of_mem_center D hz) hz d q
    hq0 hq1
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, max L₁ 2, fun L _ hL h4 a β β₀ hs hs' hb hb' J₀ _ φ₀ ω₀ h₀ ↦
    ⟨fun hxy J _ φ ω hφ ↦ ?_, ?_⟩⟩
  · exact h1 L ((le_max_left _ _).trans hL) h4 hs (hs'.trans (min_le_left _ _)) hb
      (hb'.trans (min_le_left _ _)) hxy h₀ hφ
  · exact h2 L ((le_max_right _ _).trans hL) hs
      ((abs_of_nonpos hb).trans_le (hb'.trans (min_le_right _ _))) h₀

/-- **The area law of the spatial Wilson loops for `ℤ_N`**, `N ≥ 2`. -/
theorem hasSpatialAreaLaw_zmod (N : ℕ) [NeZero N] (hN : 2 ≤ N) (d : ℕ) :
    HasSpatialAreaLaw (cyclicCharge N) (cyclicWeight N) d :=
  hasSpatialAreaLaw (isLaplaceWeight_cyclicWeight N) (cyclicCharge_mem_unitaryGroup N)
    (cyclicCharge_center N hN).1 (cyclicCharge_center N hN).2 d

/-- **The area law of the spatial Wilson loops for the quaternion group** `Q₈`, in the
two-dimensional representation. -/
theorem hasSpatialAreaLaw_quaternion (d : ℕ) :
    HasSpatialAreaLaw quaternionRep (fullWeight (QuaternionGroup 2)) d :=
  hasSpatialAreaLaw (isLaplaceWeight_fullWeight _) quaternionRep_mem_unitaryGroup
    quaternionRep_center.1 quaternionRep_center.2 d

end GroupElement

end LGT

end
