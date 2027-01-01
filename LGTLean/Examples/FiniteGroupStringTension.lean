/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FiniteGroupMagnetic
import LGTLean.Examples.ThermalDisorder
import LGTLean.Examples.ThermalWilsonLoops
import LGTLean.Reduction.FiniteGaugeMeans
import LGTLean.Reduction.FinitePathCharges

/-!
# Confinement at every low temperature, for a finite gauge group with the magnetic term

Let `G` be a finite group, with the link space `ℂ[G]`,

`H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)`, `h = Σ_g w(g) (1 - Θ_g)`,

with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, whose support generates `G`, and a unitary
representation `D` of dimension `N ≥ 1` in which a central element acts by a number `≠ 1`. Let `Z`
be the partition function of the gauge-invariant states and `Z_{xy}` that of the states with a
static charge `D` at `x` and the conjugate one at `y ≠ x`. If `β₁ a ≥ y₀` and `β₁ |β| ≤ ε₀`, then at
every inverse temperature `β₀ ≥ (m + 1) β₁`

`Z_{xy} ≤ (C e^{-|x-y|})^{m+1} Z`, `Z > 0`, `Z_{xy} > 0`

on every finite lattice with at most `k` links and plaquettes at a vertex, with constants that
depend on `G`, `w`, `D` and `k` only (`LGT.GroupElement.exists_sum_exp_pair_le_pow`). The sign of
`β` is arbitrary, and `β₀ |β|` need not be small.

*Proof.* That of `LGTLean/Examples/MagneticStringTension.lean` for compact groups, with matrices in
place of operators on `L²`: the estimate after the time `β₁` is in
`LGTLean/Reduction/FinitePathCharges.lean`, the time slices are in
`LGTLean/Reduction/FiniteGaugeMeans.lean`.

**Scope.** The heat kernel must be nonnegative, which is `w ≥ 0`. The energies `k²` on `ℤ_N`,
`N ≥ 4`, are not covered; without the magnetic term see `LGT.GroupElement.exists_confinement`. The
magnetic term is small compared with the electric one, `|β| ≤ (ε₀/y₀) a`.
-/

open ManyBody Matrix Finset LGT.YangMills
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {c : G → ℝ}

omit [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] in
/-- The magnetic energy is gauge invariant. -/
theorem plaquetteSum_act (plaq : P → Σ x : V, Λ.Path x x) (g : V → G) (U : E → G) :
    plaquetteSum D plaq (GroupFold.act Λ.src Λ.dst g U) = plaquetteSum D plaq U := by
  have h1 : GroupFold.act Λ.src Λ.dst g U = gaugeAct (Λ := Λ) (fun v ↦ (g v)⁻¹) U := by
    funext e
    simp [GroupFold.act, gaugeAct]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [h1, holonomy_gaugeAct, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul]

/-- The matrix elements of the representation of a charge at `x` and the conjugate one at `y`. -/
def pairElement (D : G →* Matrix n n ℂ) (x y : V) (a b : n × n) (g : V → G) : ℂ :=
  D (g x) a.1 b.1 * star (D (g y) a.2 b.2)

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] in
theorem sum_pairElement_mul (x y : V) (g h : V → G) (a b : n × n) :
    ∑ k, pairElement D x y a k g * pairElement D x y k b h = pairElement D x y a b (g * h) := by
  simp only [pairElement, Pi.mul_apply, map_mul, Matrix.mul_apply, star_sum, star_mul']
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] in
theorem sum_pairElement_self (x y : V) (g : V → G) :
    ∑ a, pairElement D x y a a g = (D (g x)).trace * star (D (g y)).trace := by
  simp only [pairElement]
  rw [Fintype.sum_prod_type, trace, trace, star_sum, sum_mul_sum]
  rfl

/-! ### The partition functions -/

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem neg_mul_plaquetteSum (β β₀ : ℝ) (plaq : P → Σ x : V, Λ.Path x x) :
    (fun U ↦ -(β₀ * β) * plaquetteSum D plaq U) =
      fun U ↦ β₀ * (-β * plaquetteSum D plaq U) := by
  funext U
  ring

/-- **The partition function of the gauge-invariant states**, as a trace with the mean over the
gauge transformations. -/
theorem sum_exp_pure_eq (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (a β β₀ : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) {J : Type*} [Fintype J]
    {φ : J → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ}
    (hφ : IsFixedEigenbasis (groupBasis (noMatterBasis _)) (gaugeHom Λ (noMatter _ D))
      (ksHamiltonian Λ (noMatter _ D) c a β plaq) φ ω) :
    ((∑ j, Real.exp (-(β₀ * ω j)) : ℝ) : ℂ) =
      (NormedSpace.exp (GroupFold.energy c (β₀ * a) fun U ↦ β₀ * (-β * plaquetteSum D plaq U)) *
        GroupFold.gaugeMean Λ.src Λ.dst fun _ ↦ 1).trace := by
  have h3 := sum_exp_eq_sum_twisted (matter := noMatter _ D) (bM := noMatterBasis _) hU
    c a β β₀ plaq (fun _ _ _ _ ↦ rfl) hφ
  have h5 : ∀ (v : V) (g : G) (k : Unit), (noMatterBasis _ v).repr
      (((noMatter _ D v).charge g : Module.End ℂ ℂ) (noMatterBasis _ v k)) k = 1 :=
    fun v g k ↦ by
      change (noMatterBasis _ v).repr (noMatterBasis _ v k) k = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  simp only [h5, univ_unique, sum_const, card_singleton, one_smul, prod_const_one, one_mul] at h3
  rw [Complex.ofReal_sum, h3]
  simp only [GroupFold.gaugeMean, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum,
    smul_eq_mul, one_mul, GroupFold.twisted, neg_mul_plaquetteSum]
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]

/-- **The partition function with a static charge at `x` and the conjugate one at `y ≠ x`.** -/
theorem sum_exp_pair_eq (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (a β β₀ : ℝ)
    (plaq : P → Σ x : V, Λ.Path x x) {x y : V} (hxy : x ≠ y) {J : Type*} [Fintype J]
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ}
    (hφ : IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
      (gaugeHom Λ (quarkPair D x y)) (ksHamiltonian Λ (quarkPair D x y) c a β plaq) φ ω) :
    ((∑ j, Real.exp (-(β₀ * ω j)) : ℝ) : ℂ) = ∑ i,
      (NormedSpace.exp (GroupFold.energy c (β₀ * a) fun U ↦ β₀ * (-β * plaquetteSum D plaq U)) *
        GroupFold.gaugeMean Λ.src Λ.dst (pairElement D x y i i)).trace := by
  have h3 := sum_exp_eq_sum_twisted (matter := quarkPair D x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) hU c a β β₀ plaq
    (fun v g ↦ basisInner_static_charge (fun g ↦ staticColour_hom_mem_unitaryGroup hU g _) g) hφ
  simp only [prod_trace_quarkPair hU hxy] at h3
  rw [Complex.ofReal_sum, h3]
  simp only [GroupFold.gaugeMean, Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum]
  rw [← smul_sum, sum_comm, smul_eq_mul]
  push_cast
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [smul_eq_mul]
  rw [← sum_mul, sum_pairElement_self, GroupFold.twisted, neg_mul_plaquetteSum]

/-- **There is a gauge-invariant state with the two charges**, on a connected lattice. -/
theorem nonempty_of_isFixedEigenbasis_pair [Nonempty n] (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    {a β : ℝ} {plaq : P → Σ x : V, Λ.Path x x} {x y : V} (hxy : x ≠ y) (l : Λ.Path x y)
    {J : Type*} [Fintype J]
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ}
    (hφ : IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
      (gaugeHom Λ (quarkPair D x y)) (ksHamiltonian Λ (quarkPair D x y) c a β plaq) φ ω) :
    Nonempty J := by
  have h3 := sum_exp_eq_sum_twisted (matter := quarkPair D x y)
    (bM := fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) hU c a β 0 plaq
    (fun v g ↦ basisInner_static_charge (fun g ↦ staticColour_hom_mem_unitaryGroup hU g _) g) hφ
  simp only [prod_trace_quarkPair hU hxy] at h3
  -- the trace of a gauge transformation counts the configurations that it fixes
  have h4 : ∀ g : V → G, GroupFold.twisted Λ.src Λ.dst c (0 * a)
      (fun U ↦ -(0 * β) * plaquetteSum D plaq U) g =
        ∑ U : E → G, if GroupFold.act Λ.src Λ.dst g U = U then (1 : ℂ) else 0 := fun g ↦ by
    have h5 : GroupFold.energy (E := E) c (0 * a) (fun U ↦ -(0 * β) * plaquetteSum D plaq U) =
        0 := by
      rw [GroupFold.energy]
      simp
    rw [GroupFold.twisted, h5, NormedSpace.exp_zero, Matrix.one_mul]
    rfl
  -- all terms are nonnegative
  have h5 : ∀ (g : V → G) (U : E → G), GroupFold.act Λ.src Λ.dst g U = U →
      (D (g y)).trace = (D (g x)).trace := fun g U hg ↦ by
    have h6 : GroupFold.act Λ.src Λ.dst g U = gaugeAct (Λ := Λ) (fun v ↦ (g v)⁻¹) U := by
      funext e
      simp [GroupFold.act, gaugeAct]
    have h7 := holonomy_gaugeAct (Λ := Λ) (fun v ↦ (g v)⁻¹) U l
    rw [← h6, hg, inv_inv] at h7
    have h8 : g y = (l.holonomy U)⁻¹ * (g x * l.holonomy U) := by
      rw [eq_inv_mul_iff_mul_eq]
      calc l.holonomy U * g y = g x * ((g x)⁻¹ * l.holonomy U * g y) := by group
        _ = _ := by rw [← h7]
    rw [h8, map_mul, Matrix.trace_mul_comm, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  by_contra hJ
  rw [not_nonempty_iff] at hJ
  rw [Fintype.sum_empty] at h3
  have hc0 : (Fintype.card (V → G) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have h6 := (mul_eq_zero.1 h3.symm).resolve_left hc0
  simp only [h4, mul_sum] at h6
  have h7 : ∑ g : V → G, ∑ U : E → G, (‖(D (g x)).trace‖ ^ 2 *
      if GroupFold.act Λ.src Λ.dst g U = U then (1 : ℝ) else 0) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← h6]
    push_cast
    refine sum_congr rfl fun g _ ↦ sum_congr rfl fun U _ ↦ ?_
    split_ifs with hg
    · rw [h5 g U hg, Complex.ofReal_one, mul_one, mul_one]
      exact (Complex.mul_conj' _).symm
    · simp
  have h8 : 0 < ∑ g : V → G, ∑ U : E → G, (‖(D (g x)).trace‖ ^ 2 *
      if GroupFold.act Λ.src Λ.dst g U = U then (1 : ℝ) else 0) := by
    refine sum_pos' (fun g _ ↦ sum_nonneg fun U _ ↦ by positivity) ⟨1, mem_univ _,
      sum_pos' (fun U _ ↦ by positivity) ⟨1, mem_univ _, ?_⟩⟩
    have h9 : GroupFold.act Λ.src Λ.dst (1 : V → G) (1 : E → G) = 1 := by
      funext e
      simp [GroupFold.act]
    rw [ite_eq_left h9, mul_one, Pi.one_apply, map_one, trace_one, Complex.norm_natCast]
    have : 0 < Fintype.card n := Fintype.card_pos
    positivity
  exact h8.ne' h7

/-! ### Confinement -/

/-- **Confinement at every low temperature, in time slices, for a finite gauge group with the
magnetic term.** Let `h = Σ_g w(g) (1 - Θ_g)` with a class function `w ≥ 0`, `w(g⁻¹) = w(g)`, whose
support generates `G`, and let `D` be a unitary representation of dimension `N ≥ 1` in which a
central element acts by a number `≠ 1`. For every `k` there are `C ≥ 1` and `ε₀, y₀ > 0` such that
for `H = a Σ_e h_e + β Σ_p (tr D(U_p) + h.c.)` on every finite lattice with at most `k` links and
`k` plaquettes at a vertex, the plaquettes having between one and four links: if `β₁ a ≥ y₀`,
`β₁ |β| ≤ ε₀` and `(m + 1) β₁ ≤ β₀`, then for `x ≠ y`

`0 < Σ_i e^{-β₀ ω₀_i}` and `Σ_j e^{-β₀ ω_j} ≤ (C e^{-ℓ(x)})^{m+1} Σ_i e^{-β₀ ω₀_i}`

for the energies `ω₀_i` of the gauge-invariant states and `ω_j` of those with a static charge `D` at
`x` and the conjugate one at `y`, and every function `ℓ`, `ℓ(y) = 0`, that changes by at most one
along a link. -/
theorem exists_sum_exp_pair_le_pow [Nonempty n] {w : G → ℝ} (hw : ClassHeat.IsLaplaceWeight w)
    (hgen : Subgroup.closure {g | w g ≠ 0} = ⊤) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hz : ∃ z ∈ Subgroup.center G, ∃ ζ : ℂ, ζ ≠ 1 ∧ D z = ζ • 1) (k : ℕ) :
    ∃ C ε₀ y₀ : ℝ, 1 ≤ C ∧ 0 < ε₀ ∧ 0 < y₀ ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x},
      (∀ v, #{e | Λ.src e = v ∨ Λ.dst e = v} ≤ k) →
      (∀ v, #{p | v ∈ (plaq p).2.links.biUnion fun e ↦ {Λ.src e, Λ.dst e}} ≤ k) →
      (∀ p, (plaq p).2.links.Nonempty) → (∀ p, #(plaq p).2.links ≤ 4) →
      ∀ {a β β₀ : ℝ} (β₁ : ℝ) (m : ℕ), 0 < β₁ → (m + 1) * β₁ ≤ β₀ → y₀ ≤ β₁ * a → β₁ * |β| ≤ ε₀ →
      ∀ {x y : V}, x ≠ y → ∀ {J₀ J : Type*} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index n → ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))}
        {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsFixedEigenbasis (groupBasis (noMatterBasis _)) (gaugeHom Λ (noMatter _ D))
          (ksHamiltonian Λ (noMatter _ D) (ClassHeat.laplace w) a β plaq) φ₀ ω₀ →
        IsFixedEigenbasis (groupBasis fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n))
          (gaugeHom Λ (quarkPair D x y))
          (ksHamiltonian Λ (quarkPair D x y) (ClassHeat.laplace w) a β plaq) φ ω →
        ∀ ℓ : V → ℕ, ℓ y = 0 →
          (∀ e, ℓ (Λ.src e) ≤ ℓ (Λ.dst e) + 1 ∧ ℓ (Λ.dst e) ≤ ℓ (Λ.src e) + 1) →
          0 < ∑ i, Real.exp (-(β₀ * ω₀ i)) ∧
          ∑ j, Real.exp (-(β₀ * ω j)) ≤ (C * Real.exp (-(ℓ x : ℝ))) ^ (m + 1) *
            ∑ i, Real.exp (-(β₀ * ω₀ i)) := by
  classical
  obtain ⟨γ, hγ⟩ := ClassHeat.exists_isGappedKernel_laplace hw hgen
  obtain ⟨z₀, hzc, ζ, hζ1, hz₀⟩ := hz
  have hcen : ∀ u, z₀ * u = u * z₀ := fun u ↦ (Subgroup.mem_center_iff.1 hzc u).symm
  set c := ClassHeat.laplace w with hc
  have hcr : ClassHeat.IsReal c := ClassHeat.isReal_laplace hw
  have hneg := ClassHeat.laplace_nonpos hw
  set M : ℝ := (Fintype.card G : ℝ) with hM
  have hM0 : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN1 : 1 ≤ N := Nat.one_le_cast.2 (Fintype.card_pos (α := n))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set X : ℝ := 2 ^ 4 * Real.exp 32 with hX
  have hX0 : 1 ≤ X := by
    have h2 : 1 ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
    linarith
  set θ : ℝ := (64 * (k + 1) * X)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθX : 64 * (k + 1) * X * θ = 1 := mul_inv_cancel₀ (by positivity)
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_nonneg hk (zero_le_one.trans hX0)])
  set Y : ℝ := Real.exp 8 with hY
  have hY0 : 1 ≤ Y := Real.one_le_exp (by norm_num)
  set δ : ℝ := (64 * (k + 1) * Y)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδY : 64 * (k + 1) * Y * δ = 1 := mul_inv_cancel₀ (by positivity)
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [mul_nonneg hk (zero_le_one.trans hY0)])
  set K : ℝ := 32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 with hK
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 64 * Real.exp 4 := by linarith [Real.one_le_exp (x := 4) (by norm_num)]
    have h3 : 1 ≤ (64 * Real.exp 4) ^ 2 := one_le_pow₀ h2
    exact one_le_mul_of_one_le_of_one_le (by linarith) h3
  have h₁ : (k : ℝ) * (θ * X) ≤ 1 / 64 := by nlinarith [mul_pos hθ0 (zero_lt_one.trans_le hX0)]
  have h₂ : (k : ℝ) * (δ * Y) ≤ 1 / 64 := by nlinarith [mul_pos hδ0 (zero_lt_one.trans_le hY0)]
  have hγ0 := hγ.pos
  refine ⟨N ^ 2 * K, θ / (4 * N), M / (δ * γ), one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN1) hK1,
    by positivity, by positivity, fun {V E P} _ _ _ _ _ {Λ plaq} hdeg hdegp hne hlen {a β β₀} β₁ m
      hβ₁ hm hae hβ {x y} hxy {J₀ J} _ _ {φ₀ φ ω₀ ω} h₀ hφ ℓ hℓy hℓ ↦ ?_⟩
  have ha : 0 < a := pos_of_mul_pos_right ((by positivity : 0 < M / (δ * γ)).trans_le hae) hβ₁.le
  have hsmall : ∀ t, β₁ * a ≤ t → M * Real.exp (-(t * γ)) ≤ δ := fun t ht ↦ by
    have h2 := hae.trans ht
    rw [div_le_iff₀ (by positivity)] at h2
    have h4 := Real.add_one_le_exp (t * γ)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have hheat : ∀ g, |M * ClassHeat.weight c (β₁ * a) g - 1| ≤ δ := fun g ↦ by
    have h1 := ClassHeat.abs_weight_sub_le hγ (mul_pos hβ₁ ha).le g
    have h2 : M * ClassHeat.weight c (β₁ * a) g - 1 =
        M * (ClassHeat.weight c (β₁ * a) g - M⁻¹) := by field_simp
    rw [h2, abs_mul, abs_of_pos hM0]
    exact (mul_le_mul_of_nonneg_left h1 hM0.le).trans (hsmall _ le_rfl)
  -- the magnetic term
  set B : ℝ := β₁ * |β| * (2 * N) with hB
  have hB0 : 0 ≤ B := by positivity
  have hmag : Real.exp B - 1 ≤ θ := by
    rw [le_div_iff₀ (by positivity)] at hβ
    have h3 : B ≤ θ / 2 := by linarith
    have h4 := Real.abs_exp_sub_one_le (x := θ / 2) (by
      rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (by positivity : 0 < θ / 2)] at h4
    have h5 := (le_abs_self _).trans h4
    have h6 := Real.exp_le_exp.2 h3
    linarith
  set v : P → (E → G) → ℝ := fun p U ↦
    β₁ * (-β * (2 * (D ((plaq p).2.holonomy U)).trace.re)) with hv
  have hvs : (fun U ↦ β₁ * (-β * plaquetteSum D plaq U)) = fun U ↦ ∑ p, v p U := by
    funext U
    rw [plaquetteSum, mul_sum, mul_sum]
  have hvB : ∀ p U, |v p U| ≤ B := fun p U ↦ by
    have h1 : |(D ((plaq p).2.holonomy U)).trace.re| ≤ N :=
      (Complex.abs_re_le_norm _).trans (norm_trace_le hU _)
    rw [hv, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hβ₁, abs_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_two) (by positivity)
  have hvl : ∀ p U U', (∀ e ∈ (plaq p).2.links, U e = U' e) → v p U = v p U' :=
    fun p U U' h1 ↦ by rw [hv]; simp only [holonomy_congr (plaq p).2 h1]
  -- one time slice
  set ε : ℝ := K * Real.exp (-(ℓ x : ℝ)) with hε
  have hzD : ∀ g i j, D (z₀ * g) i j = ζ * D g i j := fun g i j ↦ by
    rw [map_mul, hz₀, Matrix.smul_mul, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hd : ∀ i j : n × n, EntryDominated
      (NormedSpace.exp (GroupFold.energy c (β₁ * a) fun U ↦ β₁ * (-β * plaquetteSum D plaq U)) *
        GroupFold.gaugeMean Λ.src Λ.dst (pairElement D x y i j))
      ((ε : ℂ) • (NormedSpace.exp (GroupFold.energy c (β₁ * a) fun U ↦
        β₁ * (-β * plaquetteSum D plaq U)) * GroupFold.gaugeMean Λ.src Λ.dst fun _ ↦ 1)) :=
    fun i j ↦ by
      have h1 := GroupFold.entryDominated_charges (src := Λ.src) (dst := Λ.dst) (c := c) hneg
        (mul_pos hβ₁ ha).le hheat hδ1.le hmag hθ1 (T := fun p ↦ (plaq p).2.links) hvl hvB hB0
        (φ := fun g ↦ D g i.1 j.1) (ψ := fun g ↦ star (D g i.2 j.2))
        (fun g ↦ entry_norm_bound_of_unitary (hU g) _ _)
        (fun g ↦ by rw [norm_star]; exact entry_norm_bound_of_unitary (hU g) _ _) hcen hζ1
        (fun h1 ↦ hζ1 (star_injective (h1.trans (star_one ℂ).symm))) (fun g ↦ hzD g _ _)
        (fun g ↦ by rw [hzD, star_mul']) hne hlen hdegp hdeg h₁ h₂ (x := x) hℓy hℓ fun p ↦ by
          have h4 := isGapless_path hℓ (plaq p).2
          rwa [Finset.insert_eq_of_mem (mem_ends_of_links_nonempty (plaq p).2 (hne p))] at h4
      have h2 := h1.smul (r := (Fintype.card (V → G) : ℝ)⁻¹) (by positivity)
      rw [hvs, GroupFold.gaugeMean, GroupFold.gaugeMean, Matrix.mul_smul, Matrix.mul_smul,
        smul_comm]
      exact h2
  have key := GroupFold.norm_sum_trace_gaugeMean_le (src := Λ.src) (dst := Λ.dst) hcr hneg ha.le
    (v := fun U ↦ -β * plaquetteSum D plaq U) (fun g U ↦ by rw [plaquetteSum_act])
    (sum_pairElement_mul x y) m hm hd
  have hZ := sum_exp_pure_eq hU a β β₀ plaq h₀
  rw [← sum_exp_pair_eq hU a β β₀ plaq hxy hφ, ← hZ, Complex.ofReal_re, Complex.norm_real,
    Fintype.card_prod, Nat.cast_mul, ← hN, hε, ← mul_assoc, ← sq] at key
  refine ⟨?_, (Real.le_norm_self _).trans key⟩
  -- the partition function is positive
  have hs : β₁ * a ≤ β₀ * a := mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_left hβ₁.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).trans hm)
    ha.le
  have hs0 : 0 ≤ β₀ * a := (mul_pos hβ₁ ha).le.trans hs
  have h3 := sum_exp_eq_sum_twisted (matter := noMatter _ D) (bM := noMatterBasis _) hU
    c a β β₀ plaq (fun _ _ _ _ ↦ rfl) h₀
  have h5 : ∀ (v : V) (g : G) (k : Unit), (noMatterBasis _ v).repr
      (((noMatter _ D v).charge g : Module.End ℂ ℂ) (noMatterBasis _ v k)) k = 1 :=
    fun v g k ↦ by
      change (noMatterBasis _ v).repr (noMatterBasis _ v k) k = 1
      rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  simp only [h5, univ_unique, sum_const, card_singleton, one_smul, prod_const_one, one_mul] at h3
  obtain ⟨B', hB'⟩ : ∃ B', ∀ U : E → G, |(-(β₀ * β) * plaquetteSum D plaq U)| ≤ B' :=
    ⟨∑ U : E → G, |(-(β₀ * β) * plaquetteSum D plaq U)|, fun U ↦
      single_le_sum (f := fun U : E → G ↦ |(-(β₀ * β) * plaquetteSum D plaq U)|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ U)⟩
  choose r hr hr1 hr2 using GroupFold.exists_twisted_eq Λ.src Λ.dst hcr hneg hs0 hB'
  have hr0 : ∀ g, 0 < r g := fun g ↦ by
    refine lt_of_lt_of_le (mul_pos (Real.exp_pos _) (prod_pos fun e _ ↦ ?_)) (hr1 g)
    have h6 := (ClassHeat.abs_loop_sub_one_le hγ hs0 (g (Λ.src e)) (g (Λ.dst e))).trans
      (hsmall _ hs)
    linarith [(_root_.abs_le.1 h6).1]
  have h6 : ∑ i, Real.exp (-(β₀ * ω₀ i)) = (Fintype.card (V → G) : ℝ)⁻¹ * ∑ g, r g := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, h3]
    simp only [hr]
    push_cast
    rfl
  rw [h6]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos))
    (sum_pos (fun g _ ↦ hr0 g) univ_nonempty)

end GroupElement

end LGT

end
