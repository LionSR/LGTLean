/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Leakage
import LGTLean.Models.PureFlux.StrongCoupling

/-!
# The strong-coupling expansion of the untruncated `U(1)` theory with matter

The `U(1)` Kogut–Susskind Hamiltonian with matter on an arbitrary finite lattice, without
truncation of the integer fluxes,

`H = (g² / 2) Σ_e E_e² + Σ_v m_v n_v + Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)
  + Σ_p (β_p W_p + h.c.)`,

for staggered fermions and for hard-core bosons, with arbitrary nonzero masses `m_v`, for instance
staggered ones. For vanishing `t` and `β` the ground state has no flux and the vertices of negative
mass occupied. Let `Δ ≤ g² / 2` and `Δ ≤ |m_v|` for all `v`, let `v = Σ_e |t_e| + 2 Σ_p |β_p|` and
`5 v ≤ Δ`. Then `H` has a ground state, unique up to a factor, separated by at least
`Δ - (9 / 4) v` from every other eigenvalue, and with the energy

`Σ_v min(m_v, 0) - Σ_e |t_e|² / (g² / 2 + |m_{src e}| + |m_{dst e}|) - Σ_p 4 |β_p|² / (g² n_p)`

up to `(125 / 8) v³ / Δ²`, where the second sum runs over the links between vertices with masses of
opposite sign, on which a pair can be created, and `n_p = Σ_e l_p(e)²` for the flux `l_p` of the
loop `p` (`LGT.FluxMatter.exists_vacuum_fermionicHamiltonian`,
`LGT.FluxMatter.exists_vacuum_hamiltonian`). To this order the statistics of the matter does not
enter.

The condition and the error bound contain the sum of the couplings of all terms; the statement is
for a fixed finite lattice.

*Source.* The strong-coupling limit with staggered matter: Banks, Susskind and Kogut, Phys. Rev. D
13 (1976) 1043, for the Schwinger model; Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines
1077–1104, describe the expansion without dynamical matter. The error bounds are not in the sources; the method is
that of Bravyi, DiVincenzo and Loss, arXiv:1105.0675.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson PureFlux

section Hilbert

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hamiltonian with staggered fermions on the Hilbert space** of the square-summable
functions of occupations and fluxes, without a truncation of the fluxes: the electric and mass
energies with their maximal domain plus the bounded magnetic and hopping terms. -/
def hilbertFermionicHamiltonian [LinearOrder V] : ℓ²(Config F V E, ℂ) →ₗ.[ℂ] ℓ²(Config F V E, ℂ) :=
  (extendL2 (configBasis F V E)
      (∑ a, flowTerms χ u hc Λ s plaq β t (fermionHops χ u hc Λ s).1 (fermionHops χ u hc Λ s).2 a) :
    ℓ²(Config F V E, ℂ) →ₗ[ℂ] ℓ²(Config F V E, ℂ)) +ᵥ diagonalOperator (diagEnergy f m)

/-- **The Hamiltonian with hard-core bosons on the Hilbert space**, without a truncation of the
fluxes. -/
def hilbertHamiltonian : ℓ²(Config F V E, ℂ) →ₗ.[ℂ] ℓ²(Config F V E, ℂ) :=
  (extendL2 (configBasis F V E)
      (∑ a, flowTerms χ u hc Λ s plaq β t (hardCoreHops χ u hc Λ s).1
        (hardCoreHops χ u hc Λ s).2 a) :
    ℓ²(Config F V E, ℂ) →ₗ[ℂ] ℓ²(Config F V E, ℂ)) +ᵥ diagonalOperator (diagEnergy f m)

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

include hloop

theorem isSelfAdjoint_hilbertFermionicHamiltonian [LinearOrder V] :
    IsSelfAdjoint (hilbertFermionicHamiltonian χ u hc Λ s plaq β f m t) :=
  (isDiagonalAddTerms_fermionicHamiltonian χ u hc Λ s plaq β f m t
    hloop).isSelfAdjoint_vadd_diagonalOperator

theorem isSelfAdjoint_hilbertHamiltonian :
    IsSelfAdjoint (hilbertHamiltonian χ u hc Λ s plaq β f m t) :=
  (isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t
    hloop).isSelfAdjoint_vadd_diagonalOperator

/-- It extends the Hamiltonian on the finitely supported functions. -/
theorem toL2_mem_graph_hilbertFermionicHamiltonian [LinearOrder V] (x : StateSpace ℂ F V E) :
    (toL2 (configBasis F V E) x,
        toL2 (configBasis F V E) (hermitianFermionicHamiltonian χ u hc Λ s plaq β f m t x)) ∈
      (hilbertFermionicHamiltonian χ u hc Λ s plaq β f m t).graph :=
  (isDiagonalAddTerms_fermionicHamiltonian χ u hc Λ s plaq β f m t hloop).toL2_mem_graph x

/-- It extends the Hamiltonian on the finitely supported functions. -/
theorem toL2_mem_graph_hilbertHamiltonian (x : StateSpace ℂ F V E) :
    (toL2 (configBasis F V E) x,
        toL2 (configBasis F V E) (hermitianHamiltonian χ u hc Λ s plaq β f m t x)) ∈
      (hilbertHamiltonian χ u hc Λ s plaq β f m t).graph :=
  (isDiagonalAddTerms_hamiltonian χ u hc Λ s plaq β f m t hloop).toL2_mem_graph x

end Hilbert

/-! ### The mass energy -/

section Mass

variable {V : Type*} [Fintype V] (m : V → ℝ)

/-- The occupation of least mass energy: the vertices with negative mass are occupied. -/
def vacuumOcc (v : V) : Bool := decide (m v < 0)

/-- The energy of the mass term above its minimum is the sum of `|m_v|` over the vertices whose
occupation differs from that of the vacuum. -/
theorem massEnergy_eq (occ : V → Bool) :
    (∑ v, if occ v then m v else 0) =
      ∑ v, min (m v) 0 + ∑ v, if occ v = vacuumOcc m v then 0 else |m v| := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vacuumOcc]
  rcases lt_or_ge (m v) 0 with h | h
  · rw [min_eq_left h.le, abs_of_neg h, decide_eq_true h]
    cases occ v <;> simp
  · rw [min_eq_right h, abs_of_nonneg h, decide_eq_false (not_lt.mpr h)]
    cases occ v <;> simp

variable [DecidableEq V]

/-- The mass energy of the vacuum with one particle moved from `y` to `x`. -/
theorem massEnergy_hopCfg {x y : V} (hxy : x ≠ y) (hy : vacuumOcc m y = true)
    (hx : vacuumOcc m x = false) :
    (∑ v, if hopCfg x y (vacuumOcc m) v then m v else 0) =
      ∑ v, min (m v) 0 + (|m x| + |m y|) := by
  have h : ∀ v, (if hopCfg x y (vacuumOcc m) v = vacuumOcc m v then 0 else |m v|) =
      (if v = x then |m x| else 0) + if v = y then |m y| else 0 := fun v ↦ by
    by_cases hvx : v = x
    · subst hvx
      simp [hopCfg, hx, hxy]
    · by_cases hvy : v = y
      · subst hvy
        simp [hopCfg, hxy.symm, hy]
      · simp [hopCfg, hvx, hvy]
  rw [massEnergy_eq, Finset.sum_congr rfl fun v _ ↦ h v, Finset.sum_add_distrib]
  simp

end Mass

/-! ### The vacuum of the `U(1)` theory -/

section Vacuum

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (m : V → ℝ) (t : E → ℂ) {g2 Δ : ℝ}

/-- The electric and mass energy `(g² / 2) Σ_e l_e² + Σ_v m_v n_v` of a configuration. -/
abbrev u1Energy (g2 : ℝ) (m : V → ℝ) : Config ℤ V E → ℝ :=
  diagEnergy (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m

omit [DecidableEq V] [DecidableEq E] in
/-- The vacuum has no flux and the mass energy of the vertices with negative mass. -/
theorem u1Energy_vacuum (g2 : ℝ) :
    u1Energy g2 m ((vacuumOcc m, 0) : Config ℤ V E) = ∑ v, min (m v) 0 := by
  rw [u1Energy, diagEnergy, massEnergy_eq]
  simp

omit [DecidableEq V] [DecidableEq E] in
/-- **The gap of the electric and mass energy** above the vacuum. -/
theorem vacuum_add_le_u1Energy (hg : 0 < g2) (hΔg : Δ ≤ g2 / 2) (hΔm : ∀ v, Δ ≤ |m v|)
    {q : Config ℤ V E} (hq : q ≠ (vacuumOcc m, 0)) :
    u1Energy g2 m ((vacuumOcc m, 0) : Config ℤ V E) + Δ ≤ u1Energy g2 m q := by
  classical
  have h0 : 0 ≤ electricEnergy g2 q.2 := Finset.sum_nonneg fun e _ ↦ by positivity
  rw [u1Energy_vacuum]
  change _ ≤ electricEnergy g2 q.2 + ∑ v, if q.1 v then m v else 0
  rw [massEnergy_eq]
  have h1 : ∀ v ∈ Finset.univ, (0 : ℝ) ≤ if q.1 v = vacuumOcc m v then 0 else |m v| :=
    fun v _ ↦ by split_ifs <;> positivity
  by_cases h2 : q.2 = 0
  · have h3 : q.1 ≠ vacuumOcc m := fun h ↦ hq (Prod.ext h h2)
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h3
    have h4 := Finset.single_le_sum h1 (Finset.mem_univ v)
    rw [ite_eq_right hv] at h4
    linarith [hΔm v]
  · linarith [half_le_electricEnergy hg h2, Finset.sum_nonneg h1]

/-- The energy of the vacuum with one pair created on a link. -/
theorem u1Energy_hop {x y : V} (e : E) {i : ℤ} (hi : i ^ 2 = 1) (hxy : x ≠ y)
    (h : hopAmp ℂ x y (vacuumOcc m) ≠ 0) :
    u1Energy g2 m ((hopCfg x y (vacuumOcc m), Pi.single e i) : Config ℤ V E) -
      ∑ v, min (m v) 0 = g2 / 2 + (|m x| + |m y|) := by
  obtain ⟨hy, hx⟩ := hopAmp_ne_zero h
  have h1 : electricEnergy g2 (Pi.single e i : E → ℤ) = g2 / 2 := by
    rw [electricEnergy_eq, Finset.sum_eq_single e]
    · rw [Pi.single_eq_same, hi]
      simp
    · intro e' _ h
      rw [Pi.single_eq_of_ne h, zero_pow two_ne_zero]
    · simp
  change electricEnergy g2 (Pi.single e i : E → ℤ) +
    (∑ v, if hopCfg x y (vacuumOcc m) v then m v else 0) - _ = _
  rw [massEnergy_hopCfg m hxy hy hx, h1]
  ring

/-- The energy of the vacuum to second order: the masses of the occupied vertices, the virtual
pairs on the links between masses of opposite sign, and the virtual flux loops. -/
def secondOrderEnergy (g2 : ℝ) : ℝ :=
  ∑ v, min (m v) 0 -
    ((∑ e, if m (Λ.src e) * m (Λ.dst e) < 0 then
        ‖t e‖ ^ 2 / (g2 / 2 + (|m (Λ.src e)| + |m (Λ.dst e)|)) else 0) +
      ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ)))

private theorem exists_vacuum_flowTerms
    {A B : E → Module.End ℂ (StateSpace ℂ ℤ V E)} {ε ε' : E → (V → Bool) → ℂ}
    (hAB : ∀ e, IsAdjointPair (configBasis ℤ V E) (A e) (B e)
      (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + 1)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - 1))))
    (hε : ∀ e occ, ‖ε e occ‖ = 1) (hε' : ∀ e occ, ‖ε' e occ‖ = 1)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2) (hΔm : ∀ v, Δ ≤ |m v|)
    (hv : 5 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ≤ Δ)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
    (hne : ∀ p, (plaq p).2.flow ≠ 0) :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config ℤ V E, ℂ)), x₀ ≠ 0 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ ((extendL2 (configBasis ℤ V E)
          (∑ a, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t A B a) :
        ℓ²(Config ℤ V E, ℂ) →ₗ[ℂ] ℓ²(Config ℤ V E, ℂ)) +ᵥ
          diagonalOperator (u1Energy (E := E) g2 m)).graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ ((extendL2 (configBasis ℤ V E)
          (∑ a, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t A B a) :
        ℓ²(Config ℤ V E, ℂ) →ₗ[ℂ] ℓ²(Config ℤ V E, ℂ)) +ᵥ
          diagonalOperator (u1Energy (E := E) g2 m)).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ε₀ + (Δ - 9 / 4 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖)) ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β m t g2| ≤
        125 / 8 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 := by
  have hg : 0 < g2 := by linarith
  have hD : IsDiagonalAddTerms (configBasis ℤ V E) _ (u1Energy g2 m) _ _ :=
    isDiagonalAddTerms_flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
    (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t hAB fun e occ ↦ (hε e occ).le
  have hC : ∑ a, termBound β t a = ∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖ := by
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    rfl
  have hE : ∀ q : Config ℤ V E, u1Energy g2 m q =
      electricEnergy g2 q.2 + ∑ v, if q.1 v then m v else 0 := fun _ ↦ rfl
  have hE₀ := u1Energy_vacuum (E := E) m g2
  have hgap := fun q ↦ vacuum_add_le_u1Energy (E := E) (q := q) m hg hΔg hΔm
  -- the terms on the vacuum
  set o := vacuumOcc m
  set S : (E ⊕ E) ⊕ (P ⊕ P) → Config ℤ V E := Sum.elim
    (Sum.elim (fun e ↦ (hopCfg (Λ.src e) (Λ.dst e) o, Pi.single e 1))
      fun e ↦ (hopCfg (Λ.dst e) (Λ.src e) o, Pi.single e (-1)))
    fun p ↦ (o, (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ) p)
  set a : (E ⊕ E) ⊕ (P ⊕ P) → ℂ := Sum.elim
    (Sum.elim (fun e ↦ t e * (ε e o * hopAmp ℂ (Λ.src e) (Λ.dst e) o))
      fun e ↦ star (t e) * (ε' e o * hopAmp ℂ (Λ.dst e) (Λ.src e) o))
    (Sum.elim β fun p ↦ star (β p))
  have hvec : (∑ a, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t A B a)
      (configBasis ℤ V E (o, 0)) = ∑ q, a q • configBasis ℤ V E (S q) := by
    rw [LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      change (t e • A e + star (t e) • B e) _ = _
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, (hAB e).left,
        (hAB e).right, smul_smul, smul_smul]
      simp only [Pi.zero_apply, zero_add, zero_sub]
      rfl
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h1 := isAdjointPair_wilsonLoop (integerPairing c) 1 (integerPairing_one c) Λ s
        (plaq p).2
      change (β p • (system (integerPairing c) 1 (integerPairing_one c) Λ s).wilsonLoop (plaq p).2 +
        star (β p) • (system (integerPairing c) 1 (integerPairing_one c) Λ s).wilsonLoop
          (plaq p).2.reverse) _ = _
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1.left, h1.right,
        one_smul, one_smul]
      simp only [Pi.zero_apply, zero_add, zero_sub, smul_eq_mul, mul_one]
      rfl
  have hhop : ∀ {x y : V}, x ≠ y → hopAmp ℂ x y o ≠ 0 → hopCfg x y o ≠ o := by
    intro x y hxy h h1
    have h2 := congrFun h1 x
    rw [(hopAmp_ne_zero h).2] at h2
    simp [hopCfg] at h2
  have hinl : ∀ {e}, a (.inl (.inl e)) ≠ 0 → hopAmp ℂ (Λ.src e) (Λ.dst e) o ≠ 0 := fun h ↦
    right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hinr : ∀ {e}, a (.inl (.inr e)) ≠ 0 → hopAmp ℂ (Λ.dst e) (Λ.src e) o ≠ 0 := fun h ↦
    right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have hS1 : ∀ q, a (.inl q) ≠ 0 → (S (.inl q)).1 ≠ o := by
    rintro (e | e) h
    · exact hhop (hloop e) (hinl h)
    · exact hhop (hloop e).symm (hinr h)
  have hsingle : ∀ {e e' : E} {i j : ℤ}, i ≠ 0 → (Pi.single e i : E → ℤ) = Pi.single e' j →
      e = e' ∧ i = j := by
    intro e e' i j hi h
    have h1 := congrFun h e
    rw [Pi.single_eq_same] at h1
    by_cases h2 : e = e'
    · subst h2
      rw [Pi.single_eq_same] at h1
      exact ⟨rfl, h1⟩
    · rw [Pi.single_eq_of_ne h2] at h1
      exact absurd h1 hi
  have hS : Set.InjOn S {q | a q ≠ 0} := by
    rintro (q | p) hq (q' | p') hq' h
    · congr 1
      have h1 := congrArg Prod.snd h
      rcases q with e | e <;> rcases q' with e' | e' <;>
        obtain ⟨h2, h3⟩ := hsingle (by decide) h1
      · rw [h2]
      · exact absurd h3 (by decide)
      · exact absurd h3 (by decide)
      · rw [h2]
    · exact absurd (congrArg Prod.fst h) (hS1 q hq)
    · exact absurd (congrArg Prod.fst h).symm (hS1 q' hq')
    · exact congrArg _ (hinj (congrArg Prod.snd h))
  have hS₀ : ∀ q, a q ≠ 0 → S q ≠ (o, 0) := by
    rintro (q | p | p) hq h
    · exact hS1 q hq (congrArg Prod.fst h)
    · exact hne p (congrArg Prod.snd h)
    · exact neg_ne_zero.mpr (hne p) (congrArg Prod.snd h)
  obtain ⟨ε₀, x₀, h1, h2, -, h4, h5⟩ := hD.exists_groundState (k₀ := (o, 0)) hΔ hgap
    (by rwa [hC]) hvec hS hS₀
  rw [hC] at h4 h5
  rw [hE₀] at h4 h5
  have hv0 : 0 ≤ ∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖ := by positivity
  -- the second-order energy
  have hm0 : ∀ v, m v ≠ 0 := fun v h ↦ by
    have h1 := hΔm v
    rw [h, abs_zero] at h1
    linarith
  have hsum : ∑ q, ‖a q‖ ^ 2 / (u1Energy g2 m (S q) -
      ∑ v, min (m v) 0) =
      (∑ e, if m (Λ.src e) * m (Λ.dst e) < 0 then
          ‖t e‖ ^ 2 / (g2 / 2 + (|m (Λ.src e)| + |m (Λ.dst e)|)) else 0) +
        ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      have ha : ‖a (.inl (.inl e))‖ = ‖t e‖ * ‖hopAmp ℂ (Λ.src e) (Λ.dst e) o‖ := by
        change ‖t e * (ε e o * _)‖ = _
        rw [norm_mul, norm_mul, hε, one_mul]
      have ha' : ‖a (.inl (.inr e))‖ = ‖t e‖ * ‖hopAmp ℂ (Λ.dst e) (Λ.src e) o‖ := by
        change ‖star (t e) * (ε' e o * _)‖ = _
        rw [norm_mul, norm_mul, hε', one_mul, norm_star]
      have ho : ∀ v, o v = decide (m v < 0) := fun _ ↦ rfl
      rcases lt_or_gt_of_ne (hm0 (Λ.src e)) with hs | hs <;>
        rcases lt_or_gt_of_ne (hm0 (Λ.dst e)) with hd | hd
      · rw [ite_eq_right (not_lt.mpr (mul_pos_of_neg_of_neg hs hd).le), ha, ha']
        simp [hopAmp, ho, hs, hd]
      · have h6 : hopAmp ℂ (Λ.dst e) (Λ.src e) o = 1 := by
          simp [hopAmp, ho, hs, not_lt.mpr hd.le]
        have h7 : hopAmp ℂ (Λ.src e) (Λ.dst e) o = 0 := by
          simp [hopAmp, ho, hs]
        have h8 := u1Energy_hop (g2 := g2) m e (i := -1) (by norm_num)
          (hloop e).symm (by rw [h6]; exact one_ne_zero)
        change _ + ‖a (.inl (.inr e))‖ ^ 2 / (u1Energy g2 m
          ((hopCfg (Λ.dst e) (Λ.src e) o, Pi.single e (-1)) : Config ℤ V E) - _) = _
        rw [ite_eq_left (mul_neg_of_neg_of_pos hs hd), h8, ha, ha', h6, h7, norm_zero, norm_one,
          mul_zero, mul_one, zero_pow two_ne_zero, zero_div, zero_add, add_comm |m _|]
      · have h6 : hopAmp ℂ (Λ.dst e) (Λ.src e) o = 0 := by
          simp [hopAmp, ho, hd]
        have h7 : hopAmp ℂ (Λ.src e) (Λ.dst e) o = 1 := by
          simp [hopAmp, ho, hd, not_lt.mpr hs.le]
        have h8 := u1Energy_hop (g2 := g2) m e (i := 1) (by norm_num)
          (hloop e) (by rw [h7]; exact one_ne_zero)
        change ‖a (.inl (.inl e))‖ ^ 2 / (u1Energy g2 m
          ((hopCfg (Λ.src e) (Λ.dst e) o, Pi.single e 1) : Config ℤ V E) - _) + _ = _
        rw [ite_eq_left (mul_neg_of_pos_of_neg hs hd), h8, ha, ha', h6, h7, norm_zero, norm_one,
          mul_zero, mul_one, zero_pow two_ne_zero, zero_div, add_zero]
      · rw [ite_eq_right (not_lt.mpr (mul_pos hs hd).le), ha, ha']
        simp [hopAmp, ho, not_lt.mpr hs.le, not_lt.mpr hd.le]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h6 : ∀ l : E → ℤ, u1Energy g2 m
          ((o, l) : Config ℤ V E) - ∑ v, min (m v) 0 = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℝ) := by
        intro l
        have h7 : u1Energy g2 m ((o, 0) : Config ℤ V E) = _ := hE₀
        rw [hE] at h7 ⊢
        rw [show electricEnergy g2 (0 : E → ℤ) = 0 by simp [electricEnergy], zero_add] at h7
        rw [h7, add_sub_cancel_right, electricEnergy_eq]
      have h7 : ‖a (.inr (.inr p))‖ = ‖β p‖ := norm_star _
      have h8 : ‖a (.inr (.inl p))‖ = ‖β p‖ := rfl
      have h9 : ∑ e, (-(plaq p).2.flow) e ^ 2 = ∑ e, (plaq p).2.flow e ^ 2 :=
        Finset.sum_congr rfl fun e _ ↦ neg_sq _
      change ‖a (.inr (.inl p))‖ ^ 2 / (u1Energy g2 m ((o, (plaq p).2.flow) : Config ℤ V E) - _) +
        ‖a (.inr (.inr p))‖ ^ 2 / (u1Energy g2 m ((o, -(plaq p).2.flow) : Config ℤ V E) - _) = _
      rw [h6, h6, h7, h8, h9, ← two_mul]
      ring
  rw [hsum] at h5
  refine ⟨ε₀, x₀, h1, h2, fun z x hx0 hx ↦ ?_, h5⟩
  obtain ⟨h6, h7⟩ := h4 z x hx0 hx
  refine ⟨h6, h7.imp_right fun h8 ↦ ?_⟩
  have h9 : 125 / 8 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 ≤
      5 / 8 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) := by
    rw [div_le_iff₀ (by positivity)]
    set w := ∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖
    calc 125 / 8 * w ^ 3 = 5 / 8 * w * (5 * w) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h10 : (0 : ℝ) ≤ (∑ e, if m (Λ.src e) * m (Λ.dst e) < 0 then
      ‖t e‖ ^ 2 / (g2 / 2 + (|m (Λ.src e)| + |m (Λ.dst e)|)) else 0) +
        ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ)) := by
    refine add_nonneg (Finset.sum_nonneg fun e _ ↦ ?_) (Finset.sum_nonneg fun p _ ↦ ?_)
    · split_ifs <;> positivity
    · exact div_nonneg (by positivity) (mul_nonneg hg.le
        (Int.cast_nonneg (Finset.sum_nonneg fun e _ ↦ sq_nonneg _)))
  have h11 := (abs_le.mp h5).2
  linarith

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2)
  (hΔm : ∀ v, Δ ≤ |m v|) (hv : 5 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ≤ Δ)
  (hinj : Function.Injective
    (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
  (hne : ∀ p, (plaq p).2.flow ≠ 0)
include hloop hΔ hΔg hΔm hv hinj hne

/-- **The vacuum at strong coupling and large mass, with staggered fermions**, for the untruncated
`U(1)` theory on any finite lattice. Let `Δ ≤ g² / 2`, `Δ ≤ |m_v|` and `5 v ≤ Δ` for
`v = Σ_e |t_e| + 2 Σ_p |β_p|`, and let the fluxes of the loops and their opposites be distinct and
nonzero. Then the Hamiltonian has a ground state, unique up to a factor; every other eigenvalue is
larger by at least `Δ - (9 / 4) v`; and the ground state energy is the second-order one up to
`(125 / 8) v³ / Δ²`. -/
theorem exists_vacuum_fermionicHamiltonian [LinearOrder V] :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config ℤ V E, ℂ)), x₀ ≠ 0 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (hilbertFermionicHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ s plaq β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t).graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (hilbertFermionicHamiltonian (integerPairing c) 1
            (integerPairing_one c) Λ s plaq β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ε₀ + (Δ - 9 / 4 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖)) ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β m t g2| ≤
        125 / 8 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 :=
  exists_vacuum_flowTerms c Λ s plaq β m t
    (fun e ↦ isAdjointPair_hopping_fermion _ _ _ Λ s e (hloop e)) (fun _ _ ↦ norm_hopSign _ _ _)
    (fun _ _ ↦ norm_hopSign _ _ _) hloop hΔ hΔg hΔm hv hinj hne

/-- **The vacuum at strong coupling and large mass, with hard-core bosons.** -/
theorem exists_vacuum_hamiltonian :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config ℤ V E, ℂ)), x₀ ≠ 0 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (hilbertHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ s plaq β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t).graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (hilbertHamiltonian (integerPairing c) 1
            (integerPairing_one c) Λ s plaq β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ε₀ + (Δ - 9 / 4 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖)) ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β m t g2| ≤
        125 / 8 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 :=
  exists_vacuum_flowTerms c Λ s plaq β m t (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
    (fun e ↦ isAdjointPair_hopping_hardCore _ _ _ Λ s e (hloop e)) (fun _ _ ↦ norm_one)
    (fun _ _ ↦ norm_one) hloop hΔ hΔg hΔm hv hinj hne

end Vacuum

end FluxMatter

end LGT

end
