/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.StrongCoupling
import LGTLean.Models.ChargedScalar.StrongCoupling

/-!
# The ground state with a charged scalar field at strong coupling

The `U(1)` Kogut–Susskind Hamiltonian with a charged scalar field `φ = a + b†` at every vertex of a
finite lattice,

`H = (g² / 2) Σ_e E_e² + Σ_v W_v(n^a_v, n^b_v) + Σ_v r_v (a†_v b†_v + b_v a_v)
  + Σ_p (β_p W_p + h.c.) + Σ_e (t_e φ†_{src e} U_e φ_{dst e} + h.c.)`,

without truncation of the fluxes or of the occupations. Let the on-site energies grow at least
linearly with the number of particles and antiparticles,

`W_v(m, n) ≥ W_v(0, 0) + μ (m + n)`,

and let `Δ ≤ g² / 2`, `Δ ≤ μ` and `10 v ≤ Δ` for `v = 7 Σ_e |t_e| + 2 Σ_v |r_v| + 2 Σ_p |β_p|`. Then
`H` has a ground state, unique up to a factor, all other eigenvalues are at least
`Σ_v W_v(0, 0) + Δ - 2 v`, and the ground state energy is

`Σ_v W_v(0, 0) - Σ_e |t_e|² (1 / D_e + 1 / D'_e) - Σ_v r_v² / (W_v(1, 1) - W_v(0, 0))
  - Σ_p 4 |β_p|² / (g² n_p)`

up to `200 v³ / Δ²` (`LGT.ChargedScalar.exists_groundState_u1`). Here `D_e` is the energy of a
particle at the source and an antiparticle at the target of `e` with one unit of flux between them,
`D'_e` that with the two exchanged, and `n_p = Σ_e l_p(e)²` for the flux `l_p` of the loop `p`. In
the theory with one bosonic mode, in contrast, the hopping terms do not act on the state without
particles; here they create pairs. The constants, among them those in `v`, are not optimal.

The conditions and the error bound contain the sum of the couplings of all terms; the statement is
for a fixed finite lattice, and says nothing about a continuum limit. A term `M φ†_v φ_v`, for which
`r_v = μ = M`, does not satisfy them; for the mass and kinetic energies of the field together see
`LGTLean/Models/ChargedScalar/Bogoliubov.lean`.

For the Hamiltonian see `LGTLean/Models/ChargedScalar/Defs.lean`. The second-order formula is that
of Bravyi, DiVincenzo and Loss, arXiv:1105.0675, `Heff` and `H1`, lines 981 and 1003 of
`longSWpaper_v5.tex`, for matrices. The unbounded operators and the error bounds are not in this
source.

## Main definitions

* `LGT.ChargedScalar.secondOrderEnergy` — the ground state energy to second order.

## Main results

* `LGT.ChargedScalar.exists_groundState_u1` — the ground state.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux PureFlux BoseMatter

variable {G : Type*} [Group G] {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  {W : V → ℕ → ℕ → ℝ} (r : V → ℝ) (t : E → ℂ) {μ g2 Δ : ℝ}

/-! ### The energies -/

variable (W) in
/-- The energy, above that of the state without particles, of a particle at `x` and an antiparticle
at `y` with one unit of flux on a link between them. -/
def linkPairEnergy (g2 : ℝ) (x y : V) : ℝ :=
  g2 / 2 + ((W x 1 0 - W x 0 0) + (W y 0 1 - W y 0 0))

variable (W) in
/-- **The ground state energy to second order**: the on-site energies, the virtual pairs at the two
ends of a link in both orientations, the virtual pairs at a vertex, and the virtual flux loops. -/
def secondOrderEnergy (g2 : ℝ) : ℝ :=
  ∑ v, W v 0 0 -
    ((∑ e, ‖t e‖ ^ 2 * (1 / linkPairEnergy W g2 (Λ.src e) (Λ.dst e) +
          1 / linkPairEnergy W g2 (Λ.dst e) (Λ.src e))) +
      (∑ v, r v ^ 2 / (W v 1 1 - W v 0 0) +
        ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ))))

omit [DecidableEq V] [DecidableEq E] in
theorem diagEnergy_groundConfig (g2 : ℝ) :
    diagEnergy (u1Electric g2) W (groundConfig : Config Bool ℤ V E) = ∑ v, W v 0 0 := by
  simp [diagEnergy, fockEnergy, groundConfig, u1Electric]

omit [DecidableEq V] [DecidableEq E] in
/-- **The gap of the electric and on-site energies.** -/
theorem groundConfig_add_le (hg : 0 < g2) (hμ : 0 < μ) (hΔg : Δ ≤ g2 / 2) (hΔμ : Δ ≤ μ)
    (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n) {q : Config Bool ℤ V E}
    (hq : q ≠ groundConfig) :
    diagEnergy (u1Electric g2) W (groundConfig : Config Bool ℤ V E) + Δ ≤
      diagEnergy (u1Electric g2) W q := by
  classical
  have h1 := le_diagEnergy_sub (f := u1Electric (E := E) g2) hW q
  have h2 : ∑ e, (u1Electric g2 e (q.2 e) - u1Electric g2 e 0) = electricEnergy g2 q.2 :=
    Finset.sum_congr rfl fun e _ ↦ by simp [u1Electric]
  rw [h2] at h1
  have h3 : 0 ≤ electricEnergy g2 q.2 := Finset.sum_nonneg fun e _ ↦ by positivity
  have h4 : ∀ v ∈ Finset.univ, 0 ≤ Boson.level (q.1 v) := fun v _ ↦ Boson.level_nonneg _
  by_cases h5 : q.2 = 0
  · have h6 : q.1 ≠ 0 := fun h ↦ hq (Prod.ext h h5)
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h6
    have h7 : (1 : ℝ) ≤ Boson.level (q.1 v) := by
      have h8 : 1 ≤ q.1 v true + q.1 v false := by
        by_contra! h9
        exact hv (funext fun b ↦ by cases b <;> simp <;> omega)
      rw [Boson.level]
      exact_mod_cast h8
    have h8 := mul_le_mul_of_nonneg_left (h7.trans (Finset.single_le_sum h4 (Finset.mem_univ v)))
      hμ.le
    linarith
  · linarith [half_le_electricEnergy hg h5, mul_nonneg hμ.le (Finset.sum_nonneg h4)]

/-- The energy of a configuration with particles at two vertices `x ≠ y` and a unit flux on one
link. -/
theorem diagEnergy_linkPair {x y : V} (hxy : x ≠ y) (e : E) {i : ℤ} (hi : i ^ 2 = 1) :
    diagEnergy (u1Electric g2) W
        ((Function.update (Function.update 0 y (Boson.e false)) x (Boson.e true), Pi.single e i) :
          Config Bool ℤ V E) - ∑ v, W v 0 0 = linkPairEnergy W g2 x y := by
  have h1 : ∑ e', u1Electric g2 e' ((Pi.single e i : E → ℤ) e') = g2 / 2 := by
    rw [Finset.sum_eq_single e]
    · rw [Pi.single_eq_same, u1Electric, ← Int.cast_pow, hi, Int.cast_one, mul_one]
    · intro e' _ h
      rw [Pi.single_eq_of_ne h, u1Electric, Int.cast_zero, zero_pow two_ne_zero, mul_zero]
    · simp
  set n : V → Bool → ℕ := Function.update (Function.update 0 y (Boson.e false)) x (Boson.e true)
    with hn
  have h2 : ∀ v, W v (n v true) (n v false) - W v 0 0 =
      (if v = x then W x 1 0 - W x 0 0 else 0) + if v = y then W y 0 1 - W y 0 0 else 0 :=
    fun v ↦ by
      by_cases hvx : v = x
      · subst hvx
        simp [hn, hxy]
      · by_cases hvy : v = y
        · subst hvy
          simp [hn, hvx]
        · simp [hn, hvx, hvy]
  change ∑ e', u1Electric g2 e' ((Pi.single e i : E → ℤ) e') +
    ∑ v, W v (n v true) (n v false) - _ = _
  rw [h1, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun v _ ↦ h2 v,
    Finset.sum_add_distrib, linkPairEnergy]
  simp

omit [DecidableEq E] in
/-- The energy of a pair at one vertex. -/
theorem diagEnergy_pair (v : V) :
    diagEnergy (u1Electric g2) W
        ((Function.update 0 v (Boson.e false + Boson.e true), 0) : Config Bool ℤ V E) -
      ∑ v, W v 0 0 = W v 1 1 - W v 0 0 := by
  set n : V → Bool → ℕ := Function.update 0 v (Boson.e false + Boson.e true) with hn
  have h1 : ∀ w, W w (n w true) (n w false) - W w 0 0 = if w = v then W v 1 1 - W v 0 0 else 0 :=
    fun w ↦ by
      by_cases h : w = v
      · subst h
        simp [hn]
      · simp [hn, h]
  change ∑ e, u1Electric g2 e ((0 : E → ℤ) e) + ∑ v, W v (n v true) (n v false) - _ = _
  rw [show ∑ e, u1Electric g2 e ((0 : E → ℤ) e) = 0 by simp [u1Electric], zero_add,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ ↦ h1 w]
  simp

/-! ### The terms on the state without flux and particles -/

/-- The configurations that the terms of the Hamiltonian reach from the state without flux and
particles: a particle and an antiparticle at the ends of a link, in the two orientations, a pair at
a vertex, and the flux of a loop or its opposite. -/
def virtualConfig : (E × Bool) ⊕ (V ⊕ (P ⊕ P)) → Config Bool ℤ V E
  | .inl (e, d) => (Function.update (Function.update 0 (headVertex Λ e !d) (Boson.e false))
      (headVertex Λ e d) (Boson.e true), Pi.single e (bif d then 1 else -1))
  | .inr (.inl v) => (Function.update 0 v (Boson.e false + Boson.e true), 0)
  | .inr (.inr p) =>
    (0, (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ) p)

/-- The amplitudes of the configurations `virtualConfig`. -/
def virtualAmp : (E × Bool) ⊕ (V ⊕ (P ⊕ P)) → ℂ
  | .inl (e, d) => orient (t e) d
  | .inr (.inl v) => (r v : ℂ)
  | .inr (.inr p) => Sum.elim β (fun p ↦ star (β p)) p

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- Only the creation of a pair, a particle at one end of the link and an antiparticle at the other,
acts on the state without particles. -/
theorem hopAmp_groundConfig (e : E) (d σ τ : Bool) :
    hopAmp Λ e (d, σ, τ) (groundConfig : Config Bool ℤ V E) = bif σ && !τ then 1 else 0 := by
  cases σ <;> cases τ <;> simp [hopAmp, groundConfig, upAmp, downAmp, Boson.sq]

omit [Fintype V] [Fintype E] [Fintype P] in
theorem hopCfg_groundConfig (e : E) (d : Bool) :
    hopCfg (1 : ℤ) Λ e (d, true, false) (groundConfig : Config Bool ℤ V E) =
      virtualConfig Λ plaq (.inl (e, d)) := by
  cases d <;> simp [hopCfg, groundConfig, up, down, step, Pi.single, virtualConfig]

section Terms

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
include hloop

/-- **The terms on the state without flux and particles.** -/
theorem flowTerms_groundConfig (c : G →* ℂˣ) :
    (∑ a, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β r t a)
        (configBasis Bool ℤ V E groundConfig) =
      ∑ q, virtualAmp β r t q • configBasis Bool ℤ V E (virtualConfig Λ plaq q) := by
  rw [LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : ∀ d σ τ, (orient (t e) d • hopTerm (integerPairing c) 1 (integerPairing_one c) Λ s e
        (d, σ, τ)) (configBasis Bool ℤ V E groundConfig) =
          (orient (t e) d * hopAmp Λ e (d, σ, τ) (groundConfig : Config Bool ℤ V E)) •
            configBasis Bool ℤ V E (hopCfg (1 : ℤ) Λ e (d, σ, τ) groundConfig) := fun d σ τ ↦
      (isAdjointPair_orient_hopTerm (integerPairing c) 1 (integerPairing_one c) Λ s (hloop e) (t e)
        (d, σ, τ)).left _
    rw [flowTerms, LinearMap.sum_apply]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, h1, hopAmp_groundConfig, Bool.not_true,
      Bool.not_false, Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false, mul_zero,
      mul_one, zero_smul, add_zero, zero_add, hopCfg_groundConfig Λ plaq, virtualAmp]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 := isAdjointPair_matterEmb_pair (integerPairing c) 1 (integerPairing_one c) Λ s v
      (r v : ℂ)
    refine (congrArg₂ (· + ·) (h1.left _) (h1.right _)).trans ?_
    simp only [groundConfig, Pi.zero_apply, zero_add, Boson.sq_zero, mul_zero, zero_smul, add_zero,
      show Boson.sq 1 = 1 by simp [Boson.sq], mul_one, virtualAmp, virtualConfig]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 := (isAdjointPair_wilsonLoop (integerPairing c) 1 (integerPairing_one c) Λ
      (fun v ↦ matter c (s v)) (plaq p).2).smul (β p)
    refine (congrArg₂ (· + ·) (h1.left _) (h1.right _)).trans ?_
    simp only [groundConfig, Pi.zero_apply, zero_add, zero_sub, smul_eq_mul, mul_one]
    rfl

end Terms

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The configurations reached by a hopping term have a flux and particles, those reached by a pair
term have particles. -/
theorem virtualConfig_ne_zero :
    (∀ e d, (virtualConfig Λ plaq (.inl (e, d))).1 ≠ 0) ∧
      (∀ e d, (virtualConfig Λ plaq (.inl (e, d))).2 ≠ 0) ∧
        ∀ v, (virtualConfig Λ plaq (.inr (.inl v))).1 ≠ 0 := by
  refine ⟨fun e d h ↦ ?_, fun e d h ↦ ?_, fun v h ↦ ?_⟩
  · have h1 := congrFun (congrFun h (headVertex Λ e d)) true
    simp [virtualConfig] at h1
  · have h1 := congrFun h e
    cases d <;> simp [virtualConfig] at h1
  · have h1 := congrFun (congrFun h v) true
    simp [virtualConfig] at h1

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The configurations `virtualConfig` are distinct if the fluxes of the loops and their opposites
are. -/
theorem virtualConfig_injective (hinj : Function.Injective
    (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ)) :
    Function.Injective (virtualConfig Λ plaq) := by
  obtain ⟨h1, h2, h3⟩ := virtualConfig_ne_zero Λ plaq
  rintro (⟨e, d⟩ | v | p) (⟨e', d'⟩ | v' | p') h
  · have h4 := congrFun (congrArg Prod.snd h) e
    by_cases h5 : e = e'
    · subst h5
      cases d <;> cases d' <;> simp [virtualConfig] at h4 ⊢
    · cases d <;> simp [virtualConfig, Pi.single_eq_of_ne h5] at h4
  · exact absurd (congrArg Prod.snd h) (h2 e d)
  · exact absurd (congrArg Prod.fst h) (h1 e d)
  · exact absurd (congrArg Prod.snd h).symm (h2 e' d')
  · by_cases h4 : v = v'
    · rw [h4]
    · have h5 := congrFun (congrFun (congrArg Prod.fst h) v) true
      simp [virtualConfig, Function.update_of_ne h4] at h5
  · exact absurd (congrArg Prod.fst h) (h3 v)
  · exact absurd (congrArg Prod.fst h).symm (h1 e' d')
  · exact absurd (congrArg Prod.fst h).symm (h3 v')
  · exact congrArg _ (congrArg _ (hinj (congrArg Prod.snd h)))

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The state without flux and particles is not among the configurations `virtualConfig` if no loop
has flux zero. -/
theorem virtualConfig_ne_groundConfig (hne : ∀ p, (plaq p).2.flow ≠ 0)
    (q : (E × Bool) ⊕ (V ⊕ (P ⊕ P))) : virtualConfig Λ plaq q ≠ groundConfig := by
  obtain ⟨h1, -, h3⟩ := virtualConfig_ne_zero Λ plaq
  rcases q with ⟨e, d⟩ | v | p | p <;> intro h
  · exact h1 e d (congrArg Prod.fst h)
  · exact h3 v (congrArg Prod.fst h)
  · exact hne p (congrArg Prod.snd h)
  · exact neg_ne_zero.mpr (hne p) (congrArg Prod.snd h)

/-- **The second-order sum** over the configurations that the terms reach from the state without
flux and particles. -/
theorem sum_virtualAmp (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∑ q, ‖virtualAmp β r t q‖ ^ 2 /
        (diagEnergy (u1Electric g2) W (virtualConfig Λ plaq q) - ∑ v, W v 0 0) =
      ∑ v, W v 0 0 - secondOrderEnergy Λ plaq β W r t g2 := by
  rw [secondOrderEnergy, sub_sub_cancel, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib (s := .univ (α := P))]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : ∀ d, ‖virtualAmp β r t (.inl (e, d))‖ ^ 2 /
        (diagEnergy (u1Electric g2) W (virtualConfig Λ plaq (.inl (e, d))) - ∑ v, W v 0 0) =
          ‖t e‖ ^ 2 / linkPairEnergy W g2 (headVertex Λ e d) (headVertex Λ e !d) := fun d ↦ by
      refine congrArg₂ (· / ·) ?_
        (diagEnergy_linkPair (headVertex_ne Λ (hloop e) d) e (by cases d <;> simp))
      cases d <;> simp [virtualAmp, orient]
    rw [Fintype.sum_bool, h1, h1]
    simp only [headVertex, Bool.not_true, Bool.not_false]
    ring
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· / ·) ?_ (diagEnergy_pair v)
    rw [virtualAmp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 : ∀ l : E → ℤ, diagEnergy (u1Electric g2) W ((0, l) : Config Bool ℤ V E) -
        ∑ v, W v 0 0 = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℝ) := fun l ↦ by
      rw [← electricEnergy_eq]
      exact add_sub_cancel_right _ _
    have h2 : ∑ e, (-(plaq p).2.flow) e ^ 2 = ∑ e, (plaq p).2.flow e ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ neg_sq _
    simp only [virtualAmp, virtualConfig, Sum.elim_inl, Sum.elim_inr]
    rw [h1, h1, norm_star, h2, ← two_mul]
    ring

/-! ### The ground state -/

/-- **The ground state with a charged scalar field at strong coupling**, for the untruncated `U(1)`
theory on any finite lattice. Let the on-site energies satisfy
`W_v(m, n) ≥ W_v(0, 0) + μ (m + n)`, let `Δ ≤ g² / 2` and `Δ ≤ μ`, and let `10 v ≤ Δ` for
`v = 7 Σ_e |t_e| + 2 Σ_v |r_v| + 2 Σ_p |β_p|`. Let the fluxes of the loops and their opposites be
distinct and nonzero. Then the Hamiltonian is self-adjoint on the domain of the electric and on-site
energies and has a ground state, unique up to a factor; every other eigenvalue is at least
`Σ_v W_v(0, 0) + Δ - 2 v`; and the ground state energy is the second-order one up to
`200 v³ / Δ²`. The constants are not optimal. -/
theorem exists_groundState_u1 (c : G →* ℂˣ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hΔ : 0 < Δ)
    (hΔg : Δ ≤ g2 / 2) (hΔμ : Δ ≤ μ)
    (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)
    (hv : 10 * (7 * ∑ e, ‖t e‖ + 2 * ∑ v, |r v| + 2 * ∑ p, ‖β p‖) ≤ Δ)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
    (hne : ∀ p, (plaq p).2.flow ≠ 0) :
    IsSelfAdjoint (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
      (u1Electric g2) W r t) ∧
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config Bool ℤ V E, ℂ)), ‖x₀‖ = 1 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
        plaq β (u1Electric g2) W r t).graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config Bool ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
          (u1Electric g2) W r t).graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ∑ v, W v 0 0 + Δ -
              2 * (7 * ∑ e, ‖t e‖ + 2 * ∑ v, |r v| + 2 * ∑ p, ‖β p‖) ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β W r t g2| ≤
        200 * (7 * ∑ e, ‖t e‖ + 2 * ∑ v, |r v| + 2 * ∑ p, ‖β p‖) ^ 3 / Δ ^ 2 := by
  have hg : 0 < g2 := by linarith
  have hμ : 0 < μ := hΔ.trans_le hΔμ
  have hrel := isRelL2Bounded_flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β r t
    (f := u1Electric g2) (W := W) (μ := μ)
    (fun e l ↦ by simp only [u1Electric, Int.cast_zero]; nlinarith [sq_nonneg (l : ℝ)]) hμ hW hloop
  set α := 5 * ∑ e, ‖t e‖ + ∑ v, |r v| + 2 * ∑ p, ‖β p‖ with hα
  set v := 7 * ∑ e, ‖t e‖ + 2 * ∑ v, |r v| + 2 * ∑ p, ‖β p‖ with hvdef
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ (2 * ∑ e, ‖t e‖ + ∑ v, |r v|) / μ := by positivity
  have hle : α + (2 * ∑ e, ‖t e‖ + ∑ v, |r v|) / μ * Δ ≤ v := by
    have h1 : (2 * ∑ e, ‖t e‖ + ∑ v, |r v|) / μ * Δ ≤ 2 * ∑ e, ‖t e‖ + ∑ v, |r v| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hμ]
      gcongr
    linarith
  obtain ⟨h1, ε₀, x₀, h2, h3, -, h4, h5⟩ := hrel.exists_groundState hα0 hβ0 rfl hΔ
    (fun q ↦ groundConfig_add_le hg hμ hΔg hΔμ hW)
    (flowTerms_symm (integerPairing c) 1 (integerPairing_one c) Λ s plaq β r t hloop)
    (by linarith) (flowTerms_groundConfig Λ s plaq β r t hloop c)
    (virtualConfig_injective Λ plaq hinj).injOn fun q _ ↦ virtualConfig_ne_groundConfig Λ plaq hne q
  rw [diagEnergy_groundConfig] at h4 h5
  rw [sum_virtualAmp Λ plaq β r t hloop, sub_sub_cancel] at h5
  refine ⟨h1, ε₀, x₀, h2, h3, fun z x hx0 hx ↦ ?_, h5.trans (by gcongr)⟩
  obtain ⟨h6, h7⟩ := h4 z x hx0 hx
  exact ⟨h6, h7.imp_right fun h8 ↦ by linarith⟩

end ChargedScalar

end LGT

end
