/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Models.PureFlux.SparsePlaquettes
import LGTLean.Reduction.UniformTrotter.ProductFormula
import LGTLean.Reduction.UniformTrotter.TrialState

/-!
# `U(1)` gauge theory with fermions: the error of the product formula, uniformly in the coupling

The Kogut–Susskind Hamiltonian of `U(1)` gauge theory with fermionic matter on an arbitrary finite
lattice is `H = H_E + H_m + H_B + K`, with

* `H_E = (g²/2) Σ_e l_e²` the electric energy, unbounded in the fluxes `l_e ∈ ℤ`,
* `H_m = Σ_v m_v n_v` the mass term, `m_v = ± m` for staggered fermions,
* `H_B = -(1/(2g²)) Σ_p (U_p + U_p†)` the magnetic term, of norm `|P|/g²`,
* `K = Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` the hopping terms, `e` a link from `x` to `y`.

It acts on `ℓ²` of the configurations, an occupation of the vertices and a flux of every link
(`LGT.FluxMatter.hopData`; it is the Hamiltonian of the library on every lattice without
self-loops, `LGT.FluxMatter.repr_hamiltonianU1`), with no truncation of the fluxes; the fermions
are written with parity strings along an order of the vertices. A quantum simulation alternates the
evolution of the diagonal part `A = H_E + H_m` with those of the other two terms,

`S(τ) = e^{-i τ A / 2} e^{-i τ H_B} e^{-i τ K} e^{-i τ A / 2}`.

As `H_B` and `K` commute, this is the second-order formula for the two parts `A` and `H_B + K`
(`LGT.FluxMatter.strangStep_eq`). The step becomes a circuit of gates on single links, vertices and
plaquettes in `LGTLean/Models/FluxMatter/TrotterCircuit.lean`.

In the limit `g → 0` the norm of `H_B` grows as `1/g²`, and so do the bounds of the error by
nested commutators in the operator norm; `H_E` has no norm at all without a truncation. On a state
`u` of energy at most `ω` above the ground state the error is uniform in `g`. Let every link lie in
at most `n` plaquettes, each passing it at most once, and share an end with at most `D` links,
itself included, let the plaquettes have at most `q` links, `|t_e| ≤ κ`, `|m_v| ≤ μ`, and
`n q τ ≤ 1`. Then `r` steps reach the time `t = rτ` with

`‖S(τ)^r u(0) - u(t)‖ ≤ t τ² (nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (ω + (Γ + 2κ) |E| + 2 Γ q |P| + 2 μ |V|) ‖u(0)‖`,  `Γ = max(1, g²)`

(`LGT.FluxMatter.norm_trotter_evolution_sub_le`). For `g ≤ 1` the right-hand side does not depend
on `g`, and it is linear in the volume. The number of steps for an error `ε` is of order
`t^{3/2} ((ω + |E| + q|P| + |V|)/ε)^{1/2}` at fixed `n`, `q`, `D`, `κ`, `μ`.

The proof applies the general statement for fluxes coupled to bounded hopping terms
(`LGT.UniformTrotter.FluxHopping.norm_strangStep_pow_propagator_sub_le`). It needs three facts about
the fermions. A hop moves the flux of its own link only, by at most one, and changes the mass term
by at most `2μ`. The hopping terms commute with all translations of the fluxes. Two hopping terms on
links without a common vertex commute, although each carries a parity string: the signs that each
hop produces in the string of the other agree
(`LGT.FluxMatter.hopWeight_mul_hopWeight`). The energy of the ground state enters through a trial
state with no fermion: `E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|` for every coupling
(`LGT.FluxMatter.lowerBound_add_le`).

The state need not be a combination of eigenvectors. For every `ψ` in the domain of `H` with
`‖(H + |P|/g²) ψ‖ ≤ 𝓔 ‖ψ‖` the same bound holds against the dynamics `U(t) = e^{-i t H}` of
`LGTLean/Reduction/Propagator.lean`, with `𝓔` in the place of the energies
(`LGT.FluxMatter.norm_trotter_propagator_sub_le`).

Sources: the Hamiltonian is that of arXiv:1503.02312 (lines 450–530 and 1960–2010); the alternation
of the evolutions is that of the digital simulation of arXiv:1607.03656. The bound is the library's
own statement.

## Main definitions

* `LGT.FluxMatter.hopWeight` — the amplitude of a hop, with its sign.
* `LGT.FluxMatter.hoppingEnergy` — the hopping term of one link.
* `LGT.FluxMatter.matterHopping` — the mass and the hopping terms as a coupling to the fluxes.

## Main results

* `LGT.FluxMatter.hopWeight_mul_hopWeight` — two hops on disjoint links commute.
* `LGT.FluxMatter.matterHopping_comm`, `LGT.FluxMatter.isLocal_matterHopping` — the hopping terms
  of disjoint links commute; each commutes with all but `D` others.
* `LGT.FluxMatter.strangStep_eq` — one step with separate plaquettes and hops.
* `LGT.FluxMatter.lowerBound_add_le` — the energy of the ground state, uniformly in `g`.
* `LGT.FluxMatter.norm_trotter_propagator_sub_le` — **the error of the product formula**.
* `LGT.FluxMatter.norm_trotter_evolution_sub_le` — the same in terms of the energies above the
  ground state.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxMatter

open HardCoreBoson FluxTail UniformTrotter

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ### Hops on disjoint links -/

theorem occNum_swapOcc_of_ne {x y v : V} (hx : v ≠ x) (hy : v ≠ y) (occ : V → Bool) :
    occNum (swapOcc x y occ) v = occNum occ v := by
  rw [occNum, occNum, swapOcc, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx hy]

theorem swapOcc_symm (x y : V) (occ : V → Bool) : swapOcc x y occ = swapOcc y x occ := by
  rw [swapOcc, swapOcc, Equiv.swap_comm]

/-- Exchanges of the occupations of disjoint pairs of vertices commute. -/
theorem swapOcc_comm {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x) (h4 : v ≠ y)
    (occ : V → Bool) : swapOcc x y (swapOcc u v occ) = swapOcc u v (swapOcc x y occ) := by
  funext w
  simp only [swapOcc, Function.comp_apply]
  congr 1
  by_cases hx : w = x
  · subst hx
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm]
  by_cases hy : w = y
  · subst hy
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  by_cases hu : w = u
  · subst hu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]
  by_cases hv : w = v
  · subst hv
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [Equiv.swap_apply_of_ne_of_ne hu hv, Equiv.swap_apply_of_ne_of_ne hx hy]

/-- The parity string over `S` after a particle has moved from `v` to `u`. -/
theorem paritySign_swapOcc (S : Finset V) {u v : V} {occ : V → Bool} (hu : occ u = false)
    (hv : occ v = true) : paritySign ℂ S (swapOcc u v occ) =
      paritySign ℂ S occ * ((if u ∈ S then -1 else 1) * if v ∈ S then -1 else 1) := by
  have huv : u ≠ v := fun h ↦ by simp [h, hv] at hu
  rw [← Finset.prod_ite_eq' S u (fun _ ↦ (-1 : ℂ)), ← Finset.prod_ite_eq' S v (fun _ ↦ (-1 : ℂ)),
    paritySign, paritySign, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  by_cases hwu : w = u
  · subst hwu
    simp [swapOcc, hu, hv, huv]
  by_cases hwv : w = v
  · subst hwv
    simp [swapOcc, hu, hv, hwu]
  · simp [swapOcc, Equiv.swap_apply_of_ne_of_ne hwu hwv, hwu, hwv]

variable [Fintype V] [LinearOrder V]

/-- **The amplitude of a fermionic hop** from `y` to `x`, with its Jordan–Wigner sign. -/
def hopWeight (x y : V) (occ : V → Bool) : ℂ :=
  hopAmp ℂ x y occ * hopSign x y occ

theorem hopWeight_self (x : V) (occ : V → Bool) : hopWeight x x occ = 0 := by
  rw [hopWeight, hopAmp]
  split_ifs <;> simp

theorem hopWeight_eq_zero {x y : V} {occ : V → Bool} (h : ¬(occ x = false ∧ occ y = true)) :
    hopWeight x y occ = 0 := by
  rw [hopWeight, hopAmp]
  cases hx : occ x <;> cases hy : occ y <;> simp_all

omit [Fintype V] [LinearOrder V] in
private theorem swapOcc_of_ne {a b c : V} (occ : V → Bool) (ha : c ≠ a) (hb : c ≠ b) :
    swapOcc a b occ c = occ c := by
  rw [swapOcc, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

/-- The sign of a hop `y → x` after a disjoint hop `v → u`. -/
private theorem hopSign_swapOcc {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x) (h4 : v ≠ y)
    {occ : V → Bool} (hx : occ x = false) (hy : occ y = true) (hu : occ u = false)
    (hv : occ v = true) : hopSign x y (swapOcc u v occ) = hopSign x y occ *
      (((if u < x then -1 else 1) * (if v < x then -1 else 1)) *
        ((if u < y then -1 else 1) * (if v < y then -1 else 1))) := by
  have hxy : x ≠ y := fun h ↦ by simp [h, hy] at hx
  rw [hopSign, hopSign, hopCfg_eq_swapOcc hxy hy hx,
    hopCfg_eq_swapOcc hxy (by rw [swapOcc_of_ne _ h2.symm h4.symm, hy])
      (by rw [swapOcc_of_ne _ h1.symm h3.symm, hx]), swapOcc_comm h1 h2 h3 h4,
    paritySign_swapOcc _ (by rw [swapOcc_of_ne _ h1 h2, hu]) (by rw [swapOcc_of_ne _ h3 h4, hv]),
    paritySign_swapOcc _ hu hv]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  ring

omit [DecidableEq V] [Fintype V] in
/-- The two signs that a pair of disjoint hops exchange: every pair of ends is counted once in
either order. -/
private theorem order_sign_eq {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x) (h4 : v ≠ y) :
    ((if u < x then -1 else 1) * (if v < x then -1 else 1) : ℂ) *
        ((if u < y then -1 else 1) * (if v < y then -1 else 1)) =
      ((if x < u then -1 else 1) * (if y < u then -1 else 1)) *
        ((if x < v then -1 else 1) * (if y < v then -1 else 1)) := by
  have h : ∀ {a b : V}, a ≠ b → (if a < b then -1 else 1 : ℂ) = -(if b < a then -1 else 1) :=
    fun {a b} hab ↦ by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [ite_eq_left h, ite_eq_right h.asymm]
      · rw [ite_eq_right h.asymm, ite_eq_left h, neg_neg]
  rw [h h1, h h2, h h3, h h4]
  ring

/-- **Fermionic hops between disjoint pairs of vertices commute**: the amplitude of the hop
`y → x` followed by `v → u` is that of the hops in the other order. -/
theorem hopWeight_mul_hopWeight {x y u v : V} (h1 : u ≠ x) (h2 : u ≠ y) (h3 : v ≠ x)
    (h4 : v ≠ y) (occ : V → Bool) :
    hopWeight x y occ * hopWeight u v (swapOcc x y occ) =
      hopWeight u v occ * hopWeight x y (swapOcc u v occ) := by
  by_cases hxy : occ x = false ∧ occ y = true
  · by_cases huv : occ u = false ∧ occ v = true
    · obtain ⟨hx, hy⟩ := hxy
      obtain ⟨hu, hv⟩ := huv
      have a1 : ∀ {a b : V} {occ : V → Bool}, occ a = false → occ b = true →
          hopAmp ℂ a b occ = 1 := fun ha hb ↦ by simp [hopAmp, ha, hb]
      rw [hopWeight, hopWeight, hopWeight, hopWeight, a1 hx hy, a1 hu hv,
        a1 (by rw [swapOcc_of_ne _ h1 h2, hu]) (by rw [swapOcc_of_ne _ h3 h4, hv]),
        a1 (by rw [swapOcc_of_ne _ h1.symm h3.symm, hx])
          (by rw [swapOcc_of_ne _ h2.symm h4.symm, hy]),
        hopSign_swapOcc h1 h2 h3 h4 hx hy hu hv,
        hopSign_swapOcc h1.symm h3.symm h2.symm h4.symm hu hv hx hy, order_sign_eq h1 h2 h3 h4]
      ring
    · rw [hopWeight_eq_zero huv, hopWeight_eq_zero (occ := swapOcc x y occ)
        (by rwa [swapOcc_of_ne _ h1 h2, swapOcc_of_ne _ h3 h4]), mul_zero, zero_mul]
  · rw [hopWeight_eq_zero hxy, hopWeight_eq_zero (occ := swapOcc u v occ)
      (by rwa [swapOcc_of_ne _ h1.symm h3.symm, swapOcc_of_ne _ h2.symm h4.symm]), mul_zero,
      zero_mul]

theorem conj_hopWeight (x y : V) (occ : V → Bool) :
    conj (hopWeight x y occ) = hopWeight x y occ := by
  rw [hopWeight, hopSign, map_mul, map_mul, conj_paritySign, conj_paritySign, hopAmp]
  split_ifs <;> simp

theorem norm_hopWeight {x y : V} {occ : V → Bool} (h : occ x = false ∧ occ y = true) :
    ‖hopWeight x y occ‖ = 1 := by
  rw [hopWeight, norm_mul, hopSign, norm_mul, norm_paritySign, norm_paritySign, mul_one, mul_one,
    hopAmp]
  simp [h.1, h.2]

theorem hopWeight_swapOcc (x y : V) (occ : V → Bool) :
    hopWeight x y (swapOcc x y occ) = hopWeight y x occ := by
  rcases eq_or_ne x y with rfl | h
  · rw [hopWeight_self, hopWeight_self]
  · exact hopAmp_mul_hopSign_swapOcc h occ

/-! ### The mass term along a hop -/

omit [LinearOrder V] in
/-- The change of the mass term in the exchange of two occupations. -/
theorem sum_mass_sub (m : V → ℝ) (x y : V) (occ : V → Bool) :
    ∑ v, m v * (if occ v then 1 else 0) - ∑ v, m v * (if swapOcc x y occ v then 1 else 0) =
      (m x - m y) * (occNum occ x - occNum occ y : ℤ) := by
  have h1 : ∑ v, m v * (if swapOcc x y occ v then 1 else 0 : ℝ) =
      ∑ v, m (Equiv.swap x y v) * (if occ v then 1 else 0) := by
    rw [← Equiv.sum_comp (Equiv.swap x y)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [swapOcc, Function.comp_apply, Equiv.swap_apply_self]
  have h2 : ∀ v, (occNum occ v : ℝ) = if occ v then 1 else 0 := fun v ↦ by
    rw [occNum]
    split_ifs <;> simp
  rw [h1, ← Finset.sum_sub_distrib]
  simp only [← sub_mul, ← h2]
  rcases eq_or_ne x y with rfl | h
  · simp
  rw [← Finset.sum_subset (Finset.subset_univ {x, y}) fun v _ hv ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [Equiv.swap_apply_of_ne_of_ne hv.1 hv.2, sub_self, zero_mul],
    Finset.sum_pair h, Equiv.swap_apply_left, Equiv.swap_apply_right]
  push_cast
  ring

/-! ### The matter as a coupling to the fluxes -/

variable [Fintype E] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ) (t : E → ℂ)

omit [Fintype V] [LinearOrder V] [Fintype E] in
theorem hopPerm_translate (x y : V) (e : E) (v : E → ℤ) (c : (V → Bool) × (E → ℤ)) :
    hopPerm x y e (translate v c) = translate v (hopPerm x y e c) :=
  Prod.ext rfl (add_right_comm _ _ _)

omit [Fintype E] in
/-- The amplitude of the hopping term of the link `e` from `x` to `y`, in the basis of occupations:
`t_e` for the hop `x → y`, the conjugate for `y → x`, each with its Jordan–Wigner sign. -/
def hopCoeff (e : E) (occ : V → Bool) : ℂ :=
  t e * hopWeight (Λ.dst e) (Λ.src e) occ + conj (t e) * hopWeight (Λ.src e) (Λ.dst e) occ

omit [DecidableEq E] [Fintype E] in
/-- At most one of the two hops of a link is possible: its amplitude is zero or `|t_e|`. -/
theorem hopCoeff_eq_zero_or (e : E) (occ : V → Bool) :
    hopCoeff Λ t e occ = 0 ∨ ‖hopCoeff Λ t e occ‖ = ‖t e‖ := by
  rw [hopCoeff]
  by_cases h : occ (Λ.dst e) = false ∧ occ (Λ.src e) = true
  · refine .inr ?_
    rw [hopWeight_eq_zero (x := Λ.src e) (y := Λ.dst e) (by simp [h.1, h.2]), mul_zero, add_zero,
      norm_mul, norm_hopWeight h, mul_one]
  rw [hopWeight_eq_zero h, mul_zero, zero_add]
  by_cases h' : occ (Λ.src e) = false ∧ occ (Λ.dst e) = true
  · exact .inr (by rw [norm_mul, norm_hopWeight h', RCLike.norm_conj, mul_one])
  · exact .inl (by rw [hopWeight_eq_zero h', mul_zero])

omit [DecidableEq E] [Fintype E] in
theorem norm_hopCoeff_le (e : E) (occ : V → Bool) : ‖hopCoeff Λ t e occ‖ ≤ ‖t e‖ := by
  rcases hopCoeff_eq_zero_or Λ t e occ with h | h
  · rw [h, norm_zero]
    exact norm_nonneg _
  · exact h.le

omit [Fintype E] in
/-- **The hopping term of one link**, `t_e ψ†_x U_e ψ_y + h.c.`, on the wave functions of the
occupations and the fluxes: it exchanges the occupations of the ends of the link and changes its
flux by their difference. -/
def hoppingEnergy (e : E) : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  hopOp (fun c ↦ hopCoeff Λ t e c.1) (fun c ↦ norm_hopCoeff_le Λ t e c.1)
    (hopPerm (Λ.src e) (Λ.dst e) e)

omit [Fintype E] in
/-- **The mass term and the hopping terms of the fermions as a coupling to the fluxes**: the
potential `Σ_v m_v n_v` and for every link `e` from `x` to `y` the hopping term
`t_e ψ†_x U_e ψ_y + h.c.` in the basis of occupations and fluxes. -/
def matterHopping {κ μ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ v, |m v| ≤ μ) : FluxHopping E ((V → Bool) × (E → ℤ)) where
  pot c := ∑ v, m v * if c.1 v then 1 else 0
  potBound := Fintype.card V * μ
  potBound_nonneg := by positivity
  abs_pot_le c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦
      (?_ : |m v * if c.1 v then 1 else 0| ≤ μ)).trans_eq ?_)
    · split_ifs
      · rw [mul_one]
        exact hμ v
      · rwa [mul_zero, abs_zero]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  perm e := hopPerm (Λ.src e) (Λ.dst e) e
  coeff e c := hopCoeff Λ t e c.1
  bound := κ
  bound_nonneg := hκ0
  norm_coeff_le e c := (norm_hopCoeff_le Λ t e c.1).trans (hκ e)
  stepBound := 2 * μ
  stepBound_nonneg := by positivity
  abs_pot_sub_le e c := by
    rw [hopPerm_apply, sum_mass_sub, abs_mul]
    have h1 : |m (Λ.src e) - m (Λ.dst e)| ≤ 2 * μ :=
      (abs_sub _ _).trans (by linarith [hμ (Λ.src e), hμ (Λ.dst e)])
    have h2 : |((occNum c.1 (Λ.src e) - occNum c.1 (Λ.dst e) : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast abs_occNum_sub_le c.1 (Λ.dst e) (Λ.src e)
    exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1
  perm_perm e c := (hopPerm (Λ.src e) (Λ.dst e) e).symm_apply_apply c
  conj_coeff_perm e c := by
    rw [hopPerm_apply, hopCoeff, hopCoeff, map_add, map_mul, map_mul, conj_hopWeight,
      conj_hopWeight, Complex.conj_conj, hopWeight_swapOcc, swapOcc_symm, hopWeight_swapOcc,
      add_comm]
  perm_translate e v c := hopPerm_translate _ _ e v c
  coeff_translate _ _ _ := rfl
  pot_translate _ _ := rfl
  flux_perm_of_ne {e e'} c h := by
    change c.2 e' + (Pi.single e _ : E → ℤ) e' = c.2 e'
    rw [Pi.single_eq_of_ne h, add_zero]
  abs_flux_sub_le e c := by
    change |c.2 e - (c.2 e + (Pi.single e _ : E → ℤ) e)| ≤ 1
    rw [sub_add_cancel_left, abs_neg, Pi.single_eq_same]
    exact abs_occNum_sub_le _ _ _

/-- The hopping terms alone, with no mass term, as a coupling to the fluxes. -/
def masslessHopping : FluxHopping E ((V → Bool) × (E → ℤ)) :=
  matterHopping Λ 0 t (κ := ∑ e, ‖t e‖) (μ := 0) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun e ↦ Finset.single_le_sum (f := fun e ↦ ‖t e‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ e)) le_rfl fun _ ↦ by simp

/-! ### The Hamiltonian -/

section Hamiltonian

variable {Λ plaq g m t} {κ μ : ℝ} {hκ0 : 0 ≤ κ} {hκ : ∀ e, ‖t e‖ ≤ κ} {hμ0 : 0 ≤ μ}
  {hμ : ∀ v, |m v| ≤ μ}

omit [Fintype E] in
theorem hop_matterHopping (e : E) :
    (matterHopping Λ m t hκ0 hκ hμ0 hμ).hop e = hoppingEnergy Λ t e :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ FluxHopping.hop_apply _ e ψ x

theorem op_matterHopping :
    (matterHopping Λ m t hκ0 hκ hμ0 hμ).op = ∑ e, hoppingEnergy Λ t e :=
  Finset.sum_congr rfl fun e _ ↦ hop_matterHopping e

omit [Fintype E] in
/-- **Hops on disjoint links commute**, and do not change the energy that the mass term gains in the
hop on the other link. -/
theorem matterHopping_comm {e e' : E}
    (hd : Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V))
    (c : (V → Bool) × (E → ℤ)) : let 𝓚 := matterHopping Λ m t hκ0 hκ hμ0 hμ
    𝓚.perm e (𝓚.perm e' c) = 𝓚.perm e' (𝓚.perm e c) ∧
      𝓚.coeff e' c * 𝓚.coeff e (𝓚.perm e' c) = 𝓚.coeff e c * 𝓚.coeff e' (𝓚.perm e c) ∧
        𝓚.potStep e (𝓚.perm e' c) = 𝓚.potStep e c := by
  have h1 : Λ.src e' ≠ Λ.src e := fun h ↦ by simp [h] at hd
  have h2 : Λ.src e' ≠ Λ.dst e := fun h ↦ by simp [h] at hd
  have h3 : Λ.dst e' ≠ Λ.src e := fun h ↦ by simp [h] at hd
  have h4 : Λ.dst e' ≠ Λ.dst e := fun h ↦ by simp [h] at hd
  refine ⟨?_, ?_, ?_⟩
  · change hopPerm _ _ e (hopPerm _ _ e' c) = hopPerm _ _ e' (hopPerm _ _ e c)
    refine Prod.ext (swapOcc_comm h1 h2 h3 h4 c.1) ?_
    change c.2 + Pi.single e' _ + Pi.single e _ = c.2 + Pi.single e _ + Pi.single e' _
    simp only [hopPerm_apply]
    rw [occNum_swapOcc_of_ne h1 h2, occNum_swapOcc_of_ne h3 h4,
      occNum_swapOcc_of_ne h1.symm h3.symm, occNum_swapOcc_of_ne h2.symm h4.symm, add_right_comm]
  · have k1 := hopWeight_mul_hopWeight h2 h1 h4 h3 c.1
    have k2 := hopWeight_mul_hopWeight h1 h2 h3 h4 c.1
    have k3 := hopWeight_mul_hopWeight h4 h3 h2 h1 c.1
    have k4 := hopWeight_mul_hopWeight h3 h4 h1 h2 c.1
    rw [swapOcc_symm (Λ.dst e)] at k1
    rw [swapOcc_symm (Λ.dst e), swapOcc_symm (Λ.dst e')] at k3
    rw [swapOcc_symm (Λ.dst e')] at k4
    change (t e' * hopWeight (Λ.dst e') (Λ.src e') c.1 +
        conj (t e') * hopWeight (Λ.src e') (Λ.dst e') c.1) *
        (t e * hopWeight (Λ.dst e) (Λ.src e) (swapOcc (Λ.src e') (Λ.dst e') c.1) +
          conj (t e) * hopWeight (Λ.src e) (Λ.dst e) (swapOcc (Λ.src e') (Λ.dst e') c.1)) =
      (t e * hopWeight (Λ.dst e) (Λ.src e) c.1 +
        conj (t e) * hopWeight (Λ.src e) (Λ.dst e) c.1) *
        (t e' * hopWeight (Λ.dst e') (Λ.src e') (swapOcc (Λ.src e) (Λ.dst e) c.1) +
          conj (t e') * hopWeight (Λ.src e') (Λ.dst e') (swapOcc (Λ.src e) (Λ.dst e) c.1))
    linear_combination -(t e * conj (t e')) * k1 - conj (t e) * conj (t e') * k2 -
      t e * t e' * k3 - conj (t e) * t e' * k4
  · refine (sum_mass_sub m _ _ _).trans (Eq.trans ?_ (sum_mass_sub m _ _ _).symm)
    change _ * ((occNum (swapOcc (Λ.src e') (Λ.dst e') c.1) _ -
      occNum (swapOcc (Λ.src e') (Λ.dst e') c.1) _ : ℤ) : ℝ) = _
    rw [occNum_swapOcc_of_ne h1.symm h3.symm, occNum_swapOcc_of_ne h2.symm h4.symm]

/-- **The hopping terms are local**: if every link shares an end with at most `D` links, itself
included, each hopping term commutes with all but `D`. -/
theorem isLocal_matterHopping {D : ℕ} (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D) :
    (matterHopping Λ m t hκ0 hκ hμ0 hμ).IsLocal D := fun e ↦ by
  refine ⟨_, hD e, fun e' he' ↦ ?_⟩
  rw [Finset.mem_filter, not_and, not_not] at he'
  have hd := he' (Finset.mem_univ _)
  exact ⟨fun h ↦ by simp [h] at hd, matterHopping_comm hd⟩

/-- **The part of the Hamiltonian that moves the configurations** is the sum of the magnetic
energies of the plaquettes and of the hopping terms. -/
theorem hoppingPart_eq :
    hoppingPart (hopData Λ plaq g m t) = ∑ p, cellEnergy g (plaq p).2.flow +
      ∑ e, hoppingEnergy Λ t e := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  have h := act_eq (hopData Λ plaq g m t) ψ x
  rw [HopData.act, add_right_inj] at h
  rw [← h, add_apply, lp.coeFn_add, Pi.add_apply, Fintype.sum_sum_type, sum_apply, sum_apply,
    lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [cellEnergy_apply, mul_add]
    change _ + conj ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * _ = _
    rw [Complex.conj_ofReal]
    rfl
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    change t e * hopWeight (Λ.dst e) (Λ.src e) x.1 * ψ (hopPerm _ _ e x) +
      conj (t e * hopWeight (Λ.dst e) (Λ.src e) (swapOcc (Λ.src e) (Λ.dst e) x.1)) *
        ψ (hopPerm _ _ e x) = (t e * hopWeight (Λ.dst e) (Λ.src e) x.1 +
          conj (t e) * hopWeight (Λ.src e) (Λ.dst e) x.1) * ψ (hopPerm _ _ e x)
    rw [swapOcc_symm (Λ.src e), hopWeight_swapOcc, map_mul, conj_hopWeight, add_mul]

/-- The same with the constant `|P|/g²` that makes the magnetic term nonnegative. -/
theorem hoppingPart_add_eq :
    hoppingPart (hopData Λ plaq g m t) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1 =
      (matterHopping Λ m t hκ0 hκ hμ0 hμ).boundedPart (fun p ↦ (plaq p).2.flow) g := by
  rw [hoppingPart_eq, add_right_comm, sum_cellEnergy_add, FluxHopping.boundedPart,
    op_matterHopping]

/-- **One step with separate plaquettes and hops.** The magnetic term and the hopping terms
commute, so that the step of the product formula is exactly
`S(τ) = e^{-i τ A / 2} e^{-i τ H_B} e^{-i τ K} e^{-i τ A / 2}`, `A` the electric energy and the mass
term, `H_B` the magnetic term and `K` the hopping terms. -/
theorem strangStep_eq (τ : ℝ) :
    strangStep (hopData Λ plaq g m t).diag (hoppingPart (hopData Λ plaq g m t)) τ =
      phase (hopData Λ plaq g m t).diag (τ / 2) *
        (expI (∑ p, cellEnergy g (plaq p).2.flow) τ * expI (∑ e, hoppingEnergy Λ t e) τ) *
          phase (hopData Λ plaq g m t).diag (τ / 2) := by
  have h : (masslessHopping Λ t).op = ∑ e, hoppingEnergy Λ t e := op_matterHopping
  rw [strangStep, hoppingPart_eq, expI_add]
  rw [← h]
  exact Commute.sum_left _ _ _ fun p _ ↦
    (commute_cellEnergy_of_shift (FluxHopping.commute_op_shift _) g _).symm

/-- **The energy of the ground state is bounded uniformly in the coupling**: a lower bound `E₀` of
the energy of the theory with fermions satisfies `E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|`, whatever the
masses and the hopping amplitudes. The trial state has no fermion, where the mass and the hopping
terms vanish. -/
theorem lowerBound_add_le (hg : g ≠ 0) {n q : ℕ} {E₀ : ℝ}
    (hE : (hopData Λ plaq g m t).IsLowerBound E₀) (hw : IsSparse (fun p ↦ (plaq p).2.flow) n q) :
    E₀ + Fintype.card P / g ^ 2 ≤ Fintype.card E / 2 + 3 / 2 * q * Fintype.card P := by
  refine lowerBound_add_le_of_embedding hg hw hE
    ⟨fun l ↦ ((fun _ ↦ false : V → Bool), l), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩
    Function.Embedding.inl (fun l ↦ le_of_eq ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun j hj l ↦ ?_
  · change g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2 + ∑ v, m v * (if false = true then 1 else 0) =
      g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    simp
  · cases j with
    | inl p => exact absurd ⟨p, rfl⟩ hj
    | inr e =>
      change t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) (fun _ ↦ false) * _) = 0
      simp [hopAmp]

end Hamiltonian

/-! ### The error of the product formula -/

variable {Λ plaq g m t} {n q D : ℕ}

/-- **The error of the product formula for `U(1)` gauge theory with fermions, for a general initial
state.** Let `H` be the Kogut–Susskind Hamiltonian with fermionic matter, with no truncation of the
fluxes, and `U(s) = e^{-i s H}`. Let `ψ` lie in its domain, with `‖(H + |P|/g²) ψ‖ ≤ 𝓔 ‖ψ‖`; the
constant makes the magnetic term nonnegative, and `E₀ + |P|/g² ≤ |E|/2 + (3/2) q |P|` for the ground
state energy at every coupling (`LGT.FluxMatter.lowerBound_add_le`). Let every link lie in at most
`n ≥ 1` plaquettes, each passing it at most once, let the plaquettes have at most `q ≥ 2` links, and
let every link share an end with at most `D` links, itself included. Let `|t_e| ≤ κ` and
`|m_v| ≤ μ`. Then `r` steps `S(τ) = e^{-i τ A / 2} e^{-i τ (H - A)} e^{-i τ A / 2}`, `A` the
electric energy and the mass term, with `n q τ ≤ 1` satisfy, for `Γ = max(1, g²)`,

`‖S(τ)^r ψ - U(rτ) ψ‖ ≤ (rτ) τ² (nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (𝓔 + κ |E| + μ |V| + Γ (|E| + q |P|) / 2) ‖ψ‖`.

The bound is the library's own statement. -/
theorem norm_trotter_propagator_sub_le (hg : g ≠ 0) {κ μ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn1 : 1 ≤ n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hq2 : 2 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D)
    {ψ h : ℓ²((V → Bool) × (E → ℤ), ℂ)} (hh : ∀ x, h x = (hopData Λ plaq g m t).act ψ x) {𝓔 : ℝ}
    (h𝓔 : 0 ≤ 𝓔) (hE : ‖h + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • ψ‖ ≤ 𝓔 * ‖ψ‖) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (hopData Λ plaq g m t).diag (hoppingPart (hopData Λ plaq g m t)) τ ^ r) ψ -
        (hopData Λ plaq g m t).propagator (r * τ) ψ‖ ≤
      r * τ * τ ^ 2 * (n * q / 2 + κ * (n * q / 2 + max 1 (g ^ 2) + 4 * μ ^ 2 + κ) +
          D * κ ^ 2 * (1 + 2 * μ + κ)) *
        (𝓔 + κ * Fintype.card E + μ * Fintype.card V +
          max 1 (g ^ 2) * (Fintype.card E + q * Fintype.card P) / 2) * ‖ψ‖ := by
  set 𝓚 := matterHopping Λ m t hκ0 hκ hμ0 hμ with h𝓚
  have hb : hoppingPart (hopData Λ plaq g m t) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1 =
      𝓚.boundedPart (fun p ↦ (plaq p).2.flow) g := hoppingPart_add_eq
  have hB : IsSelfAdjoint (hoppingPart (hopData Λ plaq g m t) +
      ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1) := by
    rw [hb]
    exact 𝓚.isSelfAdjoint_boundedPart
  rw [← norm_strangStep_add_const_pow_sub _ (isSelfAdjoint_hoppingPart _) hB]
  have hh' : ∀ x, (h + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • ψ) x = 𝓚.energy g x * ψ x +
      (hoppingPart (hopData Λ plaq g m t) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1) ψ x :=
    fun x ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hh, act_eq, add_apply, lp.coeFn_add, Pi.add_apply]
      exact add_assoc _ _ _
  revert hB hh'
  rw [hb]
  intro hB hh'
  refine (𝓚.norm_strangStep_pow_propagator_sub_le (isLocal_matterHopping hD) hg
    (PureFlux.isSparse_flow hflow hn hq) hn1 hq2 hh' h𝓔 hE rfl hτ hτ1 r).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  set Γ : ℝ := max 1 (g ^ 2) with hΓ
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans (le_max_left _ _)
  change r * τ * τ ^ 2 * (n * q / 2 * (𝓔 + Fintype.card V * μ + Fintype.card E * κ + _) +
    (κ * (n * q / 2 + Γ + (2 * μ) ^ 2 + κ) + D * κ ^ 2 * (1 + 2 * μ + κ)) *
      (𝓔 + Fintype.card V * μ + Fintype.card E * κ + _ + _)) ≤ _
  rw [mul_assoc (r * τ * τ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have k1 : 0 ≤ (n : ℝ) * q / 2 * (Γ * Fintype.card E / 2) := by positivity
  linarith

/-- **The error of the product formula for `U(1)` gauge theory with fermions, uniformly in the
coupling.** Let `ψ_j` be orthonormal eigenvectors of the Kogut–Susskind Hamiltonian `H` with
fermionic matter, with no truncation of the fluxes, with energies `ε_j ≤ E₀ + ω`, `E₀` a lower bound
of the energy, and let `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let every link lie in at most `n ≥ 1`
plaquettes, each passing it at most once, let the plaquettes have at most `q ≥ 2` links, and let
every link share an end with at most `D` links, itself included. Let `|t_e| ≤ κ` and `|m_v| ≤ μ`.
Then `r` steps `S(τ) = e^{-i τ A / 2} e^{-i τ (H - A)} e^{-i τ A / 2}`, `A` the electric energy and
the mass term, with `n q τ ≤ 1` satisfy, for `Γ = max(1, g²)`,

`‖S(τ)^r u(0) - u(rτ)‖ ≤ (rτ) τ² (nq/2 + κ (nq/2 + Γ + 4μ² + κ) + D κ² (1 + 2μ + κ))
  (ω + (Γ + 2κ) |E| + 2 Γ q |P| + 2 μ |V|) ‖u(0)‖`.

The bound is the library's own statement. -/
theorem norm_trotter_evolution_sub_le (hg : g ≠ 0) {E₀ ω κ μ : ℝ}
    (hE : (hopData Λ plaq g m t).IsLowerBound E₀) (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn1 : 1 ≤ n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) (hq2 : 2 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hD : ∀ e, (Finset.univ.filter fun e' ↦
      ¬Disjoint {Λ.src e, Λ.dst e} ({Λ.src e', Λ.dst e'} : Finset V)).card ≤ D) (hω : 0 ≤ ω)
    {ι : Type*} [Fintype ι] {ψ : ι → ℓ²((V → Bool) × (E → ℤ), ℂ)} (ho : Orthonormal ℂ ψ)
    {ε : ι → ℝ} (hε : ∀ i x, (hopData Λ plaq g m t).act (ψ i) x = ε i * ψ i x)
    (h1 : ∀ i, ε i ≤ E₀ + ω) (c : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : n * q * τ ≤ 1) (r : ℕ) :
    ‖(strangStep (hopData Λ plaq g m t).diag (hoppingPart (hopData Λ plaq g m t)) τ ^ r)
        (evolution ψ ε c 0) - evolution ψ ε c (r * τ)‖ ≤
      r * τ * τ ^ 2 * (n * q / 2 + κ * (n * q / 2 + max 1 (g ^ 2) + 4 * μ ^ 2 + κ) +
          D * κ ^ 2 * (1 + 2 * μ + κ)) *
        (ω + (max 1 (g ^ 2) + 2 * κ) * Fintype.card E + 2 * max 1 (g ^ 2) * q * Fintype.card P +
          2 * μ * Fintype.card V) * ‖evolution ψ ε c 0‖ := by
  have hw := PureFlux.isSparse_flow hflow hn hq
  set 𝓚 := matterHopping Λ m t hκ0 hκ hμ0 hμ with h𝓚
  set b : ℝ := Fintype.card P / g ^ 2 with hb
  have hb' : hoppingPart (hopData Λ plaq g m t) + (b : ℂ) • 1 =
      𝓚.boundedPart (fun p ↦ (plaq p).2.flow) g := hoppingPart_add_eq
  -- the eigenvalue equation with the constant
  have hε' : ∀ j x, 𝓚.energy g x * ψ j x + 𝓚.boundedPart (fun p ↦ (plaq p).2.flow) g (ψ j) x =
      ((ε j + b : ℝ) : ℂ) * ψ j x := fun j x ↦ by
    have h := hε j x
    rw [act_eq] at h
    rw [← hb', add_apply, lp.coeFn_add, Pi.add_apply, smul_apply, one_apply_eq_self,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, add_mul, ← h]
    exact (add_assoc _ _ _).symm
  have h0 := lowerBound_add_le hg hE hw
  set Γ : ℝ := max 1 (g ^ 2) with hΓ
  have hΓ1 : 1 ≤ Γ := le_max_left _ _
  have hV : 0 ≤ (Fintype.card V : ℝ) * μ := by positivity
  have hEκ : 0 ≤ (Fintype.card E : ℝ) * κ := by positivity
  have hEΓ : (Fintype.card E : ℝ) ≤ Γ * Fintype.card E :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hΓ1
  have hPΓ : (q : ℝ) * Fintype.card P ≤ Γ * (q * Fintype.card P) :=
    le_mul_of_one_le_left (by positivity) hΓ1
  have h := norm_trotter_propagator_sub_le hg hκ0 hκ hμ0 hμ hflow hn1 hn hq2 hq hD
    (ψ := evolution ψ ε c 0) (act_evolution _ hε c 0)
    (𝓔 := ω + Fintype.card E / 2 + 3 / 2 * q * Fintype.card P + Fintype.card V * μ +
      Fintype.card E * κ) (by positivity) (by
        rw [← evolution_add_const_mul]
        refine norm_evolution_mul_le ho ε c (by positivity)
          (fun j ↦ abs_le.2 ⟨?_, by linarith [h1 j]⟩) 0
        have h2 := 𝓚.neg_le_eigenvalue (ho.ne_zero j) (hε' j)
        change -(Fintype.card V * μ + Fintype.card E * κ) ≤ ε j + b at h2
        have h3 : 0 ≤ ω + Fintype.card E / 2 + 3 / 2 * q * Fintype.card P := by positivity
        linarith) hτ hτ1 r
  rw [HopData.propagator_evolution hε] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _))
  linarith

end FluxMatter

end LGT
