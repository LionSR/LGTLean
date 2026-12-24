/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionicInvariantOperators
import LGTLean.Models.PureFlux.Defs
import LGTLean.Reduction.FluxTailDynamics

/-!
# `U(1)` gauge theory with fermionic matter: exponential flux tails

The Kogut–Susskind Hamiltonian of `U(1)` gauge theory with one fermionic mode on every vertex of an
arbitrary finite lattice (`LGT.FluxMatter.fermionicHamiltonian`, with the flux group `ℤ`),

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

acts on the square-summable functions of the occupations `occ : V → Bool` and the integer fluxes
`l : E → ℤ`, with no truncation. In this basis it is a diagonal operator plus weighted
permutations: a plaquette shifts the fluxes by the flow of its loop, and the hopping term of a link
exchanges the occupations of its ends and changes the flux by their difference, with a sign from
the Jordan–Wigner strings (`LGT.FluxMatter.hopData`, `LGT.FluxMatter.repr_hamiltonianU1`).

The flux of a link `e` is a flux coordinate (`LGT.FluxMatter.isFluxCoordinate`): it can be
translated without changing anything else in the Hamiltonian, since the translations commute with
the matter. If `e` lies in at most `n` plaquettes and `|t_e| ≤ κ`, every state `ψ` of a window of
width `ω ≤ g² Λ₀² / 4` above a lower bound `E₀` of the energy satisfies

`Σ_{|l_e| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n + 4 κ g²)))) ‖ψ‖²`

(`LGT.FluxMatter.tsum_flux_tail_le`): the bound of the pure gauge theory, with the hopping amplitude
added to the plaquette coupling `n / (2g²)`. The masses do not enter. The truncated dynamics
follows (`LGT.FluxMatter.norm_evolution_sub_truncated_le`).

`E₀` is a lower bound of the energy on the whole space, including the sectors with static charges;
on the subspace of a fixed Gauss law, `ω` is measured from it.

Source of the Hamiltonian: arXiv:1503.02312, lines 450–530 and 1960–2010.

## Main definitions

* `LGT.FluxMatter.hopData` — the Hamiltonian as a diagonal operator plus weighted permutations.

## Main results

* `LGT.FluxMatter.repr_hamiltonianU1` — it is the Hamiltonian of the library.
* `LGT.FluxMatter.tsum_flux_tail_le` — **the exponential flux tail with fermionic matter**.
* `LGT.FluxMatter.norm_evolution_sub_truncated_le` — **the flux truncation of the dynamics**.
-/

open scoped ComplexConjugate lp TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FluxTail

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ### The hopping permutation -/

/-- The occupation number of a vertex as an integer. -/
def occNum (occ : V → Bool) (v : V) : ℤ :=
  if occ v then 1 else 0

/-- The occupations with the two vertices `x`, `y` exchanged. -/
def swapOcc (x y : V) (occ : V → Bool) : V → Bool :=
  occ ∘ Equiv.swap x y

omit [DecidableEq E] in
theorem occNum_swapOcc_left (x y : V) (occ : V → Bool) :
    occNum (swapOcc x y occ) x = occNum occ y := by
  simp [occNum, swapOcc]

omit [DecidableEq E] in
theorem occNum_swapOcc_right (x y : V) (occ : V → Bool) :
    occNum (swapOcc x y occ) y = occNum occ x := by
  simp [occNum, swapOcc]

theorem swapOcc_swapOcc (x y : V) (occ : V → Bool) : swapOcc x y (swapOcc x y occ) = occ := by
  funext v
  simp [swapOcc]

/-- **The hop on the link `e` from `x` to `y`**: exchange the occupations of `x` and `y`, and change
the flux of `e` by their difference `n_y - n_x`. It is an involution. -/
def hopPerm (x y : V) (e : E) : Equiv.Perm ((V → Bool) × (E → ℤ)) :=
  Function.Involutive.toPerm
    (fun c ↦ (swapOcc x y c.1, c.2 + Pi.single e (occNum c.1 y - occNum c.1 x))) fun c ↦ by
      refine Prod.ext (swapOcc_swapOcc x y c.1) ?_
      simp only [occNum_swapOcc_left, occNum_swapOcc_right]
      rw [add_assoc, ← Pi.single_add, show occNum c.1 y - occNum c.1 x +
        (occNum c.1 x - occNum c.1 y) = 0 by ring, Pi.single_zero, add_zero]

theorem hopPerm_apply (x y : V) (e : E) (c : (V → Bool) × (E → ℤ)) :
    hopPerm x y e c = (swapOcc x y c.1, c.2 + Pi.single e (occNum c.1 y - occNum c.1 x)) :=
  rfl

theorem hopPerm_symm (x y : V) (e : E) : (hopPerm x y e).symm = hopPerm x y e :=
  rfl

/-- A particle that hops from `y` to `x` exchanges the occupations. -/
theorem hopCfg_eq_swapOcc {x y : V} (hxy : x ≠ y) {occ : V → Bool} (hy : occ y = true)
    (hx : occ x = false) : hopCfg x y occ = swapOcc x y occ := by
  funext v
  by_cases h1 : v = x
  · subst h1
    simp [hopCfg, swapOcc, hy]
  · by_cases h2 : v = y
    · subst h2
      simp [hopCfg, swapOcc, hx, Function.update_of_ne h1]
    · simp [hopCfg, swapOcc, Function.update_of_ne h1, Function.update_of_ne h2,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-! ### The Hamiltonian -/

variable [Fintype V] [LinearOrder V] [Fintype E] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ) (t : E → ℂ)

/-- The sign of a hop from `y` to `x`: the Jordan–Wigner strings of the two ends. -/
def hopSign (x y : V) (occ : V → Bool) : ℂ :=
  paritySign ℂ (Finset.univ.filter (· < x)) (hopCfg x y occ) *
    paritySign ℂ (Finset.univ.filter (· < y)) occ

omit [DecidableEq V] [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
theorem norm_paritySign (S : Finset V) (occ : V → Bool) : ‖paritySign ℂ S occ‖ = 1 := by
  rw [paritySign, norm_prod]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  split_ifs <;> simp

omit [DecidableEq V] [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
theorem conj_paritySign (S : Finset V) (occ : V → Bool) :
    conj (paritySign ℂ S occ) = paritySign ℂ S occ := by
  rw [paritySign, map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- **`U(1)` gauge theory with fermions in the basis of occupations and fluxes.** -/
def hopData : HopData ((V → Bool) × (E → ℤ)) (P ⊕ E) where
  diag c := g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * if c.1 v then 1 else 0
  perm := Sum.elim (fun p ↦ (Equiv.refl _).prodCongr (Equiv.addRight (plaq p).2.flow))
    fun e ↦ hopPerm (Λ.src e) (Λ.dst e) e
  coeff := Sum.elim (fun _ _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) fun e c ↦
    t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 * hopSign (Λ.dst e) (Λ.src e) c.1)
  bound := Sum.elim (fun _ ↦ (g ^ 2)⁻¹ / 2) fun e ↦ ‖t e‖
  norm_coeff_le k c := by
    cases k with
    | inl p =>
      simp only [Sum.elim_inl]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    | inr e =>
      simp only [Sum.elim_inr]
      rw [norm_mul, norm_mul, hopSign, norm_mul, norm_paritySign, norm_paritySign, mul_one, mul_one]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [hopAmp]
      split_ifs <;> simp

/-- Exchanging the occupations reverses a hop, with the same sign. -/
theorem hopAmp_mul_hopSign_swapOcc {x y : V} (hxy : x ≠ y) (occ : V → Bool) :
    hopAmp ℂ x y (swapOcc x y occ) * hopSign x y (swapOcc x y occ) =
      hopAmp ℂ y x occ * hopSign y x occ := by
  have h1 : swapOcc x y occ y = occ x := by simp [swapOcc]
  have h2 : swapOcc x y occ x = occ y := by simp [swapOcc]
  by_cases hx : occ x = true
  · by_cases hy : occ y = true
    · simp [hopAmp, h1, h2, hx, hy]
    · have hy' : occ y = false := by simpa using hy
      have h3 : hopCfg y x occ = swapOcc x y occ := by
        rw [hopCfg_eq_swapOcc hxy.symm hx hy', swapOcc, swapOcc, Equiv.swap_comm]
      have h4 : hopCfg x y (swapOcc x y occ) = occ := by
        rw [hopCfg_eq_swapOcc hxy (by rw [h1, hx]) (by rw [h2, hy']), swapOcc_swapOcc]
      rw [hopSign, hopSign, h3, h4, hopAmp, hopAmp, h1, h2]
      ring
  · simp [hopAmp, h1, hx]

section Coordinates

/-- An operator that sends every basis vector `b_c` to `a(c) b_{ρ c}`, `ρ` a permutation, acts on
the coordinates by `ψ ↦ (a ψ) ∘ ρ⁻¹`. -/
theorem repr_apply_of_monomial {X M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis X ℂ M) (A : Module.End ℂ M) (a : X → ℂ) (ρ : Equiv.Perm X)
    (h : ∀ c, A (b c) = a c • b (ρ c)) (ψ : M) (x : X) :
    b.repr (A ψ) x = a (ρ.symm x) * b.repr ψ (ρ.symm x) := by
  classical
  have hL : (Finsupp.lapply x ∘ₗ b.repr.toLinearMap) ∘ₗ A =
      a (ρ.symm x) • (Finsupp.lapply (ρ.symm x) ∘ₗ b.repr.toLinearMap) := by
    refine b.ext fun c ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, h, map_smul,
      b.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hx : ρ c = x
    · simp [← hx]
    · have : c ≠ ρ.symm x := fun hc ↦ hx (by simp [hc])
      simp [hx, this]
  exact LinearMap.congr_fun hL ψ

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : V → ℤ)

/-- The Hamiltonian of `U(1)` gauge theory with fermions, from the Hamiltonian of the library for
the flux group `ℤ`: both orientations of every plaquette with coupling `-1/(2g²)`, the electric
energy `(g²/2) l²`, the masses `m v` and the hopping amplitudes `t e` and `conj (t e)`. -/
abbrev hamiltonianU1 : Module.End ℂ (StateSpace ℂ ℤ V E) :=
  fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s (PureFlux.withReverse Λ plaq)
    (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun _ l ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (l : ℂ) ^ 2)
    (fun v ↦ (m v : ℂ)) t fun e ↦ conj (t e)

/-- **The Hamiltonian of the library in the basis of occupations and fluxes** is the operator of
`LGT.FluxMatter.hopData`, on every lattice without self-loops. -/
theorem repr_hamiltonianU1 (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (ψ : StateSpace ℂ ℤ V E)
    (x : (V → Bool) × (E → ℤ)) :
    (tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr
        (hamiltonianU1 Λ plaq g m t c s ψ) x =
      (hopData Λ plaq g m t).act
        ((tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)).repr ψ) x := by
  set b := tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ) with hb
  set S := system (integerPairing c) 1 (integerPairing_one c) Λ s with hS
  have hbc : ∀ q, b q = tensorBasis ℂ q.1 q.2 := fun q ↦ tensorBasisBasis_apply q
  -- the terms
  have hel : ∀ e, b.repr (S.linkEmb e
      (fluxOperator fun l : ℤ ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (l : ℂ) ^ 2) ψ) x =
      ((g ^ 2 / 2 : ℝ) : ℂ) * (x.2 e : ℂ) ^ 2 * b.repr ψ x := fun e ↦
    repr_apply_of_monomial b _ (fun q ↦ ((g ^ 2 / 2 : ℝ) : ℂ) * (q.2 e : ℂ) ^ 2) (Equiv.refl _)
      (fun q ↦ by
        rw [Equiv.refl_apply, hbc]
        exact fluxOperator_tensorBasis (integerPairing c) 1 (integerPairing_one c) Λ s e _ q.1 q.2)
      ψ x
  have hma : ∀ v, b.repr (S.matterEmb v (number ℂ) ψ) x =
      (if x.1 v then 1 else 0) * b.repr ψ x := fun v ↦
    repr_apply_of_monomial b _ (fun q ↦ if q.1 v then 1 else 0) (Equiv.refl _)
      (fun q ↦ by rw [Equiv.refl_apply, hbc, number_tensorBasis]) ψ x
  have hpl : ∀ p, b.repr (S.wilsonLoop (plaq p).2 ψ) x =
      b.repr ψ (x.1, x.2 - (plaq p).2.flow) := fun p ↦ by
    have := repr_apply_of_monomial b (S.wilsonLoop (plaq p).2) (fun _ ↦ 1)
      ((Equiv.refl _).prodCongr (Equiv.addRight (plaq p).2.flow)) (fun q ↦ by
        rw [hbc, hbc, one_smul, wilsonLoop_tensorBasis]
        congr 1
        funext e
        simp) ψ x
    rw [this, one_mul, sub_eq_add_neg]
    rfl
  have hpr : ∀ p, b.repr (S.wilsonLoop (plaq p).2.reverse ψ) x =
      b.repr ψ (x.1, x.2 + (plaq p).2.flow) := fun p ↦ by
    have := repr_apply_of_monomial b (S.wilsonLoop (plaq p).2.reverse) (fun _ ↦ 1)
      ((Equiv.refl _).prodCongr (Equiv.addRight (-(plaq p).2.flow))) (fun q ↦ by
        rw [hbc, hbc, one_smul, wilsonLoop_tensorBasis]
        congr 1
        funext e
        simp [Lattice.Path.flow_reverse]) ψ x
    rw [this, one_mul]
    congr 1
    exact Prod.ext rfl (by simp)
  have hfw : ∀ e, b.repr (S.fermionHopping τ
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) ψ) x =
      hopAmp ℂ (Λ.dst e) (Λ.src e) x.1 * hopSign (Λ.dst e) (Λ.src e) x.1 *
        b.repr ψ (hopPerm (Λ.src e) (Λ.dst e) e x) := fun e ↦ by
    rw [← hopAmp_mul_hopSign_swapOcc (hΛ e)]
    refine repr_apply_of_monomial b _ (fun q ↦ hopAmp ℂ (Λ.src e) (Λ.dst e) q.1 *
      hopSign (Λ.src e) (Λ.dst e) q.1) (hopPerm (Λ.src e) (Λ.dst e) e) (fun q ↦ ?_) ψ x
    rw [hbc, hbc, fermionHopping_tensorBasis _ _ _ _ _ (hΛ e),
      hopping_forward_tensorBasis _ _ _ _ _ _ (hΛ e), smul_smul, mul_comm]
    by_cases hd : q.1 (Λ.dst e) = true
    · by_cases hs : q.1 (Λ.src e) = true
      · simp [hopAmp, hs]
      · have hs' : q.1 (Λ.src e) = false := by simpa using hs
        rw [hopCfg_eq_swapOcc (hΛ e) hd hs', hopPerm_apply, hopSign,
          hopCfg_eq_swapOcc (hΛ e) hd hs']
        congr 2
        funext e'
        by_cases he : e' = e
        · subst he
          simp [occNum, hd, hs']
        · simp [he]
    · simp [hopAmp, hd]
  have hbw : ∀ e, b.repr (S.fermionHopping τ
      (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) ψ) x =
      hopAmp ℂ (Λ.dst e) (Λ.src e) (swapOcc (Λ.src e) (Λ.dst e) x.1) *
        hopSign (Λ.dst e) (Λ.src e) (swapOcc (Λ.src e) (Λ.dst e) x.1) *
        b.repr ψ (hopPerm (Λ.src e) (Λ.dst e) e x) := fun e ↦ by
    refine repr_apply_of_monomial b _ (fun q ↦ hopAmp ℂ (Λ.dst e) (Λ.src e) q.1 *
      hopSign (Λ.dst e) (Λ.src e) q.1) (hopPerm (Λ.src e) (Λ.dst e) e) (fun q ↦ ?_) ψ x
    rw [hbc, hbc, fermionHopping_tensorBasis _ _ _ _ _ (hΛ e).symm,
      hopping_backward_tensorBasis _ _ _ _ _ _ (hΛ e), smul_smul, mul_comm]
    by_cases hd : q.1 (Λ.src e) = true
    · by_cases hs : q.1 (Λ.dst e) = true
      · simp [hopAmp, hs]
      · have hs' : q.1 (Λ.dst e) = false := by simpa using hs
        have h1 : hopCfg (Λ.dst e) (Λ.src e) q.1 = swapOcc (Λ.src e) (Λ.dst e) q.1 := by
          rw [hopCfg_eq_swapOcc (hΛ e).symm hd hs', swapOcc, swapOcc, Equiv.swap_comm]
        rw [h1, hopPerm_apply, hopSign, h1]
        congr 2
        funext e'
        by_cases he : e' = e
        · subst he
          simp [occNum, hd, hs', sub_eq_add_neg]
        · simp [he]
    · simp [hopAmp, hd]
  -- the sum of the terms
  rw [hamiltonianU1, fermionicHamiltonian_eq, ← hS, HopData.act]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr, hel, hma, hpl, hpr,
    hfw, hbw, hopData, hopPerm_symm, ← Finset.sum_mul, ← Finset.sum_add_distrib, map_mul,
    Complex.conj_ofReal]
  have hsgn : ∀ (e : E) (occ : V → Bool), conj (hopAmp ℂ (Λ.dst e) (Λ.src e) occ) *
      conj (hopSign (Λ.dst e) (Λ.src e) occ) =
        hopAmp ℂ (Λ.dst e) (Λ.src e) occ * hopSign (Λ.dst e) (Λ.src e) occ := fun e occ ↦ by
    rw [hopSign, map_mul, conj_paritySign, conj_paritySign]
    congr 1
    rw [hopAmp]
    split_ifs <;> simp
  simp only [hsgn, hopPerm_apply]
  have hdiag : (∑ i, ((g ^ 2 / 2 : ℝ) : ℂ) * (x.2 i : ℂ) ^ 2) * b.repr ψ x +
      ∑ i, (m i : ℂ) * ((if x.1 i = true then 1 else 0) * b.repr ψ x) =
      ((g ^ 2 / 2 * ∑ e, (x.2 e : ℝ) ^ 2 + ∑ v, m v * if x.1 v = true then 1 else 0 : ℝ) : ℂ) *
        b.repr ψ x := by
    push_cast
    simp only [add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  rw [← hdiag, add_assoc]
  congr 2
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [add_comm]
    congr 3
  · exact Finset.sum_congr rfl fun e _ ↦ by ring

end Coordinates

/-! ### Flux tails -/

variable {Λ plaq g m t}

omit [DecidableEq V] [Fintype V] [LinearOrder V] in
/-- The occupations of two sites differ by at most one. -/
theorem abs_occNum_sub_le (occ : V → Bool) (x y : V) : |occNum occ y - occNum occ x| ≤ 1 := by
  rw [occNum, occNum]
  split_ifs <;> simp

/-- **The flux of a link is a flux coordinate of the theory with fermions**, with
`v = n / (2g²) + κ` for a link in at most `n` plaquettes, each passing it at most once, with hopping
amplitude at most `κ`. -/
theorem isFluxCoordinate (e : E) (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ‖t e‖ ≤ κ) :
    IsFluxCoordinate (hopData Λ plaq g m t) (fun c ↦ c.2 e) (g ^ 2) (n / (2 * g ^ 2) + κ) where
  exists_shift j := by
    refine ⟨(Equiv.refl _).prodCongr (Equiv.addRight (Pi.single e j)), fun k c ↦ ?_, fun k c ↦ ?_,
      fun c ↦ ?_⟩
    · cases k with
      | inl p => exact Prod.ext rfl (add_right_comm _ _ _)
      | inr e' => exact Prod.ext rfl (add_right_comm _ _ _)
    · cases k <;> rfl
    · have hsum : ∑ e', (((c.2 e' + (Pi.single e j : E → ℤ) e' : ℤ) : ℝ) ^ 2 -
          (c.2 e' : ℝ) ^ 2) = ((c.2 e : ℝ) + j) ^ 2 - (c.2 e : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ he'
          simp [Pi.single_eq_of_ne he']
        · simp
      rw [Finset.sum_sub_distrib] at hsum
      change g ^ 2 / 2 * ∑ e', ((c.2 e' + (Pi.single e j : E → ℤ) e' : ℤ) : ℝ) ^ 2 +
        ∑ v, m v * (if c.1 v then 1 else 0) = g ^ 2 / 2 * ∑ e', (c.2 e' : ℝ) ^ 2 +
          ∑ v, m v * (if c.1 v then 1 else 0) + _
      linear_combination g ^ 2 / 2 * hsum
  abs_sub_le k c := by
    cases k with
    | inl p =>
      change |c.2 e - (c.2 e + (plaq p).2.flow e)| ≤ 1
      rw [sub_add_cancel_left, abs_neg]
      exact hflow p
    | inr e' =>
      change |c.2 e - (c.2 e + (Pi.single e' _ : E → ℤ) e)| ≤ 1
      rw [sub_add_cancel_left, abs_neg]
      by_cases he : e' = e
      · subst he
        rw [Pi.single_eq_same]
        exact abs_occNum_sub_le _ _ _
      · rw [Pi.single_eq_of_ne (Ne.symm he)]
        simp
  exists_sum_le := by
    refine ⟨(Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).disjSum {e}, fun k hk c ↦ ?_, ?_⟩
    · cases k with
      | inl p =>
        have hp : (plaq p).2.flow e = 0 := by simpa using hk
        change c.2 e + (plaq p).2.flow e = c.2 e
        rw [hp, add_zero]
      | inr e' =>
        have he : e ≠ e' := fun h ↦ hk (by simp [h])
        change c.2 e + (Pi.single e' _ : E → ℤ) e = c.2 e
        rw [Pi.single_eq_of_ne he, add_zero]
    · rw [Finset.sum_disjSum, Finset.sum_singleton]
      simp only [hopData, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul]
      have h : ((Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card : ℝ) ≤ n := by
        exact_mod_cast hn
      refine add_le_add ?_ hκ
      calc _ ≤ (n : ℝ) * ((g ^ 2)⁻¹ / 2) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

omit [DecidableEq V] [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
private theorem rate_eq {g : ℝ} (hg : g ≠ 0) (n Λ₀ : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hv : 0 < n + κ) :
    0 < n / (2 * g ^ 2) + κ ∧
      √(g ^ 2 / (n / (2 * g ^ 2) + κ)) * Λ₀ / 8 = g ^ 2 * Λ₀ / (4 * √(2 * n + 4 * κ * g ^ 2)) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hw : 0 < 2 * n + 4 * κ * g ^ 2 := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with hn | hn
    · have : 0 < κ := by linarith
      positivity
    · positivity
  have hv' : n / (2 * g ^ 2) + κ = (2 * n + 4 * κ * g ^ 2) / (4 * g ^ 2) := by
    field_simp
    ring
  refine ⟨by rw [hv']; positivity, ?_⟩
  have h : √(g ^ 2 / (n / (2 * g ^ 2) + κ)) = 2 * g ^ 2 / √(2 * n + 4 * κ * g ^ 2) := by
    rw [hv', show g ^ 2 / ((2 * n + 4 * κ * g ^ 2) / (4 * g ^ 2)) =
      (2 * g ^ 2) ^ 2 / (2 * n + 4 * κ * g ^ 2) by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [h]
  ring

/-- **Exponential flux tails of the low-energy states of `U(1)` gauge theory with fermions**, on an
arbitrary finite lattice and with no truncation. Let the link `e` lie in at most `n` plaquettes,
each passing it at most once, with hopping amplitude at most `κ`; let `E₀` be a lower bound of the
energy and `W` a window of width `ω ≤ g² Λ₀² / 4` above it. Then every `ψ ∈ W` has
`Σ_{|l_e| ≥ 2Λ₀} |ψ|² ≤ 8 exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n + 4 κ g²)))) ‖ψ‖²`. -/
theorem tsum_flux_tail_le (hg : g ≠ 0) {E₀ ω : ℝ} (hE : (hopData Λ plaq g m t).IsLowerBound E₀)
    {W : Submodule ℂ ℓ²((V → Bool) × (E → ℤ), ℂ)} (hW : (hopData Λ plaq g m t).IsWindow W E₀ ω)
    (e : E) (hflow : ∀ p, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ‖t e‖ ≤ κ) (hv : 0 < n + κ) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4)
    {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} (hψ : ψ ∈ W) :
    ∑' c, {c : (V → Bool) × (E → ℤ) | 2 * (Λ₀ : ℤ) ≤ |c.2 e|}.indicator (fun c ↦ ‖ψ c‖ ^ 2) c ≤
      8 * Real.exp (-(4 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n + 4 * κ * g ^ 2))))) *
        ‖ψ‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := rate_eq hg n Λ₀ ((norm_nonneg _).trans hκ) hv
  rw [← h2]
  exact (isFluxCoordinate e hflow hn hκ).tsum_tail_le (by positivity) h1 hE hW hΛ₀ hω hψ

/-- **Flux truncation of the dynamics of `U(1)` gauge theory with fermions.** Let `ψ_j` be
orthonormal eigenvectors of the untruncated Hamiltonian with energies `ε_j ∈ [E₀, E₀ + ω]`, `E₀` a
lower bound of the energy, and `u(t) = Σ_j c_j e^{-i ε_j t} ψ_j`. Let `H_Λ` be the Hamiltonian
truncated to fluxes `|l_e| < 2Λ₀` on every link, `ω ≤ g² Λ₀² / 4`. Then for all times `T`

`‖u(T) - e^{-i T H_Λ} 1_Λ u(0)‖ ≤ (1 + (|P| / g² + 2 Σ_e |t_e|) |T|) √(8 |E|)
  exp(-2Λ₀ arsinh(g² Λ₀ / (4 √(2n + 4 κ g²)))) ‖u(0)‖`. -/
theorem norm_evolution_sub_truncated_le (hg : g ≠ 0) {E₀ ω : ℝ}
    (hE : (hopData Λ plaq g m t).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hv : 0 < n + κ) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω0 : 0 ≤ ω)
    (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²((V → Bool) × (E → ℤ), ℂ)} (ho : Orthonormal ℂ ψ) {ε : ι → ℝ}
    (hε : ∀ i x, (hopData Λ plaq g m t).act (ψ i) x = ε i * ψ i x) (h0 : ∀ i, E₀ ≤ ε i)
    (h1 : ∀ i, ε i ≤ E₀ + ω) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x ∈ box (fun (e : E) (x : (V → Bool) × (E → ℤ)) ↦ x.2 e) Λ₀,
      |(hopData Λ plaq g m t).diag x| ≤ C) (c : ι → ℂ) (T : ℝ) :
    ‖evolution ψ ε c T - NormedSpace.exp ((-T : ℂ) •
        (Complex.I • truncated (hopData Λ plaq g m t) (box (fun e x ↦ x.2 e) Λ₀) hC hB))
          (cut (box (fun e x ↦ x.2 e) Λ₀) (evolution ψ ε c 0))‖ ≤
      (1 + (Fintype.card P / g ^ 2 + 2 * ∑ e, ‖t e‖) * |T|) * (√(8 * Fintype.card E) *
        Real.exp (-(2 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n + 4 * κ * g ^ 2))))) *
          ‖evolution ψ ε c 0‖) := by
  obtain ⟨h2, h3⟩ := rate_eq hg n Λ₀ hκ0 hv
  rw [← h3]
  refine (FluxTail.norm_evolution_sub_truncated_le
    (fun e ↦ isFluxCoordinate e (fun p ↦ hflow p e) (hn e) (hκ e)) (by positivity) h2 hE hΛ₀
    hω0 hω ho hε h0 h1 hC hB c T).trans (le_of_eq ?_)
  have hb : 2 * ∑ k, |(hopData Λ plaq g m t).bound k| =
      Fintype.card P / g ^ 2 + 2 * ∑ e, ‖t e‖ := by
    simp only [hopData, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, abs_norm,
      abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hb]

end FluxMatter

end LGT
