/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLinks
import LGTLean.Models.FluxMatter.FlipHops
import LGTLean.Models.PureFlux.VacuumEnergy

/-!
# The vacuum energy of lattice QED at strong coupling, uniformly in the volume

The `U(1)` Kogut–Susskind Hamiltonian with staggered fermions or hard-core bosons on an arbitrary
finite lattice, without truncation of the integer fluxes,

`H = (g² / 2) Σ_e E_e² + Σ_v m_v n_v + Σ_p (β_p W_p + h.c.) + Σ_e (t_e ψ†_src U_e ψ_dst + h.c.)`,

for strong coupling and large masses. Let `Δ ≤ g² / 2` and `Δ ≤ |m_v|`, let every loop have flux
on at most `k` links, `k ≥ 3`, and let the couplings at every link and at every vertex have strength
at most `J`: `|t_e| + 2 Σ_{p ∋ e} |β_p| ≤ J` and `Σ_{e ∋ v} |t_e| ≤ J`. If `4 k J ≤ Δ`, the ground
state energy is the second-order one, `LGT.FluxMatter.secondOrderEnergy`, up to

`8 (k J / Δ)² (Σ_e |t_e| + 2 Σ_p |β_p|)`

(`LGT.FluxMatter.abs_lowestEnergy_u1Fermionic_sub_le`, `LGT.FluxMatter.abs_lowestEnergy_u1_sub_le`).
On the periodic square lattice with staggered masses `± M`, `|t_e| = τ` and a uniform `β`, the
energy per site is `-M / 2 - 2 τ² / (g² / 2 + 2 M) - |β|² / g²` up to `456 (τ + |β|)³ / Δ²`, if
`32 (τ + |β|) ≤ Δ` (`LGT.FluxMatter.abs_lowestEnergy_staggeredFermions_sub_le`,
`LGT.FluxMatter.abs_lowestEnergy_staggeredBosons_sub_le`).
The condition and the error for each site do not depend on the size of the lattice, in contrast to
the statements of `LGTLean.Models.FluxMatter.StrongCoupling`, which give in addition the ground
state and the gap for a bounded total coupling. No bound on the gap uniform in the volume is proved
here.

The general statement, for any abelian group of fluxes and even electric energies with a gap, is
`LGT.FluxMatter.abs_lowestEnergy_flipTerms_sub_le` of `LGTLean.Models.FluxMatter.FlipHops`. This
file shows that the hops of the fermions and of the hard-core bosons are the products of flips to
which it applies (`LGT.FluxMatter.fermionHops_eq_flipHops`,
`LGT.FluxMatter.hardCoreHops_eq_flipHops`).

*Source.* The strong-coupling vacuum with staggered fermions: Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 1077–1104. The method: Bravyi, DiVincenzo and Loss, arXiv:1105.0675,
`thm:local`, line 1938. The constants are not in the sources.
-/

open scoped TensorProduct lp
open ManyBody Finset

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson PureFlux

/-! ### Fermions and hard-core bosons -/

section Signs

variable {V : Type*} [DecidableEq V]

/-- The flips of the hard-core bosons have no signs and commute. -/
theorem isFlipSign_one : IsFlipSign (fun (_ : V) (_ : V → Bool) ↦ (1 : ℂ)) 1 where
  norm_eq _ _ := norm_one
  flip_self _ _ := (star_one ℂ).symm
  mul_self := one_mul 1
  exchange _ _ := by simp

/-- A flip changes the sign of a parity string that contains the vertex. -/
theorem paritySign_flipOcc (S : Finset V) (w : V) (occ : V → Bool) :
    paritySign ℂ S (flipOcc w occ) = (if w ∈ S then -1 else 1) * paritySign ℂ S occ := by
  have h1 : ∀ T : Finset V, w ∉ T → paritySign ℂ T (flipOcc w occ) = paritySign ℂ T occ :=
    fun T hT ↦ prod_congr rfl fun v hv ↦ by
      rw [flipOcc_apply_of_ne (ne_of_mem_of_not_mem hv hT)]
  split_ifs with h
  · have h2 := h1 _ (notMem_erase w S)
    rw [paritySign, paritySign] at h2 ⊢
    rw [← mul_prod_erase S _ h, ← mul_prod_erase S (fun v ↦ if occ v then (-1 : ℂ) else 1) h, h2]
    cases h3 : occ w <;> simp [flipOcc, h3]
  · rw [h1 S h, one_mul]

variable [Fintype V] [LinearOrder V]

variable (V) in
/-- The sign of the flip `ψ_v + ψ_v†` of a fermion: the parity of the occupations before `v`. -/
def fermionSign (v : V) (occ : V → Bool) : ℂ := paritySign ℂ (univ.filter (· < v)) occ

/-- **The flips of the fermions anticommute.** -/
theorem isFlipSign_fermionSign : IsFlipSign (fermionSign V) (-1) where
  norm_eq _ _ := norm_paritySign _ _
  flip_self v occ := by
    rw [fermionSign, paritySign_flipOcc, ite_eq_right (by simp), one_mul]
    exact (star_paritySign _ _).symm
  mul_self := by norm_num
  exchange {v w} h occ := by
    simp only [fermionSign, paritySign_flipOcc, mem_filter, mem_univ, true_and]
    rcases lt_or_gt_of_ne h with h1 | h1
    · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1]
      ring
    · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h1.le)]
      ring

/-- The sign of a hop of a fermion is that of the two flips. -/
theorem hopSign_eq_fermionSign {x y : V} (hxy : x ≠ y) {occ : V → Bool}
    (h : hopAmp ℂ x y occ ≠ 0) :
    hopSign x y occ = fermionSign V x (flipOcc y occ) * fermionSign V y occ := by
  rw [hopSign, ← flipOcc_flipOcc_eq_hopCfg hxy h, fermionSign, paritySign_flipOcc _ x,
    ite_eq_right (by simp), one_mul]
  rfl

end Signs

section Hops

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

include hloop

/-- Two adjoint pairs with the same configurations and the same coefficients are equal. -/
private theorem hops_eq {A B : E → Module.End ℂ (StateSpace ℂ F V E)}
    {ε ε' : E → (V → Bool) → ℂ} {η : V → (V → Bool) → ℂ} {κ : ℂ}
    (hη : IsFlipSign η κ)
    (hAB : ∀ e, IsAdjointPair (configBasis F V E) (A e) (B e)
      (fun q ↦ ε e q.1 * hopAmp ℂ (Λ.src e) (Λ.dst e) q.1)
      (fun q ↦ ε' e q.1 * hopAmp ℂ (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))))
    (hε : ∀ e occ, hopAmp ℂ (Λ.src e) (Λ.dst e) occ ≠ 0 →
      ε e occ = η (Λ.src e) (flipOcc (Λ.dst e) occ) * η (Λ.dst e) occ)
    (hε' : ∀ e occ, hopAmp ℂ (Λ.dst e) (Λ.src e) occ ≠ 0 →
      ε' e occ = η (Λ.dst e) (flipOcc (Λ.src e) occ) * η (Λ.src e) occ) :
    A = (flipHops u Λ η).1 ∧ B = (flipHops u Λ η).2 := by
  refine ⟨funext fun e ↦ (configBasis F V E).ext fun q ↦ ?_,
    funext fun e ↦ (configBasis F V E).ext fun q ↦ ?_⟩
  · rw [(hAB e).left, (isAdjointPair_flipHops u Λ hη e (hloop e)).left]
    congr 1
    by_cases h : hopAmp ℂ (Λ.src e) (Λ.dst e) q.1 = 0
    · rw [h, mul_zero, mul_zero]
    · rw [hε e _ h]
  · rw [(hAB e).right, (isAdjointPair_flipHops u Λ hη e (hloop e)).right]
    congr 1
    by_cases h : hopAmp ℂ (Λ.dst e) (Λ.src e) q.1 = 0
    · rw [h, mul_zero, mul_zero]
    · rw [hε' e _ h]

/-- **The hopping operators of the fermions are products of anticommuting flips.** -/
theorem fermionHops_eq_flipHops [LinearOrder V] :
    fermionHops χ u hc Λ s = flipHops u Λ (fermionSign V) := by
  obtain ⟨h1, h2⟩ := hops_eq u Λ hloop isFlipSign_fermionSign
    (A := (fermionHops χ u hc Λ s).1) (B := (fermionHops χ u hc Λ s).2)
    (ε := fun e ↦ hopSign (Λ.src e) (Λ.dst e)) (ε' := fun e ↦ hopSign (Λ.dst e) (Λ.src e))
    (fun e ↦ isAdjointPair_hopping_fermion χ u hc Λ s e (hloop e))
    (fun e _ h ↦ hopSign_eq_fermionSign (hloop e) h)
    (fun e _ h ↦ hopSign_eq_fermionSign (hloop e).symm h)
  exact Prod.ext h1 h2

/-- The hopping operators of the hard-core bosons are products of commuting flips. -/
theorem hardCoreHops_eq_flipHops :
    hardCoreHops χ u hc Λ s = flipHops u Λ fun _ _ ↦ 1 := by
  obtain ⟨h1, h2⟩ := hops_eq u Λ hloop isFlipSign_one
    (A := (hardCoreHops χ u hc Λ s).1) (B := (hardCoreHops χ u hc Λ s).2)
    (ε := fun _ _ ↦ 1) (ε' := fun _ _ ↦ 1)
    (fun e ↦ isAdjointPair_hopping_hardCore χ u hc Λ s e (hloop e))
    (fun _ _ _ ↦ (one_mul 1).symm) (fun _ _ _ ↦ (one_mul 1).symm)
  exact Prod.ext h1 h2

end Hops

/-! ### Integer fluxes -/

section Integer

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype V] [Fintype E] (Λ : Lattice V E) (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (m : V → ℝ) (t : E → ℂ) {g2 Δ J : ℝ} {k n : ℕ}
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2) (hΔm : ∀ v, Δ ≤ |m v|)
  (hn : 0 < n) (hn3 : n ≤ 3) (hflow : ∀ p, (n : ℤ) ≤ ∑ e, (plaq p).2.flow e ^ 2) (hk3 : 3 ≤ k)
  (hk : ∀ p, #{e | (plaq p).2.flow e ≠ 0} ≤ k) (hJ0 : 0 ≤ J)
  (hJE : ∀ e, ‖t e‖ + 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ J)
  (hJV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ J)
  (hJΔ : 8 * J ≤ Δ) (hkJ : 4 * (k * J) ≤ n * Δ)
  (hinj : Function.Injective
    (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))

include hloop hΔ hΔg hΔm hn hn3 hflow hk3 hk hJ0 hJE hJV hJΔ hkJ hinj

private theorem abs_lowestEnergy_u1_flipTerms_sub_le {η : V → (V → Bool) → ℂ} {κ : ℂ}
    (hη : IsFlipSign η κ) :
    |lowestEnergy ((extendL2 (configBasis ℤ V E)
          (∑ a, flipTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq β t η a) :
        ℓ²(Config ℤ V E, ℂ) →ₗ[ℂ] ℓ²(Config ℤ V E, ℂ)) +ᵥ
          diagonalOperator (u1Energy (E := E) g2 m)) - secondOrderEnergy Λ plaq β m t g2| ≤
      8 * (k * J / (n * Δ)) ^ 2 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) := by
  have hg : 0 < g2 := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : ∀ p, ∑ e, (g2 / 2 * (((plaq p).2.flow e • (1 : ℤ) : ℤ) : ℝ) ^ 2 -
      g2 / 2 * ((0 : ℤ) : ℝ) ^ 2) = g2 / 2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) := fun p ↦ by
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    simp
  have key := abs_lowestEnergy_flipTerms_sub_le (integerPairing c) 1 (integerPairing_one c) Λ s plaq
    β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t hloop (Δ := Δ) (ε := n * Δ) (J := J) (k := k) hη
    one_ne_zero hΔ
    (fun _ l hl ↦ by
      have h0 : 0 < l ^ 2 := by positivity
      have h1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast h0
      have h2 : g2 / 2 * 1 ≤ g2 / 2 * (l : ℝ) ^ 2 := by gcongr
      have h3 : Δ ≤ g2 / 2 * (l : ℝ) ^ 2 := by linarith
      simpa using h3)
    (fun _ l ↦ by simp) hΔm (by positivity) (by gcongr; exact_mod_cast hn3)
    (fun p ↦ by
      rw [hs p, mul_comm]
      have h1 : (n : ℝ) ≤ ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) := by exact_mod_cast hflow p
      gcongr) hk3
    (by simpa using hk) hJ0 (by simpa using hJE) hJV hJΔ hkJ
    (by simpa [Function.Injective, Sum.forall, funext_iff] using hinj)
  have h1 : secondOrderEnergyOf 1 Λ plaq β (fun _ (l : ℤ) ↦ g2 / 2 * (l : ℝ) ^ 2) m t =
      secondOrderEnergy Λ plaq β m t g2 := by
    rw [secondOrderEnergyOf, secondOrderEnergy]
    simp only [hs]
    congr 1
    · simp
    · congr 1
      · simp
      · refine sum_congr rfl fun p _ ↦ ?_
        have h2 : (0 : ℝ) < ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) :=
          hn'.trans_le (by exact_mod_cast hflow p)
        field_simp
        ring
  rwa [h1] at key

/-- **The vacuum energy of lattice QED with staggered fermions at strong coupling and large mass,
uniformly in the volume**, for the untruncated `U(1)` theory on any finite lattice, with
`g2 = g²`. Let `Δ ≤ g² / 2` and `Δ ≤ |m_v|`, let every loop have flux on at most `k` links, `k ≥ 3`,
and `n ≤ Σ_e l_p(e)²`, where `1 ≤ n ≤ 3`, and let the couplings at every link and every vertex have
strength at most `J`. If `8 J ≤ Δ` and `4 k J ≤ n Δ`, the ground state energy is the second-order
one up to `8 (k J / (n Δ))² (Σ_e |t_e| + 2 Σ_p |β_p|)`. -/
theorem abs_lowestEnergy_u1Fermionic_sub_le [LinearOrder V] :
    |lowestEnergy (hilbertFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq
        β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t) - secondOrderEnergy Λ plaq β m t g2| ≤
      8 * (k * J / (n * Δ)) ^ 2 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) := by
  rw [hilbertFermionicHamiltonian,
    fermionHops_eq_flipHops (integerPairing c) 1 (integerPairing_one c) Λ s hloop]
  exact abs_lowestEnergy_u1_flipTerms_sub_le c Λ s plaq β m t hloop hΔ hΔg hΔm hn hn3 hflow hk3 hk
    hJ0 hJE hJV hJΔ hkJ hinj isFlipSign_fermionSign

/-- **The vacuum energy with hard-core bosons at strong coupling and large mass, uniformly in the
volume.** -/
theorem abs_lowestEnergy_u1_sub_le :
    |lowestEnergy (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq
        β (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t) - secondOrderEnergy Λ plaq β m t g2| ≤
      8 * (k * J / (n * Δ)) ^ 2 * (∑ e, ‖t e‖ + 2 * ∑ p, ‖β p‖) := by
  rw [hilbertHamiltonian,
    hardCoreHops_eq_flipHops (integerPairing c) 1 (integerPairing_one c) Λ s hloop]
  exact abs_lowestEnergy_u1_flipTerms_sub_le c Λ s plaq β m t hloop hΔ hΔg hΔm hn hn3 hflow hk3 hk
    hJ0 hJE hJV hJΔ hkJ hinj isFlipSign_one

end Integer

/-! ### The periodic square lattice with staggered masses -/

section Torus

variable {L : ℕ} [NeZero L]

/-- At most four links of the periodic square lattice meet at a vertex. -/
theorem card_links_squareTorus_le (v : ZMod L × ZMod L) :
    #{e | (squareTorus L).src e = v ∨ (squareTorus L).dst e = v} ≤ 4 := by
  classical
  refine (card_le_card (t := {torusRight v, torusUp v, torusLeft v, torusDown v})
    fun e he ↦ ?_).trans card_le_four
  simpa using (torusLinks_iff v e).mpr (mem_filter.mp he).2

variable {G : Type*} [Group G] (c : G →* ℂˣ) (s : ZMod L × ZMod L → ℤ) (β : ℂ)
  (m : ZMod L × ZMod L → ℝ) (t : (ZMod L × ZMod L) × Bool → ℂ) {g2 Δ M τ : ℝ}

/-- The second-order energy for staggered masses `± M` and hopping amplitudes of modulus `τ`. -/
theorem secondOrderEnergy_staggered (hL : 2 ≤ L) (hM : 0 < M) (hm : ∀ v, |m v| = M)
    (hstag : ∀ e, m ((squareTorus L).dst e) = -m ((squareTorus L).src e)) (ht : ∀ e, ‖t e‖ = τ) :
    secondOrderEnergy (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) m t g2 =
      -(L ^ 2 * (M / 2 + 2 * τ ^ 2 / (g2 / 2 + 2 * M) + ‖β‖ ^ 2 / g2)) := by
  have hcard : ((univ : Finset (ZMod L × ZMod L)).card : ℝ) = L ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h1 : ∑ v, m v = 0 := by
    have h2 : ∑ v : ZMod L × ZMod L, m (v + (1, 0)) = ∑ v, m v :=
      Fintype.sum_equiv (Equiv.addRight ((1, 0) : ZMod L × ZMod L)) _ _ fun _ ↦ rfl
    have h3 : ∀ v : ZMod L × ZMod L, m (v + (1, 0)) = -m v := fun v ↦ by
      have h4 := hstag (v, false)
      rw [← h4]
      congr 1
      exact Prod.ext rfl (add_zero _)
    rw [sum_congr rfl fun v _ ↦ h3 v, sum_neg_distrib] at h2
    linarith
  have h2 : ∑ v, min (m v) 0 = -(L ^ 2 * (M / 2)) := by
    have h3 : ∀ v, min (m v) 0 = m v / 2 - M / 2 := fun v ↦ by
      rw [min_def, ← hm v]
      split_ifs with h
      · rw [abs_of_nonpos h]
        ring
      · rw [abs_of_pos (not_le.mp h)]
        ring
    rw [sum_congr rfl fun v _ ↦ h3 v, sum_sub_distrib, ← sum_div, h1, sum_const, nsmul_eq_mul,
      hcard]
    ring
  have h3 : ∀ e, (if m ((squareTorus L).src e) * m ((squareTorus L).dst e) < 0 then
      ‖t e‖ ^ 2 / (g2 / 2 + (|m ((squareTorus L).src e)| + |m ((squareTorus L).dst e)|))
      else 0) = τ ^ 2 / (g2 / 2 + 2 * M) := fun e ↦ by
    have h4 : m ((squareTorus L).src e) ≠ 0 := fun h ↦ by
      have h5 := hm ((squareTorus L).src e)
      rw [h, abs_zero] at h5
      exact hM.ne h5
    rw [ite_eq_left, ht, hm, hm, two_mul]
    rw [hstag, mul_neg, neg_lt_zero]
    exact mul_self_pos.mpr h4
  have h4 : ∀ p : ZMod L × ZMod L, 4 * ‖β‖ ^ 2 /
      (g2 * ((∑ e, (squareTorusPlaquettes L p).2.flow e ^ 2 : ℤ) : ℝ)) = ‖β‖ ^ 2 / g2 := fun p ↦ by
    rw [sum_flow_sq_squarePlaquette hL p]
    push_cast
    rw [mul_comm g2, mul_div_mul_left _ _ four_ne_zero]
  rw [secondOrderEnergy, h2, sum_congr rfl fun e _ ↦ h3 e, sum_congr rfl fun p _ ↦ h4 p, sum_const,
    sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, card_univ, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, Fintype.card_bool]
  push_cast
  ring

variable (hL : 2 ≤ L) (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2) (hΔM : Δ ≤ M) (hm : ∀ v, |m v| = M)
  (hstag : ∀ e, m ((squareTorus L).dst e) = -m ((squareTorus L).src e)) (ht : ∀ e, ‖t e‖ = τ)
  (hw : 32 * (τ + ‖β‖) ≤ Δ)

include hL hΔ hΔg hΔM hm hstag ht hw

omit hΔg in
/-- The passage from the bound for all lattices to the energy per site on the periodic square
lattice. -/
private theorem abs_div_add_le_of_general {e₀ : ℝ}
    (h : ∀ {J : ℝ} {k n : ℕ}, 0 < n → n ≤ 3 →
      (∀ p, (n : ℤ) ≤ ∑ e, (squareTorusPlaquettes L p).2.flow e ^ 2) → 3 ≤ k →
      (∀ p, #{e | (squareTorusPlaquettes L p).2.flow e ≠ 0} ≤ k) → 0 ≤ J →
      (∀ e, ‖t e‖ + 2 * ∑ p with (squareTorusPlaquettes L p).2.flow e ≠ 0, ‖β‖ ≤ J) →
      (∀ v, ∑ e with (squareTorus L).src e = v ∨ (squareTorus L).dst e = v, ‖t e‖ ≤ J) →
      8 * J ≤ Δ → 4 * (k * J) ≤ n * Δ →
      |e₀ - secondOrderEnergy (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) m t g2| ≤
        8 * (k * J / (n * Δ)) ^ 2 * (∑ e, ‖t e‖ + 2 * ∑ _p : ZMod L × ZMod L, ‖β‖)) :
    |e₀ / L ^ 2 + (M / 2 + 2 * τ ^ 2 / (g2 / 2 + 2 * M) + ‖β‖ ^ 2 / g2)| ≤
      456 * (τ + ‖β‖) ^ 3 / Δ ^ 2 := by
  have hτ : 0 ≤ τ := by
    rw [← ht ((0, 0), false)]
    exact norm_nonneg _
  have hb := norm_nonneg β
  have hL2 : (0 : ℝ) < L ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    positivity
  have key := h (J := 4 * (τ + ‖β‖)) (k := 4) (n := 3) (by norm_num) le_rfl
    (fun p ↦ by
      rw [sum_flow_sq_squarePlaquette hL p]
      norm_num) (by norm_num) (card_flow_squarePlaquette_le hL) (by positivity)
    (fun e ↦ by
      rw [sum_const, nsmul_eq_mul, ht]
      have h1 : (#{v : ZMod L × ZMod L | (squarePlaquette v).flow e ≠ 0} : ℝ) ≤ 2 := by
        exact_mod_cast card_squarePlaquette_flow_le e
      have h2 := mul_le_mul_of_nonneg_right h1 hb
      change τ + 2 * ((#{v : ZMod L × ZMod L | (squarePlaquette v).flow e ≠ 0} : ℝ) * ‖β‖) ≤ _
      linarith)
    (fun v ↦ by
      rw [sum_congr rfl fun e _ ↦ ht e, sum_const, nsmul_eq_mul]
      have h1 : (#{e | (squareTorus L).src e = v ∨ (squareTorus L).dst e = v} : ℝ) ≤ 4 := by
        exact_mod_cast card_links_squareTorus_le v
      have h2 := mul_le_mul_of_nonneg_right h1 hτ
      linarith)
    (by linarith) (by push_cast; linarith)
  rw [secondOrderEnergy_staggered β m t hL (hΔ.trans_le hΔM) hm hstag ht, sub_neg_eq_add,
    sum_congr rfl fun e _ ↦ ht e, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ,
    card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool] at key
  set b := M / 2 + 2 * τ ^ 2 / (g2 / 2 + 2 * M) + ‖β‖ ^ 2 / g2
  have h1 : e₀ / L ^ 2 + b = (e₀ + L ^ 2 * b) / L ^ 2 := by
    field_simp
  rw [h1, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
  refine key.trans ?_
  push_cast
  have h2 : 8 * (4 * (4 * (τ + ‖β‖)) / (3 * Δ)) ^ 2 * (L * L * 2 * τ + 2 * (L * L * ‖β‖)) =
      4096 / 9 * ((τ + ‖β‖) ^ 3 / Δ ^ 2 * L ^ 2) := by
    field_simp
    ring
  rw [h2, mul_div_assoc, mul_assoc]
  gcongr
  norm_num

/-- **The vacuum energy per site of lattice QED with staggered fermions** on the periodic square
lattice, for masses `± M` that alternate along every link, hopping amplitudes of modulus `τ` and a
uniform magnetic coupling `β`, uniformly in the size of the lattice. Such masses exist for even
`L`. With `g2 = g²`, `Δ ≤ g² / 2`, `Δ ≤ M` and `32 (τ + |β|) ≤ Δ` it is
`-M / 2 - 2 τ² / (g² / 2 + 2 M) - |β|² / g²` up to `456 (τ + |β|)³ / Δ²`. -/
theorem abs_lowestEnergy_staggeredFermions_sub_le [LinearOrder (ZMod L × ZMod L)] :
    |lowestEnergy (hilbertFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c)
        (squareTorus L) s (squareTorusPlaquettes L) (fun _ ↦ β)
        (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t) / L ^ 2 +
        (M / 2 + 2 * τ ^ 2 / (g2 / 2 + 2 * M) + ‖β‖ ^ 2 / g2)| ≤
      456 * (τ + ‖β‖) ^ 3 / Δ ^ 2 :=
  abs_div_add_le_of_general β m t hL hΔ hΔM hm hstag ht hw
    fun hn hn3 hflow hk3 hk hJ0 hJE hJV hJΔ hkJ ↦
      abs_lowestEnergy_u1Fermionic_sub_le c (squareTorus L) s (squareTorusPlaquettes L)
        (fun _ ↦ β) m t (haveI : Fact (1 < L) := ⟨hL⟩; torus_src_ne_dst) hΔ hΔg
        (fun v ↦ (hm v).symm ▸ hΔM) hn hn3 hflow hk3 hk hJ0 hJE hJV hJΔ hkJ
        (injective_flow_squareTorusPlaquettes hL)

/-- **The vacuum energy per site with hard-core bosons** on the periodic square lattice with
staggered masses, uniformly in the size of the lattice. -/
theorem abs_lowestEnergy_staggeredBosons_sub_le :
    |lowestEnergy (hilbertHamiltonian (integerPairing c) 1 (integerPairing_one c)
        (squareTorus L) s (squareTorusPlaquettes L) (fun _ ↦ β)
        (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) m t) / L ^ 2 +
        (M / 2 + 2 * τ ^ 2 / (g2 / 2 + 2 * M) + ‖β‖ ^ 2 / g2)| ≤
      456 * (τ + ‖β‖) ^ 3 / Δ ^ 2 :=
  abs_div_add_le_of_general β m t hL hΔ hΔM hm hstag ht hw
    fun hn hn3 hflow hk3 hk hJ0 hJE hJV hJΔ hkJ ↦
      abs_lowestEnergy_u1_sub_le c (squareTorus L) s (squareTorusPlaquettes L)
        (fun _ ↦ β) m t (haveI : Fact (1 < L) := ⟨hL⟩; torus_src_ne_dst) hΔ hΔg
        (fun v ↦ (hm v).symm ▸ hΔM) hn hn3 hflow hk3 hk hJ0 hJE hJV hJΔ hkJ
        (injective_flow_squareTorusPlaquettes hL)

end Torus

end FluxMatter

end LGT

end
