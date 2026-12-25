/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCoupling
import LGTLean.Net.SchriefferWolff.VacuumConfigurations

/-!
# The vacuum energy of compact QED at strong coupling, uniformly in the volume

The pure `U(1)` Kogut–Susskind Hamiltonian on an arbitrary finite lattice, without truncation of
the integer fluxes,

`H = (g² / 2) Σ_e E_e² + Σ_p (β_p W_p + h.c.)`,

has the strong-coupling vacuum energy with an error proportional to the number of plaquettes, under
a condition on the coupling at every link. Let `n_p = Σ_e l_p(e)²` for the flux `l_p` of the loop
`p`, the number of its links if it follows none twice. If every loop has flux on at most `k` links,
`n ≤ n_p`, and `2 Σ_{p ∋ e} |β_p| ≤ J` for every link `e`, then for `16 J ≤ g²` and `8 k J ≤ n g²`

`|E₀ + Σ_p 4 |β_p|² / (g² n_p)| ≤ 64 (k J / (n g²))² Σ_p |β_p|`

(`LGT.PureFlux.abs_lowestEnergy_u1_sub_le`). On the periodic
square lattice of side `L ≥ 2` with a uniform coupling `β` and `64 |β| ≤ g²`,

`|E₀ + L² |β|² / g²| ≤ 1024 L² |β|³ / g⁴`

(`LGT.PureFlux.abs_lowestEnergy_squareTorus_sub_le`), and for the Kogut–Susskind coupling
`β = -1 / (2 g²)` the energy per plaquette is `-1 / (4 g⁶)` up to `128 / g¹⁰` if `g⁴ ≥ 32`, for
every `L` (`LGT.PureFlux.abs_lowestEnergy_kogutSusskind_sub_le`). The statements of
`LGTLean.Models.PureFlux.StrongCoupling` have a condition on the total coupling, which excludes
large lattices, and give in addition the ground state and the gap. No bound on the gap uniform in
the volume is proved here.

The general statement `LGT.PureFlux.abs_lowestEnergy_hilbertHamiltonian_sub_le` is for any abelian
group of fluxes, so that it includes `ℤ_N`, and for any even electric energies with a gap.

*Source.* The strong-coupling expansion about the electric energy: Kogut and Susskind, Phys. Rev. D
11 (1975) 395; the strong-coupling vacuum in the notation used here: Zohar, Cirac and Reznik,
arXiv:1503.02312v2, lines 1077–1104. The method: Bravyi, DiVincenzo and Loss, arXiv:1105.0675,
`thm:local`, line 1938. The constants are not in the sources.
-/

open scoped lp
open ManyBody Finset

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

section General

variable {F : Type*} [AddCommGroup F] {E : Type*} [DecidableEq E]

/-! ### Operators that change the fluxes outside a region -/

theorem commute_raise {X : Type*} [AddCommGroup X] (w w' : X) :
    Commute (raise (𝕜 := ℂ) w) (raise w') :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [mul_apply_eq_comp, raise_single, add_right_comm]

/-- The operators that shift the fluxes outside the region `Z`. -/
def outsideShifts (F : Type*) [AddCommGroup F] {E : Type*} (Z : Finset E) :
    Set (Module.End ℂ ((E → F) →₀ ℂ)) :=
  {A | ∃ w : E → F, (∀ e ∈ Z, w e = 0) ∧ raise w = A}

omit [DecidableEq E] in
/-- **The shifts of the fluxes outside a region** create from the state without flux all states
without flux in the region. -/
theorem isOutside_outsideShifts :
    IsOutside (fluxBasis F E) (fun e l ↦ l e ≠ 0) 0 (outsideShifts F) where
  bounded := by
    rintro Z _ ⟨w, -, rfl⟩
    exact ⟨1, zero_le_one, (isAdjointPair_raise w).isL2Bounded zero_le_one (by simp)⟩
  anti := by
    rintro Z Z' hZ _ ⟨w, hw, rfl⟩
    exact ⟨w, fun e he ↦ hw e (hZ he), rfl⟩
  exc_iff := by
    rintro Z _ ⟨w, hw, rfl⟩ e he l j hj
    rw [Finsupp.coe_basisSingleOne, raise_single] at hj
    have h1 : j = l + w := by
      by_contra h
      exact hj (Finsupp.single_eq_of_ne h)
    rw [h1, Pi.add_apply, hw e he, add_zero]
  mem_span Z l hl := by
    refine Submodule.subset_span ⟨raise l, Submonoid.subset_closure ⟨l, fun e he ↦ ?_, rfl⟩, ?_⟩
    · exact not_not.mp (hl e he)
    · simp

/-! ### The vacuum energy -/

/-- The coefficients of a loop and its adjoint on a state of definite flux. -/
theorem repr_loopTerm_ne_zero {V : Type*} {u : F} {Λ : Lattice V E} {P : Type*}
    {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {p : P} {l j : E → F}
    (h : (fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E l)) j ≠ 0) :
    j = l + (fun e ↦ (plaq p).2.flow e • u) ∨ j = l - fun e ↦ (plaq p).2.flow e • u := by
  rcases ((isAdjointPair_raise _).smul (β p)).of_repr_add_ne_zero h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl rfl
  · exact .inr rfl

theorem loopTerm_vacuum {V : Type*} (u : F) (Λ : Lattice V E) {P : Type*}
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (p : P) :
    loopTerm u Λ plaq β p (fluxBasis F E 0) =
      Finsupp.single (fun e ↦ (plaq p).2.flow e • u) (β p) +
        Finsupp.single (-fun e ↦ (plaq p).2.flow e • u) (star (β p)) := by
  simp only [loopTerm, LinearMap.add_apply, LinearMap.smul_apply, Finsupp.coe_basisSingleOne,
    raise_single, lower_single, zero_add, zero_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

variable [Fintype E] {V : Type*} [Finite V] (u : F) (Λ : Lattice V E) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ)

omit [DecidableEq E] in
/-- The state without flux is the vacuum of electric energies with a gap `Δ` on every link. -/
theorem isVacuumConfig_electric {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hf : ∀ e l, l ≠ 0 → f e 0 + Δ ≤ f e l) :
    IsVacuumConfig (fun l : E → F ↦ ∑ e, f e (l e)) (fun e l ↦ l e ≠ 0) 0 Δ where
  add_le l s hs := by
    classical
    have h1 : ∀ e, f e 0 + (if e ∈ s then Δ else 0) ≤ f e (l e) := fun e ↦ by
      split_ifs with he
      · exact hf e _ (hs e he)
      · by_cases h2 : l e = 0
        · rw [h2, add_zero]
        · linarith [hf e _ h2]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun e _ ↦ h1 e)
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm Δ]
    rfl
  vacuum e := by simp
  unique l h := funext fun e ↦ not_not.mp (h e)

/-- **The vacuum energy at strong coupling with an error proportional to the volume**, for any
abelian group of fluxes, a finite lattice and even electric energies `f_e` with
`f_e(l) ≥ f_e(0) + Δ` for `l ≠ 0`. The loop `p` creates from the vacuum the energy
`e_p = Σ_e (f_e(l_p(e) u) - f_e(0)) ≥ ε`, and has flux on at most `k` links. If
`2 Σ_{p ∋ e} |β_p| ≤ J` for every link `e`, `8 J ≤ Δ` and `4 k J ≤ ε`, and the fluxes of the loops
and their opposites are distinct and nonzero, then the lowest energy is
`Σ_e f_e(0) - Σ_p 2 |β_p|² / e_p` up to `8 (k J / ε)² Σ_p 2 |β_p|`. -/
theorem abs_lowestEnergy_hilbertHamiltonian_sub_le [DecidableEq F] {Δ ε J : ℝ} {k : ℕ} (hΔ : 0 < Δ)
    (hf : ∀ e l, l ≠ 0 → f e 0 + Δ ≤ f e l) (hfn : ∀ e l, f e (-l) = f e l) (hε : 0 < ε)
    (he : ∀ p, ε ≤ ∑ e, (f e ((plaq p).2.flow e • u) - f e 0))
    (hk : ∀ p, #{e | (plaq p).2.flow e • u ≠ 0} ≤ k) (hJ0 : 0 ≤ J)
    (hJ : ∀ e, 2 * ∑ p with (plaq p).2.flow e • u ≠ 0, ‖β p‖ ≤ J)
    (hJΔ : 8 * J ≤ Δ) (hεJ : 4 * (k * J) ≤ ε)
    (hinj : Function.Injective (Sum.elim (fun p e ↦ (plaq p).2.flow e • u)
      fun p ↦ -fun e ↦ (plaq p).2.flow e • u : P ⊕ P → E → F)) :
    |lowestEnergy (hilbertHamiltonian u Λ plaq β f) -
        (∑ e, f e 0 - ∑ p, 2 * ‖β p‖ ^ 2 / ∑ e, (f e ((plaq p).2.flow e • u) - f e 0))| ≤
      8 * (k * J / ε) ^ 2 * ∑ p, 2 * ‖β p‖ := by
  have := Fintype.ofFinite V
  have := Classical.decEq V
  set w : P → E → F := fun p e ↦ (plaq p).2.flow e • u with hw
  have hD := isDiagonalAddTerms (G := Unit) (c := 1) 1 u rfl Λ plaq β f
  have hw0 : ∀ p, w p ≠ 0 := fun p h ↦ by
    have h1 : (Sum.inl p : P ⊕ P) = Sum.inr p := hinj (by
      change w p = -w p
      rw [h, neg_zero])
    exact absurd h1 (by simp)
  have hww : ∀ p, w p ≠ -w p := fun p h ↦ by
    have h1 : (Sum.inl p : P ⊕ P) = Sum.inr p := hinj h
    exact absurd h1 (by simp)
  have hloc : ∀ p, ∀ A ∈ outsideShifts F (univ.filter fun e ↦ w p e ≠ 0),
      Commute A (loopTerm u Λ plaq β p) := by
    rintro p _ ⟨w', -, rfl⟩
    rw [loopTerm, ← raise_neg]
    exact ((commute_raise _ _).smul_right _).add_right ((commute_raise _ _).smul_right _)
  have hVV : ∀ p p', Commute (loopTerm u Λ plaq β p) (loopTerm u Λ plaq β p') := fun p p' ↦ by
    simp only [loopTerm, ← raise_neg]
    exact (((commute_raise _ _).smul_right _).add_right
      ((commute_raise _ _).smul_right _)).smul_left _ |>.add_left
        ((((commute_raise _ _).smul_right _).add_right
          ((commute_raise _ _).smul_right _)).smul_left _)
  have hmem : ∀ {p e}, e ∉ univ.filter (fun e ↦ w p e ≠ 0) → w p e = 0 := fun h ↦ by
    simpa using h
  have hexc : ∀ p, ∀ e ∉ univ.filter (fun e ↦ w p e ≠ 0), ∀ l j : E → F,
      (fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E l)) j ≠ 0 →
        (j e ≠ 0 ↔ l e ≠ 0) := fun p e he l j hj ↦ by
    have h0 : (plaq p).2.flow e • u = 0 := hmem he
    rcases repr_loopTerm_ne_zero hj with rfl | rfl
    · simp only [Pi.add_apply, h0, add_zero]
    · simp only [Pi.sub_apply, h0, sub_zero]
  have hE : ∀ p, ∀ l j : E → F, (∀ e ∈ univ.filter (fun e ↦ w p e ≠ 0), ¬l e ≠ 0) →
      (fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E l)) j ≠ 0 →
      (∃ e ∈ univ.filter (fun e ↦ w p e ≠ 0), j e ≠ 0) →
        ∑ e, f e (j e) = ∑ e, f e (l e) + ∑ e, (f e (w p e) - f e 0) := fun p l j hl hj _ ↦ by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : w p e = 0
    · have h0 : (plaq p).2.flow e • u = 0 := h1
      rw [h1, sub_self, add_zero]
      rcases repr_loopTerm_ne_zero hj with rfl | rfl
      · rw [Pi.add_apply, h0, add_zero]
      · rw [Pi.sub_apply, h0, sub_zero]
    · have h2 : l e = 0 := not_not.mp (hl e (mem_filter.mpr ⟨mem_univ e, h1⟩))
      rcases repr_loopTerm_ne_zero hj with rfl | rfl
      · rw [Pi.add_apply, h2, zero_add, add_sub_cancel]
      · rw [Pi.sub_apply, h2, zero_sub, add_sub_cancel, hfn]
  have hrepr : ∀ p (l : E → F), (fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E 0)) l =
      (if l = w p then β p else 0) + if l = -w p then star (β p) else 0 := fun p l ↦ by
    rw [loopTerm_vacuum]
    simp only [eq_comm (a := l)]
    rw [← Finsupp.single_apply, ← Finsupp.single_apply]
    rfl
  have hzero : ∀ p, (fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E 0)) 0 = 0 :=
    fun p ↦ by
      rw [hrepr, ite_eq_right (hw0 p).symm, ite_eq_right (neg_ne_zero.mpr (hw0 p)).symm, add_zero]
  have hsupp : ∀ p, ((fluxBasis F E).repr (loopTerm u Λ plaq β p (fluxBasis F E 0))).support ⊆
      {w p, -w p} := fun p l hl ↦ by
    rw [Finsupp.mem_support_iff, hrepr] at hl
    rw [mem_insert, mem_singleton]
    by_contra h
    push Not at h
    exact hl (by rw [ite_eq_right h.1, ite_eq_right h.2, add_zero])
  have horth : ∀ p p', p ≠ p' → basisInner (fluxBasis F E)
      (loopTerm u Λ plaq β p (fluxBasis F E 0)) (loopTerm u Λ plaq β p' (fluxBasis F E 0)) = 0 :=
    fun p p' h ↦ by
      have h1 : w p ≠ w p' := fun h1 ↦ h (Sum.inl_injective (hinj h1))
      have h2 : w p ≠ -w p' := fun h2 ↦ by
        have h3 : (Sum.inl p : P ⊕ P) = Sum.inr p' := hinj h2
        exact absurd h3 (by simp)
      rw [basisInner_eq_sum _ (hsupp p), sum_pair (hww p), hrepr p' (w p), hrepr p' (-w p),
        ite_eq_right h1, ite_eq_right h2, ite_eq_right fun h3 ↦ h2 (neg_eq_iff_eq_neg.mp h3),
        ite_eq_right fun h3 ↦ h1 (neg_injective h3)]
      simp
  have hnorm : ∀ p, ‖toL2 (fluxBasis F E) (loopTerm u Λ plaq β p (fluxBasis F E 0))‖ ^ 2 =
      2 * ‖β p‖ ^ 2 := fun p ↦ by
    rw [norm_toL2_sq _ _ (hsupp p), sum_pair (hww p), hrepr, hrepr, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_right (hww p), ite_eq_right (hww p).symm, add_zero, zero_add,
      norm_star, two_mul]
  have key := hD.abs_lowestEnergy_sub_le (supp := fun p ↦ univ.filter fun e ↦ w p e ≠ 0)
    (e := fun p ↦ ∑ e, (f e (w p e) - f e 0)) (ε := ε) (J := J) (k := k)
    (isVacuumConfig_electric f hΔ.le hf) isOutside_outsideShifts hΔ hloc hexc
    (fun p p' _ ↦ hVV p p') hε he hE hk hJ0
    (fun e ↦ by
      rw [← mul_sum]
      refine le_trans (le_of_eq ?_) (hJ e)
      congr 2
      ext p
      simp [hw]) hJΔ hεJ hzero horth
  simp only [hnorm] at key
  exact key

end General

/-! ### Integer fluxes -/

section Integer

variable {V E : Type*} [Finite V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) {P : Type*}
  [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) {g2 J : ℝ} {k n : ℕ}

/-- **The vacuum energy of compact QED at strong coupling, uniformly in the volume**, for the
untruncated `U(1)` theory on any finite lattice, with `g2 = g²`. Let every loop have flux on at most
`k` links and `n ≤ Σ_e l_p(e)²`, let `2 Σ_{p ∋ e} |β_p| ≤ J` for every link, and let the fluxes of
the loops and their opposites be distinct. If `16 J ≤ g²` and `8 k J ≤ n g²`, the ground state
energy is `-Σ_p 4 |β_p|² / (g² Σ_e l_p(e)²)` up to `64 (k J / (n g²))² Σ_p |β_p|`. -/
theorem abs_lowestEnergy_u1_sub_le (hg : 0 < g2) (hn : 0 < n)
    (hflow : ∀ p, (n : ℤ) ≤ ∑ e, (plaq p).2.flow e ^ 2)
    (hk : ∀ p, #{e | (plaq p).2.flow e ≠ 0} ≤ k) (hJ0 : 0 ≤ J)
    (hJ : ∀ e, 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ J)
    (hJg : 16 * J ≤ g2) (hkJ : 8 * (k * J) ≤ n * g2)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ)) :
    |lowestEnergy (u1Hamiltonian Λ plaq β g2) +
        ∑ p, 4 * ‖β p‖ ^ 2 / (g2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ))| ≤
      64 * (k * J / (n * g2)) ^ 2 * ∑ p, ‖β p‖ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : ∀ p, ∑ e, (g2 / 2 * (((plaq p).2.flow e • (1 : ℤ) : ℤ) : ℝ) ^ 2 -
      g2 / 2 * ((0 : ℤ) : ℝ) ^ 2) = g2 / 2 * ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) := fun p ↦ by
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    simp
  have key := abs_lowestEnergy_hilbertHamiltonian_sub_le (1 : ℤ) Λ plaq β
    (fun _ l ↦ g2 / 2 * (l : ℝ) ^ 2) (Δ := g2 / 2) (ε := n * g2 / 2) (J := J) (k := k)
    (half_pos hg)
    (fun _ l hl ↦ by
      have h0 : 0 < l ^ 2 := by positivity
      have h1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast h0
      have h2 : g2 / 2 * 1 ≤ g2 / 2 * (l : ℝ) ^ 2 := by gcongr
      simpa using h2)
    (fun _ l ↦ by simp) (by positivity)
    (fun p ↦ by
      rw [hs p]
      have h1 : (n : ℝ) ≤ ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) := by exact_mod_cast hflow p
      nlinarith)
    (by simpa using hk) hJ0 (by simpa using hJ) (by linarith) (by linarith)
    (by simpa [Function.Injective, Sum.forall, funext_iff] using hinj)
  simp only [hs] at key
  have h2 : 8 * (k * J / (n * g2 / 2)) ^ 2 * ∑ p, 2 * ‖β p‖ =
      64 * (k * J / (n * g2)) ^ 2 * ∑ p, ‖β p‖ := by
    rw [← mul_sum]
    field_simp
    ring
  rw [h2] at key
  convert key using 2
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sum_const_zero, zero_sub, sub_neg_eq_add]
    congr 1
    refine sum_congr rfl fun p _ ↦ ?_
    have h1 : (0 : ℝ) < ((∑ e, (plaq p).2.flow e ^ 2 : ℤ) : ℝ) :=
      hn'.trans_le (by exact_mod_cast hflow p)
    field_simp
    ring

end Integer

/-! ### The periodic square lattice -/

section Torus

variable {L : ℕ} [NeZero L] {g2 : ℝ}

/-- A plaquette of the periodic square lattice has flux on at most four links. -/
theorem card_flow_squarePlaquette_le (hL : 2 ≤ L) (v : ZMod L × ZMod L) :
    #{e | (squarePlaquette v).flow e ≠ 0} ≤ 4 := by
  refine (card_le_card fun e he ↦ ?_).trans
    ((card_links_squarePlaquette hL v).trans (length_squarePlaquette v)).le
  by_contra h1
  exact (mem_filter.mp he).2 (Lattice.Path.flow_eq_zero_of_notMem_links _ h1)

/-- At most two plaquettes have flux on a link of the periodic square lattice. -/
theorem card_squarePlaquette_flow_le (e : (ZMod L × ZMod L) × Bool) :
    #{v : ZMod L × ZMod L | (squarePlaquette v).flow e ≠ 0} ≤ 2 := by
  refine (card_le_card fun v hv ↦ mem_filter.mpr ⟨mem_univ v, ?_⟩).trans
    (card_filter_mem_links_squarePlaquette_le e)
  by_contra h1
  exact (mem_filter.mp hv).2 (Lattice.Path.flow_eq_zero_of_notMem_links _ h1)

/-- **The vacuum energy of compact QED on the periodic square lattice, uniformly in its size**: for
`L ≥ 2`, a uniform coupling `β` and `64 |β| ≤ g²` the ground state energy is `-L² |β|² / g²` up to
`1024 L² |β|³ / g⁴`. -/
theorem abs_lowestEnergy_squareTorus_sub_le (hL : 2 ≤ L) (hg : 0 < g2) {β : ℂ}
    (hβ : 64 * ‖β‖ ≤ g2) :
    |lowestEnergy (u1Hamiltonian (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β) g2) +
        L ^ 2 * (‖β‖ ^ 2 / g2)| ≤ L ^ 2 * (1024 * ‖β‖ ^ 3 / g2 ^ 2) := by
  have hcard : ((univ : Finset (ZMod L × ZMod L)).card : ℝ) = L ^ 2 := by
    rw [card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hflow := sum_flow_sq_squarePlaquette hL
  have key := abs_lowestEnergy_u1_sub_le (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ β)
    (J := 4 * ‖β‖) (k := 4) (n := 4) hg (by norm_num) (fun v ↦ (hflow v).ge)
    (card_flow_squarePlaquette_le hL)
    (by positivity)
    (fun e ↦ by
      rw [sum_const, nsmul_eq_mul]
      have h1 : (#{v : ZMod L × ZMod L | (squarePlaquette v).flow e ≠ 0} : ℝ) ≤ 2 := by
        exact_mod_cast card_squarePlaquette_flow_le e
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg β)
      change 2 * ((#{v : ZMod L × ZMod L | (squarePlaquette v).flow e ≠ 0} : ℝ) * ‖β‖) ≤ _
      linarith)
    (by linarith) (by push_cast; linarith) (injective_flow_squareTorusPlaquettes hL)
  have h7 : ∀ v : ZMod L × ZMod L, 4 * ‖β‖ ^ 2 /
      (g2 * ((∑ e, (squareTorusPlaquettes L v).2.flow e ^ 2 : ℤ) : ℝ)) = ‖β‖ ^ 2 / g2 := by
    intro v
    rw [hflow v]
    push_cast
    field_simp
  simp only [h7] at key
  rw [sum_const, nsmul_eq_mul, hcard, sum_const, nsmul_eq_mul, hcard] at key
  refine key.trans_eq ?_
  push_cast
  field_simp
  ring

/-- **The strong-coupling vacuum energy of the Kogut–Susskind Hamiltonian**
`(g² / 2) Σ_e E_e² - (1 / (2 g²)) Σ_p (W_p + W_p*)` on the periodic square lattice of any side
`L ≥ 2`: for `g⁴ ≥ 32` it is `-1 / (4 g⁶)` per plaquette up to `128 / g¹⁰`. Here `g2 = g²`. -/
theorem abs_lowestEnergy_kogutSusskind_sub_le (hL : 2 ≤ L) (hg : 0 < g2) (hg4 : 32 ≤ g2 ^ 2) :
    |lowestEnergy (u1Hamiltonian (squareTorus L) (squareTorusPlaquettes L)
        (fun _ ↦ ((-1 / (2 * g2) : ℝ) : ℂ)) g2) / L ^ 2 + 1 / (4 * g2 ^ 3)| ≤ 128 / g2 ^ 5 := by
  have hn : ‖((-1 / (2 * g2) : ℝ) : ℂ)‖ = 1 / (2 * g2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (by positivity)]
  have hL2 : (0 : ℝ) < L ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
    positivity
  have key := abs_lowestEnergy_squareTorus_sub_le hL hg (β := ((-1 / (2 * g2) : ℝ) : ℂ)) (by
    rw [hn, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith)
  rw [hn] at key
  set e := lowestEnergy (u1Hamiltonian (squareTorus L) (squareTorusPlaquettes L)
        (fun _ ↦ ((-1 / (2 * g2) : ℝ) : ℂ)) g2)
  have h1 : e / L ^ 2 + 1 / (4 * g2 ^ 3) = (e + L ^ 2 * ((1 / (2 * g2)) ^ 2 / g2)) / L ^ 2 := by
    field_simp
    ring
  rw [h1, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
  refine key.trans_eq ?_
  field_simp
  ring

end Torus

end PureFlux

end LGT

end
