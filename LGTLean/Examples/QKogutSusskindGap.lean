/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QKogutSusskindLimit

/-!
# Nondegenerate ground states of the `SU(2)` Kogut–Susskind model at strong coupling

`SpinNetworkLattice.exists_groundState_limit` proves that the ground states of the `SU(2)_k` models
of arXiv:2304.02527 converge as `k → ∞` if the two lowest min–max values `μ₀`, `μ₁` of the `SU(2)`
Hamiltonian differ. This holds at strong coupling, on a finite trivalent lattice, if

`g⁴ > (8/3) ∑_□ 3^{n(□)}`,

`n(□)` the number of links of the plaquette `□` after the splitting of the vertices, six for the
square lattice. The threshold is not sharp and grows with the number of plaquettes.

*Proof.* The labelling `0` has energy at most zero, so `μ₀ ≤ 0` (`minMaxValue_zero_nonpos`). Every
two-dimensional space contains a vector without a component along `0`. All other admissible
labellings have an electric energy of at least `3 g² / (8 a)`, and the magnetic terms are bounded by
`(1/(a g²)) ∑_□ 3^{n(□)}`, so `μ₁` is at least the difference (`le_minMaxValue_one`).

* `minMaxValue_zero_lt_one`: `μ₀ < μ₁`;
* `exists_groundState_limit_strongCoupling`: the ground states converge, without an assumption on
  the spectrum.
-/

open Finset Filter Topology TauCeti.SU2
open scoped InnerProductSpace

namespace LGT.QDeformed.SpinNetworkLattice

open Compression

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] (Λ : SpinNetworkLattice V E P)

omit [Fintype E] [DecidableEq E] [Fintype P] in
/-- The labelling with zero flux is admissible. -/
theorem zero_mem_admissible : (0 : E → ℕ) ∈ Λ.admissible := fun _ ↦ isTriad_iff.mpr (by simp)

omit [Fintype E] [DecidableEq E] [Fintype P] in
/-- The labelling with spin `1` on every link is admissible. -/
theorem two_mem_admissible : (fun _ ↦ 2 : E → ℕ) ∈ Λ.admissible :=
  fun _ ↦ show IsTriad 2 2 2 from isTriad_iff.mpr (by decide)

omit [Fintype E] [DecidableEq E] [Fintype P] in
/-- **The electric energy of a labelling other than zero** is at least `3 g² / (8 a)`, that of one
link with spin `1/2`. -/
theorem le_electricEnergy_of_ne_zero {g a : ℝ} (ha : 0 < a) {j : E → ℕ} (hj : j ∈ Λ.admissible)
    (h0 : j ≠ 0) : 3 * g ^ 2 / (8 * a) ≤ Λ.electricEnergy g a j := by
  obtain ⟨e, he, hje⟩ : ∃ e ∈ Λ.electric, 1 ≤ j e := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp h0
    have he' : 1 ≤ j e := Nat.one_le_iff_ne_zero.mpr he
    by_cases hel : e ∈ Λ.electric
    · exact ⟨e, hel, he'⟩
    · obtain ⟨e₁, h1, e₂, h2, hle⟩ := Λ.exists_le_add hj hel
      rcases (show 1 ≤ j e₁ ∨ 1 ≤ j e₂ by omega) with h | h
      · exact ⟨e₁, h1, h⟩
      · exact ⟨e₂, h2, h⟩
  have h1 : (1 : ℝ) ≤ j e := by exact_mod_cast hje
  have h2 : (3 / 4 : ℝ) ≤ ∑ e ∈ Λ.electric, ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1) := by
    refine le_trans ?_ (single_le_sum (f := fun e ↦ ((j e : ℝ) / 2) * ((j e : ℝ) / 2 + 1))
      (fun _ _ ↦ by positivity) he)
    nlinarith
  calc 3 * g ^ 2 / (8 * a) = g ^ 2 / (2 * a) * (3 / 4) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

omit [Fintype P] in
/-- The plaquette operators have nonnegative expectation in the state with zero flux; it is zero
unless a plaquette has no links. -/
theorem plaquetteAmp_zero_nonneg (p : P) : 0 ≤ Λ.plaquetteAmp p 0 0 := by
  rw [plaquetteAmp]
  split_ifs
  · exact prod_nonneg fun i _ ↦ (suF_half_eq_zero (by simp)).ge
  · exact le_rfl

/-- The quadratic form of the Hamiltonian is bounded below. -/
theorem bddBelow_minMaxBounds {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) (B : Set (E → ℕ)) (n : ℕ) :
    BddBelow (minMaxBounds (Λ.hamiltonian g a) (B ∩ Λ.admissible) n) :=
  ⟨_, fun _ he ↦ (Λ.isConfiningLimit hg ha B).neg_le_of_mem_limit he⟩

/-- **The lowest min–max value is at most zero**, the energy of the state without flux. -/
theorem minMaxValue_zero_nonpos {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) {B : Set (E → ℕ)}
    (h0 : (0 : E → ℕ) ∈ B) :
    minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 0 ≤ 0 := by
  refine csInf_le (Λ.bddBelow_minMaxBounds hg ha B 0) ⟨{0}, ⊤, ?_, ?_, fun x _ ↦ ?_⟩
  · rw [coe_singleton, Set.singleton_subset_iff]
    exact ⟨h0, Λ.zero_mem_admissible⟩
  · rw [finrank_top, finrank_euclideanSpace, Fintype.card_coe, card_singleton]
  · have h1 : Λ.hamiltonian g a (Finsupp.single 0 1) 0 =
        ((-(1 / (2 * a * g ^ 2)) * ∑ p, 2 * Λ.plaquetteAmp p 0 0 : ℝ) : ℂ) := by
      have hel : Λ.electricEnergy g a 0 = 0 := by simp [electricEnergy]
      simp only [hamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, diagEnd_single, hel,
        Λ.addAdjoint_single _ fun _ _ ↦ Λ.plaquetteAmp_eq_zero, smul_eq_mul]
      simp [two_mul]
    rw [inner_compress_eq_sum]
    have huniq (c : ({0} : Finset (E → ℕ))) : (c : E → ℕ) = 0 := mem_singleton.mp c.2
    simp only [huniq, h1]
    rw [zero_mul, map_sum]
    refine sum_nonpos fun c _ ↦ ?_
    rw [map_sum]
    refine sum_nonpos fun c' _ ↦ ?_
    have hcc : c' = c := Subtype.ext ((huniq c').trans (huniq c).symm)
    rw [hcc, mul_assoc, RCLike.star_def, RCLike.mul_conj, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
    · have h2 : 0 ≤ 1 / (2 * a * g ^ 2) := by positivity
      have h3 : 0 ≤ ∑ p, 2 * Λ.plaquetteAmp p 0 0 :=
        sum_nonneg fun p _ ↦ mul_nonneg zero_le_two (Λ.plaquetteAmp_zero_nonneg p)
      nlinarith [mul_nonneg h2 h3]
    · exact_mod_cast sq_nonneg ‖x c‖

/-- **The second min–max value** is at least the energy of one link with spin `1/2` minus the bound
of the magnetic terms, if `B` contains an admissible labelling other than zero. -/
theorem le_minMaxValue_one {g a : ℝ} (ha : 0 < a) {B : Set (E → ℕ)}
    (h0 : (0 : E → ℕ) ∈ B) (h1 : ∃ j ∈ B ∩ Λ.admissible, j ≠ 0) :
    3 * g ^ 2 / (8 * a) - Λ.magneticBound g a ≤
      minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 1 := by
  obtain ⟨j₁, hj₁, hj₁0⟩ := h1
  refine le_csInf (minMaxBounds_nonempty (s := {0, j₁}) _ ?_ (card_pair hj₁0.symm).ge) ?_
  · rw [coe_insert, coe_singleton]
    exact Set.insert_subset ⟨h0, Λ.zero_mem_admissible⟩ (Set.singleton_subset_iff.mpr hj₁)
  rintro e ⟨s, W, hs, hW, hb⟩
  -- a vector without a component along the state without flux
  let f : W →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ if h : (0 : E → ℕ) ∈ s then x.1 ⟨0, h⟩ else 0
      map_add' := fun x y ↦ by split_ifs <;> simp
      map_smul' := fun c x ↦ by split_ifs <;> simp }
  have hker : LinearMap.ker f ≠ ⊥ := by
    have : FiniteDimensional ℂ W := inferInstance
    exact LinearMap.ker_ne_bot_of_finrank_lt (by rw [hW, Module.finrank_self]; norm_num)
  obtain ⟨⟨x, hx⟩, hxf, hx0⟩ := (LinearMap.ker f).exists_mem_ne_zero_of_ne_bot hker
  have hxn : 0 < ‖x‖ ^ 2 := by
    have : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    positivity
  have hzero (c : s) (hc : (c : E → ℕ) = 0) : x c = 0 := by
    have h2 : f ⟨x, hx⟩ = 0 := hxf
    have h3 : (0 : E → ℕ) ∈ s := hc ▸ c.2
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, h3, dite_true] at h2
    rw [← h2]
    exact congrArg x (Subtype.ext hc)
  have hHx := hb x hx
  have hform : RCLike.re ⟪x, compress s (Λ.hamiltonian g a) x⟫_ℂ =
      ∑ c : s, Λ.electricEnergy g a c * ‖x c‖ ^ 2 +
        RCLike.re ⟪x, compress s (Λ.magneticOf g a Λ.plaquetteAmp) x⟫_ℂ := by
    rw [show Λ.hamiltonian g a = diagEnd (fun j ↦ (Λ.electricEnergy g a j : ℂ)) +
      Λ.magneticOf g a Λ.plaquetteAmp from rfl, compress_add_apply, inner_add_right, map_add,
      re_inner_compress_diagEnd_ofReal]
  have hel : 3 * g ^ 2 / (8 * a) * ‖x‖ ^ 2 ≤ ∑ c : s, Λ.electricEnergy g a c * ‖x c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    by_cases hc : (c : E → ℕ) = 0
    · rw [hzero c hc]; simp
    · exact mul_le_mul_of_nonneg_right (Λ.le_electricEnergy_of_ne_zero ha (hs c.2).2 hc)
        (sq_nonneg _)
  have hmag := (abs_le.mp ((RCLike.abs_re_le_norm _).trans
    (Λ.norm_inner_magneticOf_le g ha (fun _ _ _ ↦ Λ.plaquetteAmp_eq_zero)
      (fun p j j' ↦ Λ.abs_plaquetteAmp_le_one p j j') s x x))).1
  rw [hform] at hHx
  refine le_of_mul_le_mul_right ?_ hxn
  linarith

/-- **The ground state of the `SU(2)` Hamiltonian is nondegenerate at strong coupling**: the two
lowest min–max values differ if `g⁴ > (8/3) ∑_□ 3^{n(□)}`. -/
theorem minMaxValue_zero_lt_one {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a) {B : Set (E → ℕ)}
    (h0 : (0 : E → ℕ) ∈ B) (h1 : ∃ j ∈ B ∩ Λ.admissible, j ≠ 0)
    (hstrong : 8 / 3 * ∑ p, ((3 ^ Λ.length p : ℕ) : ℝ) < g ^ 4) :
    minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 0 <
      minMaxValue (Λ.hamiltonian g a) (B ∩ Λ.admissible) 1 := by
  refine (Λ.minMaxValue_zero_nonpos hg ha h0).trans_lt
    (lt_of_lt_of_le ?_ (Λ.le_minMaxValue_one ha h0 h1))
  have h2 : 3 * g ^ 2 / (8 * a) - Λ.magneticBound g a =
      3 / (8 * a * g ^ 2) * (g ^ 4 - 8 / 3 * ∑ p, ((3 ^ Λ.length p : ℕ) : ℝ)) := by
    rw [magneticBound, ← mul_sum]
    field_simp
  rw [h2]
  exact mul_pos (by positivity) (sub_pos.mpr hstrong)

/-- **Convergence of the ground states of `SU(2)_k` as `k → ∞` at strong coupling**, on every finite
trivalent lattice with a link: if `g⁴ > (8/3) ∑_□ 3^{n(□)}`, there is a unit vector `ψ`, the unique
ground state of the `SU(2)` Hamiltonian on the admissible labellings, to which all sequences of
normalized ground states of the `SU(2)_k` Hamiltonians converge up to phases. -/
theorem exists_groundState_limit_strongCoupling [Nonempty E] {g a : ℝ} (hg : g ≠ 0) (ha : 0 < a)
    (hstrong : 8 / 3 * ∑ p, ((3 ^ Λ.length p : ℕ) : ℝ) < g ^ 4) :
    ∃ ψ : lp (fun _ : E → ℕ ↦ ℂ) 2,
      IsUniqueGroundState (Λ.hamiltonian g a) (Set.univ ∩ Λ.admissible) ψ ∧
      ∀ φ : ∀ k, EuclideanSpace ℂ (Λ.finite_levelAdmissible Set.univ k).toFinset,
        (∀ᶠ k in atTop, ‖φ k‖ = 1) →
        (∀ᶠ k in atTop, compress _ (Λ.qHamiltonian g a k) (φ k) =
          (minMaxValue (Λ.qHamiltonian g a k) (Set.univ ∩ Λ.levelAdmissible k) 0 : ℂ) • φ k) →
        ∃ θ : ℕ → ℂ, (∀ k, ‖θ k‖ = 1) ∧
          Tendsto (fun k ↦ θ k • toL2 _ (φ k)) atTop (𝓝 ψ) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨ψ, h1, -, -, h2⟩ := Λ.exists_groundState_limit hg ha Set.univ
    (Λ.minMaxValue_zero_lt_one hg ha (Set.mem_univ _)
      ⟨fun _ ↦ 2, ⟨Set.mem_univ _, Λ.two_mem_admissible⟩,
        fun h ↦ absurd (congrFun h e) (by simp)⟩ hstrong)
  exact ⟨ψ, h1, h2⟩

end LGT.QDeformed.SpinNetworkLattice
