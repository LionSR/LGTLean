/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.AbelianDuality

/-!
# The topological term of a finite abelian gauge theory at weak coupling

Let `G` be a finite abelian group and `H = Σ_e T_e - Σ_p v_p(hol_p)`, on a lattice on which every
configuration of fluxes occurs and every configuration without flux is a pure gauge. Let a flux cost
at least the energy `Δ`, and let the kinetic energy of a link be smaller than `Δ` times a constant
that depends on the degree only (`LGT.AbelianDuality.IsWeaklyCoupled`). Then the gauge-invariant
ground state is unique, with a gap, and for disjoint sets `A`, `B`, `C` of links that contain the
links between a set `W` of vertices and its complement,

`I(A : C | B) ≥ log |G| - 4 ((|G| - 1) ε / 2)^{1/2} log(e |G|)`, `ε = 8 l (1 + n r) e^{-r/2}`,

(`LGT.AbelianDuality.exists_groundState_information`). Here `l` is the length of a closed path that
crosses the links between `W` and its complement once in `C` and otherwise only in `A`, `n` is the
number of plaquettes that touch `B` or are at the ends of the 't Hooft line on `C`, and `r` is the
distance between the two. The size of the lattice does not enter, and no gap is assumed.

*Proof.* In the dual model `H` is a weak perturbation of a product vacuum. Let `K` be any operator
on `B` and `T` the 't Hooft line on `C`. A Wilson loop along the path commutes with `H` up to phases
of the terms on the path, and it changes `K T` by the phase `χ(z)`. By
`LGT.ProductVacuum.norm_one_sub_mul_norm_expectation_le_of_twist` the expectation value of `K T` is
at most `ε ‖K‖`, for all `K` at once. The bound of the entropy is
`ManyBody.log_card_sub_le_conditionalMutualInformation`.

The paper version and the relation to known results are in
`docs/conjectures/topological_term_phase.md`.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator IsMulCommutative

noncomputable section

namespace LGT

namespace AbelianDuality

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] {G : Type*}
  [CommGroup G] [Fintype G] [DecidableEq G] {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

/-- **Weak coupling.** The energy `v_p(h)` that a plaquette gains without flux exceeds the others by
at least `Δ > 0`, every link is in at most `k` plaquettes and every plaquette has at most `D` links,
and the kinetic energy of a link, `Σ_h |c(h)|`, satisfies `2 e 2^{k/2} D (k + 1) Σ_h |c(h)| ≤ Δ`. -/
structure IsWeaklyCoupled (c : G → ℂ) (v : P → G → ℝ) (Δ : ℝ) (k D : ℕ) : Prop where
  /-- The kinetic energy is Hermitian. -/
  inv : ∀ g, c g⁻¹ = star (c g)
  /-- The gap of a plaquette is positive. -/
  pos : 0 < Δ
  /-- The energy of a flux. -/
  add_le : ∀ p, ∀ a ≠ 1, v p a + Δ ≤ v p 1
  /-- A link is in at most `k` plaquettes. -/
  card_plaquettes_le : ∀ e, (plaquettesAt plaq e).card ≤ k
  /-- A plaquette has at most `D` links. -/
  card_links_le : ∀ p, (plaq p).2.links.card ≤ D
  /-- The degree is a bound and may be taken at least two. -/
  two_le_left : 2 ≤ k
  /-- The degree is a bound and may be taken at least two. -/
  two_le_right : 2 ≤ D
  /-- The kinetic energy is small. -/
  weak : 2 * Real.exp 1 * (√2 ^ k * ∑ h, ‖c h‖) * D * (k + 1) ≤ Δ

variable {plaq} {c : G → ℂ} {v : P → G → ℝ} {Δ : ℝ} {k D : ℕ}

/-- The bound of the dual terms that is used. -/
def termBound (Δ : ℝ) (k D : ℕ) : ℝ := Δ / (2 * Real.exp 1 * √2 ^ k * D * (k + 1))

namespace IsWeaklyCoupled

variable (hw : IsWeaklyCoupled plaq c v Δ k D)

include hw

omit [Fintype E] [DecidableEq P] [DecidableEq G] in
private theorem termBound_pos : 0 < termBound Δ k D := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
  have h2 : (0 : ℝ) < D := by exact_mod_cast (by have := hw.two_le_right; omega : 0 < D)
  have h3 := hw.pos
  unfold termBound
  positivity

omit [Fintype E] [DecidableEq P] [DecidableEq G] in
private theorem termBound_eq :
    2 * Real.exp 1 * (√2 ^ k * termBound Δ k D) * D * (k + 1) = Δ := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
  have h2 : (0 : ℝ) < D := by exact_mod_cast (by have := hw.two_le_right; omega : 0 < D)
  unfold termBound
  field_simp

omit [Fintype E] [DecidableEq P] [DecidableEq G] in
theorem gap_eq :
    Δ * k / (k + 1) = Δ - 2 * Real.exp 1 * (√2 ^ k * termBound Δ k D) * D := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  have h2 := hw.termBound_eq
  rw [div_eq_iff h1.ne', sub_mul, h2]
  ring

omit [Fintype E] in
private theorem norm_le (e : E) : ‖dualTerm plaq c e‖ ≤ termBound Δ k D := by
  refine (norm_dualTerm_le plaq c e).trans ?_
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
  have h2 : (0 : ℝ) < D := by exact_mod_cast (by have := hw.two_le_right; omega : 0 < D)
  unfold termBound
  rw [le_div_iff₀ (by positivity)]
  have h3 := hw.weak
  linarith

omit [DecidableEq G] in
/-- The dual model is a weak perturbation of a product vacuum. -/
theorem isWeakCoupling :
    ProductVacuum.IsWeakCoupling (X := fun _ : P ↦ G) (fun _ ↦ 1) (fun p a ↦ v p 1 - v p a)
      (plaquettesAt plaq) Δ (√2 ^ k * termBound Δ k D) k D where
  energy_vacuum p := sub_self _
  le_energy p a ha := by linarith [hw.add_le p a ha]
  gap_pos := hw.pos
  card_support_le := hw.card_plaquettes_le
  one_le := by have := hw.two_le_left; omega
  card_terms_le p := by
    refine le_of_eq_of_le (congrArg _ ?_) (hw.card_links_le p)
    ext e
    simp [plaquettesAt]
  nonneg := by have := hw.termBound_pos; positivity
  weak := hw.termBound_eq.le

end IsWeaklyCoupled

/-! ### Commutation of the dual terms with the observable -/

/-- Let a matrix on the functions of the fluxes change only the fluxes in `F`, and let a translation
outside `F` preserve it. Then the translation commutes with its evolution under the energies. -/
private theorem commute_evolution {M : Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ}
    {F : Finset P} (hM : ∀ u w, M u w ≠ 0 → ∀ p ∉ F, u p = w p) {s : P → G}
    (hs : ∀ p ∈ F, s p = 1) (hMs : ∀ u w, M (s * u) (s * w) = M u w) (ε : ∀ _ : P, G → ℝ)
    (t : ℝ) : Commute (translation s)
      (heisenbergEvolution (diagonal fun x : Config (fun _ : P ↦ G) ↦
        (ProductVacuum.energy ε x : ℂ)) t M) := by
  refine commute_translation fun u w ↦ ?_
  rw [heisenbergEvolution_diagonal_apply, heisenbergEvolution_diagonal_apply]
  refine Eq.trans (congrArg _ (hMs u w)) ?_
  by_cases h : M u w = 0
  · rw [h, mul_zero, mul_zero]
  have h1 : ProductVacuum.energy (X := fun _ : P ↦ G) ε (s * u) -
      ProductVacuum.energy (X := fun _ : P ↦ G) ε (s * w) =
        ProductVacuum.energy (X := fun _ : P ↦ G) ε u -
          ProductVacuum.energy (X := fun _ : P ↦ G) ε w := by
    simp only [ProductVacuum.energy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ F
    · simp [hs p hp]
    · simp [hM u w h p hp]
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, h1]

namespace IsWeaklyCoupled

omit [Fintype E] in
theorem norm_phasedTerm_le (hw : IsWeaklyCoupled plaq c v Δ k D) {η : (E → G) →* ℂ}
    (hη : ∀ g, ‖η g‖ = 1) (e : E) : ‖phasedTerm plaq η c e‖ ≤ termBound Δ k D := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
  have h2 : (0 : ℝ) < D := by exact_mod_cast (by have := hw.two_le_right; omega : 0 < D)
  refine (norm_dualTerm_le plaq _ e).trans ?_
  simp only [norm_mul, hη, mul_one]
  unfold termBound
  rw [le_div_iff₀ (by positivity)]
  have h3 := hw.weak
  linarith

/-- **The ground state of the dual model with phases**, for all functions of the fluxes. -/
theorem exists_ground_phases (hw : IsWeaklyCoupled plaq c v Δ k D) {η : (E → G) →* ℂ}
    (hη : ∀ g, ‖η g‖ = 1) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)), ‖f‖ = 1 ∧
      IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a) (phasedTerm plaq η c)) E₀
        (Δ * k / (k + 1)) ∧
      groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq η c)) E₀ = Submodule.span ℂ {f} := by
  rw [hw.gap_eq]
  exact ProductVacuum.exists_ground_twistHamiltonian hw.isWeakCoupling
    (fun e ↦ dualTerm_mem plaq _ e) (isHermitian_phasedTerm plaq hη hw.inv)
    (hw.norm_phasedTerm_le hη)

end IsWeaklyCoupled

/-- **Phases on distant links change the ground state little.** Let `η` and `η'` be characters of
the configurations that agree on the links outside `γ`. Let `M` be a matrix on the functions of the
fluxes that changes only the fluxes in `F` and commutes with the terms of the links without a
plaquette in `F`, and let the plaquettes at the links of `γ` have at least the distance `r ≥ 1` from
`F`. Then the expectation values of `M` in the ground states with the phases `η` and `η'` differ by
at most `8 |γ| (1 + |F| r) e^{-r/2} ‖M‖`. -/
theorem norm_expectation_sub_le_of_phases (hw : IsWeaklyCoupled plaq c v Δ k D)
    {η η' : (E → G) →* ℂ} (hη : ∀ g, ‖η g‖ = 1) (hη' : ∀ g, ‖η' g‖ = 1) {γ : Finset E}
    (hγ : ∀ e ∉ γ, ∀ a, η' (Pi.mulSingle e a) = η (Pi.mulSingle e a)) {E₀ E₁ : ℝ}
    {f f' : EuclideanSpace ℂ (Config fun _ : P ↦ G)} (hf : ‖f‖ = 1) (hf' : ‖f'‖ = 1)
    (hline : groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq η c)) E₀ = Submodule.span ℂ {f})
    (hgap : IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq η c)) E₀ (Δ * k / (k + 1)))
    (hline' : groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq η' c)) E₁ = Submodule.span ℂ {f'})
    (hgap' : IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq η' c)) E₁ (Δ * k / (k + 1)))
    {M : Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ} {F : Finset P}
    (hM : ∀ u w, M u w ≠ 0 → ∀ p ∉ F, u p = w p)
    (hMs : ∀ e, (∀ p ∈ F, e ∉ (plaq p).2.links) → ∀ a u w,
      M (flux plaq (Pi.mulSingle e a) * u) (flux plaq (Pi.mulSingle e a) * w) = M u w)
    {dist : P → P → ℕ} (hd0 : ∀ p, dist p p = 0)
    (hd1 : ∀ p e, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ plaquettesAt plaq e,
      dist p p₁ ≤ dist p p₂ + 1) {r : ℕ} (hr : 0 < r)
    (hrF : ∀ e ∈ γ, ∀ p ∈ plaquettesAt plaq e, ∀ p' ∈ F, r ≤ dist p p') :
    ‖⟪f', toEuclideanLin M f'⟫_ℂ - ⟪f, toEuclideanLin M f⟫_ℂ‖ ≤
      8 * γ.card * (1 + F.card * r) * Real.exp (-r / 2) * ‖M‖ := by
  classical
  set N : Finset E := F.biUnion fun p ↦ (plaq p).2.links with hN
  have hcomm (e : E) (he : e ∉ N) (a : G) (t : ℝ) :
      Commute (translation (flux plaq (Pi.mulSingle e a)))
        (heisenbergEvolution (diagonal fun x : Config (fun _ : P ↦ G) ↦
          (ProductVacuum.energy (fun p a ↦ v p 1 - v p a) x : ℂ)) t M) := by
    have he' (p) (hp : p ∈ F) : e ∉ (plaq p).2.links := fun h ↦
      he (Finset.mem_biUnion.2 ⟨p, hp, h⟩)
    exact commute_evolution hM (fun p hp ↦ flux_mulSingle_eq_one plaq (fun h ↦ he' p hp
      (Finset.mem_filter.1 h).2) a) (hMs e he' a) _ t
  -- the distance from a link of the path
  let dl (e : E) (p : P) : ℕ :=
    if h : (plaquettesAt plaq e).Nonempty then (plaquettesAt plaq e).inf' h (dist · p) else r
  have hδ : 0 < Δ * k / (k + 1) := by
    have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
    have := hw.pos
    positivity
  have hv0 := hw.termBound_pos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hw.two_le_left
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hw.two_le_right
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2k : (2 : ℝ) ≤ √2 ^ k := by
    calc (2 : ℝ) = √2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
      _ ≤ √2 ^ k := pow_le_pow_right₀ (Real.one_le_sqrt.2 one_le_two) hw.two_le_left
  set b := termBound Δ k D with hb
  -- the gap in terms of the bound of the terms
  have hgapb : 2 * Real.exp 1 * (2 * b) * D * k ≤ Δ * k / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2 * Real.exp 1 * (2 * b) * D * k * (k + 1) =
        (2 * Real.exp 1 * (2 * b) * D * (k + 1)) * k := by ring
      _ ≤ (2 * Real.exp 1 * (√2 ^ k * b) * D * (k + 1)) * k := by gcongr
      _ = Δ * k := by rw [hw.termBound_eq]
  refine (ProductVacuum.norm_expectation_sub_le_of_change (N := N) (dist := dl) (r := r) (γ := γ)
    hw.isWeakCoupling (by have := hw.two_le_right; omega) hv0
    (fun e ↦ dualTerm_mem plaq _ e) (isHermitian_phasedTerm plaq hη hw.inv)
    (hw.norm_phasedTerm_le hη) (fun e ↦ dualTerm_mem plaq _ e)
    (isHermitian_phasedTerm plaq hη' hw.inv) (hw.norm_phasedTerm_le hη') hδ hw.gap_eq
    (by
      have h1 : 2 * 2 * (2 * b) * 2 * 2 ≤ 2 * Real.exp 1 * (2 * b) * D * k := by gcongr
      linarith)
    (fun e he ↦ by simp only [hγ e he])
    (fun e _ e' p₁ h₁ p₂ h₂ ↦ by
      simp only [dl]
      split_ifs with h
      · obtain ⟨p, hp, h3⟩ := Finset.exists_mem_eq_inf' h (dist · p₂)
        rw [h3]
        exact (Finset.inf'_le _ hp).trans (hd1 p e' p₁ h₁ p₂ h₂)
      · omega)
    (fun e _ p hp ↦ by
      have h : (plaquettesAt plaq e).Nonempty := ⟨p, hp⟩
      simp only [dl, h, dite_true]
      exact Nat.le_zero.1 ((Finset.inf'_le _ hp).trans (hd0 p).le))
    (fun e he e' he' ↦ by
      obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.1 he'
      refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩, ?_⟩
      simp only [dl]
      split_ifs with h
      · exact Finset.le_inf' _ _ fun p' hp' ↦ hrF e he p' hp' p hp
      · exact le_rfl)
    (fun e he he' ↦ by
      obtain ⟨p, hp, h1⟩ := Finset.mem_biUnion.1 he'
      have h2 := hrF e he p (Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩) p hp
      rw [hd0] at h2
      omega)
    (fun e he t ↦ Commute.sum_left _ _ _ fun h _ ↦ (hcomm e he h t).smul_left _)
    (fun e he t ↦ Commute.sum_left _ _ _ fun h _ ↦ (hcomm e he h t).smul_left _)
    hf hf' hline hgap hline' hgap').trans ?_
  have hNc : (N.card : ℝ) ≤ D * F.card := by
    have h1 : N.card ≤ F.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun p _ ↦
      hw.card_links_le p
    calc (N.card : ℝ) ≤ (F.card * D : ℕ) := by exact_mod_cast h1
      _ = D * F.card := by push_cast; ring
  have hexp : Real.exp (-(Δ * k / (k + 1) * r) / (4 * (2 * Real.exp 1 * (k * D * b)))) ≤
      Real.exp (-r / 2) := by
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 * Real.exp 1 * (2 * b) * D * k * r ≤ Δ * k / (k + 1) * r := by gcongr
    linarith
  have hsec : 2 * ‖M‖ * (2 * b) * (N.card * b / (k * D * b)) *
      (r / (2 * (2 * Real.exp 1 * (k * D * b)))) ≤ 4 * ‖M‖ * (F.card * r) := by
    have h1 : 2 * ‖M‖ * (2 * b) * (N.card * b / (k * D * b)) *
        (r / (2 * (2 * Real.exp 1 * (k * D * b)))) =
          4 * ‖M‖ * (N.card * r / (4 * Real.exp 1 * (k * D) * (k * D))) := by
      field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc (N.card : ℝ) * r ≤ (D * F.card) * r := by gcongr
      _ = F.card * r * (1 * (1 * D)) := by ring
      _ ≤ F.card * r * (4 * Real.exp 1 * (k * D) * (k * D)) := by
          have h2 : (1 : ℝ) ≤ k * D := by nlinarith
          have h3 : (D : ℝ) ≤ k * D := by nlinarith
          have h4 : 1 * (1 * (D : ℝ)) ≤ 4 * Real.exp 1 * (k * D) * (k * D) := by
            rw [mul_assoc]
            gcongr
            linarith
          gcongr
  calc _ ≤ 2 * (γ.card : ℝ) * (4 * ‖M‖ * Real.exp (-r / 2) +
        4 * ‖M‖ * (F.card * r) * Real.exp (-r / 2)) := by gcongr
    _ = 8 * γ.card * (1 + F.card * r) * Real.exp (-r / 2) * ‖M‖ := by ring

/-- **The bound for one ground state of the dual model.** Let `A` be a matrix on the functions of
the links with `A(x, y) = 0` unless `x = d y` on the links outside `B`, that commutes with the
translations of the links outside `B`, and let `F` contain the plaquettes with a link in `B` and
those around which `d` has a nontrivial holonomy. Let `q` be a closed path without a link in `B`,
all of whose plaquettes have a distance at least `r` from `F`. Then
`|1 - χ(hol_q(d))| |⟨Ω, A Ω⟩| ≤ 8 |q| (1 + |F| r) e^{-r/2} ‖A‖` for every character `χ`. -/
theorem norm_one_sub_mul_norm_inner_le (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hsurj : Function.Surjective (flux (G := G) plaq)) {E₀ : ℝ}
    {f : EuclideanSpace ℂ (Config fun _ : P ↦ G)} (hf : ‖f‖ = 1)
    (hline : groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (dualTerm plaq c)) E₀ = Submodule.span ℂ {f})
    (hgap : IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (dualTerm plaq c)) E₀ (Δ * k / (k + 1)))
    {x : V} (q : Λ.Path x x) (hq : ∀ g : E → G, flux plaq g = 1 → q.holonomy g = 1)
    {χ : G →* ℂ} (hχ : ∀ a, ‖χ a‖ = 1) {B : Finset E} {d : E → G}
    {A : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ}
    (hA : ∀ y z, A y z ≠ 0 → ∀ e ∉ B, y e = d e * z e)
    (hAs : ∀ s : E → G, (∀ e ∈ B, s e = 1) → ∀ y z, A (s * y) (s * z) = A y z)
    {F : Finset P} (hFB : ∀ p ∉ F, Disjoint (plaq p).2.links B)
    (hFd : ∀ p ∉ F, (plaq p).2.holonomy d = 1) (hqB : Disjoint q.links B)
    {dist : P → P → ℕ} (hd0 : ∀ p, dist p p = 0)
    (hd1 : ∀ p e, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ plaquettesAt plaq e,
      dist p p₁ ≤ dist p p₂ + 1) {r : ℕ} (hr : 0 < r)
    (hrF : ∀ e ∈ q.links, ∀ p ∈ plaquettesAt plaq e, ∀ p' ∈ F, r ≤ dist p p') :
    ‖1 - χ (q.holonomy d)‖ * ‖⟪toEuclideanLin (pullback (flux (G := G) plaq)) f,
        toEuclideanLin A (toEuclideanLin (pullback (flux (G := G) plaq)) f)⟫_ℂ‖ ≤
      8 * q.links.card * (1 + F.card * r) * Real.exp (-r / 2) * ‖A‖ := by
  classical
  -- the character of the fluxes
  let hol : (E → G) →* G :=
    { toFun := fun g ↦ q.holonomy g
      map_one' := Lattice.Path.holonomy_one _
      map_mul' := fun g g' ↦ Lattice.Path.holonomy_mul g g' _ }
  let lift : (P → G) →* G := (flux (G := G) plaq).liftOfSurjective hsurj ⟨hol, fun g hg ↦ hq g hg⟩
  have hlift (g : E → G) : lift (flux plaq g) = q.holonomy g :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  set θ : (P → G) →* ℂ := χ.comp lift with hθdef
  have hθ (u) : ‖θ u‖ = 1 := hχ _
  have hθΦ (g : E → G) : θ (flux plaq g) = χ (q.holonomy g) := congrArg χ (hlift g)
  set M : Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ :=
    (pullback (flux (G := G) plaq))ᴴ * A * pullback (flux (G := G) plaq) with hMdef
  have hMA : ‖M‖ ≤ ‖A‖ := norm_compress_le A
  -- the matrix elements of the observable
  have hM (u w) (h : M u w ≠ 0) : (∀ p ∉ F, u p = w p) ∧ θ u = χ (q.holonomy d) * θ w := by
    obtain ⟨y, z, rfl, rfl, h1⟩ := exists_of_compress_ne_zero h
    have h2 := hA y z h1
    have h3 {a b : V} (p : Λ.Path a b) (hp : Disjoint p.links B) :
        p.holonomy y = p.holonomy d * p.holonomy z := by
      rw [← Lattice.Path.holonomy_mul]
      refine p.holonomy_congr fun e he ↦ h2 e (Finset.disjoint_left.1 hp ?_)
      rw [p.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 he
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [flux_apply, flux_apply, h3 _ (hFB p hp), hFd p hp, one_mul]
    · rw [hθΦ, hθΦ, h3 q hqB, map_mul]
  have hW := twist_mem hθ
  have hWA : (twist θ)ᴴ * M * twist θ = star (χ (q.holonomy d)) • M := by
    ext u w
    rw [twist, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : M u w = 0
    · rw [h]; simp
    · rw [Pi.star_apply, (hM u w h).2, star_mul', mul_right_comm, mul_assoc (star _),
        mul_comm (star (θ w)), twist_mul_conj hθ, mul_one]
  obtain ⟨h1, h2, h3, h4⟩ := ProductVacuum.ground_conj hW hgap hline hf hWA
  have hconj : twist θ * ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (dualTerm plaq c) * (twist θ)ᴴ = ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq (θ.comp (flux plaq)) c) := by
    have hc : Commute (twist θ) (diagonal fun x : Config (fun _ : P ↦ G) ↦
        (ProductVacuum.energy (fun p a ↦ v p 1 - v p a) x : ℂ)) := commute_diagonal _ _
    rw [ProductVacuum.twistHamiltonian, ProductVacuum.twistHamiltonian, Matrix.mul_add,
      Matrix.add_mul, hc.eq, Matrix.mul_assoc,
      show twist θ * (twist θ)ᴴ = 1 from mem_unitaryGroup_iff.1 hW, Matrix.mul_one, Finset.mul_sum,
      Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ twist_dualTerm plaq hθ c e)
  rw [hconj] at h1 h2
  have h0 : phasedTerm plaq 1 c = dualTerm plaq c := funext fun e ↦ phasedTerm_one plaq c e
  rw [← h0] at hline hgap
  have hmain := norm_expectation_sub_le_of_phases hw (η := 1) (η' := θ.comp (flux plaq))
    (γ := q.links) (by simp) (fun g ↦ hθ _)
    (fun e he a ↦ by
      change θ (flux plaq _) = 1
      rw [hθΦ, holonomy_mulSingle_eq_one _ he, map_one])
    hf h3 hline hgap h2 h1 (M := M) (F := F) (fun u w h ↦ (hM u w h).1)
    (fun e he a u w ↦ by
      by_cases heB : e ∈ B
      · have h5 : flux plaq (Pi.mulSingle e a) = 1 := funext fun p ↦ by
          refine flux_mulSingle_eq_one plaq (fun h ↦ ?_) a
          have h6 := (Finset.mem_filter.1 h).2
          by_cases hp : p ∈ F
          · exact he p hp h6
          · exact Finset.disjoint_left.1 (hFB p hp) h6 heB
        rw [h5, one_mul, one_mul]
      · refine compress_translate (hAs _ fun e' he' ↦ ?_) u w
        have h5 : e' ≠ e := fun h ↦ heB (h ▸ he')
        exact Pi.mulSingle_eq_of_ne (M := fun _ : E ↦ G) h5 a)
    hd0 hd1 hr hrF
  have hstar : ‖1 - star (χ (q.holonomy d))‖ = ‖1 - χ (q.holonomy d)‖ := by
    rw [← norm_star, star_sub, star_one, star_star]
  rw [h4, ← sub_one_mul, norm_mul, norm_sub_rev, hstar] at hmain
  rw [inner_pullback_mul]
  exact hmain.trans (mul_le_mul_of_nonneg_left hMA (by positivity))

/-! ### The operators on `B` times an 't Hooft line -/

section Line

variable [DecidableEq V] {B C : Finset E} {W : Finset V}

omit [Fintype P] [DecidableEq P] [Fintype G] in
private theorem place_shiftMatrix_entry [Finite G] (R : Finset E) (a : E → G) (y z : E → G) :
    place (X := fun _ : E ↦ G) R (GroupElement.shiftMatrix R a) y z =
      if z = GroupElement.shiftOn R a y then 1 else 0 := by
  have _ := Fintype.ofFinite G
  have h := GroupElement.place_shiftMatrix_apply R a (EuclideanSpace.single z 1) y
  change (place (X := fun _ : E ↦ G) R (GroupElement.shiftMatrix R a) *ᵥ Pi.single z 1) y = _ at h
  rw [mulVec_single_one, col_apply] at h
  rw [h]
  change (Pi.single z 1 : (E → G) → ℂ) _ = _
  rw [Pi.single_apply]
  simp only [eq_comm]

private theorem lineOperator_ne_zero (K : Matrix (RegionConfig (fun _ : E ↦ G) B)
    (RegionConfig (fun _ : E ↦ G) B) ℂ) (z : Subgroup.center G) {y y' : E → G}
    (h : (place B K * place C (GroupElement.shiftMatrix C
      fun e ↦ (GroupElement.loopConfig Λ W z e : G))) y y' ≠ 0) (e : E) (he : e ∉ B) :
    y e = (GroupElement.lineConfig Λ W C z e : G) * y' e := by
  rw [Matrix.mul_apply] at h
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : y e = u e := by
    by_contra h1
    exact left_ne_zero_of_mul hu
      ((mem_supportedOperators_iff.1 (place_mem_supportedOperators K)).1 _ _ ⟨e, he, h1⟩)
  have h2 := right_ne_zero_of_mul hu
  rw [place_shiftMatrix_entry] at h2
  rw [(ite_ne_right_iff.1 h2).1, h1, GroupElement.lineConfig, GroupElement.shiftOn]
  split_ifs <;> simp

private theorem lineOperator_translate (K : Matrix (RegionConfig (fun _ : E ↦ G) B)
    (RegionConfig (fun _ : E ↦ G) B) ℂ) (z : Subgroup.center G) {s : E → G}
    (hs : ∀ e ∈ B, s e = 1) (y y' : E → G) :
    (place B K * place C (GroupElement.shiftMatrix C
      fun e ↦ (GroupElement.loopConfig Λ W z e : G))) (s * y) (s * y') =
    (place B K * place C (GroupElement.shiftMatrix C
      fun e ↦ (GroupElement.loopConfig Λ W z e : G))) y y' := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun u ↦ ?_).symm
  obtain ⟨h1, h2⟩ := mem_supportedOperators_iff.1 (place_mem_supportedOperators K)
  have h3 : place B K (s * y) (s * u) = place B K y u := by
    by_cases h : ∃ e ∉ B, y e ≠ u e
    · obtain ⟨e, he, h⟩ := h
      rw [h1 _ _ ⟨e, he, h⟩, h1 _ _ ⟨e, he, fun h' ↦ h (mul_left_cancel h')⟩]
    · push Not at h
      exact h2 _ _ _ _ (fun e he ↦ by simp [hs e he]) (fun e he ↦ by simp [hs e he])
        (fun e he ↦ by simp [h e he]) h
  rw [Equiv.coe_mulLeft, h3, place_shiftMatrix_entry, place_shiftMatrix_entry]
  congr 1
  refine if_congr ?_ rfl rfl
  have h4 (a : E → G) : GroupElement.shiftOn C a (s * u) = s * GroupElement.shiftOn C a u := by
    funext e
    simp only [GroupElement.shiftOn, Pi.mul_apply]
    split_ifs
    · exact mul_left_comm _ _ _
    · rfl
  rw [h4, mul_right_inj]

omit [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- The holonomy of the 't Hooft line around a closed path that crosses it once. -/
private theorem holonomy_append_lineConfig {A : Finset E} (hW : Λ.crossing W ⊆ A ∪ B ∪ C) {x y : V}
    (hx : x ∈ W) (hy : y ∉ W) (p : Λ.Path x y) (q : Λ.Path y x) (hp : Disjoint p.links (A ∪ B))
    (hq : Disjoint q.links (B ∪ C)) (z : Subgroup.center G) :
    (p.append q).holonomy (fun e ↦ (GroupElement.lineConfig Λ W C z e : G)) = z := by
  have hmem {x y : V} (p : Λ.Path x y) {e : E} (he : e ∈ p.linkList) : e ∈ p.links := by
    rw [p.links_eq_toFinset_linkList]; exact List.mem_toFinset.2 he
  have h1 : p.holonomy (fun e ↦ (GroupElement.lineConfig Λ W C z e : G)) = z := by
    have h2 : p.holonomy (fun e ↦ (GroupElement.lineConfig Λ W C z e : G)) =
        p.holonomy (fun e ↦ (GroupElement.loopConfig Λ W z e : G) * (1 : E → G) e) := by
      refine p.holonomy_congr fun e he ↦ ?_
      rw [Pi.one_apply, mul_one, GroupElement.lineConfig]
      split_ifs with h3
      · rfl
      · have h4 := Finset.disjoint_left.1 hp (hmem p he)
        rw [GroupElement.loopConfig_eq_one fun h5 ↦ ?_]
        rcases Finset.mem_union.1 (hW h5) with h6 | h6
        exacts [h4 h6, h3 h6]
    rw [h2, GroupElement.holonomy_center_mul, Lattice.Path.holonomy_one, mul_one,
      GroupElement.holonomy_loopConfig, ite_eq_left hx, ite_eq_right hy, inv_one, mul_one]
  have h2 : q.holonomy (fun e ↦ (GroupElement.lineConfig Λ W C z e : G)) = 1 :=
    holonomy_eq_one_of_links q fun e he ↦ by
      have h3 := Finset.disjoint_left.1 hq he
      rw [Finset.mem_union, not_or] at h3
      rw [GroupElement.lineConfig, ite_eq_right h3.2, OneMemClass.coe_one]
  rw [Lattice.Path.holonomy_append, h1, h2, mul_one]

end Line

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- A character that is far from one on a given element. -/
private theorem exists_character [Finite G] {z : G} (hz : z ≠ 1) :
    ∃ χ : G →* ℂ, (∀ a, ‖χ a‖ = 1) ∧ 1 ≤ ‖1 - χ z‖ := by
  classical
  have _ := Fintype.ofFinite G
  have h1 : ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul z) = 0 :=
    AddChar.sum_apply_eq_zero_iff_ne_zero.2 fun h ↦ hz (Additive.ofMul.injective h)
  have h2 : ∃ ψ : AddChar (Additive G) ℂ, 1 ≤ ‖1 - ψ (Additive.ofMul z)‖ := by
    by_contra! h
    have h3 : ∑ ψ : AddChar (Additive G) ℂ, (1 - ψ (Additive.ofMul z)) =
        Fintype.card (AddChar (Additive G) ℂ) := by
      rw [Finset.sum_sub_distrib, h1]; simp
    have h4 := (norm_sum_le Finset.univ fun ψ : AddChar (Additive G) ℂ ↦
      1 - ψ (Additive.ofMul z)).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun ψ _ ↦ h ψ)
    rw [h3] at h4
    simp at h4
  obtain ⟨ψ, hψ⟩ := h2
  exact ⟨{ toFun := fun a ↦ ψ (Additive.ofMul a), map_one' := ψ.map_zero_eq_one,
           map_mul' := fun a b ↦ ψ.map_add_eq_mul _ _ }, fun a ↦ ψ.norm_apply _, hψ⟩

/-! ### The theorem -/

/-- The bound `ε = 8 l (1 + n r) e^{-r/2}` for the operators on `B` times an 't Hooft line: `l` is
the length of a loop that crosses the line, `n` the number of the plaquettes that touch `B` or are
at the ends of the line, and `r` the distance between them. -/
def lineBound (l n r : ℕ) : ℝ := 8 * l * (1 + n * r) * Real.exp (-r / 2)

theorem lineBound_nonneg (l n r : ℕ) : 0 ≤ lineBound l n r := by
  unfold lineBound; positivity

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
private theorem gaugeAct_eq_of_flux_eq
    (hker : ∀ g : E → G, flux plaq g = 1 → ∃ k : V → G,
      g = GroupElement.gaugeAct (Λ := Λ) k 1) {g g' : E → G}
    (h : flux plaq g = flux plaq g') : ∃ k : V → G, g = GroupElement.gaugeAct (Λ := Λ) k g' := by
  obtain ⟨k, hk⟩ := hker (g * g'⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  refine ⟨k, funext fun e ↦ ?_⟩
  have h1 := congrFun hk e
  simp only [Pi.mul_apply, Pi.inv_apply, GroupElement.gaugeAct, Pi.one_apply, mul_one] at h1
  rw [GroupElement.gaugeAct, mul_right_comm, ← h1, inv_mul_cancel_right]

omit [DecidableEq P] in
/-- **The topological term at weak coupling.** Let `G` be a finite abelian group, and let every
configuration of fluxes occur and every configuration without flux be a pure gauge. Let
`H = Σ_e T_e - Σ_p v_p(hol_p)` be weakly coupled (`LGT.AbelianDuality.IsWeaklyCoupled`): a flux
costs at least `Δ`, and `2 e 2^{k/2} D (k + 1) Σ_h |c(h)| ≤ Δ`, for at most `k` plaquettes at a link
and `D` links at a plaquette. Then `H` has a gauge-invariant ground state `Ω`, unique among the
gauge-invariant states, with the gap `Δ k / (k + 1)`, and with the following property.

Let `A`, `B`, `C` be disjoint sets of links that contain the links between a set `W` of vertices and
its complement. Let `p` be a path that leaves `W`, without a link in `A ∪ B`, and `q` one that comes
back, without a link in `B ∪ C`. Let `F` contain the plaquettes with a link in `B` and the ends of
the 't Hooft lines `T_C(z)`, and let the plaquettes at the closed path have at least the distance
`r ≥ 1` from `F`. Put `ε = 8 |p q| (1 + |F| r) e^{-r/2}` (`LGT.AbelianDuality.lineBound`). Then
`|⟨Ω, K T_C(z) Ω⟩| ≤ ε ‖K‖` for all operators `K` on `B` and `z ≠ 1`, and
`I(A : C | B) ≥ log |G| - 4 ((|G| - 1) ε / 2)^{1/2} log(e |G|)`.

The distance is any function on the pairs of plaquettes that vanishes on the diagonal and changes by
at most one between plaquettes with a common link. -/
theorem exists_groundState_information [DecidableEq V] (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hsurj : Function.Surjective (flux (G := G) plaq))
    (hker : ∀ g : E → G, flux plaq g = 1 → ∃ k : V → G,
      g = GroupElement.gaugeAct (Λ := Λ) k 1)
    {dist : P → P → ℕ} (hd0 : ∀ p, dist p p = 0)
    (hd1 : ∀ p e, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ plaquettesAt plaq e,
      dist p p₁ ≤ dist p p₂ + 1) :
    ∃ (Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ (k : V → G) (g : E → G), Ω (GroupElement.gaugeAct (Λ := Λ) k g) = Ω g) ∧
      GroupElement.hilbertHamiltonian c
        (fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ)) Ω = (E₀ : ℂ) • Ω ∧
      (∀ ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G),
        (∀ (k : V → G) (g : E → G), ψ (GroupElement.gaugeAct (Λ := Λ) k g) = ψ g) → ψ ≠ 0 →
        ∀ μ : ℂ, GroupElement.hilbertHamiltonian c
          (fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ)) ψ = μ • ψ →
          ((∃ a : ℂ, ψ = a • Ω) ∧ μ = E₀) ∨ ∃ s : ℝ, μ = s ∧ E₀ + Δ * k / (k + 1) ≤ s) ∧
      ∀ {A B C : Finset E} {W : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
        Λ.crossing W ⊆ A ∪ B ∪ C → ∀ {x y : V}, x ∈ W → y ∉ W → ∀ (p : Λ.Path x y)
        (q : Λ.Path y x), Disjoint p.links (A ∪ B) → Disjoint q.links (B ∪ C) →
        ∀ (F : Finset P), (∀ p ∉ F, Disjoint (plaq p).2.links B) →
        (∀ p ∉ F, ∀ z : Subgroup.center G,
          (plaq p).2.holonomy (GroupElement.lineConfig Λ W C z) = 1) → ∀ r : ℕ, 0 < r →
        (∀ e ∈ (p.append q).links, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ F, r ≤ dist p₁ p₂) →
        (∀ z : Subgroup.center G, z ≠ 1 → ∀ K : Matrix (RegionConfig (fun _ : E ↦ G) B)
            (RegionConfig (fun _ : E ↦ G) B) ℂ,
          ‖⟪Ω, toEuclideanLin (place B K) (toEuclideanLin (place C (GroupElement.shiftMatrix C
            fun e ↦ (GroupElement.loopConfig Λ W z e : G))) Ω)⟫_ℂ‖ ≤
              lineBound (p.append q).length F.card r * ‖K‖) ∧
        Real.log (Fintype.card G) - 4 * √((Fintype.card G - 1) *
            lineBound (p.append q).length F.card r / 2) *
              Real.log (Real.exp 1 * Fintype.card G) ≤
          conditionalMutualInformation (fun _ : E ↦ G) Ω A C B := by
  classical
  obtain ⟨E₁, f₀, hf₀, hgap, hline⟩ := ProductVacuum.exists_ground_twistHamiltonian
    hw.isWeakCoupling (dualTerm_mem plaq c) (isHermitian_dualTerm plaq hw.inv) hw.norm_le
  rw [← hw.gap_eq] at hgap
  set J := toEuclideanLin (pullback (flux (G := G) plaq)) with hJ
  set H := ProductVacuum.twistHamiltonian (X := fun _ : P ↦ G) (fun p a ↦ v p 1 - v p a)
    (dualTerm plaq c) with hH
  set V₀ : ℝ := ∑ p, v p 1 with hV₀
  have hHJ (f) : GroupElement.hilbertHamiltonian c
      (fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ)) (J f) =
        J (toEuclideanLin H f - (V₀ : ℂ) • f) := by
    rw [hJ, hilbertHamiltonian_pullback, hV₀, Complex.ofReal_sum]
  have hJinv (f) (k : V → G) (g : E → G) : J f (GroupElement.gaugeAct (Λ := Λ) k g) = J f g := by
    rw [hJ, pullback_apply, pullback_apply]
    refine congrArg (fun u ↦ _ * f u) (funext fun p ↦ ?_)
    rw [flux_apply, flux_apply, GroupElement.holonomy_gaugeAct, mul_inv_cancel_comm]
  have hJinj {f} (h : J f = 0) : f = 0 := by
    rw [← norm_eq_zero, ← norm_pullback_apply hsurj f, ← hJ, h, norm_zero]
  have hκ : (((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have h1 : (0 : ℝ) < fibreCard (flux (G := G) plaq) := by exact_mod_cast fibreCard_pos _
    exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 h1)).ne'
  have hEΩ : toEuclideanLin H f₀ = (E₁ : ℂ) • f₀ :=
    mem_groundSpace_iff.1 (hline ▸ Submodule.mem_span_singleton_self f₀)
  refine ⟨J f₀, E₁ - V₀, (norm_pullback_apply hsurj f₀).trans hf₀, hJinv f₀, ?_, ?_, ?_⟩
  · rw [hHJ, hEΩ, ← sub_smul, map_smul, Complex.ofReal_sub]
  · intro ψ hψ hψ0 μ hμ
    set f : EuclideanSpace ℂ (Config fun _ : P ↦ G) := WithLp.toLp 2 fun u ↦
      (((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ)⁻¹ *
        ψ (Function.surjInv hsurj u) with hf
    have hψf : ψ = J f := by
      ext g
      rw [hJ, pullback_apply]
      change _ = _ * (_ * _)
      rw [mul_inv_cancel_left₀ hκ]
      obtain ⟨k, hk⟩ := gaugeAct_eq_of_flux_eq hker (Function.surjInv_eq hsurj (flux plaq g))
      rw [hk, hψ]
    have hf0 : f ≠ 0 := fun h ↦ hψ0 (by rw [hψf, h, map_zero])
    rw [hψf, hHJ, ← map_smul, ← sub_eq_zero, ← map_sub] at hμ
    have h1 : toEuclideanLin H f = (μ + V₀) • f := by
      have h2 := hJinj hμ
      rw [sub_sub, ← add_smul, sub_eq_zero] at h2
      rw [h2, add_comm]
    have h2 : Module.End.HasEigenvalue (toEuclideanLin H) (μ + V₀) :=
      Module.End.hasEigenvalue_of_hasEigenvector (x := f)
        ⟨Module.End.mem_eigenspace_iff.2 h1, hf0⟩
    rcases hgap.2 _ h2 with h3 | h3
    · left
      have h4 : f ∈ groundSpace H E₁ := mem_groundSpace_iff.2 (h1.trans (by rw [h3]))
      rw [hline] at h4
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h4
      refine ⟨⟨a, by rw [hψf, ← ha, map_smul]⟩, ?_⟩
      rw [Complex.ofReal_sub, ← h3, add_sub_cancel_right]
    · right
      obtain ⟨h4, h5⟩ := Complex.le_def.1 h3
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        add_zero] at h4 h5
      exact ⟨μ.re, Complex.ext rfl (by simpa using h5.symm), by linarith⟩
  · intro A B C W hAB hAC hBC hW x y hx hy p q hp hq F hFB hFd r hr hrF
    have hqB : Disjoint (p.append q).links B := by
      rw [Lattice.Path.links_append]
      exact Finset.disjoint_union_left.2 ⟨hp.mono_right Finset.subset_union_right,
        hq.mono_right Finset.subset_union_left⟩
    have hflat (g : E → G) (hg : flux plaq g = 1) : (p.append q).holonomy g = 1 := by
      obtain ⟨k, rfl⟩ := hker g hg
      rw [GroupElement.holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one, mul_inv_cancel]
    have hcoe {a b : V} (p' : Λ.Path a b) (e : E → Subgroup.center G) :
        p'.holonomy (fun i ↦ (e i : G)) = ((p'.holonomy e : Subgroup.center G) : G) := by
      have h1 := GroupElement.holonomy_center_mul e (1 : E → G) p'
      simpa [Lattice.Path.holonomy_one] using h1
    have hbound (z : Subgroup.center G) (hz : z ≠ 1) (K : Matrix (RegionConfig (fun _ : E ↦ G) B)
        (RegionConfig (fun _ : E ↦ G) B) ℂ) :
        ‖⟪J f₀, toEuclideanLin (place B K) (toEuclideanLin (place C (GroupElement.shiftMatrix C
          fun e ↦ (GroupElement.loopConfig Λ W z e : G))) (J f₀))⟫_ℂ‖ ≤
            lineBound (p.append q).length F.card r * ‖K‖ := by
      obtain ⟨χ, hχ, hχz⟩ := exists_character (z := (z : G)) fun h ↦ hz (Subtype.ext h)
      set T := place (X := fun _ : E ↦ G) C (GroupElement.shiftMatrix C
        fun e ↦ (GroupElement.loopConfig Λ W z e : G)) with hT
      have h1 := norm_one_sub_mul_norm_inner_le hw hsurj hf₀ hline hgap (p.append q) hflat hχ
        (A := place B K * T) (B := B)
        (d := fun e ↦ (GroupElement.lineConfig Λ W C z e : G))
        (fun _ _ h ↦ lineOperator_ne_zero K z h)
        (fun s hs ↦ lineOperator_translate K z hs) hFB
        (fun p' hp' ↦ by rw [hcoe, hFd p' hp', OneMemClass.coe_one]) hqB hd0 hd1 hr hrF
      rw [holonomy_append_lineConfig hW hx hy p q hp hq] at h1
      have h2 : ‖place B K * T‖ ≤ ‖K‖ := by
        have h3 : ‖T‖ ≤ 1 := by
          refine (norm_place_le _).trans ?_
          have h5 := GroupElement.isUnitaryFamily_shiftMatrix (G := G) (Λ := Λ) C W 1
          have h6 : (GroupElement.shiftMatrix C fun e ↦ (GroupElement.loopConfig Λ W z e : G)) ∈
              unitary (Matrix (RegionConfig (fun _ : E ↦ G) C)
                (RegionConfig (fun _ : E ↦ G) C) ℂ) := by
            have h7 := h5.add (Additive.ofMul z) (-Additive.ofMul z)
            rw [add_neg_cancel, h5.zero, ← h5.star] at h7
            refine mem_unitaryGroup_iff.2 ?_
            simpa [star_eq_conjTranspose] using h7.symm
          exact (CStarRing.norm_of_mem_unitary h6).le
        calc _ ≤ ‖place B K‖ * ‖T‖ := l2_opNorm_mul _ _
          _ ≤ ‖K‖ * 1 := mul_le_mul (norm_place_le _) h3 (norm_nonneg _) (norm_nonneg _)
          _ = ‖K‖ := mul_one _
      have h4 : toEuclideanLin (place B K * T) (J f₀) =
          toEuclideanLin (place B K) (toEuclideanLin T (J f₀)) := by
        rw [toLpLin_mul_same]; rfl
      rw [← hJ, h4] at h1
      refine (le_mul_of_one_le_left (norm_nonneg _) hχz).trans (h1.trans ?_)
      have h5 : ((p.append q).links.card : ℝ) ≤ (p.append q).length := by
        exact_mod_cast (p.append q).card_links_le_length
      rw [lineBound]
      gcongr
    refine ⟨hbound, ?_⟩
    have _ : Fintype (Additive (Subgroup.center G)) := Fintype.ofFinite _
    have hcard : Fintype.card (Additive (Subgroup.center G)) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card (Subgroup.center G) = _
      rw [CommGroup.center_eq_top, Subgroup.card_top]
    have h1 := log_card_sub_le_conditionalMutualInformation (β := fun _ : E ↦ G) (Ω := J f₀)
      hAB hAC hBC (GroupElement.isUnitaryFamily_shiftMatrix (Λ := Λ) C W 1)
      (GroupElement.isUnitaryFamily_shiftMatrix (Λ := Λ) (A ∪ B) W (-1))
      ((norm_pullback_apply hsurj f₀).trans hf₀) (fun z ↦ by
        have h2 := GroupElement.place_shiftMatrix_eq (ω := 1)
          (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩) hW (z := z.toMul) (ψ := J f₀) fun g ↦ by
            rw [hJinv, one_mul]
        rw [one_smul] at h2
        simpa using h2)
      (ε := fun _ ↦ lineBound (p.append q).length F.card r) fun z hz K ↦ by
        simpa using hbound z.toMul (fun h ↦ hz (Additive.toMul.injective h)) K
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
    exact h1

end AbelianDuality

end LGT

end
