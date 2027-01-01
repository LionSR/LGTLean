/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.WeakCouplingInformation

/-!
# The topological sectors of a finite abelian gauge theory at weak coupling

Let `G` be a finite abelian group and `H = Σ_e T_e - Σ_p v_p(hol_p)` on a lattice on which the
product of the fluxes of every configuration is one and every configuration of fluxes with the
product one occurs, for example on a torus. The translations by the configurations `t` without flux,
the closed 't Hooft loops, commute with `H`. Their joint eigenspaces are the *sectors*
`ψ(t g) = η(t) ψ(g)`, `η` a character (`LGT.AbelianDuality.sector`). Let the theory be weakly
coupled (`LGT.AbelianDuality.IsWeaklyCoupled`), and let `δ = Δ k / (k + 1)`.

* Every sector has a unique ground state, with the gap `2 δ`
  (`LGT.AbelianDuality.IsWeaklyCoupled.exists_isSectorGroundState`).
* Operators on a region far from two paths have nearly the same expectation value in the ground
  states of two sectors (`LGT.AbelianDuality.IsWeaklyCoupled.norm_expectation_sub_le_of_sectors`),
  and vanishing matrix elements between two sectors if the region avoids a loop with different
  eigenvalues (`LGT.AbelianDuality.inner_eq_zero_of_sector`).
* The energies of two sectors are close
  (`LGT.AbelianDuality.IsWeaklyCoupled.abs_energy_sub_le`).
* All other gauge-invariant energies are at least `2 δ` above one of these
  (`LGT.AbelianDuality.mem_span_or_le_of_sectors`).

*Proof.* The functions of the sector `η` are `η(g) f(Φ(g))`, with `f` a function on the fluxes with
the product one. On `f` the Hamiltonian is the dual one with a phase at each link. It extends to all
functions of the fluxes as a weak perturbation of a product vacuum that conserves the product of the
fluxes. Its ground state is neutral, and a neutral configuration other than the vacuum has two
excited plaquettes. The phases may be put on any two paths around the torus, so a local operator
does not see them. The paper version, for the torus, is `docs/conjectures/torus_degeneracy.md`.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AbelianDuality

variable {V E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] {G : Type*}
  [CommGroup G] [Fintype G] [DecidableEq G] {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

/-- **A topological sector**: the wave functions with `ψ(t g) = η(t) ψ(g)` for all configurations
`t` without flux. -/
def sector (η : (E → G) →* ℂ) : Submodule ℂ (EuclideanSpace ℂ (Config fun _ : E ↦ G)) where
  carrier := {ψ | ∀ t : E → G, flux plaq t = 1 → ∀ g : E → G, ψ (t * g) = η t * ψ g}
  add_mem' {ψ φ} hψ hφ t ht g := by
    rw [PiLp.add_apply, PiLp.add_apply, hψ t ht, hφ t ht, mul_add]
  zero_mem' t _ g := by simp
  smul_mem' a ψ hψ t ht g := by
    rw [PiLp.smul_apply, PiLp.smul_apply, hψ t ht, smul_eq_mul, smul_eq_mul]
    ring

/-- The Hamiltonian `Σ_e T_e - Σ_p v_p(hol_p)`. -/
def fluxHamiltonian (c : G → ℂ) (v : P → G → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Config fun _ : E ↦ G)) :=
  GroupElement.hilbertHamiltonian c fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ)

/-- `Ω` is the only ground state in the sector of `η`, with the energy `E₀` and a gap `δ`. -/
structure IsSectorGroundState (c : G → ℂ) (v : P → G → ℝ) (η : (E → G) →* ℂ) (δ E₀ : ℝ)
    (Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)) : Prop where
  /-- The vector is normalized. -/
  norm_eq : ‖Ω‖ = 1
  /-- The vector is in the sector. -/
  mem : Ω ∈ sector plaq η
  /-- The energy. -/
  eigen : fluxHamiltonian plaq c v Ω = (E₀ : ℂ) • Ω
  /-- The other energies in the sector. -/
  gap : ∀ ψ ∈ sector plaq η, ψ ≠ 0 → ∀ μ : ℂ, fluxHamiltonian plaq c v ψ = μ • ψ →
    ((∃ a : ℂ, ψ = a • Ω) ∧ μ = E₀) ∨ ∃ s : ℝ, μ = s ∧ E₀ + δ ≤ s

variable {plaq} {c : G → ℂ} {v : P → G → ℝ} {Δ : ℝ} {k D : ℕ}

omit [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- The sector depends on the character of the configurations without flux only. -/
theorem sector_congr {η η' : (E → G) →* ℂ} (h : ∀ t, flux plaq t = 1 → η' t = η t) :
    sector plaq η' = sector plaq η := by
  ext ψ
  exact forall₂_congr fun t ht ↦ by rw [h t ht]

omit [DecidableEq P] [DecidableEq G] in
theorem IsSectorGroundState.congr {η η' : (E → G) →* ℂ} (h : ∀ t, flux plaq t = 1 → η' t = η t)
    {δ E₀ : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω) : IsSectorGroundState plaq c v η' δ E₀ Ω where
  norm_eq := hΩ.norm_eq
  mem := (sector_congr h).symm ▸ hΩ.mem
  eigen := hΩ.eigen
  gap ψ hψ := hΩ.gap ψ (sector_congr h ▸ hψ)

omit [DecidableEq P] [DecidableEq G] in
/-- The ground state of a sector is unique up to a phase. -/
theorem IsSectorGroundState.eq_smul {η : (E → G) →* ℂ} {δ δ' E₀ E₁ : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    {Ω Ω₁ : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω) (hΩ₁ : IsSectorGroundState plaq c v η δ' E₁ Ω₁) :
    E₀ = E₁ ∧ ∃ a : ℂ, ‖a‖ = 1 ∧ Ω = a • Ω₁ := by
  have h0 {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (h : ‖ψ‖ = 1) : ψ ≠ 0 := fun h1 ↦ by
    rw [h1, norm_zero] at h; exact zero_ne_one h
  rcases hΩ₁.gap Ω hΩ.mem (h0 hΩ.norm_eq) _ hΩ.eigen with ⟨⟨a, ha⟩, h1⟩ | ⟨s, hs, h1⟩
  · refine ⟨Complex.ofReal_inj.1 h1, a, ?_, ha⟩
    have h2 := hΩ.norm_eq
    rwa [ha, norm_smul, hΩ₁.norm_eq, mul_one] at h2
  · rcases hΩ.gap Ω₁ hΩ₁.mem (h0 hΩ₁.norm_eq) _ hΩ₁.eigen with ⟨-, h2⟩ | ⟨s', hs', h2⟩
    · have := Complex.ofReal_inj.1 h2
      have := Complex.ofReal_inj.1 hs
      linarith
    · have := Complex.ofReal_inj.1 hs'
      have := Complex.ofReal_inj.1 hs
      linarith

/-! ### The neutral ground state of the dual model -/

/-- **The ground state of the dual model with phases is neutral**, if every configuration has the
total flux one, and the other neutral energies have twice the gap, since a neutral configuration
other than the vacuum has at least two excited plaquettes. -/
theorem IsWeaklyCoupled.exists_ground_neutral (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1) {η : (E → G) →* ℂ} (hη : ∀ g, ‖η g‖ = 1) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)), ‖f‖ = 1 ∧
      IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a) (phasedTerm plaq η c)) E₀
        (Δ * k / (k + 1)) ∧
      groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq η c)) E₀ = Submodule.span ℂ {f} ∧
      (∀ u : P → G, ∏ p, u p ≠ 1 → f u = 0) ∧
      ∀ φ : EuclideanSpace ℂ (Config fun _ : P ↦ G), φ ≠ 0 →
        (∀ u : P → G, ∏ p, u p ≠ 1 → φ u = 0) → ∀ μ : ℂ,
        toEuclideanLin (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
          (phasedTerm plaq η c)) φ = μ • φ →
        μ = E₀ ∨ ∃ s : ℝ, μ = s ∧ E₀ + 2 * (Δ * k / (k + 1)) ≤ s := by
  classical
  let Ψ : Interaction (fun _ : P ↦ G) (plaquettesAt plaq) :=
    ⟨phasedTerm plaq η c, fun e ↦ dualTerm_mem plaq _ e⟩
  have hΨ : ProductVacuum.IsWeakPerturbationL2 (fun _ ↦ 1) (fun p a ↦ v p 1 - v p a) Ψ Δ
      (termBound Δ k D) k D := ⟨hw.isWeakCoupling, hw.norm_phasedTerm_le hη⟩
  obtain ⟨E₀, ψ, hD⟩ := hΨ.exists_isDressedVacuum
    (q := fun u : Config (fun _ : P ↦ G) ↦ Additive.ofMul (∏ p, u p)) (fun x y hxy ↦ by
      rw [← ofMul_mul, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun p _ ↦ ?_)
      simp only [ProductVacuum.join]
      split_ifs with h
      · rw [h, one_mul]
      · rw [(hxy p).resolve_left h, mul_one]) (fun e x y hxy ↦ by
      refine congrArg _ ?_
      by_contra hne
      refine hxy ?_
      change (∑ h, (c h * η (Pi.mulSingle e h)) •
        translation (flux plaq (Pi.mulSingle e h))) x y = 0
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      rw [Matrix.smul_apply, translation, of_apply, ite_eq_right, smul_zero]
      intro h1
      refine hne ?_
      rw [h1]
      simp only [Pi.mul_apply, Pi.inv_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        hprod, inv_one, one_mul])
  have hH : (diagonal (fun x : Config (fun _ : P ↦ G) ↦
      (ProductVacuum.energy (fun p a ↦ v p 1 - v p a) x : ℂ)) + Ψ.hamiltonian).IsHermitian :=
    ProductVacuum.isHermitian_twistHamiltonian (isHermitian_phasedTerm plaq hη hw.inv)
  obtain ⟨h1, h2⟩ := hD.isGapped hH
  have hψ : WithLp.toLp 2 ψ ≠ 0 := fun h0 ↦ hD.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  rw [← hw.gap_eq] at h1
  refine ⟨E₀.re, (‖WithLp.toLp 2 ψ‖ : ℂ)⁻¹ • WithLp.toLp 2 ψ, norm_smul_inv_norm hψ, h1, ?_, ?_, ?_⟩
  · refine h2.trans ?_
    rw [Submodule.span_singleton_smul_eq]
    exact isUnit_iff_ne_zero.2 (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hψ))
  · intro u hu
    rw [PiLp.smul_apply]
    exact (congrArg _ (hD.neutral u fun h ↦ hu (ofMul_eq_zero.1 h))).trans (smul_zero _)
  · intro φ hφ0 hφ μ hμ
    by_cases hne : μ = E₀
    · exact .inl (hne.trans (hD.ofReal_re hH).symm)
    · right
      have h3 : Module.End.HasEigenvalue (toEuclideanLin (diagonal (fun x : Config (fun _ : P ↦ G) ↦
          (ProductVacuum.energy (fun p a ↦ v p 1 - v p a) x : ℂ)) + Ψ.hamiltonian)) μ :=
        Module.End.hasEigenvalue_of_hasEigenvector (x := φ)
          ⟨Module.End.mem_eigenspace_iff.2 hμ, hφ0⟩
      have h4 : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.1
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).conj_eigenvalue_eq_self h3)
      refine ⟨μ.re, h4.symm, ?_⟩
      have h5 := hD.charge_gap 0 2 (fun x hx hx1 ↦ ?_) μ (WithLp.ofLp φ)
        (fun h ↦ hφ0 ((WithLp.ofLp_eq_zero 2).1 h)) (congrArg WithLp.ofLp hμ)
        (fun u hu ↦ hφ u fun h ↦ hu (ofMul_eq_zero.2 h)) hne
      · rw [← hw.gap_eq] at h5
        push_cast at h5
        linarith
      · by_contra! h6
        have hx' : ∏ p, x p = 1 := ofMul_eq_zero.1 hx
        obtain ⟨p, hp⟩ : ∃ p, x p ≠ 1 := by
          by_contra! h7
          exact hx1 (funext h7)
        refine hp ?_
        rw [← hx']
        refine (Finset.prod_eq_single p (fun p' _ hp' ↦ ?_) fun h ↦
          (h (Finset.mem_univ p)).elim).symm
        by_contra h7
        have h8 := (Finset.card_le_one.1 (Nat.lt_succ_iff.1 h6)) p'
          ((ProductVacuum.mem_excited _).2 h7) p ((ProductVacuum.mem_excited _).2 hp)
        exact hp' h8

/-! ### The ground state of a sector -/

/-- The ground state of a sector is the image of the neutral ground state of the dual model. -/
private theorem IsWeaklyCoupled.exists_phasedPullback (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1)
    (hrange : ∀ u : P → G, ∏ p, u p = 1 → ∃ g : E → G, flux plaq g = u) {η : (E → G) →* ℂ}
    (hη : ∀ g, ‖η g‖ = 1) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)), ‖f‖ = 1 ∧
      IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq (conjChar η) c)) E₀ (Δ * k / (k + 1)) ∧
      groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq (conjChar η) c)) E₀ = Submodule.span ℂ {f} ∧
      IsSectorGroundState plaq c v η (2 * (Δ * k / (k + 1))) (E₀ - ∑ p, v p 1)
        (phasedPullback plaq η f) := by
  classical
  have hη0 (g) : η g ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero)
  obtain ⟨E₀, f, hf, hgap, hline, hneut, hgap2⟩ := hw.exists_ground_neutral hprod
    (η := conjChar η) fun g ↦ (RCLike.norm_conj _).trans (hη g)
  have hout {f : EuclideanSpace ℂ (Config fun _ : P ↦ G)}
      (hf : ∀ u : P → G, ∏ p, u p ≠ 1 → f u = 0)
      (u : P → G) (hu : u ∉ Set.range (flux (G := G) plaq)) : f u = 0 :=
    hf u fun h ↦ hu (hrange u h)
  have hnorm (ψ) : ‖phasedPullback plaq η ψ‖ =
      ‖toEuclideanLin (pullback (flux (G := G) plaq)) ψ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [phasedPullback_apply, norm_mul, hη, one_mul]
  have hEf := mem_groundSpace_iff.1 (hline ▸ Submodule.mem_span_singleton_self f)
  have hκ : (((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have h1 : (0 : ℝ) < fibreCard (flux (G := G) plaq) := by exact_mod_cast fibreCard_pos _
    exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 h1)).ne'
  refine ⟨E₀, f, hf, hgap, hline, ⟨?_, fun t ht g ↦ ?_, ?_, fun ψ hψ hψ0 μ hμ ↦ ?_⟩⟩
  · rw [hnorm, norm_pullback_apply_of_support (hout hneut), hf]
  · rw [phasedPullback_apply, phasedPullback_apply, pullback_apply, pullback_apply, map_mul η,
      map_mul (flux (G := G) plaq), ht, one_mul, mul_assoc]
  · rw [fluxHamiltonian, hilbertHamiltonian_phasedPullback plaq hη, hEf, ← sub_smul, map_smul,
      Complex.ofReal_sub, Complex.ofReal_sum]
  · -- a vector of the sector is the image of a neutral function
    set φ : EuclideanSpace ℂ (Config fun _ : P ↦ G) := WithLp.toLp 2 fun u ↦
      if h : ∃ g : E → G, flux plaq g = u then
        (((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ)⁻¹ *
          ((η h.choose)⁻¹ * ψ h.choose) else 0 with hφ
    have hφn (u : P → G) (hu : ∏ p, u p ≠ 1) : φ u = 0 :=
      dite_eq_right fun ⟨g, hg⟩ ↦ hu (hg ▸ hprod g)
    have hψφ : ψ = phasedPullback plaq η φ := by
      ext g
      have h : ∃ g' : E → G, flux plaq g' = flux plaq g := ⟨g, rfl⟩
      have h1 : φ (flux plaq g) = (((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ)⁻¹ *
          ((η h.choose)⁻¹ * ψ h.choose) := dite_eq_left h
      rw [phasedPullback_apply, pullback_apply, h1, mul_inv_cancel_left₀ hκ]
      have h2 := hψ (g * h.choose⁻¹) (by rw [map_mul, map_inv, h.choose_spec, mul_inv_cancel])
        h.choose
      rw [inv_mul_cancel_right] at h2
      have h3 : η g = η (g * h.choose⁻¹) * η h.choose := by rw [← map_mul, inv_mul_cancel_right]
      rw [h2, h3, mul_assoc, mul_inv_cancel_left₀ (hη0 _)]
    have hφ0 : φ ≠ 0 := fun h ↦ hψ0 (by rw [hψφ, h, map_zero])
    have hinj {χ : EuclideanSpace ℂ (Config fun _ : P ↦ G)}
        (hχ : ∀ u : P → G, ∏ p, u p ≠ 1 → χ u = 0) (h : phasedPullback plaq η χ = 0) : χ = 0 := by
      rw [← norm_eq_zero, ← norm_pullback_apply_of_support (hout hχ), ← hnorm, h, norm_zero]
    set H := ProductVacuum.twistHamiltonian (X := fun _ : P ↦ G) (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq (conjChar η) c) with hH
    set V₀ : ℝ := ∑ p, v p 1 with hV₀
    -- the neutral part of the difference vanishes
    have hHn (u : P → G) (hu : ∏ p, u p ≠ 1) : toEuclideanLin H φ u = 0 := by
      change (H *ᵥ WithLp.ofLp φ) u = 0
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h : ∏ p, w p = ∏ p, u p
      · exact mul_eq_zero_of_right _ (hφn w (h ▸ hu))
      · refine mul_eq_zero_of_left ?_ _
        change H u w = 0
        rw [hH, ProductVacuum.twistHamiltonian, Matrix.add_apply,
          diagonal_apply_ne _ fun h1 ↦ h (by rw [h1]), zero_add,
          Matrix.sum_apply]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [phasedTerm, dualTerm, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [Matrix.smul_apply, translation, of_apply, ite_eq_right, smul_zero]
        intro h1
        refine h ?_
        rw [h1]
        simp only [Pi.mul_apply, Pi.inv_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
          hprod, inv_one, one_mul]
    rw [hψφ, fluxHamiltonian, hilbertHamiltonian_phasedPullback plaq hη, ← map_smul, ← sub_eq_zero,
      ← map_sub] at hμ
    have h1 : toEuclideanLin H φ = (μ + V₀) • φ := by
      have h2 := hinj (fun u hu ↦ by
        rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, hφn u hu, ← hH,
          hHn u hu]
        simp) hμ
      rw [← Complex.ofReal_sum, sub_sub, ← add_smul, sub_eq_zero] at h2
      rw [← hH] at h2
      rw [h2, add_comm]
    rcases hgap2 φ hφ0 hφn _ h1 with h3 | ⟨s, hs, h3⟩
    · left
      have h4 : φ ∈ groundSpace H E₀ := mem_groundSpace_iff.2 (h1.trans (by rw [h3]))
      rw [hline] at h4
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h4
      refine ⟨⟨a, by rw [hψφ, ← ha, map_smul]⟩, ?_⟩
      rw [Complex.ofReal_sub, ← h3, add_sub_cancel_right]
    · refine .inr ⟨s - V₀, ?_, by linarith⟩
      rw [Complex.ofReal_sub, ← hs, add_sub_cancel_right]

omit [DecidableEq P] [DecidableEq G] in
/-- **The ground state of a topological sector at weak coupling.** Let the product of the fluxes of
every configuration be one, and let every configuration of fluxes with the product one occur. If the
theory is weakly coupled, every sector has a unique ground state, with the gap `2 Δ k / (k + 1)`. -/
theorem IsWeaklyCoupled.exists_isSectorGroundState (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1)
    (hrange : ∀ u : P → G, ∏ p, u p = 1 → ∃ g : E → G, flux plaq g = u) {η : (E → G) →* ℂ}
    (hη : ∀ g, ‖η g‖ = 1) :
    ∃ E₀ Ω, IsSectorGroundState plaq c v η (2 * (Δ * k / (k + 1))) E₀ Ω := by
  classical
  obtain ⟨E₀, f, -, -, -, h⟩ := hw.exists_phasedPullback hprod hrange hη
  exact ⟨_, _, h⟩

/-! ### Two sectors look the same on a region -/

variable (plaq) in
/-- The characters `η` and `η'` of the configurations without flux have representatives that are
trivial outside a set of at most `l` links, disjoint from `B` and at a distance of at least `r`
from a set of at most `n` plaquettes that contains those with a link in `B`. On a torus the set of
links is a union of two paths around it. -/
def HasDistantPaths (dist : P → P → ℕ) (η η' : (E → G) →* ℂ) (B : Finset E) (l n r : ℕ) : Prop :=
  ∃ (η₁ η₁' : (E → G) →* ℂ) (γ : Finset E) (F : Finset P),
    ((∀ g, ‖η₁ g‖ = 1) ∧ ∀ g, ‖η₁' g‖ = 1) ∧
    (∀ t, flux plaq t = 1 → η₁ t = η t ∧ η₁' t = η' t) ∧
    (∀ e ∉ γ, ∀ a, η₁ (Pi.mulSingle e a) = 1 ∧ η₁' (Pi.mulSingle e a) = 1) ∧
    Disjoint γ B ∧ (∀ p ∉ F, Disjoint (plaq p).2.links B) ∧ γ.card ≤ l ∧ F.card ≤ n ∧
    ∀ e ∈ γ, ∀ p ∈ plaquettesAt plaq e, ∀ p' ∈ F, r ≤ dist p p'

omit [Fintype E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- A character that is trivial on the links of `B` is trivial on the configurations on `B`. -/
theorem character_eq_one [Finite E] {η : (E → G) →* ℂ} {B : Finset E}
    (h : ∀ e ∈ B, ∀ a, η (Pi.mulSingle e a) = 1) {t : E → G} (ht : ∀ e ∉ B, t e = 1) :
    η t = 1 := by
  have _ := Fintype.ofFinite E
  rw [← Finset.univ_prod_mulSingle t, map_prod]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  by_cases he : e ∈ B
  · exact h e he _
  · rw [ht e he, Pi.mulSingle_one, map_one]

/-- The expectation value in the ground state of a sector, in the dual model with the phases of a
representative that is trivial on `B`. -/
private theorem IsWeaklyCoupled.exists_expectation_eq (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1)
    (hrange : ∀ u : P → G, ∏ p, u p = 1 → ∃ g : E → G, flux plaq g = u) {η η₁ : (E → G) →* ℂ}
    (hη₁ : ∀ g, ‖η₁ g‖ = 1) (h₁ : ∀ t, flux plaq t = 1 → η₁ t = η t) {B : Finset E}
    (hB : ∀ e ∈ B, ∀ a, η₁ (Pi.mulSingle e a) = 1)
    {A : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ}
    (hA : ∀ y z, A y z ≠ 0 → ∀ e ∉ B, y e = z e) {δ E₀ : ℝ} (hδ : 0 < δ)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω) :
    ∃ (E₁ : ℝ) (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)), ‖f‖ = 1 ∧
      IsGapped (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq (conjChar η₁) c)) E₁ (Δ * k / (k + 1)) ∧
      groundSpace (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
        (phasedTerm plaq (conjChar η₁) c)) E₁ = Submodule.span ℂ {f} ∧
      ⟪Ω, toEuclideanLin A Ω⟫_ℂ = ⟪f, toEuclideanLin
        ((pullback (flux (G := G) plaq))ᴴ * A * pullback (flux (G := G) plaq)) f⟫_ℂ := by
  obtain ⟨E₁, f, hf, hgap, hline, hS⟩ := hw.exists_phasedPullback hprod hrange hη₁
  have hδ' : 0 < 2 * (Δ * k / (k + 1)) := by
    have h1 : (0 : ℝ) < k := by exact_mod_cast (by have := hw.two_le_left; omega : 0 < k)
    have := hw.pos
    positivity
  obtain ⟨-, a, ha, rfl⟩ := IsSectorGroundState.eq_smul hδ hδ' (hΩ.congr h₁) hS
  refine ⟨E₁, f, hf, hgap, hline, ?_⟩
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ha, ← inner_pullback_mul]
  simp only [one_pow, Complex.ofReal_one, one_mul]
  have h2 : toEuclideanLin A (phasedPullback plaq η₁ f) = toEuclideanLin (diagonal η₁)
      (toEuclideanLin A (toEuclideanLin (pullback (flux (G := G) plaq)) f)) := by
    ext y
    refine Eq.trans ?_ (mulVec_diagonal _ _ _).symm
    change ∑ z, A y z * phasedPullback plaq η₁ f z = η₁ y * ∑ z, A y z * _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [phasedPullback_apply]
    by_cases h : A y z = 0
    · rw [h, zero_mul, zero_mul, mul_zero]
    · have h3 : η₁ y = η₁ z := by
        have h4 : η₁ (y * z⁻¹) = 1 := character_eq_one hB fun e he ↦ by
          rw [Pi.mul_apply, Pi.inv_apply, hA y z h e he, mul_inv_cancel]
        rw [← one_mul (η₁ z), ← h4, ← map_mul, inv_mul_cancel_right]
      rw [h3]
      exact mul_left_comm _ _ _
  rw [h2, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h4 (χ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) :
      toEuclideanLin (diagonal η₁) χ y = η₁ y * χ y := mulVec_diagonal _ _ _
  have h5 : η₁ y * (starRingEnd ℂ) (η₁ y) = 1 := twist_mul_conj hη₁ y
  rw [phasedPullback_apply, h4, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    mul_mul_mul_comm, h5, one_mul]

omit [DecidableEq P] in
/-- **Two sectors cannot be distinguished on a region that is far from two paths.** The expectation
values of an operator `A` on the links of `B` in the ground states of two sectors differ by at most
`8 l (1 + n r) e^{-r/2} ‖A‖` (`LGT.AbelianDuality.lineBound`). -/
theorem IsWeaklyCoupled.norm_expectation_sub_le_of_sectors (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1)
    (hrange : ∀ u : P → G, ∏ p, u p = 1 → ∃ g : E → G, flux plaq g = u)
    {dist : P → P → ℕ} (hd0 : ∀ p, dist p p = 0)
    (hd1 : ∀ p e, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ plaquettesAt plaq e,
      dist p p₁ ≤ dist p p₂ + 1) {η η' : (E → G) →* ℂ} {B : Finset E} {l n r : ℕ} (hr : 0 < r)
    (hfar : HasDistantPaths plaq dist η η' B l n r)
    {A : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ}
    (hA : ∀ y z, A y z ≠ 0 → ∀ e ∉ B, y e = z e)
    (hAs : ∀ s : E → G, (∀ e ∈ B, s e = 1) → ∀ y z, A (s * y) (s * z) = A y z)
    {δ E₀ E₀' : ℝ} (hδ : 0 < δ) {Ω Ω' : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω)
    (hΩ' : IsSectorGroundState plaq c v η' δ E₀' Ω') :
    ‖⟪Ω', toEuclideanLin A Ω'⟫_ℂ - ⟪Ω, toEuclideanLin A Ω⟫_ℂ‖ ≤ lineBound l n r * ‖A‖ := by
  classical
  obtain ⟨η₁, η₁', γ, F, ⟨hn, hn'⟩, hflat, htriv, hγB, hF, hl, hnF, hdist⟩ := hfar
  have hγ {e} (he : e ∈ B) : e ∉ γ := fun h ↦ Finset.disjoint_left.1 hγB h he
  obtain ⟨E₁, f, hf, hgap, hline, h1⟩ := hw.exists_expectation_eq hprod hrange hn
    (fun t ht ↦ (hflat t ht).1) (fun e he a ↦ (htriv e (hγ he) a).1) hA hδ hΩ
  obtain ⟨E₂, f', hf', hgap', hline', h2⟩ := hw.exists_expectation_eq hprod hrange hn'
    (fun t ht ↦ (hflat t ht).2) (fun e he a ↦ (htriv e (hγ he) a).2) hA hδ hΩ'
  rw [h1, h2]
  refine (norm_expectation_sub_le_of_phases hw (η := conjChar η₁) (η' := conjChar η₁') (γ := γ)
    (fun g ↦ (RCLike.norm_conj _).trans (hn g)) (fun g ↦ (RCLike.norm_conj _).trans (hn' g))
    (fun e he a ↦ by
      change (starRingEnd ℂ) _ = (starRingEnd ℂ) _
      rw [(htriv e he a).1, (htriv e he a).2]) hf hf' hline hgap hline' hgap' (F := F)
    (fun u w h p hp ↦ by
      obtain ⟨y, z, rfl, rfl, h3⟩ := exists_of_compress_ne_zero h
      rw [flux_apply, flux_apply]
      refine (plaq p).2.holonomy_congr fun e he ↦ hA y z h3 e
        (Finset.disjoint_left.1 (hF p hp) ?_)
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 he)
    (fun e he a u w ↦ by
      by_cases heB : e ∈ B
      · have h5 : flux plaq (Pi.mulSingle e a) = 1 := funext fun p ↦ by
          refine flux_mulSingle_eq_one plaq (fun h ↦ ?_) a
          have h6 := (Finset.mem_filter.1 h).2
          by_cases hp : p ∈ F
          · exact he p hp h6
          · exact Finset.disjoint_left.1 (hF p hp) h6 heB
        rw [h5, one_mul, one_mul]
      · refine compress_translate (hAs _ fun e' he' ↦ ?_) u w
        have h5 : e' ≠ e := fun h ↦ heB (h ▸ he')
        exact Pi.mulSingle_eq_of_ne (M := fun _ : E ↦ G) h5 a) hd0 hd1 hr hdist).trans ?_
  have hl' : (γ.card : ℝ) ≤ l := by exact_mod_cast hl
  have hnF' : (F.card : ℝ) ≤ n := by exact_mod_cast hnF
  rw [lineBound]
  have := norm_compress_le (Φ := flux (G := G) plaq) A
  gcongr

/-! ### The energies -/

omit [DecidableEq P] [DecidableEq G] in
/-- **The energies of two sectors are close.** The Hamiltonian is a sum of terms on one link, of
norm at most `Σ_h |c(h)|`, and of terms on one plaquette, of norm at most `w`. If each of these sets
of links is far from two paths, the energies differ by at most the number of the terms times their
norm times `8 l (1 + n r) e^{-r/2}`. -/
theorem IsWeaklyCoupled.abs_energy_sub_le (hw : IsWeaklyCoupled plaq c v Δ k D)
    (hprod : ∀ g : E → G, ∏ p, flux plaq g p = 1)
    (hrange : ∀ u : P → G, ∏ p, u p = 1 → ∃ g : E → G, flux plaq g = u)
    {dist : P → P → ℕ} (hd0 : ∀ p, dist p p = 0)
    (hd1 : ∀ p e, ∀ p₁ ∈ plaquettesAt plaq e, ∀ p₂ ∈ plaquettesAt plaq e,
      dist p p₁ ≤ dist p p₂ + 1) {η η' : (E → G) →* ℂ} {l n r : ℕ} (hr : 0 < r)
    (hlink : ∀ e, HasDistantPaths plaq dist η η' {e} l n r)
    (hplaq : ∀ p, HasDistantPaths plaq dist η η' (plaq p).2.links l n r) {w : ℝ}
    (hv : ∀ p a, |v p a| ≤ w) {δ E₀ E₀' : ℝ} (hδ : 0 < δ)
    {Ω Ω' : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω)
    (hΩ' : IsSectorGroundState plaq c v η' δ E₀' Ω') :
    |E₀' - E₀| ≤ (Fintype.card E * ∑ h, ‖c h‖ + Fintype.card P * w) * lineBound l n r := by
  classical
  let T (e : E) : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ :=
    ∑ h, c h • translation (Pi.mulSingle e h)
  let U (p : P) : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ :=
    diagonal fun g ↦ (v p ((plaq p).2.holonomy g) : ℂ)
  have hsum (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) : fluxHamiltonian plaq c v ψ =
      ∑ e, toEuclideanLin (T e) ψ - ∑ p, toEuclideanLin (U p) ψ := by
    ext g
    rw [fluxHamiltonian, GroupElement.hilbertHamiltonian_apply, PiLp.sub_apply, WithLp.ofLp_sum,
      WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [T]
      rw [map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, PiLp.smul_apply, translation_apply, smul_eq_mul,
        Pi.mulSingle_inv]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact (mulVec_diagonal (fun g : E → G ↦ (v p ((plaq p).2.holonomy g) : ℂ))
        (WithLp.ofLp ψ) g).symm
  have henergy {η : (E → G) →* ℂ} {E₀ : ℝ} {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
      (hΩ : IsSectorGroundState plaq c v η δ E₀ Ω) : (E₀ : ℂ) =
        ∑ e, ⟪Ω, toEuclideanLin (T e) Ω⟫_ℂ - ∑ p, ⟪Ω, toEuclideanLin (U p) Ω⟫_ℂ := by
    rw [← inner_sum, ← inner_sum, ← inner_sub_right, ← hsum, hΩ.eigen, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ.norm_eq]
    simp
  have hT (e : E) : ‖⟪Ω', toEuclideanLin (T e) Ω'⟫_ℂ - ⟪Ω, toEuclideanLin (T e) Ω⟫_ℂ‖ ≤
      (∑ h, ‖c h‖) * lineBound l n r := by
    have h1 : ‖T e‖ ≤ ∑ h, ‖c h‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦
      (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_translation_le _)))
    refine (hw.norm_expectation_sub_le_of_sectors hprod hrange hd0 hd1 hr (hlink e)
      (fun y z hyz e' he' ↦ ?_) (fun s _ y z ↦ ?_) hδ hΩ hΩ').trans ?_
    · obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
        simpa only [T, Matrix.sum_apply] using hyz)
      rw [Matrix.smul_apply, translation, of_apply] at hh
      have h2 : z = (Pi.mulSingle e h)⁻¹ * y := by
        by_contra h2
        rw [ite_eq_right h2, smul_zero] at hh
        exact hh rfl
      have h3 : e' ≠ e := fun h ↦ he' (Finset.mem_singleton.2 h)
      rw [h2, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne (M := fun _ : E ↦ G) h3, inv_one,
        one_mul]
    · simp only [T, Matrix.sum_apply, Matrix.smul_apply, translation, of_apply]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [mul_left_comm _ s, mul_right_inj]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (lineBound_nonneg _ _ _)
  have hU (p : P) : ‖⟪Ω', toEuclideanLin (U p) Ω'⟫_ℂ - ⟪Ω, toEuclideanLin (U p) Ω⟫_ℂ‖ ≤
      w * lineBound l n r := by
    have h1 : ‖U p‖ ≤ w := by
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hv p 1))).2 fun g ↦ ?_
      rw [Complex.norm_real]
      exact hv p _
    refine (hw.norm_expectation_sub_le_of_sectors hprod hrange hd0 hd1 hr (hplaq p)
      (fun y z hyz e' he' ↦ ?_) (fun s hs y z ↦ ?_) hδ hΩ hΩ').trans ?_
    · by_contra h2
      exact hyz (diagonal_apply_ne _ fun h3 ↦ h2 (congrFun h3 e'))
    · by_cases h2 : y = z
      · subst h2
        simp only [U, diagonal_apply_eq]
        rw [Lattice.Path.holonomy_mul, holonomy_eq_one_of_links _ hs, one_mul]
      · simp only [U]
        rw [diagonal_apply_ne _ h2, diagonal_apply_ne _ fun h3 ↦ h2 (mul_left_cancel h3)]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (lineBound_nonneg _ _ _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, henergy hΩ, henergy hΩ',
    sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT e)) ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ hU p))).trans (le_of_eq ?_))
  rw [nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Finset.card_univ]
  ring

/-! ### Different sectors -/

omit [Fintype P] [DecidableEq P] in
/-- **An operator that commutes with a 't Hooft loop does not connect sectors in which the loop has
different eigenvalues.** Here `t` is a configuration without flux, and `A` commutes with the
translation by `t`, for example an operator on links on which `t` is one. -/
theorem inner_eq_zero_of_sector {η η' : (E → G) →* ℂ} (hη : ∀ g, ‖η g‖ = 1) {t : E → G}
    (ht : flux plaq t = 1) (hne : η' t ≠ η t)
    {A : Matrix (Config fun _ : E ↦ G) (Config fun _ : E ↦ G) ℂ}
    (hA : ∀ y z, A (t * y) (t * z) = A y z) {ψ φ : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hψ : ψ ∈ sector plaq η) (hφ : φ ∈ sector plaq η') : ⟪ψ, toEuclideanLin A φ⟫_ℂ = 0 := by
  classical
  have h1 : ⟪ψ, toEuclideanLin A φ⟫_ℂ = star (η t) * η' t * ⟪ψ, toEuclideanLin A φ⟫_ℂ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun y ↦ ?_).symm
    have h2 : toEuclideanLin A φ (t * y) = η' t * toEuclideanLin A φ y := by
      change ∑ z, A (t * y) z * φ z = η' t * ∑ z, A y z * φ z
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun z ↦ ?_).symm
      rw [Equiv.coe_mulLeft, hA, hφ t ht]
      exact mul_left_comm _ _ _
    rw [Equiv.coe_mulLeft, RCLike.inner_apply, RCLike.inner_apply, h2, hψ t ht, map_mul,
      Complex.star_def]
    ring
  by_contra h0
  have h2 : star (η t) * η' t = 1 := (mul_eq_right₀ h0).1 h1.symm
  refine hne ?_
  have h3 := twist_mul_conj hη t
  rw [← mul_one (η' t), ← h3, mul_left_comm, mul_comm (η' t), h2, mul_one]

omit [DecidableEq P] [DecidableEq G] in
/-- The Hamiltonian commutes with the translations by the configurations without flux. -/
theorem fluxHamiltonian_translate {t : E → G} (ht : flux plaq t = 1)
    {ψ φ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (h : ∀ g : E → G, φ g = ψ (t * g))
    (g : E → G) : fluxHamiltonian plaq c v φ g = fluxHamiltonian plaq c v ψ (t * g) := by
  rw [fluxHamiltonian, GroupElement.hilbertHamiltonian_apply,
    GroupElement.hilbertHamiltonian_apply, h]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    refine congrArg (c a * ·) ((h _).trans ?_)
    rw [mul_left_comm]
  · congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Lattice.Path.holonomy_mul, show (plaq p).2.holonomy t = 1 from congrFun ht p, one_mul]

omit [DecidableEq P] [DecidableEq G] in
/-- **There are no other low energies.** Let a finite family `η` of characters separate the
configurations without flux from the pure gauges: `Σ_x η_x(t) = 0` if `t` has no flux and is not a
pure gauge, while `η_x = 1` on the pure gauges. Let `Ω_x` be the ground states of the sectors, with
the energies `E_x` and the gap `δ`. Then every gauge-invariant eigenvector is a combination of the
`Ω_x`, or its energy is at least `E_x + δ` for some `x`. -/
theorem mem_span_or_le_of_sectors {ι : Type*} [Fintype ι] [Nonempty ι] {η : ι → (E → G) →* ℂ}
    (hpure : ∀ x (k : V → G), η x (GroupElement.gaugeAct (Λ := Λ) k 1) = 1)
    (hsep : ∀ t : E → G, flux plaq t = 1 →
      (∃ k : V → G, t = GroupElement.gaugeAct (Λ := Λ) k 1) ∨ ∑ x, η x t = 0) {δ : ℝ}
    {E₀ : ι → ℝ} {Ω : ι → EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hΩ : ∀ x, IsSectorGroundState plaq c v (η x) δ (E₀ x) (Ω x))
    {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hψ : ∀ (k : V → G) (g : E → G), ψ (GroupElement.gaugeAct (Λ := Λ) k g) = ψ g) {μ : ℂ}
    (hμ : fluxHamiltonian plaq c v ψ = μ • ψ) :
    ψ ∈ Submodule.span ℂ (Set.range Ω) ∨ ∃ (s : ℝ) (x : ι), μ = s ∧ E₀ x + δ ≤ s := by
  classical
  set flat : Finset (E → G) := Finset.univ.filter fun t ↦ flux plaq t = 1 with hflat
  have hmem {t} : t ∈ flat ↔ flux plaq t = 1 := by simp [hflat]
  let τ (t : E → G) : EuclideanSpace ℂ (Config fun _ : E ↦ G) :=
    WithLp.toLp 2 fun g ↦ ψ (t⁻¹ * g)
  let φ (x : ι) : EuclideanSpace ℂ (Config fun _ : E ↦ G) := ∑ t ∈ flat, η x t • τ t
  have hφa (x : ι) (g : E → G) : φ x g = ∑ t ∈ flat, η x t * ψ (t⁻¹ * g) := by
    simp only [φ]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  -- the parts are in the sectors
  have hsec (x : ι) : φ x ∈ sector plaq (η x) := by
    intro t ht g
    rw [hφa, hφa, Finset.mul_sum]
    refine (Finset.sum_equiv (Equiv.mulLeft t) (fun s ↦ ?_) fun s _ ↦ ?_).symm
    · rw [hmem, hmem, Equiv.coe_mulLeft, map_mul, ht, one_mul]
    · rw [Equiv.coe_mulLeft, map_mul, mul_assoc, _root_.mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]
  have hτ (t) (ht : t ∈ flat) : fluxHamiltonian plaq c v (τ t) = μ • τ t := by
    ext g
    rw [fluxHamiltonian_translate (ψ := ψ) (t := t⁻¹)
      (by rw [map_inv, hmem.1 ht, inv_one]) (fun _ ↦ rfl) g, hμ]
    rfl
  have heig (x : ι) : fluxHamiltonian plaq c v (φ x) = μ • φ x := by
    simp only [φ, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hτ t ht, smul_comm]
  -- the sum of the parts
  set pure : Finset (E → G) := flat.filter fun t ↦
    ∃ k : V → G, t = GroupElement.gaugeAct (Λ := Λ) k 1 with hpuredef
  have hsum : ∑ x, φ x = (pure.card * Fintype.card ι : ℂ) • ψ := by
    ext g
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hφa]
    rw [Finset.sum_comm, PiLp.smul_apply, smul_eq_mul]
    simp only [← Finset.sum_mul]
    have h1 (t) (ht : t ∈ flat) : (∑ x, η x t) * ψ (t⁻¹ * g) =
        if ∃ k : V → G, t = GroupElement.gaugeAct (Λ := Λ) k 1 then Fintype.card ι * ψ g
          else 0 := by
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        have h2 : (GroupElement.gaugeAct (Λ := Λ) k (1 : E → G))⁻¹ * g =
            GroupElement.gaugeAct (Λ := Λ) k⁻¹ g := by
          funext e
          simp only [GroupElement.gaugeAct, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, mul_one,
            _root_.mul_inv_rev, inv_inv]
          rw [mul_comm (k _), mul_right_comm]
        simp only [hpure, h2, hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · rw [(hsep t (hmem.1 ht)).resolve_left h, zero_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hne : (pure.card * Fintype.card ι : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (by exact_mod_cast Fintype.card_ne_zero)
    have h1 : (1 : E → G) ∈ pure := by
      refine Finset.mem_filter.2 ⟨hmem.2 (map_one _), 1, ?_⟩
      funext e
      simp [GroupElement.gaugeAct]
    exact_mod_cast (Finset.card_pos.2 ⟨1, h1⟩).ne'
  by_cases h : ∃ (s : ℝ) (x : ι), μ = s ∧ E₀ x + δ ≤ s
  · exact .inr h
  left
  have hspan (x : ι) : φ x ∈ Submodule.span ℂ (Set.range Ω) := by
    by_cases h0 : φ x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · rcases (hΩ x).gap _ (hsec x) h0 μ (heig x) with ⟨⟨a, ha⟩, -⟩ | ⟨s, hs, h1⟩
      · rw [ha]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      · exact (h ⟨s, x, hs, h1⟩).elim
  have h2 := Submodule.sum_mem _ fun x (_ : x ∈ Finset.univ) ↦ hspan x
  rw [hsum] at h2
  exact (Submodule.smul_mem_iff _ hne).1 h2

end AbelianDuality

end LGT

end
