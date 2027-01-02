/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.OneScale
import LGTLean.Examples.Z2Square.ToricCodeField
import LGTLean.Examples.Z2Square.TrivialPhase

/-!
# Exchange of the two fields of the toric code

`H(κ, b, J, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states
of the links of the `L × L` torus (`LGT.Z2.twoFieldHamiltonian`). The Hadamard matrix at every
link exchanges `X_e` and `Z_e`, and the map from the links to the links of the dual lattice
exchanges the plaquettes and the vertices.

* `LGT.Z2.dualEquiv` — both together, a linear equivalence `D` of the space of states;
  `LGT.Z2.sum_norm_sq_dualEquiv`: it preserves the norm of the wave functions, so it is unitary.
* `LGT.Z2.twoFieldHamiltonian_dualEquiv` — **the duality**:
  `H(h, J, b, κ) D = D (H(κ, b, J, h) + (h - κ) |E|)`, for every `L` and all real parameters.
* `LGT.Z2.hasTwoFieldOrder_dual_iff`, `LGT.Z2.hasUniqueGap_dual_iff` — so topological order at
  `(κ, b, J, h)` is the same as topological order at `(h, J, b, κ)`, and the same for one ground
  state with a gap.
* `LGT.Z2.exists_twoFieldOrder_axes` — **topological order on both axes**: with the critical value
  `l` of the `ℤ₂` gauge theory it holds for `h = 0`, `0 ≤ κ < l b / 2`, `J > 0`, and for `κ = 0`,
  `0 ≤ h < l J / 2`, `b > 0`.

The second axis has no gauge theory in it: for `κ = 0`, `h ≠ 0` the fluxes are conserved and the
charges move.

For the symmetry of the phase diagram see also arXiv:0804.3175, which maps the toric code in two
fields to a classical model that is self-dual for all couplings (lines 262–269). Here it is a
statement about the operators on every finite torus.

## Main definitions

* `LGT.Z2.crossingLink`, `LGT.Z2.dualFunEquiv`, `LGT.Z2.dualEquiv`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-! ### The dual lattice -/

variable (L) in
/-- The link of the dual lattice that crosses a link, with the vertices of the dual lattice named by
those of the lattice. -/
def crossingLink : ((ZMod L × ZMod L) × Bool) ≃ ((ZMod L × ZMod L) × Bool) where
  toFun e := if e.2 then ((e.1.1 - 1, e.1.2), false) else ((e.1.1, e.1.2 - 1), true)
  invFun e := if e.2 then ((e.1.1, e.1.2 + 1), false) else ((e.1.1 + 1, e.1.2), true)
  left_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp
  right_inv := by rintro ⟨⟨x, y⟩, _ | _⟩ <;> simp

open scoped symmDiff in
/-- The image of four links, in the order that is used here. -/
theorem image_four {α : Type*} [DecidableEq α] {f : α → α} (hf : Function.Injective f)
    {e₁ e₂ e₃ e₄ e₁' e₂' e₃' e₄' : α} (h₁ : f e₁ = e₁') (h₂ : f e₂ = e₂') (h₃ : f e₃ = e₃')
    (h₄ : f e₄ = e₄') : ((({e₁} ∆ {e₂}) ∆ {e₃}) ∆ {e₄} : Finset α).image f =
      (({e₃'} ∆ {e₂'}) ∆ {e₁'}) ∆ {e₄'} := by
  rw [image_symmDiff _ _ hf, image_symmDiff _ _ hf, image_symmDiff _ _ hf, image_singleton,
    image_singleton, image_singleton, image_singleton, h₁, h₂, h₃, h₄]
  have h : ∀ A B C : Finset α, (A ∆ B) ∆ C = (C ∆ B) ∆ A := fun A B C ↦ by
    rw [symmDiff_comm (A ∆ B), symmDiff_comm A, ← symmDiff_assoc]
  rw [h {e₁'}]

/-- The plaquettes become vertices. -/
theorem image_plaquetteSet (v : ZMod L × ZMod L) :
    (plaquetteSet L v).image (crossingLink L) = starSet L v := by
  obtain ⟨x, y⟩ := v
  exact image_four (crossingLink L).injective rfl
    (by change ((x + 1 - 1, y), false) = _; rw [add_sub_cancel_right])
    (by change ((x, y + 1 - 1), true) = _; rw [add_sub_cancel_right]) rfl

variable (L) in
/-- The vertex `v` becomes the plaquette with the corner `v - (1, 1)` of the dual lattice. -/
def shiftedVertex : (ZMod L × ZMod L) ≃ (ZMod L × ZMod L) := Equiv.subRight (1, 1)

/-- The links at a vertex are mapped to those of a plaquette of the dual lattice. -/
theorem image_starSet (v : ZMod L × ZMod L) :
    (starSet L v).image (crossingLink L) = plaquetteSet L (shiftedVertex L v) := by
  obtain ⟨x, y⟩ := v
  exact image_four (crossingLink L).injective
    (by change ((x - 1, y), false) = ((x - 1, y - 1 + 1), false); rw [sub_add_cancel])
    (by change ((x, y - 1), true) = ((x - 1 + 1, y - 1), true); rw [sub_add_cancel]) rfl rfl

/-! ### The equivalence -/

theorem dual_mul_dual {A B : Matrix 𝒞 𝒞 ℝ} (h : A * B = 1) :
    A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) = 1 := by
  refine (Matrix.map_mul (f := Complex.ofRealHom)).symm.trans ?_
  rw [h]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

variable (L) in
/-- **The exchange of `X` and `Z`** with the map to the dual lattice, on the wave functions. -/
def dualFunEquiv : (𝒞 → ℂ) ≃ₗ[ℂ] (𝒞 → ℂ) where
  toFun f := (QubitField.dualMatrix (crossingLink L)).map ((↑) : ℝ → ℂ) *ᵥ f
  invFun f := (QubitField.dualMatrix (crossingLink L))ᵀ.map ((↑) : ℝ → ℂ) *ᵥ f
  map_add' := Matrix.mulVec_add _
  map_smul' z f := Matrix.mulVec_smul _ z f
  left_inv f := by
    beta_reduce
    rw [Matrix.mulVec_mulVec, dual_mul_dual (QubitField.dualMatrix_transpose_mul _),
      Matrix.one_mulVec]
  right_inv f := by
    beta_reduce
    rw [Matrix.mulVec_mulVec, dual_mul_dual (QubitField.dualMatrix_mul_transpose _),
      Matrix.one_mulVec]

variable (L) in
/-- **The exchange of `X` and `Z`** with the map to the dual lattice, on the states. -/
def dualEquiv : 𝓗 ≃ₗ[ℂ] 𝓗 := (linkEquiv L).trans ((dualFunEquiv L).trans (linkEquiv L).symm)

/-- The equivalence `dualEquiv` on the wave functions is multiplication by the matrix of the
Hadamard transform at every link, combined with the map to the dual lattice. -/
theorem linkEquiv_dualEquiv (φ : 𝓗) :
    linkEquiv L (dualEquiv L φ) =
      (QubitField.dualMatrix (crossingLink L)).map ((↑) : ℝ → ℂ) *ᵥ linkEquiv L φ :=
  (linkEquiv L).apply_symm_apply _

/-- **The equivalence is unitary**: it preserves the norm of the wave functions. -/
theorem sum_norm_sq_dualEquiv (φ : 𝓗) :
    ∑ g, ‖linkFun (dualEquiv L φ) g‖ ^ 2 = ∑ g, ‖linkFun φ g‖ ^ 2 := by
  have h1 : ∀ f : 𝒞 → ℂ, ((∑ g, ‖f g‖ ^ 2 : ℝ) : ℂ) = star f ⬝ᵥ f := fun f ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  have h2 : ((QubitField.dualMatrix (crossingLink L)).map ((↑) : ℝ → ℂ))ᴴ =
      (QubitField.dualMatrix (crossingLink L))ᵀ.map ((↑) : ℝ → ℂ) := by
    ext g g'
    simp
  have h3 := linkEquiv_dualEquiv φ
  simp only [linkEquiv_apply] at h3
  have h4 : ((∑ g, ‖linkFun (dualEquiv L φ) g‖ ^ 2 : ℝ) : ℂ) =
      ((∑ g, ‖linkFun φ g‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h1, h3, Matrix.star_mulVec, h2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      dual_mul_dual (QubitField.dualMatrix_transpose_mul _), Matrix.one_mulVec]
  exact_mod_cast h4

/-- **The duality**: `H(h, J, b, κ) D = D (H(κ, b, J, h) + (h - κ) |E|)`. -/
theorem twoFieldHamiltonian_dualEquiv (κ b J h : ℝ) (φ : 𝓗) :
    twoFieldHamiltonian L h J b κ (dualEquiv L φ) =
      dualEquiv L (twoFieldHamiltonian L κ b J h φ +
        (((h - κ) * Fintype.card ℰ : ℝ) : ℂ) • φ) := by
  apply (linkEquiv L).injective
  have h1 := congrArg (Matrix.map · ((↑) : ℝ → ℂ)) (QubitField.dualMatrix_mul_fieldMatrix
    (crossingLink L) (.refl _) (shiftedVertex L) image_plaquetteSet image_starSet κ h b J)
  have hmul : ∀ A B : Matrix 𝒞 𝒞 ℝ, (A * B).map ((↑) : ℝ → ℂ) =
      A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) :=
    fun _ _ ↦ Matrix.map_mul (f := Complex.ofRealHom)
  simp only [hmul] at h1
  rw [linkEquiv_twoFieldHamiltonian, linkEquiv_dualEquiv, linkEquiv_dualEquiv, map_add,
    linkEquiv_twoFieldHamiltonian, map_smul, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1,
    add_right_comm, ← add_smul]
  congr 2
  push_cast
  ring

/-- The eigenvectors of the dual Hamiltonian. -/
theorem twoFieldHamiltonian_dualEquiv_iff (κ b J h : ℝ) (φ : 𝓗) (μ : ℂ) :
    twoFieldHamiltonian L h J b κ (dualEquiv L φ) = μ • dualEquiv L φ ↔
      twoFieldHamiltonian L κ b J h φ = (μ - ((h - κ) * Fintype.card ℰ : ℝ)) • φ := by
  rw [twoFieldHamiltonian_dualEquiv, ← map_smul, (dualEquiv L).injective.eq_iff]
  set k : ℂ := (((h - κ) * Fintype.card ℰ : ℝ) : ℂ)
  have h1 : (μ - k) • φ = μ • φ - k • φ := sub_smul μ k φ
  rw [h1]
  exact eq_sub_iff_add_eq.symm

/-! ### The two phases under the exchange -/

/-- Topological order at `(κ, b, J, h)` implies topological order at `(h, J, b, κ)`. -/
theorem HasTwoFieldOrder.dual {κ b J h : ℝ} (H : HasTwoFieldOrder κ b J h) :
    HasTwoFieldOrder h J b κ := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := H
  refine ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, E, ψ, hli, hψ, hlow⟩ := H L hL
  set k : ℝ := (h - κ) * Fintype.card ((ZMod L × ZMod L) × Bool) with hk
  refine ⟨E₀ + k, fun i ↦ E i + k, fun i ↦ dualEquiv L (ψ i),
    hli.map' (dualEquiv L).toLinearMap (dualEquiv L).ker, fun i ↦ ⟨?_, ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
  · rw [twoFieldHamiltonian_dualEquiv_iff, (hψ i).1, ← hk]
    congr 1
    push_cast
    ring
  · rw [add_sub_add_right_eq_sub]
    exact (hψ i).2
  · obtain ⟨φ, rfl⟩ := (dualEquiv L).surjective φ
    rw [twoFieldHamiltonian_dualEquiv_iff, ← hk] at hμ
    obtain ⟨x, hx, h1⟩ := hlow φ (fun h0 ↦ hφ (by rw [h0, map_zero])) _ hμ
    refine ⟨x + k, by push_cast; linear_combination hx, h1.imp (fun h2 ↦ ?_) fun h2 ↦ by linarith⟩
    have h3 := Submodule.mem_map_of_mem (f := (dualEquiv L).toLinearMap) h2
    rw [Submodule.map_span, ← Set.range_comp] at h3
    exact h3

/-- **Topological order is symmetric under the exchange of the two fields** together with the
exchange of the two couplings. -/
theorem hasTwoFieldOrder_dual_iff {κ b J h : ℝ} :
    HasTwoFieldOrder h J b κ ↔ HasTwoFieldOrder κ b J h := ⟨.dual, .dual⟩

/-- One ground state with a gap `g` at `(κ, b, J, h)` implies the same at `(h, J, b, κ)`. -/
theorem HasUniqueGap.dual {κ b J h g : ℝ} (H : HasUniqueGap κ b J h g) :
    HasUniqueGap h J b κ g := by
  intro L _
  obtain ⟨E₀, Ω, hΩ, hE, hgap⟩ := H L
  set k : ℝ := (h - κ) * Fintype.card ((ZMod L × ZMod L) × Bool) with hk
  refine ⟨E₀ + k, dualEquiv L Ω, fun h0 ↦ hΩ ((dualEquiv L).map_eq_zero_iff.1 h0), ?_,
    fun φ hφ μ hμ ↦ ?_⟩
  · rw [twoFieldHamiltonian_dualEquiv_iff, hE, ← hk]
    congr 1
    push_cast
    ring
  · obtain ⟨φ, rfl⟩ := (dualEquiv L).surjective φ
    rw [twoFieldHamiltonian_dualEquiv_iff, ← hk] at hμ
    obtain ⟨x, hx, h1⟩ := hgap φ (fun h0 ↦ hφ (by rw [h0, map_zero])) _ hμ
    refine ⟨x + k, by push_cast; linear_combination hx, h1.imp (fun h2 ↦ ?_) fun h2 ↦ by linarith⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h2
    exact Submodule.mem_span_singleton.2 ⟨z, by rw [← map_smul, hz]⟩

/-- **One ground state with a gap** is symmetric under the exchange of the two fields together with
the exchange of the two couplings. -/
theorem hasUniqueGap_dual_iff {κ b J h g : ℝ} :
    HasUniqueGap h J b κ g ↔ HasUniqueGap κ b J h g := ⟨.dual, .dual⟩

/-! ### The two axes -/

/-- Without the second field, topological order on the space of all states is that of
`LGT.Z2.HasToricCodeOrder`. -/
theorem HasToricCodeOrder.hasTwoFieldOrder {κ b J : ℝ} (H : HasToricCodeOrder κ b J) :
    HasTwoFieldOrder κ b J 0 := by
  obtain ⟨C, c, g, hc, hg, L₀, H⟩ := H
  refine ⟨|C| * (2 / c), c / 2, g, by positivity, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E₀, E, ψ, hli, -, hψ, hlow⟩ := H L hL
  have h0 : twoFieldHamiltonian L κ b J ((0 : ℝ) : ℂ) = toricCodeFieldHamiltonian L κ b J := by
    rw [twoFieldHamiltonian, Complex.ofReal_zero, zero_smul]
    exact sub_zero (toricCodeFieldHamiltonian L κ b J)
  have hcard : Fintype.card (ℤˣ × ℤˣ) = 4 := by decide
  let s : Fin 4 ≃ ℤˣ × ℤˣ := (Fintype.equivFinOfCardEq hcard).symm
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hexp : C * L * Real.exp (-(c * L)) ≤ |C| * (2 / c) * Real.exp (-(c / 2 * L)) := by
    have h1 : (L : ℝ) ≤ 2 / c * Real.exp (c / 2 * L) := by
      have h2 := Real.add_one_le_exp (c / 2 * L)
      calc (L : ℝ) = 2 / c * (c / 2 * L) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : Real.exp (-(c / 2 * L)) = Real.exp (c / 2 * L) * Real.exp (-(c * L)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h2, mul_assoc, mul_assoc]
    refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  refine ⟨E₀, E ∘ s, ψ ∘ s, hli.comp s s.injective, fun i ↦ ?_, fun φ hφ μ hμ ↦ ?_⟩
  · obtain ⟨-, h1, -, h2, h3⟩ := hψ (s i)
    refine ⟨by rw [h0]; exact h1, ?_⟩
    rw [Function.comp_apply, abs_of_nonneg (by linarith)]
    linarith
  · rw [h0] at hμ
    obtain ⟨x, hx, -, h1⟩ := hlow φ hφ μ hμ
    refine ⟨x, hx, ?_⟩
    rw [Set.range_comp, s.range_eq_univ, Set.image_univ]
    exact (lt_or_ge x (E₀ + g)).imp h1 id

theorem stepPlane_mono {a a' : ℝ} (haa : a ≤ a') (β : ℝ) (m : ℕ) (i : Option (Fin 2)) :
    stepPlane a β m i ≤ stepPlane a' β m i := by
  have h1 : a / (m + 1) ≤ a' / (m + 1) := div_le_div_of_nonneg_right haa (by positivity)
  rw [stepPlane_eq, stepPlane_eq]
  rcases i with - | i
  · exact le_refl (stepTime (-(2 * β)) m)
  · exact tanh_mono h1

/-- The correlations to the boundary grow with the electric coupling. -/
theorem exitWeight_stepPlane_mono {M : Option (Fin 2) → ℕ} [∀ i, NeZero (M i)] {a a' β : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ a') (hβ : β < 0) (m : ℕ) (S : Finset (Box M)) (x : Box M) :
    exitWeight M (stepPlane a β m) S x ≤ exitWeight M (stepPlane a' β m) S x :=
  exitWeight_mono (stepPlane_nonneg ha hβ.le m) (stepPlane_mono haa β m) (stepPlane_lt_one hβ m) S x

/-- The time steps with the finite criterion, for a given box, are the more the smaller the electric
coupling. -/
theorem isGoodStep_mono {a a' β : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hβ : β < 0) {M R m : ℕ}
    (H : IsGoodStep a' β M R m) : IsGoodStep a β M R m := by
  obtain ⟨S, hS, x₀, hx₀, h1⟩ := H
  exact ⟨S, hS, x₀, hx₀, (exitWeight_stepPlane_mono ha haa hβ m S x₀).trans h1⟩

/-- The finite criterion for the decay of the dual spins is monotone in the electric coupling. -/
theorem hasFiniteCriterion_mono {a a' β : ℝ} (ha : 0 ≤ a) (haa : a ≤ a')
    (hβ : β < 0) (H : HasFiniteCriterion a' β) : HasFiniteCriterion a β := by
  obtain ⟨M, R, H⟩ := hasFiniteCriterion_iff.1 H
  exact hasFiniteCriterion_iff.2 ⟨M, R, H.mono fun m ↦ isGoodStep_mono ha haa hβ⟩

/-- **Topological order on both axes**, the origin included. `l` is the critical value of the `ℤ₂`
gauge theory: the gauge theory has topological order if and only if `κ < l b / 2`. -/
theorem exists_twoFieldOrder_axes : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    (∀ {κ b J : ℝ}, 0 ≤ κ → 0 < b → 0 < J → κ < l * b / 2 → HasTwoFieldOrder κ b J 0) ∧
    ∀ {b J h : ℝ}, 0 < b → 0 < J → 0 ≤ h → h < l * J / 2 → HasTwoFieldOrder 0 b J h := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  have h1 : ∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2) :=
    fun {κ b} hκ hb ↦ by
      have h2 := (H hκ (β := -(b / 2)) (by linarith)).1
      rw [abs_neg, abs_of_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc] at h2
      exact h2
  have h2 : ∀ {κ b J : ℝ}, 0 ≤ κ → 0 < b → 0 < J → κ < l * b / 2 → HasTwoFieldOrder κ b J 0 :=
    fun {κ b J} hκ hb hJ h ↦ by
      have hβ : -(b / 2) < 0 := by linarith
      have h3 : 0 < l * b / 2 := by positivity
      have h4 : HasFiniteCriterion ((κ + l * b / 2) / 2) (-(b / 2)) :=
        hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) (by linarith) hβ (by
          rw [abs_neg, abs_of_pos (by linarith)]
          linarith)
      have h5 := hasTopologicalOrder_of_criterion hκ hβ
        (hasFiniteCriterion_mono hκ (by linarith) hβ h4)
      rw [show -(2 * -(b / 2)) = b by ring] at h5
      exact (hasToricCodeOrder_of hκ hJ h5).hasTwoFieldOrder
  exact ⟨l, hl, h1, h2, fun hb hJ hh h ↦ (h2 hh hJ hb h).dual⟩

end LGT.Z2

end
