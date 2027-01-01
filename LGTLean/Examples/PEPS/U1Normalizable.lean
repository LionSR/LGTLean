/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.U1Untruncated
import LGTLean.States.PEPS.SquareSummable
import Mathlib.Analysis.Complex.Circle

/-!
# Normalizable `U(1)` gauge-invariant PEPS with all integer fluxes

The `U(1)` state of Zohar and Burrello on a finite lattice, with all integer fluxes on the links
and on the virtual legs and all integer charges on the vertices
(`LGT.PEPS.U1.integerState`), as a vector of the Hilbert space `ℓ²(ℤ^V × ℤ^E, ℂ)`.

* The state is normalizable exactly when
  `Σ_τ Π_e |β_e(τ_e)|² Π_v |α_v(τ, div τ)|² < ∞`, the sum over the configurations `τ ∈ ℤ^E` of the
  fluxes, and the sum is then its squared norm (`LGT.PEPS.U1.memℓp_integerState_iff`,
  `LGT.PEPS.U1.norm_sq_integerL2`).
* It is normalizable if the weights `α` are bounded and `Σ_n |β_e(n)|² < ∞` for every link
  (`LGT.PEPS.U1.memℓp_integerState`).
* A normalizable state is fixed by every gauge transformation, for the unitary representation of
  the gauge group on the Hilbert space (`LGT.PEPS.U1.integerL2_mem_physicalL2`). On the vectors
  with finitely many nonzero coefficients this is the representation of the gauge system of
  integer links and integer charges (`LGT.PEPS.U1.gaugeL2_toL2`), and for link weights of finite
  support the state is the image of the vector of the algebraic theory
  (`LGT.PEPS.U1.toL2_integerVector`).
* For `α = 1` and `β_e(n) = q^{n²}` with `0 < q < 1` the state is a nonzero physical vector with
  infinitely many nonzero coefficients (`LGT.PEPS.U1.exists_normalizable`): it is not a vector of
  the algebraic theory.

The gauge group is any group with a unitary character, such as `U(1)` itself.

Source: Zohar and Burrello, arXiv:1511.08426, lines 336–345 and 443–444. The source does not
discuss normalizability; see `docs/paper-gaps/zb15_finite_alphabets.tex`.
-/

open scoped TensorProduct lp
open TNLean.Network.DependentBondNetwork Function

noncomputable section

namespace LGT

namespace PEPS

namespace U1

/-! ### The characters as unitary matrices -/

section Char

variable {G : Type*} [Group G] (χ : G →* Circle) {X : Type*} [DecidableEq X]

/-- The character `χ` with values in the unit circle, as a character with values in `ℂˣ`. -/
abbrev unitsChar : G →* ℂˣ :=
  Circle.toUnits.comp χ

/-- **The unitary representation** `|x⟩ ↦ χ(g)^{w x} |x⟩` by diagonal matrices, on a set of labels
of any size. -/
def charUnitary (w : X → ℤ) : G →* RowFiniteUnitary X :=
  RowFiniteUnitary.ofHom (charMatrix (unitsChar χ) w) (rowFinite_charMatrix _ w)
    (by simp [charMatrix])
    (fun g h ↦ by
      rw [charMatrix, charMatrix, charMatrix, finMul_diagonal]
      congr 1
      funext x
      rw [map_mul, mul_zpow, Units.val_mul])
    (fun g ↦ by
      rw [charMatrix, charMatrix, Matrix.diagonal_conjTranspose]
      congr 1
      funext x
      simp [← Circle.coe_inv_eq_conj])

@[simp]
theorem matrix_charUnitary (w : X → ℤ) (g : G) :
    (charUnitary χ w g).matrix = charMatrix (unitsChar χ) w g :=
  rfl

/-- Diagonal matrices commute. -/
theorem commute_charUnitary (w w' : X → ℤ) (g h : G) :
    Commute (charUnitary χ w g) (charUnitary χ w' h) := by
  refine RowFiniteUnitary.ext ?_
  rw [RowFiniteUnitary.matrix_mul, RowFiniteUnitary.matrix_mul, matrix_charUnitary,
    matrix_charUnitary, charMatrix, charMatrix, finMul_diagonal, finMul_diagonal]
  simp only [mul_comm]

end Char

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (Λ : Lattice V E)
  {α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ ℤ) v → ℤ → ℂ} {β : E → ℤ → ℂ}

/-! ### Normalizability -/

/-- **The squared modulus of the weight of a configuration** `τ` of the fluxes: the product of
`|β_e(τ_e)|²` over the links and of `|α_v|²` over the vertices, at the charges given by the
divergence of `τ`. -/
def fluxWeight (α : (v : V) → LocalConfig Λ.src Λ.dst (fun _ : E ↦ ℤ) v → ℤ → ℂ) (β : E → ℤ → ℂ)
    (τ : E → ℤ) : ℝ :=
  (∏ e, ‖β e (τ e)‖ ^ 2) * ∏ v, ‖α v (linkConfig Λ τ v) (div Λ id v (linkConfig Λ τ v))‖ ^ 2

/-- The configuration of the charges and the fluxes given by the fluxes and the Gauss law. -/
private def gaussConfig (τ : E → ℤ) : (V → ℤ) × (E → ℤ) :=
  (fun v ↦ div Λ id v (linkConfig Λ τ v), τ)

omit [Fintype V] in
private theorem gaussConfig_injective : Injective (gaussConfig Λ) := fun _ _ h ↦
  (Prod.ext_iff.mp h).2

private theorem norm_sq_gaussConfig (τ : E → ℤ) :
    ‖integerState Λ α β (gaussConfig Λ τ).1 (gaussConfig Λ τ).2‖ ^ 2 = fluxWeight Λ α β τ := by
  have h : integerState Λ α β (gaussConfig Λ τ).1 (gaussConfig Λ τ).2 =
      (∏ e, β e (τ e)) * ∏ v, α v (linkConfig Λ τ v) (div Λ id v (linkConfig Λ τ v)) :=
    (integerState_apply Λ α β _ _).trans (ite_eq_left fun _ ↦ rfl)
  rw [h, norm_mul, norm_prod, norm_prod, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  rfl

private theorem norm_sq_eq_zero (q : (V → ℤ) × (E → ℤ)) (hq : q ∉ Set.range (gaussConfig Λ)) :
    ‖integerState Λ α β q.1 q.2‖ ^ 2 = 0 := by
  rw [integerState_apply, ite_eq_right, norm_zero, zero_pow two_ne_zero]
  exact fun h ↦ hq ⟨q.2, Prod.ext (funext h) rfl⟩

/-- **The `U(1)` state is normalizable exactly when the sum of the squared weights of the flux
configurations is finite.** -/
theorem memℓp_integerState_iff :
    Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2 ↔
      Summable (fluxWeight Λ α β) := by
  rw [LGT.FluxTail.memℓp_two_iff, ← (gaussConfig_injective Λ).summable_iff (norm_sq_eq_zero Λ)]
  exact summable_congr (norm_sq_gaussConfig Λ)

/-- **A sufficient condition**: bounded weights `α` of the vertices, and `Σ_n |β_e(n)|² < ∞` for
the weights of every link. -/
theorem memℓp_integerState {C : V → ℝ} (hα : ∀ v η q, ‖α v η q‖ ≤ C v)
    (hβ : ∀ e, Summable fun n : ℤ ↦ ‖β e n‖ ^ 2) :
    Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2 := by
  refine (memℓp_integerState_iff Λ).mpr (Summable.of_nonneg_of_le (fun τ ↦ ?_) (fun τ ↦ ?_)
    ((summable_prod_pi (f := fun e n ↦ ‖β e n‖ ^ 2) (fun _ _ ↦ by positivity) hβ).mul_right
      (∏ v, C v ^ 2)))
  · unfold fluxWeight
    positivity
  · unfold fluxWeight
    gcongr
    exact hα _ _ _

variable (α β) in
/-- **The normalizable `U(1)` state** as a vector of the Hilbert space of the integer charges and
fluxes. Source: arXiv:1511.08426, lines 336–337 and 443–444. -/
def integerL2 (h : Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2) :
    ℓ²((V → ℤ) × (E → ℤ), ℂ) :=
  l2State (integerState Λ α β) h

/-- **The squared norm of the `U(1)` state** is the sum over the flux configurations of their
squared weights. -/
theorem norm_sq_integerL2
    (h : Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2) :
    ‖integerL2 Λ α β h‖ ^ 2 = ∑' τ, fluxWeight Λ α β τ := by
  rw [← LGT.FluxTail.tsum_norm_sq]
  refine ((gaussConfig_injective Λ).tsum_eq fun q hq ↦ ?_).symm.trans
    (tsum_congr (norm_sq_gaussConfig Λ))
  by_contra hq'
  exact hq (norm_sq_eq_zero Λ q hq')

/-- The state is a nonzero vector if the weights of the configuration without flux and charge do
not vanish. -/
theorem integerL2_ne_zero
    (h : Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2)
    (hβ : ∀ e, β e 0 ≠ 0) (hα : ∀ v, α v (fun _ ↦ 0) 0 ≠ 0) : integerL2 Λ α β h ≠ 0 :=
  (l2State_eq_zero_iff h).not.mpr (integerState_ne_zero Λ hβ hα)

/-! ### Gauge invariance in the Hilbert space -/

section Gauge

variable {G : Type*} [Group G] (χ : G →* Circle)

/-- **The unitary representation of the gauge group** on the Hilbert space of integer charges and
fluxes: the charge `q` transforms by `χ(g)^q`, and a link of flux `l` by `χ(g)^{-l}` at its source
and `χ(g)^l` at its target. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
abbrev integerGauge :
    (V → G) →* (ℓ²((V → ℤ) × (E → ℤ), ℂ) ≃ₗᵢ[ℂ] ℓ²((V → ℤ) × (E → ℤ), ℂ)) :=
  gaugeL2 Λ (fun _ ↦ charUnitary χ id) (fun _ ↦ charUnitary χ fun l ↦ -l)
    (fun _ ↦ charUnitary χ id) fun _ ↦ commute_charUnitary χ _ _

/-- The physical subspace of the Hilbert space of integer charges and fluxes. -/
abbrev integerPhysical : Submodule ℂ ℓ²((V → ℤ) × (E → ℤ), ℂ) :=
  physicalL2 Λ (fun _ ↦ charUnitary χ id) (fun _ ↦ charUnitary χ fun l ↦ -l)
    (fun _ ↦ charUnitary χ id) fun _ ↦ commute_charUnitary χ _ _

/-- **The normalizable `U(1)` state is a physical vector of the Hilbert space**, for every gauge
group with a unitary character `χ`. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem integerL2_mem_physicalL2
    (h : Memℓp (fun q : (V → ℤ) × (E → ℤ) ↦ integerState Λ α β q.1 q.2) 2) :
    integerL2 Λ α β h ∈ integerPhysical Λ χ :=
  (l2State_mem_physicalL2_iff Λ _ _ _ _ h).mpr (integerState_invariant Λ α β (unitsChar χ))

/-! ### Agreement with the algebraic theory -/

variable [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- The coefficients of the states with finitely many nonzero coefficients, as square-summable
functions. -/
abbrev integerToL2 : ((⨂[ℂ] _ : V, (ℤ →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ →₀ ℂ))) →ₗ[ℂ]
    ℓ²((V → ℤ) × (E → ℤ), ℂ) :=
  toL2 (productBasis (fun _ : V ↦ Finsupp.basisSingleOne) fun _ : E ↦ Finsupp.basisSingleOne)

omit [DecidableEq E] in
/-- **For link weights of finite support** the normalizable state is the image of the vector of the
algebraic theory. -/
theorem toL2_integerVector (hβ : ∀ e, (support (β e)).Finite) :
    integerToL2 (integerVector Λ α hβ) =
      integerL2 Λ α β (memℓp_two_of_finite (finite_support_integerState Λ hβ)) :=
  toL2_basisState _ _ _

/-- **The unitary gauge transformations extend those of the gauge system** of integer links and
integer charges. -/
theorem gaugeL2_toL2 (k : V → G) (u : (⨂[ℂ] _ : V, (ℤ →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ →₀ ℂ))) :
    integerGauge Λ χ k (integerToL2 u) =
      integerToL2 (((GaugeSystem.tensor Λ (fun _ ↦ AbelianFlux.integerLink (unitsChar χ))
        (fun _ ↦ integerCharge (unitsChar χ))).gauge k : Module.End ℂ _) u) :=
  PEPS.gaugeL2_toL2 Λ _ _ _ _ _ _ (fun _ ↦ opMatrix_integerLink_right (unitsChar χ))
    (fun _ ↦ opMatrix_integerLink_left (unitsChar χ))
    (fun _ ↦ opMatrix_integerLink_right (unitsChar χ)) k u

end Gauge

/-! ### A normalizable state with infinitely many nonzero coefficients -/

/-- The weights `q^{n²}` are square summable for `0 ≤ q < 1`. -/
theorem summable_gaussianWeight {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun n : ℤ ↦ ‖((q ^ n.natAbs ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
  have hN : Summable fun n : ℕ ↦ q ^ n := summable_geometric_of_lt_one h0 h1
  have hZ : Summable fun n : ℤ ↦ q ^ n.natAbs :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hN, by simpa using hN⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hZ
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul]
  exact pow_le_pow_of_le_one h0 h1.le (by nlinarith [Nat.zero_le n.natAbs])

/-- **A normalizable `U(1)` state with infinitely many nonzero coefficients**: with the weights
`α = 1` at the vertices and `β_e(n) = q^{n²}` on the links, `0 < q < 1`, the coefficients are square
summable and infinitely many of them are nonzero, and the state is a nonzero vector fixed by every
gauge transformation, on any finite lattice with a link and for every gauge group with a unitary
character. -/
theorem exists_normalizable [Nonempty E] {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {G : Type*} [Group G]
    (χ : G →* Circle) :
    ∃ h : Memℓp (fun p : (V → ℤ) × (E → ℤ) ↦ integerState Λ (fun _ _ _ ↦ 1)
        (fun _ n ↦ ((q ^ n.natAbs ^ 2 : ℝ) : ℂ)) p.1 p.2) 2,
      integerL2 Λ _ _ h ∈ integerPhysical Λ χ ∧ integerL2 Λ _ _ h ≠ 0 ∧
        (support (integerL2 Λ _ _ h)).Infinite := by
  have hq : ∀ n : ℤ, ((q ^ n.natAbs ^ 2 : ℝ) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (pow_pos h0 _).ne'
  refine ⟨memℓp_integerState Λ (C := fun _ ↦ 1) (fun _ _ _ ↦ by simp)
    fun _ ↦ summable_gaussianWeight h0.le h1, integerL2_mem_physicalL2 Λ χ _,
    integerL2_ne_zero Λ _ (fun _ ↦ hq 0) fun _ ↦ one_ne_zero, ?_⟩
  exact infinite_support_integerState Λ (fun _ ↦ hq) fun _ _ _ ↦ one_ne_zero

end U1

end PEPS

end LGT

end
