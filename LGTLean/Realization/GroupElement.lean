/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import LGTLean.Realization.FinsuppOperator

/-!
# The gauge link in the group-element basis

The link space has the group elements as a basis, and wave functions are finitely supported
functions on the group. The left and right translations are `|h⟩ ↦ |g h⟩` and `|h⟩ ↦ |h g⁻¹⟩`,
and the link variable in a representation `D` is diagonal: `U_{mn} |h⟩ = D(h)_{mn} |h⟩`.

The construction is algebraic and holds for every group. For a finite group the link space is
the group algebra and this is the standard link of a lattice gauge theory with a finite gauge
group. For an infinite group the finitely supported functions do not exhaust the square
integrable ones, but every identity between operators proved here holds on them.

Source: Zohar and Burrello, arXiv:1409.3085v2, `gUh`, lines 452–454:
`⟨g| U^j_{mn} |h⟩ = D^j_{mn}(g) δ_{gh}`. The action of the translations on group-element states
is not printed there; it follows from `gUh` and the transformation laws of lines 105–110, which
`LGT.GroupElement.gaugeLink` verifies.

## Main definitions

* `LGT.GroupElement.leftHom`, `LGT.GroupElement.rightHom` — the translations.
* `LGT.GroupElement.gaugeLink` — the gauge link of a group in a representation.
* `LGT.GroupElement.electric` — the electric operator `Σ_g c(g) Θᴸ_g` of a function on a finite
  group.

## Main results

* `LGT.GroupElement.U_apply_single` — the link variable is diagonal in the group-element basis.
* `LGT.GroupElement.electric_mem_invariants` — the electric operator of a class function commutes
  with all translations (arXiv:1409.3085v2, `electricp`, lines 403–407).
-/

open Matrix

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜 G) in
/-- The left translations `|h⟩ ↦ |g h⟩`. -/
def leftHom : G →* Module.End 𝕜 (G →₀ 𝕜) where
  toFun g := shiftEnd 𝕜 (g * ·)
  map_one' := by simp only [one_mul]; exact shiftEnd_id
  map_mul' g h := by
    rw [shiftEnd_mul]
    congr 1
    funext x
    simp [mul_assoc]

variable (𝕜 G) in
/-- The right translations `|h⟩ ↦ |h g⁻¹⟩`. -/
def rightHom : G →* Module.End 𝕜 (G →₀ 𝕜) where
  toFun g := shiftEnd 𝕜 (· * g⁻¹)
  map_one' := by simp only [inv_one, mul_one]; exact shiftEnd_id
  map_mul' g h := by
    rw [shiftEnd_mul]
    congr 1
    funext x
    simp [mul_assoc]

@[simp]
theorem leftHom_single (g h : G) (a : 𝕜) :
    leftHom 𝕜 G g (Finsupp.single h a) = Finsupp.single (g * h) a :=
  shiftEnd_single _ _ _

@[simp]
theorem rightHom_single (g h : G) (a : 𝕜) :
    rightHom 𝕜 G g (Finsupp.single h a) = Finsupp.single (h * g⁻¹) a :=
  shiftEnd_single _ _ _

/-- On wave functions the left translation is `ψ ↦ ψ(g⁻¹ ·)`. -/
theorem leftHom_apply (g : G) (ψ : G →₀ 𝕜) (h : G) : leftHom 𝕜 G g ψ h = ψ (g⁻¹ * h) := by
  conv_lhs => rw [← mul_inv_cancel_left g h]
  exact Finsupp.mapDomain_apply_of_injective (mul_right_injective g) ψ _

/-- On wave functions the right translation is `ψ ↦ ψ(· g)`. -/
theorem rightHom_apply (g : G) (ψ : G →₀ 𝕜) (h : G) : rightHom 𝕜 G g ψ h = ψ (h * g) := by
  conv_lhs => rw [← mul_inv_cancel_right h g]
  exact Finsupp.mapDomain_apply_of_injective (mul_left_injective g⁻¹) ψ _

theorem leftHom_mul_rightHom (g h : G) :
    leftHom 𝕜 G g * rightHom 𝕜 G h = rightHom 𝕜 G h * leftHom 𝕜 G g :=
  Finsupp.lhom_ext fun x a ↦ by simp [mul_assoc]

omit [Group G] in
/-- A translation by a bijection conjugates a diagonal operator to the diagonal operator of the
translated function. -/
theorem shiftEnd_mul_diagEnd (σ : G ≃ G) (f : G → 𝕜) :
    shiftEnd 𝕜 σ * diagEnd f = diagEnd (f ∘ σ.symm) * shiftEnd 𝕜 σ := by
  rw [diagEnd_mul_shiftEnd]
  congr 2
  funext x
  simp

omit [Group G] in
theorem liftMatrix_mul_apply (M : Matrix n n 𝕜) (F : G → Matrix n n 𝕜) (m m' : n) :
    (liftMatrix (Module.End 𝕜 (G →₀ 𝕜)) M *
        Matrix.of fun a b ↦ diagEnd fun h ↦ F h a b) m m' =
      diagEnd fun h ↦ (M * F h) m m' :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, LinearMap.sum_apply,
      Module.End.mul_apply, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul, Finset.sum_mul, ← Finsupp.single_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Group G] in
theorem mul_liftMatrix_apply (M : Matrix n n 𝕜) (F : G → Matrix n n 𝕜) (m m' : n) :
    ((Matrix.of fun a b ↦ diagEnd fun h ↦ F h a b : Matrix n n (Module.End 𝕜 (G →₀ 𝕜))) *
        liftMatrix (Module.End 𝕜 (G →₀ 𝕜)) M) m m' =
      diagEnd fun h ↦ (F h * M) m m' :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, LinearMap.sum_apply,
      Module.End.mul_apply, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul, Finset.sum_mul, ← Finsupp.single_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Group G] [DecidableEq n] in
theorem diag_mul_diag_apply (F F' : G → Matrix n n 𝕜) (m m' : n) :
    ((Matrix.of fun a b ↦ diagEnd fun h ↦ F h a b : Matrix n n (Module.End 𝕜 (G →₀ 𝕜))) *
        Matrix.of fun a b ↦ diagEnd fun h ↦ F' h a b) m m' =
      diagEnd fun h ↦ (F h * F' h) m m' :=
  Finsupp.lhom_ext fun x c ↦ by
    simp only [Matrix.mul_apply, Matrix.of_apply, LinearMap.sum_apply,
      Module.End.mul_apply, diagEnd_single, Finset.sum_mul, ← Finsupp.single_finsetSum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Group G] [Fintype n] in
theorem diag_one :
    (Matrix.of fun a b ↦ diagEnd fun _ : G ↦ (1 : Matrix n n 𝕜) a b :
        Matrix n n (Module.End 𝕜 (G →₀ 𝕜))) = 1 := by
  refine Matrix.ext fun a b ↦ Finsupp.lhom_ext fun x c ↦ ?_
  by_cases h : a = b
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

variable (D : G →* Matrix n n 𝕜)

/-- **The gauge link in the group-element basis** for the representation `D`: the translations
are `|h⟩ ↦ |g h⟩` and `|h⟩ ↦ |h g⁻¹⟩`, and the link variable is diagonal with entries `D(h)`.
Source: arXiv:1409.3085v2, lines 105–110 and `gUh`. -/
def gaugeLink : GaugeLink D (Module.End 𝕜 (G →₀ 𝕜)) :=
  GaugeLink.ofInverse
    ((leftHom 𝕜 G).toHomUnits)
    ((rightHom 𝕜 G).toHomUnits)
    (fun g h ↦ Commute.units_of_val (leftHom_mul_rightHom g h))
    (Matrix.of fun m m' ↦ diagEnd fun h ↦ D h m m')
    (Matrix.of fun m m' ↦ diagEnd fun h ↦ D h⁻¹ m m')
    (by
        refine Matrix.ext fun m m' ↦ ?_
        rw [diag_mul_diag_apply, ← diag_one (𝕜 := 𝕜) (G := G)]
        simp [← map_mul])
    (by
        refine Matrix.ext fun m m' ↦ ?_
        rw [diag_mul_diag_apply, ← diag_one (𝕜 := 𝕜) (G := G)]
        simp [← map_mul])
    (fun g ↦ by
        refine Matrix.ext fun m m' ↦ ?_
        rw [liftMatrix_mul_apply]
        change conjAlgEquiv 𝕜 ((leftHom 𝕜 G).toHomUnits g) (diagEnd fun h ↦ D h m m') = _
        refine conjAlgEquiv_eq_of_mul_eq ?_
        change shiftEnd 𝕜 (Equiv.mulLeft g) * _ = _ * shiftEnd 𝕜 (Equiv.mulLeft g)
        rw [shiftEnd_mul_diagEnd]
        congr 2
        funext h
        simp)
    (fun g ↦ by
        refine Matrix.ext fun m m' ↦ ?_
        rw [mul_liftMatrix_apply]
        change conjAlgEquiv 𝕜 ((rightHom 𝕜 G).toHomUnits g) (diagEnd fun h ↦ D h m m') = _
        refine conjAlgEquiv_eq_of_mul_eq ?_
        change shiftEnd 𝕜 (Equiv.mulRight g⁻¹) * _ = _ * shiftEnd 𝕜 (Equiv.mulRight g⁻¹)
        rw [shiftEnd_mul_diagEnd]
        congr 2
        funext h
        simp)

variable (𝕜) in
/-- The electric operator of a function `c` on a finite group: `Σ_g c(g) Θᴸ_g`. For a class
function it is a combination of the projections onto the isotypic components of the link space,
the form of the electric term in arXiv:1409.3085v2, `electricp`, lines 403–406. -/
def electric [Fintype G] (c : G → 𝕜) : Module.End 𝕜 (G →₀ 𝕜) :=
  ∑ g, c g • leftHom 𝕜 G g

/-- The electric operator of a class function commutes with all translations.
Source: arXiv:1409.3085v2, `electricp`, lines 403–407. -/
theorem electric_mem_invariants [Fintype G] (c : G → 𝕜) (hc : ∀ g k, c (k * g * k⁻¹) = c g) :
    electric 𝕜 c ∈ (gaugeLink D).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · change leftHom 𝕜 G k * electric 𝕜 c = electric 𝕜 c * leftHom 𝕜 G k
    simp only [electric, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← map_mul]
    refine Fintype.sum_equiv (MulAut.conj k).toEquiv _ _ fun g ↦ ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hc,
      inv_mul_cancel_right]
  · change rightHom 𝕜 G k * electric 𝕜 c = electric 𝕜 c * rightHom 𝕜 G k
    simp only [electric, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      (leftHom_mul_rightHom _ k).symm]

end GroupElement

end LGT

end
