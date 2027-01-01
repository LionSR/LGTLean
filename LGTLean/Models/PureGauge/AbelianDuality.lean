/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusWindings
import LGTLean.Models.PureGauge.VisibleCharge
import LGTLean.Reduction.WeakCouplingTwist

/-!
# The duality of a finite abelian gauge theory as an isometry

Let `G` be a finite abelian group and `Φ(g)_p` the holonomy of the plaquette `p`. On a lattice on
which every configuration of fluxes occurs and every configuration without flux is a pure gauge, the
gauge-invariant wave functions are the functions of the fluxes. The isometry
`(J f)(g) = |ker Φ|^{-1/2} f(Φ(g))` intertwines the Hamiltonian `Σ_e T_e - Σ_p v_p(Φ_p)`,
`T_e = Σ_h c(h) X_e(h)`, with the one on the functions of the fluxes in which `X_e(h)` is the
translation by the fluxes `Φ(h_e)` of the configuration `h` on the link `e`
(`LGT.AbelianDuality.hilbertHamiltonian_pullback`). These terms are supported on the plaquettes with
the link `e`, and the multiplication by a character of the fluxes multiplies each translation by a
phase (`LGT.AbelianDuality.twist_dualTerm`).

For `G = ℤ₂` on the open square lattice the duality, without the inner product, is
`LGTLean/Examples/Z2Square/Duality.lean`, which gives references for it. Here it is proved for every
finite abelian group, in the form that the locality estimates need.

## Main definitions

* `LGT.AbelianDuality.pullback` — the isometry.
* `LGT.AbelianDuality.flux` — the fluxes, a homomorphism.
* `LGT.AbelianDuality.dualTerm` — the kinetic energy of a link in the dual model.
* `LGT.AbelianDuality.twist` — the multiplication by a character of the fluxes.

The first two sections mention no gauge theory and belong in QICLean.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AbelianDuality

/-! ### Functions on a quotient -/

section Quotient

variable {M Y : Type*} [Group M] [Group Y] [Fintype M] [DecidableEq Y] (Φ : M →* Y)

/-- The number of the elements of the kernel. -/
def fibreCard : ℕ := (Finset.univ.filter fun g ↦ Φ g = 1).card

/-- The isometry from the functions on the quotient to the functions on the group,
`(J f)(g) = |ker Φ|^{-1/2} f(Φ(g))`. -/
def pullback : Matrix M Y ℂ :=
  .of fun g u ↦ if Φ g = u then (((Real.sqrt (fibreCard Φ))⁻¹ : ℝ) : ℂ) else 0

theorem fibreCard_pos : 0 < fibreCard Φ :=
  Finset.card_pos.2 ⟨1, by simp⟩

variable {Φ}

theorem pullback_entry (g : M) (u : Y) :
    pullback Φ g u = if Φ g = u then (((Real.sqrt (fibreCard Φ))⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

theorem conjTranspose_pullback_apply (u : Y) (g : M) :
    (pullback Φ)ᴴ u g = if Φ g = u then (((Real.sqrt (fibreCard Φ))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [conjTranspose_apply, pullback_entry]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

theorem card_fibre_of_mem {u : Y} (hu : u ∈ Set.range Φ) :
    (Finset.univ.filter fun g ↦ Φ g = u).card = fibreCard Φ :=
  MonoidHom.card_fiber_eq_of_mem_range Φ hu ⟨1, map_one Φ⟩

/-- The isometry is a partial isometry in general: its initial space are the functions on the
range. -/
theorem conjTranspose_pullback_mul_eq [DecidablePred (· ∈ Set.range Φ)] :
    (pullback Φ)ᴴ * pullback Φ = diagonal fun u ↦ if u ∈ Set.range Φ then 1 else 0 := by
  ext u w
  simp only [Matrix.mul_apply, conjTranspose_pullback_apply, pullback_entry, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  by_cases h : u = w
  · subst h
    rw [Finset.sum_congr rfl fun g hg ↦ congrArg _ (ite_eq_left (Finset.mem_filter.1 hg).2),
      Finset.sum_const, diagonal_apply_eq]
    split_ifs with hu
    · rw [card_fibre_of_mem hu, nsmul_eq_mul, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
      exact mul_inv_cancel₀ (by exact_mod_cast (fibreCard_pos Φ).ne')
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun g _ hg ↦ hu ⟨g, hg⟩), zero_smul]
  · rw [diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rw [ite_eq_right fun h1 ↦ h ((Finset.mem_filter.1 hg).2.symm.trans h1), mul_zero]

variable [Fintype Y]

theorem pullback_apply (f : EuclideanSpace ℂ Y) (g : M) :
    toEuclideanLin (pullback Φ) f g = (((Real.sqrt (fibreCard Φ))⁻¹ : ℝ) : ℂ) * f (Φ g) := by
  change (pullback Φ *ᵥ WithLp.ofLp f) g = _
  simp [mulVec, dotProduct, pullback_entry]

omit [Fintype Y] in
/-- A matrix element of the compression that is not zero comes from one of the matrix. -/
theorem exists_of_compress_ne_zero {A : Matrix M M ℂ} {u w : Y}
    (h : ((pullback Φ)ᴴ * A * pullback Φ) u w ≠ 0) : ∃ x y, Φ x = u ∧ Φ y = w ∧ A x y ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy)
  refine ⟨x, y, ?_, ?_, right_ne_zero_of_mul hx⟩
  · have h1 : (pullback Φ)ᴴ u x ≠ 0 := left_ne_zero_of_mul hx
    rw [conjTranspose_pullback_apply] at h1
    exact (ite_ne_right_iff.1 h1).1
  · have h1 : pullback Φ y w ≠ 0 := right_ne_zero_of_mul hy
    rw [pullback_entry] at h1
    exact (ite_ne_right_iff.1 h1).1

variable [DecidableEq M]

theorem inner_pullback_left (f : EuclideanSpace ℂ Y) (ψ : EuclideanSpace ℂ M) :
    ⟪toEuclideanLin (pullback Φ) f, ψ⟫_ℂ = ⟪f, toEuclideanLin (pullback Φ)ᴴ ψ⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

theorem inner_pullback_mul (A : Matrix M M ℂ) (f : EuclideanSpace ℂ Y) :
    ⟪toEuclideanLin (pullback Φ) f, toEuclideanLin A (toEuclideanLin (pullback Φ) f)⟫_ℂ =
      ⟪f, toEuclideanLin ((pullback Φ)ᴴ * A * pullback Φ) f⟫_ℂ := by
  rw [inner_pullback_left]
  congr 1
  ext u
  change ((pullback Φ)ᴴ *ᵥ (A *ᵥ (pullback Φ *ᵥ WithLp.ofLp f))) u =
    (((pullback Φ)ᴴ * A * pullback Φ) *ᵥ WithLp.ofLp f) u
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq M] in
/-- The map preserves the norm of the functions that vanish outside the range. -/
theorem norm_pullback_apply_of_support {f : EuclideanSpace ℂ Y}
    (hf : ∀ u ∉ Set.range Φ, f u = 0) : ‖toEuclideanLin (pullback Φ) f‖ = ‖f‖ := by
  classical
  have h := inner_pullback_mul (Φ := Φ) 1 f
  have h1 : toEuclideanLin ((pullback Φ)ᴴ * pullback Φ) f = f := by
    ext u
    rw [conjTranspose_pullback_mul_eq]
    refine (mulVec_diagonal _ _ _).trans ?_
    split_ifs with hu
    · exact one_mul _
    · rw [zero_mul]; exact (hf u hu).symm
  rw [Matrix.mul_one, h1, toLpLin_one, LinearMap.id_apply] at h
  rw [@norm_eq_sqrt_re_inner ℂ, h, ← @norm_eq_sqrt_re_inner ℂ]

omit [DecidableEq M] in
theorem norm_pullback_apply (hΦ : Function.Surjective Φ) (f : EuclideanSpace ℂ Y) :
    ‖toEuclideanLin (pullback Φ) f‖ = ‖f‖ :=
  norm_pullback_apply_of_support fun u hu ↦ (hu (hΦ u)).elim

omit [DecidableEq M] in
theorem norm_pullback_apply_le (f : EuclideanSpace ℂ Y) :
    ‖toEuclideanLin (pullback Φ) f‖ ≤ ‖f‖ := by
  classical
  set f' : EuclideanSpace ℂ Y := WithLp.toLp 2 fun u ↦ if u ∈ Set.range Φ then f u else 0
  have h1 : toEuclideanLin (pullback Φ) f = toEuclideanLin (pullback Φ) f' := by
    ext g
    rw [pullback_apply, pullback_apply]
    exact congrArg _ (ite_eq_left ⟨g, rfl⟩).symm
  rw [h1, norm_pullback_apply_of_support fun u hu ↦ ite_eq_right hu, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ ↦ ?_)
  change ‖if u ∈ Set.range Φ then f u else 0‖ ^ 2 ≤ _
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

theorem norm_compress_le (A : Matrix M M ℂ) : ‖(pullback Φ)ᴴ * A * pullback Φ‖ ≤ ‖A‖ := by
  have h1 : ‖pullback Φ‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    exact norm_pullback_apply_le f
  have h2 : ‖(pullback Φ)ᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).trans_le h1
  calc _ ≤ ‖(pullback Φ)ᴴ‖ * ‖A‖ * ‖pullback Φ‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

omit [Fintype Y] [DecidableEq M] in
/-- A translation that preserves a matrix preserves its compression. -/
theorem compress_translate {A : Matrix M M ℂ} {s : M} (h : ∀ x y, A (s * x) (s * y) = A x y)
    (u w : Y) : ((pullback Φ)ᴴ * A * pullback Φ) (Φ s * u) (Φ s * w) =
      ((pullback Φ)ᴴ * A * pullback Φ) u w := by
  simp only [Matrix.mul_apply, conjTranspose_pullback_apply, pullback_entry]
  refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun y ↦ ?_).symm
  simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun x ↦ ?_
  simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj, h]

end Quotient

/-! ### Translations of the functions on a finite group -/

section Shift

variable {Y : Type*} [CommGroup Y] [Fintype Y] [DecidableEq Y]

/-- The operator `f(u) ↦ f(s⁻¹ u)`. -/
def translation (s : Y) : Matrix Y Y ℂ :=
  .of fun u w ↦ if w = s⁻¹ * u then 1 else 0

theorem translation_apply (s : Y) (f : EuclideanSpace ℂ Y) (u : Y) :
    toEuclideanLin (translation s) f u = f (s⁻¹ * u) := by
  change (translation s *ᵥ WithLp.ofLp f) u = _
  simp [mulVec, dotProduct, translation]

omit [Fintype Y] in
theorem conjTranspose_translation (s : Y) : (translation s)ᴴ = translation s⁻¹ := by
  ext u w
  simp only [conjTranspose_apply, translation, of_apply, inv_inv, eq_inv_mul_iff_mul_eq,
    eq_comm (a := w)]
  split_ifs <;> simp

theorem translation_mul_apply (s : Y) (A : Matrix Y Y ℂ) (u w : Y) :
    (translation s * A) u w = A (s⁻¹ * u) w := by
  simp [Matrix.mul_apply, translation]

theorem mul_translation_apply (s : Y) (A : Matrix Y Y ℂ) (u w : Y) :
    (A * translation s) u w = A u (s * w) := by
  simp only [Matrix.mul_apply, translation, of_apply, mul_ite, mul_one, mul_zero,
    eq_inv_mul_iff_mul_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem norm_translation_le (s : Y) : ‖translation s‖ ≤ 1 := by
  have h : translation s ∈ unitary (Matrix Y Y ℂ) := by
    refine mem_unitaryGroup_iff.2 ?_
    ext u w
    rw [star_eq_conjTranspose, conjTranspose_translation, translation_mul_apply, translation,
      of_apply, inv_inv, mul_inv_cancel_left]
    by_cases h : u = w
    · subst h; simp
    · rw [one_apply_ne h, ite_eq_right (Ne.symm h)]
  exact CStarRing.norm_of_mem_unitary h |>.le

theorem commute_translation {s : Y} {A : Matrix Y Y ℂ}
    (h : ∀ u w, A (s * u) (s * w) = A u w) : Commute (translation s) A := by
  ext u w
  rw [translation_mul_apply, mul_translation_apply, ← h, mul_inv_cancel_left]

/-- The evolution under a diagonal Hamiltonian multiplies the matrix elements by phases. -/
theorem heisenbergEvolution_diagonal_apply {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ)
    (t : ℝ) (A : Matrix n n ℂ) (u w : n) :
    heisenbergEvolution (diagonal fun x ↦ (a x : ℂ)) t A u w =
      Complex.exp (Complex.I * (t * (a u - a w))) * A u w := by
  have h (s : ℝ) : hermitianUnitaryPath (diagonal fun x ↦ (a x : ℂ)) s =
      diagonal fun x ↦ Complex.exp (Complex.I * (s * a x)) := by
    have h1 : s • (Complex.I • diagonal fun x ↦ (a x : ℂ)) =
        diagonal fun x ↦ Complex.I * (s * a x) := by
      ext x y
      by_cases h : x = y
      · subst h; simp; ring
      · simp [h]
    rw [hermitianUnitaryPath, h1, exp_diagonal]
    congr 1
    funext x
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [heisenbergEvolution, h, h, mul_diagonal, diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Shift

/-! ### The dual model -/

section Dual

variable {V E P : Type*} [DecidableEq E] [Fintype P] [DecidableEq P] {G : Type*}
  [CommGroup G] [Fintype G] [DecidableEq G] {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x)

omit [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- The fluxes of the plaquettes, a homomorphism for an abelian group. -/
def flux : (E → G) →* (P → G) where
  toFun g p := (plaq p).2.holonomy g
  map_one' := funext fun _ ↦ Lattice.Path.holonomy_one _
  map_mul' g g' := funext fun _ ↦ Lattice.Path.holonomy_mul g g' _

omit [DecidableEq E] [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
theorem flux_apply (g : E → G) (p : P) : flux plaq g p = (plaq p).2.holonomy g :=
  rfl

omit [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
/-- The holonomy of a path without the links on which a configuration is not one. -/
theorem holonomy_eq_one_of_links {x y : V} (p : Λ.Path x y) {g : E → G}
    (h : ∀ e ∈ p.links, g e = 1) : p.holonomy g = 1 := by
  rw [← Lattice.Path.holonomy_one p]
  refine p.holonomy_congr fun e he ↦ h e ?_
  rw [Lattice.Path.links_eq_toFinset_linkList]
  exact List.mem_toFinset.2 he

omit [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
theorem holonomy_mulSingle_eq_one {x y : V} (p : Λ.Path x y) {e : E} (he : e ∉ p.links) (h : G) :
    p.holonomy (Pi.mulSingle e h) = 1 :=
  holonomy_eq_one_of_links p fun e' he' ↦ by
    have h1 : e' ≠ e := fun h1 ↦ he (h1 ▸ he')
    exact Pi.mulSingle_eq_of_ne (M := fun _ : E ↦ G) h1 h

/-- The plaquettes with the link `e`. -/
def plaquettesAt (e : E) : Finset P := Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links

/-- **The kinetic energy of a link in the dual model**, `Σ_h c(h) T(Φ(h_e))`. -/
def dualTerm (c : G → ℂ) (e : E) : Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ :=
  ∑ h, c h • translation (flux plaq (Pi.mulSingle e h))

/-- A translation of the fluxes on `S` is supported on `S`. -/
theorem translation_mem_supportedOperators {S : Finset P} {s : P → G} (hs : ∀ p ∉ S, s p = 1) :
    translation s ∈ supportedOperators (fun _ : P ↦ G) S := by
  refine mem_supportedOperators_iff.2 ⟨fun u w ⟨p, hp, h⟩ ↦ ite_eq_right fun h1 ↦ h ?_,
    fun u w u' w' h1 h2 h3 h4 ↦ ?_⟩
  · rw [h1, Pi.mul_apply, Pi.inv_apply, hs p hp, inv_one, one_mul]
  · have h5 : (w = s⁻¹ * u) ↔ (w' = s⁻¹ * u') := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun p ↦ ?_
      by_cases hp : p ∈ S
      · rw [Pi.mul_apply, Pi.mul_apply, h1 p hp, h2 p hp]
      · simp [hs p hp, h3 p hp, h4 p hp]
    simp only [translation, of_apply, h5]

omit [DecidableEq P] [Fintype G] [DecidableEq G] in
theorem flux_mulSingle_eq_one {e : E} {p : P} (h : p ∉ plaquettesAt plaq e) (a : G) :
    flux plaq (Pi.mulSingle e a) p = 1 :=
  holonomy_mulSingle_eq_one _ (fun h1 ↦ h (Finset.mem_filter.2 ⟨Finset.mem_univ p, h1⟩)) a

theorem dualTerm_mem (c : G → ℂ) (e : E) :
    dualTerm plaq c e ∈ supportedOperators (fun _ : P ↦ G) (plaquettesAt plaq e) :=
  sum_mem fun h _ ↦ SMulMemClass.smul_mem _ (translation_mem_supportedOperators fun _ hp ↦
    flux_mulSingle_eq_one plaq hp h)

omit [DecidableEq P] in
theorem isHermitian_dualTerm {c : G → ℂ} (hc : ∀ g, c g⁻¹ = star (c g)) (e : E) :
    (dualTerm plaq c e).IsHermitian := by
  rw [Matrix.IsHermitian, dualTerm, conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun h ↦ ?_
  rw [conjTranspose_smul, conjTranspose_translation, Equiv.inv_apply, hc, ← map_inv,
    ← Pi.mulSingle_inv]

theorem norm_dualTerm_le (c : G → ℂ) (e : E) : ‖dualTerm plaq c e‖ ≤ ∑ h, ‖c h‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ (norm_smul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_translation_le _)))

/-- **The kinetic energy of a link in the dual model with a phase**, `Σ_h c(h) η(h_e) T(Φ(h_e))`,
for a character `η` of the configurations. -/
def phasedTerm (η : (E → G) →* ℂ) (c : G → ℂ) (e : E) :
    Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ :=
  dualTerm plaq (fun h ↦ c h * η (Pi.mulSingle e h)) e

omit [DecidableEq P] in
theorem phasedTerm_one (c : G → ℂ) (e : E) : phasedTerm plaq 1 c e = dualTerm plaq c e := by
  simp [phasedTerm]

omit [DecidableEq E] in
/-- A character of absolute value one at the inverse. -/
theorem map_inv_eq_star {M : Type*} [Group M] {η : M →* ℂ} (hη : ∀ g, ‖η g‖ = 1) (g : M) :
    η g⁻¹ = star (η g) := by
  have h1 : η g ≠ 0 := norm_ne_zero_iff.1 (by rw [hη]; exact one_ne_zero)
  refine mul_left_cancel₀ h1 ?_
  rw [← map_mul, mul_inv_cancel, map_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hη]
  simp

omit [DecidableEq P] in
theorem isHermitian_phasedTerm {η : (E → G) →* ℂ} (hη : ∀ g, ‖η g‖ = 1) {c : G → ℂ}
    (hc : ∀ g, c g⁻¹ = star (c g)) (e : E) : (phasedTerm plaq η c e).IsHermitian :=
  isHermitian_dualTerm plaq (fun g ↦ by
    rw [hc, Pi.mulSingle_inv, map_inv_eq_star hη, star_mul']) e

variable {θ : (P → G) →* ℂ}

/-- The multiplication by a character of the fluxes. -/
def twist (θ : (P → G) →* ℂ) : Matrix (Config fun _ : P ↦ G) (Config fun _ : P ↦ G) ℂ :=
  diagonal θ

omit [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G] in
theorem twist_mul_conj (hθ : ∀ u, ‖θ u‖ = 1) (u : P → G) : θ u * star (θ u) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]
  simp

theorem twist_mem (hθ : ∀ u, ‖θ u‖ = 1) : twist θ ∈ unitaryGroup (Config fun _ : P ↦ G) ℂ := by
  refine mem_unitaryGroup_iff.2 ?_
  rw [star_eq_conjTranspose, twist, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  exact congrArg _ (funext fun u ↦ twist_mul_conj hθ u)

/-- The twist multiplies a translation by a phase. -/
theorem twist_translation (hθ : ∀ u, ‖θ u‖ = 1) (s : P → G) :
    twist θ * translation s * (twist θ)ᴴ = θ s • translation s := by
  ext u w
  rw [twist, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    translation, of_apply]
  split_ifs with h
  · have h1 : θ u = θ s * θ w := by rw [h, ← map_mul, mul_inv_cancel_left]
    rw [mul_one, mul_one, h1, mul_assoc]
    exact (congrArg _ (twist_mul_conj hθ w)).trans (mul_one _)
  · simp

/-- The twist of the dual terms is a phase. -/
theorem twist_dualTerm (hθ : ∀ u, ‖θ u‖ = 1) (c : G → ℂ) (e : E) :
    twist θ * dualTerm plaq c e * (twist θ)ᴴ = phasedTerm plaq (θ.comp (flux plaq)) c e := by
  rw [phasedTerm, dualTerm, dualTerm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, twist_translation hθ, smul_smul]
  rfl

/-- The complex conjugate of a character. -/
def conjChar {M : Type*} [Monoid M] (η : M →* ℂ) : M →* ℂ :=
  (starRingEnd ℂ : ℂ →* ℂ).comp η

/-- The function `g ↦ η(g) |ker Φ|^{-1/2} f(Φ(g))` of the configurations, for a character `η`. -/
def phasedPullback [Fintype E] (η : (E → G) →* ℂ) :
    EuclideanSpace ℂ (Config fun _ : P ↦ G) →ₗ[ℂ] EuclideanSpace ℂ (Config fun _ : E ↦ G) :=
  toEuclideanLin (diagonal η) ∘ₗ toEuclideanLin (pullback (flux plaq))

theorem phasedPullback_apply [Fintype E] (η : (E → G) →* ℂ)
    (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)) (g : E → G) :
    phasedPullback plaq η f g = η g * toEuclideanLin (pullback (flux plaq)) f g := by
  rw [phasedPullback, LinearMap.comp_apply]
  exact mulVec_diagonal _ _ _

/-- **The dual Hamiltonian with phases**: on the functions `η(g) f(Φ(g))` the Hamiltonian of the
gauge theory is the dual one with the phases of the complex conjugate of `η`. -/
theorem hilbertHamiltonian_phasedPullback [Fintype E] {η : (E → G) →* ℂ} (hη : ∀ g, ‖η g‖ = 1)
    (c : G → ℂ) (v : P → G → ℝ) (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)) :
    GroupElement.hilbertHamiltonian c (fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ))
        (phasedPullback plaq η f) =
      phasedPullback plaq η (toEuclideanLin
        (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a) (phasedTerm plaq (conjChar η) c))
          f - (∑ p, (v p 1 : ℂ)) • f) := by
  ext g
  rw [GroupElement.hilbertHamiltonian_apply, phasedPullback_apply, phasedPullback_apply,
    pullback_apply, pullback_apply, PiLp.sub_apply, PiLp.smul_apply]
  have h1 (e : E) : siteHop c e (WithLp.ofLp (phasedPullback plaq η f)) g =
      η g * ((((Real.sqrt (fibreCard (flux (G := G) plaq)))⁻¹ : ℝ) : ℂ) *
        toEuclideanLin (phasedTerm plaq (conjChar η) c e) f (flux plaq g)) := by
    rw [phasedTerm, dualTerm, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, PiLp.smul_apply, translation_apply, smul_eq_mul]
    refine (congrArg _ (phasedPullback_apply plaq _ _ _)).trans ?_
    rw [pullback_apply, map_mul η, map_mul (flux (G := G) plaq),
      Pi.mulSingle_inv, map_inv_eq_star hη, map_inv (flux (G := G) plaq)]
    change _ = η g * (_ * (c h * star (η (Pi.mulSingle e h)) * _))
    ring
  have h2 : toEuclideanLin (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a)
      (phasedTerm plaq (conjChar η) c)) f (flux plaq g) =
        (∑ p, ((v p 1 : ℂ) - v p ((plaq p).2.holonomy g))) * f (flux plaq g) +
          ∑ e, toEuclideanLin (phasedTerm plaq (conjChar η) c e) f (flux plaq g) := by
    rw [ProductVacuum.twistHamiltonian, map_add, LinearMap.add_apply, PiLp.add_apply, map_sum,
      LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    congr 1
    refine (mulVec_diagonal _ _ _).trans ?_
    simp [ProductVacuum.energy, flux_apply]
  simp only [h1, h2, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- **The dual Hamiltonian**: the isometry intertwines the Hamiltonian of the gauge theory with the
sum of the energies of the fluxes and of the dual kinetic terms. -/
theorem hilbertHamiltonian_pullback [Fintype E] (c : G → ℂ) (v : P → G → ℝ)
    (f : EuclideanSpace ℂ (Config fun _ : P ↦ G)) :
    GroupElement.hilbertHamiltonian c (fun g : E → G ↦ ∑ p, (v p ((plaq p).2.holonomy g) : ℂ))
        (toEuclideanLin (pullback (flux plaq)) f) =
      toEuclideanLin (pullback (flux plaq)) (toEuclideanLin
        (ProductVacuum.twistHamiltonian (fun p a ↦ v p 1 - v p a) (dualTerm plaq c)) f -
          (∑ p, (v p 1 : ℂ)) • f) := by
  have h := hilbertHamiltonian_phasedPullback plaq (η := 1) (by simp) c v f
  have h1 (f) : phasedPullback plaq (1 : (E → G) →* ℂ) f =
      toEuclideanLin (pullback (flux plaq)) f := by
    ext g
    rw [phasedPullback_apply, MonoidHom.one_apply, one_mul]
  have h2 : conjChar (1 : (E → G) →* ℂ) = 1 := MonoidHom.ext fun _ ↦ map_one (starRingEnd ℂ)
  have h3 : phasedTerm plaq 1 c = dualTerm plaq c := funext fun e ↦ phasedTerm_one plaq c e
  rwa [h1, h1, h2, h3] at h

end Dual

end AbelianDuality

end LGT

end
