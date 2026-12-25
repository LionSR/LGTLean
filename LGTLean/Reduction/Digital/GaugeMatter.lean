/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Realization.GroupElement
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.RingTheory.Idempotents

/-!
# The digital gauge–matter interaction

The gauge–matter term `H_GM(x, k) = λ ψ†_m(x) U_{mn}(x, k) ψ_n(x + k̂) + h.c.` couples three
degrees of freedom: the matter at both ends of a link and the link. The source obtains it from
the free tunnelling `H_t(x, k) = λ (ψ†_m(x) ψ_m(x + k̂) + h.c.)`, a two-body term of the matter,
by conjugation with a two-body interaction `𝒰_W(x, k)` of the link and the matter at `x`:
`H_GM = 𝒰_W H_t 𝒰_W†` (`EqHGM`), so that `𝒰_W e^{-i H_t τ} 𝒰_W† = e^{-i H_GM τ}` exactly.

The source defines `𝒰_W = e^{i Z_{mn} ψ†_m ψ_n}` through the logarithm of the link variable in
matrix space, and uses only `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`. Here `𝒰_W` is the gauge
transformation of the matter at `x` controlled by the group element of the link,
`𝒰_W = Σ_g |g⟩⟨g|_e ⊗ θ_g(x)`, with `θ` the gauge action of the matter. It is defined for every
matter site (bosonic or fermionic, in any representation) and needs no logarithm; it satisfies
the relation of the source by the transformation law of the matter
(`LGT.GaugeSystem.conj_gaugeMatterUnit_creation`), and with Jordan–Wigner fermions it turns the
free tunnelling along a link into the hopping term of the Kogut–Susskind Hamiltonian
(`LGT.GaugeSystem.IsGaugeMatterUnit.conj_hoppingTerm`).

The group-element states of a link are described by complete orthogonal idempotents `P_g` of
the link algebra, the projections `|g⟩⟨g|`, in which the link variable is diagonal:
`U_{mn} = Σ_g D(g)_{mn} P_g` (`LGT.GaugeLink.IsGroupElementBasis`), as in the group-element
realization (`LGT.GroupElement.isGroupElementBasis_gaugeLink`). The construction
`Σ_g P_g θ_g` of a unit from such idempotents and a commuting family of units is
`LGT.Digital.ctrlUnit`.

The links of the source's set `eh` start at even vertices and end at odd ones. For such a set the
interactions commute, and their product conjugates the sum of the free tunnelling terms to the
sum of the hopping terms (`LGT.GaugeSystem.conj_list_prod_gaugeMatterUnit`): `W_{eh}` is realized
in one parallel step, exactly.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the matter
gauge transformation (lines 158–211), `Z_{mn}` and `Zdagger` (lines 301–317), the gauge–matter
Hamiltonian (lines 410–418), and the section "The gauge-matter interactions" (lines 613–686):
`𝒰_W` (lines 623–627), `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}` (lines 635–639), `EqHGM` (lines 640–648),
the parallel sequence over the even horizontal links and `W_{eh}` (lines 667–686).

**Local fix (definition of `𝒰_W`):** `𝒰_W` is the controlled gauge transformation
`Σ_g |g⟩⟨g| ⊗ θ_g`, not `e^{i Z_{mn} ψ†_m ψ_n}` with the matrix logarithm of lines 301–317;
both satisfy the relation of lines 635–639, which is all the source uses, and they differ by a
diagonal operator of the link (a phase `det D(g)` on odd sites with the staggering of
lines 189–205), which commutes with `H_t`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

The statements about the lattice use only the relations collected in
`LGT.GaugeSystem.IsGaugeMatterUnit`. The controlled gauge transformation provides them for a finite
group, with the group-element states of a link given by finitely many projections;
`LGTLean.Reduction.Digital.GaugeMatterFunction` provides them for a compact group (lines 628–633).

## Main definitions

* `LGT.Digital.ctrlUnit` — the unit `Σ_g P_g θ_g`.
* `LGT.GaugeLink.IsGroupElementBasis` — projections onto the group elements of a link.
* `LGT.GaugeSystem.IsGaugeMatterUnit` — the relations of `𝒰_W` that the source uses.
* `LGT.GaugeSystem.gaugeMatterUnit` — the interaction `𝒰_W` of a link and the matter at a vertex.
* `LGT.GaugeSystem.freeHopping`, `LGT.GaugeSystem.hoppingTerm` — `ψ†_x · ψ_y` and `H_t(e)`.
* `LGT.GaugeSystem.gaugeMatterTerm` — `H_GM(e)`.
* `LGT.GaugeSystem.parallelGaugeMatterUnit` — the product of `𝒰_W` over a set of links.

## Main results

* `LGT.GaugeSystem.conj_gaugeMatterUnit_creation` — `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`
  (arXiv:1607.08121, lines 635–639).
* `LGT.GaugeSystem.IsGaugeMatterUnit.conj_freeHopping` — the free tunnelling along a link
  becomes the hopping term with the link variable.
* `LGT.GaugeSystem.IsGaugeMatterUnit.conj_hoppingTerm` — `H_GM = 𝒰_W H_t 𝒰_W†` (`EqHGM`).
* `LGT.GaugeSystem.gaugeMatter_evolution` — `𝒰_W e^{c H_t} 𝒰_W† = e^{c H_GM}`.
* `LGT.GaugeSystem.conj_list_prod_gaugeMatterUnit`, `LGT.GaugeSystem.parallelGaugeMatter_evolution`
  — the parallel step over links starting at distinct vertices none of which ends a link of the
  set: `𝒰^{eh}_W 𝒰^{eh}_t 𝒰^{eh†}_W = W_{eh}` (lines 667–684).
-/

open Matrix

noncomputable section

namespace LGT

namespace Digital

section CtrlUnit

variable {𝒜 G : Type*} [Ring 𝒜] [Fintype G]

theorem sum_mul_sum_eq_of_orthogonal {P a b : G → 𝒜} (hP : OrthogonalIdempotents P)
    (h : ∀ g k, Commute (P k) (a g)) :
    (∑ g, P g * a g) * ∑ k, P k * b k = ∑ g, P g * (a g * b g) := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single g]
  · rw [mul_assoc, ← mul_assoc (a g), ← (h g g).eq, mul_assoc, ← mul_assoc,
      (hP.idem g).eq]
  · intro k _ hk
    rw [mul_assoc, ← mul_assoc (a g), ← (h g k).eq, mul_assoc, ← mul_assoc,
      hP.ortho (Ne.symm hk), zero_mul]
  · simp

variable [Group G]

/-- **A controlled unit** `Σ_g P_g θ_g` of complete orthogonal idempotents `P_g` and a family of
units `θ_g` commuting with them: on the range of `P_g` it acts as `θ_g`. Its inverse is
`Σ_g P_g θ_g⁻¹`. -/
def ctrlUnit (P : G → 𝒜) (θ : G →* 𝒜ˣ) (hP : CompleteOrthogonalIdempotents P)
    (hPθ : ∀ g h, Commute (P g) (θ h : 𝒜)) : 𝒜ˣ where
  val := ∑ g, P g * θ g
  inv := ∑ g, P g * ↑(θ g)⁻¹
  val_inv := by
    rw [sum_mul_sum_eq_of_orthogonal hP.toOrthogonalIdempotents fun g k ↦ hPθ k g]
    simp [hP.complete]
  inv_val := by
    rw [sum_mul_sum_eq_of_orthogonal hP.toOrthogonalIdempotents fun g k ↦
      (hPθ k g).units_inv_right]
    simp [hP.complete]

variable {P : G → 𝒜} {θ : G →* 𝒜ˣ} {hP : CompleteOrthogonalIdempotents P}
  {hPθ : ∀ g h, Commute (P g) (θ h : 𝒜)}

theorem ctrlUnit_val : (ctrlUnit P θ hP hPθ : 𝒜) = ∑ g, P g * θ g :=
  rfl

theorem ctrlUnit_inv_val : (↑(ctrlUnit P θ hP hPθ)⁻¹ : 𝒜) = ∑ g, P g * ↑(θ g)⁻¹ :=
  rfl

/-- **Conjugation by a controlled unit**: an element commuting with the idempotents is
conjugated by `θ_g` on the range of `P_g`. -/
theorem ctrlUnit_mul_mul_inv {x : 𝒜} (hx : ∀ g, Commute (P g) x) :
    (ctrlUnit P θ hP hPθ : 𝒜) * x * ↑(ctrlUnit P θ hP hPθ)⁻¹ =
      ∑ g, P g * (θ g * x * ↑(θ g)⁻¹) := by
  rw [ctrlUnit_val, ctrlUnit_inv_val, Finset.sum_mul]
  simp only [mul_assoc]
  rw [sum_mul_sum_eq_of_orthogonal hP.toOrthogonalIdempotents fun g k ↦
    (hPθ k g).mul_right (hx k)]
  simp only [mul_assoc]

/-- A controlled unit commutes with what commutes with the idempotents and the units. -/
theorem commute_ctrlUnit {x : 𝒜} (hx : ∀ g, Commute (P g) x) (hθ : ∀ g, Commute (θ g : 𝒜) x) :
    Commute (ctrlUnit P θ hP hPθ : 𝒜) x :=
  Commute.sum_left _ _ _ fun g _ ↦ (hx g).mul_left (hθ g)

end CtrlUnit

theorem commute_list_sum {R : Type*} [NonUnitalNonAssocSemiring R] {a : R} :
    ∀ {l : List R}, (∀ b ∈ l, Commute a b) → Commute a l.sum
  | [], _ => Commute.zero_right a
  | b :: l, h => by
    rw [List.sum_cons]
    exact (h b List.mem_cons_self).add_right
      (commute_list_sum fun c hc ↦ h c (List.mem_cons_of_mem b hc))

theorem commute_list_prod_units {M : Type*} [Monoid M] {z : M} :
    ∀ {l : List Mˣ}, (∀ u ∈ l, Commute (u : M) z) → Commute ((l.prod : Mˣ) : M) z
  | [], _ => by simp
  | u :: l, h => by
    rw [List.prod_cons, Units.val_mul]
    exact (h u List.mem_cons_self).mul_left
      (commute_list_prod_units fun v hv ↦ h v (List.mem_cons_of_mem u hv))

end Digital

/-! ### Group-element projections of a link -/

namespace GaugeLink

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- **Projections onto the group elements of a link**: complete orthogonal idempotents `P_g`,
the projections `|g⟩⟨g|`, in which the link variable and the reverse link variable are diagonal,
`U_{mn} = Σ_g D(g)_{mn} P_g` and `Urev_{mn} = Σ_g D(g⁻¹)_{mn} P_g`. Source: arXiv:1607.08121,
`Ujmndef`, lines 227–231. -/
structure IsGroupElementBasis (ℓ : GaugeLink D A) (P : G → A) : Prop where
  /-- The projections are complete orthogonal idempotents. -/
  complete : CompleteOrthogonalIdempotents P
  /-- `U_{mn} = Σ_g D(g)_{mn} P_g`. -/
  U_eq : ∀ a b, ℓ.U a b = ∑ g, D g a b • P g
  /-- `Urev_{mn} = Σ_g D(g⁻¹)_{mn} P_g`. -/
  Urev_eq : ∀ a b, ℓ.Urev a b = ∑ g, D g⁻¹ a b • P g

variable {ℓ : GaugeLink D A} {P : G → A}

/-- A combination of the projections commutes with each of them. -/
theorem IsGroupElementBasis.commute_sum (hP : ℓ.IsGroupElementBasis P) (c : G → 𝕜) (g : G) :
    Commute (P g) (∑ h, c h • P h) := by
  classical
  refine Commute.sum_right _ _ _ fun h _ ↦ (Commute.smul_right ?_ _)
  rw [Commute, SemiconjBy, hP.complete.mul_eq, hP.complete.mul_eq]
  by_cases hgh : g = h
  · subst hgh
    rfl
  · simp [hgh, Ne.symm hgh]

/-- The images of the projections under an algebra homomorphism are complete orthogonal
idempotents. -/
theorem IsGroupElementBasis.map_complete (hP : ℓ.IsGroupElementBasis P) {B : Type*} [Ring B]
    [Algebra 𝕜 B] (f : A →ₐ[𝕜] B) : CompleteOrthogonalIdempotents fun g ↦ f (P g) :=
  hP.complete.map (f : A →+* B)

theorem IsGroupElementBasis.commute_U (hP : ℓ.IsGroupElementBasis P) (g : G) (a b : n) :
    Commute (P g) (ℓ.U a b) := by
  rw [hP.U_eq]
  exact hP.commute_sum _ g

theorem IsGroupElementBasis.commute_Urev (hP : ℓ.IsGroupElementBasis P) (g : G) (a b : n) :
    Commute (P g) (ℓ.Urev a b) := by
  rw [hP.Urev_eq]
  exact hP.commute_sum _ g

/-- A link with projections onto the group elements is invertible: `U` and `Urev` act on the
range of `P_g` as the inverse matrices `D(g)` and `D(g⁻¹)`. -/
theorem IsGroupElementBasis.isInvertible (hP : ℓ.IsGroupElementBasis P) : ℓ.IsInvertible := by
  classical
  have key : ∀ {f f' : G → Matrix n n 𝕜}, (∀ g, f g * f' g = 1) → ∀ a b,
      ∑ c, (∑ g, f g a c • P g) * ∑ h, f' h c b • P h = (1 : Matrix n n A) a b := by
    intro f f' h a b
    simp only [Finset.sum_mul_sum, smul_mul_smul_comm, hP.complete.mul_eq, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
    split_ifs <;> simp [hP.complete.complete]
  constructor <;> refine Matrix.ext fun a b ↦ ?_ <;>
    simp only [Matrix.mul_apply, hP.U_eq, hP.Urev_eq]
  · exact key (fun g ↦ by rw [← map_mul, mul_inv_cancel, map_one]) a b
  · exact key (fun g ↦ by rw [← map_mul, inv_mul_cancel, map_one]) a b

end GaugeLink

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*}
  [Fintype n] [DecidableEq n]

omit [Group G] in
theorem sum_smul_diagEnd_single (c : G → 𝕜) :
    ∑ g, c g • diagEnd (Pi.single g (1 : 𝕜)) = diagEnd c :=
  Finsupp.lhom_ext fun x a ↦ by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, diagEnd_single, Finsupp.smul_single,
      Pi.single_apply, smul_eq_mul, ← Finsupp.single_finsetSum]
    congr 1
    simp

/-- **The group-element realization has group-element projections**: `P_g = |g⟩⟨g|`, the
diagonal operator of the indicator of `g`. -/
theorem isGroupElementBasis_gaugeLink (D : G →* Matrix n n 𝕜) :
    (gaugeLink D).IsGroupElementBasis fun g ↦ diagEnd (Pi.single g (1 : 𝕜)) where
  complete := by
    refine ⟨⟨fun g ↦ ?_, fun g h hgh ↦ ?_⟩, ?_⟩
    · rw [IsIdempotentElem, diagEnd_mul, ← Pi.single_mul, mul_one]
    · exact Finsupp.lhom_ext fun x a ↦ by
        by_cases hx : x = h
        · subst hx
          simp [diagEnd_single, hgh]
        · simp [diagEnd_single, hx]
    · simpa using sum_smul_diagEnd_single (𝕜 := 𝕜) (1 : G → 𝕜)
  U_eq a b := by
    rw [sum_smul_diagEnd_single]
    rfl
  Urev_eq a b := by
    rw [sum_smul_diagEnd_single]
    rfl

end GroupElement

/-! ### The gauge–matter interaction in a gauge system -/

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n]
  [DecidableEq n] {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- The gauge transformations of the matter at `x`, as units of the observables. -/
def matterChargeUnit (x : V) : G →* 𝒜ˣ :=
  (Units.map (S.matterEmb x : AM x →* 𝒜)).comp (S.matter x).charge

omit [Fintype G] in
@[simp]
theorem matterChargeUnit_val (x : V) (g : G) :
    (S.matterChargeUnit x g : 𝒜) = S.matterEmb x ((S.matter x).charge g) :=
  rfl

omit [Fintype G] in
@[simp]
theorem matterChargeUnit_inv_val (x : V) (g : G) :
    (↑(S.matterChargeUnit x g)⁻¹ : 𝒜) = S.matterEmb x ↑((S.matter x).charge g)⁻¹ :=
  rfl

omit [Fintype G] in
theorem commute_linkEmb_matterChargeUnit {e : E} (x : V) (P : G → AL e) (g h : G) :
    Commute (S.linkEmb e (P g)) (S.matterChargeUnit x h : 𝒜) :=
  S.link_matter_commute e x _ _

variable {e : E} {P : G → AL e}

/-- **The gauge–matter interaction** `𝒰_W(x, e) = Σ_g |g⟩⟨g|_e ⊗ θ_g(x)`: the gauge
transformation of the matter at `x` controlled by the group element of the link `e`. For the
link `(x, k)` starting at `x` this is the interaction of arXiv:1607.08121, lines 623–627. -/
def gaugeMatterUnit (hP : (S.link e).IsGroupElementBasis P) (x : V) : 𝒜ˣ :=
  Digital.ctrlUnit (fun g ↦ S.linkEmb e (P g)) (S.matterChargeUnit x)
    (hP.map_complete (S.linkEmb e)) (S.commute_linkEmb_matterChargeUnit x P)

variable (hP : (S.link e).IsGroupElementBasis P)

theorem gaugeMatterUnit_val (x : V) :
    (S.gaugeMatterUnit hP x : 𝒜) =
      ∑ g, S.linkEmb e (P g) * S.matterEmb x ((S.matter x).charge g) :=
  rfl

variable {S} in
/-- **The parallel gauge–matter interaction** `𝒰^{eh}_W = Π_{e} 𝒰_W(src e, e)` over a list of
links, each interacting with the matter at its source. Source: arXiv:1607.08121,
lines 667–673. -/
def parallelGaugeMatterUnit {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
    (l : List E) : 𝒜ˣ :=
  (l.map fun e ↦ S.gaugeMatterUnit (hQ e) (Λ.src e)).prod

/-- `𝒰_W` conjugates the matter at `x` by `θ_g` on the group element `g` of the link. -/
theorem conj_gaugeMatterUnit_matterEmb (x : V) (b : AM x) :
    conjAlgEquiv 𝕜 (S.gaugeMatterUnit hP x) (S.matterEmb x b) =
      ∑ g, S.linkEmb e (P g) * S.matterEmb x (conjAlgEquiv 𝕜 ((S.matter x).charge g) b) := by
  rw [conjAlgEquiv_apply, gaugeMatterUnit, Digital.ctrlUnit_mul_mul_inv fun g ↦
    S.link_matter_commute e x _ _]
  simp [map_mul]

theorem linkEmb_U_apply (hP : (S.link e).IsGroupElementBasis P) (a b : n) :
    S.U e a b = ∑ g, D g a b • S.linkEmb e (P g) := by
  simp [U, AlgHom.mapMatrix_apply, hP.U_eq, map_sum, map_smul]

theorem linkEmb_Urev_apply (hP : (S.link e).IsGroupElementBasis P) (a b : n) :
    S.Urev e a b = ∑ g, D g⁻¹ a b • S.linkEmb e (P g) := by
  simp [Urev, AlgHom.mapMatrix_apply, hP.Urev_eq, map_sum, map_smul]

/-- **`𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`**: the interaction attaches the link variable to the creation
multiplet of the matter at `x`. Source: arXiv:1607.08121, lines 635–639. -/
theorem conj_gaugeMatterUnit_creation (x : V) (a : n) :
    conjAlgEquiv 𝕜 (S.gaugeMatterUnit hP x) (S.creation x a) = (S.creation x ᵥ* S.U e) a := by
  have h := fun g ↦ congrFun ((S.matter x).charge_ψdag g) a
  simp only [Function.comp_apply, vecMul, dotProduct, liftMatrix_apply] at h
  rw [creation, Function.comp_apply, conj_gaugeMatterUnit_matterEmb]
  simp only [h, vecMul, dotProduct, Function.comp_apply, S.linkEmb_U_apply hP,
    map_sum, map_mul, AlgHom.commutes, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← mul_assoc, (S.link_matter_commute e x _ _).eq, mul_assoc, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- `𝒰_W ψ_n 𝒰_W† = Urev_{nm} ψ_m`, the Hermitian conjugate of the relation of
arXiv:1607.08121, lines 635–639. -/
theorem conj_gaugeMatterUnit_annihilation (x : V) (a : n) :
    conjAlgEquiv 𝕜 (S.gaugeMatterUnit hP x) (S.annihilation x a) =
      (S.Urev e *ᵥ S.annihilation x) a := by
  have h := fun g ↦ congrFun ((S.matter x).charge_ψ g) a
  simp only [Function.comp_apply, mulVec, dotProduct, liftMatrix_apply] at h
  rw [annihilation, Function.comp_apply, conj_gaugeMatterUnit_matterEmb]
  simp only [h, mulVec, dotProduct, Function.comp_apply, S.linkEmb_Urev_apply hP,
    map_sum, map_mul, AlgHom.commutes, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← mul_assoc, Algebra.smul_def, ← Algebra.commutes]

/-! #### Commutation -/

theorem commute_gaugeMatterUnit_matterEmb_of_ne {x y : V} (hy : y ≠ x) (b : AM y) :
    Commute (S.gaugeMatterUnit hP x : 𝒜) (S.matterEmb y b) :=
  Digital.commute_ctrlUnit (fun _ ↦ S.link_matter_commute e y _ _)
    fun _ ↦ S.matter_commute (Ne.symm hy) _ _

theorem commute_gaugeMatterUnit_matterEmb_of_mem_invariants (x : V) {b : AM x}
    (hb : b ∈ (S.matter x).invariants) :
    Commute (S.gaugeMatterUnit hP x : 𝒜) (S.matterEmb x b) :=
  Digital.commute_ctrlUnit (fun _ ↦ S.link_matter_commute e x _ _)
    fun g ↦ ((S.matter x).mem_invariants_iff.mp hb g).map (S.matterEmb x)

theorem commute_gaugeMatterUnit_linkEmb_of_ne {e' : E} (he : e' ≠ e) (x : V) (b : AL e') :
    Commute (S.gaugeMatterUnit hP x : 𝒜) (S.linkEmb e' b) :=
  Digital.commute_ctrlUnit (fun _ ↦ S.link_commute (Ne.symm he) _ _)
    fun _ ↦ (S.link_matter_commute e' x _ _).symm

/-- `𝒰_W` commutes with the link variables of every link: they are diagonal in the
group-element basis. -/
theorem commute_gaugeMatterUnit_U (x : V) (e' : E) (a b : n) :
    Commute (S.gaugeMatterUnit hP x : 𝒜) (S.U e' a b) := by
  by_cases he : e' = e
  · subst he
    refine Digital.commute_ctrlUnit (fun g ↦ ?_) fun _ ↦ (S.link_matter_commute e' x _ _).symm
    exact (hP.commute_U g a b).map (S.linkEmb e')
  · exact S.commute_gaugeMatterUnit_linkEmb_of_ne hP he x _

theorem commute_gaugeMatterUnit_Urev (x : V) (e' : E) (a b : n) :
    Commute (S.gaugeMatterUnit hP x : 𝒜) (S.Urev e' a b) := by
  by_cases he : e' = e
  · subst he
    refine Digital.commute_ctrlUnit (fun g ↦ ?_) fun _ ↦ (S.link_matter_commute e' x _ _).symm
    exact (hP.commute_Urev g a b).map (S.linkEmb e')
  · exact S.commute_gaugeMatterUnit_linkEmb_of_ne hP he x _

/-! #### Jordan–Wigner fermions -/

/-- **A gauge–matter interaction of the link `e` and the matter at `x`**: a unit `u` of the
observables with `u ψ†_n(x) u⁻¹ = ψ†_m(x) U_{mn}(e)` and the conjugate relation for `ψ(x)`, that
commutes with the matter at the other vertices, with the invariant matter operators at `x` and
with the link variables. This is all the source uses of its `𝒰_W`. Source: arXiv:1607.08121,
lines 623–648. -/
structure IsGaugeMatterUnit (e : E) (x : V) (u : 𝒜ˣ) : Prop where
  /-- `u ψ†_n u⁻¹ = ψ†_m U_{mn}`. -/
  conj_creation : ∀ a, conjAlgEquiv 𝕜 u (S.creation x a) = (S.creation x ᵥ* S.U e) a
  /-- `u ψ_m u⁻¹ = (U†)_{mn} ψ_n`. -/
  conj_annihilation : ∀ a,
    conjAlgEquiv 𝕜 u (S.annihilation x a) = (S.Urev e *ᵥ S.annihilation x) a
  /-- `u` commutes with the matter at the other vertices. -/
  commute_matterEmb_of_ne : ∀ {y : V}, y ≠ x → ∀ b : AM y, Commute (u : 𝒜) (S.matterEmb y b)
  /-- `u` commutes with the invariant operators of the matter at `x`. -/
  commute_matterEmb_of_mem_invariants : ∀ {b : AM x}, b ∈ (S.matter x).invariants →
    Commute (u : 𝒜) (S.matterEmb x b)
  /-- `u` commutes with the link variables. -/
  commute_U : ∀ (e' : E) (a b : n), Commute (u : 𝒜) (S.U e' a b)
  /-- `u` commutes with the reverse link variables. -/
  commute_Urev : ∀ (e' : E) (a b : n), Commute (u : 𝒜) (S.Urev e' a b)

/-- The controlled gauge transformation `Σ_g |g⟩⟨g|_e ⊗ θ_g(x)` is a gauge–matter interaction. -/
theorem isGaugeMatterUnit_gaugeMatterUnit (x : V) :
    S.IsGaugeMatterUnit e x (S.gaugeMatterUnit hP x) where
  conj_creation := S.conj_gaugeMatterUnit_creation hP x
  conj_annihilation := S.conj_gaugeMatterUnit_annihilation hP x
  commute_matterEmb_of_ne := S.commute_gaugeMatterUnit_matterEmb_of_ne hP
  commute_matterEmb_of_mem_invariants :=
    S.commute_gaugeMatterUnit_matterEmb_of_mem_invariants hP x
  commute_U := S.commute_gaugeMatterUnit_U hP x
  commute_Urev := S.commute_gaugeMatterUnit_Urev hP x

omit [Fintype G]

variable {S} {e : E} {x : V} {u : 𝒜ˣ} (hu : S.IsGaugeMatterUnit e x u)

variable (τ : ∀ v, AM v) (hτ : ∀ v, τ v ∈ (S.matter v).invariants)
include hu hτ

theorem IsGaugeMatterUnit.commute_jwStringOn (s : Finset V) :
    Commute (u : 𝒜) (S.jwStringOn τ s) := by
  refine Finset.noncommProd_commute _ _ _ _ fun l _ ↦ ?_
  by_cases hl : l = x
  · subst hl
    exact hu.commute_matterEmb_of_mem_invariants (hτ l)
  · exact hu.commute_matterEmb_of_ne hl _

omit hu hτ in
theorem commute_jwStringOn_linkEmb (S : GaugeSystem Λ D AL AM 𝒜) (s : Finset V) (e' : E)
    (b : AL e') : Commute (S.jwStringOn τ s) (S.linkEmb e' b) :=
  (Finset.noncommProd_commute _ _ _ _ fun l _ ↦ S.link_matter_commute e' l b (τ l)).symm

variable [LinearOrder V] [Fintype V]

/-- `u` attaches the link variable to the global creation multiplet at `x`. -/
theorem IsGaugeMatterUnit.conj_jwCreation (a : n) :
    conjAlgEquiv 𝕜 u (S.jwCreation τ x a) = (S.jwCreation τ x ᵥ* S.U e) a := by
  rw [jwCreation, map_mul, conjAlgEquiv_apply_of_commute (a := S.jwString τ x)
    (hu.commute_jwStringOn τ hτ _), hu.conj_creation]
  simp only [vecMul, dotProduct, jwCreation, Finset.mul_sum, mul_assoc]

/-- `u` attaches the reverse link variable to the global annihilation multiplet at `x`. -/
theorem IsGaugeMatterUnit.conj_jwAnnihilation (a : n) :
    conjAlgEquiv 𝕜 u (S.jwAnnihilation τ x a) = (S.Urev e *ᵥ S.jwAnnihilation τ x) a := by
  rw [jwAnnihilation, map_mul, conjAlgEquiv_apply_of_commute (a := S.jwString τ x)
    (hu.commute_jwStringOn τ hτ _), hu.conj_annihilation]
  simp only [mulVec, dotProduct, jwAnnihilation, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hc : Commute (S.jwString τ x) (S.Urev e a b) := S.commute_jwStringOn_linkEmb τ _ e _
  rw [hc.eq]

theorem IsGaugeMatterUnit.commute_jwCreation_of_ne {y : V} (hy : y ≠ x) (a : n) :
    Commute (u : 𝒜) (S.jwCreation τ y a) :=
  (hu.commute_jwStringOn τ hτ _).mul_right (hu.commute_matterEmb_of_ne hy _)

theorem IsGaugeMatterUnit.commute_jwAnnihilation_of_ne {y : V} (hy : y ≠ x) (a : n) :
    Commute (u : 𝒜) (S.jwAnnihilation τ y a) :=
  (hu.commute_jwStringOn τ hτ _).mul_right (hu.commute_matterEmb_of_ne hy _)

omit hu hτ

variable (S) in
/-- **The free tunnelling** `ψ†_x · ψ_y = Σ_m ψ†_m(x) ψ_m(y)` between two vertices, with no link
variable. Source: arXiv:1607.08121, lines 640–644. -/
def freeHopping (x y : V) : 𝒜 :=
  S.jwCreation τ x ⬝ᵥ S.jwAnnihilation τ y

variable (S) in
/-- **The free tunnelling term of a link** `H_t(e) = t ψ†_x ψ_y + t' ψ†_y ψ_x` from the source
`x` to the target `y` of `e`; for `t' = t̄` this is `λ (ψ†_m(x) ψ_m(y) + h.c.)`. Source:
arXiv:1607.08121, lines 640–644. -/
def hoppingTerm (t t' : 𝕜) (e : E) : 𝒜 :=
  t • S.freeHopping τ (Λ.src e) (Λ.dst e) + t' • S.freeHopping τ (Λ.dst e) (Λ.src e)

variable (S) in
/-- **The gauge–matter term of a link** `H_GM(e) = t ψ†_x U_e ψ_y + t' ψ†_y U_e† ψ_x`, the hopping
terms of the Kogut–Susskind Hamiltonian along `e` and back. Source: arXiv:1607.08121,
lines 410–418 and 616–621. -/
def gaugeMatterTerm (t t' : 𝕜) (e : E) : 𝒜 :=
  t • S.fermionHopping τ (.forward e (.nil (Λ.dst e))) +
    t' • S.fermionHopping τ (.backward e (.nil (Λ.src e)))

section Source

omit hu
variable (hs : S.IsGaugeMatterUnit e (Λ.src e) u)
include hs hτ

/-- **The interaction gauges the free tunnelling along its link**: conjugating `ψ†_x · ψ_y` by
`𝒰_W(x, e)`, for `e` from `x` to `y ≠ x`, gives the hopping term `ψ†_x U_e ψ_y`. Source:
arXiv:1607.08121, lines 635–648. -/
theorem IsGaugeMatterUnit.conj_freeHopping (he : Λ.src e ≠ Λ.dst e) :
    conjAlgEquiv 𝕜 u (S.freeHopping τ (Λ.src e) (Λ.dst e)) =
      S.fermionHopping τ (.forward e (.nil (Λ.dst e))) := by
  rw [fermionHopping, wilsonLine_forward, wilsonLine_nil, Matrix.mul_one, dotProduct_mulVec,
    freeHopping, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, hs.conj_jwCreation τ hτ, conjAlgEquiv_apply_of_commute
    (hs.commute_jwAnnihilation_of_ne τ hτ he.symm a)]

/-- The free tunnelling back along the link becomes `ψ†_y U_e† ψ_x`. Source: arXiv:1607.08121,
lines 635–648. -/
theorem IsGaugeMatterUnit.conj_freeHopping_rev (he : Λ.src e ≠ Λ.dst e) :
    conjAlgEquiv 𝕜 u (S.freeHopping τ (Λ.dst e) (Λ.src e)) =
      S.fermionHopping τ (.backward e (.nil (Λ.src e))) := by
  rw [fermionHopping, wilsonLine_backward, wilsonLine_nil, Matrix.mul_one, freeHopping,
    dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, hs.conj_jwAnnihilation τ hτ, conjAlgEquiv_apply_of_commute
    (hs.commute_jwCreation_of_ne τ hτ he.symm a)]

/-- **`H_GM = 𝒰_W H_t 𝒰_W†`** (`EqHGM`): the interaction of the link with the matter at its
source turns the free tunnelling term of the link into its gauge–matter term. Source:
arXiv:1607.08121, `EqHGM`, lines 644–648. -/
theorem IsGaugeMatterUnit.conj_hoppingTerm (he : Λ.src e ≠ Λ.dst e) (t t' : 𝕜) :
    conjAlgEquiv 𝕜 u (S.hoppingTerm τ t t' e) = S.gaugeMatterTerm τ t t' e := by
  rw [hoppingTerm, gaugeMatterTerm, map_add, map_smul, map_smul, hs.conj_freeHopping τ hτ he,
    hs.conj_freeHopping_rev τ hτ he]

end Source

include hu

omit [LinearOrder V] [Fintype V] in
theorem IsGaugeMatterUnit.commute_wilsonLine :
    ∀ {y z : V} (p : Λ.Path y z) (a b : n), Commute (u : 𝒜) (S.wilsonLine p a b)
  | _, _, .nil _, a, b => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split
    · exact Commute.one_right _
    · exact Commute.zero_right _
  | _, _, .forward e' p, a, b => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hu.commute_U e' a c).mul_right (commute_wilsonLine p c b)
  | _, _, .backward e' p, a, b => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact Commute.sum_right _ _ _ fun c _ ↦
      (hu.commute_Urev e' a c).mul_right (commute_wilsonLine p c b)

include hτ

/-- `𝒰_W(x, e)` commutes with every hopping term whose end points differ from `x`. -/
theorem IsGaugeMatterUnit.commute_fermionHopping {y z : V} (hy : y ≠ x) (hz : z ≠ x)
    (p : Λ.Path y z) : Commute (u : 𝒜) (S.fermionHopping τ p) := by
  refine Commute.sum_right _ _ _ fun a _ ↦ (hu.commute_jwCreation_of_ne τ hτ hy a).mul_right ?_
  exact Commute.sum_right _ _ _ fun b _ ↦
    (hu.commute_wilsonLine p a b).mul_right (hu.commute_jwAnnihilation_of_ne τ hτ hz b)

theorem IsGaugeMatterUnit.commute_freeHopping {y z : V} (hy : y ≠ x) (hz : z ≠ x) :
    Commute (u : 𝒜) (S.freeHopping τ y z) :=
  Commute.sum_right _ _ _ fun a _ ↦ (hu.commute_jwCreation_of_ne τ hτ hy a).mul_right
    (hu.commute_jwAnnihilation_of_ne τ hτ hz a)

/-- `𝒰_W(x, e)` commutes with the free tunnelling term of a link not touching `x`. -/
theorem IsGaugeMatterUnit.commute_hoppingTerm {e' : E} (h₁ : Λ.src e' ≠ x) (h₂ : Λ.dst e' ≠ x)
    (t t' : 𝕜) : Commute (u : 𝒜) (S.hoppingTerm τ t t' e') :=
  ((hu.commute_freeHopping τ hτ h₁ h₂).smul_right t).add_right
    ((hu.commute_freeHopping τ hτ h₂ h₁).smul_right t')

/-- `𝒰_W(x, e)` commutes with the gauge–matter term of a link not touching `x`. -/
theorem IsGaugeMatterUnit.commute_gaugeMatterTerm {e' : E} (h₁ : Λ.src e' ≠ x)
    (h₂ : Λ.dst e' ≠ x) (t t' : 𝕜) : Commute (u : 𝒜) (S.gaugeMatterTerm τ t t' e') :=
  ((hu.commute_fermionHopping τ hτ h₁ h₂ _).smul_right t).add_right
    ((hu.commute_fermionHopping τ hτ h₂ h₁ _).smul_right t')

omit hu

/-! #### The parallel step -/

/-- **The parallel step over a set of links is exact**: if the links of `l` start at distinct
vertices and no link of `l` ends where one starts, as for the even horizontal links (`eh`),
the product of the interactions `𝒰_W(src e, e)` conjugates the sum of the free tunnelling terms
into the sum of the gauge–matter terms. Source: arXiv:1607.08121, lines 652–684. -/
theorem conj_list_prod_gaugeMatterUnit {u : E → 𝒜ˣ}
    (hu : ∀ e, S.IsGaugeMatterUnit e (Λ.src e) (u e)) (t t' : E → 𝕜) :
    ∀ (l : List E), (l.map Λ.src).Nodup → (∀ e ∈ l, ∀ e' ∈ l, Λ.src e ≠ Λ.dst e') →
      conjAlgEquiv 𝕜 (l.map u).prod (l.map fun e ↦ S.hoppingTerm τ (t e) (t' e) e).sum =
        (l.map fun e ↦ S.gaugeMatterTerm τ (t e) (t' e) e).sum
  | [], _, _ => by simp
  | e :: l, hl, hsd => by
    rw [List.map_cons, List.nodup_cons] at hl
    have hne : ∀ e' ∈ l, Λ.src e' ≠ Λ.src e := fun e' he' h ↦
      hl.1 (h ▸ List.mem_map_of_mem he')
    have hsd' : ∀ e₁ ∈ l, ∀ e₂ ∈ l, Λ.src e₁ ≠ Λ.dst e₂ := fun e₁ h₁ e₂ h₂ ↦
      hsd e₁ (List.mem_cons_of_mem e h₁) e₂ (List.mem_cons_of_mem e h₂)
    have hc : Commute ((l.map u).prod : 𝒜) (S.hoppingTerm τ (t e) (t' e) e) := by
      refine Digital.commute_list_prod_units fun v hv ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hv
      exact (hu e').commute_hoppingTerm τ hτ (fun h ↦ hne e' he' h.symm)
        (fun h ↦ hsd e' (List.mem_cons_of_mem e he') e List.mem_cons_self h.symm) _ _
    have hc' : Commute (u e : 𝒜) (l.map fun e ↦ S.gaugeMatterTerm τ (t e) (t' e) e).sum := by
      refine Digital.commute_list_sum fun b hb ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
      exact (hu e).commute_gaugeMatterTerm τ hτ (hne e' he')
        (fun h ↦ hsd e List.mem_cons_self e' (List.mem_cons_of_mem e he') h.symm) _ _
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, map_add, conjAlgEquiv_mul, conjAlgEquiv_mul,
      conjAlgEquiv_apply_of_commute hc, conj_list_prod_gaugeMatterUnit hu t t' l hl.2 hsd',
      conjAlgEquiv_apply_of_commute hc',
      (hu e).conj_hoppingTerm τ hτ (hsd e List.mem_cons_self e List.mem_cons_self)]

end GaugeSystem

/-! ### Exactness of the evolution -/

section Evolution

open NormedSpace

theorem exp_conjAlgEquiv {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]
    (u : 𝒜ˣ) (a : 𝒜) : exp (conjAlgEquiv ℂ u a) = conjAlgEquiv ℂ u (exp a) := by
  let _ : NormedAlgebra ℚ 𝒜 := NormedAlgebra.restrictScalars ℚ ℂ 𝒜
  exact exp_units_conj u a

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  (τ : ∀ v, AM v) (hτ : ∀ v, τ v ∈ (S.matter v).invariants) [LinearOrder V] [Fintype V]

include hτ

/-- **The digital gauge–matter step of a link is exact**: interacting the link with the matter
at its source, letting the fermions tunnel freely and undoing the interaction evolves by the
gauge–matter term, `𝒰_W e^{c H_t} 𝒰_W† = e^{c H_GM}`; with `c = -iτ` this is the realization of
`H_GM(x, k)` of arXiv:1607.08121, lines 652–658. -/
theorem gaugeMatter_evolution {e : E} {u : 𝒜ˣ} (hu : S.IsGaugeMatterUnit e (Λ.src e) u)
    (he : Λ.src e ≠ Λ.dst e) (t t' c : ℂ) :
    (u : 𝒜) * exp (c • S.hoppingTerm τ t t' e) * ↑u⁻¹ = exp (c • S.gaugeMatterTerm τ t t' e) := by
  rw [← hu.conj_hoppingTerm τ hτ he, ← map_smul, exp_conjAlgEquiv,
    conjAlgEquiv_apply]

/-- **The parallel gauge–matter step is exact**: `𝒰^{eh}_W 𝒰^{eh}_t 𝒰^{eh†}_W = W_{eh}` with
`𝒰^{eh}_t = e^{c Σ_e H_t(e)}` and `W_{eh} = e^{c Σ_e H_GM(e)}`, for links starting at distinct
vertices none of which ends a link of the set. Source: arXiv:1607.08121, lines 667–684. -/
theorem parallelGaugeMatter_evolution {u : E → 𝒜ˣ}
    (hu : ∀ e, S.IsGaugeMatterUnit e (Λ.src e) (u e)) (t t' : E → ℂ) (c : ℂ) (l : List E)
    (hl : (l.map Λ.src).Nodup) (hsd : ∀ e ∈ l, ∀ e' ∈ l, Λ.src e ≠ Λ.dst e') :
    ((l.map u).prod : 𝒜) * exp (c • (l.map fun e ↦ S.hoppingTerm τ (t e) (t' e) e).sum) *
        ↑(l.map u).prod⁻¹ =
      exp (c • (l.map fun e ↦ S.gaugeMatterTerm τ (t e) (t' e) e).sum) := by
  rw [← conj_list_prod_gaugeMatterUnit τ hτ hu t t' l hl hsd, ← map_smul, exp_conjAlgEquiv,
    conjAlgEquiv_apply]

end GaugeSystem

end Evolution

end LGT
