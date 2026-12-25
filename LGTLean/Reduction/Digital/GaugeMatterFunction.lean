/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLinkVariable
import LGTLean.Realization.FermionMatter
import LGTLean.Reduction.Digital.GaugeMatter
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The digital gauge–matter interaction for an arbitrary gauge group

For a compact group the group-element states `|g⟩` of a link are not vectors, and the interaction
`𝒰_W = ∫ dg |g⟩⟨g| ⊗ θ_g` of the source is not a sum over projections. It is still an operator:
the matrix entries of `θ_g` are functions of `g`, and functions of the group element are
operators of the link, the multiplication operators. So let `R` be an algebra of functions on `G`
that act on the link by an algebra homomorphism `M : R → A`, with `U_{mn} = M(D_{mn})`, and let
the entries of the gauge transformation `θ_g` of the matter, and of its inverse, lie in `R`.
Then `g ↦ θ_g` is an element `w` of `R ⊗ B`, for `B` the algebra of the matter site, and
`𝒰_W` is its image under `f ⊗ b ↦ M(f) b`. Identities between such elements are checked at every
`g` (`LGT.Digital.ext_evalAt`), and the transformation law of the matter gives
`𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}` (`LGT.GaugeSystem.isGaugeMatterUnit_functionUnit`). Everything
that `LGTLean.Reduction.Digital.GaugeMatter` proves of a gauge–matter interaction follows: `EqHGM`,
the exact step of a link and the exact parallel step over a set of links.

For a finite group, `R` is the algebra of all functions and `M(f) = Σ_g f(g) P_g`. For a compact
group, `R` is the algebra of continuous functions; the link of square-integrable functions on the
group is in `LGTLean.Realization.CompactLinkVariable`. The fermions of the source satisfy the
hypothesis for every `R` that contains the matrix entries of `D` and of its inverse
(`LGT.FermionFock.basisMatter_charge_mem_functionAlg`): the entries of `Λ(D(g))` are polynomials in
those of `D(g)`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`,
lines 623–648 for `𝒰_W` and `EqHGM`, and `Ujmndef`, lines 227–231, for the link variable as a
function of the group element.

## Main definitions

* `LGT.Digital.functionAlg` — the functions `G → B` with entries in `R`, a subalgebra.
* `LGT.GaugeLink.IsFunctionOfGroup` — the link variable is the function `D` of the group element.
* `LGT.GaugeSystem.functionUnit` — the interaction `𝒰_W`.

## Main results

* `LGT.GaugeSystem.isGaugeMatterUnit_functionUnit` — `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`.
* `LGT.CompactGroup.exists_isGaugeMatterUnit` — the interaction exists for a compact group on
  `L²(G)` and the staggered fermions of a continuous representation.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace Digital

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} (R : Subalgebra 𝕜 (G → 𝕜)) (B : Type*) [Ring B]
  [Algebra 𝕜 B]

/-- The value at `g` of an element of `R ⊗ B`: `f ⊗ b ↦ f(g) b`. -/
def evalAt (g : G) : R ⊗[𝕜] B →ₐ[𝕜] B :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId 𝕜 B).comp ((Pi.evalAlgHom 𝕜 (fun _ : G ↦ 𝕜) g).comp R.val)) (AlgHom.id 𝕜 B)
    fun _ _ ↦ Algebra.commutes _ _

variable {R B}

@[simp]
theorem evalAt_tmul (g : G) (f : R) (b : B) : evalAt R B g (f ⊗ₜ b) = (f : G → 𝕜) g • b := by
  rw [Algebra.smul_def]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- **An element of `R ⊗ B` is determined by its values** at the elements of `G`, for `B` free. -/
theorem ext_evalAt [Module.Free 𝕜 B] {z z' : R ⊗[𝕜] B}
    (h : ∀ g, evalAt R B g z = evalAt R B g z') : z = z' := by
  let b := Module.Free.chooseBasis 𝕜 B
  have key : ∀ (z : R ⊗[𝕜] B) i (g : G),
      (((b.baseChange R).repr z i : R) : G → 𝕜) g = b.repr (evalAt R B g z) i := fun z i g ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul f x => simp [Module.Basis.baseChange_repr_tmul, mul_comm]
    | add x y hx hy => simp [hx, hy]
  refine (b.baseChange R).repr.injective (Finsupp.ext fun i ↦ Subtype.ext (funext fun g ↦ ?_))
  rw [key, key, h]

variable (R B) in
/-- **The functions `G → B` with entries in `R`**: the image of `R ⊗ B`. -/
def functionAlg : Subalgebra 𝕜 (G → B) :=
  (AlgHom.pi fun g ↦ evalAt R B g).range

theorem mem_functionAlg {F : G → B} :
    F ∈ functionAlg R B ↔ ∃ z : R ⊗[𝕜] B, ∀ g, evalAt R B g z = F g :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, fun g ↦ congrFun hz g⟩, fun ⟨z, hz⟩ ↦ ⟨z, funext hz⟩⟩

theorem smul_mem_functionAlg {f : G → 𝕜} (hf : f ∈ R) (b : B) :
    (fun g ↦ f g • b) ∈ functionAlg R B :=
  mem_functionAlg.2 ⟨(⟨f, hf⟩ : R) ⊗ₜ b, fun g ↦ evalAt_tmul g _ _⟩

theorem const_mem_functionAlg (b : B) : (fun _ : G ↦ b) ∈ functionAlg R B := by
  simpa using smul_mem_functionAlg (R := R) (one_mem R) b

/-- Applying an algebra homomorphism to the values keeps the entries in `R`. -/
theorem map_mem_functionAlg {C : Type*} [Ring C] [Algebra 𝕜 C] (φ : B →ₐ[𝕜] C) {F : G → B}
    (hF : F ∈ functionAlg R B) : (fun g ↦ φ (F g)) ∈ functionAlg R C := by
  obtain ⟨z, hz⟩ := mem_functionAlg.1 hF
  refine mem_functionAlg.2 ⟨Algebra.TensorProduct.map (AlgHom.id 𝕜 R) φ z, fun g ↦ ?_⟩
  rw [← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul f x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Digital

namespace GaugeLink

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- **The link variable as a function of the group element**: the functions in `R` act on the
link by the algebra homomorphism `M`, and `U_{mn}` and `Urev_{mn}` are the operators of the
functions `g ↦ D(g)_{mn}` and `g ↦ D(g⁻¹)_{mn}`. This is
`U_{mn} = ∫ dg D(g)_{mn} |g⟩⟨g|` without the states `|g⟩`. Source: arXiv:1607.08121, `Ujmndef`,
lines 227–231. -/
structure IsFunctionOfGroup (ℓ : GaugeLink D A) {R : Subalgebra 𝕜 (G → 𝕜)} (M : R →ₐ[𝕜] A) :
    Prop where
  /-- `U_{mn}` is the operator of `g ↦ D(g)_{mn}`. -/
  U_eq : ∀ a b, ∃ f : R, (∀ g, (f : G → 𝕜) g = D g a b) ∧ M f = ℓ.U a b
  /-- `Urev_{mn}` is the operator of `g ↦ D(g⁻¹)_{mn}`. -/
  Urev_eq : ∀ a b, ∃ f : R, (∀ g, (f : G → 𝕜) g = D g⁻¹ a b) ∧ M f = ℓ.Urev a b

end GaugeLink

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  {R : Subalgebra 𝕜 (G → 𝕜)} {e : E} (M : R →ₐ[𝕜] AL e) (x : V)

/-- The operator `f ⊗ b ↦ M(f) b` of the link `e` and the matter at `x`. -/
def functionEmb : R ⊗[𝕜] AM x →ₐ[𝕜] 𝒜 :=
  Algebra.TensorProduct.lift ((S.linkEmb e).comp M) (S.matterEmb x)
    fun _ _ ↦ S.link_matter_commute e x _ _

@[simp]
theorem functionEmb_tmul (f : R) (b : AM x) :
    S.functionEmb M x (f ⊗ₜ b) = S.linkEmb e (M f) * S.matterEmb x b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- An observable commuting with the functions of the link `e` and the matter at `x` commutes
with every `Σ M(f) b`. -/
theorem commute_functionEmb {c : 𝒜} (h₁ : ∀ f, Commute (S.linkEmb e (M f)) c)
    (h₂ : ∀ b, Commute (S.matterEmb x b) c) (z : R ⊗[𝕜] AM x) :
    Commute (S.functionEmb M x z) c := by
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    rw [functionEmb_tmul]
    exact (h₁ f).mul_left (h₂ b)
  | add y z hy hz =>
    rw [map_add]
    exact hy.add_left hz

variable [Module.Free 𝕜 (AM x)]
  (hθ : (fun g ↦ ((S.matter x).charge g : AM x)) ∈ Digital.functionAlg R (AM x))
  (hθ' : (fun g ↦ ((S.matter x).charge g⁻¹ : AM x)) ∈ Digital.functionAlg R (AM x))

/-- **The gauge–matter interaction** `𝒰_W = ∫ dg |g⟩⟨g|_e ⊗ θ_g(x)` for an arbitrary group: the
image of the function `g ↦ θ_g`, whose entries are functions of the group element of the link.
Source: arXiv:1607.08121, lines 623–633. -/
def functionUnit : 𝒜ˣ :=
  Units.map (S.functionEmb M x : R ⊗[𝕜] AM x →* 𝒜)
    { val := (Digital.mem_functionAlg.1 hθ).choose
      inv := (Digital.mem_functionAlg.1 hθ').choose
      val_inv := Digital.ext_evalAt fun g ↦ by
        rw [map_mul, (Digital.mem_functionAlg.1 hθ).choose_spec,
          (Digital.mem_functionAlg.1 hθ').choose_spec, map_one, ← Units.val_mul, ← map_mul]
        simp
      inv_val := Digital.ext_evalAt fun g ↦ by
        rw [map_mul, (Digital.mem_functionAlg.1 hθ).choose_spec,
          (Digital.mem_functionAlg.1 hθ').choose_spec, map_one, ← Units.val_mul, ← map_mul]
        simp }

/-- **`𝒰_W` is a gauge–matter interaction for an arbitrary group**: `𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`,
the conjugate relation for `ψ`, and `𝒰_W` commutes with the matter at the other vertices, with
the invariant matter operators at `x` and with the link variables. Source: arXiv:1607.08121,
lines 635–639. -/
theorem isGaugeMatterUnit_functionUnit (hM : (S.link e).IsFunctionOfGroup M) :
    S.IsGaugeMatterUnit e x (S.functionUnit M x hθ hθ') := by
  obtain ⟨w, hw, hwu, hwi⟩ : ∃ w : (R ⊗[𝕜] AM x)ˣ,
      (∀ g, Digital.evalAt R (AM x) g w = (S.matter x).charge g) ∧
      (S.functionUnit M x hθ hθ' : 𝒜) = S.functionEmb M x w ∧
      (∀ z, conjAlgEquiv 𝕜 (S.functionUnit M x hθ hθ') (S.functionEmb M x z) =
        S.functionEmb M x (conjAlgEquiv 𝕜 w z)) :=
    ⟨_, (Digital.mem_functionAlg.1 hθ).choose_spec, rfl, fun z ↦ by
      rw [conjAlgEquiv_apply, conjAlgEquiv_apply, map_mul, map_mul]; rfl⟩
  have hw' : ∀ g, Digital.evalAt R (AM x) g ↑w⁻¹ = ↑((S.matter x).charge g)⁻¹ := fun g ↦ by
    have : Units.map (Digital.evalAt R (AM x) g : _ →* AM x) w = (S.matter x).charge g :=
      Units.ext (hw g)
    rw [← this]
    rfl
  have hmat : ∀ b, S.matterEmb x b = S.functionEmb M x (1 ⊗ₜ b) := fun b ↦ by simp
  have hlink : ∀ f, S.linkEmb e (M f) = S.functionEmb M x (f ⊗ₜ 1) := fun b ↦ by simp
  have hcU : ∀ f, Commute (S.functionUnit M x hθ hθ' : 𝒜) (S.linkEmb e (M f)) := fun f ↦ by
    rw [hwu, hlink]
    refine Commute.map ?_ (S.functionEmb M x)
    exact Digital.ext_evalAt fun g ↦ by simp
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun {y} hy b ↦ ?_, fun {b} hb ↦ ?_, fun e' a b ↦ ?_,
    fun e' a b ↦ ?_⟩
  · choose f hf hfU using fun b ↦ hM.U_eq b a
    have h : conjAlgEquiv 𝕜 w (1 ⊗ₜ (S.matter x).ψdag a) =
        ∑ b, f b ⊗ₜ[𝕜] (S.matter x).ψdag b := Digital.ext_evalAt fun g ↦ by
      have := congrFun ((S.matter x).charge_ψdag g) a
      simp only [Function.comp_apply, conjAlgEquiv_apply, vecMul, dotProduct,
        liftMatrix_apply] at this
      rw [conjAlgEquiv_apply, map_mul, map_mul, hw, hw', Digital.evalAt_tmul, map_sum,
        OneMemClass.coe_one, Pi.one_apply, one_smul, this]
      simp only [Digital.evalAt_tmul, hf, Algebra.smul_def, Algebra.commutes]
    rw [creation, Function.comp_apply, hmat, hwi, h, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [functionEmb_tmul, hfU, (S.link_matter_commute e x _ _).eq]
    rfl
  · choose f hf hfU using fun b ↦ hM.Urev_eq a b
    have h : conjAlgEquiv 𝕜 w (1 ⊗ₜ (S.matter x).ψ a) =
        ∑ b, f b ⊗ₜ[𝕜] (S.matter x).ψ b := Digital.ext_evalAt fun g ↦ by
      have := congrFun ((S.matter x).charge_ψ g) a
      simp only [Function.comp_apply, conjAlgEquiv_apply, mulVec, dotProduct,
        liftMatrix_apply] at this
      rw [conjAlgEquiv_apply, map_mul, map_mul, hw, hw', Digital.evalAt_tmul, map_sum,
        OneMemClass.coe_one, Pi.one_apply, one_smul, this]
      simp only [Digital.evalAt_tmul, hf, Algebra.smul_def]
    rw [annihilation, Function.comp_apply, hmat, hwi, h, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [functionEmb_tmul, hfU]
    rfl
  · rw [hwu]
    exact S.commute_functionEmb M x (fun _ ↦ S.link_matter_commute e y _ _)
      (fun _ ↦ S.matter_commute (Ne.symm hy) _ _) _
  · rw [hwu, hmat]
    refine Commute.map ?_ (S.functionEmb M x)
    refine Digital.ext_evalAt fun g ↦ ?_
    rw [map_mul, map_mul, hw, Digital.evalAt_tmul]
    simpa using ((S.matter x).mem_invariants_iff.mp hb g).eq
  · by_cases he : e' = e
    · subst he
      obtain ⟨f, -, hf⟩ := hM.U_eq a b
      rw [U, AlgHom.mapMatrix_apply, Matrix.map_apply, ← hf]
      exact hcU f
    · rw [hwu]
      exact S.commute_functionEmb M x (fun _ ↦ S.link_commute (Ne.symm he) _ _)
        (fun _ ↦ (S.link_matter_commute e' x _ _).symm) _
  · by_cases he : e' = e
    · subst he
      obtain ⟨f, -, hf⟩ := hM.Urev_eq a b
      rw [Urev, AlgHom.mapMatrix_apply, Matrix.map_apply, ← hf]
      exact hcU f
    · rw [hwu]
      exact S.commute_functionEmb M x (fun _ ↦ S.link_commute (Ne.symm he) _ _)
        (fun _ ↦ (S.link_matter_commute e' x _ _).symm) _

end GaugeSystem

/-! ### Fermions -/

namespace FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {R : Subalgebra ℂ (G → ℂ)}

omit [Group G] in
/-- **The gauge transformation `Λ(D(g))` of the fermions has entries in `R`** if `D(g)` has: the
entries are polynomials in those of `D(g)`. -/
theorem secondQ_mem_functionAlg {F : G → Matrix n n ℂ} (hF : ∀ a b, (fun g ↦ F g a b) ∈ R) :
    (fun g ↦ secondQ (F g)) ∈ Digital.functionAlg R (Module.End ℂ (Fock n)) := by
  -- left multiplication by `Λ(F(g)) x` has entries in `R`, for every `x`
  have hmul : ∀ x : Fock n, (fun g ↦ Algebra.lmul ℂ (Fock n)
      (ExteriorAlgebra.map (Matrix.toLin' (F g)) x)) ∈
        Digital.functionAlg R (Module.End ℂ (Fock n)) := fun x ↦ by
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact Digital.const_mem_functionAlg _
    | ι m =>
      have h : (fun g ↦ Algebra.lmul ℂ (Fock n)
          (ExteriorAlgebra.map (Matrix.toLin' (F g)) (ExteriorAlgebra.ι ℂ m))) =
          ∑ a, ∑ b, fun g ↦ F g a b •
            (m b • Algebra.lmul ℂ (Fock n) (ExteriorAlgebra.ι ℂ (Pi.single a 1))) := by
        funext g
        have hv : Matrix.toLin' (F g) m = ∑ a, ∑ b, F g a b • m b • Pi.single a (1 : ℂ) := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
        rw [ExteriorAlgebra.map_apply_ι, hv]
        simp only [map_sum, map_smul, Finset.sum_apply]
      rw [h]
      exact Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
        Digital.smul_mem_functionAlg (hF a b) _
    | mul x y hx hy =>
      simp only [map_mul]
      exact Subalgebra.mul_mem _ hx hy
    | add x y hx hy =>
      simp only [map_add]
      exact Subalgebra.add_mem _ hx hy
  let b := (Pi.basisFun ℂ n).ExteriorAlgebra
  have h : (fun g ↦ secondQ (F g)) = ∑ s, (fun g ↦ Algebra.lmul ℂ (Fock n)
      (ExteriorAlgebra.map (Matrix.toLin' (F g)) (b s))) * fun _ ↦
        (b.coord s).smulRight (1 : Fock n) := by
    funext g
    refine LinearMap.ext fun x ↦ ?_
    simp only [secondQ_apply, Finset.sum_apply, Pi.mul_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, LinearMap.smulRight_apply, map_smul, Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ (map_smul _ _ _).trans (congrArg _ ?_)
    exact (mul_one _).symm
  rw [h]
  exact Subalgebra.sum_mem _ fun s _ ↦
    Subalgebra.mul_mem _ (hmul _) (Digital.const_mem_functionAlg _)

/-- **The fermions of the source satisfy the hypotheses of `functionUnit`**: the charge
`χ(g) Λ(D(g))` of a site with colours `n`, twisted by a character `χ`, has entries in `R` if
`D(g)` and `χ(g)` have. For the staggered fermions `χ(g) = det D(g⁻¹)` on the odd vertices.
Source: arXiv:1607.08121, lines 188–205. -/
theorem basisMatter_charge_mem_functionAlg {D : G →* Matrix n n ℂ} {χ : G →* ℂˣ} {φ : G → G}
    (hD : ∀ a b, (fun g ↦ D (φ g) a b) ∈ R) (hχ : (fun g ↦ (χ (φ g) : ℂ)) ∈ R) :
    (fun g ↦ ((basisMatter D χ).charge (φ g) : Module.End ℂ (Finset n →₀ ℂ))) ∈
      Digital.functionAlg R (Module.End ℂ (Finset n →₀ ℂ)) := by
  have h : (fun g ↦ ((basisMatter D χ).charge (φ g) : Module.End ℂ (Finset n →₀ ℂ))) =
      (fun g ↦ (χ (φ g) : ℂ) • (1 : Module.End ℂ (Finset n →₀ ℂ))) *
        fun g ↦ (basisConj n).toAlgHom (secondQ (D (φ g))) := by
    funext g
    rw [Pi.mul_apply, smul_mul_assoc, one_mul, basisMatter_charge]
    rfl
  rw [h]
  exact Subalgebra.mul_mem _ (Digital.smul_mem_functionAlg hχ _)
    (Digital.map_mem_functionAlg _ (secondQ_mem_functionAlg hD))

end FermionFock

/-! ### Compact groups -/

namespace CompactGroup

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

variable (G) in
/-- The algebra of continuous functions on `G`, as functions. -/
def continuousFunctions : Subalgebra ℂ (G → ℂ) :=
  (ContinuousMap.coeFnAlgHom (α := G) (A := ℂ) ℂ).range

omit [Group G] [CompactSpace G] in
theorem mem_continuousFunctions {f : G → ℂ} : f ∈ continuousFunctions G ↔ Continuous f :=
  ⟨fun ⟨f', hf⟩ ↦ hf ▸ f'.continuous, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [IsTopologicalGroup G] [μ.IsMulLeftInvariant] {n : Type*} [Fintype n]

/-- The multiplication operators on `L²(G)` as a function of the values. -/
def mulFunction : continuousFunctions G →ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  (AlgHom.ofLinearMap
    { toFun := mulOp μ
      map_add' := fun f f' ↦ by simp only [mulOp, map_add]
      map_smul' := mulOp_smul μ } (mulOp_one μ) (mulOp_mul μ)).comp
    (AlgEquiv.ofInjective (ContinuousMap.coeFnAlgHom (α := G) (A := ℂ) ℂ)
      DFunLike.coe_injective).symm.toAlgHom

theorem mulFunction_mk (f : C(G, ℂ)) (hf : (f : G → ℂ) ∈ continuousFunctions G) :
    mulFunction μ ⟨f, hf⟩ = mulOp μ f :=
  congrArg (mulOp μ) ((AlgEquiv.ofInjective
    (ContinuousMap.coeFnAlgHom (α := G) (A := ℂ) ℂ) DFunLike.coe_injective).symm_apply_apply f)

/-- **The link variable on `L²(G)` is a function of the group element.** -/
theorem isFunctionOfGroup_gaugeLink [DecidableEq n] (D : G →* Matrix n n ℂ) (hD : Continuous D) :
    (gaugeLink μ D hD).IsFunctionOfGroup (mulFunction μ) where
  U_eq a b := ⟨⟨matrixCoeff D hD a b, matrixCoeff D hD a b, rfl⟩, fun _ ↦ rfl,
    mulFunction_mk μ _ _⟩
  Urev_eq a b := ⟨⟨(matrixCoeff D hD a b).comp ⟨(·⁻¹), continuous_inv⟩,
    (matrixCoeff D hD a b).comp ⟨(·⁻¹), continuous_inv⟩, rfl⟩, fun _ ↦ rfl, mulFunction_mk μ _ _⟩

/-- **The gauge–matter interaction of a compact group exists**: on a link with Hilbert space
`L²(G)` and a site of fermions `ψ_m` in a continuous representation `D`, with the staggered charge
`χ(g) Λ(D(g))` for a continuous character `χ`, there is an interaction `𝒰_W` with
`𝒰_W ψ†_n 𝒰_W† = ψ†_m U_{mn}`. By `LGT.GaugeSystem.gaugeMatter_evolution` and
`LGT.GaugeSystem.parallelGaugeMatter_evolution` it realizes the gauge–matter evolution of the
link, and of a set of links in parallel, exactly. Source: arXiv:1607.08121, lines 623–686. -/
theorem exists_isGaugeMatterUnit [LinearOrder n] {V E : Type*} {Λ : Lattice V E}
    {D : G →* Matrix n n ℂ} (hD : Continuous D) {χ : V → G →* ℂˣ}
    (hχ : ∀ v, Continuous fun g ↦ (χ v g : ℂ)) {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (S : GaugeSystem Λ D (fun _ ↦ Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
      (fun _ ↦ Module.End ℂ (Finset n →₀ ℂ)) 𝒜)
    (hlink : ∀ e, S.link e = gaugeLink μ D hD)
    (hmatter : ∀ v, S.matter v = FermionFock.basisMatter D (χ v)) (e : E) (x : V) :
    ∃ u : 𝒜ˣ, S.IsGaugeMatterUnit e x u := by
  have h : ∀ φ : G → G, Continuous φ → (fun g ↦ ((S.matter x).charge (φ g) :
      Module.End ℂ (Finset n →₀ ℂ))) ∈ Digital.functionAlg (continuousFunctions G)
        (Module.End ℂ (Finset n →₀ ℂ)) := fun φ hφ ↦ by
    rw [hmatter]
    exact FermionFock.basisMatter_charge_mem_functionAlg
      (fun a b ↦ mem_continuousFunctions.2 ((hD.comp hφ).matrix_elem a b))
      (mem_continuousFunctions.2 ((hχ x).comp hφ))
  exact ⟨S.functionUnit (mulFunction μ) x (h id continuous_id) (h (·⁻¹) continuous_inv),
    S.isGaugeMatterUnit_functionUnit _ x _ _ (hlink e ▸ isFunctionOfGroup_gaugeLink μ D hD)⟩

end CompactGroup

end LGT
