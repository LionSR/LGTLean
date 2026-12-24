/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.RepresentativeFunctionsHaar
import LGTLean.Rep.SystemCongr

/-!
# The flux basis and the representative functions of a character

The link of compact QED appears in two forms: finitely supported wave functions `Σ_m ψ_m |m⟩` of an
integer flux (`LGT.AbelianFlux.integerLink`), and functions on the group, the representative
functions of the character `c` of the link variable (`LGT.RepFunctions.gaugeLink`). For a character
`c` of infinite order of any group, such as `U(1)` in its defining representation, the Fourier
series

`|m⟩ ↦ c^m`

is an equivalence of the two links: it is a linear isomorphism that intertwines the translations and
the link variables (`LGT.RepFunctions.isEquiv_fluxFunctionEquiv`). It carries the function `m²/2` of
the flux into the quadratic Casimir (`LGT.RepFunctions.casimir_fluxFunctionEquiv`); the factor `1/2`
is the normalization `tr(T_a T_b) = δ_{ab}/2` of the generators, for which `T = 1/√2` in `U(1)`. On
a compact group the powers `c^m` are orthonormal, so the equivalence is an isometry
(`LGT.RepFunctions.haarInner_eq_basisInner_charPowBasis`).

Source: the Fourier transform of the link, arXiv:1409.3085v2, lines 92–98 and 694–697, for `U(1)`
arXiv:1503.02312v2, lines 1075–1094.
-/

open Matrix ManyBody MeasureTheory
open LGT.AbelianFlux

noncomputable section

namespace LGT

namespace RepFunctions

section Generation

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

/-- **The state without flux is cyclic for the link variables**: a space of representative functions
that contains the constant `1` and is preserved by the entries of `U` and `U†` is everything. -/
theorem eq_top_of_linkU_mem {R : Submodule 𝕜 (Space D)} (h1 : 1 ∈ R)
    (hU : ∀ a b, ∀ f ∈ R, coeff D a b * f ∈ R) (hUrev : ∀ a b, ∀ f ∈ R, coeffInv D a b * f ∈ R) :
    R = ⊤ := by
  have h : ∀ f : Space D, ∀ f' ∈ R, f * f' ∈ R :=
    induction hU hUrev
      (fun r f' hf' ↦ by rw [← Algebra.smul_def]; exact R.smul_mem r hf')
      (fun f g hf hg f' hf' ↦ by rw [add_mul]; exact R.add_mem (hf f' hf') (hg f' hf'))
      fun f g hf hg f' hf' ↦ by rw [mul_assoc]; exact hf _ (hg f' hf')
  exact Submodule.eq_top_iff'.2 fun f ↦ by simpa using h f 1 h1

end Generation

section Orthonormal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- An orthonormal basis of representative functions computes the inner product of `L²(G)`. -/
theorem haarInner_eq_basisInner_of_basis {κ : Type*} [DecidableEq κ]
    (b : Module.Basis κ ℂ (Space D))
    (h : ∀ i j, haarInner μ hD hU (b i) (b j) = if i = j then 1 else 0) (f f' : Space D) :
    haarInner μ hD hU f f' = basisInner b f f' := by
  have ext_right : ∀ f : Space D, (∀ j, haarInner μ hD hU f (b j) = basisInner b f (b j)) →
      ∀ f', haarInner μ hD hU f f' = basisInner b f f' := fun f hf f' ↦
    LinearMap.congr_fun (f := integral μ hD ∘ₗ Algebra.lmul ℂ (Space D) (conj hU f))
      (g := basisInner b f) (b.ext hf) f'
  refine ext_right f (fun j ↦ ?_) f'
  rw [← star_haarInner, ext_right (b j) (fun i ↦ by rw [h, basisInner_basis]) f, star_basisInner]

end Orthonormal

section Field

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ)

/-- The power `c^m` of the character, as a representative function. -/
def charPow (m : ℤ) : Space (charRep c) :=
  ⟨fun g ↦ ((c g ^ m : 𝕜ˣ) : 𝕜), by
    have hc : (fun g ↦ (c g : 𝕜)) ∈ functions (charRep c) := (coeff (charRep c) () ()).property
    have hi : (fun g ↦ ((c g)⁻¹ : 𝕜ˣ).val) ∈ functions (charRep c) := by
      convert (coeffInv (charRep c) () ()).property using 2 with g
      simp
    cases m with
    | ofNat k =>
      convert (functions (charRep c)).pow_mem hc k using 2 with g
    | negSucc k =>
      convert (functions (charRep c)).pow_mem hi (k + 1) using 2 with g⟩

@[simp]
theorem charPow_apply (m : ℤ) (g : G) : (charPow c m).val g = ((c g ^ m : 𝕜ˣ) : 𝕜) :=
  rfl

theorem charPow_zero : charPow c 0 = 1 :=
  ext fun g ↦ by simp [charPow_apply]

theorem charPow_add (m k : ℤ) : charPow c (m + k) = charPow c m * charPow c k :=
  ext fun g ↦ by rw [mul_apply, charPow_apply, charPow_apply, charPow_apply, _root_.zpow_add]; simp

theorem coeff_charRep (i j : Unit) : coeff (charRep c) i j = charPow c 1 :=
  ext fun g ↦ by simp

theorem coeffInv_charRep (i j : Unit) : coeffInv (charRep c) i j = charPow c (-1) :=
  ext fun g ↦ by simp

theorem linearIndependent_charPow (hc : ∀ m : ℤ, c ^ m = 1 → m = 0) :
    LinearIndependent 𝕜 (charPow c) := by
  have h1 : Function.Injective fun m : ℤ ↦ (Units.coeHom 𝕜).comp (c ^ m) := fun m k h ↦ by
    refine sub_eq_zero.1 (hc _ (MonoidHom.ext fun g ↦ ?_))
    have h2 : ((c g ^ m : 𝕜ˣ) : 𝕜) = ((c g ^ k : 𝕜ˣ) : 𝕜) := DFunLike.congr_fun h g
    rw [MonoidHom.zpow_apply, _root_.zpow_sub, Units.ext h2, mul_inv_cancel, MonoidHom.one_apply]
  refine LinearIndependent.of_comp (functions (charRep c)).val.toLinearMap ?_
  exact (linearIndependent_monoidHom G 𝕜).comp _ h1

variable {c} (hc : ∀ m : ℤ, c ^ m = 1 → m = 0)

/-- **The Fourier series of a character of infinite order**: `|m⟩ ↦ c^m`, a linear equivalence of
the wave functions of the integer flux with the representative functions of `c`. -/
def fluxFunctionEquiv : (ℤ →₀ 𝕜) ≃ₗ[𝕜] Space (charRep c) :=
  LinearEquiv.ofBijective (Finsupp.linearCombination 𝕜 (charPow c)) <| by
    refine ⟨linearIndependent_charPow c hc, LinearMap.range_eq_top.1 ?_⟩
    rw [Finsupp.range_linearCombination]
    have hmul : ∀ k : ℤ, ∀ f ∈ Submodule.span 𝕜 (Set.range (charPow c)),
        charPow c k * f ∈ Submodule.span 𝕜 (Set.range (charPow c)) := fun k f hf ↦ by
      induction hf using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨m, rfl⟩ := h
        exact Submodule.subset_span ⟨k + m, charPow_add c k m⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    refine eq_top_of_linkU_mem (Submodule.subset_span ⟨0, charPow_zero c⟩) (fun a b f hf ↦ ?_)
      fun a b f hf ↦ ?_
    · rw [coeff_charRep]
      exact hmul 1 f hf
    · rw [coeffInv_charRep]
      exact hmul (-1) f hf

@[simp]
theorem fluxFunctionEquiv_single (m : ℤ) (r : 𝕜) :
    fluxFunctionEquiv hc (Finsupp.single m r) = r • charPow c m :=
  Finsupp.linearCombination_single 𝕜 r m

/-- **The flux basis and the representative functions are equivalent links**: the Fourier series
intertwines the translations and the link variables. Source: arXiv:1409.3085v2, lines 92–110. -/
theorem isEquiv_fluxFunctionEquiv :
    (integerLink c).IsEquiv (gaugeLink (charRep c)) (fluxFunctionEquiv hc) := by
  have key : ∀ {K : Module.End 𝕜 (ℤ →₀ 𝕜)} {K' : Module.End 𝕜 (Space (charRep c))},
      (∀ m, fluxFunctionEquiv hc (K (Finsupp.single m 1)) = K' (charPow c m)) →
      ∀ x, fluxFunctionEquiv hc (K x) = K' (fluxFunctionEquiv hc x) := fun {K K'} h x ↦ by
    refine LinearMap.congr_fun (f := (fluxFunctionEquiv hc).toLinearMap ∘ₗ K)
      (g := K' ∘ₗ (fluxFunctionEquiv hc).toLinearMap) (Finsupp.lhom_ext' fun m ↦
        LinearMap.ext_ring ?_) x
    simpa using h m
  have hp : ∀ m : ℤ, integerPairing c (Multiplicative.ofAdd m) = c ^ m := fun m ↦ by
    simp [integerPairing]
  have hinv : (integerLink c).IsInvertible := by
    constructor <;> ext i j : 1 <;>
      simp [Matrix.mul_apply, raise_mul_lower, lower_mul_raise]
  refine .of_isInvertible hinv (gaugeLink_isInvertible _)
    (fun g ↦ key fun m ↦ ?_) (fun g ↦ key fun m ↦ ?_) fun i j ↦ key fun m ↦ ?_
  · change fluxFunctionEquiv hc (diagEnd (fluxChar (integerPairing c) g⁻¹) _) = _
    refine ext fun h ↦ ?_
    rw [diagEnd_single, fluxFunctionEquiv_single, smul_apply, gaugeLink_left, leftHom_apply,
      leftTranslate_apply, charPow_apply, charPow_apply, fluxChar, hp, MonoidHom.zpow_apply,
      map_mul, mul_zpow]
    simp
  · change fluxFunctionEquiv hc (diagEnd (fluxChar (integerPairing c) g) _) = _
    refine ext fun h ↦ ?_
    rw [diagEnd_single, fluxFunctionEquiv_single, smul_apply, gaugeLink_right, rightHom_apply,
      rightTranslate_apply, charPow_apply, charPow_apply, fluxChar, hp, MonoidHom.zpow_apply,
      map_mul, mul_zpow]
    simp [mul_comm]
  · change fluxFunctionEquiv hc (raise 1 _) = _
    rw [raise_single, fluxFunctionEquiv_single, one_smul, gaugeLink_U, linkU_apply, coeff_charRep,
      add_comm, charPow_add]

/-! ### The electric energy -/

theorem leftGen_charPow (X : lieAlgebra (charRep c)) (m : ℤ) :
    leftGen (charRep c) X (charPow c m) = (-(m : 𝕜) * X.val () ()) • charPow c m := by
  have h1 : leftGen (charRep c) X (charPow c 1) = -X.val () () • charPow c 1 := by
    rw [← coeff_charRep c () (), leftGen_coeff]
    simp [coeff_charRep]
  have h2 : leftGen (charRep c) X (charPow c (-1)) = X.val () () • charPow c (-1) := by
    rw [← coeffInv_charRep c () (), leftGen_coeffInv]
    simp [coeffInv_charRep]
  induction m using Int.induction_on with
  | zero =>
    have h3 := leftGen_mul X (charPow c 0) (charPow c 0)
    rw [charPow_zero, one_mul, one_mul, left_eq_add] at h3
    rw [charPow_zero, h3]
    simp
  | succ k ih =>
    rw [charPow_add, leftGen_mul, ih, h1, mul_smul_comm, mul_smul_comm, mul_comm (charPow c 1),
      ← add_smul]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [sub_eq_add_neg, charPow_add, leftGen_mul, ih, h2, mul_smul_comm, mul_smul_comm,
      mul_comm (charPow c (-1)), ← add_smul]
    congr 1
    push_cast
    ring

include hc in
/-- The Lie algebra of a character of infinite order is one-dimensional: `c^m ↦ -m x c^m` is a
derivation. -/
theorem mem_lieAlgebra_charRep (X : Matrix Unit Unit 𝕜) : X ∈ lieAlgebra (charRep c) := by
  set δ : Module.End 𝕜 (Space (charRep c)) := (fluxFunctionEquiv hc).toLinearMap ∘ₗ
    diagEnd (fun m : ℤ ↦ -(m : 𝕜) * X () ()) ∘ₗ (fluxFunctionEquiv hc).symm.toLinearMap with hδ
  have h1 : ∀ m, δ (charPow c m) = (-(m : 𝕜) * X () ()) • charPow c m := fun m ↦ by
    have h : (fluxFunctionEquiv hc).symm (charPow c m) = Finsupp.single m 1 := by
      rw [LinearEquiv.symm_apply_eq, fluxFunctionEquiv_single, one_smul]
    rw [hδ, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, h, diagEnd_single, fluxFunctionEquiv_single, mul_one]
  have h2 : ∀ f f', δ (f * f') = f * δ f' + f' * δ f := fun f f' ↦ by
    obtain ⟨x, rfl⟩ := (fluxFunctionEquiv hc).surjective f
    obtain ⟨y, rfl⟩ := (fluxFunctionEquiv hc).surjective f'
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, add_mul, mul_add, hx, hx']; abel
    | single m r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, add_mul, mul_add, hy, hy']; abel
      | single k s =>
        simp only [fluxFunctionEquiv_single, map_smul, smul_mul_assoc, mul_smul_comm, h1,
          ← charPow_add, add_comm k m, smul_smul, ← add_smul]
        congr 1
        push_cast
        ring
  refine ⟨Derivation.mk' δ fun f f' ↦ by simpa using h2 f f', fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simp [coeff_charRep, h1]
  · simp [coeffInv_charRep, h1]

/-- **The Casimir is half the square of the flux**: `E² c^m = (m²/2) c^m`, in the normalization
`tr(T_a T_b) = δ_{ab}/2` of the generators. -/
theorem casimir_charPow [CharZero 𝕜] (hc : ∀ m : ℤ, c ^ m = 1 → m = 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (charRep c)} (hT : IsColourBasis T) (m : ℤ) :
    casimir T (charPow c m) = ((m : 𝕜) ^ 2 / 2) • charPow c m := by
  have h1 := congrFun (congrFun (hT.sum_mul_self_of_top (mem_lieAlgebra_charRep hc)) ()) ()
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, Fintype.card_unit, Nat.cast_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h1
  rw [casimir_apply]
  simp only [leftGen_charPow, map_smul, smul_smul, ← Finset.sum_smul]
  congr 1
  calc _ = (m : 𝕜) ^ 2 * ∑ a, (T a).val () () * (T a).val () () := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by rw [h1]; ring

/-- **The Casimir in the flux basis**: the Fourier series carries the function `m²/2` of the flux
into the Casimir. -/
theorem casimir_fluxFunctionEquiv [CharZero 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (charRep c)} (hT : IsColourBasis T) (x : ℤ →₀ 𝕜) :
    fluxFunctionEquiv hc (fluxOperator (fun m : ℤ ↦ (m : 𝕜) ^ 2 / 2) x) =
      casimir T (fluxFunctionEquiv hc x) := by
  refine LinearMap.congr_fun (f := (fluxFunctionEquiv hc).toLinearMap ∘ₗ fluxOperator _)
    (g := casimir T ∘ₗ (fluxFunctionEquiv hc).toLinearMap) (Finsupp.lhom_ext' fun m ↦
      LinearMap.ext_ring ?_) x
  simp [fluxOperator, diagEnd_single, casimir_charPow hc hT]

end Field

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {c : G →* ℂˣ} (hc : ∀ m : ℤ, c ^ m = 1 → m = 0)
  (hD : Continuous (charRep c)) (hU : ∀ g, charRep c g ∈ unitaryGroup Unit ℂ)

include hc in
/-- **The powers of a unitary character of infinite order are orthonormal** in `L²(G)`. -/
theorem haarInner_charPow (m k : ℤ) :
    haarInner μ hD hU (charPow c m) (charPow c k) = if m = k then 1 else 0 := by
  have hn : ∀ g, star (c g : ℂ) = ((c g)⁻¹ : ℂˣ) := fun g ↦ by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 (hU g)) ()) ()
    simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, charRep_apply,
      Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      Matrix.one_apply_eq] at h
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left h
  have h1 : haarInner μ hD hU (charPow c m) (charPow c k) =
      ∫ g, ((c g ^ (k - m) : ℂˣ) : ℂ) ∂μ := by
    rw [haarInner_eq]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [charPow_apply, _root_.zpow_sub, Units.val_mul, Units.val_zpow_eq_zpow_val,
      star_zpow₀, hn, Units.val_inv_eq_inv_val, _root_.inv_zpow, mul_comm]
  rw [h1]
  split_ifs with h
  · subst h
    simp
  · have hne : c ^ (k - m) ≠ 1 := fun h' ↦ h (sub_eq_zero.1 (hc _ h')).symm
    obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.1 hne
    have h2 : ∫ g, ((c g ^ (k - m) : ℂˣ) : ℂ) ∂μ =
        ((c g₀ ^ (k - m) : ℂˣ) : ℂ) * ∫ g, ((c g ^ (k - m) : ℂˣ) : ℂ) ∂μ := by
      conv_lhs => rw [← integral_mul_left_eq_self _ g₀]
      rw [← integral_const_mul]
      simp [mul_zpow]
    have h3 : ((c g₀ ^ (k - m) : ℂˣ) : ℂ) ≠ 1 := fun h' ↦ hg₀ (by
      rw [MonoidHom.zpow_apply, MonoidHom.one_apply]
      exact Units.ext h')
    by_contra h4
    exact h3 (mul_right_cancel₀ h4 (by rw [one_mul]; exact h2.symm))

/-- The orthonormal basis `c^m` of the representative functions. -/
def charPowBasis : Module.Basis ℤ ℂ (Space (charRep c)) :=
  Finsupp.basisSingleOne.map (fluxFunctionEquiv hc)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
theorem charPowBasis_apply (m : ℤ) : charPowBasis hc m = charPow c m := by
  simp [charPowBasis]

/-- **The Fourier series is an isometry**: the inner product of `L²(G)` is the one in which the
powers `c^m` are orthonormal. -/
theorem haarInner_eq_basisInner_charPowBasis (f f' : Space (charRep c)) :
    haarInner μ hD hU f f' = basisInner (charPowBasis hc) f f' := by
  exact haarInner_eq_basisInner_of_basis μ hD hU _ (fun m k ↦ by
    rw [charPowBasis_apply, charPowBasis_apply, haarInner_charPow μ hc]) f f'

end Haar

end RepFunctions

end LGT

end
