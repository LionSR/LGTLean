/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingLocalStates
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Net.BasisInner

/-!
# The four ground states of the `ℤ₂` gauge theory look alike locally

`H = κ Σ_e (1 - X_e) - b Σ_p W_p`, `κ > 0`, `b = 2 |β| > 0`, on the gauge-invariant states of the
`L × L` torus. Let `ψ_s` be the lowest states in the four sectors `s` of the 't Hooft loops, and let
`O = Π_{e ∈ A} X_e Π_{p ∈ B} W_p` be a product of at most `n` flips of links and plaquette operators
in a ball of radius `L/8`. For every `κ < l |β|`, `l` the critical value of
`LGT.Z2.exists_topologicalOrder_iff`, there are `C`, which depends on `n`, and `c > 0` with

* `⟨ψ_s, O ψ_{s'}⟩ = 0` for `s ≠ s'`, for all `O`, exactly;
* `|⟨ψ_s, O ψ_s⟩ - ⟨ψ_1, O ψ_1⟩| ≤ C e^{-cL}` for normalized states

(`LGT.Z2.HasLocalIndistinguishability`, `LGT.Z2.exists_localIndistinguishability`). Together with
the four exponentially close levels and the gap above them this is topological order for operators
on regions of a fixed size. The condition of S. Bravyi, M. B. Hastings and S. Michalakis,
arXiv:1001.0344, is stronger: it asks for squares with a side that grows with `L`, and for a second
property of the ground states of smaller regions.

*Proof.* The operators `O` commute with the 't Hooft loops, which gives the first statement. In the
dual Ising model `ψ_s` is the ground state with periodic or antiperiodic boundary conditions, `X_e`
a coupling of neighbouring spins and `W_p` the flip of a spin; so the second statement is
`LGT.Ising.localMean_sub_le`.

**Scope.** Two space dimensions and the group `ℤ₂`. The operators `X_e` and `W_p` generate the
gauge-invariant operators on contractible regions; this is not proved here, and the constant `C`
depends on the number `n` of factors, so the statement is for regions of a fixed size and not
uniform for all operators of norm one on regions of a size proportional to `L`.
-/

open Finset Filter LGT.Ising ManyBody

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-! ### The inner product and the duality -/

variable (L) in
/-- The inner product in which the configurations of the links are orthonormal. -/
def stateInner : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) →ₗ⋆[ℂ]
    StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) →ₗ[ℂ] ℂ :=
  basisInner (configBasis (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))

/-- The configurations with given fluxes and windings. -/
theorem card_fluxes {w : ℤˣ × ℤˣ} {μ : ZMod L × ZMod L → ℤˣ} (hμ : ∏ p, μ p = 1) :
    (univ.filter fun g : (ZMod L × ZMod L) × Bool → ℤˣ ↦
      winding g = w ∧ plaquetteSign g = μ).card =
    (univ.filter fun g : (ZMod L × ZMod L) × Bool → ℤˣ ↦
      winding g = 1 ∧ plaquetteSign g = 1).card := by
  obtain ⟨g₀, hg₀⟩ := exists_plaquetteSign_eq μ hμ
  set g₁ := g₀ * windingConfig (winding g₀ * w) with hg₁
  have h1 : plaquetteSign g₁ = μ := funext fun v ↦ by
    rw [plaquetteSign_mul, plaquetteSign_windingConfig, mul_one, hg₀]
  have h2 : winding g₁ = w := by
    rw [winding_mul, winding_windingConfig, ← mul_assoc, Prod.ext_iff]
    exact ⟨by simp [Int.units_mul_self], by simp [Int.units_mul_self]⟩
  have hsq : ∀ g : (ZMod L × ZMod L) × Bool → ℤˣ, g * g₁ * g₁ = g := fun g ↦ by
    rw [mul_assoc, show g₁ * g₁ = 1 from funext fun _ ↦ Int.units_mul_self _, mul_one]
  have hww : w * w = 1 := Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)
  refine card_bij' (fun g _ ↦ g * g₁) (fun g _ ↦ g * g₁) (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    (fun g _ ↦ hsq g) fun g _ ↦ hsq g
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, by rw [winding_mul, h3, h2, hww], funext fun v ↦ ?_⟩
    rw [plaquetteSign_mul, h4, h1]
    exact Int.units_mul_self _
  · obtain ⟨-, h3, h4⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, by rw [winding_mul, h3, h2, one_mul], funext fun v ↦ ?_⟩
    rw [plaquetteSign_mul, h4, h1]
    exact one_mul _

/-- **The duality map preserves inner products**, up to one factor, and the sectors are
orthogonal. -/
theorem exists_stateInner_eq (L : ℕ) [NeZero L] : ∃ N : ℝ, 0 < N ∧ ∀ (s s' : ℤˣ × ℤˣ)
    (x y : DualSpace (ZMod L × ZMod L)), x ∈ dualConstraint L →
      stateInner L (torusDualityMap s x) (torusDualityMap s' y) = if s = s' then
        (N : ℂ) * ∑ U, star (dualFourier x U) * dualFourier y U else 0 := by
  classical
  set n₀ := (univ.filter fun g : (ZMod L × ZMod L) × Bool → ℤˣ ↦
    winding g = 1 ∧ plaquetteSign g = 1).card with hn₀
  have hn₀pos : 0 < n₀ := card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, by simp [winding],
    funext fun v ↦ by simp [plaquetteSign]⟩⟩
  set K : ℝ := 2 ^ Fintype.card (ZMod L × ZMod L) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * n₀ / K, by positivity, fun s s' x y hx ↦ ?_⟩
  -- the inner product as a sum over configurations
  have h1 : stateInner L (torusDualityMap s x) (torusDualityMap s' y) =
      ∑ g : (ZMod L × ZMod L) × Bool → ℤˣ, ((sectorSign s (winding g) : ℤ) : ℂ) *
        ((sectorSign s' (winding g) : ℤ) : ℂ) * (star ((dualBasis _).repr x (plaquetteSign g)) *
          (dualBasis _).repr y (plaquetteSign g)) := by
    rw [stateInner, basisInner_eq_sum _ (subset_univ _), Fintype.sum_prod_type,
      Fintype.sum_unique]
    refine sum_congr rfl fun g _ ↦ ?_
    have h2 : fluxMap (squareTorus L) (squareTorusPlaquettes L) g = plaquetteSign g :=
      funext fun v ↦ fluxMap_torus g v
    rw [configBasis_repr_torusDualityMap, configBasis_repr_torusDualityMap, h2, star_mul',
      star_intCast]
    ring
  -- sum over the fibres
  set F : ℤˣ × ℤˣ → (ZMod L × ZMod L → ℤˣ) → ℂ := fun w μ ↦
    ((sectorSign s w : ℤ) : ℂ) * ((sectorSign s' w : ℤ) : ℂ) *
      (star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ) with hF
  have h2 : ∑ g : (ZMod L × ZMod L) × Bool → ℤˣ, F (winding g) (plaquetteSign g) =
      ∑ w, ∑ μ, (n₀ : ℂ) * F w μ := by
    have h3 : ∀ g : (ZMod L × ZMod L) × Bool → ℤˣ, F (winding g) (plaquetteSign g) =
        ∑ w, ∑ μ, if winding g = w ∧ plaquetteSign g = μ then F w μ else 0 := fun g ↦ by
      rw [sum_eq_single (winding g) (fun w _ hw ↦ sum_eq_zero fun μ _ ↦
        ite_eq_right fun h ↦ hw h.1.symm) fun h ↦ (h (mem_univ _)).elim,
        sum_eq_single (plaquetteSign g) (fun μ _ hμ ↦ ite_eq_right fun h ↦ hμ h.2.symm)
          fun h ↦ (h (mem_univ _)).elim, ite_eq_left ⟨rfl, rfl⟩]
    rw [sum_congr rfl fun g _ ↦ h3 g, sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hμ : ∏ p, μ p = 1
    · rw [card_fluxes hμ]
    · have h4 : (dualBasis _).repr x μ = 0 := by
        by_contra h5
        exact hμ ((mem_dualConstraint_iff x).1 hx μ h5)
      simp [hF, h4]
  have h3 : ∑ w, ∑ μ, (n₀ : ℂ) * F w μ = (if s = s' then 4 else 0) *
      ((n₀ : ℂ) * ∑ μ, star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ) := by
    rw [← sum_sectorSign_mul, sum_mul]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [hF]
    ring
  -- Parseval
  have h4 : ∑ U, star (dualFourier x U) * dualFourier y U =
      (K : ℂ) * ∑ μ, star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ := by
    have h5 : ∀ U, star (dualFourier x U) * dualFourier y U = ∑ μ, ∑ μ',
        ((spinCharacter U (μ * μ') : ℤ) : ℂ) *
          (star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ') := fun U ↦ by
      rw [dualFourier_apply, dualFourier_apply, star_sum, sum_mul_sum]
      refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun μ' _ ↦ ?_
      rw [star_mul', star_intCast, spinCharacter_mul]
      push_cast
      ring
    rw [sum_congr rfl fun U _ ↦ h5 U, sum_comm, mul_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_comm]
    have h6 : ∀ μ', ∑ U : (Fin 2 → ZMod L) → ℤ₂, ((spinCharacter U (μ * μ') : ℤ) : ℂ) *
        (star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ') =
          if μ' = μ then (K : ℂ) * (star ((dualBasis _).repr x μ) * (dualBasis _).repr y μ')
            else 0 := fun μ' ↦ by
      have h7 : μ * μ' = 1 ↔ μ' = μ := by
        rw [mul_eq_one_iff_inv_eq, eq_comm]
        have : μ⁻¹ = μ := funext fun p ↦ Int.units_inv_eq_self _
        rw [this]
      rw [← sum_mul, sum_spinCharacter]
      simp only [h7, hK]
      split_ifs <;> simp
    rw [sum_congr rfl fun μ' _ ↦ h6 μ']
    simp
  rw [h1]
  refine (h2.trans h3).trans ?_
  rw [h4]
  have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  split_ifs
  · push_cast
    field_simp
  · rw [zero_mul]

/-! ### The local operators -/

/-- **The operator `Π_{e ∈ es} X_e Π_{p ∈ ps} W_p`.** -/
def localOp (es : List ((ZMod L × ZMod L) × Bool)) (ps : List (ZMod L × ZMod L)) :
    Module.End ℂ (StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  (es.map fun e ↦ (latticeSystem (squareTorus L)).linkEmb e flip).prod *
    (ps.map fun p ↦ (system (L := L)).wilsonLoop (squarePlaquette p)).prod

/-- The operator in the dual model of the sector `s`. -/
def dualOp (s : ℤˣ × ℤˣ) (es : List ((ZMod L × ZMod L) × Bool)) (ps : List (ZMod L × ZMod L)) :
    Module.End ℂ (DualSpace (ZMod L × ZMod L)) :=
  (es.map fun e ↦ ((twistSign s e : ℤ) : ℂ) •
    dualBond (squareTorus L) (squareTorusPlaquettes L) e).prod * (ps.map fun p ↦ dualZ p).prod

theorem list_prod_comp {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    {ι : Type*} (D : M' →ₗ[ℂ] M) (f : ι → Module.End ℂ M) (g : ι → Module.End ℂ M')
    (h : ∀ i, f i ∘ₗ D = D ∘ₗ g i) (is : List ι) (x : M') :
    (is.map f).prod (D x) = D ((is.map g).prod x) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, ih]
    exact LinearMap.congr_fun (h i) _

theorem localOp_torusDualityMap (s : ℤˣ × ℤˣ) (es : List ((ZMod L × ZMod L) × Bool))
    (ps : List (ZMod L × ZMod L)) (x : DualSpace (ZMod L × ZMod L)) :
    localOp es ps (torusDualityMap s x) = torusDualityMap s (dualOp s es ps x) := by
  rw [localOp, dualOp, mul_apply_eq_comp, mul_apply_eq_comp,
    list_prod_comp (torusDualityMap s) _ (fun p ↦ dualZ p) (wilsonLoop_comp_torusDualityMap s),
    list_prod_comp (torusDualityMap s) _ _ (linkEmb_flip_comp_torusDualityMap s)]

/-- The flip of the spins in `B`. -/
def flipSet (B : Finset (Fin 2 → ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) : (Fin 2 → ZMod L) → ℤ₂ :=
  fun p ↦ if p ∈ B then Multiplicative.ofAdd 1 * U p else U p

theorem dualFourier_dualZ_prod {ps : List (ZMod L × ZMod L)} (hps : ps.Nodup)
    (x : DualSpace (ZMod L × ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier ((ps.map fun p ↦ dualZ p).prod x) U =
      dualFourier x (flipSet (ps.toFinset.image (vertexEquiv L)) U) := by
  induction ps generalizing U with
  | nil =>
    congr 1
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hps
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, dualFourier_dualZ, ih h2]
    refine congrArg (dualFourier x) (funext fun q ↦ ?_)
    have h3 : vertexEquiv L p ∉ ps.toFinset.image (vertexEquiv L) := fun h ↦ by
      obtain ⟨p', hp', h4⟩ := mem_image.1 h
      rw [(vertexEquiv L).injective h4] at hp'
      exact h1 (List.mem_toFinset.1 hp')
    rw [List.toFinset_cons, image_insert, flipSet, flipSet, flipSpin]
    by_cases hq : q = vertexEquiv L p
    · subst hq
      rw [ite_eq_right h3, ite_eq_left (mem_insert_self _ _), Function.update_self]
    · rw [Function.update_of_ne hq]
      simp only [mem_insert, hq, false_or]

theorem dualFourier_dualBond_prod (s : ℤˣ × ℤˣ) {es : List ((ZMod L × ZMod L) × Bool)}
    (hes : es.Nodup) (x : DualSpace (ZMod L × ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier ((es.map fun e ↦ ((twistSign s e : ℤ) : ℂ) •
      dualBond (squareTorus L) (squareTorusPlaquettes L) e).prod x) U =
        (linkProd (torusSign ![s.2, s.1]) (es.toFinset.image dualLink) U : ℂ) *
          dualFourier x U := by
  induction es with
  | nil => simp [linkProd]
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hes
    have h3 : dualLink e ∉ es.toFinset.image dualLink := fun h ↦ by
      obtain ⟨e', he', h4⟩ := mem_image.1 h
      have h5 : e' = e := (dualLinkEquiv (L := L)).injective h4
      rw [h5] at he'
      exact h1 (List.mem_toFinset.1 he')
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.smul_apply, map_smul,
      Pi.smul_apply, dualFourier_dualBond, ih h2, List.toFinset_cons, image_insert, linkProd,
      linkProd, prod_insert h3, twistSign_eq, smul_eq_mul]
    simp only [sgnR]
    push_cast
    ring

/-! ### The expectations in the ground states -/

/-- The expectation of a product of couplings and of flips. -/
def flipMean (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (a b : ℝ) (i₀ : (Fin 2 → ZMod L) → ℤ₂)
    (A : Finset ((Fin 2 → ZMod L) × Fin 2)) (B : Finset (Fin 2 → ZMod L)) : ℝ :=
  ∑ U, (isHermitian_twistedMatrix J a b).eigenfunction i₀ U * (linkProd J A U *
    (isHermitian_twistedMatrix J a b).eigenfunction i₀ (flipSet B U))

/-- The flips are combinations of averages. -/
theorem flipMean_eq (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (a b : ℝ) (i₀ : (Fin 2 → ZMod L) → ℤ₂)
    (A : Finset ((Fin 2 → ZMod L) × Fin 2)) (B : Finset (Fin 2 → ZMod L)) :
    flipMean J a b i₀ A B = ∑ B' ∈ B.powerset, 2 ^ B'.card * (-1) ^ (B \ B').card *
      localMean J a b i₀ (linkProd J A) B' := by
  classical
  set v := (isHermitian_twistedMatrix J a b).eigenfunction i₀ with hv
  -- the matrix of the flips
  have h1 : ∀ U U' : (Fin 2 → ZMod L) → ℤ₂, (if U' = flipSet B U then (1 : ℝ) else 0) =
      ∑ B' ∈ B.powerset, 2 ^ B'.card * (-1) ^ (B \ B').card * averageMatrix B' U' U := by
    intro U U'
    have h2 : (if U' = flipSet B U then (1 : ℝ) else 0) = (∏ p ∈ Bᶜ, if U' p = U p then 1 else 0) *
        ∏ p ∈ B, (1 + -(if U' p = U p then 1 else 0)) := by
      have h3 : ∀ g g' : ℤ₂, (if g' = Multiplicative.ofAdd 1 * g then (1 : ℝ) else 0) =
          1 + -(if g' = g then 1 else 0) := fun g g' ↦ by
        have h4 : g' = Multiplicative.ofAdd 1 * g ↔ ¬ g' = g := by
          revert g g'
          decide
        simp only [h4]
        split_ifs <;> norm_num
      have h4 : (if U' = flipSet B U then (1 : ℝ) else 0) =
          ∏ p, if U' p = flipSet B U p then (1 : ℝ) else 0 := by
        by_cases h : U' = flipSet B U
        · simp [h]
        · rw [ite_eq_right h]
          obtain ⟨p, hp⟩ := Function.ne_iff.1 h
          exact (prod_eq_zero (mem_univ p) (ite_eq_right hp)).symm
      rw [h4, ← prod_mul_prod_compl B, mul_comm]
      refine congrArg₂ _ (prod_congr rfl fun p hp ↦ ?_) (prod_congr rfl fun p hp ↦ ?_)
      · rw [flipSet, ite_eq_right (mem_compl.1 hp)]
      · rw [flipSet, ite_eq_left hp, h3]
    rw [h2, prod_add, mul_sum]
    refine sum_congr rfl fun B' hB' ↦ ?_
    have hsub := mem_powerset.1 hB'
    have h3 : averageMatrix B' U' U = (1 / 2) ^ B'.card *
        ((∏ p ∈ Bᶜ, if U' p = U p then 1 else 0) * ∏ p ∈ B \ B', if U' p = U p then 1 else 0) := by
      rw [averageMatrix, Matrix.of_apply, ← prod_mul_prod_compl B',
        prod_congr rfl fun p hp ↦ ite_eq_left hp, prod_const]
      congr 1
      have h4 : B'ᶜ = Bᶜ ∪ (B \ B') := by
        ext p
        simp only [mem_compl, mem_union, Finset.mem_sdiff]
        constructor
        · intro h
          by_cases hp : p ∈ B
          exacts [.inr ⟨hp, h⟩, .inl hp]
        · rintro (h | h) h5
          exacts [h (hsub h5), h.2 h5]
      have h5 : Disjoint Bᶜ (B \ B') := disjoint_left.2 fun p hp hp' ↦
        mem_compl.1 hp (Finset.mem_sdiff.1 hp').1
      rw [h4, prod_union h5]
      refine congrArg₂ _ (prod_congr rfl fun p hp ↦ ?_) (prod_congr rfl fun p hp ↦ ?_)
      · rw [ite_eq_right fun h ↦ mem_compl.1 hp (hsub h)]
      · rw [ite_eq_right (Finset.mem_sdiff.1 hp).2]
    have h4 : ∏ p ∈ B \ B', -(if U' p = U p then (1 : ℝ) else 0) = (-1) ^ (B \ B').card *
        ∏ p ∈ B \ B', if U' p = U p then 1 else 0 := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun p _ ↦ by ring
    have h5 : (2 : ℝ) ^ B'.card * (1 / 2) ^ B'.card = 1 := by
      rw [← mul_pow]
      norm_num
    rw [prod_const_one, one_mul, h3, h4]
    linear_combination (-(((-1) ^ (B \ B').card) * ((∏ p ∈ Bᶜ, if U' p = U p then (1 : ℝ) else 0) *
      ∏ p ∈ B \ B', if U' p = U p then (1 : ℝ) else 0))) * h5
  have h2 : ∀ U, v (flipSet B U) = ∑ U', (if U' = flipSet B U then (1 : ℝ) else 0) * v U' :=
    fun U ↦ by simp
  rw [flipMean]
  simp only [← hv, h2, h1, localMean, mul_sum, sum_mul]
  have h3 : ∀ U, ∑ U', ∑ B' ∈ B.powerset, v U * (linkProd J A U * (2 ^ B'.card *
      (-1) ^ (B \ B').card * averageMatrix B' U' U * v U')) = ∑ B' ∈ B.powerset, ∑ U',
        v U * (linkProd J A U * (2 ^ B'.card * (-1) ^ (B \ B').card * averageMatrix B' U' U *
          v U')) := fun U ↦ sum_comm
  rw [sum_congr rfl fun U _ ↦ h3 U, sum_comm]
  exact sum_congr rfl fun B' _ ↦ sum_congr rfl fun U _ ↦ sum_congr rfl fun U' _ ↦ by ring

/-- The expectation of an average is at most one. -/
theorem abs_localMean_empty_le (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (a b : ℝ)
    (i₀ : (Fin 2 → ZMod L) → ℤ₂) (B : Finset (Fin 2 → ZMod L)) :
    |localMean J a b i₀ (linkProd J ∅) B| ≤ 1 := by
  classical
  set v := (isHermitian_twistedMatrix J a b).eigenfunction i₀ with hv
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have h1 := (isHermitian_twistedMatrix J a b).sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have hnn : ∀ U U', 0 ≤ averageMatrix B U' U := fun U U' ↦ by
    rw [averageMatrix, Matrix.of_apply]
    exact prod_nonneg fun p _ ↦ by split_ifs <;> norm_num
  have hrow : ∀ U', ∑ U, averageMatrix B U' U = 1 := fun U' ↦ by
    simp only [averageMatrix, Matrix.of_apply]
    have h2 := prod_univ_sum (fun _ : Fin 2 → ZMod L ↦ (univ : Finset ℤ₂)) fun p x ↦
      if p ∈ B then (1 / 2 : ℝ) else if U' p = x then 1 else 0
    rw [Fintype.piFinset_univ] at h2
    rw [← h2]
    refine prod_eq_one fun p _ ↦ ?_
    split_ifs
    · rw [sum_const, card_univ, nsmul_eq_mul, show Fintype.card ℤ₂ = 2 from rfl]
      norm_num
    · simp
  have hsymm : ∀ U U', averageMatrix B U' U = averageMatrix B U U' := fun U U' ↦ by
    simp only [averageMatrix, Matrix.of_apply, eq_comm]
  have hcol : ∀ U, ∑ U', averageMatrix B U' U = 1 := fun U ↦ by
    rw [← hrow U]
    exact sum_congr rfl fun U' _ ↦ hsymm _ _
  rw [localMean]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun U _ ↦ abs_sum_le_sum_abs _ _).trans ?_)
  have h1 : ∀ U U', |linkProd J ∅ U * averageMatrix B U' U * (v U * v U')| ≤
      averageMatrix B U' U * (v U ^ 2 / 2) + averageMatrix B U' U * (v U' ^ 2 / 2) := fun U U' ↦ by
    rw [linkProd, prod_empty, one_mul, abs_mul, abs_of_nonneg (hnn U U'), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hnn U U')
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (v U + v U'), sq_nonneg (v U - v U')]
  refine (sum_le_sum fun U _ ↦ sum_le_sum fun U' _ ↦ h1 U U').trans (le_of_eq ?_)
  simp only [sum_add_distrib, ← sum_mul, hcol, one_mul]
  rw [sum_comm (f := fun U U' ↦ averageMatrix B U' U * (v U' ^ 2 / 2))]
  simp only [← sum_mul, hrow, one_mul]
  rw [← sum_div, hv1]
  norm_num

/-! ### Local indistinguishability -/

/-- `ψ` is a lowest state in the sector `s` of the 't Hooft loops. -/
def IsSectorGround (L : ℕ) [NeZero L] (κ b : ℝ) (s : ℤˣ × ℤˣ)
    (ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) : Prop :=
  ψ ∈ (system (L := L)).physical ∧ ψ ≠ 0 ∧
    (∀ w, tHooftLoop L w ψ = ((sectorSign s w : ℤ) : ℂ) • ψ) ∧
    ∃ E : ℝ, (couplings (L := L) κ b).interaction.hamiltonian ψ = (E : ℂ) • ψ ∧
      ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 →
        (∀ w, tHooftLoop L w φ = ((sectorSign s w : ℤ) : ℂ) • φ) → ∀ μ : ℂ,
          (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ → ∃ x : ℝ, μ = x ∧ E ≤ x

/-- The links `es` and the plaquettes `ps` are in the ball of radius `r` around `c`. -/
def IsNear (r : ℕ) (c : Fin 2 → ZMod L) (es : List ((ZMod L × ZMod L) × Bool))
    (ps : List (ZMod L × ZMod L)) : Prop :=
  (∀ e ∈ es, ∀ μ, torusDist ((dualLink e).1 μ) (c μ) ≤ r ∧
    torusDist (vertexEquiv L e.1 μ) (c μ) ≤ r) ∧
  ∀ p ∈ ps, ∀ μ, torusDist (vertexEquiv L p μ) (c μ) ≤ r

/-- **Local indistinguishability**: products of at most `n` operators `X_e` and `W_p` in a ball of
radius `L/8` have no matrix elements between the lowest states of different sectors, and the same
expectation in all of them up to an error that is exponentially small in `L`. -/
def HasLocalIndistinguishability (κ b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : ℝ, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
      (∀ s, IsSectorGround L κ b s (ψ s)) →
      ∀ (es : List ((ZMod L × ZMod L) × Bool)) (ps : List (ZMod L × ZMod L)),
        es.Nodup → ps.Nodup → es.length ≤ n → ps.length ≤ n →
        ∀ x, IsNear (L / 8) x es ps →
          (∀ s s', s ≠ s' → stateInner L (ψ s) (localOp es ps (ψ s')) = 0) ∧
          ∀ s, ‖stateInner L (ψ s) (localOp es ps (ψ s)) / stateInner L (ψ s) (ψ s) -
            stateInner L (ψ 1) (localOp es ps (ψ 1)) / stateInner L (ψ 1) (ψ 1)‖ ≤
              C * Real.exp (-(c * L))

/-- **Every sector has a lowest state.** -/
theorem exists_isSectorGround (L : ℕ) [NeZero L] (κ : ℝ) {b : ℝ} (hb : 0 < b) (s : ℤˣ × ℤˣ) :
    ∃ ψ, IsSectorGround L κ b s ψ := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (sectorEigenvalue (L := L) κ b ![s.2, s.1])
  have hlt := (twistedMatrix_top (l := L) (torusSign ![s.2, s.1]) κ hb hi₀).1
  have hmem : sectorState (L := L) κ b s i₀ ∈ dualConstraint L := sectorState_mem hb.le s hlt
  have hH := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s κ b)
    (sectorState κ b s i₀)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedDualHamiltonian_sectorState,
    map_smul] at hH
  refine ⟨torusDualityMap s (sectorState κ b s i₀), torusDualityMap_mem_physical s _,
    fun h0 ↦ sectorState_ne_zero κ b s i₀ (torusDualityMap_injective s hmem h0),
    fun w ↦ LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap w s) _, _, hH,
    fun φ hφ hφ0 hsec μ hμ ↦ ?_⟩
  obtain ⟨y, hy, hysum, hev, s₀, hs₀⟩ := exists_components κ b hφ hφ0 hμ
  have hs0 : s₀ = s := by
    by_contra hne
    exact hs₀ (components_eq_zero hy (s := s) (fun w ↦ by rw [hysum]; exact hsec w) hne)
  subst hs0
  obtain ⟨i, hi, -⟩ := eq_smul_sectorState s₀ hs₀ (hev s₀)
  exact ⟨_, hi, by linarith [hi₀ i]⟩

/-- A lowest state in the dual model. -/
theorem IsSectorGround.exists_dual {κ b : ℝ} (hb : 0 < b) {s : ℤˣ × ℤˣ}
    {ψ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} (h : IsSectorGround L κ b s ψ)
    {i₀ : (Fin 2 → ZMod L) → ℤ₂} (hi₀ : ∀ i, sectorEigenvalue (L := L) κ b ![s.2, s.1] i ≤
      sectorEigenvalue (L := L) κ b ![s.2, s.1] i₀) :
    ∃ d : ℂ, d ≠ 0 ∧ d • sectorState κ b s i₀ ∈ dualConstraint L ∧
      ψ = torusDualityMap s (d • sectorState κ b s i₀) := by
  obtain ⟨hphys, hne, hsec, E, hE, hlow⟩ := h
  have hlt := (twistedMatrix_top (l := L) (torusSign ![s.2, s.1]) κ hb hi₀).1
  have hmem : sectorState (L := L) κ b s i₀ ∈ dualConstraint L := sectorState_mem hb.le s hlt
  obtain ⟨y, hy, hysum, hev, s₀, hs₀⟩ := exists_components κ b hphys hne hE
  have hzero : ∀ s', s' ≠ s → y s' = 0 := fun s' hs' ↦
    components_eq_zero hy (s := s) (fun w ↦ by rw [hysum]; exact hsec w) hs'
  have hs0 : s₀ = s := by
    by_contra hne'
    exact hs₀ (hzero s₀ hne')
  subst hs0
  have hψ : ψ = torusDualityMap s₀ (y s₀) := by
    rw [← hysum, torusDualitySum_apply]
    exact sum_eq_single s₀ (fun s' _ hs' ↦ by rw [hzero s' hs', map_zero])
      fun h ↦ (h (mem_univ _)).elim
  obtain ⟨i, hi, h1⟩ := eq_smul_sectorState s₀ hs₀ (hev s₀)
  -- the energy is that of the top level
  have hH := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) s₀ κ b)
    (sectorState κ b s₀ i₀)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twistedDualHamiltonian_sectorState,
    map_smul] at hH
  obtain ⟨x, hx, hEx⟩ := hlow _ (torusDualityMap_mem_physical s₀ _)
    (fun h0 ↦ sectorState_ne_zero κ b s₀ i₀ (torusDualityMap_injective s₀ hmem h0))
    (fun w ↦ LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap w s₀) _) _ hH
  have h2 : -sectorEigenvalue (L := L) κ b ![s₀.2, s₀.1] i₀ - b * L ^ 2 = x := by exact_mod_cast hx
  have h3 : E = -sectorEigenvalue (L := L) κ b ![s₀.2, s₀.1] i - b * L ^ 2 := by exact_mod_cast hi
  obtain ⟨d, hd⟩ := h1 i₀ fun j hj ↦ (hlt j hj).trans_le (by
    change sectorEigenvalue (L := L) κ b ![s₀.2, s₀.1] i₀ ≤ _
    linarith)
  refine ⟨d, fun h0 ↦ hs₀ (by rw [hd, h0, zero_smul]), hd ▸ hy s₀, by rw [hψ, hd]⟩

/-- **The expectations of local operators in the dual model.** -/
theorem expectation_eq {κ b : ℝ} {s : ℤˣ × ℤˣ} {i₀ : (Fin 2 → ZMod L) → ℤ₂} {d : ℂ} (hd : d ≠ 0)
    (hmem : d • sectorState κ b s i₀ ∈ dualConstraint L)
    {es : List ((ZMod L × ZMod L) × Bool)} {ps : List (ZMod L × ZMod L)} (hes : es.Nodup)
    (hps : ps.Nodup) :
    stateInner L (torusDualityMap s (d • sectorState κ b s i₀))
        (localOp es ps (torusDualityMap s (d • sectorState κ b s i₀))) /
      stateInner L (torusDualityMap s (d • sectorState κ b s i₀))
        (torusDualityMap s (d • sectorState κ b s i₀)) =
      ((flipMean (torusSign ![s.2, s.1]) κ b i₀ (es.toFinset.image dualLink)
        (ps.toFinset.image (vertexEquiv L)) : ℝ) : ℂ) := by
  obtain ⟨N, hN, h⟩ := exists_stateInner_eq L
  set v := (isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1]) κ b).eigenfunction i₀ with hv
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have h1 := (isHermitian_twistedMatrix (l := L) (torusSign ![s.2, s.1])
      κ b).sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have hf : ∀ U, dualFourier (d • sectorState κ b s i₀) U = d * (v U : ℂ) := fun U ↦ by
    rw [map_smul, dualFourier_sectorState]
    rfl
  have hsv : ∀ U, star (d * (v U : ℂ)) = star d * (v U : ℂ) := fun U ↦ by
    rw [star_mul']
    congr 1
    exact Complex.conj_ofReal _
  rw [localOp_torusDualityMap, h s s _ _ hmem, h s s _ _ hmem, ite_eq_left rfl, ite_eq_left rfl]
  have h1 : ∑ U, star (dualFourier (d • sectorState κ b s i₀) U) *
      dualFourier (d • sectorState κ b s i₀) U = star d * d := by
    have h2 : ∀ U, star (dualFourier (d • sectorState κ b s i₀) U) *
        dualFourier (d • sectorState κ b s i₀) U = star d * d * ((v U ^ 2 : ℝ) : ℂ) := fun U ↦ by
      rw [hf, hsv]
      push_cast
      ring
    rw [sum_congr rfl fun U _ ↦ h2 U, ← mul_sum, ← Complex.ofReal_sum, hv1, Complex.ofReal_one,
      mul_one]
  have h2 : ∑ U, star (dualFourier (d • sectorState κ b s i₀) U) *
      dualFourier (dualOp s es ps (d • sectorState κ b s i₀)) U = star d * d *
        ((flipMean (torusSign ![s.2, s.1]) κ b i₀ (es.toFinset.image dualLink)
          (ps.toFinset.image (vertexEquiv L)) : ℝ) : ℂ) := by
    rw [flipMean, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [dualOp, mul_apply_eq_comp, dualFourier_dualBond_prod s hes,
      dualFourier_dualZ_prod hps, hf, hf, hsv]
    push_cast
    ring
  have h3 : star d * d ≠ 0 := mul_ne_zero (star_ne_zero.2 hd) hd
  have h4 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [h1, h2, mul_div_mul_left _ _ h4, mul_div_cancel_left₀ _ h3]

/-- **Local indistinguishability from the finite criterion.** -/
theorem hasLocalIndistinguishability_of_criterion {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : HasLocalIndistinguishability a (-(2 * β)) := by
  obtain ⟨M, hM⟩ := localMean_sub_le ha hβ h
  have hb : 0 < -(2 * β) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (8 * (M + 2)), by positivity, fun n ↦
    ⟨2 ^ n * (2 ^ n * (8 * (3 * n) * (2 ^ n + 1))) * 2, max (M + 1) 8,
      fun L _ hL ψ hψ es ps hes hps hesn hpsn x hx ↦ ?_⟩⟩
  have hLM : M + 1 ≤ L := (le_max_left _ _).trans hL
  have hL8 : 8 ≤ L := (le_max_right _ _).trans hL
  -- the ground states of the Ising models
  have hex := fun s : ℤˣ × ℤˣ ↦ Finite.exists_max
    (sectorEigenvalue (L := L) a (-(2 * β)) ![s.2, s.1])
  choose i₀ hi₀ using hex
  have hdual := fun s ↦ (hψ s).exists_dual hb (hi₀ s)
  choose d hd hmem hψd using hdual
  constructor
  · intro s s' hs
    obtain ⟨N, -, h1⟩ := exists_stateInner_eq L
    rw [hψd s, hψd s', localOp_torusDualityMap, h1 s s' _ _ (hmem s), ite_eq_right hs]
  intro s
  rw [hψd s, hψd 1, expectation_eq (hd s) (hmem s) hes hps, expectation_eq (hd 1) (hmem 1) hes hps]
  have hone : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
    funext i
    fin_cases i <;> rfl
  set A := es.toFinset.image (dualLink (L := L)) with hA
  set B := ps.toFinset.image (vertexEquiv L) with hB
  set Q := A.image (fun e ↦ e.1) ∪ A.image (fun e ↦ e.1 + Pi.single e.2 1) ∪ B with hQ
  have hAn : A.card ≤ n := card_image_le.trans ((List.toFinset_card_le _).trans hesn)
  have hBn : B.card ≤ n := card_image_le.trans ((List.toFinset_card_le _).trans hpsn)
  have hQn : Q.card ≤ 3 * n := by
    have h1 : Q.card ≤ _ := card_union_le _ _
    have h2 := (card_union_le (A.image fun e ↦ e.1) (A.image fun e ↦ e.1 + Pi.single e.2 1)).trans
      (add_le_add (card_image_le.trans hAn) (card_image_le.trans hAn))
    exact h1.trans ((add_le_add h2 hBn).trans (by omega))
  have hQr : ∀ p ∈ Q, ∀ μ, torusDist (p μ) (x μ) ≤ L / 8 := by
    intro p hp μ
    rcases mem_union.1 hp with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · obtain ⟨e, he, rfl⟩ := mem_image.1 h2
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        exact (hx.1 e' (List.mem_toFinset.1 he') μ).1
      · obtain ⟨e, he, rfl⟩ := mem_image.1 h2
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        rw [dualLink_end]
        exact (hx.1 e' (List.mem_toFinset.1 he') μ).2
    · obtain ⟨p', hp', rfl⟩ := mem_image.1 h1
      exact hx.2 p' (List.mem_toFinset.1 hp') μ
  have hAQ : ∀ e ∈ A, e.1 ∈ Q ∧ e.1 + Pi.single e.2 1 ∈ Q := fun e he ↦
    ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he)),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem
        (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ e.1 + Pi.single e.2 1) he))⟩
  -- the number of steps
  set k := L / (8 * (M + 2)) with hk
  have hkL : k * (M + 2) ≤ L / 8 := by
    have h1 : k * (8 * (M + 2)) ≤ L := Nat.div_mul_le_self _ _
    have h2 : k * (8 * (M + 2)) = 8 * (k * (M + 2)) := by ring
    omega
  have hrk : 2 * (L / 8 + k * (M + 2)) + 3 ≤ L := by omega
  have hdecay : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-(Real.log 2 / (8 * (M + 2)) * L)) := by
    have h1 : (L : ℝ) / (8 * (M + 2)) - 1 ≤ k := by
      have h2 := Nat.lt_div_mul_add (a := L) (b := 8 * (M + 2)) (by omega)
      have h3 : (L : ℝ) < k * (8 * (M + 2)) + 8 * (M + 2) := by exact_mod_cast h2
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have h2 : (1 / 2 : ℝ) ^ k = Real.exp (-(k * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    have h3 : 2 * Real.exp (-(Real.log 2 / (8 * (M + 2)) * L)) =
        Real.exp (Real.log 2 - Real.log 2 / (8 * (M + 2)) * L) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log two_pos]
    rw [h2, h3]
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_right h1 hl2.le
    have h5 : (L : ℝ) / (8 * (M + 2)) * Real.log 2 = Real.log 2 / (8 * (M + 2)) * L := by ring
    rw [sub_mul, h5] at h4
    linarith
  -- one average
  have hterm : ∀ B' ∈ B.powerset, |localMean (torusSign ![s.2, s.1]) a (-(2 * β)) (i₀ s)
      (linkProd (torusSign ![s.2, s.1]) A) B' - localMean (torusSign
        ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) a (-(2 * β)) (i₀ 1) (linkProd (torusSign
          ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) A) B'| ≤
            8 * (3 * n) * (1 / 2) ^ k * (2 ^ n + 1) := by
    intro B' hB'
    have hsub := mem_powerset.1 hB'
    have key : ∀ J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ, J = (fun _ ↦ 1) → ∀ i₁,
        (∀ i, (isHermitian_twistedMatrix (l := L) J a (-(2 * β))).eigenvalues i ≤
          (isHermitian_twistedMatrix (l := L) J a (-(2 * β))).eigenvalues i₁) →
        |localMean (torusSign ![s.2, s.1]) a (-(2 * β)) (i₀ s)
          (linkProd (torusSign ![s.2, s.1]) A) B' -
            localMean J a (-(2 * β)) i₁ (linkProd J A) B'| ≤
              8 * (3 * n) * (1 / 2) ^ k * (2 ^ n + 1) := by
      rintro J rfl i₁ hi₁
      refine (hM L ![s.2, s.1] (i₀ s) i₁ (hi₀ s) hi₁ (L / 8) k hLM hrk x Q hQr A hAQ B'
        (hsub.trans subset_union_right)).trans ?_
      have h1 := abs_localMean_empty_le (torusSign (l := L) ![s.2, s.1]) a (-(2 * β)) (i₀ s) B'
      have h2 := abs_localMean_empty_le (L := L) (fun _ ↦ 1) a (-(2 * β)) i₁ B'
      set u := localMean (torusSign (l := L) ![s.2, s.1]) a (-(2 * β)) (i₀ s)
        (linkProd (torusSign ![s.2, s.1]) ∅) B'
      set u' := localMean (l := L) (fun _ ↦ 1) a (-(2 * β)) i₁ (linkProd (fun _ ↦ 1) ∅) B'
      have h3 : u * u' ≤ 1 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (mul_one 1).le
      have h4 : (2 : ℝ) ^ B'.card ≤ 2 ^ n :=
        pow_le_pow_right₀ one_le_two ((card_le_card hsub).trans hBn)
      have h5 : (2 : ℝ) ^ B'.card * (u * u') + u' ≤ 2 ^ n + 1 := by
        refine add_le_add ?_ ((le_abs_self _).trans h2)
        calc (2 : ℝ) ^ B'.card * (u * u') ≤ 2 ^ B'.card * 1 :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ 2 ^ n := by rw [mul_one]; exact h4
      have h6 : (Q.card : ℝ) ≤ 3 * n := by exact_mod_cast hQn
      calc _ ≤ 8 * (Q.card : ℝ) * (1 / 2) ^ k * (2 ^ n + 1) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ _ := by gcongr
    exact key _ (by rw [hone, torusSign_one]) (i₀ 1) (hi₀ 1)
  -- the sum over the averages
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, flipMean_eq, flipMean_eq,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ B' ∈ B.powerset, |2 ^ B'.card * (-1) ^ (B \ B').card *
      localMean (torusSign ![s.2, s.1]) a (-(2 * β)) (i₀ s)
        (linkProd (torusSign ![s.2, s.1]) A) B' -
        2 ^ B'.card * (-1) ^ (B \ B').card * localMean (torusSign
          ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) a (-(2 * β)) (i₀ 1) (linkProd (torusSign
            ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1]) A) B'| ≤
              2 ^ n * (8 * (3 * n) * (1 / 2) ^ k * (2 ^ n + 1)) := fun B' hB' ↦ by
    rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul (pow_le_pow_right₀ one_le_two ((card_le_card (mem_powerset.1 hB')).trans hBn))
      (hterm B' hB') (abs_nonneg _) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  have h2 : (2 : ℝ) ^ B.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hBn
  calc (2 : ℝ) ^ B.card * (2 ^ n * (8 * (3 * n) * (1 / 2) ^ k * (2 ^ n + 1))) ≤
      2 ^ n * (2 ^ n * (8 * (3 * n) *
        (2 * Real.exp (-(Real.log 2 / (8 * (M + 2)) * L))) * (2 ^ n + 1))) := by gcongr
    _ = _ := by ring

/-- **Topological order of the `ℤ₂` gauge theory in two space dimensions, with all three
properties**, for every coupling below the critical one. There is one number `l ∈ (0, ∞)` such that
for all `a > 0`, `β < 0`: the levels and the gap of `LGT.Z2.HasTopologicalOrder` hold if and only if
`a < l |β|`, and for `a < l |β|` the four ground states are locally indistinguishable. -/
theorem exists_localIndistinguishability : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → HasLocalIndistinguishability a (2 * |β|)) := by
  obtain ⟨l, hl, h⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(h ha hβ).1, fun h1 ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((h ha hβ).2.1 h2).2) ha hβ h1
  rw [abs_of_neg hβ, mul_neg]
  exact hasLocalIndistinguishability_of_criterion ha.le hβ hcrit

end LGT.Z2

end
