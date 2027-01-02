/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalTwists
import LGTLean.Net.FiniteInvariantTrace

/-!
# The heat trace of an abelian gauge theory in each electric flux sector

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on the `L × L` torus. The gauge-invariant states decompose
into `q²` sectors, labelled by a pair `γ` of characters: on the sector `fluxSector L L γ` the
translations by flat fields along the two cycles act by `γ`.

For every `γ` there is an orthogonal basis of eigenvectors of `H` in the sector, with energies
`E_i`, such that for all real `u`

    ∑_i exp (L u ((2 a + b) L² - E_i)) = q⁻¹ ∑_k twistedTrace L (spaceTwists γ) k (u a) (u b).

On the right are traces of the dual Potts model, whose spins are characters of `G`, with the twists
`spaceTwists γ = (γ₂, γ₁⁻¹)` in the two directions of space and the twist `k` in time. The sum over
`k` projects on the spin functions invariant under global multiplication, which are dual to the
gauge-invariant states.

## Main definitions

* `LGT.AbelianPotts.FluxSpectrum`: an orthogonal eigenbasis of one sector.

## Main results

* `LGT.AbelianPotts.exists_fluxSpectrum`: the trace identity.
* `LGT.AbelianPotts.FluxSpectrum.physical_basis`: the bases of all sectors together form a basis
  of the gauge-invariant states.
-/

open Filter Finset Matrix ManyBody
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells AbelianFields TwistedPotts PottsTrace GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

section Spins

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

local notation "X" => ((Fin 2 → ZMod L) → K)

omit [Fintype K] [DecidableEq K] [NeZero L] in
private def shift (K : Type*) [CommGroup K] (L : ℕ) :
    K →* Module.End ℂ (((Fin 2 → ZMod L) → K) → ℂ) where
  toFun k := {
    toFun f := fun s ↦ f (fun v ↦ k⁻¹ * s v)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by ext f s; simp
  map_mul' k k' := by
    ext f s
    simp [mul_assoc]

private theorem shift_matrix (k : K) :
    LinearMap.toMatrix (Pi.basisFun ℂ X) (Pi.basisFun ℂ X) (shift K L k) =
      (shiftOperator (fun _ ↦ 1) (fun _ ↦ k)).map ((↑) : ℝ → ℂ) := by
  ext s t
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_apply, shift, Matrix.map_apply,
    shiftOperator, Matrix.of_apply]
  have h : (fun v ↦ k⁻¹ * s v) = t ↔ s = t * (fun _ ↦ k) := by
    rw [funext_iff, funext_iff]
    exact forall_congr' fun i ↦ by
      rw [inv_mul_eq_iff_eq_mul, Pi.mul_apply, mul_comm]
  simp [Pi.single_apply, h, apply_ite Complex.ofReal]

omit [CommGroup K] [DecidableEq K] in
private theorem inner_eq_dot (u v : X → ℂ) :
    basisInner (Pi.basisFun ℂ X) u v = dot u v := by
  rw [basisInner_eq_sum _ (subset_univ _)]
  simp [dot]

omit [DecidableEq K] [Fintype K] in
private theorem shift_inner [Finite K] (k : K) (u v : X → ℂ) :
    basisInner (Pi.basisFun ℂ X) (shift K L k u) (shift K L k v) =
      basisInner (Pi.basisFun ℂ X) u v := by
  let := Fintype.ofFinite K
  rw [inner_eq_dot, inner_eq_dot]
  exact Fintype.sum_equiv (Equiv.mulLeft (fun _ ↦ k⁻¹ : X)) _ _ fun _ ↦ rfl

private theorem fixed_basis (γ : Fin 2 → K) (a b : ℝ) :
    ∃ (J : Finset X) (φ : J → X → ℂ) (ω : J → ℝ),
      IsFixedEigenbasis (Pi.basisFun ℂ X) (shift K L)
        ((pottsMatrix γ a b).map ((↑) : ℝ → ℂ)).mulVecLin φ ω := by
  refine exists_isFixedEigenbasis shift_inner ?_ ?_
  · intro u v
    rw [inner_eq_dot, inner_eq_dot]
    simp only [dot, mulVecLin_apply, mulVec, dotProduct, starRingEnd_apply,
      star_sum, star_mul, sum_mul, mul_sum, Matrix.map_apply]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    have h := congrFun (congrFun (isHermitian_pottsMatrix (M := L) γ a b).eq s) t
    rw [conjTranspose_apply, star_trivial] at h
    rw [h, Complex.star_def, Complex.conj_ofReal]; ring
  · intro k
    apply LinearMap.ext
    intro f
    funext s
    change (∑ t, (pottsMatrix γ a b (fun v ↦ k⁻¹ * s v) t : ℂ) * f t) =
      ∑ t, (pottsMatrix γ a b s t : ℂ) * f (fun v ↦ k⁻¹ * t v)
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (fun _ ↦ k⁻¹ : X)) _ _ fun t ↦ ?_
    change _ = (pottsMatrix γ a b (fun v ↦ k⁻¹ * s v) (fun v ↦ k⁻¹ * t v) : ℂ) * _
    rw [pottsMatrix_mul]
    rfl

private theorem sum_exp_fixed {J : Type*} [Fintype J] {φ : J → X → ℂ} {ω : J → ℝ}
    {a b : ℝ} {γ : Fin 2 → K}
    (h : IsFixedEigenbasis (Pi.basisFun ℂ X) (shift K L)
      ((pottsMatrix γ a b).map ((↑) : ℝ → ℂ)).mulVecLin φ ω) (u : ℝ) :
    ∑ j, Real.exp (L * (u * ω j)) = (Fintype.card K : ℝ)⁻¹ *
      ∑ k, twistedTrace L γ k (u * a) (u * b) := by
  have he : pottsMatrix (M := L) γ (u * a) (u * b) = u • pottsMatrix γ a b := by
    simp only [pottsMatrix, smul_add, smul_smul]
  have hmul : ∀ (A B : Matrix X X ℝ), (A * B).map ((↑) : ℝ → ℂ) =
      A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) := fun A B ↦
    map_mul (Complex.ofRealHom.mapMatrix) A B
  have ht := h.sum_exp shift_inner (-(L * u))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [neg_mul, neg_neg, mul_assoc] at ht
  rw [ht, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [shift_matrix, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
    trace_mul_comm, twistedTrace, he, ← trace_map_ofReal, hmul, smul_smul, map_exp_ofReal]
  simp

end Spins

local notation "Y" => ((Fin 2 → ZMod L) → Dual G)

/-- The vectors `ψ i` are an orthogonal basis of the flux sector `γ` on the `L × L` torus, each with
the squared norm `q^(n + 1)`, `n` the number of links, and `ψ i` is an eigenvector of
`H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` with the energy `E i`. -/
structure FluxSpectrum (L : ℕ) [NeZero L] (γ : Dual G × Dual G) (a b : ℝ)
    {J : Type*} (ψ : J → TorusState G L L) (E : J → ℝ) : Prop where
  /-- The vectors are orthogonal, with the squared norm `q^(n + 1)`, as functions on the
  configurations of the `n` links. -/
  orthogonal : ∀ i j, dot (groupFun G _ _ (ψ i)) (groupFun G _ _ (ψ j)) =
    open scoped Classical in
      if i = j then (Fintype.card G : ℂ) ^ (Fintype.card (TorusLink L L) + 1) else 0
  /-- `H ψ_i = E_i ψ_i`. -/
  eigen : ∀ i, projectionHamiltonian G (rectangularTorus L L)
    (AbelianDuality.torusPlaquettes L L) a b (ψ i) = (E i : ℂ) • ψ i
  /-- The vectors span the sector `γ`. -/
  complete : Submodule.span ℂ (Set.range fun i ↦ groupFun G _ _ (ψ i)) = fluxSector L L γ

/-- Given an orthogonal eigenbasis of every flux sector, all these vectors together are linearly
independent, and a state is gauge invariant if and only if it lies in their span. -/
theorem FluxSpectrum.physical_basis {M : ℕ} [NeZero M] {a b : ℝ}
    {J : Dual G × Dual G → Finset ((Fin 2 → ZMod M) → Dual G)}
    {ψ : ∀ γ, J γ → TorusState G M M} {E : ∀ γ, J γ → ℝ}
    (H : ∀ γ, FluxSpectrum M γ a b (ψ γ) (E γ)) :
    let f := fun i : Σ γ, J γ ↦ groupFun G _ _ (ψ i.1 i.2)
    LinearIndependent ℂ f ∧
    ∀ φ : TorusState G M M,
      φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus M M)).physical ↔
      groupFun G _ _ φ ∈ Submodule.span ℂ (Set.range f) := by
  classical
  intro f
  have hm (i : Σ γ, J γ) : f i ∈ fluxSector M M i.1 := by
    rw [← (H i.1).complete]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  have he : Submodule.span ℂ (Set.range f) = gaugeInvariant G M M := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hm i).1)
    intro x hx
    rw [← sum_sectorPart x]
    refine Submodule.sum_mem _ fun γ _ ↦ ?_
    have h := sectorPart_mem γ hx
    rw [← (H γ).complete] at h
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨γ, i⟩, rfl⟩) h
  refine ⟨Fintype.linearIndependent_iff.mpr ?_, fun φ ↦ by rw [he, mem_physical_iff]⟩
  intro c hc i
  have h : dot (f i) (∑ j, c j • f j) = ∑ j, c j * dot (f i) (f j) := by
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ by ring
  have hf (j : Σ γ, J γ) (hji : j ≠ i) : dot (f i) (f j) = 0 := by
    by_cases hne : i.1 = j.1
    · rcases i with ⟨γ, x⟩
      rcases j with ⟨δ, y⟩
      dsimp at hne
      subst δ
      rw [show dot (f ⟨γ, x⟩) (f ⟨γ, y⟩) = _ from (H γ).orthogonal x y,
        ite_eq_right (show x ≠ y from fun h ↦ hji (h ▸ rfl))]
    · exact dot_eq_zero_of_ne hne (hm _) (hm _)
  rw [hc, sum_eq_single i (fun j _ hj ↦ by rw [hf j hj, mul_zero])
    (fun hi ↦ (hi (mem_univ _)).elim), show dot (f i) (f i) = _ from
      (H i.1).orthogonal i.2 i.2, ite_eq_left rfl] at h
  have hz : dot (f i) 0 = 0 := by simp [dot]
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **The heat trace of a flux sector.** For every `γ` and all real `a`, `b` there is an orthogonal
eigenbasis of the sector with energies `E i` such that `∑_i exp (L u ((2 a + b) L² - E i))` is equal
to `q⁻¹ ∑_k twistedTrace L (spaceTwists γ) k (u a) (u b)` for all real `u`. -/
theorem exists_fluxSpectrum (γ : Dual G × Dual G) (a b : ℝ) :
    ∃ (J : Finset Y) (ψ : J → TorusState G L L) (E : J → ℝ), FluxSpectrum L γ a b ψ E ∧
      ∀ u : ℝ, ∑ i, Real.exp (L * (u * ((2 * a + b) * L ^ 2 - E i))) =
        (Fintype.card G : ℝ)⁻¹ * ∑ k, twistedTrace L (spaceTwists γ) k (u * a) (u * b) := by
  classical
  obtain ⟨J, φ, ω, h⟩ := fixed_basis (L := L) (spaceTwists γ) a b
  let e := configEquiv (Dual G) L
  let F : (Y → ℂ) →ₗ[ℂ] ((ZMod L × ZMod L → Dual G) → ℂ) := {
    toFun f := f ∘ e.symm
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have he : ∀ f s, F f (e s) = f s := fun f s ↦ congrArg f (e.symm_apply_apply s)
  have he' : ∀ (k : Dual G) s, e (fun v ↦ k * s v) = fun v ↦ k * e s v := fun _ _ ↦ rfl
  have hi : ∀ j, F (φ j) ∈ invariant (Dual G) L L := by
    intro j k s
    obtain ⟨x, rfl⟩ := e.surjective s
    rw [← he', he, he]
    have h1 := congrFun (h.fixed j k⁻¹) x
    change φ j (fun v ↦ (k⁻¹)⁻¹ * x v) = φ j x at h1
    rwa [inv_inv] at h1
  let C := (2 * a + b) * L ^ 2
  refine ⟨J, fun j ↦ stateMap γ (F (φ j)), fun j ↦ C - ω j, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [groupFun_stateMap, groupFun_stateMap, dot_dualMap _ _ (hi j)]
    have hi' : dot (F (φ i)) (F (φ j)) = dot (φ i) (φ j) :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [hi', ← inner_eq_dot, h.orthonormal]
    split_ifs <;> simp
  · intro j
    apply (groupFun G (ZMod L × ZMod L) (TorusLink L L)).injective
    rw [groupFun_projectionHamiltonian, groupFun_stateMap, gaugeHamiltonian_dualMap,
      map_smul, groupFun_stateMap, ← map_smul]
    apply congrArg (dualMap γ)
    funext s
    obtain ⟨x, rfl⟩ := e.surjective s
    have h1 := pottsMatrix_mulVec γ a b (F (φ j)) x
    change _ = (C : ℂ) * F (φ j) (e x) - hamiltonian γ a b (F (φ j)) (e x) at h1
    rw [show (fun s ↦ F (φ j) (configEquiv (Dual G) L s)) = φ j from funext (he _),
      ← mulVecLin_apply, h.eigen, Pi.smul_apply, smul_eq_mul, he] at h1
    rw [Pi.smul_apply, smul_eq_mul, he, Complex.ofReal_sub]
    linear_combination h1
  · simp only [groupFun_stateMap]
    have hi' : (Submodule.span ℂ (Set.range φ)).map F = invariant (Dual G) L L := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hi j
      · intro f hf
        refine ⟨f ∘ e, h.complete _ ?_, ?_⟩
        · intro k
          ext x
          exact hf k⁻¹ (e x)
        · ext s
          exact congrArg f (e.apply_symm_apply s)
    rw [← map_dualMap_invariant, ← hi', Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
  · intro u
    simp only [C, sub_sub_cancel]
    rw [sum_exp_fixed h, card_dual]

end LGT.AbelianPotts

end
