/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonFlatBand
import LGTLean.Models.YangMills.FillingGap

/-!
# The mesons under translations

The setting is that of `LGTLean/Examples/MesonFlatBand.lean`. The symmetries are the translations by
the vectors `v` of the torus that leave the staggered mass and the couplings invariant
(`LGT.YangMills.IsMesonTranslation`): with the staggered mass only vectors with an even sum of the
components, so a unit cell has at least two vertices and `2 D` links. On the states they act as the
permutation of the sites times the sign of the reordering of the fermions
(`LGT.YangMills.MatterLattice.fermionSymmetry`).

`LGT.YangMills.exists_covariant_meson_band`: the band of the mesons has an orthonormal basis `Φ_e`,
labelled by the links, that these translations permute up to one phase `λ_v`, the factor of the
ground state. The hopping matrix is invariant under them, and it is still that of the second order
up to `K (θ³ / a²) e^{-dist / 8}`. So the plane waves of the `Φ_e` reduce the Hamiltonian to a
Hermitian matrix of a unit cell (`LGT.energy_planeWave`).

*Proof.* The states `(ψ†_x U_e ψ_y + h.c.) Ψ_0`, which the translations permute, have with the basis
of `LGTLean/Examples/MesonBand.lean` the scalar products `ζ √N δ` up to an exponentially small
error, so `LGT.exists_covariant_band_basis` applies.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock MatterLattice

/-- **A covariant basis of an isolated band on the links of the torus.** Let the matrix `t` of the
band be `e δ` up to `K₂ e^{-dist / 4}`, and let the scalar products of the states `X_i Ψ_0` with the
basis be `ζ δ` up to `η e^{-dist / 4}`. Let the symmetries `S_v` permute the operators `X_i`. Then
there is a basis with the matrix `t'` that the `S_v` permute, up to their factor on the ground
state, and `t' - t` is small. -/
theorem exists_covariant_band_torus {X 𝒱 : Type*} {L D : ℕ} [NeZero L] [Fact (1 < L)]
    {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ} {Φ : (Fin D → ZMod L) × Fin D → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ} {γ : ℝ}
    (h : IsIsolatedBand F d T Ψ E Φ t γ) (hT : IsSelfAdjoint T) (hE0 : ∀ k, k ≠ 0 → E k ≠ E 0)
    (hEγ : ∀ k, E k < γ) {Y : (Fin D → ZMod L) × Fin D → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {S : 𝒱 → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {π : 𝒱 → Equiv.Perm ((Fin D → ZMod L) × Fin D)}
    (hS : ∀ v, IsEnergySymmetry d T F (S v)) (hSY : ∀ v i ψ, S v (Y i ψ) = Y (π v i) (S v ψ))
    {e ζ : ℂ} {K₂ η : ℝ} (hK₂ : 0 ≤ K₂) (hη : 0 ≤ η) (hζ : 1 / 2 ≤ ‖ζ‖)
    (ht : ∀ i j, ‖t i j - if i = j then e else 0‖ ≤
      K₂ * Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ))))
    (hY : ∀ i j, ‖⟪Φ j, Y i (Ψ 0)⟫_ℂ - if j = i then ζ else 0‖ ≤
      η * Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist j.1 i.1 : ℝ))))
    (hsm : (D * distanceSum D (1 / 8) + 1) * η ≤ 1 / 80) :
    ∃ (Φ' : (Fin D → ZMod L) × Fin D → ℓ²(X, ℂ))
      (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ),
      IsIsolatedBand F d T Ψ E Φ' t' γ ∧
      (∀ v, ∃ lam : ℂ, ‖lam‖ = 1 ∧ S v (Ψ 0) = lam • Ψ 0 ∧
        (∀ i, S v (Φ' i) = lam • Φ' (π v i)) ∧ ∀ i j, t' (π v i) (π v j) = t' i j) ∧
      ∀ i j, ‖t' i j - t i j‖ ≤ 28 * ((D * distanceSum D (1 / 8) + 1) * η *
        ((D * distanceSum D (1 / 8) + 1) * K₂)) *
          Real.exp (-(1 / 4 / 2 * ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ))) := by
  classical
  set N : ℝ := D * distanceSum D (1 / 8) + 1 with hN
  have hds : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun r ↦ by positivity
  have hN0 : 0 < N := by positivity
  have hζ0 : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hζ
  have hsum : ∀ e : (Fin D → ZMod L) × Fin D, ∑ e' : (Fin D → ZMod L) × Fin D,
      Real.exp (-(1 / 4 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) ≤ N := fun e ↦ by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
    rw [← Finset.mul_sum, hN, show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num]
    exact (mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (by norm_num) e.1)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)
  choose lam hlam hlam0 hlamW using fun v ↦ (hS v).exists_phase hT h.mem h.orthonormal
    h.eigen (fun w hw y hy hwΨ ↦ h.gap w hw hwΨ y hy) hE0 hEγ
  obtain ⟨Φ', t', h1, h2, h3, h4, -, h6, h7, h8, -, -⟩ := exists_covariant_band_basis
    (ρ := fun e e' : (Fin D → ZMod L) × Fin D ↦ ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))
    (κ := 1 / 4) (N := N) (g := fun i ↦ Y i (Ψ 0)) (S := S) (π := π) (lam := lam) (η := η)
    (fun _ ↦ by rw [SimpleGraph.dist_self, Nat.cast_zero]) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun _ _ ↦ by rw [SimpleGraph.dist_comm])
    (fun e e' e'' ↦ by
      exact_mod_cast (reachable_hypercubicNeighbours e.1 e'.1).dist_triangle_left e''.1)
    (by norm_num) hN0.le hsum h.frame_orthonormal h.isHermitian h.hopping hK₂ ht
    (fun v ↦ (hS v).inner) (fun v w hw ↦ by
      rw [h.span_eq] at hw ⊢
      exact (hlamW v).mem w hw) (fun v ↦ (hS v).energy) hlam
    (fun v i ↦ by rw [hSY, hlam0, map_smul]) (norm_pos_iff.1 hζ0) hη hY (hsm.trans (by linarith))
  refine ⟨Φ', t',
    { h with
      frame_mem := fun i ↦ ?_
      frame_orthonormal := h1
      span_eq := h2.trans h.span_eq
      hopping := h4
      isHermitian := h3 }, fun v ↦ ⟨lam v, hlam v, hlam0 v, h6 v, h7 v⟩, fun i j ↦ ?_⟩
  · have h9 : Φ' i ∈ Submodule.span ℂ (Set.range Φ) := h2 ▸ Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ h9
    rintro _ ⟨j, rfl⟩
    exact h.frame_mem j
  · refine (h8 K₂ hK₂ ht i j).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h9 : η / ‖ζ‖ ≤ 2 * η := by
      rw [div_le_iff₀ hζ0]
      nlinarith
    calc 14 * (N * (η / ‖ζ‖) * (N * K₂)) ≤ 14 * (N * (2 * η) * (N * K₂)) := by gcongr
      _ = _ := by ring

/-- **The energies of a band** whose matrix is close to a number: they are above the ground state
and below the other states. -/
theorem band_energies {X : Type*} {L D : ℕ} [NeZero L] [Fact (1 < L)] {m : ℕ}
    {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ} {Φ : (Fin D → ZMod L) × Fin D → ℓ²(X, ℂ)}
    {t : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ} {ε g' K₂ : ℝ}
    (h : IsIsolatedBand F d T Ψ E Φ t (E 0 + ε + g')) (hε : 0 < ε) (hg' : 0 < g') (hK₂ : 0 ≤ K₂)
    (ht : ∀ i j, ‖t i j - if i = j then ((E 0 + ε : ℝ) : ℂ) else 0‖ ≤
      K₂ * Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist i.1 j.1 : ℝ))))
    (hs : K₂ * plaquetteSum D D ≤ min g' ε / 2) :
    (∀ k, k ≠ 0 → E k ≠ E 0) ∧ ∀ k, E k < E 0 + ε + g' := by
  classical
  have hEk : ∀ k, k ≠ 0 → |E k - (E 0 + ε)| ≤ min g' ε / 2 := fun k hk ↦ by
    have h1 : Ψ k ∈ Submodule.span ℂ (Set.range Φ) := by
      rw [h.span_eq]
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk
      exact Submodule.subset_span ⟨j, rfl⟩
    refine (abs_eigenvalue_sub_le h.frame_orthonormal h.hopping (r := K₂ * plaquetteSum D D)
      (fun e ↦ (Finset.sum_le_sum fun e' _ ↦ ht e e').trans ?_) h1 (h.orthonormal.ne_zero k)
        (h.eigen k)).trans hs
    rw [← Finset.mul_sum]
    have h2 := sum_exp_dist_plaquette_le (L := L) (Q := Fin D) e.1
    rw [Fintype.card_fin, show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num] at h2
    exact mul_le_mul_of_nonneg_left h2 hK₂
  have h1 := min_le_left g' ε
  have h2 := min_le_right g' ε
  refine ⟨fun k hk h3 ↦ ?_, fun k ↦ ?_⟩
  · have h4 := (abs_le.1 (hEk k hk)).1
    rw [h3] at h4
    linarith
  · by_cases hk : k = 0
    · rw [hk]; linarith
    · linarith [(abs_le.1 (hEk k hk)).2]

variable {L D : ℕ} [NeZero L]

/-- **The translations that leave the masses and the couplings invariant.** -/
structure IsMesonTranslation (m : (Fin D → ZMod L) → ℝ) (β : PlaquetteIndex L D → ℂ)
    (t : (Fin D → ZMod L) × Fin D → ℂ) (v : Fin D → ZMod L) : Prop where
  mass : ∀ x, m (x + v) = m x
  plaquette : ∀ p, β (plaquetteShift v p) = β p
  hop : ∀ e, t (torusLinkShift v e) = t e

omit [NeZero L] in
/-- The translations are symmetries of the lattice. -/
theorem isLatticeSymmetry_torusShift (v : Fin D → ZMod L) :
    IsLatticeSymmetry (hypercubicTorus L D) (hypercubicSquares L D) (Equiv.addRight v)
      (torusLinkShift v) (plaquetteShift v) where
  src := src_torusLinkShift v
  dst := dst_torusLinkShift v
  steps := steps_plaquetteShift v

variable {N : ℕ} {κ : Type} (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N))))

/-- **The translation of the states** by the vector `v`. -/
def mesonTranslation (r : (Fin D → ZMod L) ↪ ℕ) (v : Fin D → ZMod L) :
    ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) :=
  fermionSymmetry b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
    (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) (fun _ ↦ FermionFock.parity) r
    (Equiv.addRight v) (torusLinkShift v)

variable {b} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  [μ.IsMulLeftInvariant] {ev : κ → ℝ} {o : κ} {u₀ : κ → ℝ} {f : κ → ℕ}

/-- **The translations commute with the Hamiltonian** and preserve the gauge-invariant states with
a given number of quarks. -/
theorem IsMesonLink.isEnergySymmetry (hl : IsMesonLink μ T b ev o u₀ f)
    (r : (Fin D → ZMod L) ↪ ℕ) {a : ℝ} {m : (Fin D → ZMod L) → ℝ} {β : PlaquetteIndex L D → ℂ}
    {t : (Fin D → ZMod L) × Fin D → ℂ} {v : Fin D → ZMod L} (hv : IsMesonTranslation m β t v)
    {s : (Fin D → ZMod L) → Bool} :
    IsEnergySymmetry (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
      (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i)
      (neutralSubspace b (hypercubicTorus L D) o s) (mesonTranslation b r v) := by
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L) hU
  have hlt := fun g ↦ (hl.basis.isAdjoint_translations g).1
  have hrt := fun g ↦ (hl.basis.isAdjoint_translations g).2
  have hσ := isLatticeSymmetry_torusShift v
  refine ⟨fun φ ψ ↦ ?_, fun ψ hψ ↦ ⟨?_, ?_⟩, fun ψ z hz x ↦ ?_⟩
  · have h1 := star_fermionSymmetry_mul (b := b) (Λ := hypercubicTorus L D)
      (σV := Equiv.addRight v) (σE := torusLinkShift v) hF r
    have h2 := DFunLike.congr_fun h1 ψ
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg _ h2
  · exact reorderL2_mem_physicalSubspace hF hlt hrt _ _
      (hσ.relabelL2_mem_physicalSubspace (fun _ ↦ rfl) hlt hrt hF.unitary hψ.1)
  · exact fermionSymmetry_mem_numberSubspace hF r hψ.2
  · set A := ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i with hA
    have h1 := preservesEnergy_fermionSymmetry (b := b) (Λ := hypercubicTorus L D)
      (σV := Equiv.addRight v) (σE := torusLinkShift v) (ev := ev) (a := fun _ ↦ a)
      (M := fun v (S : Finset (Fin N)) ↦ m v * S.card) hF (fun _ ↦ rfl)
      (fun x ↦ funext fun S ↦ by rw [Equiv.coe_addRight, hv.mass]) r ψ (z - A ψ) (fun x ↦ by
        rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
    have h2 := hσ.fermionSymmetry_sum (b := b) (fun _ ↦ rfl) (fun _ ↦ rfl) r hF hl.unitary
      hv.plaquette hv.hop ψ
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_iff_eq_add] at h1
    refine h1.trans ?_
    congr 1
    exact congrArg (fun w ↦ w x) h2

omit [μ.IsMulLeftInvariant] in
/-- The translations permute the hopping terms. -/
theorem IsMesonLink.shift_unitHop (hl : IsMesonLink μ T b ev o u₀ f) (r : (Fin D → ZMod L) ↪ ℕ)
    (v : Fin D → ZMod L) (e : (Fin D → ZMod L) × Fin D)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))) :
    mesonTranslation b r v (unitHop b r e ψ) =
      unitHop b r (torusLinkShift v e) (mesonTranslation b r v ψ) :=
  (isLatticeSymmetry_torusShift v).fermionSymmetry_fermionCoupling (b := b) (fun _ ↦ rfl)
    (fun _ ↦ rfl) r (MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L)
      (specialUnitaryHom_mem_unitaryGroup (n := Fin N))) hl.unitary (fun _ ↦ rfl) (fun _ ↦ rfl)
      (.inr e) ψ

/-- **The mesons under translations.** The setting is that of
`LGT.YangMills.exists_meson_flat_band`. There are an orthonormal basis `b` of the functions of a
link and numbers `x₀, K, g > 0`, which depend on `N`, `D`, `ρ` and `B` only, such that the isolated
band of the `D L^D` mesons has an orthonormal basis `Φ_e`, labelled by the links, with the hopping
matrix `t'` and the following properties for every translation `v` that leaves the masses and the
couplings invariant (`LGT.YangMills.IsMesonTranslation`), with one phase `λ_v`:

* `S_v Ψ_0 = λ_v Ψ_0` and `S_v Φ_e = λ_v Φ_{e + v}` for the translation `S_v` of the states;
* `t'_{e + v, e' + v} = t'_{e e'}`.

Up to `K (θ³ / a²) e^{-dist(e, e') / 8}` the matrix `t'` is `(E_0 + m) δ + B Bᴴ / ε`, that of the
hops through the vertices (`LGT.starMatrix`), as in `LGT.YangMills.exists_meson_flat_band`. -/
theorem exists_covariant_meson_band {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) {B : ℝ} (hB : 0 < B) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
        ∀ (r : (Fin D → ZMod L) ↪ ℕ) {a θ : ℝ} {m : (Fin D → ZMod L) → ℝ}
          {β : PlaquetteIndex L D → ℂ} {t : (Fin D → ZMod L) × Fin D → ℂ} {Q : ℕ},
        0 < a → 0 < θ → θ ≤ x₀ * a → IsStaggeredMass L D (ρ * a) m →
        (∀ p, ‖β p‖ ≤ B * (θ ^ 2 / a)) → (∀ e, ‖t e‖ = θ) →
        2 * Q = N * Fintype.card (Fin D → ZMod L) →
        ∃ (Ψ : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (E : Fin (Fintype.card ((Fin D → ZMod L) × Fin D) + 1) → ℝ)
          (Φ : (Fin D → ZMod L) × Fin D →
            ConfigL2 ((Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))
          (t' : Matrix ((Fin D → ZMod L) × Fin D) ((Fin D → ZMod L) × Fin D) ℂ)
          (τ : (Fin D → ZMod L) × Fin D → ℂ),
          IsIsolatedBand (physicalSubspace b (basis (Fin N)) (hypercubicTorus L D)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
                numberSubspace κ (Fin D → ZMod L) ((Fin D → ZMod L) × Fin D)
                  (Finset.card : Finset (Fin N) → ℕ) Q)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun v S ↦ m v * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) Ψ E Φ t'
            (E 0 + bareMesonMass N ρ a + g * a) ∧
          (∀ v, IsMesonTranslation m β t v → ∃ lam : ℂ, ‖lam‖ = 1 ∧
            mesonTranslation b r v (Ψ 0) = lam • Ψ 0 ∧
            (∀ e, mesonTranslation b r v (Φ e) = lam • Φ (torusLinkShift v e)) ∧
            ∀ e e', t' (torusLinkShift v e) (torusLinkShift v e') = t' e e') ∧
          (∀ e, τ e = t e ∨ τ e = star (t e)) ∧
          ∀ e e', ‖t' e e' - (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
              (starMatrix τ * (starMatrix τ)ᴴ) e e' +
              if e = e' then ((E 0 + mesonMass N D ρ a θ : ℝ) : ℂ) else 0)‖ ≤
            K * (θ ^ 3 / a ^ 2) * Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 8)) := by
  classical
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₀, K, g, hx₀, hK, hg, hxK, H⟩ := hl.exists_band_second_order hN hT hD hρ hρ' hB
  have hNt : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
  -- the sums of the decay factors
  set S : ℝ := D * distanceSum D (1 / 8) + 1 with hS
  have hds : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun r ↦ by positivity
  have hS1 : 1 ≤ S := le_add_of_nonneg_left (by positivity)
  have hS0 : 0 < S := one_pos.trans_le hS1
  refine ⟨κ, b, ev, o, hl.basis, min x₀ (1 / (80 * S * K)), K + 28 * (S * K * (S * K)), g,
    by positivity, by positivity, hg, ?_⟩
  intro L _ hL r a θ m β t Q ha hθ hle hm hβ ht hQ
  have : Fact (1 < L) := ⟨by omega⟩
  have hle₁ := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have hsmall : S * (K * (θ / a)) ≤ 1 / 80 := by
    have h1 := (div_le_iff₀ ha).2 (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le))
    calc S * (K * (θ / a)) ≤ S * (K * (1 / (80 * S * K))) := by gcongr
      _ = 1 / 80 := by field_simp
  obtain ⟨s, hms, hs, hB'⟩ := hm.exists_colour (N := N) (by omega) (mul_pos hρ0 ha) hD
  obtain rfl := vacuumQuarks_of_half hB' hQ
  obtain ⟨Ψ, E, Φ, t₀, hI, ⟨ζ, hζ, -, hcr⟩, ht₂, ht₃⟩ := H hL r ha hθ hle₁ hs hβ ht
  have hI' := isIsolatedBand_staggered hms hI
  set z : ℝ := -(ρ * a * vacuumQuarks (Fin N) s) with hz
  have hbare : bareMesonMass N ρ a = (2 * ρ + fundamentalCasimir (Fin N)) * a := by
    rw [bareMesonMass]; ring
  -- the energies
  have hTs := isSelfAdjoint_sum Finset.univ fun i _ ↦
    (MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L)
      (specialUnitaryHom_mem_unitaryGroup (n := Fin N))).isSelfAdjoint
        (plaq := hypercubicSquares L D) (β := β) (t := t) hl.unitary r i
  have hεt : ∀ e e', ‖(t₀ + (z : ℂ) • (1 : Matrix _ _ ℂ) : Matrix _ _ ℂ) e e' -
      if e = e' then ((E 0 + z + bareMesonMass N ρ a : ℝ) : ℂ) else 0‖ ≤ K * (θ ^ 2 / a) *
        Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) := fun e e' ↦ by
    refine le_of_eq_of_le (congrArg _ ?_) (ht₂ e e')
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · push_cast
      rw [smul_eq_mul]
      ring
    · rw [smul_zero, add_zero]
  have hexp : ∀ e e' : (Fin D → ZMod L) × Fin D,
      Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) =
        Real.exp (-(1 / 4 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) := fun e e' ↦ by
    congr 1; ring
  simp only [hexp] at hεt hcr
  have hI'' : IsIsolatedBand _ _ _ Ψ (fun k ↦ E k + z) Φ _
      (E 0 + z + bareMesonMass N ρ a + g * a) := hI'.mono (le_of_eq (by ring))
  have hε0 : 0 < bareMesonMass N ρ a := by rw [hbare]; positivity
  have hsep : K * (θ ^ 2 / a) * plaquetteSum D D ≤ min (g * a) (bareMesonMass N ρ a) / 2 := by
    have h1 := second_order_error_le (mul_pos hK (one_pos.trans_le (one_le_plaquetteSum D D))) ha
      hθ hle₁ hxK
    rw [hbare, ← min_mul_of_nonneg _ _ ha.le]
    linarith
  obtain ⟨hE0, hEγ⟩ := band_energies hI'' hε0 (mul_pos hg ha) (by positivity) hεt hsep
  have hζ0 : 1 / 2 ≤ ‖ζ * ((Real.sqrt N : ℝ) : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc (1 / 2 : ℝ) = 1 / 2 * 1 := by ring
      _ ≤ _ := mul_le_mul hζ hsN zero_le_one (norm_nonneg _)
  obtain ⟨Φ', t', hc, hv, h8⟩ := exists_covariant_band_torus
    (𝒱 := {v : Fin D → ZMod L // IsMesonTranslation m β t v}) hI'' hTs hE0 hEγ
    (Y := unitHop b r) (S := fun v ↦ mesonTranslation b r v.val)
    (π := fun v ↦ torusLinkShift v.val) (fun v ↦ hl.isEnergySymmetry r v.property)
    (fun v ↦ hl.shift_unitHop r v.val) (by positivity) (by positivity) hζ0 hεt
    (fun e e' ↦ hcr e' e) hsmall
  refine ⟨Ψ, fun k ↦ E k + z, Φ', t', hopAmplitude (hypercubicTorus L D) s t, hc,
    fun v hvs ↦ hv ⟨v, hvs⟩, fun e ↦ ?_, fun e e' ↦ ?_⟩
  · rw [hopAmplitude]
    split_ifs
    exacts [.inr rfl, .inl rfl]
  · have k1 := h8 e e'
    have k2 := ht₃ e e'
    set δ := Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 8)) with hδ
    have k3 : Real.exp (-(1 / 4 / 2 * ((hypercubicNeighbours L D).dist e.1 e'.1 : ℝ))) = δ := by
      rw [hδ]; congr 1; ring
    have k4 : Real.exp (-((hypercubicNeighbours L D).dist e.1 e'.1 / 4)) ≤ δ := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have : (0 : ℝ) ≤ (hypercubicNeighbours L D).dist e.1 e'.1 := Nat.cast_nonneg _
      linarith
    rw [k3] at k1
    have k6 : t' e e' - (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
        (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
          (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
        if e = e' then ((E 0 + z + mesonMass N D ρ a θ : ℝ) : ℂ) else 0) =
        (t' e e' - (t₀ + (z : ℂ) • (1 : Matrix _ _ ℂ) : Matrix _ _ ℂ) e e') +
        (t₀ e e' - (((bareMesonMass N ρ a : ℝ) : ℂ)⁻¹ *
          (starMatrix (hopAmplitude (hypercubicTorus L D) s t) *
            (starMatrix (hopAmplitude (hypercubicTorus L D) s t))ᴴ) e e' +
          if e = e' then ((E 0 + mesonMass N D ρ a θ : ℝ) : ℂ) else 0)) := by
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs
      · push_cast
        rw [smul_eq_mul]
        ring
      · rw [smul_zero]
        ring
    rw [k6]
    refine (norm_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
    calc _ ≤ 28 * (S * (K * (θ / a)) * (S * (K * (θ ^ 2 / a)))) * δ +
          K * (θ ^ 3 / a ^ 2) * δ := by gcongr
      _ = _ := by field_simp; ring

end YangMills

end LGT

end
