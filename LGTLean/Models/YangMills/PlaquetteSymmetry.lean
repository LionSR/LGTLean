/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BlochSymmetry

/-!
# Symmetry of the one-glueball Hamiltonian under the group of the hypercube

Setting: a matrix `t` on the torus `(ℤ/L)^D` with a finite set `Q` of states at every point, such
as the matrix of the Hamiltonian between the one-glueball states, where `Q` is the set of pairs of
directions with an orientation. The symmetries are the permutations `σ` of the axes, the
reflections of an axis `i`, and the reversal of the orientation. They act on `Q` by permutations
`ρ σ`, `τ i` and `rev`; a reflection also moves the lower corner of a plaquette that contains the
axis `i` (`reflectCorner`).

The matrix at the momentum `k`, `N(k) = ∑_z e^{-i k z} t(z, 0)` (`blochMatrix`), then satisfies

* `N(σ k)_{σp, σq} = N(k)_{pq}`,
* `N(r_i k)_{τp, τq} = u_p N(k)_{pq} u_q⁻¹`, with `u_p = e^{-i k_i}` if the plane `p` contains the
  axis `i` and `u_p = 1` otherwise,
* `N(k)_{rev p, rev q} = N(k)_{pq}`.

These relations pass to limits `L → ∞`. They imply that the characteristic polynomial of `N(k)`,
hence the energies with their multiplicities, is invariant under permutations and sign changes of
the components of a real momentum `k`.

## Main definitions

* `LGT.YangMills.IsSymmetricHopping`, `LGT.YangMills.IsSymmetricSymbol`: the symmetry of `t` and
  of `N`.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.oriented_symmetric`: the one-glueball matrix is
  symmetric.
* `LGT.YangMills.isSymmetricSymbol_of_limit`: the symmetry of the limit `L → ∞`.
* `LGT.YangMills.IsSymmetricSymbol.charpoly`: the spectrum has the symmetry of the hypercube.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites
open scoped InnerProductSpace lp

variable {L D : ℕ}

open Filter

variable {Q : Type*} {dir : Q → Plane D} {ρ : Equiv.Perm (Fin D) → Equiv.Perm Q}
  {τ : Fin D → Equiv.Perm Q} {rev : Equiv.Perm Q}

/-- A matrix `t` on the torus with the index set `Q` at every point is invariant under the
permutations of the axes, the reflections and the reversal of orientations. Here `dir q` is the
plane of `q ∈ Q`, and `ρ`, `τ`, `rev` are the actions on `Q`. -/
structure IsSymmetricHopping (dir : Q → Plane D) (ρ : Equiv.Perm (Fin D) → Equiv.Perm Q)
    (τ : Fin D → Equiv.Perm Q) (rev : Equiv.Perm Q)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) : Prop where
  /-- `t(σ x, ρ_σ p; σ y, ρ_σ q) = t(x, p; y, q)` for the permutations `σ` of the axes. -/
  axes : ∀ σ x p y q, t (axisSites L σ x, ρ σ p) (axisSites L σ y, ρ σ q) = t (x, p) (y, q)
  /-- Invariance under the reflection of the axis `i`, which maps the corner `x` of a plaquette in
  the plane `dir p` to `reflectCorner L i (dir p) x`. -/
  reflect : ∀ i x p y q, t (reflectCorner L i (dir p) x, τ i p)
    (reflectCorner L i (dir q) y, τ i q) = t (x, p) (y, q)
  /-- `t(x, rev p; y, rev q) = t(x, p; y, q)`. -/
  reverse : ∀ x p y q, t (x, rev p) (y, rev q) = t (x, p) (y, q)

/-- The permutation of the pairs of a plane and an orientation that reverses the orientation. -/
def reversePair (D : ℕ) : Equiv.Perm (Plane D × Bool) :=
  (Equiv.refl _).prodCongr Equiv.boolNot

section Oriented

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D₀ : G →* Matrix n n ℂ} [NeZero L]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c}

variable {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) κ}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- **The one-glueball matrix is symmetric under the group of the hypercube and charge
conjugation**, for a real coupling `β` of all plaquettes, a faithful representation `D₀` and a gauge
group with a continuous surjective endomorphism `σ` such that `D₀(σ g) = (D₀(g)⁻¹)ᵀ`. -/
theorem IsLinkBasis.IsCovariantBand.oriented_symmetric {β : ℂ}
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam)
    (hT : IsColourBasis T) (hinj : Function.Injective D₀)
    {σ : G →* G} (hc : Continuous σ) (hs : Function.Surjective σ)
    (hd : IsDualHom D₀ σ) (hβ : star β = β) :
    IsSymmetricHopping Prod.fst axisOrientedPair reflectionPair (reversePair D) t :=
  ⟨fun σ x p y q ↦ h.oriented_axes_eq hβ σ (x, p) (y, q),
    fun i x p y q ↦ h.oriented_reflection hT hinj hβ i (x, p) (y, q),
    fun x p y q ↦ h.flip hT hinj hc hs hd (fun _ ↦ hβ) (x, p) (y, q)⟩

end Oriented

/-- A matrix-valued function `N(k)` of the momentum transforms under the permutations of the axes,
the reflections and the reversal of orientations by permutations of `Q` and phases. The relations
are required at real momenta. `IsBlochIntertwiner A B ρ u` means `B (ρ i) (ρ j) u_j = u_i A i j`.
-/
structure IsSymmetricSymbol (dir : Q → Plane D) (ρ : Equiv.Perm (Fin D) → Equiv.Perm Q)
    (τ : Fin D → Equiv.Perm Q) (rev : Equiv.Perm Q)
    (N : (Fin D → ℂ) → Matrix Q Q ℂ) : Prop where
  /-- `N(σ x)_{ρp, ρq} = N(x)_{pq}` for the permutations `σ` of the axes. -/
  axes : ∀ σ (x : Fin D → ℝ), IsBlochIntertwiner (N fun μ ↦ x μ)
    (N fun μ ↦ axisMomentum σ x μ) (ρ σ) (fun _ ↦ 1)
  /-- `N(r_i x)_{τp, τq} u_q = u_p N(x)_{pq}` for the reflection `r_i` of the component `i`, with
  `u_p = e^{-i x_i}` if the plane of `p` contains the axis `i`, and `u_p = 1` otherwise. -/
  reflect : ∀ i (x : Fin D → ℝ), IsBlochIntertwiner (N fun μ ↦ x μ)
    (N fun μ ↦ reflectMomentum i x μ) (τ i) (fun p ↦ blochReflectionPhase i x (dir p))
  /-- `N(x)_{rev p, rev q} = N(x)_{pq}`. -/
  reverse : ∀ (x : Fin D → ℝ) p q, N (fun i ↦ x i) (rev p) (rev q) = N (fun i ↦ x i) p q

variable {M N : (Fin D → ℂ) → Matrix Q Q ℂ}

/-- At zero momentum `N` is invariant under the permutations of the axes. -/
theorem IsSymmetricSymbol.axes_zero (h : IsSymmetricSymbol dir ρ τ rev N)
    (σ : Equiv.Perm (Fin D)) (p q : Q) : N 0 (ρ σ p) (ρ σ q) = N 0 p q := by
  simpa [axisMomentum, Pi.zero_def] using h.axes σ 0 p q

/-- At zero momentum `N` is invariant under the reflections, without a phase. -/
theorem IsSymmetricSymbol.reflect_zero (h : IsSymmetricSymbol dir ρ τ rev N) (i : Fin D)
    (p q : Q) : N 0 (τ i p) (τ i q) = N 0 p q := by
  have h0 : reflectMomentum i 0 = 0 := by simp [reflectMomentum]
  simpa [h0] using! h.reflect i 0 p q

/-- **The spectrum has the symmetry of the hypercube.** If `N` is symmetric and `M(k)` has the
characteristic polynomial of `N(k)` at real `k`, then the characteristic polynomial of `M(k)` is
invariant under permutations and sign changes of the components of `k ∈ ℝ^D`. -/
theorem IsSymmetricSymbol.charpoly [Fintype Q] [DecidableEq Q]
    (h : IsSymmetricSymbol dir ρ τ rev N)
    (hN : IsBlochRepresentative M N) :
    IsHypercubic (fun k : Fin D → ℝ ↦ (M fun i ↦ k i).charpoly) := by
  constructor
  · intro i x
    rw [← hN.charpoly, ← hN.charpoly]
    exact (h.reflect i x).charpoly fun j ↦ blochReflectionPhase_ne _ _ _
  · intro σ x
    rw [← hN.charpoly, ← hN.charpoly]
    exact (h.axes σ x).charpoly fun _ ↦ one_ne_zero

/-- **The symmetry passes to infinite volume.** Let `t_i` be translation-invariant matrices on the
tori of periods `P_i → ∞`, each symmetric in the sense of `IsSymmetricHopping`, whose matrices at
momentum `k`, minus the numbers `v_i`, converge to `N(k)`. Then `N` is symmetric in the sense of
`IsSymmetricSymbol`. -/
theorem isSymmetricSymbol_of_limit [DecidableEq Q] {I : Type*} {l : Filter I} [l.NeBot]
    {P : I → ℕ} [∀ i, NeZero (P i)]
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {v : I → ℝ} (h : IsHoppingLimit l P t v N) (hP : Tendsto P l atTop)
    (hinv : ∀ i z x p y q, t i (x + z, p) (y + z, q) = t i (x, p) (y, q))
    (ht : ∀ i, IsSymmetricHopping dir ρ τ rev (t i)) : IsSymmetricSymbol dir ρ τ rev N := by
  constructor
  · intro σ
    exact h.intertwine hP (b := fun _ _ ↦ 1) (continuous_axisMomentum σ) (fun _ ↦ continuous_const)
      (fun i ↦ blochMatrix_axis (hinv i) σ ((ht i).axes σ))
  · intro j
    exact h.intertwine hP (b := fun x p ↦ blochReflectionPhase j x (dir p))
      (continuous_reflectMomentum j) (fun p ↦ continuous_blochReflectionPhase _ _)
      (fun i ↦ blochMatrix_reflect (hinv i) dir j ((ht i).reflect j))
  · intro x p q
    have h1 := h.intertwine hP (ρ := rev) (b := fun _ _ ↦ 1)
      (continuous_axisMomentum (Equiv.refl _)) (fun _ ↦ continuous_const)
      (fun i ↦ blochMatrix_axis (hinv i) (Equiv.refl _) (fun z p w q ↦
        (ht i).reverse z p w q)) x p q
    simpa [axisMomentum] using h1

end LGT.YangMills

end
