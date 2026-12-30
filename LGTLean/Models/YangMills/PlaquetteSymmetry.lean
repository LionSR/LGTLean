/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BlochSymmetry

/-!
# Hypercubic symmetry in the thermodynamic limit

The symmetry holds for the entire matrix in a suitable basis. In
particular the unordered spectrum with all multiplicities is invariant
at every real momentum, independently of this basis.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites
open scoped InnerProductSpace lp

variable {L D : ℕ}

open Filter

variable {Q : Type*} {dir : Q → Directions D} {ρ : Equiv.Perm (Fin D) → Equiv.Perm Q}
  {τ : Fin D → Equiv.Perm Q} {rev : Equiv.Perm Q}

/-- Action of the point group on a hopping matrix. -/
structure IsSymmetricHopping (dir : Q → Directions D) (ρ : Equiv.Perm (Fin D) → Equiv.Perm Q)
    (τ : Fin D → Equiv.Perm Q) (rev : Equiv.Perm Q)
    (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) : Prop where
  axes : ∀ σ x p y q, t (axisSites L σ x, ρ σ p) (axisSites L σ y, ρ σ q) = t (x, p) (y, q)
  reflect : ∀ i x p y q, t (reflectCorner L i (dir p) x, τ i p)
    (reflectCorner L i (dir q) y, τ i q) = t (x, p) (y, q)
  reverse : ∀ x p y q, t (x, rev p) (y, rev q) = t (x, p) (y, q)

/-- Reversal of an oriented internal state. -/
def reversePair (D : ℕ) : Equiv.Perm (Directions D × Bool) :=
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

/-- Explicit changes of basis for the generators of the point group. -/
structure IsSymmetricSymbol (dir : Q → Directions D) (ρ : Equiv.Perm (Fin D) → Equiv.Perm Q)
    (τ : Fin D → Equiv.Perm Q) (rev : Equiv.Perm Q)
    (N : (Fin D → ℂ) → Matrix Q Q ℂ) : Prop where
  axes : ∀ σ (x : Fin D → ℝ), IsBlochIntertwiner (N fun μ ↦ x μ)
    (N fun μ ↦ axisMomentum σ x μ) (ρ σ) (fun _ ↦ 1)
  reflect : ∀ i (x : Fin D → ℝ), IsBlochIntertwiner (N fun μ ↦ x μ)
    (N fun μ ↦ reflectMomentum i x μ) (τ i) (fun p ↦ blochReflectionPhase i x (dir p))
  reverse : ∀ (x : Fin D → ℝ) p q, N (fun i ↦ x i) (rev p) (rev q) = N (fun i ↦ x i) p q

variable {M N : (Fin D → ℂ) → Matrix Q Q ℂ}

theorem IsSymmetricSymbol.axes_zero (h : IsSymmetricSymbol dir ρ τ rev N)
    (σ : Equiv.Perm (Fin D)) (p q : Q) : N 0 (ρ σ p) (ρ σ q) = N 0 p q := by
  simpa [axisMomentum, Pi.zero_def] using h.axes σ 0 p q

theorem IsSymmetricSymbol.reflect_zero (h : IsSymmetricSymbol dir ρ τ rev N) (i : Fin D)
    (p q : Q) : N 0 (τ i p) (τ i q) = N 0 p q := by
  have h0 : reflectMomentum i 0 = 0 := by simp [reflectMomentum]
  simpa [h0] using! h.reflect i 0 p q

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
