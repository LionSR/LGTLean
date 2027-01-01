/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LevelFrame
import LGTLean.Examples.FreeVertexOrder

/-!
# Number measurements in a band of fermion states

A single basis identifies each local number measurement, as an operator on the band,
with the diagonal matrix obtained by reading a list of classical occupations.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

open RepFunctions GaugeSystem

variable {V E κ n α : Type*} [Fintype α] [Fintype n]

/-- Every bounded function of the quark numbers on `S` gives the corresponding
classical diagonal matrix to accuracy `u |S| + v`. -/
structure IsNumberProfile (c : α → V → ℕ)
    (Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)) (u v : ℝ) : Prop where
  orthonormal : Orthonormal ℂ φ
  mem_span : ∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)
  near : ∀ (S : Finset V) (f : (V → ℕ) → ℝ),
    (∀ k, (∀ z, k z ≤ Fintype.card n) → |f k| ≤ 1) →
    (∀ k k' : V → ℕ, (∀ z ∈ S, k z = k' z) → f k = f k') →
    ∀ A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
    (∀ ψ x, A ψ x = (f fun z ↦ (x (.inr z)).2.card : ℂ) * ψ x) →
    ∀ a b : α → ℂ, ∑ i, ‖a i‖ ^ 2 = 1 → ∑ i, ‖b i‖ ^ 2 = 1 →
      ‖⟪∑ i, a i • φ i, A (∑ i, b i • φ i)⟫_ℂ -
        ∑ i, starRingEnd ℂ (a i) * (b i * f (c i))‖ ≤ u * S.card + v

/-- Relax either part of the error bound without changing the basis. -/
theorem IsNumberProfile.mono {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v u' v' : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (hu : u ≤ u') (hv : v ≤ v') :
    IsNumberProfile c Ψ φ u' v' :=
  ⟨h.orthonormal, h.mem_span, fun S f hf hl A hA a b ha hb ↦
    (h.near S f hf hl A hA a b ha hb).trans
      (add_le_add (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)) hv)⟩

/-- In particular, the basis has the same span as the given orthonormal family. -/
theorem IsNumberProfile.span_eq {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (ho : Orthonormal ℂ Ψ) :
    Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) := by
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact h.mem_span i
  · rw [finrank_span_eq_card h.orthonormal.linearIndependent,
      finrank_span_eq_card ho.linearIndependent]

/-- The matrix elements in the localized basis, including the off-diagonal ones. -/
theorem IsNumberProfile.entry [DecidableEq α] {c : α → V → ℕ}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (S : Finset V) (f : (V → ℕ) → ℝ)
    (hf : ∀ k, (∀ z, k z ≤ Fintype.card n) → |f k| ≤ 1)
    (hl : ∀ k k' : V → ℕ, (∀ z ∈ S, k z = k' z) → f k = f k')
    (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
    (hA : ∀ ψ x, A ψ x = (f fun z ↦ (x (.inr z)).2.card : ℂ) * ψ x) (i j : α) :
    ‖⟪φ i, A (φ j)⟫_ℂ - if i = j then (f (c i) : ℂ) else 0‖ ≤ u * S.card + v := by
  let d := fun i k : α ↦ if k = i then (1 : ℂ) else 0
  have hd : ∀ i, ∑ k, ‖d i k‖ ^ 2 = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (by intro j _ hj; simp [d, hj]) (by simp)]
    simp [d]
  have h1 := h.near S f hf hl A hA (d i) (d j) (hd i) (hd j)
  have he : ∀ i, ∑ k, d i k • φ k = φ i := fun i ↦ by simp [d, ite_smul]
  rw [he, he, Finset.sum_eq_single i (by intro k _ hk; simp [d, hk]) (by simp)] at h1
  simpa [d, ite_mul] using h1

/-- Full negative-mass sites and an arbitrary filling on the free sublattice. -/
def occupationTable (N : ℕ) (s : V → Bool) (p : α → V → Bool) (i : α) (v : V) : ℕ :=
  if s v || p i v then N else 0

/-- Restricting the estimate for a diagonal observable to measurements of the
numbers of quarks. -/
theorem numberProfile_of_filling {G : Type*} [Group G] [LinearOrder n]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {D : G →* Matrix n n ℂ}
    {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
    {Ji m₀ : ℝ} {s : V → Bool} {r : V ↪ ℕ} {p : α → V → Bool}
    {Ψ φ : α → ConfigL2 (E ⊕ V) (κ × Finset n)} {a q : ℝ}
    (h : IsDiagonalBasis (freeSpace b Λ o u Ji m₀ s r)
      (fun i ↦ fillingState n E o s (p i)) Ψ φ a q) :
    IsNumberProfile (occupationTable (Fintype.card n) s p) Ψ φ a (3 * q) := by
  refine ⟨h.orthonormal, h.mem_span, fun S f hf hl A hA x y hx hy ↦ ?_⟩
  let g := fun z : E ⊕ V → κ × Finset n ↦ f fun v ↦ (z (.inr v)).2.card
  have hg : ∀ z, |g z| ≤ 1 := fun z ↦ hf _ (fun v ↦ (z (.inr v)).2.card_le_univ)
  have he : A = mulOp g 1 hg := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun z ↦ hA ψ z)
  have hval : ∀ i, g (fillingState n E o s (p i)) = f (occupationTable (Fintype.card n) s p i) :=
    fun i ↦ congrArg f (funext fun v ↦ by
      change (fill n (s v || p i v)).card = _
      rw [card_fill]
      rfl)
  subst A
  have h1 := h.near (S.map .inr) g hg
    (fun X hX B hB ↦ commute_of_numberFunction r hl hA hX hB) x y hx hy
  simpa only [hval, Finset.card_map] using h1

end LGT.YangMills.MatterSites
