/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexNumber

/-!
# The densities of fermions with a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`, on a lattice where
`q` links meet at every vertex of `A`. To the fourth order the energy of a filling with the numbers
`n_z` of full neighbours of the vertices `z` of the full sublattice `B` is

`Φ₀ + κ K + W ∑_{z ∈ B} n_z (n_z - 1) / 2`,

`K` the number of the full vertices of `A`, `∑_z n_z = q K`. It is a convex function of the `n_z`,
so it lies above its tangents (`LGT.YangMills.MatterSites.le_fillingEnergy`), with equality for a
filling with `n_z = k` for all `z` (`LGT.YangMills.MatterSites.fillingEnergy_of_forall_eq`).

So the energies of the sectors with a given number of fermions lie above a convex function that is
linear between its corners at `n_z = k`, and touch it there, up to an error of the fifth order for
every site. The corner `k` has the slopes `ξ_{k-1}` and `ξ_k`, `N ξ_j = κ + q W j`, and at the
chemical potential `s` with `ξ_{k-1} + η ≤ s ≤ ξ_k - η` the number of the fermions is that of the
corner, up to the error divided by `η` (`LGT.YangMills.MatterSites.abs_sub_le_of_isMin`).

It is not claimed that the filling with `n_z = k` is unique, and nothing is said on the gap.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- The numbers `n (n - 1) / 2` lie above their tangents. -/
theorem mul_sub_le_choose_two (n : ℕ) (k : ℤ) :
    (k : ℝ) * n - k * (k + 1) / 2 ≤ (n.choose 2 : ℝ) := by
  have h1 : (0 : ℤ) ≤ (n - k) * (n - k - 1) := by
    rcases le_or_gt (n - k : ℤ) 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · exact mul_nonneg h.le (by linarith [Int.add_one_le_iff.2 h])
  have h2 : (0 : ℝ) ≤ (n - k) * (n - k - 1) := by exact_mod_cast h1
  rw [Nat.cast_choose_two]
  linarith

/-! ### Counting -/

section Count

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {Λ : Lattice V E} {s : V → Bool}
  {q : ℕ}

variable (s) in
/-- The number of the full vertices of the free sublattice. -/
def freeNumber (ν : V → Bool) : ℕ := (Finset.univ.filter fun v ↦ s v = false ∧ ν v = true).card

omit [DecidableEq V] in
theorem fullNumber_eq (ν : V → Bool) :
    fullNumber s ν = (Finset.univ.filter fun v ↦ s v = true).card + freeNumber s ν := by
  classical
  rw [fullNumber, freeNumber, ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card (Finset.ext fun v ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases s v <;> cases ν v <;> simp
  · rw [Finset.disjoint_filter]
    intro v _ h1 h2
    rw [h1] at h2
    simp at h2

variable (hs : ∀ e, s (Λ.dst e) = !s (Λ.src e))

include hs

theorem fullNeighbours_eq_zero {z : V} (hz : s z = false) (ν : V → Bool) :
    fullNeighbours Λ s ν z = 0 := by
  rw [fullNeighbours, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e - ⟨h, -⟩
  have h1 := s_fullEnd hs e
  rw [h, hz] at h1
  exact Bool.false_ne_true h1

/-- **The number of the links with a full end in `A`.** -/
theorem sum_fullNeighbours
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)
    (ν : V → Bool) : ∑ z, fullNeighbours Λ s ν z = q * freeNumber s ν := by
  have h1 : ∑ z, fullNeighbours Λ s ν z =
      (Finset.univ.filter fun e ↦ ν (freeEnd Λ s e) = true).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fullEnd Λ s) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [fullNeighbours, Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ and_comm)
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := freeEnd Λ s)
    (t := Finset.univ.filter fun v ↦ s v = false ∧ ν v = true) fun e he ↦ by
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, s_freeEnd hs e, h2⟩),
    freeNumber, mul_comm, ← smul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun v hv ↦ ?_
  obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hv
  rw [← hq v h2, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
  rw [h, h3]

/-- The pairs of full neighbours lie above a linear function of the number of the full vertices. -/
theorem le_sum_choose_two
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)
    (ν : V → Bool) (k : ℤ) :
    (k : ℝ) * (q * freeNumber s ν) -
        (Finset.univ.filter fun v ↦ s v = true).card * (k * (k + 1) / 2 : ℝ) ≤
      ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) := by
  have h1 : ((q * freeNumber s ν : ℕ) : ℝ) = ∑ z, (fullNeighbours Λ s ν z : ℝ) := by
    rw [← sum_fullNeighbours hs hq ν]; push_cast; rfl
  have h2 : ((Finset.univ.filter fun v ↦ s v = true).card : ℝ) * (k * (k + 1) / 2 : ℝ) =
      ∑ v, if s v = true then (k * (k + 1) / 2 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← Nat.cast_mul, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : s z = true
  · rw [ite_eq_left hz]
    exact mul_sub_le_choose_two _ k
  · rw [ite_eq_right hz, fullNeighbours_eq_zero hs (by simpa using hz) ν]
    simp

/-- The pairs of full neighbours, if all vertices of `B` have `k` of them. -/
theorem sum_choose_two_of_forall_eq
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)
    {ν : V → Bool} {k : ℕ} (hk : ∀ z, s z = true → fullNeighbours Λ s ν z = k) :
    ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ) =
        (Finset.univ.filter fun v ↦ s v = true).card * (k * (k - 1) / 2 : ℝ) ∧
      q * freeNumber s ν = k * (Finset.univ.filter fun v ↦ s v = true).card := by
  constructor
  · have h2 : ((Finset.univ.filter fun v ↦ s v = true).card : ℝ) * (k * (k - 1) / 2 : ℝ) =
        ∑ v, if s v = true then (k * (k - 1) / 2 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h2]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : s z = true
    · rw [ite_eq_left hz, hk z hz, Nat.cast_choose_two]
    · rw [ite_eq_right hz, fullNeighbours_eq_zero hs (by simpa using hz) ν]
      simp
  · rw [← sum_fullNeighbours hs hq ν, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : s z = true
    · rw [ite_eq_left hz, hk z hz, mul_one]
    · rw [ite_eq_right hz, fullNeighbours_eq_zero hs (by simpa using hz) ν, mul_zero]

end Count

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ}
  [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hb : IsLinkBasis μ hD hU T b ev o c)
  {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

/-- **The filling energy as a sum over the vertices of `B`**, for equal terms `κ₁` at all vertices
of `A`. -/
structure HasFillingEnergy [Fintype P] (r : V ↪ ℕ) (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
    (b : Module.Basis κ ℂ (Space D)) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)
    (κ₁ W : ℝ) : Prop where
  /-- The energy of a filling. -/
  eq : ∀ ν, fillingEnergy b plaq β t r hm ν = fillingEnergy b plaq β t r hm (fun _ ↦ false) +
    κ₁ * freeNumber s ν + W * ∑ z, ((fullNeighbours Λ s ν z).choose 2 : ℝ)
  /-- The repulsion. -/
  nonneg : 0 ≤ W

section Filling

variable [Fintype P] {κ₁ W : ℝ} (hE : HasFillingEnergy r hm b plaq β t κ₁ W) {q : ℕ}
  (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)

include hE hq

/-- **The tangents of the filling energy**, as functions of the number of the full vertices. -/
theorem le_fillingEnergy (ν : V → Bool) (k : ℤ) :
    fillingEnergy b plaq β t r hm (fun _ ↦ false) -
        (Finset.univ.filter fun v ↦ s v = true).card * (W * (k * (k + 1) / 2)) +
        (κ₁ + q * W * k) * freeNumber s ν ≤ fillingEnergy b plaq β t r hm ν := by
  have h1 := mul_le_mul_of_nonneg_left (le_sum_choose_two hm.bipartite hq ν k) hE.nonneg
  rw [hE.eq ν]
  linarith

/-- **The energy of a filling with `k` full neighbours of every vertex of `B`.** -/
theorem fillingEnergy_of_forall_eq {ν : V → Bool} {k : ℕ}
    (hk : ∀ z, s z = true → fullNeighbours Λ s ν z = k) :
    fillingEnergy b plaq β t r hm ν = fillingEnergy b plaq β t r hm (fun _ ↦ false) +
      κ₁ * freeNumber s ν +
        (Finset.univ.filter fun v ↦ s v = true).card * (W * (k * (k - 1) / 2)) := by
  rw [hE.eq ν, (sum_choose_two_of_forall_eq hm.bipartite hq hk).1]
  ring

end Filling

include hUl hb hζ hz₀ htr

/-- **The densities.** Let `N ξ_j = κ₁ + q W j`, and let `ν` be a filling with `k` full neighbours
of every vertex of `B`. If a gauge-invariant state with `N₁` fermions minimizes the energy at the
chemical potential `s'`, up to `ε`, and `ξ_{k-1} + η ≤ s' ≤ ξ_k - η`, then `N₁` differs from the
number of the fermions of `ν` by at most `(ε + 6·10⁹ a⁵ J |E ⊕ V|) / η`. -/
theorem abs_sub_le_of_isMin [Fintype P] (hN : 3 ≤ Fintype.card n) (hdet : ∀ g, (D g).det = 1)
    (hsp : HasSimplePlaquettes plaq) {τ : Finset (E ⊕ V) → ℝ} {a : ℝ}
    (hT : IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
      (∑ i, couplingFamily b Λ plaq β t r i) τ) (hτ : HasWeight 4 τ a) (ha0 : 0 < a)
    (ha : a ≤ 1 / 400) {κ₁ W : ℝ} (hE : HasFillingEnergy r hm b plaq β t κ₁ W) {q : ℕ}
    (hq : ∀ x, s x = false → (Finset.univ.filter fun e ↦ freeEnd Λ s e = x).card = q)
    {ν : V → Bool} {k : ℕ} (hk : ∀ z, s z = true → fullNeighbours Λ s ν z = k) {ξ₀ ξ₁ : ℝ}
    (hξ₀ : Fintype.card n * ξ₀ = κ₁ + q * W * (k - 1)) (hξ₁ : Fintype.card n * ξ₁ = κ₁ + q * W * k)
    (hξ₀J : Fintype.card n * |ξ₀| ≤ J / 2) (hξ₁J : Fintype.card n * |ξ₁| ≤ J / 2)
    {s' η ε : ℝ} (hη : 0 < η) (hs₀ : ξ₀ + η ≤ s') (hs₁ : s' ≤ ξ₁ - η) {N₁ : ℕ}
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ ⊓
      numberSubspace κ V E Finset.card N₁) (hψ1 : ‖ψ‖ = 1) {φ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hφ : ∀ x, φ x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ x)
    (hmin : ∀ ψ' ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      o ∅ ⊓ numberSubspace κ V E Finset.card (Fintype.card n * fullNumber s ν), ‖ψ'‖ = 1 →
      ∀ φ' : ConfigL2 (E ⊕ V) (κ × Finset n),
        (∀ x, φ' x = ((∑ i, freeEnergy o u s m₀ Ji i x : ℝ) : ℂ) * ψ' x) →
      (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re - s' * N₁ ≤
        (⟪ψ', φ' + (∑ i, quarkTerm b Λ plaq β t r i) ψ'⟫_ℂ).re -
          s' * (Fintype.card n * fullNumber s ν : ℕ) + ε) :
    |(N₁ : ℝ) - (Fintype.card n * fullNumber s ν : ℕ)| ≤
      (ε + 6 * 10 ^ 9 * a ^ 5 * J * Fintype.card (E ⊕ V)) / η := by
  obtain ⟨hlow, hup⟩ := energies_of_fillings r hm hU hUl hb hζ hz₀ hN hdet htr hsp hT hτ ha0 ha
  obtain ⟨ψ', hψ', hψ'1, φ', hφ', hle⟩ := hup ν
  have h0 := hmin ψ' hψ' hψ'1 φ' hφ'
  have hF : ∀ ν', (fullNumber s ν' : ℝ) =
      (Finset.univ.filter fun v ↦ s v = true).card + freeNumber s ν' := fun ν' ↦ by
    rw [fullNumber_eq]; push_cast; rfl
  have hval := fillingEnergy_of_forall_eq r hm hE hq hk
  have hcount : (q : ℝ) * freeNumber s ν = k * (Finset.univ.filter fun v ↦ s v = true).card := by
    exact_mod_cast (sum_choose_two_of_forall_eq hm.bipartite hq hk).2
  set B := ((Finset.univ.filter fun v ↦ s v = true).card : ℝ)
  set Φ₀ := fillingEnergy b plaq β t r hm fun _ ↦ false
  set err := a ^ 5 * J * (Fintype.card (E ⊕ V) : ℝ) with herr
  have herr1 : 3 * 10 ^ 9 * a ^ 5 * J * (Fintype.card (E ⊕ V) : ℝ) = 3 * 10 ^ 9 * err := by
    rw [herr]; ring
  have herr2 : 6 * 10 ^ 9 * a ^ 5 * J * (Fintype.card (E ⊕ V) : ℝ) = 6 * 10 ^ 9 * err := by
    rw [herr]; ring
  rw [herr1] at hle
  rw [herr2]
  set e₁ := (⟪ψ, φ + (∑ i, quarkTerm b Λ plaq β t r i) ψ⟫_ℂ).re
  set e₂ := (⟪ψ', φ' + (∑ i, quarkTerm b Λ plaq β t r i) ψ'⟫_ℂ).re
  -- the two slopes
  have key : ∀ (j : ℤ) (ξ : ℝ), (j : ℝ) = k ∨ (j : ℝ) = k - 1 →
      Fintype.card n * ξ = κ₁ + q * W * j → Fintype.card n * |ξ| ≤ J / 2 →
      (ξ - s') * (N₁ - (Fintype.card n * fullNumber s ν : ℕ)) ≤ ε + 6 * 10 ^ 9 * err := by
    intro j ξ hj hξ hξJ
    have h1 := hlow N₁ (Φ₀ - B * (W * (j * (j + 1) / 2)) - Fintype.card n * ξ * B) ξ hξJ
      (fun ν' ↦ by
        have h2 := le_fillingEnergy r hm hE hq ν' j
        rw [hF ν', hξ]
        refine le_trans (le_of_eq ?_) h2
        ring) ψ hψ hψ1 φ hφ
    rw [herr1] at h1
    have h3 : Φ₀ - B * (W * (j * (j + 1) / 2)) - Fintype.card n * ξ * B +
        ξ * (Fintype.card n * fullNumber s ν : ℕ) = fillingEnergy b plaq β t r hm ν := by
      rw [hval]
      push_cast
      rw [hF ν]
      have h4 : ξ * (Fintype.card n * (B + freeNumber s ν)) =
          Fintype.card n * ξ * B + (κ₁ + q * W * j) * freeNumber s ν := by rw [← hξ]; ring
      rw [h4]
      rcases hj with hj | hj <;> rw [hj]
      · linear_combination (W * k) * hcount
      · linear_combination (W * (k - 1)) * hcount
    linarith
  rw [le_div_iff₀ hη]
  have h1 := key k ξ₁ (.inl (by simp)) (by rw [hξ₁]; push_cast; ring) hξ₁J
  have h2 := key (k - 1) ξ₀ (.inr (by push_cast; ring)) (by rw [hξ₀]; push_cast; ring) hξ₀J
  rcases abs_cases ((N₁ : ℝ) - (Fintype.card n * fullNumber s ν : ℕ)) with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3, mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith) h4).trans h1
  · rw [h3]
    refine le_trans ?_ h2
    nlinarith

end MatterSites

end YangMills

end LGT

end
