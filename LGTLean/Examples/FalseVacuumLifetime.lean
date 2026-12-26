/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeOrderParameter
import LGTLean.Examples.MassiveFalseVacuum
import LGTLean.Examples.StaggeredTransition
import LGTLean.Examples.TorusTermBalls
import LGTLean.Models.YangMills.PatternMassTorus
import LGTLean.Reduction.MetastableDynamics

/-!
# The lifetime of the false vacuum of strongly coupled `SU(N)` with staggered quarks

The Kogut–Susskind Hamiltonian for `SU(N)`, `N ≥ 3`, with one species of staggered fermions of a
small mass `m > 0` on the torus `(ℤ/L)^D` has at strong coupling a ground state in which the
sublattice preferred by the mass is filled. `LGT.YangMills.exists_falseVacuum_lifetime_torus`:
**there is a gauge-invariant state with the opposite filling at every vertex in which the mean of
every local observable stays nearly constant up to times that are exponentially long in
`(j / m)^D`**, where `j` is the least energy of a wall, as long as `L` is larger than `j / m`. The
state has an energy of the order of `m N L^D` above the ground state.

The exponent has the size of the smallest region of the ground state that can grow in the false
vacuum. A region with a side `ℓ` has walls with an energy of the order of `N j ℓ^{D - 1}` and gains
`m N ℓ^D` from the mass, so it can grow only if `ℓ` is at least of the order of `j / m`.

There is no truncation. The bound is a lower bound of the lifetime; nothing is claimed about the
decay itself, and the constants in the exponent are not optimal.
-/

open Filter ManyBody Matrix MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- The sizes in the bound of the dynamics. -/
private theorem dynamics_sizes {j t w X y S n₁ E₅ r ζ η A : ℝ} {D : ℕ} (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hX : 0 ≤ X) (hy : 0 ≤ y) (hS : 0 ≤ S) (hn : 0 ≤ n₁) (hE : 0 ≤ E₅) (hr : r ≤ 3)
    (hr0 : 0 ≤ r) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ j * (E₅ * X)) (hη : η ≤ j * X) (hA : 0 ≤ A) :
    (2 * ((1 + r) * ζ) * (y * ((D + 1) * 2 ^ D) * (w * t + 2) ^ D * (1 + 4 * (y * n₁) * S)) +
      2 * η) * t * A ≤
      (8 * E₅ * ((D + 1) * 4 ^ D) * (1 + 4 * n₁ * S) + 2) * (y + 1) ^ 2 * (j * t) *
        (1 + w * t) ^ D * X * A := by
  have hwt : 0 ≤ w * t := mul_nonneg hw ht
  have h1 : (w * t + 2) ^ D ≤ 2 ^ D * (1 + w * t) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) D
  have h2 : 1 ≤ (1 + w * t) ^ D := one_le_pow₀ (by linarith)
  have h3 : y * (1 + 4 * (y * n₁) * S) ≤ (y + 1) ^ 2 * (1 + 4 * n₁ * S) := by
    have : 0 ≤ n₁ * S := mul_nonneg hn hS
    nlinarith [mul_nonneg hy this]
  have h4 : (1 + r) * ζ ≤ 4 * (j * (E₅ * X)) := mul_le_mul (by linarith) hζ hζ0 (by norm_num)
  have h5 : (4 : ℝ) ^ D = 2 ^ D * 2 ^ D := by rw [← mul_pow]; norm_num
  have h6 : 1 ≤ (y + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h7 : 2 * ((1 + r) * ζ) * (y * ((D + 1) * 2 ^ D) * (w * t + 2) ^ D *
      (1 + 4 * (y * n₁) * S)) ≤ 8 * E₅ * ((D + 1) * 4 ^ D) * (1 + 4 * n₁ * S) * (y + 1) ^ 2 *
        (1 + w * t) ^ D * (j * X) := by
    calc _ = 2 * ((1 + r) * ζ) * ((D + 1) * 2 ^ D) * (y * (1 + 4 * (y * n₁) * S)) *
          (w * t + 2) ^ D := by ring
      _ ≤ 2 * (4 * (j * (E₅ * X))) * ((D + 1) * 2 ^ D) * ((y + 1) ^ 2 * (1 + 4 * n₁ * S)) *
          (2 ^ D * (1 + w * t) ^ D) := by gcongr
      _ = _ := by rw [h5]; ring
  have h8 : 2 * η ≤ 2 * (y + 1) ^ 2 * (1 + w * t) ^ D * (j * X) := by
    have h9 : 1 ≤ (y + 1) ^ 2 * (1 + w * t) ^ D := one_le_mul_of_one_le_of_one_le h6 h2
    have h10 : 0 ≤ j * X := mul_nonneg hj hX
    nlinarith [mul_le_mul_of_nonneg_right h9 h10]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add h7 h8) ht) hA).trans
    (le_of_eq (by ring))

section Dynamics

variable {N D L : ℕ} [NeZero L] [Fact (1 < L)] {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {f : κ → ℕ} {o : κ}
  {u : Bool → (Fin D → ZMod L) × Fin D → κ → ℝ} {J Ji : ℝ} {r : (Fin D → ZMod L) ↪ ℕ}
  {𝒲 : Set (ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
    ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)))}
  {C D' W A : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
    ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}

/-- The operators of the spaces with the mass commute with distant even operators. -/
theorem commute_of_mem_massSpace {V E n : Type*} [Fintype n] [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] {Λ : Lattice V E} {u : Bool → E → κ → ℝ} {q : V → Finset n → ℂ}
    {r : V ↪ ℕ} {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {C T B : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {X Z : Finset (E ⊕ V)} (hXZ : ¬(X ∩ Z).Nonempty) (hT : T ∈ massSpace Λ o u J Ji q r 𝒲 C X)
    (hB : B ∈ (evenNet (E := E) κ q ∅ r).region Z) : Commute T B := by
  let _ := rankOrder r
  by_cases hX : X ∈ linkSupports Λ
  · refine (evenNet (E := E) κ q ∅ r).commute_of_disjoint ?_
      (exists_region_of_mem_massSpace hX hT).1 hB
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 hXZ
  · rw [eq_zero_of_mem_symmetricSpace hX hT.1]
    exact Commute.zero_left _

/-- **The dynamics in a state that is almost an eigenvector locally**, on the torus. -/
private theorem norm_inner_heisenberg_torus_le
    (hUl : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) [Nonempty κ]
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hβ : ∀ p, ‖β p‖ ≤ B₀) (ht : ∀ e, ‖t e‖ ≤ B₀) {ev : κ → ℝ} {a : (Fin D → ZMod L) × Fin D → ℝ}
    {M : (Fin D → ZMod L) → Finset (Fin N) → ℝ}
    {Hint : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    (hHint : Hint = ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i)
    (hHs : IsSelfAdjoint Hint)
    {Φ : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    (hΦ : ‖Φ‖ = 1) {E₀ γ : ℝ} (hD : IsSelfAdjoint D') (hγ : 0 ≤ γ)
    (hE : ∀ x, MatterLattice.latticeEnergy ev a M x * Φ x + Hint Φ x = E₀ * Φ x + (D' + W) Φ x)
    (hcomm : ∀ (Z : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))) B,
      (∀ X, ¬(X ∩ Z).Nonempty → ∀ O ∈ massSpace (hypercubicTorus L D) o u J Ji
        (fockSign (Fin D → ZMod L) (Fin N)) r 𝒲 C X, Commute O B) →
          ‖D' * B - B * D'‖ ≤ γ * Z.card * ‖B‖)
    {Y : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))}
    (hA : A ∈ (evenNet κ (fockSign (Fin D → ZMod L) (Fin N)) ∅ r).region Y) {s : ℝ} (hs : 0 ≤ s) :
    ‖⟪Φ, heisenberg (MatterLattice.latticeEnergy ev a M) hHs s A Φ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤
      (γ * (Y.card * ((D + 1) * 2 ^ D) *
        (filterSpeed (12 * D ^ 2) (12 * D) (2 * N * B₀) * s + 2) ^ D *
          (1 + 4 * (Y.card * (12 * D ^ 2 : ℕ)) * shellSum D)) + 2 * ‖W‖) * s * ‖A‖ := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin D → ZMod L)
    (specialUnitaryHom_mem_unitaryGroup (n := Fin N))
  let 𝔄 := evenNet (E := (Fin D → ZMod L) × Fin D) κ (fockSign (Fin D → ZMod L) (Fin N)) ∅ r
  let Ψ : 𝔄.Interaction (fermionSites (hypercubicSquares L D)) :=
    ⟨quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r,
      fun i ↦ hF.fermionCoupling_mem_evenNet r hUl i⟩
  have hU : Ψ.IsUniform (12 * D ^ 2) (12 * D) (2 * N * B₀) :=
    { isSelfAdjoint_term := fun i ↦ hF.isSelfAdjoint hUl r i
      bound_nonneg := by positivity
      norm_term_le := fun i ↦ by
        have h1 := hF.norm_fermionCoupling_le' (Λ := hypercubicTorus L D)
          (plaq := hypercubicSquares L D) hUl r hβ ht i
        rwa [Fintype.card_fin] at h1
      finite_setOf_mem := fun _ ↦ Set.toFinite _
      ncard_le := fun v ↦ by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
        exact (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi ↦
          fermionSites_subset_quarkSites i hi)).trans (card_filter_quarkSites_torus_le v)
      card_le := fun i ↦ (Finset.card_le_card (fermionSites_subset_quarkSites i)).trans
        (card_quarkSites_torus_le i) }
  have h1 := norm_inner_localDynamics_sub_le (Ψ := Ψ) (𝒞 := fun X ↦
    massSpace (hypercubicTorus L D) o u J Ji (fockSign (Fin D → ZMod L) (Fin N)) r 𝒲 C X) hU
    (isOnSite_latticeEnergy _ ∅ r ev a M)
    (fun X Z hXZ T hT B hB ↦ commute_of_mem_massSpace hXZ hT hB) hγ hcomm hD hA
    (b := Y.card * ((D + 1) * 2 ^ D)) (by positivity)
    (card_union_ball_hypercubicTorus_le Y) hΦ (E := E₀) (W := W)
    (by rw [hHint] at hE; exact hE) hs
  have h2 : localDynamics (MatterLattice.latticeEnergy ev a M) hU.isSelfAdjoint_term Finset.univ =
      heisenberg (MatterLattice.latticeEnergy ev a M) hHs :=
    heisenberg_congr _ (by rw [hHint]; rfl) _ _
  rwa [h2] at h1

/-- The bound of the dynamics with the sizes of the false vacuum. -/
private theorem norm_inner_heisenberg_torus_le_exp
    (hUl : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) [Nonempty κ]
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hβ : ∀ p, ‖β p‖ ≤ B₀) (ht : ∀ e, ‖t e‖ ≤ B₀) {ev : κ → ℝ} {a : (Fin D → ZMod L) × Fin D → ℝ}
    {M : (Fin D → ZMod L) → Finset (Fin N) → ℝ}
    {Hint : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    (hHint : Hint = ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i)
    (hHs : IsSelfAdjoint Hint)
    {Φ : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))}
    (hΦ : ‖Φ‖ = 1) {E₀ j ρ ζ E₅ X : ℝ} (hD : IsSelfAdjoint D') (hj : 0 ≤ j)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ j * (E₅ * X)) (hE₅ : 0 ≤ E₅) (hX : 0 ≤ X)
    (hW : ‖W‖ ≤ j * X)
    (hE : ∀ x, MatterLattice.latticeEnergy ev a M x * Φ x + Hint Φ x = E₀ * Φ x + (D' + W) Φ x)
    (hcomm : ∀ (Z : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))) B,
      (∀ X, ¬(X ∩ Z).Nonempty → ∀ O ∈ massSpace (hypercubicTorus L D) o u J Ji
        (fockSign (Fin D → ZMod L) (Fin N)) r 𝒲 C X, Commute O B) →
          ‖D' * B - B * D'‖ ≤ 2 * ((1 + ρ) * ζ) * Z.card * ‖B‖)
    {Y : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))}
    (hA : A ∈ (evenNet κ (fockSign (Fin D → ZMod L) (Fin N)) ∅ r).region Y) {s : ℝ} (hs : 0 ≤ s) :
    ‖⟪Φ, heisenberg (MatterLattice.latticeEnergy ev a M) hHs s A Φ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤
      (8 * E₅ * ((D + 1) * 4 ^ D) * (1 + 4 * (12 * D ^ 2 : ℕ) * shellSum D) + 2) *
        (Y.card + 1) ^ 2 * (j * s) *
        (1 + filterSpeed (12 * D ^ 2) (12 * D) (2 * N * B₀) * s) ^ D * X * ‖A‖ :=
  (norm_inner_heisenberg_torus_le hUl hB₀ hβ ht hHint hHs hΦ hD (by positivity) hE hcomm hA
    hs).trans (dynamics_sizes hj hs (filterSpeed_pos (by positivity) _ _).le hX (Nat.cast_nonneg _)
      (shellSum_nonneg D) (Nat.cast_nonneg _) hE₅ hρ hρ0 hζ0 hζ hW (norm_nonneg _))

end Dynamics

/-- The sizes of the filling and of the electric energy. -/
private theorem observable_sizes {t e y j ρ R r₁ c a x τ₀ τ ε G S : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (he : 1 ≤ e) (ht0 : 0 ≤ t) (ht : t ≤ ε / (2 * e) / 4) (hy0 : 0 ≤ y) (hy : y ≤ j) (hj0 : 0 < j)
    (hρ : ρ = 12 * y + t * e * (4 * y / 20 + j)) (hR : 0 ≤ R) (hr : 0 < r₁) (hc : 0 < c)
    (ha : 0 < a) (hx : 0 < x) (hx1 : x ≤ 1) (hτ₀ : 0 ≤ τ₀) (hτ : τ = τ₀ * x)
    (hτx : τ₀ * x ≤ ε / 64) (hj : j = x ^ 2 / c * a)
    (hG : G = 117 / c + 1100 * τ₀ * R * (39 / (c * r₁) + c / 4)) (hxG : x * (G + 1) ≤ ε) :
    t * e * (4 * y / (20 * j) + 1) + 8 * τ ≤ ε / 2 ∧
      (a * S ≤ 9 * ρ + 1100 * τ * R * (3 * ρ / r₁ + a * c / 4) → S ≤ ε) := by
  have he0 : 0 < e := one_pos.trans_le he
  have hte : t * e ≤ ε / 8 := by
    calc t * e ≤ ε / (2 * e) / 4 * e := mul_le_mul_of_nonneg_right ht he0.le
      _ = ε / 8 := by field_simp; norm_num
  have hte0 : 0 ≤ t * e := mul_nonneg ht0 he0.le
  constructor
  · have h1 : 4 * y / (20 * j) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : t * e * (4 * y / (20 * j) + 1) ≤ ε / 8 * (6 / 5) :=
      mul_le_mul hte (by linarith) (by positivity) (by positivity)
    rw [hτ]
    linarith
  · intro h
    have h5 : ρ ≤ 13 * j := by
      have h1 : t * e * (4 * y / 20 + j) ≤ 1 / 8 * (6 / 5 * j) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      rw [hρ]; linarith
    have h6 : j ≤ x / c * a := by
      rw [hj]
      have : x ^ 2 ≤ x := by nlinarith
      gcongr
    have h7 : ρ ≤ 13 * (x / c * a) := h5.trans (by gcongr)
    have h8 : ρ ≤ 13 * (1 / c * a) := h7.trans (by gcongr)
    have h9 : 1100 * τ * R * (3 * ρ / r₁ + a * c / 4) ≤
        1100 * (τ₀ * x) * R * (3 * (13 * (1 / c * a)) / r₁ + a * c / 4) := by
      rw [hτ]; gcongr
    have h10 : a * S ≤ a * (x * G) := by
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h7 (by norm_num)) h9).trans
        (le_of_eq ?_))
      rw [hG]; field_simp; ring
    have h11 := le_of_mul_le_mul_left h10 ha
    linarith

/-- The number of vertices of the small regions. -/
private theorem max_le_floor_add_one {j m : ℝ} {L D ℓ N : ℕ} (hj : 0 ≤ j) (hm : 0 < m)
    (hD : D ≠ 0) (hℓ : ℓ = min L ⌊j / (6 * m)⌋₊) :
    max (j / (4 * (m * N))) (min (L / 2 : ℝ) (j / (12 * m)) ^ D / 2) ≤
      (max ⌊j / (4 * (m * N))⌋₊ (ℓ ^ D / 2) : ℕ) + 1 := by
  set y := j / (6 * m) with hy
  have hy0 : 0 ≤ y := by positivity
  have h12 : j / (12 * m) = y / 2 := by rw [hy]; field_simp; ring
  rw [h12]
  have hr0 : 0 ≤ min (L / 2 : ℝ) (y / 2) := le_min (by positivity) (by positivity)
  push_cast
  refine max_le ((Nat.lt_floor_add_one _).le.trans (add_le_add_left (le_max_left _ _) _))
    (le_trans ?_ (add_le_add_left (le_max_right _ _) _))
  have h1 : (ℓ : ℝ) ^ D ≤ 2 * ((ℓ ^ D / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : ℓ ^ D ≤ 2 * (ℓ ^ D / 2) + 1)
  have h2 : min (L / 2 : ℝ) (y / 2) ^ D ≤ ℓ ^ D + 1 := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · have h3 : min (L / 2 : ℝ) (y / 2) ≤ 1 := by
        rcases le_total L ⌊y⌋₊ with h4 | h4
        · rw [min_eq_left h4] at hℓ
          refine (min_le_left _ _).trans ?_
          rw [← hℓ, h0]; norm_num
        · rw [min_eq_right h4] at hℓ
          have h5 := Nat.lt_floor_add_one y
          rw [← hℓ, h0] at h5
          refine (min_le_right _ _).trans ?_
          push_cast at h5
          linarith
      exact (pow_le_one₀ hr0 h3).trans (le_add_of_nonneg_left (by positivity))
    · refine (pow_le_pow_left₀ hr0 ?_ D).trans (le_add_of_nonneg_right zero_le_one)
      have h3 : (1 : ℝ) ≤ ℓ := by exact_mod_cast h0
      rcases le_total L ⌊y⌋₊ with h4 | h4
      · rw [min_eq_left h4] at hℓ
        refine (min_le_left _ _).trans ?_
        rw [hℓ] at h3 ⊢
        linarith
      · rw [min_eq_right h4] at hℓ
        have h5 := Nat.lt_floor_add_one y
        rw [← hℓ] at h5
        refine (min_le_right _ _).trans ?_
        linarith
  linarith

/-- **The lifetime of the false vacuum.** Let `N ≥ 3`. There is an eigenbasis `b` of the electric
energy of a link of `SU(N)`, such that for every dimension `D ≥ 1` and all `K ≥ 1`, `0 < ε < 1`
there are `x₀ > 0` and `C ≥ 0` with the following property. Let `L ≥ 2` be even, and let `s` be a
two-colouring of the torus `(ℤ/L)^D`. Let the hopping amplitudes `t_e` be real with `|t_e| = θ`,
`0 < θ ≤ x₀ a`, let the coefficients of the plaquettes be real with `|β_p| ≤ K θ`, and let
`j = θ²/(a C_F)`. Let `H` be the Kogut–Susskind Hamiltonian with one species of fermions, the
staggered mass `m` (`LGT.YangMills.staggeredEnergy`) and no truncation, with

`0 < m ≤ x₀ θ`, `m N ≤ j` and `4 m N L^D > j`.

Then there is a gauge-invariant unit vector `Φ` such that

* the staggered density in `Φ` is at most `-(1 - ε)` at every vertex, while it is `1` for the
  filling that the mass prefers;
* the mean of the Casimir operator `E_e²` in `Φ` is at most `ε` on every link;
* for every even operator `A` on a set `Y` of links and vertices, bounded but not necessarily gauge
  invariant, and every time `t ≥ 0`, the mean of `A(t) = e^{i t H} A e^{-i t H}` satisfies

`|⟨A(t)⟩ - ⟨A⟩| ≤ C (|Y| + 1)² j t (1 + v t)^D e^{-5 n} ‖A‖`

with `n = max (j / (4 m N), min (L / 2, j / (12 m))^D / 2)`, a number of vertices, and the
speed `v = LGT.FluxTail.filterSpeed (12 D²) (12 D) (2 N K θ)`, which is a constant times `θ` plus
the number `1`, in the units in which the energies are given.

`x₀` and `C` depend on `N`, `D`, `K` and `ε` only, and not on `L`, `m`, `θ` and `a`. If the last
condition on the mass fails, the volume is so small that operators of the size of the volume, which
connect the two fillings, need not be negligible. -/
theorem exists_falseVacuum_lifetime_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 →
      ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L], Even L →
        ∀ {a θ m j : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          {s : (Fin D → ZMod L) → Bool} (r : (Fin D → ZMod L) ↪ ℕ),
        (∀ e, s ((hypercubicTorus L D).dst e) = !s ((hypercubicTorus L D).src e)) →
        0 < a → 0 < θ → θ ≤ x₀ * a → 0 < m → m ≤ x₀ * θ → (∀ e, star (t e) = t e) →
        (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        j = θ ^ 2 / (a * fundamentalCasimir (Fin N)) → m * N ≤ j → j < 4 * (m * N * L ^ D) →
        ∀ Hint, Hint = ∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i →
        ∀ hHs : IsSelfAdjoint Hint,
        ∃ Φ ∈ physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅, ‖Φ‖ = 1 ∧
          (∀ v, ∑' x, staggeredDensity N s v (x (.inr v)).2.card * ‖Φ x‖ ^ 2 ≤ -(1 - ε)) ∧
          (∀ e, Summable (fun x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) →
              κ × Finset (Fin N) ↦ ev (x (.inl e)).1 * ‖Φ x‖ ^ 2) ∧
            ∑' x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N),
              ev (x (.inl e)).1 * ‖Φ x‖ ^ 2 ≤ ε) ∧
          ∀ {Y : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))}
            {A : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N))
              →L[ℂ] ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
                (κ × Finset (Fin N))},
            A ∈ (evenNet κ (fockSign (Fin D → ZMod L) (Fin N)) ∅ r).region Y → ∀ t' : ℝ, 0 ≤ t' →
            ‖⟪Φ, heisenberg (MatterLattice.latticeEnergy ev (fun _ ↦ a)
                (staggeredEnergy (Fin N) m s)) hHs t' A Φ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤
              C * (Y.card + 1) ^ 2 * (j * t') *
                (1 + filterSpeed (12 * D ^ 2) (12 * D) (2 * N * (K * θ)) * t') ^ D *
                  Real.exp (-(5 * max (j / (4 * (m * N)))
                    (min (L / 2 : ℝ) (j / (12 * m)) ^ D / 2))) * ‖A‖ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, u₀, hb, ⟨f, hUl⟩, hu, hdual, hQ, hmodel⟩ := exists_isQuarkModel_torus hN μ hT
  refine ⟨κ, b, ev, o, hb, ?_⟩
  intro D hD K ε hK hε hε1
  set c := fundamentalCasimir (Fin N) with hcdef
  have hc : 0 < c := fundamentalCasimir_pos
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨w₀, B, hw₀, hB, H⟩ := hb.exists_falseVacuum_of_isQuarkModel_mass hT hc (fun g ↦ g.2.2)
    hUl hu (by nlinarith) hQ (12 * D ^ 2)
  rw [Fintype.card_fin] at H
  -- the constants
  set k := 12 * D with hk
  set d := 12 * D ^ 2 with hd
  set κ₁ : ℝ := 40 + 2 * Real.log ((N + 1 : ℕ) : ℝ) with hκ₁
  have hlog : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hrate : 0 < wallRate N κ₁ - 4 := by rw [wallRate, hκ₁]; linarith
  set W₀ := wallConstant N (4 * N ^ 2) k d c c K κ₁ with hW₀
  set τ₀ := termConstant N (4 * N ^ 2) k d c K κ₁ with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)
  have hW₀0 : 0 < W₀ := by
    rw [hW₀, wallConstant, ← hτ₀]
    positivity
  set R := Real.exp (wallRate N κ₁ * 3) with hR
  have he40 : 1 ≤ Real.exp (40 * 3) := Real.one_le_exp (by norm_num)
  obtain ⟨e₀, x₁, he00, he1, hx10, hconst⟩ := exists_mass_constants (S := 1100 * τ₀ * (2 * d * R))
    hB hw₀ hW₀0 (by positivity) hN0 hc le_rfl (ε := ε / (2 * Real.exp (40 * 3))) (by positivity)
  obtain ⟨G, hG⟩ : ∃ G, G = 117 / c + 1100 * τ₀ * R * (39 / (c * (wallRate N κ₁ - 4)) + c / 4) :=
    ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  set x₀ : ℝ := min x₁ (min (ε / (1100 * (τ₀ + 1))) (min 1 (ε / (G + 1)))) with hx₀
  have hx00 : 0 < x₀ := lt_min hx10 (lt_min (by positivity) (lt_min one_pos (by positivity)))
  refine ⟨x₀, 8 * Real.exp 5 * ((D + 1) * 4 ^ D) * (1 + 4 * d * shellSum D) + 2, hx00, by
    have := shellSum_nonneg D
    positivity, ?_⟩
  intro L _ hLeven a θ m j t β s r hs ha hθ hθa hm0 hmθ ht hteq hβ hβle hj hmj hV Hint hHint hHs
  have hL2 : 2 ≤ L := by
    have := NeZero.pos L
    obtain ⟨l, hl⟩ := hLeven
    omega
  have : Fact (1 < L) := ⟨hL2⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  have : Nonempty κ := ⟨o⟩
  have hcardV : (Fintype.card (Fin D → ZMod L) : ℝ) = (L : ℝ) ^ D := by simp [ZMod.card]
  obtain ⟨hWθ, hj0, hjle, hσα⟩ := hconst ha hθ
    (hθa.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)) hm0
    (hmθ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hθ.le)) hj
  rw [one_mul] at hjle
  have hx0 : 0 < θ / a := div_pos hθ ha
  have hxx : θ / a ≤ min (ε / (1100 * (τ₀ + 1))) (min 1 (ε / (G + 1))) :=
    ((div_le_iff₀ ha).2 hθa).trans (min_le_right _ _)
  have hx1 : θ / a ≤ 1 := hxx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxG : θ / a * (G + 1) ≤ ε := (le_div_iff₀ (by positivity)).1
    (hxx.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hjx : j = (θ / a) ^ 2 / c * a := by rw [hj]; field_simp
  have hτx : 1100 * (τ₀ * (θ / a)) ≤ ε := by
    have h1 : θ / a ≤ ε / (1100 * (τ₀ + 1)) := hxx.trans (min_le_left _ _)
    calc 1100 * (τ₀ * (θ / a)) ≤ 1100 * ((τ₀ + 1) * (ε / (1100 * (τ₀ + 1)))) := by
          gcongr; linarith
      _ = ε := by field_simp
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1100 * (τ₀ * (θ / a)) * (2 * d * R * (m * N)) / j := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = e₀ + σ + 3 * (σ * j / (m * N)) := ⟨_, rfl⟩
  obtain ⟨hα0, hαw, hBα⟩ := hσα σ (by rw [hσ]; ring)
  rw [← hα] at hα0 hαw hBα
  have hBα0 : 0 ≤ B * α := mul_nonneg hB hα0
  have hmN : 0 < m * N := mul_pos hm0 hN0
  -- the model
  have hm := isQuarkModel_splitEnergy (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D)
    hb hc hu hT.sum_mul_self_eq_fundamentalCasimir hc ha (fun p ↦ (hypercubicSquares_nodup p).1)
    (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ links_hypercubicSquares_injective)
  have htr := (hmodel L D a ha).2
  have hne : ∀ e, (hypercubicTorus L D).src e ≠ (hypercubicTorus L D).dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s ((hypercubicTorus L D).src e) <;> simp [h2] at h1
  obtain ⟨Cj, hCj, -, hCp, hCe⟩ := hb.exists_isConjugationOp hT hUl (fun g ↦ g.2.2)
    (hypercubicTorus L D) r (hypercubicSquares L D)
    hβ ht isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
    (η := fun v ↦ if s v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := splitEnergy (fun _ ↦ a) ev u₀) fun f e ↦
      commute_splitEnergy_of_commute hb.casimir_eq (commute_dualLink_casimir _ hT) hdual _ f e
  have hCt : ∀ i, Commute Cj
      (quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) := by
    rintro (p | e)
    · exact hCp p
    · refine hCe e (hne e) ?_
      rw [hs]
      cases s ((hypercubicTorus L D).src e) <;> simp
  -- the number of sites and the size of the remainder
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = min L ⌊j / (6 * m)⌋₊ := ⟨_, rfl⟩
  have hℓL : ℓ ≤ L := hℓ ▸ min_le_left _ _
  have hℓm : 6 * (ℓ * m) ≤ j := by
    have h1 : (ℓ : ℝ) ≤ j / (6 * m) := (Nat.cast_le.2 (hℓ ▸ min_le_right _ _)).trans
      (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = max ⌊j / (4 * (m * N))⌋₊ (ℓ ^ D / 2) := ⟨_, rfl⟩
  have hν2 : Real.exp (-(5 * ν)) ≤ Real.exp 5 *
      Real.exp (-(5 * max (j / (4 * (m * N))) (min (L / 2 : ℝ) (j / (12 * m)) ^ D / 2))) := by
    have h1 := max_le_floor_add_one (N := N) hj0.le hm0 (by omega : D ≠ 0) hℓ
    rw [← hν] at h1
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  set X := Real.exp (-(5 * max (j / (4 * (m * N))) (min (L / 2 : ℝ) (j / (12 * m)) ^ D / 2)))
    with hX
  -- the small regions
  have hJj : (N : ℝ) * θ ^ 2 / (a * c) / Fintype.card (Fin N) = j := by
    rw [hj, Fintype.card_fin]; field_simp
  have hE : IsPatternEnergy (Fin N) o (splitEnergy (fun _ ↦ a) ev u₀)
      (N * θ ^ 2 / (a * c)) (a * c / 4) (a * c / 4) :=
    ⟨hm.vacuum, hm.le_electric, by positivity, hJj.trans_le hjle,
      hJj.trans_le hjle⟩
  have hLD : (1 : ℝ) ≤ (L : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hdeg : ∀ v : Fin D → ZMod L, (Finset.univ.filter fun e ↦
      (.inr v : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) ∈
        hopSites (hypercubicTorus L D) e).card ≤ d := fun v ↦ by
    refine le_trans ?_ (card_filter_quarkSites_torus_le (.inr v))
    rw [← Finset.card_map (Function.Embedding.inr : _ ↪ _ ⊕ ((Fin D → ZMod L) × Fin D))]
    refine Finset.card_le_card fun i hi ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hi
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact Finset.mem_biUnion.2 ⟨e, by simp [quarkLinks], (Finset.mem_filter.1 he).2⟩
  have hSm := hE.isSmallClass_torus hs hm0 (by rwa [hJj, Fintype.card_fin]) hℓL
    (by rwa [hJj]) hdeg
  have hνS : ∀ X : Finset (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)), X.card < ν →
      IsSmallRegion (Fin N) (N * θ ^ 2 / (a * c)) m ℓ D X := fun X hX ↦ by
    rw [hν, lt_max_iff] at hX
    refine hX.imp (fun h ↦ ?_) fun h ↦ ?_
    · have h1 : (X.card : ℝ) ≤ j / (4 * (m * N)) :=
        (Nat.cast_le.2 h.le).trans (Nat.floor_le (by positivity))
      rw [le_div_iff₀ (by positivity)] at h1
      rw [IsSmallSupport, hJj, Fintype.card_fin]
      linarith
    · have h1 := card_supportVertices_le X
      omega
  obtain ⟨Φ, D', W, E₀, hΦF, hΦ1, hDs, hW, heig, hcomm, hfill, helec⟩ := H (w := e₀) (η := j * X)
    (ν := ν) (k := k) r hm (fun _ _ ↦ rfl) htr hs (MatterSites.hypercubicTorus_connected hL2)
    (fun p ↦ (hypercubicSquares_nodup p).2) hCj hCt ha hθ hteq hβle hK card_quarkSites_torus_le
    card_filter_quarkSites_torus_le rfl hWθ he1 rfl hj hjle hm0 hσ hα hαw hmj hLD
    (by positivity) (by field_simp) hSm
    (fun X hX ↦ hX.exists_notMem hm0 hℓL (by rwa [hJj, Fintype.card_fin]))
    hνS (by positivity) _ _ rfl rfl
  have hsizes := fun S ↦ observable_sizes (S := S) hε hε1 he40 hBα0 hBα hmN.le hmj hj0 rfl
    (Real.exp_pos _).le hrate hc ha hx0 hx1 hτ₀0 rfl (by linarith) hjx hG hxG
  refine ⟨Φ, hΦF, hΦ1, fun v ↦ ?_, fun e ↦ ⟨(helec e).1, (hsizes _).2 (helec e).2⟩,
    fun {Y A} hA t' ht' ↦ ?_⟩
  · -- the density
    have h1 := (hfill v).trans (hsizes 0).1
    have h2 : ∑' x, defect (fun v ↦ !s v) v x * ‖Φ x‖ ^ 2 ≤ ε / 2 * Fintype.card (Fin N) := by
      have hNF : (0 : ℝ) < Fintype.card (Fin N) := by exact_mod_cast Fintype.card_pos
      rw [← div_le_iff₀ hNF]
      refine le_trans (le_of_eq ?_) h1
      rw [div_eq_inv_mul, ← tsum_mul_left]
      exact tsum_congr fun x ↦ by rw [Fintype.card_fin]; ring
    have h3 := le_tsum_staggeredDensity hΦ1 h2
    simp only [staggeredDensity_not, neg_mul, tsum_neg, Fintype.card_fin] at h3
    linarith
  · -- the dynamics
    rw [← hHint] at heig
    have hτ0 : 0 ≤ τ₀ * (θ / a) := by positivity
    have hBα1 : B * α ≤ 1 := by
      have h1 : ε / (2 * Real.exp (40 * 3)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    set ζ := B * α * j * Real.exp (-(5 * ν)) with hζ
    have hζ0 : 0 ≤ ζ := by positivity
    have hr0 : 0 ≤ B * α + 1100 * (τ₀ * (θ / a)) * (1 + B * α) := by positivity
    have hζ1 : ζ ≤ j * (Real.exp 5 * X) := by
      rw [hζ]
      calc B * α * j * Real.exp (-(5 * ν)) ≤ 1 * j * (Real.exp 5 * X) := by gcongr
        _ = _ := by ring
    have hr3 : B * α + 1100 * (τ₀ * (θ / a)) * (1 + B * α) ≤ 3 := by nlinarith
    exact norm_inner_heisenberg_torus_le_exp hUl (by positivity) hβle
      (fun e ↦ (hteq e).trans_le (le_mul_of_one_le_left hθ.le hK)) hHint hHs hΦ1 hDs hj0.le
      hr0 hr3 hζ0 hζ1 (Real.exp_pos _).le (Real.exp_pos _).le hW heig
      (fun Z B' hB' ↦ hcomm Z B' hB') hA ht'

end YangMills

end LGT

end
