/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.SymmetryProtection

/-!
# The protection of the symmetries at the sites by finite groups

Let a finite group `H`, which need not be commutative, act at every site of a finite set `V` by
unitaries of a C*-algebra, `ρ(g)` for `g : V → H`, and let `H = Σ_i D_i + Σ_j T_j` with invariant
terms `D_i` of any size and local terms `T_j` that need not be invariant. In a digital simulation,
apply after every step a transformation by group elements that depend only on the colour of the
site, where the sites of one term have different colours. There is a sequence of such
transformations, with the period `L = |H|^{#colours}`, that protects the symmetry at every site
(`ManyBody.exists_protecting_schedule`): for an observable `O` built from the transformations at the
site `v`, such as the projection onto the states that are invariant at `v`, `‖W* O W - O‖ ≤ 2 ‖O‖ τ
((L + 2 γ) Σ_{j ∈ t₀} ‖T_j‖ + T γ (L + 3 γ) Σ_{j ∈ t₀} (Σ_i ‖[D_i, T_j]‖ + 6 Σ_{i ~ j} ‖T_i‖
‖T_j‖))`, `T = N τ`, where `t₀` contains the terms at `v` that do not commute with `O`, and `i ~ j`
if the supports of `T_i` and `T_j` meet. Neither the number of sites nor the norms of the `D_i`
enter.

For a commutative group, and for integer charges, powers of one rotation are enough
(`ManyBody.norm_conjIsometry_rotated_productFormula_sub_le` with `ManyBody.exists_angles`). For a
group that is not commutative the powers of one transformation generate a commutative group, and the
average over it need not be invariant.

*Proof.* The average of `T_j` over the period is that over all functions from the colours to `H`.
It is invariant under the transformations at each site of `T_j`, since the site is the only one of
its colour among those of `T_j`.

This file mentions no gauge theory and belongs in QICLean.

*Source.* Products of random or chosen gauge transformations between the steps are used by Tran, Su,
Carney and Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 247–315 and 722–852. The statement is
not in the source.
-/

open Finset NormedSpace ProductFormula

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-- A transformed local element commutes with the local transformations that are trivial on its
set of sites. -/
theorem commute_conjIsometry_of_eq_one {V H : Type*} [Group H] (ρ : (V → H) →* unitary A) {X : A}
    {Z : Finset V} (hX : ∀ g : V → H, (∀ u ∈ Z, g u = 1) → Commute (ρ g : A) X) {k : V → H}
    (hk : ∀ u ∈ Z, k u = 1) (g : V → H) : Commute (ρ k : A) (conjIsometry (ρ g) X) := by
  have h1 : (ρ k : A) = conjIsometry (ρ g) (ρ (g * k * g⁻¹) : A) := by
    rw [conjIsometry_apply, map_mul, map_mul, map_inv]
    simp only [Submonoid.coe_mul, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rw [mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, mul_one]
  rw [h1]
  exact (hX _ fun u hu ↦ by simp [hk u hu]).conjIsometry _

/-- Two commuting elements, localized in disjoint sets of sites and transformed by different
elements of the local group, commute. -/
theorem commute_conjIsometry_of_disjoint {V H : Type*} [Group H]
    (ρ : (V → H) →* unitary A) {X Y : A} {Z Z' : Finset V}
    (hX : ∀ g : V → H, (∀ u ∈ Z, g u = 1) → Commute (ρ g : A) X)
    (hY : ∀ g : V → H, (∀ u ∈ Z', g u = 1) → Commute (ρ g : A) Y) (hZ : Disjoint Z Z')
    (h : Commute X Y) (g g' : V → H) :
    Commute (conjIsometry (ρ g) X) (conjIsometry (ρ g') Y) := by
  classical
  -- one transformation that is `g` on the one set and `g'` on the other
  let k : V → H := fun u ↦ if u ∈ Z then g u else g' u
  have key : ∀ {X : A} {Z : Finset V} {g : V → H},
      (∀ g : V → H, (∀ u ∈ Z, g u = 1) → Commute (ρ g : A) X) → (∀ u ∈ Z, k u = g u) →
      conjIsometry (ρ g) X = conjIsometry (ρ k) X := fun {X Z g} hX hk ↦ by
    have h1 : g = g * k⁻¹ * k := by rw [inv_mul_cancel_right]
    rw [h1, map_mul, conjIsometry_mul_apply,
      conjIsometry_apply_of_commute (hX (g * k⁻¹) fun u hu ↦ by simp [hk u hu])]
  rw [key hX fun u hu ↦ ite_eq_left hu,
    key hY fun u hu ↦ ite_eq_right (Finset.disjoint_right.1 hZ hu)]
  exact h.conjIsometry _

/-- The average of a local element over the transformations that depend on the colour only is
invariant under them. -/
theorem commute_sum_conjIsometry_comp {V H κ : Type*} [Fintype H] [Group H] [Fintype κ]
    [DecidableEq κ] (ρ : (V → H) →* unitary A) (c : V → κ) (X : A) (k : κ → H) :
    Commute (ρ (fun u ↦ k (c u)) : A) (∑ g : κ → H, conjIsometry (ρ fun u ↦ g (c u)) X) := by
  refine commute_of_conjIsometry_eq ?_
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulRight k) fun g ↦ conjIsometry (ρ fun u ↦ g (c u)) X]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [← conjIsometry_mul_apply, ← map_mul]
  rfl

/-- **The protection of the symmetries at the sites.** Let a finite group `H` act at every site of
`V` by unitaries `ρ(g)`, `g : V → H`, of a C*-algebra, and let `c` colour the sites with finitely
many colours. There is a sequence `g_n` of transformations that depend on the colour only, with
`g_0 = 1` and the period `L = |H|^{#colours}`, with the following property.

Let the `D_i` be invariant, let `T_j` be localized in the set `Z_j` of sites, in the sense that it
commutes with the transformations that are trivial on `Z_j`, let the sites of `Z_j` have different
colours, and let `T_i` and `T_j` commute if `Z_i` and `Z_j` are disjoint. Let `O` be invariant and
commute with everything that is invariant under the transformations at the site `v`, and let the
`T_j` that do not commute with `O` be among those with `j ∈ t₀`, `v ∈ Z_j`. Let `𝒮` be the step, of
length `τ`, of a product formula over any grouping of the terms, with the weights
`Σ_{k_i = k} a_i = 1` and `Σ_{k_i = k} |a_i| ≤ γ`. With `R_n = ρ(g_{n+1}) ρ(g_n)⁻¹`,
`W = R_{N-1} 𝒮 ⋯ R_0 𝒮` and `T = N τ`,
`‖W* O W - O‖ ≤ 2 ‖O‖ τ ((L + 2 γ) Σ_{j ∈ t₀} ‖T_j‖
  + T γ (L + 3 γ) Σ_{j ∈ t₀} (Σ_i ‖[D_i, T_j]‖ + 6 Σ_{i : Z_i ∩ Z_j ≠ ∅} ‖T_i‖ ‖T_j‖))`.
The averages of the `T_j` over the group need not vanish. -/
theorem exists_protecting_schedule {V H χ : Type*} [Fintype H] [Group H] [Fintype χ]
    [DecidableEq V] (ρ : (V → H) →* unitary A) (c : V → χ) :
    ∃ g : ℕ → V → H, g 0 = 1 ∧ (∀ n, g (n + Fintype.card H ^ Fintype.card χ) = g n) ∧
      (∀ n u v, c u = c v → g n u = g n v) ∧
      ∀ {δ ι κ : Type*} [Fintype δ] [Fintype ι] [DecidableEq κ] {D : δ → A} {T : ι → A}
        {Z : ι → Finset V} {v : V} {O : A}, (∀ g i, Commute (ρ g : A) (D i)) →
        (∀ j, ∀ g : V → H, (∀ u ∈ Z j, g u = 1) → Commute (ρ g : A) (T j)) →
        (∀ j, Set.InjOn c (Z j)) → (∀ i j, Disjoint (Z i) (Z j) → Commute (T i) (T j)) →
        (∀ g, Commute (ρ g : A) O) →
        (∀ X : A, (∀ h, Commute (ρ (Pi.mulSingle v h) : A) X) → Commute X O) →
        ∀ {t₀ : Finset ι}, (∀ j ∈ t₀, v ∈ Z j) → (∀ j ∉ t₀, Commute (T j) O) →
        ∀ (gD : δ → κ) (gT : ι → κ),
        (∀ k, IsSelfAdjoint (∑ i with gD i = k, D i + ∑ j with gT j = k, T j)) →
        ∀ {l : List (ℝ × κ)}, (∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) →
        ∀ {γ : ℝ}, 0 ≤ γ → (∀ k, weight l k ≤ γ) → ∀ {τ : ℝ}, 0 ≤ τ → ∀ {S : unitary A},
        (S : A) = productFormula (fun k ↦ (-Complex.I) •
          (∑ d with gD d = k, D d + ∑ j with gT j = k, T j)) l τ → ∀ N : ℕ,
        ‖conjIsometry (stepProd (fun n ↦ ρ (g (n + 1) * (g n)⁻¹) * S) N) O - O‖ ≤
          2 * ‖O‖ * τ * (((Fintype.card H ^ Fintype.card χ : ℕ) + 2 * γ) * ∑ j ∈ t₀, ‖T j‖ +
            N * τ * (γ * ((Fintype.card H ^ Fintype.card χ : ℕ) + 3 * γ) *
              ∑ j ∈ t₀, (∑ i, ‖⁅D i, T j⁆‖ +
                6 * ∑ i with ¬Disjoint (Z i) (Z j), ‖T i‖ * ‖T j‖))) := by
  classical
  obtain ⟨x, hx0, hxper, hxsum⟩ := exists_periodic_enumeration (χ → H) 1
  have hcard : Fintype.card (χ → H) = Fintype.card H ^ Fintype.card χ := by simp
  rw [hcard] at hxper hxsum
  refine ⟨fun n u ↦ x n (c u), by simp [hx0]; rfl, fun n ↦ by simp only [hxper],
    fun n u v huv ↦ by simp only [huv], ?_⟩
  intro δ ι κ _ _ _ D T Z v O hD hT hZ hTT hO hOv t₀ ht₀v ht₀ gD gT hH l hl γ hγ0 hγ τ hτ S hS N
  set g : ℕ → V → H := fun n u ↦ x n (c u) with hg
  have hprod : ∀ n, stepProd (fun n ↦ ρ (g (n + 1) * (g n)⁻¹)) n = ρ (g n) := fun n ↦ by
    induction n with
    | zero =>
      have h1 : g 0 = 1 := by funext u; simp [hg, hx0]
      rw [h1, map_one, stepProd_zero]
    | succ n ih => rw [stepProd_succ, ih, ← map_mul, inv_mul_cancel_right]
  have hav : ∀ j, ∑ n ∈ range (Fintype.card H ^ Fintype.card χ), conjIsometry (ρ (g n)) (T j) =
      ∑ g : χ → H, conjIsometry (ρ fun u ↦ g (c u)) (T j) := fun j ↦
    hxsum fun g ↦ conjIsometry (ρ fun u ↦ g (c u)) (T j)
  -- an element that is localized away from `v` commutes with the observable
  have hvO : ∀ i, v ∉ Z i → Commute (T i) O := fun i hi ↦ hOv (T i) fun h ↦ by
    refine hT i _ fun u hu ↦ ?_
    exact Pi.mulSingle_eq_of_ne (M := fun _ ↦ H) (ne_of_mem_of_not_mem hu hi) h
  refine norm_conjIsometry_protected_productFormula_sub_le (fun i ↦ hOv _ fun h ↦ hD _ i)
    (fun n ↦ ρ (g (n + 1) * (g n)⁻¹)) (fun n i ↦ hD _ i) (fun n ↦ hO _) gD gT hH
    (L := Fintype.card H ^ Fintype.card χ) (pow_pos Fintype.card_pos _)
    (fun j n ↦ by rw [hprod, hprod]; simp only [hg, hxper]) (fun j n ↦ ?_) (fun j ↦ ?_) ht₀
    (Nb := fun j ↦ {i | ¬Disjoint (Z i) (Z j)}) (fun j hj i hi ↦ ?_) hl hγ0 hγ hτ hS N
  · simp only [hprod]
    rw [hav]
    exact commute_sum_conjIsometry_comp ρ c (T j) (x (n + 1) * (x n)⁻¹)
  · simp only [hprod]
    rw [hav]
    refine hOv _ fun h ↦ ?_
    -- the transformation at `v` acts like that of all sites of the colour of `v`
    set X := ∑ g : χ → H, conjIsometry (ρ fun u ↦ g (c u)) (T j) with hX
    have h1 := commute_sum_conjIsometry_comp ρ c (T j) (Pi.mulSingle (c v) h)
    set k : V → H := (Pi.mulSingle v h) * (fun u ↦ (Pi.mulSingle (c v) h : χ → H) (c u))⁻¹ with hk
    by_cases hv : v ∈ Z j
    · have h2 : (Pi.mulSingle v h : V → H) = k * fun u ↦ (Pi.mulSingle (c v) h : χ → H) (c u) := by
        rw [hk, inv_mul_cancel_right]
      have h3 : ∀ u ∈ Z j, k u = 1 := fun u hu ↦ by
        by_cases huv : u = v
        · subst huv; simp [hk]
        · have h4 : c u ≠ c v := fun h4 ↦ huv (hZ j hu hv h4)
          simp [hk, huv, h4]
      have h4 : Commute (ρ k : A) X := Commute.sum_right _ _ _ fun g _ ↦
        commute_conjIsometry_of_eq_one ρ (hT j) h3 _
      rw [h2, map_mul]
      exact h4.mul_left h1
    · exact Commute.sum_right _ _ _ fun g _ ↦ commute_conjIsometry_of_eq_one ρ (hT j)
        (fun u hu ↦ Pi.mulSingle_eq_of_ne (M := fun _ ↦ H) (ne_of_mem_of_not_mem hu hv) h) _
  · have hi : Disjoint (Z i) (Z j) := by simpa using hi
    refine ⟨hvO i fun hv ↦ Finset.disjoint_left.1 hi hv (ht₀v j hj), fun n n' ↦ ?_⟩
    rw [hprod, hprod]
    exact commute_conjIsometry_of_disjoint ρ (hT i) (hT j) hi (hTT i j hi) _ _

end ManyBody
