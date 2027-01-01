/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Models.ScalarMatter.ThermalState

/-!
# The area law for thermal states of `U(1)` and `ℤ_N` gauge theories with compact scalar matter

The Hamiltonian of `LGTLean.Models.ScalarMatter.ThermalState` on the open hypercubic lattice
`{0,…,L-1}^d`, cut by the hyperplanes orthogonal to the first direction. The mutual information of
the two sides measures all correlations between them, classical and quantum.

* `LGT.ThermalAreaLaw.exists_forall_sum_regionMutualInformation_le`: for `U(1)`, at every coupling
  `g ≠ 0`, every temperature, any masses `m_f > 0` and any hopping amplitudes, the mean over the
  `L - 1` hyperplanes of the mutual information is at most `C L^{d-1}`. The constant depends on
  neither `L` nor the cutoff of the fluxes and charges.
* `LGT.ThermalAreaLaw.sum_regionMutualInformation_le`: the explicit constant, for any on-site
  energies `φ(l) ≥ Δ |l|`.
* `LGT.ThermalAreaLaw.regionMutualInformation_halfSpace_le`: for a finite gauge group `G`, the bound
  `L^{d-1} (log |G| + 4 β (c (d - 1) + ∑_f |t_f|))` for every hyperplane.

With no flavours of matter these are statements about pure gauge theories. In both cases the bounds
grow with `β`, so they say nothing about ground states. For regions of any shape see
`LGT.ScalarMatter.regionMutualInformation_le_log_card` and
`LGT.Thermal.regionMutualInformation_register_le`.

The area law for spin systems is that of Wolf, Verstraete, Hastings and Cirac, arXiv:0704.3906; the
Hamiltonian is that of arXiv:1503.02312, `eq:abKS`, with compact scalars in place of the fermions.
The statements for gauge theories are the library's own.
-/

open Matrix ManyBody

noncomputable section

namespace LGT

open FluxTail Thermal ScalarMatter

namespace ThermalAreaLaw

variable {L d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]

/-- The first coordinate of a link or of a matter site; for a link, of the vertex where it
starts. -/
def height : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F → ℕ
  | .inl e => e.1.1 0
  | .inr x => x.1 0

/-- **The half of the lattice on one side of a hyperplane**: the links that start in the first
`j + 1` layers, and the matter there. -/
def halfSpace (j : ℕ) : Finset (HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F) :=
  Finset.univ.filter fun s ↦ height s ≤ j

omit [DecidableEq F] in
theorem mem_halfSpace {j : ℕ} {s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F} :
    s ∈ halfSpace j ↔ height s ≤ j := by
  rw [halfSpace, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ s)

theorem step_zero_le (x : Fin (d + 1) → Fin L) (μ : Fin (d + 1)) (h : (x μ : ℕ) + 1 < L) :
    (x 0 : ℕ) ≤ hypercubicOpenStep x μ h 0 ∧ (hypercubicOpenStep x μ h 0 : ℕ) ≤ x 0 + 1 := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [hypercubicOpenStep_self]
    omega
  · rw [hypercubicOpenStep_of_ne x h (Ne.symm hμ)]
    omega

omit [Fintype F] [DecidableEq F] in
/-- The sites of the star of a vertex `u` start in the layer of `u` or in the one before. -/
theorem height_of_incidence_ne_zero {u : Fin (d + 1) → Fin L}
    {s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F}
    (h : incidence (hypercubicOpen L (d + 1)) u s ≠ 0) :
    height s ≤ u 0 ∧ (u 0 : ℕ) ≤ height s + 1 := by
  rcases s with e | x
  · rw [incidence] at h
    by_cases h1 : (hypercubicOpen L (d + 1)).src e = u
    · subst h1
      exact ⟨le_rfl, Nat.le_succ _⟩
    · by_cases h2 : (hypercubicOpen L (d + 1)).dst e = u
      · subst h2
        exact step_zero_le _ _ _
      · simp [h1, h2] at h
  · rw [incidence] at h
    by_cases h1 : x.1 = u
    · subst h1
      exact ⟨le_rfl, Nat.le_succ _⟩
    · simp [h1] at h

section Boundary

variable {G : Type*} [CommRing G] [DecidableEq G] {R : Finset G} {q : (Fin (d + 1) → Fin L) → G}

omit [DecidableEq G] in
/-- **The boundary of a half space** consists of the vertices of one layer. -/
theorem eq_of_mem_boundary {j : ℕ} {u : Fin (d + 1) → Fin L}
    (h : u ∈ (gaussLaw (hypercubicOpen L (d + 1)) R F q).boundary (halfSpace j)) :
    (u 0 : ℕ) = j + 1 := by
  obtain ⟨⟨s, hs, hsj⟩, s', hs', hsj'⟩ := mem_crossingTerms.1 h
  have h1 := height_of_incidence_ne_zero (Finset.mem_filter.1 hs).2
  have h2 := height_of_incidence_ne_zero (Finset.mem_filter.1 hs').2
  rw [mem_halfSpace] at hsj hsj'
  omega

omit [DecidableEq G] in
theorem card_boundary_le (j : ℕ) :
    ((gaussLaw (hypercubicOpen L (d + 1)) R F q).boundary (halfSpace j)).card ≤ L ^ d := by
  calc _ ≤ (Finset.univ : Finset (Fin d → Fin L)).card := by
        refine Finset.card_le_card_of_injOn (fun u ↦ Fin.tail u) (fun _ _ ↦ Finset.mem_univ _)
          fun u hu u' hu' h ↦ ?_
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail u']
        exact congrArg₂ _ (Fin.ext ((eq_of_mem_boundary hu).trans (eq_of_mem_boundary hu').symm)) h
    _ = L ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Boundary

variable {R : Finset ℤ} {q : (Fin (d + 1) → Fin L) → ℤ}

/-- **Every link contributes to the flux through one hyperplane at most, and the matter to
none.** -/
theorem sum_incidence_le_one (s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F) :
    ∑ j : Fin (L - 1), ∑ u ∈ (gaussLaw (hypercubicOpen L (d + 1)) R F q).boundary (halfSpace j),
      (if s ∈ halfSpace (j : ℕ) then
        |((incidence (hypercubicOpen L (d + 1)) u s : ℤ) : ℝ)| else 0) ≤ 1 := by
  let v : Fin (d + 1) → Fin L := Sum.elim (hypercubicOpen L (d + 1)).dst (fun x ↦ x.1) s
  have h (j : Fin (L - 1)) (u : Fin (d + 1) → Fin L)
      (hu : u ∈ (gaussLaw (hypercubicOpen L (d + 1)) R F q).boundary (halfSpace j)) :
      (if s ∈ halfSpace (j : ℕ) then
        |((incidence (hypercubicOpen L (d + 1)) u s : ℤ) : ℝ)| else 0) ≤
      if (j : ℕ) = height s ∧ u = v then 1 else 0 := by
    by_cases hs : s ∈ halfSpace (j : ℕ)
    swap
    · rw [ite_eq_right hs]
      split_ifs <;> norm_num
    rw [ite_eq_left hs]
    by_cases h0 : incidence (hypercubicOpen L (d + 1)) u s = 0
    · rw [h0, Int.cast_zero, abs_zero]
      split_ifs <;> norm_num
    have h1 := height_of_incidence_ne_zero h0
    have h2 := eq_of_mem_boundary hu
    rw [mem_halfSpace] at hs
    have h3 : (j : ℕ) = height s := by omega
    rcases s with e | x
    · have h4 : (hypercubicOpen L (d + 1)).src e ≠ u := fun h4 ↦ by
        have : height (.inl e : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F) =
          u 0 := by rw [← h4]; rfl
        omega
      by_cases h5 : (hypercubicOpen L (d + 1)).dst e = u
      · rw [ite_eq_left ⟨h3, h5.symm⟩]
        have h6 : incidence (F := F) (hypercubicOpen L (d + 1)) u (.inl e) = -1 := by
          rw [incidence, ite_eq_right h4, ite_eq_left h5, zero_sub]
        rw [h6]
        norm_num
      · simp [incidence, h4, h5] at h0
    · by_cases h5 : x.1 = u
      · have : height (.inr x : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F) =
          u 0 := by rw [← h5]; rfl
        omega
      · simp [incidence, h5] at h0
  calc _ ≤ ∑ j : Fin (L - 1), ∑ u, if (j : ℕ) = height s ∧ u = v then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ (Finset.sum_le_sum (h j)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ ?_)
        split_ifs <;> norm_num
    _ = ∑ j : Fin (L - 1), if (j : ℕ) = height s then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : (j : ℕ) = height s <;> simp [hj]
    _ ≤ 1 := by
        rw [Finset.sum_boole]
        have h : (Finset.univ.filter fun j : Fin (L - 1) ↦ (j : ℕ) = height s).card ≤ 1 :=
          Finset.card_le_one.2 fun j hj j' hj' ↦
            Fin.ext ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hj').2.symm)
        exact_mod_cast h

omit [Fintype F] in
/-- A plaquette operator changes the fluxes of its four links only. -/
theorem eq_link_of_shift_ne_zero {p : HypercubicOpenSquare L (d + 1)}
    {s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F}
    (h : shift (G := ℤ) (hypercubicOpen L (d + 1)) hypercubicOpenSquare (.inl p) s ≠ 0) :
    s = .inl p.1.link₁ ∨ s = .inl p.1.link₂ ∨ s = .inl p.1.link₃ ∨ s = .inl p.1.link₄ := by
  rcases s with e | x
  · simp only [shift, hypercubicOpenSquare, Int.cast_id, ne_eq] at h
    rw [flow_hypercubicOpenPlaquette] at h
    by_contra h'
    push Not at h'
    obtain ⟨h1, h2, h3, h4⟩ := h'
    rw [Ne, Sum.inl.injEq] at h1 h2 h3 h4
    simp [h1, h2, h3, h4] at h
  · exact absurd rfl h

omit [Fintype F] in
/-- A hopping term changes the flux of its link and the charges at the two ends. -/
theorem eq_of_shift_ne_zero {k : HypercubicOpenLink L (d + 1) × F}
    {s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F}
    (h : shift (G := ℤ) (hypercubicOpen L (d + 1)) hypercubicOpenSquare (.inr k) s ≠ 0) :
    s = .inl k.1 ∨ s = .inr (k.1.1.1, k.2) ∨
      s = .inr ((hypercubicOpen L (d + 1)).dst k.1, k.2) := by
  rcases s with e | x
  · refine .inl (congrArg _ (by_contra fun h1 ↦ h ?_))
    simp [shift, h1]
  · refine .inr ?_
    by_contra h'
    push Not at h'
    refine h ?_
    simp only [shift]
    by_cases h1 : x.2 = k.2
    · have h2 : (hypercubicOpen L (d + 1)).src k.1 ≠ x.1 := fun h2 ↦
        h'.1 (congrArg _ (Prod.ext h2.symm h1))
      have h3 : (hypercubicOpen L (d + 1)).dst k.1 ≠ x.1 := fun h3 ↦
        h'.2 (congrArg _ (Prod.ext h3.symm h1))
      simp [h2, h3]
    · simp [h1]

/-- The links and matter sites of a term of the Hamiltonian start in two consecutive layers. -/
theorem exists_height (k : HypercubicOpenSquare L (d + 1) ⊕ HypercubicOpenLink L (d + 1) × F) :
    ∃ b, ∀ s ∈ support ℤ (hypercubicOpen L (d + 1)) hypercubicOpenSquare k,
      b ≤ height s ∧ height s ≤ b + 1 := by
  rcases k with p | k
  · refine ⟨p.1.1.1 0, fun s hs ↦ ?_⟩
    rcases eq_link_of_shift_ne_zero (Finset.mem_filter.1 hs).2 with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · exact step_zero_le _ _ _
    · exact step_zero_le _ _ _
    · exact ⟨le_rfl, Nat.le_succ _⟩
  · refine ⟨k.1.1.1 0, fun s hs ↦ ?_⟩
    rcases eq_of_shift_ne_zero (Finset.mem_filter.1 hs).2 with rfl | rfl | rfl
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · exact ⟨le_rfl, Nat.le_succ _⟩
    · exact step_zero_le _ _ _

/-- **Every term of the Hamiltonian crosses one hyperplane at most.** -/
theorem eq_of_mem_crossingTerms
    {k : HypercubicOpenSquare L (d + 1) ⊕ HypercubicOpenLink L (d + 1) × F} {j j' : Fin (L - 1)}
    (h : k ∈ crossingTerms (support ℤ (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
      (halfSpace j))
    (h' : k ∈ crossingTerms (support ℤ (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
      (halfSpace j')) : j = j' := by
  obtain ⟨b, hb⟩ := exists_height k
  have key (j : Fin (L - 1)) (h : k ∈ crossingTerms
      (support ℤ (hypercubicOpen L (d + 1)) hypercubicOpenSquare) (halfSpace j)) : (j : ℕ) = b := by
    obtain ⟨⟨s, hs, hsj⟩, s', hs', hsj'⟩ := mem_crossingTerms.1 h
    have h1 := hb s hs
    have h2 := hb s' hs'
    rw [mem_halfSpace] at hsj hsj'
    omega
  exact Fin.ext ((key j h).trans (key j' h').symm)

/-! ### Numbers of terms -/

section Count

theorem card_square_le (hL : 2 ≤ L) :
    (Fintype.card (HypercubicOpenSquare L (d + 1)) : ℝ) ≤
      (d + 1) * d / 2 * ((L - 1) * (L : ℝ) ^ d) := by
  have h1 : (0 : ℝ) < L := by positivity
  have h2 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  rw [card_hypercubicOpenSquare (by omega)]
  have h3 : (1 - 1 / (L : ℝ)) ^ 2 * (L : ℝ) ^ (d + 1) =
      (1 - 1 / (L : ℝ)) * ((L - 1) * (L : ℝ) ^ d) := by
    field_simp
    ring
  rw [mul_assoc, h3]
  push_cast
  rw [add_sub_cancel_right]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_of_le_one_left (mul_nonneg (by linarith) (by positivity)) ?_
  linarith [one_div_pos.2 h1]

theorem card_link_eq (hL : 2 ≤ L) :
    (Fintype.card (HypercubicOpenLink L (d + 1)) : ℝ) = (d + 1) * ((L - 1) * (L : ℝ) ^ d) := by
  rw [card_hypercubicOpenLink, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  rfl

end Count

/-! ### The area law -/

/-- The sum of the coefficients of the terms per boundary vertex, `c d (d - 1)/2 + d ∑_f |t_f|` in
`d` dimensions. -/
def couplingDensity (d : ℕ) (c : ℝ) (t : F → ℂ) : ℝ := c * ((d + 1) * d / 2) + (d + 1) * ∑ f, ‖t f‖

/-- A bound of the mean absolute flux through a link on a hyperplane, averaged over the
hyperplanes: `(8 B + (2/β) (d + 2 F) log (1 + 4/(β Δ))) / Δ` in `d` dimensions, with the sum `B` of
the coefficients per boundary vertex. -/
def fluxDensity (d : ℕ) (c : ℝ) (t : F → ℂ) (Δ β : ℝ) : ℝ :=
  (8 * couplingDensity d c t +
    2 / β * ((d + 1 + 2 * Fintype.card F) * Real.log (1 + 4 / (β * Δ)))) / Δ

variable {φ : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F → ℤ → ℝ} {c Δ β : ℝ}
  {t : F → ℂ}

/-- **The area law for thermal states of `U(1)` gauge theory with compact scalar matter, uniformly
in the volume and in the cutoff.** -/
theorem sum_regionMutualInformation_le (hL : 2 ≤ L) (hR : (0 : ℤ) ∈ R) (hc : 0 ≤ c) (hΔ : 0 < Δ)
    (hβ : 0 < β) (hφ0 : ∀ s, φ s 0 = 0) (hφ : ∀ s (z : ℤ), Δ * |(z : ℝ)| ≤ φ s z) :
    ∑ j : Fin (L - 1), regionMutualInformation
        (thermalState (hypercubicOpen L (d + 1)) hypercubicOpenSquare R φ c t 0 β) (halfSpace j) ≤
      (L - 1) * (L : ℝ) ^ d * (1 + Real.log (3 + 2 * fluxDensity d c t Δ β) +
        4 * β * couplingDensity d c t) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set n : ℝ := (L - 1) * (L : ℝ) ^ d
  have hn : 0 < n := mul_pos (by linarith) (by positivity)
  have hlog : 0 ≤ Real.log (1 + 4 / (β * Δ)) := Real.log_nonneg (by
    have : 0 ≤ 4 / (β * Δ) := by positivity
    linarith)
  -- the sum of the coefficients
  have hC : ∑ k : HypercubicOpenSquare L (d + 1) ⊕ HypercubicOpenLink L (d + 1) × F,
      ‖coefficient c t k‖ ≤ n * couplingDensity d c t := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [coefficient, Sum.elim_inl, Sum.elim_inr, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_link_eq hL, couplingDensity, mul_add]
    refine add_le_add ?_ (le_of_eq ?_)
    · calc _ ≤ (d + 1) * d / 2 * n * c := mul_le_mul_of_nonneg_right (card_square_le hL) hc
        _ = _ := by ring
    · ring
  -- the number of the variables
  have hE : (Fintype.card (HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F) : ℝ) ≤
      n * (d + 1 + 2 * Fintype.card F) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, card_link_eq hL]
    have h1 : (L : ℝ) ^ (d + 1) ≤ 2 * n := by
      have : 2 * n - (L : ℝ) ^ (d + 1) = (L - 2) * (L : ℝ) ^ d := by
        simp only [n]
        ring
      have h2 : 0 ≤ ((L : ℝ) - 2) * (L : ℝ) ^ d := mul_nonneg (by linarith) (by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
    linarith
  have hB : 0 ≤ couplingDensity d c t := by
    rw [couplingDensity]
    positivity
  have h0 : ∑ j : Fin (L - 1),
      (((gaussLaw (hypercubicOpen L (d + 1)) R F 0).boundary (halfSpace (j : ℕ))).card : ℝ) ≤
        n := by
    have h (j : Fin (L - 1)) : (((gaussLaw (hypercubicOpen L (d + 1)) R F 0).boundary
        (halfSpace (j : ℕ))).card : ℝ) ≤ ((L ^ d : ℕ) : ℝ) := Nat.cast_le.2 (card_boundary_le _)
    refine (Finset.sum_le_sum fun j _ ↦ h j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_sub (by omega), Nat.cast_one]
  have h1 := Thermal.sum_regionMutualInformation_le (R := R) (φ := φ)
    (a := fun k _ ↦ coefficient c t k)
    (w := shift (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
    (p := support ℤ (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
    (fun _ _ _ _ ↦ rfl) (fun _ s hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
    (ε := incidence (hypercubicOpen L (d + 1))) (c := 0) (C := fun k ↦ ‖coefficient c t k‖)
    (Δ := Δ) (β := β) (D := fun j : Fin (L - 1) ↦ halfSpace (j : ℕ)) (fun _ _ ↦ le_rfl) hΔ hβ hφ
    (l₀ := fun _ ↦ ⟨0, hR⟩) (isPhysical_incidenceLaw.2 fun u ↦ by simp)
    (sum_incidence_le_one (q := 0))
    (fun _ _ _ h h' ↦ eq_of_mem_crossingTerms h h') hn h0 (A := fluxDensity d c t Δ β) (by
      have h2 : Δ * fluxDensity d c t Δ β * n = 8 * (n * couplingDensity d c t) +
          2 / β * (n * (d + 1 + 2 * Fintype.card F) * Real.log (1 + 4 / (β * Δ))) := by
        rw [fluxDensity, mul_div_cancel₀ _ hΔ.ne']
        ring
      rw [h2]
      simp only [hφ0, Finset.sum_const_zero, mul_zero, zero_add]
      gcongr)
  refine h1.trans ?_
  have h3 := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 4 * β)
  linarith

/-- The energy of the fluxes and of the matter: `(g²/2) E²` for a link and `m_f n²` for the matter
of the flavour `f`. -/
def energy (g : ℝ) (m : F → ℝ) : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F → ℤ → ℝ
  | .inl _, z => g ^ 2 / 2 * (z : ℝ) ^ 2
  | .inr x, z => m x.2 * (z : ℝ) ^ 2

/-- **The mutual information of the two sides of a hyperplane is at most `C L^{d-1}` on average over
the hyperplanes**, for the thermal states of `U(1)` gauge theory with any number of flavours of
compact scalar matter in `d` dimensions, with the Hamiltonian

`H = (g²/2) ∑_e E_e² + ∑_{v,f} m_f n_{v,f}² - 1/(2 g²) ∑_p (U_p + h.c.)
  - ∑_{e,f} (t_f Φ† U Φ + h.c.)`,

at every coupling `g ≠ 0`, all masses `m_f > 0`, all hopping amplitudes and every temperature. The
constant depends on neither the size `L` of the lattice nor the finite set `R ∋ 0` of the fluxes
and charges, so the bound survives the removal of the cutoff. -/
theorem exists_forall_sum_regionMutualInformation_le {g : ℝ} (hg : g ≠ 0) {m : F → ℝ}
    (hm : ∀ f, 0 < m f) (t : F → ℂ) (hβ : 0 < β) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ R : Finset ℤ, 0 ∈ R →
      (∑ j : Fin (L - 1), regionMutualInformation (thermalState (hypercubicOpen L (d + 1))
        hypercubicOpenSquare R (energy g m) ((g ^ 2)⁻¹ / 2) t 0 β) (halfSpace j)) / (L - 1) ≤
          C * (L : ℝ) ^ d := by
  obtain ⟨Δ, hΔ, hΔg, hΔm⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ g ^ 2 / 2 ∧ ∀ f, Δ ≤ m f := by
    have hg' : 0 < g ^ 2 / 2 := by positivity
    have hs : (insert (g ^ 2 / 2) (Finset.univ.image m)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨_, (Finset.lt_min'_iff _ hs).2 fun x hx ↦ ?_,
      Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun f ↦
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m (Finset.mem_univ f)))⟩
    rcases Finset.mem_insert.1 hx with h | h
    · rwa [h]
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
      exact hm f
  have hsq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
    have h : |z| ≤ z ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z, Int.one_le_abs (z := z), sq_nonneg (|z| - 1),
        (abs_nonneg z).eq_or_lt.imp id fun h : 0 < |z| ↦ h]
    exact_mod_cast h
  refine ⟨1 + Real.log (3 + 2 * fluxDensity d ((g ^ 2)⁻¹ / 2) t Δ β) +
    4 * β * couplingDensity d ((g ^ 2)⁻¹ / 2) t, fun L hL R hR ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rw [div_le_iff₀ (by linarith)]
  refine (sum_regionMutualInformation_le hL hR (by positivity) hΔ hβ ?_ ?_).trans_eq (by ring)
  · rintro (e | x) <;> simp [energy]
  · rintro (e | x) z
    · exact mul_le_mul hΔg (hsq z) (abs_nonneg _) (by positivity)
    · exact mul_le_mul (hΔm x.2) (hsq z) (abs_nonneg _) (hm x.2).le

/-! ### Finite gauge groups: every hyperplane -/

section Finite

variable {G : Type*} [CommRing G] [DecidableEq G]

omit [Fintype F] [DecidableEq G] in
theorem shift_int_ne_zero {k : HypercubicOpenSquare L (d + 1) ⊕ HypercubicOpenLink L (d + 1) × F}
    {s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F}
    (h : shift (G := G) (hypercubicOpen L (d + 1)) hypercubicOpenSquare k s ≠ 0) :
    shift (G := ℤ) (hypercubicOpen L (d + 1)) hypercubicOpenSquare k s ≠ 0 := by
  refine fun h0 ↦ h ?_
  have h1 : shift (G := G) (hypercubicOpen L (d + 1)) hypercubicOpenSquare k s =
      ((shift (G := ℤ) (hypercubicOpen L (d + 1)) hypercubicOpenSquare k s : ℤ) : G) := by
    rcases k with p | k <;> rcases s with e | x <;> simp only [shift] <;> push_cast <;> rfl
  rw [h1, h0, Int.cast_zero]

/-- A plaquette across the hyperplane has the direction orthogonal to it, and starts in the layer
before it. -/
theorem of_mem_crossingTerms_square {p : HypercubicOpenSquare L (d + 1)} {j : ℕ}
    (h : .inl p ∈ crossingTerms (support (F := F) G (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
      (halfSpace j)) : p.1.1.2.1.1 = 0 ∧ (p.1.1.1 0 : ℕ) = j := by
  obtain ⟨⟨s, hs, hsj⟩, s', hs', hsj'⟩ := mem_crossingTerms.1 h
  rw [mem_halfSpace] at hsj hsj'
  have hs := eq_link_of_shift_ne_zero (shift_int_ne_zero (Finset.mem_filter.1 hs).2)
  have hs' := eq_link_of_shift_ne_zero (shift_int_ne_zero (Finset.mem_filter.1 hs').2)
  have h1 (s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F)
      (hs : s = .inl p.1.link₁ ∨ s = .inl p.1.link₂ ∨ s = .inl p.1.link₃ ∨ s = .inl p.1.link₄) :
      (p.1.1.1 0 : ℕ) ≤ height s ∧ height s ≤ p.1.1.1 0 + 1 ∧
        (p.1.1.2.1.1 ≠ 0 → height s = p.1.1.1 0) := by
    have hν (hμ : p.1.1.2.1.1 ≠ 0) : p.1.1.2.1.2 ≠ 0 := (Fin.pos_of_ne_zero hμ |>.trans p.2).ne'
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, Nat.le_succ _, fun _ ↦ rfl⟩
    · exact ⟨(step_zero_le _ _ _).1, (step_zero_le _ _ _).2, fun hμ ↦
        congrArg Fin.val (hypercubicOpenStep_of_ne _ _ (Ne.symm hμ))⟩
    · exact ⟨(step_zero_le _ _ _).1, (step_zero_le _ _ _).2, fun hμ ↦
        congrArg Fin.val (hypercubicOpenStep_of_ne _ _ (Ne.symm (hν hμ)))⟩
    · exact ⟨le_rfl, Nat.le_succ _, fun _ ↦ rfl⟩
  obtain ⟨h2, h3, h4⟩ := h1 s hs
  obtain ⟨h2', h3', h4'⟩ := h1 s' hs'
  have h5 : p.1.1.2.1.1 = 0 := by
    by_contra h5
    have := h4 h5
    have := h4' h5
    omega
  exact ⟨h5, by omega⟩

/-- A hopping term across the hyperplane is on a link orthogonal to it that starts in the layer
before it. -/
theorem of_mem_crossingTerms_hopping {k : HypercubicOpenLink L (d + 1) × F} {j : ℕ}
    (h : .inr k ∈ crossingTerms (support (F := F) G (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
      (halfSpace j)) : k.1.1.2 = 0 ∧ (k.1.1.1 0 : ℕ) = j := by
  obtain ⟨⟨s, hs, hsj⟩, s', hs', hsj'⟩ := mem_crossingTerms.1 h
  rw [mem_halfSpace] at hsj hsj'
  have hs := eq_of_shift_ne_zero (shift_int_ne_zero (Finset.mem_filter.1 hs).2)
  have hs' := eq_of_shift_ne_zero (shift_int_ne_zero (Finset.mem_filter.1 hs').2)
  have h1 (s : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F)
      (hs : s = .inl k.1 ∨ s = .inr (k.1.1.1, k.2) ∨
        s = .inr ((hypercubicOpen L (d + 1)).dst k.1, k.2)) :
      (k.1.1.1 0 : ℕ) ≤ height s ∧ height s ≤ k.1.1.1 0 + 1 ∧
        (k.1.1.2 ≠ 0 → height s = k.1.1.1 0) := by
    rcases hs with rfl | rfl | rfl
    · exact ⟨le_rfl, Nat.le_succ _, fun _ ↦ rfl⟩
    · exact ⟨le_rfl, Nat.le_succ _, fun _ ↦ rfl⟩
    · exact ⟨(step_zero_le _ _ _).1, (step_zero_le _ _ _).2, fun hμ ↦
        congrArg Fin.val (hypercubicOpenStep_of_ne _ _ (Ne.symm hμ))⟩
  obtain ⟨h2, h3, h4⟩ := h1 s hs
  obtain ⟨h2', h3', h4'⟩ := h1 s' hs'
  have h5 : k.1.1.2 = 0 := by
    by_contra h5
    have := h4 h5
    have := h4' h5
    omega
  exact ⟨h5, by omega⟩

/-- **The coefficients of the terms across a hyperplane**: at most `d` plaquettes and one link for
every vertex of a layer, in `d + 1` dimensions. -/
theorem sum_crossingTerms_le {c : ℝ} (hc : 0 ≤ c) (t : F → ℂ) (j : ℕ) :
    ∑ k ∈ crossingTerms (support (F := F) G (hypercubicOpen L (d + 1)) hypercubicOpenSquare)
        (halfSpace j), ‖coefficient c t k‖ ≤ (L : ℝ) ^ d * (c * d + ∑ f, ‖t f‖) := by
  classical
  set P := Finset.univ.filter fun p : HypercubicOpenSquare L (d + 1) ↦
    p.1.1.2.1.1 = 0 ∧ (p.1.1.1 0 : ℕ) = j
  set T := Finset.univ.filter fun e : HypercubicOpenLink L (d + 1) ↦
    e.1.2 = 0 ∧ (e.1.1 0 : ℕ) = j
  have hP : P.card ≤ L ^ d * d := by
    calc P.card ≤ ((Finset.univ : Finset (Fin d → Fin L)) ×ˢ
          (Finset.univ : Finset (Fin (d + 1))).erase 0).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (Fin.tail p.1.1.1, p.1.1.2.1.2))
            (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
          · have h1 := (Finset.mem_filter.1 hp).2.1
            refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
              Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩)
            have h2 := p.2
            rw [h1] at h2
            exact h2.ne'
          · have h1 := (Finset.mem_filter.1 hp).2
            have h2 := (Finset.mem_filter.1 hp').2
            refine Subtype.ext (HypercubicOpenPlaquetteIndex.ext ?_ (h1.1.trans h2.1.symm)
              (Prod.ext_iff.1 h).2)
            rw [← Fin.cons_self_tail p.1.1.1, ← Fin.cons_self_tail p'.1.1.1]
            exact congrArg₂ _ (Fin.ext (h1.2.trans h2.2.symm)) (Prod.ext_iff.1 h).1
      _ = L ^ d * d := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]
  have hT : T.card ≤ L ^ d := by
    calc T.card ≤ (Finset.univ : Finset (Fin d → Fin L)).card := by
          refine Finset.card_le_card_of_injOn (fun e ↦ Fin.tail e.1.1) (fun _ _ ↦ Finset.mem_univ _)
            fun e he e' he' h ↦ ?_
          have h1 := (Finset.mem_filter.1 he).2
          have h2 := (Finset.mem_filter.1 he').2
          refine Subtype.ext (Prod.ext ?_ (h1.1.trans h2.1.symm))
          rw [← Fin.cons_self_tail e.1.1, ← Fin.cons_self_tail e'.1.1]
          exact congrArg₂ _ (Fin.ext (h1.2.trans h2.2.symm)) h
      _ = L ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc _ ≤ ∑ k ∈ P.disjSum (T ×ˢ Finset.univ), ‖coefficient c t k‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ norm_nonneg _
        rcases k with p | k
        · exact Finset.inl_mem_disjSum.2
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, of_mem_crossingTerms_square hk⟩)
        · exact Finset.inr_mem_disjSum.2 (Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, of_mem_crossingTerms_hopping hk⟩,
              Finset.mem_univ _⟩)
    _ = P.card * c + T.card * ∑ f, ‖t f‖ := by
        rw [Finset.sum_disjSum, Finset.sum_product]
        simp only [coefficient, Sum.elim_inl, Sum.elim_inr, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((L ^ d * d : ℕ) : ℝ) * c + ((L ^ d : ℕ) : ℝ) * ∑ f, ‖t f‖ := by gcongr
    _ = _ := by
        push_cast
        ring

/-- **The area law for thermal states with a finite gauge group, for every hyperplane**: the mutual
information of the two sides is at most `L^{d-1} (log |G| + 4 β (c (d - 1) + ∑_f |t_f|))` in `d`
dimensions, for every coupling, temperature and static charge. -/
theorem regionMutualInformation_halfSpace_le [Fintype G] {R : Finset G}
    {φ : HypercubicOpenLink L (d + 1) ⊕ (Fin (d + 1) → Fin L) × F → G → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (t : F → ℂ) {q : (Fin (d + 1) → Fin L) → G}
    (hq : ∃ l, (gaussLaw (hypercubicOpen L (d + 1)) R F q).IsPhysical l) {β : ℝ} (hβ : 0 ≤ β)
    (j : ℕ) :
    regionMutualInformation (thermalState (hypercubicOpen L (d + 1)) hypercubicOpenSquare R φ c t q
        β) (halfSpace j) ≤
      (L : ℝ) ^ d * (Real.log (Fintype.card G) + 4 * β * (c * d + ∑ f, ‖t f‖)) := by
  have h1 := regionMutualInformation_le_log_card hypercubicOpenSquare φ c t hq hβ (halfSpace j)
  have h2 := mul_le_mul_of_nonneg_left (sum_crossingTerms_le (F := F) (G := G) (L := L) (d := d) hc
    t j) (by positivity : 0 ≤ 4 * β)
  have h3 : (((gaussLaw (hypercubicOpen L (d + 1)) R F q).boundary (halfSpace j)).card : ℝ) ≤
      (L : ℝ) ^ d := by exact_mod_cast card_boundary_le j
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_natCast_nonneg (Fintype.card G))
  linarith

end Finite

end ThermalAreaLaw

end LGT
