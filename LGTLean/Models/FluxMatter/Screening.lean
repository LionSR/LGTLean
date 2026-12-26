/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.LocalNet
import LGTLean.Models.FluxMatter.StrongCouplingGap
import LGTLean.Reduction.LocalTransfer

/-!
# Screening of static charges by dynamical fermions at every coupling

In `U(1)` gauge theory with fermions on a finite lattice,

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

let `E(s)` be the least energy of the states with static charges `s`, that is with the Gauss law
`n_v = (div l)_v + s_v`. Two static charges `1` and `-1` are added at the vertices `x` and `y`. In a
pure gauge theory at strong coupling this costs an energy proportional to the distance of `x` and
`y` (`LGTLean/Examples/CompactQEDStrongCoupling.lean`). With dynamical fermions the operator
`ψ†_x ψ_y` applied to a ground state adds the charges without any flux, and

`E(s + δ_x - δ_y) ≤ E(s) + m_x - m_y + (Σ_{e at x or y} |t_e|) √((1 - w)/w)`,

`w` the probability that in the ground state `x` is empty and `y` is occupied
(`LGT.FluxMatter.groundEnergy_flip_le` for the change of the occupations of any finite set of
vertices, `LGT.FluxMatter.groundEnergy_flip_add_le` with an additional flux on the links). By
Gauss' law the number of fermions `N = Σ_v s_v` is fixed, so that the sum of `w` over the pairs
`(x, y)` is `N (|V| - N)` (`LGT.FluxMatter.sum_pairProb`): for `N = |V|/2` the mean value of `w` is
`1/4`. Therefore at every coupling `g ≠ 0`, for arbitrary masses and hopping amplitudes, on an
arbitrary finite lattice, a fraction of the pairs of vertices that does not depend on the size of
the lattice satisfies

`E(s + δ_x - δ_y) ≤ E(s) + m_x - m_y + C Σ_{e at x or y} |t_e|`

(`LGT.FluxMatter.le_card_screened`): since only few of the pairs are close to each other, there is
no linear potential between static charges. No gap, no uniqueness of the ground state and no
symmetry of the lattice is assumed. The statement is about most, not about all pairs.

That the string between static charges breaks if the matter is dynamical is well known; for the
Schwinger model and tensor network states see arXiv:1509.00246, for `SU(2)` in `1 + 1` dimensions
arXiv:1505.04441. The statements and constants are the library's own.

## Main definitions

* `LGT.FluxMatter.isLocalTransfer` — the change of the occupations of finitely many vertices as a
  local change of the configurations.
* `LGT.FluxMatter.pairProb` — the probability that `x` is empty and `y` is occupied.

## Main results

* `LGT.FluxMatter.groundEnergy_flip_add_le` — static charges that are created by a change of the
  occupations of a finite set of vertices and an additional flux.
* `LGT.FluxMatter.groundEnergy_flip_le` — static charges on a finite set of vertices.
* `LGT.FluxMatter.groundEnergy_pair_le` — a pair of static charges.
* `LGT.FluxMatter.sum_pairProb` — the sum of the probabilities over all pairs.
* `LGT.FluxMatter.le_card_screened` — **static charges are screened at every coupling**.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ}

/-! ### The change of the occupations of finitely many vertices -/

/-- The change of the static charges if the occupations of the vertices of `F` change from `b`. -/
def flipCharge (F : Finset V) (b : V → Bool) (v : V) : ℤ :=
  if v ∈ F then (if b v then -1 else 1) else 0

/-- The change of the mass energy if the occupations of the vertices of `F` change from `b`. -/
def flipMass (F : Finset V) (b : V → Bool) (m : V → ℝ) : ℝ :=
  ∑ v ∈ F, if b v then -m v else m v

/-- The configurations with the occupations `b` on `F`. -/
def pattern (F : Finset V) (b : V → Bool) : Set ((V → Bool) × (E → ℤ)) :=
  {c | ∀ v ∈ F, c.1 v = b v}

/-- The sum of the hopping amplitudes of the links with an end in `F`. -/
def hopSum (Λ : Lattice V E) (t : E → ℂ) (F : Finset V) : ℝ :=
  ∑ e with Λ.src e ∈ F ∨ Λ.dst e ∈ F, ‖t e‖

/-- The change of the occupations of the vertices of `F` and of the fluxes by `f`. -/
def flipAddPerm (F : Finset V) (f : E → ℤ) : Equiv.Perm ((V → Bool) × (E → ℤ)) :=
  (flipPerm F).trans ((Equiv.refl _).prodCongr (Equiv.addRight f))

/-- The change of the diagonal energy under `LGT.FluxMatter.flipAddPerm`. -/
def flipAddEnergy (F : Finset V) (b : V → Bool) (g : ℝ) (m : V → ℝ) (f : E → ℤ)
    (c : (V → Bool) × (E → ℤ)) : ℝ :=
  flipMass F b m + g ^ 2 / 2 * ∑ e, ((f e : ℝ) ^ 2 + 2 * (f e * c.2 e))

/-- The sign of the operator that changes the occupations: the Jordan–Wigner strings of the vertices
of `F`. -/
def flipSign (F : Finset V) (c : (V → Bool) × (E → ℤ)) : ℂ :=
  (-1) ^ ∑ w, occNum c.1 w * ((F.filter (w < ·)).card : ℤ)

omit [Fintype V] in
theorem occNum_flipSet {F : Finset V} {b occ : V → Bool} (h : ∀ v ∈ F, occ v = b v) (v : V) :
    occNum (flipSet F occ) v = occNum occ v + flipCharge F b v := by
  rw [occNum, flipSet, flipCharge, occNum]
  by_cases hv : v ∈ F
  · rw [ite_eq_left hv, ite_eq_left hv, h v hv]
    cases b v <;> simp
  · simp [hv]

omit [DecidableEq E] [Fintype V] in
/-- **The static charges** after the change of the occupations. -/
theorem staticCharge_flipPerm {F : Finset V} {b : V → Bool} {c : (V → Bool) × (E → ℤ)}
    (h : c ∈ pattern F b) :
    staticCharge Λ (flipPerm F c) = staticCharge Λ c + flipCharge F b := funext fun v ↦ by
  rw [Pi.add_apply, staticCharge, staticCharge, flipPerm_apply, occNum_flipSet h]
  ring

omit [DecidableEq E] [Fintype V] in
/-- **The static charges** after the change of the occupations and the fluxes. -/
theorem staticCharge_flipAddPerm {F : Finset V} {b : V → Bool} (f : E → ℤ)
    {c : (V → Bool) × (E → ℤ)} (h : c ∈ pattern F b) :
    staticCharge Λ (flipAddPerm F f c) =
      staticCharge Λ c + (flipCharge F b - Λ.divergence f) := funext fun v ↦ by
  have h1 := congrFun (staticCharge_flipPerm (Λ := Λ) h) v
  rw [Pi.add_apply, staticCharge, staticCharge, flipPerm_apply] at h1
  change occNum (flipSet F c.1) v - Λ.divergence (c.2 + f) v = _
  rw [Lattice.divergence_add, Pi.add_apply, Pi.sub_apply, staticCharge]
  linear_combination h1

omit [Fintype V] in
private theorem swapOcc_flipSet_of_notMem {F : Finset V} {x y : V} (hx : x ∉ F) (hy : y ∉ F)
    (occ : V → Bool) : swapOcc x y (flipSet F occ) = flipSet F (swapOcc x y occ) := by
  funext v
  by_cases h1 : v = x
  · subst h1
    simp [swapOcc, flipSet, hx, hy]
  · by_cases h2 : v = y
    · subst h2
      simp [swapOcc, flipSet, hx, hy]
    · simp [swapOcc, flipSet, Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem neg_one_zpow_congr {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]

omit [Fintype V] in
/-- The vertices of `F` above and below a vertex that is not in `F`. -/
private theorem card_filter_lt_add {F : Finset V} {y : V} (hy : y ∉ F) :
    ((F.filter (y < ·)).card : ℤ) + ((F.filter (· < y)).card : ℤ) = F.card := by
  rw [← Nat.cast_add, ← card_union_of_disjoint, ← filter_or, filter_true_of_mem]
  · exact fun v hv ↦ (lt_or_gt_of_ne (ne_of_mem_of_not_mem hv hy)).symm
  · exact disjoint_filter.2 fun v _ h1 h2 ↦ lt_asymm h1 h2

omit [DecidableEq E] [Fintype E] in
/-- **The signs of a hop away from `F`** before and after the change of the occupations. -/
private theorem hopSign_flipSet {F : Finset V} {x y : V} (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F)
    {c : (V → Bool) × (E → ℤ)} {l : E → ℤ} (h1 : c.1 y = true) (h2 : c.1 x = false) :
    hopSign x y (flipSet F c.1) * flipSign F (swapOcc x y c.1, l) =
      flipSign F c * hopSign x y c.1 := by
  have h3 : ∀ z : V, ∑ w with w < z, occNum (flipSet F c.1) w =
      (∑ w with w < z, occNum c.1 w) + ∑ w with w < z, flipCharge F c.1 w := fun z ↦ by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ ↦ occNum_flipSet (fun _ _ ↦ rfl) w
  have h4 : ∀ z : V, ∃ a : ℤ, ∑ w with w < z, flipCharge F c.1 w =
      ((F.filter (· < z)).card : ℤ) - 2 * a := fun z ↦ by
    refine ⟨∑ w with w < z, if w ∈ F ∧ c.1 w = true then 1 else 0, ?_⟩
    have h5 : ((F.filter (· < z)).card : ℤ) = ∑ w with w < z, if w ∈ F then 1 else 0 := by
      rw [sum_boole]
      congr 2
      ext w
      simp [and_comm]
    rw [h5, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [flipCharge]
    by_cases h6 : w ∈ F <;> cases h7 : c.1 w <;> simp [h6]
  have h5 : ∀ w, occNum (swapOcc x y c.1) w =
      occNum c.1 w + (if w = x then 1 else 0) - if w = y then 1 else 0 := fun w ↦ by
    by_cases h6 : w = x
    · subst h6
      rw [occNum_swapOcc_left]
      simp [occNum, h1, h2, hxy]
    · by_cases h7 : w = y
      · subst h7
        rw [occNum_swapOcc_right]
        simp [occNum, h1, h2, h6]
      · simp [occNum, swapOcc, Equiv.swap_apply_of_ne_of_ne h6 h7, h6, h7]
  have h6 : ∑ w, occNum (swapOcc x y c.1) w * ((F.filter (w < ·)).card : ℤ) =
      (∑ w, occNum c.1 w * ((F.filter (w < ·)).card : ℤ)) + ((F.filter (x < ·)).card : ℤ) -
        ((F.filter (y < ·)).card : ℤ) := by
    simp only [h5, sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true]
  have h7 : flipSet F c.1 y = true := by rw [flipSet, ite_eq_right hy, h1]
  have h8 : flipSet F c.1 x = false := by rw [flipSet, ite_eq_right hx, h2]
  obtain ⟨a, ha⟩ := h4 x
  obtain ⟨a', ha'⟩ := h4 y
  rw [hopSign_eq_zpow hxy h7 h8, hopSign_eq_zpow hxy h1 h2, flipSign, flipSign,
    ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), h3, h3, h6, ha, ha']
  refine neg_one_zpow_congr ⟨F.card - (F.filter (y < ·)).card - a - a', ?_⟩
  linear_combination card_filter_lt_add hx + card_filter_lt_add hy

variable [Fintype P]

/-- The terms of the Hamiltonian that change the occupations of vertices of `F`. -/
private def hopsAt (Λ : Lattice V E) (P : Type*) [Fintype P] (F : Finset V) : Finset (P ⊕ E) :=
  (univ.filter fun e ↦ Λ.src e ∈ F ∨ Λ.dst e ∈ F).map ⟨Sum.inr, Sum.inr_injective⟩

omit [DecidableEq E] [Fintype V] in
private theorem inl_notMem_hopsAt (F : Finset V) (p : P) : Sum.inl p ∉ hopsAt Λ P F := by
  simp [hopsAt]

omit [DecidableEq E] [Fintype V] in
private theorem inr_mem_hopsAt {F : Finset V} {e : E} :
    Sum.inr e ∈ hopsAt Λ P F ↔ Λ.src e ∈ F ∨ Λ.dst e ∈ F := by
  simp [hopsAt]

omit [Fintype P] in
/-- The coefficient of a hop is not zero only if it can take place. -/
private theorem occ_of_coeff_ne_zero {e : E} {c : (V → Bool) × (E → ℤ)}
    (h : (hopData Λ plaq g m t).coeff (.inr e) c ≠ 0) :
    c.1 (Λ.src e) = true ∧ c.1 (Λ.dst e) = false := by
  change t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 * hopSign (Λ.dst e) (Λ.src e) c.1) ≠ 0 at h
  have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  rw [hopAmp] at h1
  refine ⟨by_contra fun h2 ↦ h1 (by simp [h2]), ?_⟩
  by_contra h2
  exact h1 (by simp [h2])

/-- **The change of the occupations of the vertices of `F` and of the fluxes by `f`** commutes with
all terms but the hops from or to `F`. -/
theorem isLocalTransfer (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (F : Finset V) (b : V → Bool) (f : E → ℤ) :
    (hopData Λ plaq g m t).IsLocalTransfer (pattern F b) (flipAddPerm F f) (flipSign F)
      (flipAddEnergy F b g m f) (hopsAt Λ P F) where
  norm_phase c := by rw [flipSign, norm_zpow, norm_neg, norm_one, one_zpow]
  diag c hc := by
    change g ^ 2 / 2 * ∑ e, ((c.2 e + f e : ℤ) : ℝ) ^ 2 +
        ∑ v, m v * (if flipSet F c.1 v then 1 else 0) =
      g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0) +
        flipAddEnergy F b g m f c
    have h1 : flipMass F b m = ∑ v, if v ∈ F then (if b v then -m v else m v) else 0 := by
      rw [sum_ite_mem, univ_inter, flipMass]
    have h2 : ∑ v, m v * (if flipSet F c.1 v then 1 else 0) =
        ∑ v, m v * (if c.1 v then 1 else 0) + flipMass F b m := by
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ F
      · rw [flipSet, ite_eq_left hv, ite_eq_left hv, hc v hv]
        cases b v <;> simp
      · rw [flipSet, ite_eq_right hv, ite_eq_right hv, add_zero]
    have h3 : ∑ e, ((c.2 e + f e : ℤ) : ℝ) ^ 2 =
        ∑ e, (c.2 e : ℝ) ^ 2 + ∑ e, ((f e : ℝ) ^ 2 + 2 * (f e * c.2 e)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      push_cast
      ring
    rw [h2, h3, flipAddEnergy]
    ring
  perm k hk c := by
    cases k with
    | inl p => exact Prod.ext rfl (add_right_comm c.2 f _)
    | inr e =>
      rw [inr_mem_hopsAt, not_or] at hk
      refine Prod.ext (swapOcc_flipSet_of_notMem hk.1 hk.2 c.1) ?_
      change c.2 + f + Pi.single e (occNum (flipSet F c.1) (Λ.dst e) -
        occNum (flipSet F c.1) (Λ.src e)) = c.2 + Pi.single e _ + f
      rw [add_right_comm]
      simp [occNum, flipSet, hk.1, hk.2]
  perm_mem k hk c := by
    cases k with
    | inl p => rfl
    | inr e =>
      rw [inr_mem_hopsAt, not_or] at hk
      refine forall₂_congr fun v hv ↦ ?_
      have h1 : v ≠ Λ.src e := fun h ↦ hk.1 (h ▸ hv)
      have h2 : v ≠ Λ.dst e := fun h ↦ hk.2 (h ▸ hv)
      change swapOcc (Λ.src e) (Λ.dst e) c.1 v = b v ↔ _
      rw [swapOcc, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  coeff k hk c _ := by
    cases k with
    | inl p =>
      change ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * flipSign F (c.1, c.2 + (plaq p).2.flow) =
        flipSign F c * ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)
      rw [mul_comm]
      rfl
    | inr e =>
      rw [inr_mem_hopsAt, not_or] at hk
      change t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) (flipSet F c.1) *
        hopSign (Λ.dst e) (Λ.src e) (flipSet F c.1)) *
          flipSign F (swapOcc (Λ.src e) (Λ.dst e) c.1, _) =
        flipSign F c * (t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 *
          hopSign (Λ.dst e) (Λ.src e) c.1))
      have h0 : hopAmp ℂ (Λ.dst e) (Λ.src e) (flipSet F c.1) =
          hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 := by simp [hopAmp, flipSet, hk.1, hk.2]
      rw [h0]
      by_cases h1 : c.1 (Λ.src e) = true
      · by_cases h2 : c.1 (Λ.dst e) = false
        · have h3 : swapOcc (Λ.src e) (Λ.dst e) c.1 = swapOcc (Λ.dst e) (Λ.src e) c.1 := by
            rw [swapOcc, swapOcc, Equiv.swap_comm]
          rw [h3]
          linear_combination (t e * hopAmp ℂ (Λ.dst e) (Λ.src e) c.1) *
            hopSign_flipSet (hΛ e).symm hk.2 hk.1 h1 h2
        · simp [hopAmp, h2]
      · simp [hopAmp, h1]
  notMem k hk c hc h := by
    cases k with
    | inl p => exact absurd hk (inl_notMem_hopsAt F p)
    | inr e =>
      have h1 := occ_of_coeff_ne_zero h
      intro h2
      rcases inr_mem_hopsAt.1 hk with h3 | h3
      · have h4 : swapOcc (Λ.src e) (Λ.dst e) c.1 (Λ.src e) = b (Λ.src e) := h2 _ h3
        rw [← hc _ h3, h1.1] at h4
        simp [swapOcc, h1.2] at h4
      · have h4 : swapOcc (Λ.src e) (Λ.dst e) c.1 (Λ.dst e) = b (Λ.dst e) := h2 _ h3
        rw [← hc _ h3, h1.2] at h4
        simp [swapOcc, h1.1] at h4
  notMem_image k hk c hc h := by
    cases k with
    | inl p => exact absurd hk (inl_notMem_hopsAt F p)
    | inr e =>
      have h1 := occ_of_coeff_ne_zero h
      intro h2
      rcases inr_mem_hopsAt.1 hk with h3 | h3
      · have h4 : flipSet F (swapOcc (Λ.src e) (Λ.dst e) (flipSet F c.1)) (Λ.src e) =
          b (Λ.src e) := h2 _ h3
        have h5 : flipSet F c.1 (Λ.src e) = true := h1.1
        have h6 : flipSet F c.1 (Λ.dst e) = false := h1.2
        have h7 : swapOcc (Λ.src e) (Λ.dst e) (flipSet F c.1) (Λ.src e) = false := by
          simp [swapOcc, h6]
        rw [flipSet, ite_eq_left h3, hc _ h3] at h5
        rw [flipSet, ite_eq_left h3, h7] at h4
        rw [← h4] at h5
        simp at h5
      · have h4 : flipSet F (swapOcc (Λ.src e) (Λ.dst e) (flipSet F c.1)) (Λ.dst e) =
          b (Λ.dst e) := h2 _ h3
        have h5 : flipSet F c.1 (Λ.src e) = true := h1.1
        have h6 : flipSet F c.1 (Λ.dst e) = false := h1.2
        have h7 : swapOcc (Λ.src e) (Λ.dst e) (flipSet F c.1) (Λ.dst e) = true := by
          simp [swapOcc, h5]
        rw [flipSet, ite_eq_left h3, hc _ h3] at h6
        rw [flipSet, ite_eq_left h3, h7] at h4
        rw [← h4] at h6
        simp at h6
  exclusive k hk := by
    cases k with
    | inl p => exact absurd hk (inl_notMem_hopsAt F p)
    | inr e =>
      by_contra h
      push Not at h
      obtain ⟨⟨c, hc, h1⟩, c', hc', h2⟩ := h
      have h3 := occ_of_coeff_ne_zero h1
      have h4 := occ_of_coeff_ne_zero h2
      set z := ((hopData Λ plaq g m t).perm (.inr e)).symm c' with hz
      have h5 : c' = (hopData Λ plaq g m t).perm (.inr e) z := by
        rw [hz, Equiv.apply_symm_apply]
      have h6 : c'.1 = swapOcc (Λ.src e) (Λ.dst e) z.1 := by rw [h5]; rfl
      rcases inr_mem_hopsAt.1 hk with h7 | h7
      · have h8 := hc _ h7
        rw [← hc' _ h7, h3.1, h6] at h8
        simp [swapOcc, h4.2] at h8
      · have h8 := hc _ h7
        rw [← hc' _ h7, h3.2, h6] at h8
        simp [swapOcc, h4.1] at h8

/-! ### The energies of static charges -/

omit [LinearOrder V] in
private theorem neg_sum_abs_le_mass (occ : V → Bool) :
    -∑ v, |m v| ≤ ∑ v, m v * (if occ v then 1 else 0) := by
  rw [← sum_neg_distrib]
  refine sum_le_sum fun v _ ↦ ?_
  split_ifs
  · rw [mul_one]
    exact neg_abs_le _
  · rw [mul_zero]
    exact neg_nonpos.2 (abs_nonneg _)

omit [Fintype P] in
theorem neg_sum_abs_le_diag (c : (V → Bool) × (E → ℤ)) :
    -∑ v, |m v| ≤ (hopData Λ plaq g m t).diag c := by
  change _ ≤ g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0)
  exact le_add_of_nonneg_of_le (by positivity) (neg_sum_abs_le_mass c.1)

omit [DecidableEq E] [Fintype V] in
theorem hopSum_nonneg (F : Finset V) : 0 ≤ hopSum Λ t F := sum_nonneg fun _ _ ↦ norm_nonneg _

omit [DecidableEq E] [Fintype V] in
theorem hopSum_pair_le [inst : DecidableEq V] (x y : V) :
    hopSum Λ t {x, y} ≤ hopSum Λ t {x} + hopSum Λ t {y} := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  have h1 : (univ.filter fun e ↦ Λ.src e ∈ ({x, y} : Finset V) ∨ Λ.dst e ∈ ({x, y} : Finset V)) ⊆
      (univ.filter fun e ↦ Λ.src e ∈ ({x} : Finset V) ∨ Λ.dst e ∈ ({x} : Finset V)) ∪
        univ.filter fun e ↦ Λ.src e ∈ ({y} : Finset V) ∨ Λ.dst e ∈ ({y} : Finset V) := fun e he ↦ by
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at he ⊢
    tauto
  refine (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ ↦ norm_nonneg _).trans ?_
  rw [hopSum, hopSum, ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ norm_nonneg _)

private theorem sum_bound_hopsAt (F : Finset V) :
    ∑ k ∈ hopsAt Λ P F, (hopData Λ plaq g m t).bound k = hopSum Λ t F := by
  rw [hopsAt, sum_map]
  rfl

/-- **The mean value of `l_e²`** in a state. -/
def meanFluxSq (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) (e : E) : ℝ := ∑' c, (c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2

/-- An eigenvector has a finite mean value of the squares of the fluxes. -/
theorem summable_fluxSq (hg : g ≠ 0) {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ : ℝ}
    (hψ : ∀ c, (hopData Λ plaq g m t).act ψ c = E₀ * ψ c) (e : E) :
    Summable fun c ↦ (c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have h1 := summable_diag_of_apply_eq (d := (hopData Λ plaq g m t).diag)
    (T := hoppingPart (hopData Λ plaq g m t)) (z := (E₀ : ℂ)) (fun c ↦ by rw [← act_eq, hψ])
  refine Summable.of_nonneg_of_le (fun c ↦ by positivity) (fun c ↦ ?_)
    ((h1.add ((summable_norm_sq ψ).mul_left (∑ v, |m v|))).mul_left (2 / g ^ 2))
  rw [← add_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h2 : (c.2 e : ℝ) ^ 2 ≤ ∑ e, (c.2 e : ℝ) ^ 2 :=
    single_le_sum (f := fun e ↦ (c.2 e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e)
  have h3 : -∑ v, |m v| ≤ ∑ v, m v * (if c.1 v then 1 else 0) := neg_sum_abs_le_mass c.1
  have h4 : g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 ≤
      (hopData Λ plaq g m t).diag c + ∑ v, |m v| := by
    change _ ≤ g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0) + _
    linarith
  refine h2.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hg2]
  linarith

/-- **The energy of static charges that are created by a change of the occupations of a finite set
`F` of vertices and of the fluxes by `f`.** Let `ψ` be a normalized eigenvector with static charges
`s` and the eigenvalue `E₀`, and let `w > 0` be the probability that the occupations on `F` are `b`.
Then the least energy increases by at most the change of the mass energy, the energy
`(g²/2) Σ_e f_e²` of the flux, `g² Σ_e f_e² ⟨l_e²⟩/w` and `(Σ_{e at F} |t_e|) √((1 - w)/w)`. -/
theorem groundEnergy_flip_add_le (hg : g ≠ 0) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (F : Finset V)
    (b : V → Bool) (f : E → ℤ) {s : V → ℤ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ : ℝ}
    (hψ1 : ‖ψ‖ = 1) (hψS : ∀ c, staticCharge Λ c ≠ s → ψ c = 0)
    (hψ : ∀ c, (hopData Λ plaq g m t).act ψ c = E₀ * ψ c) (hw : 0 < ‖cut (pattern F b) ψ‖ ^ 2) :
    (hopData Λ plaq g m t).groundEnergy
        {c | staticCharge Λ c = s + (flipCharge F b - Λ.divergence f)} ≤
      E₀ + (flipMass F b m + g ^ 2 / 2 * ∑ e, (f e : ℝ) ^ 2 +
        g ^ 2 * (∑ e, (f e : ℝ) ^ 2 * meanFluxSq ψ e) / ‖cut (pattern F b) ψ‖ ^ 2) +
        hopSum Λ t F * √((1 - ‖cut (pattern F b) ψ‖ ^ 2) / ‖cut (pattern F b) ψ‖ ^ 2) := by
  set W := pattern (E := E) F b with hW
  set A := flipMass F b m + g ^ 2 / 2 * ∑ e, (f e : ℝ) ^ 2 with hA
  -- the change of the energy
  have hs1 : ∀ e, Summable fun c : (V → Bool) × (E → ℤ) ↦ (c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2 :=
    summable_fluxSq hg hψ
  have hs2 : Summable fun c : (V → Bool) × (E → ℤ) ↦
      ∑ e, (f e : ℝ) ^ 2 * ((c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2) :=
    summable_sum fun e _ ↦ (hs1 e).mul_left _
  have h1 : ∀ c, |g ^ 2 * ∑ e, (f e : ℝ) * c.2 e| * ‖ψ c‖ ^ 2 ≤
      g ^ 2 * ∑ e, (f e : ℝ) ^ 2 * ((c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2) := fun c ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg g), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg g)
    simp only [← mul_assoc]
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_))
      (sq_nonneg _)
    have h2 : |f e * c.2 e| ≤ (f e * c.2 e) ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg (f e * c.2 e)).eq_or_lt with h | h
      · rw [← h]
        norm_num
      · nlinarith
    rw [← mul_pow]
    exact_mod_cast h2
  have h2 : ∀ c, flipAddEnergy F b g m f c = A + g ^ 2 * ∑ e, (f e : ℝ) * c.2 e := fun c ↦ by
    rw [flipAddEnergy, sum_add_distrib, ← mul_sum, hA]
    ring
  have hs3 : Summable fun c ↦ (g ^ 2 * ∑ e, (f e : ℝ) * c.2 e) * ‖ψ c‖ ^ 2 :=
    Summable.of_norm_bounded (hs2.mul_left (g ^ 2)) fun c ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact h1 c
  have hs4 : Summable fun c ↦ A * W.indicator (fun c ↦ ‖ψ c‖ ^ 2) c :=
    ((summable_norm_sq ψ).indicator W).mul_left A
  have h3 : (W.indicator fun c ↦ flipAddEnergy F b g m f c * ‖ψ c‖ ^ 2) = fun c ↦
      A * W.indicator (fun c ↦ ‖ψ c‖ ^ 2) c +
        W.indicator (fun c ↦ (g ^ 2 * ∑ e, (f e : ℝ) * c.2 e) * ‖ψ c‖ ^ 2) c := funext fun c ↦ by
    by_cases hc : c ∈ W
    · rw [Set.indicator_of_mem hc, Set.indicator_of_mem hc, Set.indicator_of_mem hc, h2, add_mul]
    · rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hc, Set.indicator_of_notMem hc]
      simp
  have h4 := (isLocalTransfer (plaq := plaq) (g := g) (m := m) (t := t) hΛ F b
    f).groundEnergy_le_mean (S := {c | staticCharge Λ c = s})
    (S' := {c | staticCharge Λ c = s + (flipCharge F b - Λ.divergence f)}) neg_sum_abs_le_diag
    (fun c hc hcF ↦ by
      change staticCharge Λ _ = _
      rw [staticCharge_flipAddPerm f hcF, hc]) hψ1 hψS (fun c ↦ by rw [← act_eq, hψ])
    (by rw [h3]; exact hs4.add (hs3.indicator W)) hw
  rw [sum_bound_hopsAt, h3, hs4.tsum_add (hs3.indicator W), tsum_mul_left, ← norm_cut_sq,
    add_div, mul_div_cancel_right₀ _ hw.ne'] at h4
  refine h4.trans (add_le_add (add_le_add le_rfl (add_le_add le_rfl
    (div_le_div_of_nonneg_right ?_ hw.le))) le_rfl)
  have h5 : g ^ 2 * ∑ e, (f e : ℝ) ^ 2 * meanFluxSq ψ e =
      ∑' c, g ^ 2 * ∑ e, (f e : ℝ) ^ 2 * ((c.2 e : ℝ) ^ 2 * ‖ψ c‖ ^ 2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun e _ ↦ (hs1 e).mul_left _]
    simp only [tsum_mul_left, meanFluxSq]
  rw [h5]
  refine Summable.tsum_le_tsum (fun c ↦ ?_) (hs3.indicator W) (hs2.mul_left (g ^ 2))
  by_cases hc : c ∈ W
  · rw [Set.indicator_of_mem hc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans (h1 c)
  · rw [Set.indicator_of_notMem hc]
    exact mul_nonneg (sq_nonneg g) (sum_nonneg fun e _ ↦ by positivity)

/-- **The energy of static charges on a finite set `F` of vertices.** Let `ψ` be a normalized
eigenvector with static charges `s` and the eigenvalue `E₀`, and let `w > 0` be the probability
that the occupations on `F` are `b`. If the static charges are changed by the change of the
occupations of `F`, the least energy increases by at most the change of the mass energy and
`(Σ_{e at F} |t_e|) √((1 - w)/w)`. -/
theorem groundEnergy_flip_le (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (F : Finset V) (b : V → Bool)
    {s : V → ℤ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ : ℝ} (hψ1 : ‖ψ‖ = 1)
    (hψS : ∀ c, staticCharge Λ c ≠ s → ψ c = 0)
    (hψ : ∀ c, (hopData Λ plaq g m t).act ψ c = E₀ * ψ c) (hw : 0 < ‖cut (pattern F b) ψ‖ ^ 2) :
    (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = s + flipCharge F b} ≤
      E₀ + flipMass F b m + hopSum Λ t F *
        √((1 - ‖cut (pattern F b) ψ‖ ^ 2) / ‖cut (pattern F b) ψ‖ ^ 2) := by
  have h1 := (isLocalTransfer (plaq := plaq) (g := g) (m := m) (t := t) hΛ F b 0).groundEnergy_le
    (S := {c | staticCharge Λ c = s}) (S' := {c | staticCharge Λ c = s + flipCharge F b})
    (a₀ := flipMass F b m) (fun c _ ↦ by simp [flipAddEnergy]) neg_sum_abs_le_diag
    (fun c hc hcF ↦ by
      change staticCharge Λ _ = _
      have h2 : Λ.divergence (0 : E → ℤ) = 0 := funext fun v ↦ by simp [Lattice.divergence]
      rw [staticCharge_flipAddPerm 0 hcF, hc, h2, sub_zero]) hψ1 hψS
        (fun c ↦ by rw [← act_eq, hψ]) hw
  rwa [sum_bound_hopsAt] at h1

/-- **The probability that `x` is empty and `y` is occupied.** -/
def pairProb (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) (x y : V) : ℝ :=
  ‖cut {c | c.1 x = false ∧ c.1 y = true} ψ‖ ^ 2

/-- **The energy of a pair of static charges `1` and `-1`** at the vertices `x` and `y`. -/
theorem groundEnergy_pair_le (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {x y : V} (hxy : x ≠ y)
    {s : V → ℤ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ : ℝ} (hψ1 : ‖ψ‖ = 1)
    (hψS : ∀ c, staticCharge Λ c ≠ s → ψ c = 0)
    (hψ : ∀ c, (hopData Λ plaq g m t).act ψ c = E₀ * ψ c) (hw : 0 < pairProb ψ x y) :
    (hopData Λ plaq g m t).groundEnergy
        {c | staticCharge Λ c = s + Pi.single x 1 - Pi.single y 1} ≤
      E₀ + (m x - m y) + hopSum Λ t {x, y} * √((1 - pairProb ψ x y) / pairProb ψ x y) := by
  have h1 : (pattern {x, y} fun v ↦ decide (v = y) : Set ((V → Bool) × (E → ℤ))) =
      {c | c.1 x = false ∧ c.1 y = true} := by
    ext c
    simp [pattern, hxy]
  have h2 : flipCharge {x, y} (fun v ↦ decide (v = y)) = Pi.single x 1 - Pi.single y 1 :=
    funext fun v ↦ by
      rw [flipCharge, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
      by_cases h3 : v = x
      · subst h3
        simp [hxy]
      · by_cases h4 : v = y
        · subst h4
          simp [hxy.symm]
        · simp [h3, h4]
  have h3 : flipMass {x, y} (fun v ↦ decide (v = y)) m = m x - m y := by
    rw [flipMass, sum_pair hxy]
    simp [hxy, sub_eq_add_neg]
  have h4 := groundEnergy_flip_le hΛ {x, y} (fun v ↦ decide (v = y)) hψ1 hψS hψ (by rwa [h1])
  rwa [h1, h2, h3, ← add_sub_assoc] at h4

omit [DecidableEq E] in
/-- **The sum of the probabilities over all pairs.** By Gauss' law the number of fermions is the sum
`N` of the static charges, so that the sum over `x` and `y` of the probability that `x` is empty and
`y` is occupied is `(|V| - N) N`. -/
theorem sum_pairProb {s : V → ℤ} {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} (hψ1 : ‖ψ‖ = 1)
    (hψS : ∀ c, staticCharge Λ c ≠ s → ψ c = 0) :
    ∑ x, ∑ y, pairProb ψ x y =
      ((Fintype.card V : ℝ) - ((∑ v, s v : ℤ) : ℝ)) * ((∑ v, s v : ℤ) : ℝ) := by
  set N : ℝ := ((∑ v, s v : ℤ) : ℝ) with hN
  have h1 : ∀ c : (V → Bool) × (E → ℤ),
      ∑ z : V × V, {c : (V → Bool) × (E → ℤ) | c.1 z.1 = false ∧ c.1 z.2 = true}.indicator
        (fun c ↦ ‖ψ c‖ ^ 2) c = ((Fintype.card V : ℝ) - N) * N * ‖ψ c‖ ^ 2 := fun c ↦ by
    by_cases hc : staticCharge Λ c = s
    · have h2 : ∑ v, (if c.1 v = true then 1 else 0 : ℝ) = N := by
        have h3 : ∑ v, occNum c.1 v = ∑ v, s v := by
          rw [← hc]
          simp only [staticCharge, sum_sub_distrib, Lattice.sum_divergence, sub_zero]
        rw [hN, ← h3, Int.cast_sum]
        exact sum_congr rfl fun v _ ↦ by rw [occNum]; split_ifs <;> simp
      have h4 : ∑ v, (if c.1 v = false then 1 else 0 : ℝ) = Fintype.card V - N := by
        have h5 : ∀ v, (if c.1 v = false then 1 else 0 : ℝ) = 1 - if c.1 v = true then 1 else 0 :=
          fun v ↦ by cases c.1 v <;> simp
        rw [sum_congr rfl fun v _ ↦ h5 v, sum_sub_distrib, h2, sum_const, card_univ, nsmul_eq_mul,
          mul_one]
      rw [← h4, ← h2, sum_mul_sum, ← Fintype.sum_prod_type', sum_mul]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [Set.indicator_apply]
      by_cases h5 : c.1 z.1 = false <;> by_cases h6 : c.1 z.2 = true <;> simp [h5, h6]
    · simp [Set.indicator_apply, hψS c hc]
  rw [← Fintype.sum_prod_type']
  simp only [pairProb, norm_cut_sq]
  rw [← Summable.tsum_finsetSum fun z _ ↦ (summable_norm_sq ψ).indicator _, tsum_congr h1,
    tsum_mul_left, tsum_norm_sq, hψ1, one_pow, mul_one]

/-- **Static charges are screened at every coupling.** Let `s` be static charges of some
configuration, `N = Σ_v s_v`, and `p > 0`. At least `N (|V| - N) - p |V|²` pairs `(x, y)` of
vertices satisfy

`E(s + δ_x - δ_y) ≤ E(s) + m_x - m_y + (Σ_{e at x} |t_e| + Σ_{e at y} |t_e|) √((1 - p)/p)`,

`E` the least energy for given static charges: the energy of the two static charges is bounded by
the masses and hopping amplitudes at the two vertices, whatever their distance. For `N = |V|/2` and
`p = 1/8` these are at least `|V|²/8` pairs. The coupling `g ≠ 0`, the masses, the hopping
amplitudes and the finite lattice are arbitrary. -/
theorem le_card_screened [inst : DecidableEq V] (hg : g ≠ 0) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    {s : V → ℤ} (hs : ∃ c, staticCharge Λ c = s) {p : ℝ} (hp : 0 < p) :
    ((Fintype.card V : ℝ) - ((∑ v, s v : ℤ) : ℝ)) * ((∑ v, s v : ℤ) : ℝ) -
        p * (Fintype.card V : ℝ) ^ 2 ≤
      ((univ : Finset (V × V)).filter fun z ↦ z.1 ≠ z.2 ∧
        (hopData Λ plaq g m t).groundEnergy
            {c | staticCharge Λ c = s + Pi.single z.1 1 - Pi.single z.2 1} ≤
          (hopData Λ plaq g m t).groundEnergy {c | staticCharge Λ c = s} + (m z.1 - m z.2) +
            (hopSum Λ t {z.1} + hopSum Λ t {z.2}) * √((1 - p) / p)).card := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  obtain ⟨ψ, h1, h2, h3⟩ := (hopData Λ plaq g m t).exists_act_eq_groundEnergy
    (tendsto_diag_cofinite hg) (S := {c | staticCharge Λ c = s}) hs fun k c ↦ by
      change staticCharge Λ _ = _ ↔ staticCharge Λ c = _
      rw [staticCharge_perm]
  have hle1 : ∀ x y, pairProb ψ x y ≤ 1 := fun x y ↦ by
    rw [pairProb]
    refine pow_le_one₀ (norm_nonneg _) ((norm_cut_apply_le _ ψ).trans h1.le)
  rw [← sum_pairProb h1 h2, ← Fintype.sum_prod_type', card_filter, Nat.cast_sum, sub_le_iff_le_add]
  have h4 : p * (Fintype.card V : ℝ) ^ 2 = ∑ _z : V × V, p := by
    rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    ring
  rw [h4, ← sum_add_distrib]
  refine sum_le_sum fun z _ ↦ ?_
  split_ifs with h5
  · push_cast
    linarith [hle1 z.1 z.2]
  · rw [Nat.cast_zero, zero_add]
    by_contra h6
    have h7 : p < pairProb ψ z.1 z.2 := not_le.1 h6
    have h8 : z.1 ≠ z.2 := fun h9 ↦ by
      have h10 : pairProb ψ z.1 z.2 = 0 := by
        have h11 : {c : (V → Bool) × (E → ℤ) | c.1 z.1 = false ∧ c.1 z.2 = true} = ∅ := by
          ext c
          rw [← h9]
          simp
        rw [pairProb, h11, norm_cut_sq]
        simp
      linarith
    refine h5 ⟨h8, (groundEnergy_pair_le hΛ h8 h1 h2 h3 (hp.trans h7)).trans ?_⟩
    refine add_le_add le_rfl (mul_le_mul (hopSum_pair_le _ _) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (add_nonneg (hopSum_nonneg _) (hopSum_nonneg _)))
    rw [sub_div, sub_div, div_self hp.ne', div_self (hp.trans h7).ne']
    exact sub_le_sub_right (one_div_le_one_div_of_le hp h7.le) 1

end FluxMatter

end LGT
