/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxSigns
import LGTLean.Reduction.LocalShiftSystem

/-!
# The mass gap of `U(1)` gauge theory with fermions at strong coupling

`U(1)` gauge theory with one fermionic mode at every vertex of a finite lattice, without truncation
of the fluxes,

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

is considered on the states with the static charges of a configuration without flux: Gauss' law is
`n_v = (div l)_v + s_v`, `s_v ∈ {0, 1}`, where the occupations `s` have the least mass energy,
`m_v ≥ 0` if `s_v = 0` and `m_v ≤ 0` if `s_v = 1`. The masses may vanish. Let `|t_e| ≤ v` and
`1/g² ≤ v`, the latter if there are plaquettes. If

`g² > 48 (b z + 2) z (q + 1) e v`,

`z` the number of links at a vertex, `b` the number of links of a plaquette, `q` the number of
plaquettes at a link and `e` Euler's number, the ground state is unique, with a gap of at least
`g²/2 - 12 z (q + 1) e v`, whatever the size of the lattice
(`LGT.FluxMatter.exists_isGappedGroundStateOn_vacuumSector`).

*The argument.* The configurations are described by the vertices whose occupation differs from `s`
and by the fluxes (`LGT.FluxMatter.excitation`). Since the masses may vanish, an excited vertex
costs no energy by itself; but by Gauss' law flux ends there, so that the number of excited vertices
and links is at most three times `Σ_e l_e²` (`LGT.FluxMatter.card_excitation_le`), and the energy
at least `g²/6` times this number. The signs of the fermions are made local by signs of the basis
states (`LGT.FluxMatter.isFluxSign`), after which the terms shift the variables by fixed amounts,
with coefficients that depend on few variables (`LGT.FluxMatter.isLocalShiftSystem`; with
additional static charges the variables obey another Gauss' law, but the energies, the shifts and
the coefficients are the same, `LGT.FluxMatter.isShiftChart`), and the
theorem on such systems applies (`LGTLean/Reduction/LocalShiftSystem.lean`). With other signs that
do the same, such as none on the open chain, the constants may be better
(`LGT.FluxMatter.exists_isGappedGroundStateOn_of_isFluxSign`).

The Hamiltonian is that of arXiv:1503.02312, lines 450–530 and 1960–2010; the elimination of the
fermions is that of Zohar and Cirac, arXiv:1805.05347, in the basis of fluxes. The statement and the
constants are the library's own.

## Main definitions

* `LGT.FluxMatter.vacuumSector` — the configurations with the static charges of the state without
  flux.
* `LGT.FluxMatter.excitation`, `LGT.FluxMatter.IsExcitation` — the variables of the excitations.

## Main results

* `LGT.FluxMatter.exists_isGappedGroundStateOn_vacuumSector` — **the mass gap of `U(1)` gauge theory
  with fermions at strong coupling**, uniform in the volume.
* `LGT.FluxMatter.tendsto_diag_cofinite` — finitely many configurations have a diagonal energy below
  a given value.
-/

open Finset Filter
open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail

variable {V E : Type*} [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E]
  {Λ : Lattice V E} {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ}
  {t : E → ℂ}

/-! ### The variables -/

/-- The configurations with the static charges of the state without flux and with occupations
`s`. -/
def vacuumSector [DecidableEq V] (Λ : Lattice V E) (s : V → Bool) :
    Set ((V → Bool) × (E → ℤ)) :=
  {c | staticCharge Λ c = occNum s}

/-- The variables of a configuration relative to the occupations `s`: one at the vertices where the
occupation differs from `s`, and the flux on the links. -/
def excitation (s : V → Bool) (c : (V → Bool) × (E → ℤ)) : V ⊕ E → ℤ :=
  Sum.elim (fun v ↦ if c.1 v = s v then 0 else 1) c.2

/-- The energy of a vertex whose occupation differs from `s`. -/
def excitationMass (s : V → Bool) (m : V → ℝ) (v : V) : ℝ := if s v then -m v else m v

/-- The configurations of the variables that occur with the static charges `q` in addition to `s`:
zero or one on the vertices, and Gauss' law. -/
def IsExcitation (Λ : Lattice V E) (s : V → Bool) (q : V → ℤ) (l : V ⊕ E → ℤ) : Prop :=
  (∀ v, l (.inl v) = 0 ∨ l (.inl v) = 1) ∧
    ∀ v, (if s v then -l (.inl v) else l (.inl v)) = Λ.divergence (fun e ↦ l (.inr e)) v + q v

/-- The energies of the variables. -/
def excitationEnergy (s : V → Bool) (g : ℝ) (m : V → ℝ) : V ⊕ E → ℤ → ℝ :=
  Sum.elim (fun v z ↦ if z = 0 then 0 else excitationMass s m v) fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2

/-- The change of the variables by the term `k`. -/
def excitationShift (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (s : V → Bool)
    (k : P ⊕ E) : V ⊕ E → ℤ :=
  Sum.elim (Sum.elim (fun _ _ ↦ 0) (fun e v ↦
    if v = Λ.src e then (if s v then 1 else -1) else
      if v = Λ.dst e then (if s v then -1 else 1) else 0) k) (fluxChange Λ plaq k)

/-- The coefficients of the terms in the variables. -/
def excitationCoeff (Λ : Lattice V E) (g : ℝ) (t : E → ℂ) (s : V → Bool)
    (σ : P ⊕ E → (E → ℤ) → ℂ) : P ⊕ E → (V ⊕ E → ℤ) → ℂ
  | .inl p, l => ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * σ (.inl p) fun e ↦ l (.inr e)
  | .inr e, l => if l (.inl (Λ.src e)) = (if s (Λ.src e) then 0 else 1) ∧
      l (.inl (Λ.dst e)) = (if s (Λ.dst e) then 1 else 0) then
        t e * σ (.inr e) fun e ↦ l (.inr e) else 0

/-- The variables on which the term `k` acts. -/
def excitationSupport (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (N : P ⊕ E → Finset E)
    (k : P ⊕ E) : Finset (V ⊕ E) :=
  disjSum (Sum.elim (fun _ ↦ ∅) (fun e ↦ {Λ.src e, Λ.dst e}) k : Finset V)
    ((univ.filter fun e ↦ fluxChange Λ plaq k e ≠ 0) ∪ N k)

omit [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
private theorem occ_src_iff (s : V → Bool) (c : (V → Bool) × (E → ℤ)) (v : V) :
    excitation s c (.inl v) = (if s v then 0 else 1) ↔ c.1 v = true := by
  rw [excitation, Sum.elim_inl]
  cases c.1 v <;> cases s v <;> simp

omit [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
private theorem occ_dst_iff (s : V → Bool) (c : (V → Bool) × (E → ℤ)) (v : V) :
    excitation s c (.inl v) = (if s v then 1 else 0) ↔ c.1 v = false := by
  rw [excitation, Sum.elim_inl]
  cases c.1 v <;> cases s v <;> simp

omit [DecidableEq E] [Fintype V] [LinearOrder V] [Fintype E] in
theorem excitation_injective (s : V → Bool) :
    Function.Injective (excitation (E := E) s) := fun c c' h ↦ by
  refine Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ congrFun h (.inr e))
  have h1 := congrFun h (.inl v)
  simp only [excitation, Sum.elim_inl] at h1
  revert h1
  cases c.1 v <;> cases c'.1 v <;> cases s v <;> simp

omit [DecidableEq E] [Fintype V] in
/-- **The configurations of the variables that occur** are those that obey Gauss' law. -/
theorem isExcitation_iff {s : V → Bool} {q : V → ℤ} {l : V ⊕ E → ℤ} :
    IsExcitation Λ s q l ↔ ∃ c, staticCharge Λ c = occNum s + q ∧ excitation s c = l := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(fun v ↦ if l (.inl v) = 0 then s v else !s v, fun e ↦ l (.inr e)),
      funext fun v ↦ ?_, funext fun i ↦ ?_⟩
    · have h3 := h2 v
      rw [Pi.add_apply, staticCharge, ← sub_eq_iff_eq_add'.2 (h3.trans (add_comm _ _))]
      rcases h1 v with h | h <;> cases hs : s v <;> simp [occNum, h, hs]
      ring
    · cases i with
      | inl v => rcases h1 v with h | h <;> cases hs : s v <;> simp [excitation, h]
      | inr e => rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [excitation, Sum.elim_inl]
      split_ifs <;> simp
    · have h1 : occNum c.1 v - Λ.divergence c.2 v = occNum s v + q v := congrFun hc v
      change _ = Λ.divergence c.2 v + q v
      rw [excitation, Sum.elim_inl]
      revert h1
      rw [occNum, occNum]
      cases c.1 v <;> cases s v <;> simp <;> omega

omit [LinearOrder V] [DecidableEq E] in
/-- The sum of the divergences is at most twice the sum of the fluxes. -/
theorem sum_abs_divergence_le [DecidableEq V] (x : E → ℤ) :
    ∑ v, |Λ.divergence x v| ≤ 2 * ∑ e, |x e| := by
  have h1 : ∀ v, |Λ.divergence x v| ≤ (∑ e, if Λ.src e = v then |x e| else 0) +
      ∑ e, if Λ.dst e = v then |x e| else 0 := fun v ↦ by
    rw [Lattice.divergence]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ by split_ifs <;> simp)
  refine (sum_le_sum fun v _ ↦ h1 v).trans_eq ?_
  rw [sum_add_distrib, sum_comm, sum_comm (f := fun v e ↦ if Λ.dst e = v then |x e| else 0)]
  simp [two_mul]

omit [DecidableEq E] in
/-- **The number of excited vertices and links** is at most three times the sum of the squares of
the fluxes and the sum of the additional static charges: a vertex is excited only if flux ends there
or if there is an additional charge. -/
theorem card_excitation_le_add {s : V → Bool} {q : V → ℤ} {l : V ⊕ E → ℤ}
    (hl : IsExcitation Λ s q l) :
    ((univ.filter fun i ↦ l i ≠ 0).card : ℝ) ≤
      3 * ∑ e, (l (.inr e) : ℝ) ^ 2 + ∑ v, |(q v : ℝ)| := by
  have h1 : ∀ v, (if l (.inl v) ≠ 0 then 1 else 0 : ℤ) ≤
      |Λ.divergence (fun e ↦ l (.inr e)) v| + |q v| := fun v ↦ by
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    rw [← hl.2 v]
    rcases hl.1 v with h | h <;> cases s v <;> simp [h]
  have h2 : ∀ e, (if l (.inr e) ≠ 0 then 1 else 0 : ℤ) ≤ l (.inr e) ^ 2 := fun e ↦ by
    split_ifs with h
    · exact Order.one_le_iff_pos.2 (sq_pos_iff.2 h)
    · positivity
  have h3 : ∀ e, |l (.inr e)| ≤ l (.inr e) ^ 2 := fun e ↦ by
    rw [← sq_abs]
    rcases (abs_nonneg (l (.inr e))).eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith
  have h4 : ((univ.filter fun i ↦ l i ≠ 0).card : ℤ) ≤
      3 * ∑ e, l (.inr e) ^ 2 + ∑ v, |q v| := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_sum_type]
    push_cast
    have h7 := sum_le_sum fun v (_ : v ∈ univ) ↦ h1 v
    rw [sum_add_distrib] at h7
    have h5 := (sum_abs_divergence_le (Λ := Λ) fun e ↦ l (.inr e)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ h3 e) (by norm_num))
    have h6 := sum_le_sum fun e (_ : e ∈ univ) ↦ h2 e
    linarith
  exact_mod_cast h4

omit [DecidableEq E] in
/-- **The number of excited vertices and links** without additional static charges. -/
theorem card_excitation_le {s : V → Bool} {l : V ⊕ E → ℤ} (hl : IsExcitation Λ s 0 l) :
    ((univ.filter fun i ↦ l i ≠ 0).card : ℝ) ≤ 3 * ∑ e, (l (.inr e) : ℝ) ^ 2 := by
  simpa using card_excitation_le_add hl

/-! ### The Hamiltonian in the variables -/

omit [Fintype P] in
/-- **The Hamiltonian in the variables of the excitations**, for the states with the static charges
`q` in addition to `s`: the energies of the variables, the shifts and the coefficients do not depend
on `q`. -/
theorem isShiftChart {s : V → Bool} {q : V → ℤ}
    {θ : (V → Bool) × (E → ℤ) → ℂ} {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}
    (hσ : IsFluxSign Λ plaq (occNum s + q) θ σ N) {v : ℝ} (hvp : P → (g ^ 2)⁻¹ ≤ v)
    (hvt : ∀ e, ‖t e‖ ≤ v) :
    IsShiftChart (hopData Λ plaq g m t) {c | staticCharge Λ c = occNum s + q} (excitation s) θ
      (excitationEnergy s g m) (∑ v, m v * if s v then 1 else 0) (IsExcitation Λ s q)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) v where
  perm_mem k c := by
    change staticCharge Λ _ = _ ↔ staticCharge Λ c = _
    rw [staticCharge_perm]
  injOn := (excitation_injective s).injOn
  mem_iff _ := isExcitation_iff
  norm_phase := hσ.norm_phase
  diag c _ := by
    change g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0) = _
    rw [Fintype.sum_sum_type, ← add_assoc, ← sum_add_distrib, add_comm]
    congr 1
    · refine sum_congr rfl fun v _ ↦ ?_
      simp only [excitationEnergy, Sum.elim_inl, excitation, excitationMass]
      cases c.1 v <;> cases s v <;> simp
    · rw [mul_sum]
      rfl
  coeff k c hc := by
    cases k with
    | inl p =>
      change θ c * ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) =
        ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * σ (.inl p) c.2 * θ (c.1, c.2 + (plaq p).2.flow)
      rw [hσ.plaquette p c]
      ring
    | inr e =>
      change θ c * (t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 *
        hopSign (Λ.dst e) (Λ.src e) c.1)) = (if _ then t e * σ (.inr e) c.2 else 0) *
          θ (swapOcc (Λ.src e) (Λ.dst e) c.1,
            c.2 + Pi.single e (occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e)))
      have h0 := and_congr (occ_src_iff s c (Λ.src e)) (occ_dst_iff s c (Λ.dst e))
      by_cases h1 : c.1 (Λ.src e) = true
      · by_cases h2 : c.1 (Λ.dst e) = false
        · have h3 := hσ.hop e c hc h1 h2
          have h4 : occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e) = -1 := by
            simp [occNum, h1, h2]
          rw [ite_eq_left (h0.2 ⟨h1, h2⟩), h4, hopAmp, h1, h2]
          simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul]
          linear_combination t e * h3
        · rw [ite_eq_right fun h ↦ h2 (h0.1 h).2, hopAmp]
          simp [h2]
      · rw [ite_eq_right fun h ↦ h1 (h0.1 h).1, hopAmp]
        simp [h1]
  perm k c _ hk := by
    cases k with
    | inl p =>
      funext i
      cases i with
      | inl v => exact (add_zero _).symm
      | inr e => rfl
    | inr e =>
      have h1 : c.1 (Λ.src e) = true ∧ c.1 (Λ.dst e) = false := by
        by_contra h2
        refine hk ?_
        change t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) c.1 * hopSign (Λ.dst e) (Λ.src e) c.1) = 0
        rw [hopAmp]
        by_cases h3 : c.1 (Λ.src e) = true
        · have h4 : c.1 (Λ.dst e) = true := by simpa [h3] using h2
          simp [h4]
        · simp [h3]
      funext i
      cases i with
      | inl v =>
        change (if swapOcc (Λ.src e) (Λ.dst e) c.1 v = s v then 0 else 1 : ℤ) =
          (if c.1 v = s v then 0 else 1) + if v = Λ.src e then (if s v then 1 else -1) else
            if v = Λ.dst e then (if s v then -1 else 1) else 0
        by_cases h2 : v = Λ.src e
        · subst h2
          have h3 : swapOcc (Λ.src e) (Λ.dst e) c.1 (Λ.src e) = false := by simp [swapOcc, h1.2]
          rw [h3, h1.1]
          cases s (Λ.src e) <;> simp
        · by_cases h3 : v = Λ.dst e
          · subst h3
            have h4 : swapOcc (Λ.src e) (Λ.dst e) c.1 (Λ.dst e) = true := by simp [swapOcc, h1.1]
            rw [h4, h1.2]
            cases s (Λ.dst e) <;> simp [h2]
          · have h4 : swapOcc (Λ.src e) (Λ.dst e) c.1 v = c.1 v := by
              simp [swapOcc, Equiv.swap_apply_of_ne_of_ne h2 h3]
            simp [h4, h2, h3]
      | inr f =>
        change (c.2 + Pi.single e (occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e)) : E → ℤ) f =
          (c.2 + Pi.single e (-1) : E → ℤ) f
        simp [occNum, h1.1, h1.2]
  norm_le k l := by
    cases k with
    | inl p =>
      have h1 : ∀ l, ‖excitationCoeff Λ g t s σ (.inl p) l‖ = (g ^ 2)⁻¹ / 2 := fun l ↦ by
        rw [excitationCoeff, norm_mul, hσ.norm_sign, mul_one, Complex.norm_real, norm_neg,
          Real.norm_of_nonneg (by positivity)]
      rw [h1, h1, add_halves]
      exact hvp p
    | inr e =>
      have h1 : ∀ l, ‖excitationCoeff Λ g t s σ (.inr e) l‖ ≤ ‖t e‖ := fun l ↦ by
        rw [excitationCoeff]
        by_cases h : l (.inl (Λ.src e)) = (if s (Λ.src e) then 0 else 1) ∧
            l (.inl (Λ.dst e)) = (if s (Λ.dst e) then 1 else 0)
        · rw [ite_eq_left h, norm_mul, hσ.norm_sign, mul_one]
        · rw [ite_eq_right h, norm_zero]
          exact norm_nonneg _
      by_cases h2 : l (.inl (Λ.src e)) = if s (Λ.src e) then 0 else 1
      · have h3 : excitationCoeff Λ g t s σ (.inr e) (l - excitationShift Λ plaq s (.inr e)) = 0 :=
          ite_eq_right fun h ↦ by
            have h4 := h.1
            rw [Pi.sub_apply, h2] at h4
            simp only [excitationShift, Sum.elim_inl, Sum.elim_inr, ite_true] at h4
            revert h4
            cases s (Λ.src e) <;> simp
        rw [h3, norm_zero, zero_add]
        exact (h1 l).trans (hvt e)
      · have h3 : excitationCoeff Λ g t s σ (.inr e) l = 0 := ite_eq_right fun h ↦ h2 h.1
        rw [h3, norm_zero, add_zero]
        exact (h1 _).trans (hvt e)

omit [Fintype P] in
/-- **The Hamiltonian in the variables of the excitations** is a system of local shifts. -/
theorem isLocalShiftSystem (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {s : V → Bool}
    {θ : (V → Bool) × (E → ℤ) → ℂ} {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}
    (hσ : IsFluxSign Λ plaq (occNum s) θ σ N) {v : ℝ} (hvp : P → (g ^ 2)⁻¹ ≤ v)
    (hvt : ∀ e, ‖t e‖ ≤ v) :
    IsLocalShiftSystem (hopData Λ plaq g m t) (vacuumSector Λ s) (excitation s) θ
      (excitationEnergy s g m) (∑ v, m v * if s v then 1 else 0) (IsExcitation Λ s 0)
      (excitationCoeff Λ g t s σ) (excitationShift Λ plaq s) (excitationSupport Λ plaq N) v where
  toIsShiftChart := by
    have h1 := isShiftChart (q := 0) (m := m) (by rwa [add_zero]) hvp hvt
    rwa [add_zero] at h1
  zero_mem := ⟨fun _ ↦ Or.inl rfl, fun v ↦ by
    change _ = Λ.divergence (0 : E → ℤ) v + 0
    simp⟩
  add_mem x y hxy hx hy := by
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · rcases hxy (.inl v) with h | h
      · rw [Pi.add_apply, h, zero_add]
        exact hy.1 v
      · rw [Pi.add_apply, h, add_zero]
        exact hx.1 v
    · have h1 := hx.2 v
      have h2 := hy.2 v
      rw [Pi.zero_apply, add_zero] at h1 h2
      change _ = Λ.divergence ((fun e ↦ x (.inr e)) + fun e ↦ y (.inr e)) v + 0
      rw [Lattice.divergence_add, ← h1, ← h2, Pi.add_apply]
      split_ifs <;> ring
  map_zero i := by cases i <;> simp [excitationEnergy]
  shift_mem k l hk := by
    cases k with
    | inl p =>
      have h1 : ∀ v, Λ.divergence (fun e ↦ (l + excitationShift Λ plaq s (.inl p)) (.inr e)) v =
          Λ.divergence (fun e ↦ l (.inr e)) v := fun v ↦ by
        change Λ.divergence ((fun e ↦ l (.inr e)) + (plaq p).2.flow) v = _
        rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
      have h2 : ∀ v, (l + excitationShift Λ plaq s (.inl p)) (.inl v) = l (.inl v) :=
        fun v ↦ add_zero _
      simp only [IsExcitation, h1, h2]
    | inr e =>
      have h0 : l (.inl (Λ.src e)) = (if s (Λ.src e) then 0 else 1) ∧
          l (.inl (Λ.dst e)) = (if s (Λ.dst e) then 1 else 0) := by
        by_contra h1
        exact hk (ite_eq_right h1)
      have h1 : ∀ v, Λ.divergence (fun f ↦ (l + excitationShift Λ plaq s (.inr e)) (.inr f)) v =
          Λ.divergence (fun e ↦ l (.inr e)) v +
            ((if Λ.src e = v then -1 else 0) - if Λ.dst e = v then -1 else 0) := fun v ↦ by
        change Λ.divergence ((fun e ↦ l (.inr e)) + Pi.single e (-1)) v = _
        rw [Lattice.divergence_add, Lattice.divergence_single]
      have h2 : ∀ v, (l + excitationShift Λ plaq s (.inr e)) (.inl v) = l (.inl v) +
          if v = Λ.src e then (if s v then 1 else -1) else
            if v = Λ.dst e then (if s v then -1 else 1) else 0 := fun v ↦ rfl
      refine and_congr (forall_congr' fun v ↦ ?_) (forall_congr' fun v ↦ ?_)
      · rw [h2]
        by_cases h3 : v = Λ.src e
        · subst h3
          rw [h0.1]
          cases s (Λ.src e) <;> simp
        · by_cases h4 : v = Λ.dst e
          · subst h4
            rw [h0.2]
            cases s (Λ.dst e) <;> simp [h3]
          · simp [h3, h4]
      · rw [h1, h2, Pi.zero_apply, add_zero, add_zero]
        by_cases h3 : v = Λ.src e
        · subst h3
          have h5 := (hΛ e).symm
          cases s (Λ.src e) <;> simp [h5]; omega
        · by_cases h4 : v = Λ.dst e
          · subst h4
            cases s (Λ.dst e) <;> simp [h3, hΛ e]; omega
          · simp [h3, h4, Ne.symm h3, Ne.symm h4]
  isLocal k l l' h := by
    have h1 : ∀ e ∈ N k, l (.inr e) = l' (.inr e) := fun e he ↦
      h _ (by rw [excitationSupport]; exact inr_mem_disjSum.2 (mem_union_right _ he))
    cases k with
    | inl p =>
      simp only [excitationCoeff]
      rw [hσ.isLocal (.inl p) _ _ h1]
    | inr e =>
      simp only [excitationCoeff]
      rw [hσ.isLocal (.inr e) _ _ h1, h (.inl (Λ.src e)) (by simp [excitationSupport]),
        h (.inl (Λ.dst e)) (by simp [excitationSupport])]
  support k i hi := by
    rw [excitationSupport]
    cases i with
    | inl v =>
      refine inl_mem_disjSum.2 ?_
      cases k with
      | inl p => exact absurd rfl hi
      | inr e =>
        by_contra h
        simp only [Sum.elim_inr, mem_insert, mem_singleton, not_or] at h
        refine hi ?_
        simp [excitationShift, h.1, h.2]
    | inr f =>
      exact inr_mem_disjSum.2 (mem_union_left _ (mem_filter.2 ⟨mem_univ f, hi⟩))

omit [Fintype P] in
/-- **The electric energy tends to infinity**: finitely many configurations of occupations and
fluxes have a diagonal energy below any given value. -/
theorem tendsto_diag_cofinite (hg : g ≠ 0) :
    Tendsto (hopData Λ plaq g m t).diag cofinite atTop := by
  have hg2 : 0 < g ^ 2 := by positivity
  refine tendsto_atTop.2 fun C ↦ ?_
  rw [eventually_cofinite]
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * (C + ∑ v, |m v|) / g ^ 2 + 1)
  refine ((Set.finite_univ (α := V → Bool)).prod
    (Set.Finite.pi' fun _ : E ↦ Set.finite_Icc (-(M : ℤ)) M)).subset fun c hc ↦
      ⟨Set.mem_univ _, fun e ↦ ?_⟩
  have h1 : g ^ 2 / 2 * ∑ e, (c.2 e : ℝ) ^ 2 + ∑ v, m v * (if c.1 v then 1 else 0) < C :=
    not_le.1 hc
  have h2 : (c.2 e : ℝ) ^ 2 ≤ ∑ e, (c.2 e : ℝ) ^ 2 :=
    single_le_sum (f := fun e ↦ (c.2 e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e)
  have h3 : -∑ v, |m v| ≤ ∑ v, m v * (if c.1 v then 1 else 0) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs
    · rw [mul_one]
      exact neg_abs_le _
    · rw [mul_zero]
      exact neg_nonpos.2 (abs_nonneg _)
  have h4 : (c.2 e : ℝ) ^ 2 < 2 * (C + ∑ v, |m v|) / g ^ 2 := by
    rw [lt_div_iff₀ hg2]
    nlinarith [mul_le_mul_of_nonneg_left h2 hg2.le]
  have h5 : (c.2 e) ^ 2 < (M : ℤ) := by exact_mod_cast (by linarith : (c.2 e : ℝ) ^ 2 < M)
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (c.2 e), sq_nonneg (c.2 e - 1), sq_nonneg (c.2 e + 1)]

omit [DecidableEq E] [LinearOrder V] in
/-- The electric energy is at most the energy of the variables if `s` has the least mass energy. -/
theorem mul_sum_sq_le_sum_excitationEnergy {s : V → Bool} (hs : ∀ v, 0 ≤ excitationMass s m v)
    (l : V ⊕ E → ℤ) :
    g ^ 2 / 2 * ∑ e, (l (.inr e) : ℝ) ^ 2 ≤ ∑ i, excitationEnergy s g m i (l i) := by
  rw [Fintype.sum_sum_type, mul_sum]
  refine le_add_of_nonneg_left (sum_nonneg fun v _ ↦ ?_)
  simp only [excitationEnergy, Sum.elim_inl]
  split_ifs
  · exact le_rfl
  · exact hs v

/-! ### The gap -/

/-- **The mass gap at strong coupling, for given signs.** If signs `θ` of the basis states make the
signs `σ` of the terms local, if every term acts on at most `k₀` of the variables and every variable
occurs in at most `n` terms, and if `12 (k₀ + 2) e n v < g²`, the gap above the unique ground state
with the static charges `s` is at least `g²/2 - 6 e n v`. -/
theorem exists_isGappedGroundStateOn_of_isFluxSign (hg : g ≠ 0) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    {s : V → Bool} (hs : ∀ v, 0 ≤ excitationMass s m v) {θ : (V → Bool) × (E → ℤ) → ℂ}
    {σ : P ⊕ E → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}
    (hσ : IsFluxSign Λ plaq (occNum s) θ σ N) {v : ℝ} (hv : 0 ≤ v) (hvp : P → (g ^ 2)⁻¹ ≤ v)
    (hvt : ∀ e, ‖t e‖ ≤ v) {k₀ n : ℕ} (hk₀ : 0 < k₀)
    (hk : ∀ k, (excitationSupport Λ plaq N k).card ≤ k₀)
    (hn : ∀ i, (univ.filter fun k ↦ i ∈ excitationSupport Λ plaq N k).card ≤ n)
    (hsmall : 12 * (k₀ + 2) * Real.exp 1 * n * v < g ^ 2) :
    ∃ Ω, (hopData Λ plaq g m t).IsGappedGroundStateOn (vacuumSector Λ s) Ω
      ((hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s))
      (g ^ 2 / 2 - 6 * Real.exp 1 * n * v) := by
  have hg2 : 0 < g ^ 2 := by positivity
  set a := Real.exp 1 * n * v with ha
  have ha0 : 0 ≤ a := by positivity
  have h0 : 12 * a ≤ 12 * (k₀ + 2) * Real.exp 1 * n * v := by
    have : 0 ≤ (k₀ : ℝ) * a := by positivity
    calc _ ≤ 12 * ((k₀ + 2) * a) := by nlinarith
      _ = _ := by rw [ha]; ring
  have hφ : ∀ l, IsExcitation Λ s 0 l → g ^ 2 / 2 * ∑ e, (l (.inr e) : ℝ) ^ 2 ≤
      ∑ i, excitationEnergy s g m i (l i) := fun l _ ↦ mul_sum_sq_le_sum_excitationEnergy hs l
  refine (isLocalShiftSystem hΛ hσ hvp hvt).exists_isGappedGroundStateOn
    (tendsto_diag_cofinite hg) hv (Δ := g ^ 2 / 6) (by positivity) (fun l hl ↦ ?_) hk₀ hk hn
    (by linarith) (by linarith) fun l hl0 hl ↦ ?_
  · refine le_trans ?_ (hφ l hl)
    have := mul_le_mul_of_nonneg_left (card_excitation_le hl) (by positivity : 0 ≤ g ^ 2 / 6)
    linarith
  · have h1 := card_excitation_le hl
    have h2 : (1 : ℝ) ≤ ∑ e, (l (.inr e) : ℝ) ^ 2 := by
      have h3 : 0 < (univ.filter fun i ↦ l i ≠ 0).card := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hl0
        exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
      have h4 : (0 : ℝ) < (univ.filter fun i ↦ l i ≠ 0).card := by exact_mod_cast h3
      have h5 : (0 : ℝ) < ∑ e, (l (.inr e) : ℝ) ^ 2 := by linarith
      have h6 : 0 < ∑ e, l (.inr e) ^ 2 := by exact_mod_cast h5
      have h7 : 1 ≤ ∑ e, l (.inr e) ^ 2 := h6
      exact_mod_cast h7
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a)
    have h4 := hφ l hl
    have h5 : 2 * Real.exp 1 * n * v * ((univ.filter fun i ↦ l i ≠ 0).card : ℝ) =
        2 * a * (univ.filter fun i ↦ l i ≠ 0).card := by rw [ha]; ring
    have h6 : 6 * Real.exp 1 * n * v = 6 * a := by rw [ha]; ring
    rw [h5, h6]
    nlinarith

/-! ### The gap for the signs of the fermions -/

/-- The vertex `x` and its links. -/
def starSupport (Λ : Lattice V E) (x : V) : Finset (V ⊕ E) := disjSum {x} (Λ.linksAt x)

omit [DecidableEq E] [Fintype V] in
private theorem card_touch_le {z : ℕ} (hz : ∀ v, (Λ.linksAt v).card ≤ z) (e : E) :
    (univ.filter fun f ↦ Λ.Touches e f).card ≤ 2 * z := by
  classical
  refine (card_le_card (t := Λ.linksAt (Λ.src e) ∪ Λ.linksAt (Λ.dst e)) fun f hf ↦ ?_).trans
    ((card_union_le _ _).trans ((add_le_add (hz _) (hz _)).trans_eq (two_mul z).symm))
  have h1 := (mem_filter.1 hf).2
  simp only [Lattice.linksAt, mem_union, mem_filter, mem_univ, true_and]
  rcases h1 with h | h | h | h
  · exact Or.inl (Or.inl h.symm)
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

omit [Fintype V] [Fintype P] in
private theorem card_touching_le {z b : ℕ} (hz : ∀ v, (Λ.linksAt v).card ≤ z) {k : P ⊕ E}
    (hb : (univ.filter fun e ↦ fluxChange Λ plaq k e ≠ 0).card ≤ b) :
    (touching Λ plaq k).card ≤ b * (2 * z) := by
  refine (card_le_card (t := (univ.filter fun e ↦ fluxChange Λ plaq k e ≠ 0).biUnion fun e ↦
    univ.filter fun f ↦ Λ.Touches e f) fun f hf ↦ ?_).trans ((card_biUnion_le_card_mul _ _ (2 * z)
      fun e _ ↦ card_touch_le hz e).trans (Nat.mul_le_mul_right _ hb))
  obtain ⟨e, he1, he2⟩ := (mem_filter.1 hf).2
  exact mem_biUnion.2 ⟨e, mem_filter.2 ⟨mem_univ e, he1⟩, mem_filter.2 ⟨mem_univ f, he2⟩⟩

omit [Fintype V] [LinearOrder V] [Fintype P] in
private theorem card_filter_fluxChange_inr (e : E) :
    (univ.filter fun f ↦ fluxChange Λ plaq (.inr e) f ≠ 0).card ≤ 1 := by
  refine (card_le_card (t := {e}) fun f hf ↦ ?_).trans (card_singleton e).le
  have h1 := (mem_filter.1 hf).2
  rw [mem_singleton]
  by_contra h2
  exact h1 (Pi.single_eq_of_ne h2 _)

omit [Fintype V] [Fintype P] in
/-- The variables on which a term with the local signs of the fermions acts. -/
theorem excitationSupport_touching (k : P ⊕ E) :
    excitationSupport Λ plaq (touching Λ plaq) k =
      disjSum (Sum.elim (fun _ ↦ ∅) (fun e ↦ {Λ.src e, Λ.dst e}) k : Finset V)
        (touching Λ plaq k) := by
  have h1 : (univ.filter fun e ↦ fluxChange Λ plaq k e ≠ 0) ⊆ touching Λ plaq k := fun e he ↦
    mem_filter.2 ⟨mem_univ e, e, (mem_filter.1 he).2, Lattice.touch_self e⟩
  rw [excitationSupport, union_eq_right.2 h1]

omit [Fintype V] [Fintype P] in
/-- **The number of variables of a term**: at most `2 (b z + 1)`, if every vertex is an end of at
most `z` links and every plaquette has at most `b ≥ 1` links. -/
theorem card_excitationSupport_touching_le {z b : ℕ} (hz : ∀ v, (Λ.linksAt v).card ≤ z) (hb0 : 0 <
    b)
    (hb : ∀ p, (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ b) (k : P ⊕ E) :
    (excitationSupport Λ plaq (touching Λ plaq) k).card ≤ 2 * (b * z) + 2 := by
  rw [excitationSupport_touching, card_disjSum]
  cases k with
  | inl p =>
    have h4 := card_touching_le (plaq := plaq) hz (k := .inl p) (hb p)
    rw [Sum.elim_inl, card_empty]
    nlinarith
  | inr e =>
    have h4 := card_touching_le (plaq := plaq) hz (card_filter_fluxChange_inr e)
    have h5 : ({Λ.src e, Λ.dst e} : Finset V).card ≤ 2 := card_le_two
    have h6 : z ≤ b * z := Nat.le_mul_of_pos_left z hb0
    rw [Sum.elim_inr]
    omega

omit [Fintype V] in
/-- **The number of terms at a variable**: at most `2 z (q + 1)`, if every vertex is an end of at
most `z` links and every link lies in at most `q` plaquettes. -/
theorem card_filter_mem_excitationSupport_le {z q : ℕ} (hz : ∀ v, (Λ.linksAt v).card ≤ z)
    (hq : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ q) (i : V ⊕ E) :
    (univ.filter fun k ↦ i ∈ excitationSupport Λ plaq (touching Λ plaq) k).card ≤
      2 * (z * (q + 1)) := by
  classical
  simp only [excitationSupport_touching]
  cases i with
  | inl v =>
    refine (card_le_card (t := (Λ.linksAt v).map .inr) fun k hk ↦ ?_).trans ?_
    · have h4 := inl_mem_disjSum.1 (mem_filter.1 hk).2
      cases k with
      | inl p => simp at h4
      | inr e =>
        simp only [Sum.elim_inr, mem_insert, mem_singleton] at h4
        refine mem_map.2 ⟨e, mem_filter.2 ⟨mem_univ e, ?_⟩, rfl⟩
        exact h4.imp Eq.symm Eq.symm
    · rw [card_map]
      have := hz v
      nlinarith
  | inr f =>
    set A := univ.filter fun e ↦ Λ.Touches f e with hA
    have hsymm : ∀ e, Λ.Touches e f → e ∈ A := fun e he ↦ mem_filter.2 ⟨mem_univ e, by
      rcases he with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))⟩
    refine (card_le_card (t := (A.biUnion fun e ↦ univ.filter fun p ↦
      (plaq p).2.flow e ≠ 0).disjSum A) fun k hk ↦ ?_).trans ?_
    · obtain ⟨e, h4, h5⟩ := (mem_filter.1 (inr_mem_disjSum.1 (mem_filter.1 hk).2)).2
      cases k with
      | inl p =>
        exact inl_mem_disjSum.2 (mem_biUnion.2 ⟨e, hsymm e h5, mem_filter.2 ⟨mem_univ p, h4⟩⟩)
      | inr e' =>
        have h6 : e = e' := by_contra fun h ↦ h4 (Pi.single_eq_of_ne h _)
        exact inr_mem_disjSum.2 (h6 ▸ hsymm e h5)
    · rw [card_disjSum]
      have h4 : A.card ≤ 2 * z := card_touch_le hz f
      have h5 := card_biUnion_le_card_mul A
        (fun e ↦ univ.filter fun p ↦ (plaq p).2.flow e ≠ 0) q fun e _ ↦ hq e
      nlinarith [Nat.mul_le_mul_right q h4]

/-- **The mass gap of `U(1)` gauge theory with fermions at strong coupling**, uniform in the volume
and without truncation. Let every vertex be an end of at most `z` links, let every plaquette have at
most `b ≥ 1` links and every link lie in at most `q` plaquettes, and let `|t_e| ≤ v`, and `1/g² ≤ v`
if there are plaquettes. Let the occupations `s` have the least mass energy. If
`48 (b z + 2) z (q + 1) e v < g²`, there is a unique ground state among the states with the static
charges `s`, and the gap above it is at least `g²/2 - 12 z (q + 1) e v`. The masses do not enter,
and may vanish. -/
theorem exists_isGappedGroundStateOn_vacuumSector [inst : DecidableEq V] (hg : g ≠ 0)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) {s : V → Bool} (hs : ∀ v, 0 ≤ excitationMass s m v) {z b q : ℕ}
    (hz : ∀ v, (Λ.linksAt v).card ≤ z) (hb0 : 0 < b)
    (hb : ∀ p, (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card ≤ b)
    (hq : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ q) {v : ℝ} (hv : 0 ≤ v)
    (hvp : P → (g ^ 2)⁻¹ ≤ v) (hvt : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 48 * (b * z + 2) * (z * (q + 1)) * Real.exp 1 * v < g ^ 2) :
    ∃ Ω, (hopData Λ plaq g m t).IsGappedGroundStateOn (vacuumSector Λ s) Ω
      ((hopData Λ plaq g m t).groundEnergy (vacuumSector Λ s))
      (g ^ 2 / 2 - 12 * (z * (q + 1)) * Real.exp 1 * v) := by
  classical
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have h1 := isFluxSign (plaq := plaq) hΛ (occNum s) 0 (r := fun e ↦ (Fintype.equivFin E e : ℕ))
    (Fin.val_injective.comp (Fintype.equivFin E).injective)
  rw [add_zero] at h1
  have hk := card_excitationSupport_touching_le (plaq := plaq) hz hb0 hb
  have hn := card_filter_mem_excitationSupport_le (plaq := plaq) hz hq
  have h4 := exists_isGappedGroundStateOn_of_isFluxSign hg hΛ hs h1 hv hvp hvt
    (by omega : 0 < 2 * (b * z) + 2) hk hn (lt_of_eq_of_lt (by push_cast; ring) hsmall)
  have h5 : g ^ 2 / 2 - 6 * Real.exp 1 * ((2 * (z * (q + 1)) : ℕ) : ℝ) * v =
      g ^ 2 / 2 - 12 * (z * (q + 1)) * Real.exp 1 * v := by
    push_cast
    ring
  rwa [h5] at h4

end FluxMatter

end LGT
