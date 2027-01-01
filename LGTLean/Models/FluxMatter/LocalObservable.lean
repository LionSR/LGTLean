/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.LocalNet
import LGTLean.Reduction.LocalCircuit

/-!
# `U(1)` gauge theory with fermions: local observables on finite registers

The Kogut–Susskind Hamiltonian of `U(1)` gauge theory with one fermionic mode on every vertex of an
arbitrary finite lattice (`LGT.FluxMatter.hopData`),

`H = (g²/2) Σ_e l_e² + Σ_v m_v n_v - (1/(2g²)) Σ_p (U_p + U_p†) +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,

is local in the net of the even bounded operators on the vertices and links
(`LGT.FluxMatter.isLocalHop`): a plaquette term on its links, a hopping term on its link and the two
ends. The Jordan–Wigner strings of the hopping terms, which are long on a lattice of dimension
greater than one, do not spoil this, since the terms are even in the fermions.

Hence the dynamics of local observables can be simulated with the same finite number of levels for
every link, whatever the size of the lattice. Let every vertex and every link belong to at most `n`
terms, let the plaquettes have at most `q ≥ 3` links, let `|t_e| ≤ κ`, and let `u(t)` solve the
Schrödinger equation, starting from a state with `|l_e| < a`, `a ≥ 2`. A simulator with the levels
`|l_e| < a + D + 1`, whose terms have errors of norm at most `δ`, even in the fermions but possibly
breaking the gauge invariance, reproduces the expectation value at the time `t` of an even bounded
operator `O` on a set `Y` of vertices and links up to `‖O‖ ‖u(0)‖²` times

`2 √(2|Y|) e^{w - D} + |t| n |Y| (8 J √q e^{2 (qn)³ (J + δ) |t| + (w - D)/2}
  + 2 δ e^{2 (qn)² (J + δ) |t|})`, `J = 1/g² + 2κ`, `w = sinh(1) q n J |t|`

(`LGT.FluxMatter.norm_local_observable_sub_le`). Neither the size of the lattice nor the masses
enter.

The same holds for a digital simulation with one gate for every plaquette and every link: the number
of levels and the number of steps for a given accuracy do not depend on the size of the lattice
(`LGT.FluxMatter.norm_local_observable_sub_circuit_le_of_register`).

Source of the Hamiltonian: arXiv:1503.02312, lines 450–530 and 1960–2010. The bound is the library's
own; see `LGTLean/Reduction/LocalTruncation.lean` for its relation to the literature.

## Main definitions

* `LGT.FluxMatter.coord` — the occupations and fluxes as integer-valued coordinates.
* `LGT.FluxMatter.matterTermSupport` — the vertices and links of a term.

## Main results

* `LGT.FluxMatter.hop_mem_matterRegion` — the hopping terms are even local operators.
* `LGT.FluxMatter.isLocalHop` — the Hamiltonian is local.
* `LGT.FluxMatter.norm_local_observable_sub_le` — **local observables of a truncated and noisy
  simulator**.
* `LGT.FluxMatter.norm_local_observable_sub_le_of_register` — the number of levels for a given
  accuracy.
* `LGT.FluxMatter.norm_local_observable_sub_circuit_le_of_register` — **the number of levels and of
  steps of a digital simulation**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxMatter

open Finset FluxTail HardCoreBoson ManyBody UniformTrotter
open LGT.PeriodicAverage (flow)

variable {V E : Type*} [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq E]

/-! ### The hopping of a fermion is an even local operator -/

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
/-- Exchanging two different occupations flips both. -/
theorem swapOcc_eq_flipSet {x y : V} {occ : V → Bool} (h : occ x ≠ occ y) :
    swapOcc x y occ = flipSet {x, y} occ := by
  have hxy : x ≠ y := fun h1 ↦ h (h1 ▸ rfl)
  funext v
  by_cases h1 : v = x
  · subst h1
    have : occ y = !occ v := by cases h2 : occ v <;> cases h3 : occ y <;> simp_all
    simp [swapOcc, flipSet, this]
  · by_cases h2 : v = y
    · subst h2
      have : occ x = !occ v := by cases h2 : occ v <;> cases h3 : occ x <;> simp_all
      simp [swapOcc, flipSet, this]
    · simp [swapOcc, flipSet, h1, h2, Equiv.swap_apply_of_ne_of_ne]

omit [Fintype V] [LinearOrder V] [DecidableEq E] in
theorem swapOcc_flipSet {x y v : V} (hx : v ≠ x) (hy : v ≠ y) (occ : V → Bool) :
    swapOcc x y (flipSet {v} occ) = flipSet {v} (swapOcc x y occ) := by
  funext w
  have h1 : Equiv.swap x y w = v ↔ w = v := by
    rw [← Equiv.swap_apply_of_ne_of_ne hx hy, (Equiv.swap x y).injective.eq_iff,
      Equiv.swap_apply_of_ne_of_ne hx hy]
  simp [swapOcc, flipSet, h1]

omit [DecidableEq E] in
/-- The sign of a string of a vertex away from a hop, against the sign of the hop. -/
theorem hopAmp_mul_hopSign_flipSet {x y v : V} (hxy : x ≠ y) (hx : v ≠ x) (hy : v ≠ y)
    (occ : V → Bool) :
    paritySign ℂ (before v) occ *
        (hopAmp ℂ x y (flipSet {v} occ) * hopSign x y (flipSet {v} occ)) =
      hopAmp ℂ x y occ * hopSign x y occ * paritySign ℂ (before v) (swapOcc x y occ) := by
  have hx' : flipSet {v} occ x = occ x := by simp [flipSet, hx.symm]
  have hy' : flipSet {v} occ y = occ y := by simp [flipSet, hy.symm]
  by_cases h1 : occ y = true
  · by_cases h2 : occ x = true
    · simp [hopAmp, hx', h2]
    · have h2' : occ x = false := by simpa using h2
      have hne : occ x ≠ occ y := by rw [h1, h2']; decide
      have h3 : hopCfg x y occ = flipSet {x, y} occ := by
        rw [hopCfg_eq_swapOcc hxy h1 h2', swapOcc_eq_flipSet hne]
      have h4 : hopCfg x y (flipSet {v} occ) = flipSet {v} (flipSet {x, y} occ) := by
        rw [hopCfg_eq_swapOcc hxy (by rw [hy', h1]) (by rw [hx', h2']), swapOcc_flipSet hx hy,
          swapOcc_eq_flipSet hne]
      rw [hopSign, hopSign, h3, h4, swapOcc_eq_flipSet hne, paritySign_flipSet (before x) {v},
        paritySign_flipSet (before y) {v}, paritySign_flipSet (before v) {x, y}]
      have h5 : (if v ∈ before x then (-1 : ℂ) else 1) * (if v ∈ before y then -1 else 1) =
          (if x ∈ before v then -1 else 1) * if y ∈ before v then -1 else 1 := by
        rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with h' | h' <;>
          simp [h, h', h.not_gt, h'.not_gt]
      have h6 : hopAmp ℂ x y (flipSet {v} occ) = hopAmp ℂ x y occ := by
        rw [hopAmp, hopAmp, hx', hy']
      rw [h6, prod_singleton, prod_singleton, prod_pair hxy]
      linear_combination (paritySign ℂ (before v) occ * hopAmp ℂ x y occ *
        paritySign ℂ (before x) (flipSet {x, y} occ) * paritySign ℂ (before y) occ) * h5
  · simp [hopAmp, hy', h1]

/-! ### The Hamiltonian -/

variable [Fintype E] {Λ : Lattice V E} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {m : V → ℝ} {t : E → ℂ}

/-- **The occupations and the fluxes as integer-valued coordinates.** -/
def coord : V ⊕ E → (V → Bool) × (E → ℤ) → ℤ :=
  Sum.elim (fun v x ↦ occNum x.1 v) fun e x ↦ x.2 e

/-- The energies of the vertices and the links. -/
def coordEnergy (g : ℝ) (m : V → ℝ) : V ⊕ E → ℤ → ℝ :=
  Sum.elim (fun v z ↦ m v * z) fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2

/-- **The vertices and links of a term**: the links of a plaquette; the link of a hop and its
ends. -/
def matterTermSupport (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E → Finset (V ⊕ E) :=
  Sum.elim (fun p ↦ (univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).map .inr)
    fun e ↦ {.inl (Λ.src e), .inl (Λ.dst e), .inr e}

omit [Fintype P] in
theorem plaquette_mem (p : P) :
    hop (hopData Λ plaq g m t) (.inl p) ∈ matterRegion (matterTermSupport plaq (.inl p)) := by
  have hflow : ∀ e,
    Sum.inr e ∉ matterTermSupport plaq (.inl p) → (plaq p).2.flow e = 0 := fun e he ↦ by
    simpa [matterTermSupport] using he
  have happ : ∀ (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) x,
      hop (hopData Λ plaq g m t) (.inl p) ψ x = ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) *
        (ψ (x.1, x.2 + (plaq p).2.flow) + ψ (x.1, x.2 + -(plaq p).2.flow)) := fun ψ x ↦ by
    rw [FluxTail.hop_apply]
    change ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * ψ (x.1, x.2 + (plaq p).2.flow) +
      conj ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * ψ (x.1, x.2 + -(plaq p).2.flow) = _
    rw [Complex.conj_ofReal, mul_add]
  refine mem_matterRegion.2 ⟨fun G C hG h ↦ ?_, fun v _ ↦ ?_, fun v _ ↦ ?_, ?_⟩ <;>
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  · change mulOp G C hG (hop (hopData Λ plaq g m t) (.inl p) ψ) x = hop (hopData Λ plaq g m t) (.inl p) (mulOp G C hG ψ) x
    rw [mulOp_apply, happ, happ, mulOp_apply, mulOp_apply,
      h (x.1, x.2 + (plaq p).2.flow) x ⟨fun _ _ ↦ rfl, fun e he ↦ by simp [hflow e he]⟩,
      h (x.1, x.2 + -(plaq p).2.flow) x ⟨fun _ _ ↦ rfl, fun e he ↦ by simp [hflow e he]⟩]
    ring
  · change shift v (hop (hopData Λ plaq g m t) (.inl p) ψ) x = hop (hopData Λ plaq g m t) (.inl p) (shift v ψ) x
    rw [shift_apply, happ, happ, shift_apply, shift_apply]
    change _ * (ψ (x.1, x.2 + v + _) + ψ (x.1, x.2 + v + _)) =
      _ * (ψ (x.1, x.2 + _ + v) + ψ (x.1, x.2 + _ + v))
    rw [add_right_comm, add_right_comm x.2 v]
  · change majorana v (hop (hopData Λ plaq g m t) (.inl p) ψ) x = hop (hopData Λ plaq g m t) (.inl p) (majorana v ψ) x
    rw [majorana_apply, happ, happ, majorana_apply, majorana_apply]
    simp only [flipPerm_apply]
    ring
  · change parityOp (hop (hopData Λ plaq g m t) (.inl p) ψ) x = hop (hopData Λ plaq g m t) (.inl p) (parityOp ψ) x
    rw [parityOp, mulOp_apply, happ, happ, mulOp_apply, mulOp_apply]
    ring

omit [Fintype P] in
theorem hopping_mem (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (e : E) :
    hop (hopData Λ plaq g m t) (.inr e) ∈ matterRegion (matterTermSupport plaq (.inr e)) := by
  set A := hopOp ((hopData Λ plaq g m t).coeff (.inr e))
    ((hopData Λ plaq g m t).norm_coeff_le (.inr e)) ((hopData Λ plaq g m t).perm (.inr e)) with hA
  suffices h : A ∈ matterRegion (matterTermSupport plaq (.inr e)) from
    add_mem h (star_mem_matterRegion h)
  have happ : ∀ (ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)) x, A ψ x =
      t e * (hopAmp ℂ (Λ.dst e) (Λ.src e) x.1 * hopSign (Λ.dst e) (Λ.src e) x.1) *
        ψ (hopPerm (Λ.src e) (Λ.dst e) e x) := fun ψ x ↦ rfl
  refine mem_matterRegion.2 ⟨fun G C hG h ↦ ?_, fun v _ ↦ ?_, fun v hv ↦ ?_, ?_⟩ <;>
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  · change mulOp G C hG (A ψ) x = A (mulOp G C hG ψ) x
    have h1 : G (hopPerm (Λ.src e) (Λ.dst e) e x) = G x := h _ _ ⟨fun v hv ↦ by
        simp only [matterTermSupport, Sum.elim_inr, mem_insert, mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false, not_or] at hv
        rw [hopPerm_apply]
        simp [swapOcc, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2], fun e' he' ↦ by
        simp only [matterTermSupport, Sum.elim_inr, mem_insert, mem_singleton, Sum.inr.injEq,
          reduceCtorEq, false_or] at he'
        rw [hopPerm_apply]
        simp [he']⟩
    rw [mulOp_apply, happ, happ, mulOp_apply, h1]
    ring
  · change shift v (A ψ) x = A (shift v ψ) x
    rw [shift_apply, happ, happ, shift_apply]
    have h1 : hopPerm (Λ.src e) (Λ.dst e) e (translate v x) =
        translate v (hopPerm (Λ.src e) (Λ.dst e) e x) :=
      Prod.ext rfl (add_right_comm x.2 v _)
    rw [h1]
    rfl
  · change majorana v (A ψ) x = A (majorana v ψ) x
    simp only [matterTermSupport, Sum.elim_inr, mem_insert, mem_singleton, Sum.inl.injEq,
      reduceCtorEq, or_false, not_or] at hv
    have h1 : hopPerm (Λ.src e) (Λ.dst e) e (flipPerm {v} x) =
        flipPerm {v} (hopPerm (Λ.src e) (Λ.dst e) e x) := by
      refine Prod.ext (swapOcc_flipSet hv.1 hv.2 x.1) ?_
      change x.2 + Pi.single e (occNum (flipSet {v} x.1) (Λ.dst e) -
        occNum (flipSet {v} x.1) (Λ.src e)) = x.2 + Pi.single e _
      simp [occNum, flipSet, Ne.symm hv.1, Ne.symm hv.2]
    have h2 := hopAmp_mul_hopSign_flipSet (hΛ e).symm hv.2 hv.1 x.1
    have h3 : swapOcc (Λ.dst e) (Λ.src e) x.1 = swapOcc (Λ.src e) (Λ.dst e) x.1 := by
      rw [swapOcc, swapOcc, Equiv.swap_comm]
    rw [h3] at h2
    rw [majorana_apply, happ, happ, majorana_apply, h1]
    simp only [flipPerm_apply, hopPerm_apply]
    linear_combination (t e * ψ (flipSet {v} (swapOcc (Λ.src e) (Λ.dst e) x.1),
      x.2 + Pi.single e (occNum x.1 (Λ.dst e) - occNum x.1 (Λ.src e)))) * h2
  · change parityOp (A ψ) x = A (parityOp ψ) x
    have h1 : paritySign ℝ univ (swapOcc (Λ.src e) (Λ.dst e) x.1) = paritySign ℝ univ x.1 :=
      Equiv.prod_comp (Equiv.swap (Λ.src e) (Λ.dst e)) fun v ↦ if x.1 v then (-1 : ℝ) else 1
    rw [parityOp, mulOp_apply, happ, happ, mulOp_apply]
    simp only [hopPerm_apply, h1]
    ring

omit [Fintype P] in
/-- **The Hamiltonian of `U(1)` gauge theory with fermions is local** in the net of the even bounded
operators on the vertices and links, on every finite lattice without self-loops. -/
theorem isLocalHop (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) :
    IsLocalHop (matterNet V E) (hopData Λ plaq g m t) coord (coordEnergy g m)
      (matterTermSupport plaq) where
  diag_eq x := by
    change g ^ 2 / 2 * ∑ e, (x.2 e : ℝ) ^ 2 + ∑ v, m v * (if x.1 v then 1 else 0) = _
    rw [Fintype.sum_sum_type, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    change _ = m v * ((occNum x.1 v : ℤ) : ℝ)
    rw [occNum]
    split_ifs <;> simp
  abs_sub_le k a x := by
    have hocc : ∀ (occ : V → Bool) v w, |occNum occ v - occNum occ w| ≤ 1 := fun occ v w ↦ by
      rw [occNum, occNum]
      split_ifs <;> simp
    rcases k with p | e <;> rcases a with v | e'
    · change |occNum x.1 v - occNum x.1 v| ≤ 1
      simp
    · change |x.2 e' + (plaq p).2.flow e' - x.2 e'| ≤ 1
      rw [add_sub_cancel_left]
      exact hflow p e'
    · exact hocc x.1 _ v
    · change |x.2 e' + (Pi.single e (occNum x.1 (Λ.dst e) - occNum x.1 (Λ.src e)) : E → ℤ) e' -
        x.2 e'| ≤ 1
      rw [add_sub_cancel_left]
      by_cases he : e' = e
      · subst he
        rw [Pi.single_eq_same]
        exact hocc x.1 _ _
      · rw [Pi.single_eq_of_ne he]
        simp
  eq_of_notMem k a ha x := by
    rcases k with p | e <;> rcases a with v | e'
    · rfl
    · change x.2 e' + (plaq p).2.flow e' = x.2 e'
      have : (plaq p).2.flow e' = 0 := by simpa [matterTermSupport] using ha
      rw [this, add_zero]
    · simp only [matterTermSupport, Sum.elim_inr, mem_insert, mem_singleton, Sum.inl.injEq,
        reduceCtorEq, or_false, not_or] at ha
      change occNum x.1 (Equiv.swap (Λ.src e) (Λ.dst e) v) = occNum x.1 v
      rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
    · simp only [matterTermSupport, Sum.elim_inr, mem_insert, mem_singleton, Sum.inr.injEq,
        reduceCtorEq, false_or] at ha
      change x.2 e' + (Pi.single e _ : E → ℤ) e' = x.2 e'
      rw [Pi.single_eq_of_ne ha, add_zero]
  mulOp_mem Y G C hG h := by
    refine mem_matterRegion.2 ⟨fun G' C' hG' _ ↦ commute_mulOp _ _ _ _, fun v hv ↦ ?_,
      fun v hv ↦ ?_, commute_mulOp _ _ _ _⟩ <;>
      refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
    · change shift v (mulOp G C hG ψ) x = mulOp G C hG (shift v ψ) x
      rw [shift_apply, mulOp_apply, mulOp_apply, shift_apply, h (translate v x) x]
      rintro (w | e) ha
      · rfl
      · change x.2 e + v e = x.2 e
        rw [hv e ha, add_zero]
    · change majorana v (mulOp G C hG ψ) x = mulOp G C hG (majorana v ψ) x
      rw [majorana_apply, mulOp_apply, mulOp_apply, majorana_apply, h (flipPerm {v} x) x]
      · ring
      · rintro (w | e) ha
        · have hw : w ≠ v := fun h ↦ hv (h ▸ ha)
          change occNum (flipSet {v} x.1) w = occNum x.1 w
          simp [occNum, flipSet, hw]
        · rfl
  hop_mem k := by
    rcases k with p | e
    · exact plaquette_mem p
    · exact hopping_mem hΛ e

/-! ### Local observables -/

omit [Fintype P] [Fintype V] [LinearOrder V] in
theorem card_matterTermSupport_le {q : ℕ} (hq3 : 3 ≤ q) (hq : ∀ p,
(plaq p).2.length ≤ q) (k : P ⊕ E) :
    (matterTermSupport plaq k).card ≤ q := by
  rcases k with p | e
  · change (map _ _).card ≤ q
    rw [card_map]
    have h1 : ((univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card : ℤ) ≤
        ∑ e, |(plaq p).2.flow e| := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine (sum_le_sum fun e he ↦ ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ abs_nonneg _)
      exact_mod_cast Int.one_le_abs (mem_filter.1 he).2
    have h2 : ((univ.filter fun e ↦ (plaq p).2.flow e ≠ 0).card : ℤ) ≤ q :=
      h1.trans (((plaq p).2.sum_abs_flow_le_length).trans (by exact_mod_cast hq p))
    exact_mod_cast h2
  · exact card_le_three.trans hq3

omit [Fintype P] in
theorem two_mul_bound_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ) (k : P ⊕ E) :
    2 * |(hopData Λ plaq g m t).bound k| ≤ 1 / g ^ 2 + 2 * κ := by
  have h0 : 0 ≤ 1 / g ^ 2 := by positivity
  rcases k with p | e
  · have h1 : 2 * |(g ^ 2)⁻¹ / 2| = 1 / g ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      ring
    change 2 * |(g ^ 2)⁻¹ / 2| ≤ _
    linarith
  · change 2 * |‖t e‖| ≤ _
    rw [abs_norm]
    linarith [hκ e]

omit [DecidableEq V] [Fintype V] [LinearOrder V] [DecidableEq E] [Fintype E] in
/-- A state with `|l_e| < a`, `a ≥ 2`, is supported on small coordinates. -/
theorem eq_zero_of_le_abs_coord {ψ : ℓ²((V → Bool) × (E → ℤ), ℂ)} {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ e x, (a : ℤ) ≤ |x.2 e| → ψ x = 0) (b : V ⊕ E) (x : (V → Bool) × (E → ℤ))
    (hb : (a : ℤ) ≤ |coord b x|) : ψ x = 0 := by
  rcases b with v | e
  · exfalso
    have h1 : |coord (.inl v) x| ≤ 1 := by
      change |occNum x.1 v| ≤ 1
      rw [occNum]
      split_ifs <;> simp
    have h2 : (2 : ℤ) ≤ a := by exact_mod_cast ha
    omega
  · exact h0 e x hb

/-- **Local observables of a truncated and noisy simulator of `U(1)` gauge theory with fermions.**
Let `u' = -i H u` for the Kogut–Susskind Hamiltonian with one fermionic mode on every vertex of a
finite lattice, with no truncation of the fluxes, let `u(0)` be supported on `|l_e| < a`, `a ≥ 2`,
let every vertex and every link belong to at most `n` terms, let the plaquettes have at most `q ≥ 3`
links and pass each link at most once, and let `|t_e| ≤ κ`. Let `T` be the simulator with the levels
`|l_e| < a + D + 1` and errors `N_k` of the terms, even self-adjoint operators on the vertices and
links of the term with `‖N_k‖ ≤ δ`. Then for every even bounded operator `O` on the vertices and
links of `Y`, with `J = 1/g² + 2κ` and `w = sinh(1) q n J |t|`,

`|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O_M e^{-itT} u(0)⟩| ≤ ‖O‖ ‖u(0)‖² (2 √(2|Y|) e^{w - D} +
  |t| |Y| n (8 J √q e^{2 (qn)³ (J + δ) |t| + (w - D)/2} + 2 δ e^{2 (qn)² (J + δ) |t|}))`.

Neither the size of the lattice nor the masses enter. -/
theorem norm_local_observable_sub_le (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n q : ℕ}
    (hn : ∀ b, (univ.filter fun k ↦ b ∈ matterTermSupport plaq k).card ≤ n) (hq3 : 3 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    {N : P ⊕ E → ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hN : ∀ k, N k ∈ (matterNet V E).region (matterTermSupport plaq k))
    (hNs : ∀ k, IsSelfAdjoint (N k)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ k, ‖N k‖ ≤ δ)
    {u h : ℝ → ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hu : ∀ s, HasDerivAt u (-Complex.I • h s) s)
    (hh : ∀ s x, h s x = (hopData Λ plaq g m t).act (u s) x) {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ e x, (a : ℤ) ≤ |x.2 e| → u 0 x = 0) (D : ℕ) {Y : Finset (V ⊕ E)}
    {O : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hO : O ∈ (matterNet V E).region Y) (s : ℝ) :
    ‖inner ℂ (u s) (O (u s)) - inner ℂ (u 0)
        (flow (simulator (isLocalHop (g := g) (m := m) (t := t) hΛ hflow) hN
            (a + D + 1)) s
          (cut (localBox coord Y (a + D + 1)) * O * cut (localBox coord Y (a + D + 1))) (u 0))‖ ≤
      ‖O‖ * ‖u 0‖ ^ 2 *
        (2 * √(2 * Y.card) * Real.exp (Real.sinh 1 * (q * n) * (1 / g ^ 2 + 2 * κ) * |s| - D) +
          |s| * (Y.card * n) *
            (8 * (1 / g ^ 2 + 2 * κ) * √q *
                Real.exp (2 * (q * n) ^ 3 * (1 / g ^ 2 + 2 * κ + δ) * |s| +
                  (Real.sinh 1 * (q * n) * (1 / g ^ 2 + 2 * κ) * |s| - D) / 2) +
              2 * δ * Real.exp (2 * (q * n) ^ 2 * (1 / g ^ 2 + 2 * κ + δ) * |s|))) :=
  norm_local_observable_sub_le_of_sparse (isLocalHop hΛ hflow) hN hNs
    (two_mul_bound_le hκ0 hκ) hδ0 (by positivity) hδ hn (card_matterTermSupport_le hq3 hq) hu hh
    (eq_zero_of_le_abs_coord ha h0) D hO s

/-- **The number of levels for a given accuracy does not depend on the volume.** In the situation of
`LGT.FluxMatter.norm_local_observable_sub_le` without errors of the terms, let `ε > 0` and

`D ≥ (4 (qn)³ + 2 qn) J |t| + 2 log(1 + c/ε)`, `c = 2 √(2|Y|) + 8 |Y| n √q J |t|`.

Then the simulator with the levels `|l_e| < a + D + 1` for every link reproduces the expectation
value of `O` up to `ε ‖O‖ ‖u(0)‖²`. -/
theorem norm_local_observable_sub_le_of_register (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n q : ℕ}
    (hn : ∀ b, (univ.filter fun k ↦ b ∈ matterTermSupport plaq k).card ≤ n) (hq3 : 3 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    {u h : ℝ → ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hu : ∀ s, HasDerivAt u (-Complex.I • h s) s)
    (hh : ∀ s x, h s x = (hopData Λ plaq g m t).act (u s) x) {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ e x, (a : ℤ) ≤ |x.2 e| → u 0 x = 0) {Y : Finset (V ⊕ E)}
    {O : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hO : O ∈ (matterNet V E).region Y) (s : ℝ) {ε : ℝ} (hε : 0 < ε) {D : ℕ}
    (hD : (4 * (q * n) ^ 3 + 2 * (q * n)) * ((1 / g ^ 2 + 2 * κ) * |s|) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * n) * √q * ((1 / g ^ 2 + 2 * κ) * |s|)) / ε) ≤ D) :
    ‖inner ℂ (u s) (O (u s)) - inner ℂ (u 0)
        (flow (simulator (isLocalHop (g := g) (m := m) (t := t) hΛ hflow)
            (N := fun _ ↦ 0) (fun _ ↦ zero_mem _) (a + D + 1)) s
          (cut (localBox coord Y (a + D + 1)) * O * cut (localBox coord Y (a + D + 1))) (u 0))‖ ≤
      ε * (‖O‖ * ‖u 0‖ ^ 2) :=
  FluxTail.norm_local_observable_sub_le_of_register (isLocalHop hΛ hflow)
    (two_mul_bound_le hκ0 hκ) (by positivity) hn (card_matterTermSupport_le hq3 hq) hu hh
    (eq_zero_of_le_abs_coord ha h0) hO s hε hD

/-! ### Digital simulation -/

/-- **One step of the circuit for `U(1)` gauge theory with fermions** on the registers `|l_e| < M`:
the electric phase of every link and the mass phase of every vertex, and one gate
`e^{-iτ P_k h_k P_k}` for every plaquette and every hopping term, in the order of the list `l`. -/
def localCircuit (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ) (m : V → ℝ) (t : E → ℂ)
    (M : ℕ) (l : List (P ⊕ E)) (τ : ℝ) :
    ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ) :=
  circuit (hopData Λ plaq g m t) coord (coordEnergy g m) (matterTermSupport plaq) M l τ

/-- **The digital simulation of a local observable of `U(1)` gauge theory with fermions: the number
of levels of a link and the number of steps do not depend on the volume.** In the situation of
`LGT.FluxMatter.norm_local_observable_sub_le` without errors of the terms, let `|m_v| ≤ μ`, and for
`s ≥ 0` and `ε > 0` let

`D ≥ (4 (qn)³ + 2 qn) J s + 2 log(1 + c/ε)`, `c = 2 √(2|Y|) + 8 n |Y| √q J s`, and
`r ≥ s² |Y| n (4 q n J² + J q (g² M + μ)) e^{4 (qn)² J s} / ε`, `r ≥ 1`, `M = a + D + 1`.

Then `r` steps of the circuit on the registers `|l_e| < M`, with the plaquette and hopping gates in
any order, reproduce the expectation value of an even bounded operator `O` on the vertices and links
of `Y` at the time `s` up to `2 ε ‖O‖ ‖u(0)‖²`. The gates are local in the fermions; in the
Jordan–Wigner representation a hopping gate carries the string between the two ends of the link. -/
theorem norm_local_observable_sub_circuit_le_of_register (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n q : ℕ}
    (hn : ∀ b, (univ.filter fun k ↦ b ∈ matterTermSupport plaq k).card ≤ n) (hq3 : 3 ≤ q)
    (hq : ∀ p, (plaq p).2.length ≤ q) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ e, ‖t e‖ ≤ κ)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ v, |m v| ≤ μ) {u h : ℝ → ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hu : ∀ s, HasDerivAt u (-Complex.I • h s) s)
    (hh : ∀ s x, h s x = (hopData Λ plaq g m t).act (u s) x) {a : ℕ} (ha : 2 ≤ a)
    (h0 : ∀ e x, (a : ℤ) ≤ |x.2 e| → u 0 x = 0) {Y : Finset (V ⊕ E)}
    {O : ℓ²((V → Bool) × (E → ℤ), ℂ) →L[ℂ] ℓ²((V → Bool) × (E → ℤ), ℂ)}
    (hO : O ∈ (matterNet V E).region Y) {l : List (P ⊕ E)} (hl : l.Nodup) (hl' : ∀ k, k ∈ l)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) {D : ℕ}
    (hD : (4 * (q * n) ^ 3 + 2 * (q * n)) * ((1 / g ^ 2 + 2 * κ) * s) + 2 * Real.log
      (1 + (2 * √(2 * Y.card) + 8 * (Y.card * n) * √q * ((1 / g ^ 2 + 2 * κ) * s)) / ε) ≤ D)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : s ^ 2 * (Y.card * n) * (4 * (q * n) * (1 / g ^ 2 + 2 * κ) ^ 2 +
      (1 / g ^ 2 + 2 * κ) * (q * (g ^ 2 * (a + D + 1 : ℕ) + μ))) *
        Real.exp (4 * (q * n) ^ 2 * (1 / g ^ 2 + 2 * κ) * s) / ε ≤ r) :
    ‖inner ℂ (u s) (O (u s)) -
        inner ℂ ((localCircuit Λ plaq g m t (a + D + 1) l (s / r) ^ r) (u 0))
          ((cut (localBox coord Y (a + D + 1)) * O * cut (localBox coord Y (a + D + 1)))
            ((localCircuit Λ plaq g m t (a + D + 1) l (s / r) ^ r) (u 0)))‖ ≤
      2 * ε * (‖O‖ * ‖u 0‖ ^ 2) :=
  FluxTail.norm_local_observable_sub_circuit_le_of_register (isLocalHop hΛ hflow)
    (two_mul_bound_le hκ0 hκ) (by positivity) hn (card_matterTermSupport_le hq3 hq) hu hh
    (eq_zero_of_le_abs_coord ha h0) (by positivity) (fun b z z' hz hz' hzz ↦ by
      rcases b with v | e
      · change |m v * (z : ℝ) - m v * z'| ≤ _
        have h1 : |(z : ℝ) - z'| ≤ 1 := by exact_mod_cast hzz
        rw [← mul_sub, abs_mul]
        have h2 : |m v| * |(z : ℝ) - z'| ≤ μ * 1 :=
          mul_le_mul (hμ v) h1 (abs_nonneg _) hμ0
        have h3 : 0 ≤ g ^ 2 * ((a + D + 1 : ℕ) : ℝ) := by positivity
        linarith
      · exact (abs_sq_sub_sq_le g hz hz' hzz).trans (by linarith)) hO hl hl' hs hε hD hr1 hr

end FluxMatter

end LGT
