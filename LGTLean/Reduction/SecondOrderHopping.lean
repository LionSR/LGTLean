/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionScreening

/-!
# The second order of the hopping term on the states without flux

Let `T_e = t_e ψ†_x U_e ψ_y + h.c.` be the hopping term of a link `e = (x, y)` and let `P_e` be a
projection of the link space with

`P U_{ab} P = 0`, `P U_{ab} U_{cd} P = 0`, `P U_{ab} (U†)_{cd} P = δ_{ad} δ_{bc} P / N`,

and the same with `U` and `U†` exchanged. For `SU(N)`, `N ≥ 3`, the projection onto the state of the
link without flux has these properties: they are the integrals `∫ U_{ab} = 0`,
`∫ U_{ab} U_{cd} = 0` and `∫ U_{ab} conj(U_{cd}) = δ_{ac} δ_{bd} / N`
(`LGTLean/Examples/SpecialUnitarySecondOrder.lean`); for `N = 2` the second integral is not zero.
Then `P T_e P = 0` and

`P T_e² P = (|t_e|² / N) (n_x (N - n_y) + n_y (N - n_x)) P`

(`LGT.GaugeSystem.corner_hopTerm_mul_hopTerm`). Here `n_x`, `n_y` are the numbers of fermions at the
ends. No Gauss law is used: the formula holds on all states without flux at `e`, whatever the
colours at the ends and the fluxes of the other links are, and it is diagonal in the numbers of
fermions.

If every state `U_{ab} |0⟩` has the electric energy `E₁`, then the second order of perturbation
theory in the hopping term of `e` is `- P T_e² P / E₁ = - J P + J w_e P` with `J = N |t_e|² / E₁`
and

`w_e = 1 - (n_x (N - n_y) + n_y (N - n_x)) / N²`,

`LGT.wallEnergy`. It vanishes if one end is empty and the other full, and it is at least `1/N` for
all other numbers (`LGT.wallEnergy_eq_zero_iff`, `LGT.inv_le_wallEnergy`). It does not change if
particles and holes are exchanged at both ends (`LGT.wallEnergy_sub_sub`).

This file proves the identity for one link. It does not contain the perturbation theory. The
statements are the library's own.

## Main definitions

* `LGT.GaugeLink.IsFluxFree` — the properties of the projection onto the state without flux.
* `LGT.wallEnergy` — the function `w_e` of the numbers of fermions at the ends.

## Main results

* `LGT.GaugeSystem.corner_hopTerm` — the first order vanishes.
* `LGT.GaugeSystem.corner_hopTerm_mul_hopTerm` — **the second order**.
* `LGT.wallEnergy_eq_zero_iff`, `LGT.inv_le_wallEnergy`, `LGT.wallEnergy_le_one`.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

/-! ### The energy of a wall -/

/-- **The energy of a pair of neighbours**, `1 - (k (N - l) + l (N - k)) / N²`, for `k` and `l`
fermions at the ends of a link, in units of `J = N |t|² / E₁`. -/
def wallEnergy (N k l : ℕ) : ℝ :=
  1 - (k * (N - l) + l * (N - k)) / (N : ℝ) ^ 2

theorem wallEnergy_comm (N k l : ℕ) : wallEnergy N k l = wallEnergy N l k := by
  rw [wallEnergy, wallEnergy, add_comm]

/-- The energy does not change if particles and holes are exchanged at both ends. -/
theorem wallEnergy_sub_sub {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    wallEnergy N (N - k) (N - l) = wallEnergy N k l := by
  rw [wallEnergy, wallEnergy, Nat.cast_sub hk, Nat.cast_sub hl]
  ring

/-- `N² w = k l + (N - k) (N - l)`. -/
theorem sq_mul_wallEnergy {N : ℕ} (hN : N ≠ 0) (k l : ℕ) :
    (N : ℝ) ^ 2 * wallEnergy N k l = k * l + (N - k) * (N - l) := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [wallEnergy]
  field_simp
  ring

/-- The energy vanishes if one end is empty and the other is full. -/
theorem wallEnergy_zero_full {N : ℕ} (hN : N ≠ 0) : wallEnergy N 0 N = 0 := by
  have h : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hN)
  refine (mul_eq_zero.1 ((sq_mul_wallEnergy hN 0 N).trans ?_)).resolve_left h
  simp

/-- **All other pairs of numbers have at least the energy `1/N`.** -/
theorem inv_le_wallEnergy {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N)
    (h : ¬((k = 0 ∧ l = N) ∨ (k = N ∧ l = 0))) : (N : ℝ)⁻¹ ≤ wallEnergy N k l := by
  have hN : N ≠ 0 := by omega
  have h0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le hl
  have h1 : k + k' ≤ k * l + k' * l' := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : 1 ≤ l' := by omega
      nlinarith
    rcases Nat.eq_zero_or_pos k' with rfl | hk1
    · have : 1 ≤ l := by omega
      nlinarith
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · nlinarith
    rcases Nat.eq_zero_or_pos l' with rfl | hl1
    · nlinarith
    nlinarith
  have h2 : ((k + k' : ℕ) : ℝ) ≤ k * l + (((k + k' : ℕ) : ℝ) - k) * (((k + k' : ℕ) : ℝ) - l) := by
    have h3 : ((k + k' : ℕ) : ℝ) - l = l' := by rw [hl']; push_cast; ring
    rw [h3]
    push_cast
    rw [add_sub_cancel_left]
    exact_mod_cast h1
  rw [← sq_mul_wallEnergy hN] at h2
  rw [inv_le_iff_one_le_mul₀ h0]
  nlinarith

/-- **The energy vanishes only if one end is empty and the other is full.** -/
theorem wallEnergy_eq_zero_iff {N k l : ℕ} (hN : N ≠ 0) (hk : k ≤ N) (hl : l ≤ N) :
    wallEnergy N k l = 0 ↔ (k = 0 ∧ l = N) ∨ (k = N ∧ l = 0) := by
  constructor
  · intro h
    by_contra h1
    have h2 := inv_le_wallEnergy hk hl h1
    rw [h] at h2
    exact h2.not_gt (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact wallEnergy_zero_full hN
    · rw [wallEnergy_comm, wallEnergy_zero_full hN]

theorem wallEnergy_nonneg {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) : 0 ≤ wallEnergy N k l := by
  by_cases h : (k = 0 ∧ l = N) ∨ (k = N ∧ l = 0)
  · by_cases hN : N = 0
    · subst hN
      simp [wallEnergy]
    · exact ((wallEnergy_eq_zero_iff hN hk hl).2 h).ge
  · exact (inv_nonneg.2 N.cast_nonneg).trans (inv_le_wallEnergy hk hl h)

theorem wallEnergy_le_one {N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) : wallEnergy N k l ≤ 1 := by
  have h1 : (0 : ℝ) ≤ N - l := sub_nonneg.2 (by exact_mod_cast hl)
  have h2 : (0 : ℝ) ≤ N - k := sub_nonneg.2 (by exact_mod_cast hk)
  rw [wallEnergy, sub_le_self_iff]
  positivity

/-! ### The projection onto the state without flux -/

section Link

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- **The properties of the projection onto the state of a link without flux** that determine the
second order of the hopping term: the first two moments of the link variable. -/
structure GaugeLink.IsFluxFree (L : GaugeLink D A) (p : A) : Prop where
  mul_self : p * p = p
  U : ∀ a b, p * L.U a b * p = 0
  Urev : ∀ a b, p * L.Urev a b * p = 0
  U_U : ∀ a b c d, p * (L.U a b * L.U c d) * p = 0
  Urev_Urev : ∀ a b c d, p * (L.Urev a b * L.Urev c d) * p = 0
  U_Urev : ∀ a b c d, p * (L.U a b * L.Urev c d) * p =
    if a = d ∧ b = c then (Fintype.card n : ℂ)⁻¹ • p else 0
  Urev_U : ∀ a b c d, p * (L.Urev a b * L.U c d) * p =
    if a = d ∧ b = c then (Fintype.card n : ℂ)⁻¹ • p else 0

end Link

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {M : Type*}
  [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] {e : E} {p : AL e}

/-- A dressed hop with operators of one link. -/
theorem dressedHop_link (x y : V) (w : Matrix n n (AL e)) :
    S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y =
      ∑ a, ∑ b, S.linkEmb e (w a b) * (S.jwCreation τ x a * S.jwAnnihilation τ y b) :=
  S.dressedHop_eq_sum τ fun a _ ↦ S.commute_linkEmb_jwCreation e _ x a

private theorem commute_link_pair (q : AL e) (x y : V) (a b : n) :
    Commute (S.linkEmb e q) (S.jwCreation τ x a * S.jwAnnihilation τ y b) :=
  (S.commute_linkEmb_jwCreation e q x a).mul_right (S.commute_linkEmb_jwAnnihilation e q y b)

/-- A dressed hop between two factors `P` is the sum of the elements `P W_{ab} P`. -/
private theorem corner_dressedHop (x y : V) (w : Matrix n n (AL e)) :
    S.linkEmb e p * S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y * S.linkEmb e p =
      ∑ a, ∑ b, S.linkEmb e (p * w a b * p) * (S.jwCreation τ x a * S.jwAnnihilation τ y b) := by
  rw [dressedHop_link]
  simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [mul_assoc, (S.commute_link_pair (τ := τ) p x y a b).eq]

/-- The product of two dressed hops between two factors `P` is the sum of the elements
`P W_{ab} W'_{cd} P`. -/
private theorem corner_dressedHop_mul (x y x' y' : V) (w w' : Matrix n n (AL e)) :
    S.linkEmb e p * (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y *
        S.dressedHop τ x' ((S.linkEmb e).mapMatrix w') y') * S.linkEmb e p =
      ∑ a, ∑ b, ∑ c, ∑ d, S.linkEmb e (p * (w a b * w' c d) * p) *
        (S.jwCreation τ x a * S.jwAnnihilation τ y b *
          (S.jwCreation τ x' c * S.jwAnnihilation τ y' d)) := by
  have key : ∀ P W X W' Y : Module.End ℂ M, Commute W' X → Commute P X → Commute P Y →
      P * (W * X * (W' * Y)) * P = P * (W * W') * P * (X * Y) := fun P W X W' Y h1 h2 h3 ↦ by
    calc _ = P * W * (X * W') * (Y * P) := by noncomm_ring
      _ = P * W * W' * (X * P) * Y := by rw [← h1.eq, ← h3.eq]; noncomm_ring
      _ = _ := by rw [← h2.eq]; noncomm_ring
  rw [dressedHop_link, dressedHop_link]
  simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
  have h : ∀ f : n → n → n → n → Module.End ℂ M,
      ∑ c, ∑ d, ∑ a, ∑ b, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := fun f ↦ by
    calc _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [h]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  exact key _ _ _ _ _ (S.commute_link_pair _ _ _ _ _) (S.commute_link_pair _ _ _ _ _)
    (S.commute_link_pair _ _ _ _ _)

variable (hJ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)

include hJ hc

/-- `Σ_{ab} ψ†_{x a} ψ_{y b} ψ†_{y b} ψ_{x a} = n_x (N - n_y)` for `x ≠ y`. -/
theorem sum_hop_mul_hop_reverse {x y : V} (hxy : x ≠ y) :
    ∑ a, ∑ b, S.jwCreation τ x a * S.jwAnnihilation τ y b *
        (S.jwCreation τ y b * S.jwAnnihilation τ x a) =
      S.matterEmb x (S.matter x).number *
        ((Fintype.card n : ℂ) • 1 - S.matterEmb y (S.matter y).number) := by
  have h1 : ∀ a b, S.jwCreation τ x a * S.jwAnnihilation τ y b *
      (S.jwCreation τ y b * S.jwAnnihilation τ x a) =
        S.jwCreation τ x a * S.jwAnnihilation τ x a *
          (1 - S.jwCreation τ y b * S.jwAnnihilation τ y b) := fun a b ↦ by
    have h2 : S.jwAnnihilation τ y b * S.jwCreation τ y b =
        1 - S.jwCreation τ y b * S.jwAnnihilation τ y b := by
      rw [eq_sub_iff_add_eq, S.jwAnnihilation_jwCreation hJ hc]
      simp
    have h3 : S.jwAnnihilation τ y b * S.jwAnnihilation τ x a =
        -(S.jwAnnihilation τ x a * S.jwAnnihilation τ y b) :=
      eq_neg_of_add_eq_zero_left (S.jwAnnihilation_anticomm hJ hc y x b a)
    have h4 : S.jwCreation τ y b * S.jwAnnihilation τ x a =
        -(S.jwAnnihilation τ x a * S.jwCreation τ y b) := by
      refine eq_neg_of_add_eq_zero_right ?_
      rw [S.jwAnnihilation_jwCreation hJ hc, ite_eq_right fun h ↦ hxy h.1]
    calc _ = S.jwCreation τ x a * (S.jwAnnihilation τ y b *
          (S.jwCreation τ y b * S.jwAnnihilation τ x a)) := by noncomm_ring
      _ = -(S.jwCreation τ x a * (S.jwAnnihilation τ y b * S.jwAnnihilation τ x a) *
          S.jwCreation τ y b) := by rw [h4]; noncomm_ring
      _ = S.jwCreation τ x a * S.jwAnnihilation τ x a *
          (S.jwAnnihilation τ y b * S.jwCreation τ y b) := by rw [h3]; noncomm_ring
      _ = _ := by rw [h2]
  have h5 : ∀ v, S.matterEmb v (S.matter v).number =
      ∑ a, S.jwCreation τ v a * S.jwAnnihilation τ v a := fun v ↦ by
    rw [matterEmb_number_eq_dressedHop hJ, dressedHop, one_mulVec, dotProduct]
  simp only [h1]
  rw [h5, h5, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]

/-- A hop and its reverse between two factors `P`. -/
private theorem corner_hop_mul_reverse {x y : V} (hxy : x ≠ y) {w w' : Matrix n n (AL e)}
    (h : ∀ a b c d, p * (w a b * w' c d) * p =
      if a = d ∧ b = c then (Fintype.card n : ℂ)⁻¹ • p else 0) :
    S.linkEmb e p * (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y *
        S.dressedHop τ y ((S.linkEmb e).mapMatrix w') x) * S.linkEmb e p =
      (Fintype.card n : ℂ)⁻¹ • (S.linkEmb e p * (S.matterEmb x (S.matter x).number *
        ((Fintype.card n : ℂ) • 1 - S.matterEmb y (S.matter y).number))) := by
  rw [corner_dressedHop_mul, ← S.sum_hop_mul_hop_reverse hJ hc hxy, Finset.mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single b (fun c _ hcb ↦ Finset.sum_eq_zero fun d _ ↦ by
      rw [h, ite_eq_right fun h' ↦ hcb h'.2.symm, map_zero, zero_mul]) (by simp),
    Finset.sum_eq_single a (fun d _ hda ↦ by
      rw [h, ite_eq_right fun h' ↦ hda h'.1.symm, map_zero, zero_mul]) (by simp),
    h, ite_eq_left ⟨rfl, rfl⟩, map_smul, smul_mul_assoc]

omit hJ hc in
/-- The hopping term of a link as two dressed hops. -/
theorem hopTerm_eq_dressedHop (t : E → ℂ) (e : E) : S.hopTerm τ t e =
    t e • S.dressedHop τ (Λ.src e) ((S.linkEmb e).mapMatrix (S.link e).U) (Λ.dst e) +
      star (t e) •
        S.dressedHop τ (Λ.dst e) ((S.linkEmb e).mapMatrix (S.link e).Urev) (Λ.src e) := by
  rw [hopTerm, fermionHopping_eq_dressedHop, fermionHopping_eq_dressedHop, wilsonLine_forward,
    wilsonLine_backward, wilsonLine_nil, wilsonLine_nil, mul_one, mul_one]
  rfl

omit hJ hc in
/-- **The hopping term has no elements between the states without flux.** -/
theorem corner_hopTerm (hp : (S.link e).IsFluxFree p) (t : E → ℂ) :
    S.linkEmb e p * S.hopTerm τ t e * S.linkEmb e p = 0 := by
  rw [hopTerm_eq_dressedHop, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, corner_dressedHop, corner_dressedHop]
  simp [hp.U, hp.Urev]

/-- **The second order of the hopping term on the states without flux**:
`P T_e² P = (|t_e|² / N) (n_x (N - n_y) + n_y (N - n_x)) P` for a link `e = (x, y)` with different
ends and the numbers `n_x`, `n_y` of fermions at its ends. The colours at the ends and the other
links are arbitrary. -/
theorem corner_hopTerm_mul_hopTerm (hp : (S.link e).IsFluxFree p) (he : Λ.src e ≠ Λ.dst e)
    (t : E → ℂ) :
    S.linkEmb e p * (S.hopTerm τ t e * S.hopTerm τ t e) * S.linkEmb e p =
      ((‖t e‖ ^ 2 / Fintype.card n : ℝ) : ℂ) • (S.linkEmb e p *
        (S.matterEmb (Λ.src e) (S.matter (Λ.src e)).number *
            ((Fintype.card n : ℂ) • 1 - S.matterEmb (Λ.dst e) (S.matter (Λ.dst e)).number) +
          S.matterEmb (Λ.dst e) (S.matter (Λ.dst e)).number *
            ((Fintype.card n : ℂ) • 1 - S.matterEmb (Λ.src e) (S.matter (Λ.src e)).number))) := by
  have h1 := S.corner_hop_mul_reverse hJ hc he hp.U_Urev
  have h2 := S.corner_hop_mul_reverse hJ hc he.symm hp.Urev_U
  have h3 : S.linkEmb e p * (S.dressedHop τ (Λ.src e) ((S.linkEmb e).mapMatrix (S.link e).U)
      (Λ.dst e) * S.dressedHop τ (Λ.src e) ((S.linkEmb e).mapMatrix (S.link e).U) (Λ.dst e)) *
        S.linkEmb e p = 0 := by
    rw [corner_dressedHop_mul]
    simp [hp.U_U]
  have h4 : S.linkEmb e p * (S.dressedHop τ (Λ.dst e) ((S.linkEmb e).mapMatrix (S.link e).Urev)
      (Λ.src e) * S.dressedHop τ (Λ.dst e) ((S.linkEmb e).mapMatrix (S.link e).Urev) (Λ.src e)) *
        S.linkEmb e p = 0 := by
    rw [corner_dressedHop_mul]
    simp [hp.Urev_Urev]
  have h5 : t e * star (t e) = (‖t e‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [hopTerm_eq_dressedHop]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]
  have h6 : (‖t e‖ ^ 2 / Fintype.card n : ℝ) = t e * star (t e) * (Fintype.card n : ℂ)⁻¹ := by
    rw [h5]
    push_cast
    rw [div_eq_mul_inv]
  rw [h6]
  module

/-- **The second order in terms of the energy of a wall**: on a state `Ψ` without flux at `e`, with
`k` and `l` fermions at the ends of `e`, `P T_e² Ψ = |t_e|² N (1 - w(k, l)) Ψ`. The largest value
`|t_e|² N` belongs to an empty and a full end. -/
theorem corner_hopTerm_mul_hopTerm_apply (hp : (S.link e).IsFluxFree p) (he : Λ.src e ≠ Λ.dst e)
    (t : E → ℂ) {Ψ : M} {k l : ℕ} (hΨ : S.linkEmb e p Ψ = Ψ)
    (hk : S.matterEmb (Λ.src e) (S.matter (Λ.src e)).number Ψ = (k : ℂ) • Ψ)
    (hl : S.matterEmb (Λ.dst e) (S.matter (Λ.dst e)).number Ψ = (l : ℂ) • Ψ)
    (hN : Fintype.card n ≠ 0) :
    S.linkEmb e p (S.hopTerm τ t e (S.hopTerm τ t e Ψ)) =
      ((‖t e‖ ^ 2 * Fintype.card n * (1 - wallEnergy (Fintype.card n) k l) : ℝ) : ℂ) • Ψ := by
  have h := LinearMap.congr_fun (S.corner_hopTerm_mul_hopTerm hJ hc hp he t) Ψ
  simp only [mul_apply_eq_comp, hΨ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    one_apply_eq_self, hk, hl, map_add, map_sub, map_smul] at h
  have h0 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [h, wallEnergy]
  simp only [← sub_smul, ← add_smul, smul_smul]
  congr 1
  push_cast
  field_simp
  ring

end GaugeSystem

end LGT

end
