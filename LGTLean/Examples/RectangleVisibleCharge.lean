/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.RectangleWeakCouplingInformation
import LGTLean.Gauge.Lattices.SquareTorusPoisson
import LGTLean.Models.PureGauge.ElectricEnergies

/-!
# The 't Hooft line of the `ℤ_N` theory at strong coupling on the open square lattice

Let `H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` be the Hamiltonian of the `ℤ_N` gauge theory on the
open square lattice, `N ≥ 2`, `Δ_N = 2 - 2 cos(2 π / N)`, and let `T_C(z)` be the 't Hooft line on
the left side `C` of a box. One number tells weak from strong coupling, uniformly in the size of the
lattice: the largest `|⟨Ω, K T_C(z) Ω⟩|` over the operators `K` with `‖K‖ ≤ 1` on the bottom and the
top `B` of the box, in the gauge-invariant ground state `Ω`, for `z ≠ 1`.

* For `96 e |λ| ≤ Δ_N` it is at most a polynomial in the size of the box and in `r` times
  `e^{-r/2}`, if the height of the box is at least `2 r` and the box is not nearer than `r + 1` to
  the left, the right and the upper boundary
  (`LGT.AbelianDuality.exists_groundState_information_rectangle`).
* For `λ Δ_N² ≥ 2 (Δ_N + 16)` it is at least `(1 - 4 / (λ Δ_N))^{1/2} ≥ 2^{-1/2}`, already for
  `K = 1`, and every charge in the box is visible on `A ∪ B` or on `B ∪ C`, with `A` the right side
  (`LGT.AbelianDuality.exists_visible_charge_rectangle`).

It is not proved that `I(A : C | B)` is small at strong coupling.

*Proof.* The electric energy of a link, `λ (2 - X - X†)` up to a constant, is that of the characters
of `ℤ_N` with the energies `λ (2 - 2 cos(2 π j / N))` (`LGT.AbelianDuality.znShifted_eq`), so it has
the gap `λ Δ_N` above the constants, and the theorems for strong coupling
(`LGT.GroupElement.hasGroundStateGap_rectangle`,
`LGT.GroupElement.exists_visible_charge_of_hasGroundStateGap`) apply.
-/

open Matrix ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace AbelianDuality

section StrongKernel

variable {N : ℕ} [NeZero N]

/-- The characters of `ℤ_N` as representations of dimension one. -/
def znCharacter (J : ZMod N) : Multiplicative (ZMod N) →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun h := diagonal fun _ ↦ ZMod.stdAddChar (J * h.toAdd)
  map_one' := by simp
  map_mul' a b := by
    rw [diagonal_mul_diagonal, toAdd_mul, mul_add]
    simp only [AddChar.map_add_eq_mul]

theorem trace_znCharacter (J : ZMod N) (h : Multiplicative (ZMod N)) :
    (znCharacter J h).trace = ZMod.stdAddChar (J * h.toAdd) := by
  simp [znCharacter]

theorem znCharacter_mem (J : ZMod N) (h : Multiplicative (ZMod N)) :
    znCharacter J h ∈ unitaryGroup (Fin 1) ℂ := by
  refine mem_unitaryGroup_iff.2 ?_
  change diagonal _ * (diagonal _)ᴴ = _
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg _ (funext fun _ ↦ ?_)
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply]
  simp

theorem sum_stdAddChar_mul (a : ZMod N) :
    ∑ J : ZMod N, ZMod.stdAddChar (J * a) = if a = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod N) (ψ := ZMod.stdAddChar (N := N)) a
    (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  exact h.trans (by split_ifs <;> simp)

theorem bijective_znCharacter :
    Function.Bijective (FiniteFourier.groupAlgebraMap (znCharacter (N := N))) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine FiniteFourier.bijective_groupAlgebraMap_of_sum_card_sq _ (fun M ↦ ?_) (by simp)
  refine ⟨fun g ↦ (N : ℂ)⁻¹ * ∑ J, M J 0 0 * ZMod.stdAddChar (-(J * g.toAdd)), funext fun K ↦ ?_⟩
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [FiniteFourier.groupAlgebraMap_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, znCharacter, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_apply_eq,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (J : ZMod N) : ∑ g : Multiplicative (ZMod N), M J 0 0 *
      (ZMod.stdAddChar (-(J * g.toAdd)) * ZMod.stdAddChar (K * g.toAdd)) =
        if J = K then M J 0 0 * N else 0 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ g : Multiplicative (ZMod N), (ZMod.stdAddChar (-(J * g.toAdd)) *
        ZMod.stdAddChar (K * g.toAdd) : ℂ) = ∑ a : ZMod N, ZMod.stdAddChar (a * (K - J)) := by
      refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun g ↦ ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h1, sum_stdAddChar_mul]
    by_cases hJ : J = K
    · simp [hJ]
    · simp [hJ, sub_eq_zero, Ne.symm hJ]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

/-- The electric energy `λ (2 - X - X†)`, normalized to zero on the constants. -/
def znShifted (N : ℕ) (lam : ℝ) (h : Multiplicative (ZMod N)) : ℂ :=
  (if h = 1 then 2 * (lam : ℂ) else 0) + znKernel N lam h

theorem znShifted_eq (lam : ℝ) : znShifted N lam =
    GroupElement.energyKernel (znCharacter (N := N)) fun J ↦
      lam * (2 - 2 * Real.cos (2 * Real.pi / N * J.val)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  funext h
  have h1 (J : ZMod N) : ((lam * (2 - 2 * Real.cos (2 * Real.pi / N * J.val)) : ℝ) : ℂ) *
      ((Fintype.card (Fin 1) : ℂ) / Fintype.card (Multiplicative (ZMod N))) *
        (znCharacter J h).trace = (N : ℂ)⁻¹ * lam * (2 * ZMod.stdAddChar (J * h.toAdd) -
          ZMod.stdAddChar (J * (h.toAdd + 1)) - ZMod.stdAddChar (J * (h.toAdd - 1))) := by
    have h2 := SquareTorus.stdAddChar_add_neg J
    rw [trace_znCharacter, Fintype.card_multiplicative, ZMod.card,
      show J * (h.toAdd + 1) = J * h.toAdd + J by ring,
      show J * (h.toAdd - 1) = J * h.toAdd + -J by ring, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, show 2 * Real.pi / N * J.val = 2 * Real.pi * J.val / N by ring]
    rw [Complex.ofReal_mul, Complex.ofReal_sub, ← h2]
    simp only [Fintype.card_fin, Nat.cast_one, Complex.ofReal_ofNat]
    ring
  rw [GroupElement.energyKernel, Finset.sum_congr rfl fun J _ ↦ h1 J, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_stdAddChar_mul,
    sum_stdAddChar_mul, sum_stdAddChar_mul, znShifted, znKernel]
  have e1 : (h = 1) ↔ h.toAdd = 0 := toAdd_eq_zero.symm
  have e2 : (h = Multiplicative.ofAdd (1 : ZMod N)) ↔ h.toAdd - 1 = 0 := by
    rw [sub_eq_zero, ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd]
  have e3 : (h = Multiplicative.ofAdd (-1 : ZMod N)) ↔ h.toAdd + 1 = 0 := by
    rw [add_eq_zero_iff_eq_neg, ← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd]
  have hite (p : Prop) [Decidable p] (x : ℂ) :
      (if p then x else 0) = x * if p then 1 else 0 := by split_ifs <;> simp
  simp only [e1, e2, e3]
  rw [hite (h.toAdd = 0) (2 * (lam : ℂ)), hite (h.toAdd = 0) (N : ℂ),
    hite (h.toAdd + 1 = 0) (N : ℂ), hite (h.toAdd - 1 = 0) (N : ℂ)]
  field_simp
  ring

theorem isGappedKernel_znShifted (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    IsGappedKernel (znShifted N lam) (lam * znGap N) := by
  rw [znShifted_eq]
  have h0 (g : Multiplicative (ZMod N)) : znCharacter (0 : ZMod N) g = 1 := by
    change diagonal _ = _
    simp
  refine GroupElement.isGappedKernel_energyKernel (d := fun _ : ZMod N ↦ Fin 1)
    (D := znCharacter (N := N)) (J₀ := (0 : ZMod N)) (fun J g ↦ znCharacter_mem J g)
    bijective_znCharacter h0 (mul_pos hlam (znGap_pos hN)) (by simp) fun J hJ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  have := StrongCoupling.cos_val_le hJ
  rw [znGap]
  linarith

theorem sum_norm_znShifted_le (lam : ℝ) :
    ∑ h ∈ Finset.univ.erase 1, ‖znShifted N lam h‖ ≤ 2 * |lam| := by
  refine le_trans ?_ (sum_norm_znKernel_le (N := N) lam)
  refine (Finset.sum_congr rfl fun h hh ↦ ?_).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ norm_nonneg _)
  rw [znShifted, ite_eq_right (Finset.ne_of_mem_erase hh), zero_add]

end StrongKernel

/-! ### The rectangle at strong coupling -/

section Strong

open GroupElement

variable {m n N : ℕ} [NeZero N]

omit [NeZero N] in
theorem znGap_le (N : ℕ) : znGap N ≤ 4 := by
  have := Real.neg_one_le_cos (2 * Real.pi / N)
  rw [znGap]
  linarith

theorem znPotential_eq_trace (a : Multiplicative (ZMod N)) :
    (znPotential N a : ℂ) = ((1 : ℝ) : ℂ) * ((znCharacter 1 a).trace +
      star (znCharacter 1 a).trace) := by
  rw [trace_znCharacter, one_mul, Complex.ofReal_one, one_mul, Complex.star_def,
    ← AddChar.map_neg_eq_conj, SquareTorus.stdAddChar_add_neg, znPotential]
  congr 2
  ring_nf

/-- The two forms of the Hamiltonian differ by the constant `2 λ` for every link. -/
theorem hilbertHamiltonian_znShifted {E : Type*} [Fintype E] [DecidableEq E] (lam : ℝ)
    (U : (E → Multiplicative (ZMod N)) → ℂ)
    (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ Multiplicative (ZMod N))) :
    hilbertHamiltonian (znShifted N lam) U ψ =
      hilbertHamiltonian (znKernel N lam) U ψ + ((2 * lam * Fintype.card E : ℝ) : ℂ) • ψ := by
  ext g
  rw [PiLp.add_apply, PiLp.smul_apply, hilbertHamiltonian_apply, hilbertHamiltonian_apply]
  have h (e : E) : siteHop (znShifted N lam) e (WithLp.ofLp ψ) g =
      2 * lam * ψ g + siteHop (znKernel N lam) e (WithLp.ofLp ψ) g := by
    simp only [siteHop, znShifted, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_one, Pi.mulSingle_one, one_mul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

/-- The gap of the `ℤ_N` theory on the rectangle at strong coupling. -/
theorem hasGroundStateGap_znShifted (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : 2 * (znGap N + 16) ≤ lam * znGap N ^ 2) :
    HasGroundStateGap (productHamiltonian (znShifted N lam)
      fun g : RectangleLink m n → Multiplicative (ZMod N) ↦
        ∑ p, (znPotential N ((Z2.rectanglePlaquettes m n p).2.holonomy g) : ℂ))
      (invariantFunctions (Multiplicative (ZMod N)) (RectangleLink m n)
        (gaugeTranslations (Multiplicative (ZMod N)) (squareRectangle m n)))
      (2 * lam * znGap N) := by
  have hΔ := znGap_pos hN
  have hc := isGappedKernel_znShifted hN hlam0
  have hC := sum_norm_znShifted_le (N := N) lam
  rw [abs_of_pos hlam0] at hC
  set C := ∑ h ∈ Finset.univ.erase 1, ‖znShifted N lam h‖
  have hD := znCharacter_mem (N := N) 1
  have h := hasGroundStateGap_rectangle (D := znCharacter (N := N) 1) m n hD hc (β := 1) (by
    simp only [abs_one, Fintype.card_fin, Nat.cast_one, one_pow, mul_one]
    calc 2 * (lam * znGap N + 8 * C) ≤ 2 * (lam * znGap N + 8 * (2 * lam)) := by gcongr
      _ = lam * (2 * (znGap N + 16)) := by ring
      _ ≤ lam * (lam * znGap N ^ 2) := by gcongr
      _ = (lam * znGap N) ^ 2 := by ring)
  have h' := h.mono (δ' := 2 * lam * znGap N) (by
    simp only [abs_one, Fintype.card_fin, Nat.cast_one, one_pow, mul_one]
    have h1 : 8 * C / (lam * znGap N) ≤ lam * znGap N / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : lam * (2 * (znGap N + 16)) ≤ lam * (lam * znGap N ^ 2) := by gcongr
      nlinarith [mul_pos hlam0 hΔ]
    linarith)
  rw [hamiltonian_pureCouplings _ hc.conj 1 hD, magneticHamiltonian_eq_neg_sum_holonomyOp,
    ← sub_eq_add_neg] at h'
  have hU : (fun g : RectangleLink m n → Multiplicative (ZMod N) ↦
      ∑ p, (znPotential N ((Z2.rectanglePlaquettes m n p).2.holonomy g) : ℂ)) =
      fun g ↦ ∑ p : Fin m × Fin n, ((1 : ℝ) : ℂ) *
        ((znCharacter 1 ((rectanglePlaquette p).holonomy g)).trace +
          star (znCharacter 1 ((rectanglePlaquette p).holonomy g)).trace) := by
    funext g
    exact Finset.sum_congr rfl fun p _ ↦ znPotential_eq_trace _
  rw [hU]
  refine h'.of_equiv waveFunction.symm (fun ψ ↦ ?_) fun ψ ↦ ?_
  · refine waveFunction.injective ?_
    rw [waveFunction_hamiltonian, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rw [mem_physical_iff_waveFunction, LinearEquiv.apply_symm_apply]

omit [NeZero N] in
/-- The 't Hooft line on the left side of a box has at most two ends. -/
theorem card_lineEnds_boxLeft_le (a₀ l b₀ h : ℕ) (z : Subgroup.center (Multiplicative (ZMod N))) :
    (lineEnds (Z2.rectanglePlaquettes m n) (box m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h) z).card ≤
      2 := by
  have hsub {p} (hp : p ∈ lineEnds (Z2.rectanglePlaquettes m n) (box m n a₀ l b₀ h)
      (boxLeft m n a₀ b₀ h) z) :
      (p.1 : ℕ) + 1 = a₀ ∧ ((p.2 : ℕ) + 1 = b₀ ∨ (p.2 : ℕ) = b₀ + h) := by
    have h1 := lineEnds_subset hp
    obtain ⟨e, h2, h3⟩ := exists_mem_of_mem_lineEnds _ hp
    have h4 : p ∈ plaquettesAt (Z2.rectanglePlaquettes m n) e :=
      Finset.mem_filter.2 ⟨Finset.mem_univ p, h3⟩
    rcases e with ⟨i, b⟩ | e
    · rw [mem_plaquettesAt_inl] at h4
      rw [inl_mem_boxLeft] at h2
      exact ⟨by rw [h4.1]; exact h2.1, h1⟩
    · exact (inr_notMem_boxLeft h2).elim
  by_contra! h
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h
  have h₁ := hsub h₁
  have h₂ := hsub h₂
  have h₃ := hsub h₃
  simp only [ne_eq, Prod.ext_iff, Fin.ext_iff] at h12 h13 h23
  omega

/-- **The same line at strong coupling.** Let `N ≥ 2`, `Δ_N = 2 - 2 cos(2 π / N)` and
`λ Δ_N² ≥ 2 (Δ_N + 16)`. On the open square lattice of `(m + 1) × (n + 1)` vertices the Hamiltonian
`H = -Σ_p (W_p + W_p†) - λ Σ_e (X_e + X_e†)` has a gauge-invariant ground state `Ω`: the energy of a
gauge-invariant unit vector `φ` is at least `2 λ Δ_N (1 - |⟨Ω, φ⟩|²)` above that of `Ω`. For every
box, with the links `A` on its right, `C` on its left and `B` at the bottom and at the top, the
't Hooft line on `C` satisfies `|⟨Ω, T_C(z) Ω⟩|² ≥ 1 - 4 / (λ Δ_N) ≥ 1/2`, and every state with a
charge `ω` in the box differs from `Ω` on `A ∪ B` and `B ∪ C` by at least
`|1 - ω| (1 - 4 / (λ Δ_N))^{1/2}` in the sum of the trace norms. At weak coupling
`|⟨Ω, T_C(z) Ω⟩|` is exponentially small in the distance `r` for the same regions
(`LGT.AbelianDuality.exists_groundState_information_rectangle`). -/
theorem exists_visible_charge_rectangle (m n : ℕ) (hN : 2 ≤ N) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : 2 * (znGap N + 16) ≤ lam * znGap N ^ 2) :
    1 / 2 ≤ 1 - 4 / (lam * znGap N) ∧
    ∃ (Ω : EuclideanSpace ℂ (Config fun _ : RectangleLink m n ↦ Multiplicative (ZMod N)))
      (E₀ : ℝ), ‖Ω‖ = 1 ∧
      (∀ (k : Fin (m + 1) × Fin (n + 1) → Multiplicative (ZMod N))
        (g : RectangleLink m n → Multiplicative (ZMod N)),
        Ω (gaugeAct (Λ := squareRectangle m n) k g) = Ω g) ∧
      hilbertHamiltonian (znKernel N lam) (fun g : RectangleLink m n → _ ↦
        ∑ p, (znPotential N ((rectanglePlaquette p).holonomy g) : ℂ)) Ω = (E₀ : ℂ) • Ω ∧
      (∀ φ ∈ gaugeInvariantVectors (Multiplicative (ZMod N)) (squareRectangle m n), ‖φ‖ = 1 →
        ∀ η : ℝ, (⟪φ, hilbertHamiltonian (znKernel N lam) (fun g : RectangleLink m n → _ ↦
          ∑ p, (znPotential N ((rectanglePlaquette p).holonomy g) : ℂ)) φ⟫_ℂ).re ≤ E₀ + η →
        2 * lam * znGap N * (1 - ‖⟪Ω, φ⟫_ℂ‖ ^ 2) ≤ η) ∧
      ∀ (a₀ l b₀ h : ℕ) (z : Subgroup.center (Multiplicative (ZMod N))),
        1 - 4 / (lam * znGap N) ≤ ‖⟪Ω, toEuclideanLin (place (boxLeft m n a₀ b₀ h)
          (shiftMatrix (boxLeft m n a₀ b₀ h) fun e ↦ (loopConfig (squareRectangle m n)
            (box m n a₀ l b₀ h) z e : Multiplicative (ZMod N)))) Ω⟫_ℂ‖ ^ 2 ∧
        ∀ (ψ : EuclideanSpace ℂ (Config fun _ : RectangleLink m n ↦ Multiplicative (ZMod N)))
          (ω : ℂ), ‖ω‖ ≤ 1 →
          (∀ g, ψ g = ω * ψ (gaugeAct (Λ := squareRectangle m n)
            (fun x ↦ if x ∈ box m n a₀ l b₀ h then (z : Multiplicative (ZMod N)) else 1) g)) →
          ‖1 - ω‖ * √(1 - 4 / (lam * znGap N)) ≤
            annulusDistance (boxRight m n a₀ l b₀ h) (boxCaps m n a₀ l b₀ h)
              (boxLeft m n a₀ b₀ h) Ω ψ := by
  have hΔ := znGap_pos hN
  have hδ : 0 < lam * znGap N := mul_pos hlam0 hΔ
  have h8 : 8 ≤ lam * znGap N := by
    have h1 := znGap_le N
    by_contra! h2
    have h3 : lam * znGap N ^ 2 ≤ 8 * znGap N := by nlinarith
    linarith
  refine ⟨?_, ?_⟩
  · have h1 : 4 / (lam * znGap N) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hδ two_pos]; linarith
    linarith
  have hc := isGappedKernel_znShifted hN hlam0
  obtain ⟨Ω, E₀, h1, h2, h3, h4, h5⟩ := exists_visible_charge_of_hasGroundStateGap
    (Λ := squareRectangle m n) (Z2.rectanglePlaquettes m n)
    (v := fun _ a ↦ (znPotential N a : ℂ)) (w := 2) hc.inv hc.conj
    (fun _ _ ↦ Complex.conj_ofReal _) (fun _ h u ↦ by rw [mul_inv_cancel_comm])
    (fun _ a ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, znPotential, abs_mul, abs_two]
      linarith [Real.abs_cos_le_one (2 * Real.pi / N * a.toAdd.val)])
    (by positivity : 0 < 2 * lam * znGap N) (hasGroundStateGap_znShifted hN hlam0 hlam)
  set κ : ℝ := 2 * lam * Fintype.card (RectangleLink m n) with hκ
  refine ⟨Ω, E₀ - κ, h1, h2, ?_, fun φ hφ hφ1 η hη ↦ h4 φ hφ hφ1 η ?_, fun a₀ l b₀ h z ↦ ?_⟩
  · rw [hilbertHamiltonian_znShifted, ← eq_sub_iff_add_eq, ← sub_smul] at h3
    rw [Complex.ofReal_sub]
    exact h3
  · rw [hilbertHamiltonian_znShifted, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hφ1, Complex.add_re]
    have h6 : ((κ : ℂ) * ((1 : ℝ) : ℂ) ^ 2).re = κ := by simp
    refine le_trans (add_le_add hη h6.le) (le_of_eq ?_)
    ring
  · obtain ⟨h6, h7⟩ := h5 disjoint_boxRight_boxCaps disjoint_boxRight_boxLeft
      disjoint_boxCaps_boxLeft (crossing_box_subset (l := l)) z
    have h9 : ((lineEnds (Z2.rectanglePlaquettes m n) (box m n a₀ l b₀ h) (boxLeft m n a₀ b₀ h)
        z).card : ℝ) ≤ 2 := by exact_mod_cast card_lineEnds_boxLeft_le a₀ l b₀ h z
    set j : ℝ := ((lineEnds (Z2.rectanglePlaquettes m n) (box m n a₀ l b₀ h)
      (boxLeft m n a₀ b₀ h) z).card : ℝ)
    refine ⟨?_, fun ψ ω hω hψ ↦ le_trans ?_ (h7 ψ ω hω hψ)⟩
    · rw [sub_le_comm, le_div_iff₀ hδ]
      linarith
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left ?_ _)) (norm_nonneg _)
      rw [div_le_div_iff₀ (by positivity) hδ]
      nlinarith

end Strong

end AbelianDuality

end LGT

end
