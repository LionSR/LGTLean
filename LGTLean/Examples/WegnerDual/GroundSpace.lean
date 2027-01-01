/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.Homology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Ground states of a deformed `ℤ_N` gauge theory with Wegner duality

arXiv:2409.10612 deforms the `ℤ₂` lattice gauge theory in `3 + 1` dimensions without breaking its
non-invertible Wegner duality, and proves that at one point of the deformation the ground space on
the periodic cubic lattice has dimension `2³ + 1`. In Section `sec:discuss` it states, without
proof, that for `ℤ_N` there is a similar point with exactly `N³ + 1` ground states.

**The Hamiltonian.** The source writes it for `N = 2` only, eq. (3d-deformedtH'): `(J/2) ∑_{l ⟂ p}
P_l Q_p` with `P_l = (1 - X_l)/2`, `Q_p = (1 - ∏_{l ∈ p} Z_l)/2`, the sum over the pairs of a link
and a plaquette which are orthogonal and meet at a site. Here `P_l = 1 - (1/N) ∑_k X_l^k` and `Q_p
= 1 - (1/N) ∑_k B_p^k`, with `B_p` the product of the `Z_l^{±1}` around `p`: the projections on
`X_l ≠ 1` and `B_p ≠ 1`. For `N = 2` these are the projections of the source. The factor `J/2 > 0`
is left out. This is the Potts-like version. The authors' own `ℤ_N` version, arXiv:2512.04174,
paragraph "Generalising to `ℤ_N` qudits", is clock-like, with `P_l + P_l†` and `Q_p + Q_p†`; it has
the same ground space (`LGTLean.Examples.WegnerDual.Clock`).

**Result.** The ground space has dimension `N³ + 1` for every `N ≥ 2` if at most one of the three
extents is `1` (`finrank_groundSpace`).

The states are functions of the electric fluxes `σ : TorusLink L → ℤ/N`, the eigenbasis of the
`X_l`, as in the source's proof for `N = 2`.
-/

open Finset

namespace LGT.WegnerDual

open CubicCells (TorusLink TorusVertex)

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

variable (L N) in
/-- Wave functions of the electric fluxes. -/
abbrev Wave : Type := (TorusLink L → ZMod N) → ℂ

/-- The electric operator `X_l |σ⟩ = e^{2πi σ_l / N} |σ⟩`. -/
noncomputable def opX (l : TorusLink L) : Module.End ℂ (Wave L N) where
  toFun ψ σ := ZMod.stdAddChar (σ l) * ψ σ
  map_add' _ _ := by funext σ; simp [mul_add]
  map_smul' _ _ := by funext σ; simp [mul_left_comm]

/-- The operator `|σ⟩ ↦ |σ + b⟩`. -/
def translate (b : TorusLink L → ZMod N) : Module.End ℂ (Wave L N) where
  toFun ψ σ := ψ (σ - b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The operator `Z_l`, raising the flux of `l` by one. -/
def opZ (l : TorusLink L) : Module.End ℂ (Wave L N) := translate (Pi.single l 1)

/-- The inverse of `Z_l`. -/
def opZinv (l : TorusLink L) : Module.End ℂ (Wave L N) := translate (-Pi.single l 1)

/-- The product of the `Z_l^{±1}` around the plaquette at `r` in the directions `μ`, `ν`. -/
def opB (μ ν : Fin 3) (r : TorusVertex L) : Module.End ℂ (Wave L N) :=
  opZ (r, μ) * opZ (r + u μ, ν) * opZinv (r + u ν, μ) * opZinv (r, ν)

/-- The projection on `X_l ≠ 1`. -/
noncomputable def projX (l : TorusLink L) : Module.End ℂ (Wave L N) :=
  1 - (N : ℂ)⁻¹ • ∑ k ∈ range N, opX l ^ k

/-- The projection on `B_p ≠ 1`. -/
noncomputable def projB (μ ν : Fin 3) (r : TorusVertex L) : Module.End ℂ (Wave L N) :=
  1 - (N : ℂ)⁻¹ • ∑ k ∈ range N, opB μ ν r ^ k

/-- The term `P_l Q_p`. -/
noncomputable def term (l : TorusLink L) (μ ν : Fin 3) (r : TorusVertex L) : Module.End ℂ
    (Wave L N) :=
  projX l * projB μ ν r

variable (L N) in
/-- **The Hamiltonian** `∑_{l ⟂ p} P_l Q_p`; the plaquettes are labelled by their normal
direction `d` and their site. -/
noncomputable def hamiltonian : Module.End ℂ (Wave L N) :=
  open Classical in ∑ l : TorusLink L, ∑ d : Fin 3, ∑ r : TorusVertex L,
    if Perp l (d + 1) (d + 2) r then term l (d + 1) (d + 2) r else 0

/-- The Gauss operator `∏_i X_{(v,i)} X_{(v-î,i)}⁻¹`. -/
noncomputable def opG (v : TorusVertex L) : Module.End ℂ (Wave L N) where
  toFun ψ σ := (∏ i, (ZMod.stdAddChar (σ (v, i)) * ZMod.stdAddChar (-σ (v - u i, i)))) * ψ σ
  map_add' _ _ := by funext σ; simp [mul_add]
  map_smul' _ _ := by funext σ; simp [mul_left_comm]

variable (L N) in
/-- The gauge-invariant states. -/
noncomputable def physical : Submodule ℂ (Wave L N) := ⨅ v, LinearMap.ker (opG v - 1)

variable (L N) in
/-- **The ground space**: the gauge-invariant states of energy zero. The Hamiltonian is
nonnegative (`energy_nonneg`), and zero is an eigenvalue. -/
noncomputable def groundSpace : Submodule ℂ (Wave L N) :=
  physical L N ⊓ LinearMap.ker (hamiltonian L N)

/-! ### The operators in the electric basis -/

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma translate_mul (b c : TorusLink L → ZMod N) :
    (translate b * translate c : Module.End ℂ (Wave L N)) = translate (b + c) := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  change ψ (σ - b - c) = ψ (σ - (b + c))
  rw [sub_sub]

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma opB_eq (μ ν : Fin 3) (r : TorusVertex L) :
    (opB μ ν r : Module.End ℂ (Wave L N)) = translate (bd μ ν r 1) := by
  rw [opB, opZ, opZ, opZinv, opZinv, translate_mul, translate_mul, translate_mul, bd]
  congr 1; abel

omit [∀ i, NeZero (L i)] [NeZero N] in
lemma opB_pow (μ ν : Fin 3) (r : TorusVertex L) (k : ℕ) :
    (opB μ ν r ^ k : Module.End ℂ (Wave L N)) = translate (bd μ ν r (k : ZMod N)) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, bd_zero]
    exact LinearMap.ext fun ψ ↦ funext fun σ ↦ by
      change ψ σ = ψ (σ - 0); rw [sub_zero]
  | succ k ih => rw [pow_succ, ih, opB_eq, translate_mul, ← bd_add, Nat.cast_succ]

lemma sum_range_cast (f : ZMod N → ℂ) : ∑ k ∈ range N, f k = ∑ a, f a := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.succ_pred (NeZero.ne N)).symm⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k : ZMod (m + 1)))]
  exact sum_congr rfl fun t _ ↦ congrArg f (ZMod.natCast_zmod_val (n := m + 1) t)

omit [∀ i, NeZero (L i)] in
lemma projB_apply (μ ν : Fin 3) (r : TorusVertex L) (ψ : Wave L N) (σ : TorusLink L
    → ZMod N) :
    projB μ ν r ψ σ = ψ σ - (N : ℂ)⁻¹ * ∑ a, ψ (σ - bd μ ν r a) := by
  rw [← sum_range_cast fun a ↦ ψ (σ - bd μ ν r a)]
  simp only [projB, opB_pow, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Module.End.one_apply]
  rfl

omit [∀ i, NeZero (L i)] in
lemma opX_pow_apply (l : TorusLink L) (k : ℕ) (ψ : Wave L N) (σ : TorusLink L → ZMod N) :
    (opX l ^ k) ψ σ = ZMod.stdAddChar ((k : ZMod N) * σ l) * ψ σ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ZMod.stdAddChar (σ l) * ((opX l ^ k) ψ σ) = _
    rw [ih, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; push_cast; ring

omit [∀ i, NeZero (L i)] in
lemma projX_apply (l : TorusLink L) (ψ : Wave L N) (σ : TorusLink L → ZMod N) :
    projX l ψ σ = if σ l = 0 then 0 else ψ σ := by
  have h : projX l ψ σ = ψ σ - (N : ℂ)⁻¹ * ∑ k ∈ range N, (opX l ^ k) ψ σ := by
    simp [projX, LinearMap.sum_apply, Finset.sum_apply]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [h]
  simp only [opX_pow_apply, ← sum_mul]
  rw [sum_range_cast fun a ↦ ZMod.stdAddChar (a * σ l)]
  have h2 : ∑ a : ZMod N, ZMod.stdAddChar (a * σ l) = if σ l = 0 then (N : ℂ) else 0 := by
    have := AddChar.sum_mulShift (σ l) (ZMod.isPrimitive_stdAddChar N)
    simpa [ZMod.card] using this
  rw [h2]
  split_ifs with h0
  · rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul, sub_self]
  · simp

lemma mem_physical {ψ : Wave L N} :
    ψ ∈ physical L N ↔ ∀ σ, σ ∉ cycles L (ZMod N) → ψ σ = 0 := by
  have hG (v : TorusVertex L) (σ : TorusLink L → ZMod N) :
      opG v ψ σ = ZMod.stdAddChar ((cubicTorus L).divergence σ v) * ψ σ := by
    change (∏ i, _) * ψ σ = _
    have hsum (f : Fin 3 → ZMod N) : (ZMod.stdAddChar (∑ i, f i) : ℂ) =
        ∏ i, ZMod.stdAddChar (f i) := by
      rw [Fin.sum_univ_three, Fin.prod_univ_three, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    rw [divergence_apply, hsum]
    congr 1
    exact prod_congr rfl fun i _ ↦ by
      rw [sub_eq_add_neg (σ (v, i)), AddChar.map_add_eq_mul]
  have hinj : Function.Injective (ZMod.stdAddChar (N := N)) := ZMod.injective_stdAddChar
  simp only [physical, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    Module.End.one_apply]
  constructor
  · intro h σ hσ
    obtain ⟨v, hv⟩ : ∃ v, (cubicTorus L).divergence σ v ≠ 0 := by
      by_contra! h'; exact hσ h'
    have h1 := congrFun (h v) σ
    rw [hG] at h1
    by_contra h0
    have h2 : ZMod.stdAddChar ((cubicTorus L).divergence σ v) = (1 : ℂ) :=
      mul_right_cancel₀ h0 (by rw [h1, one_mul])
    exact hv (hinj (by rw [h2, AddChar.map_zero_eq_one]))
  · intro h v
    funext σ
    rw [hG]
    by_cases hσ : σ ∈ cycles L (ZMod N)
    · rw [hσ v, AddChar.map_zero_eq_one, one_mul]
    · rw [h σ hσ, mul_zero]

/-! ### Energy and the kernel of the Hamiltonian -/

/-- The energy of a term `P_l Q_p` is a sum of squares. -/
lemma re_term {l : TorusLink L} {μ ν : Fin 3} {r : TorusVertex L} (h : Perp l μ ν r)
    (ψ : Wave L N) :
    (∑ σ, star (ψ σ) * term l μ ν r ψ σ).re =
      (2 * N : ℝ)⁻¹ * ∑ σ, ∑ a : ZMod N,
        if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd μ ν r a)‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set F : (TorusLink L → ZMod N) → ℝ := fun σ ↦ if σ l = 0 then 0 else ‖ψ σ‖ ^ 2 with hF
  set C : ZMod N → (TorusLink L → ZMod N) → ℝ := fun a σ ↦
    if σ l = 0 then 0 else (star (ψ σ) * ψ (σ - bd μ ν r a)).re with hC
  have hl (a : ZMod N) (σ : TorusLink L → ZMod N) : (σ - bd μ ν r a) l = σ l := by
    have : bd μ ν r a l = 0 := bd_third h.1 h.2.1 r l.1 a
    rw [Pi.sub_apply, this, sub_zero]
  have hshift (a : ZMod N) : ∑ σ, F (σ - bd μ ν r a) = ∑ σ, F σ :=
    Fintype.sum_equiv (Equiv.subRight (bd μ ν r a)) _ _ fun σ ↦ rfl
  have e1 : (∑ σ, star (ψ σ) * term l μ ν r ψ σ).re =
      ∑ σ, F σ - (N : ℝ)⁻¹ * ∑ a, ∑ σ, C a σ := by
    rw [Complex.re_sum, sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [term, Module.End.mul_apply, projX_apply, projB_apply]
    by_cases h0 : σ l = 0
    · simp [hF, hC, h0]
    · simp only [hF, hC, h0, ite_false]
      rw [mul_sub, Complex.sub_re, mul_left_comm, mul_sum, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have e2 (a : ZMod N) (σ : TorusLink L → ZMod N) :
      (if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd μ ν r a)‖ ^ 2) =
        F σ + F (σ - bd μ ν r a) - 2 * C a σ := by
    simp only [hF, hC, hl]
    split_ifs
    · simp
    · rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
      congr 2
      simp [Complex.mul_re]
  have e3 : ∑ σ, ∑ a : ZMod N, (if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd μ ν r a)‖ ^ 2) =
      ∑ a : ZMod N, ∑ σ, if σ l = 0 then 0 else ‖ψ σ - ψ (σ - bd μ ν r a)‖ ^ 2 := sum_comm
  rw [e1, e3]
  simp only [e2, sum_sub_distrib, sum_add_distrib, hshift, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_sum]
  field_simp
  ring

lemma re_term_nonneg {l : TorusLink L} {μ ν : Fin 3} {r : TorusVertex L} (h : Perp l μ ν r)
    (ψ : Wave L N) :
    0 ≤ (∑ σ, star (ψ σ) * term l μ ν r ψ σ).re := by
  rw [re_term h]
  refine mul_nonneg (by positivity) (sum_nonneg fun σ _ ↦ sum_nonneg fun a _ ↦ ?_)
  split_ifs <;> positivity

lemma energy_eq (ψ : Wave L N) : (∑ σ, star (ψ σ) * hamiltonian L N ψ σ).re =
    open Classical in ∑ l : TorusLink L, ∑ d : Fin 3, ∑ r : TorusVertex L,
        if Perp l (d + 1) (d + 2) r then
      (∑ σ, star (ψ σ) * term l (d + 1) (d + 2) r ψ σ).re else 0 := by
  classical
  have e (σ : TorusLink L → ZMod N) : hamiltonian L N ψ σ = ∑ l : TorusLink L, ∑ d : Fin 3,
      ∑ r : TorusVertex L,
      if Perp l (d + 1) (d + 2) r then term l (d + 1) (d + 2) r ψ σ else 0 := by
    simp only [hamiltonian, LinearMap.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> rfl
  simp only [e, mul_sum]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

/-- **The Hamiltonian is nonnegative.** -/
theorem energy_nonneg (ψ : Wave L N) : 0 ≤ (∑ σ, star (ψ σ) * hamiltonian L N ψ σ).re := by
  rw [energy_eq]
  refine sum_nonneg fun l _ ↦ sum_nonneg fun d _ ↦ sum_nonneg fun r _ ↦ ?_
  split_ifs with h
  exacts [re_term_nonneg h ψ, le_rfl]

/-- A state has energy zero if and only if its values are equal on configurations related by a
move; compare arXiv:2409.10612, eq. (psi-relation). -/
theorem mem_ker_hamiltonian {ψ : Wave L N} : ψ ∈ LinearMap.ker (hamiltonian L N) ↔
    ∀ σ τ : TorusLink L → ZMod N, Step σ τ → ψ σ = ψ τ := by
  classical
  constructor
  · intro hψ
    have h0 : (∑ σ, star (ψ σ) * hamiltonian L N ψ σ).re = 0 := by
      rw [LinearMap.mem_ker.1 hψ]; simp
    rw [energy_eq] at h0
    have hnn (l : TorusLink L) (d : Fin 3) (r : TorusVertex L) : 0 ≤ if Perp l (d + 1) (d
        + 2) r then
        (∑ σ, star (ψ σ) * term l (d + 1) (d + 2) r ψ σ).re else 0 := by
      split_ifs with h
      exacts [re_term_nonneg h ψ, le_rfl]
    have key {d : Fin 3} {r : TorusVertex L} {l : TorusLink L} (h : Perp l (d + 1) (d + 2) r)
        (σ : TorusLink L → ZMod N) (hσ : σ l ≠ 0) (a : ZMod N) :
        ψ σ = ψ (σ - bd (d + 1) (d + 2) r a) := by
      have h1 := (sum_eq_zero_iff_of_nonneg fun l _ ↦ sum_nonneg fun d _ ↦ sum_nonneg fun r _ ↦
        hnn l d r).1 h0 l (mem_univ _)
      have h2 := (sum_eq_zero_iff_of_nonneg fun d _ ↦ sum_nonneg fun r _ ↦ hnn l d r).1 h1 d
        (mem_univ _)
      have h3 := (sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn l d r).1 h2 r (mem_univ _)
      rw [ite_eq_left h, re_term h] at h3
      have hN : (2 * N : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N)))
      have hnn' (σ : TorusLink L → ZMod N) (a : ZMod N) : (0 : ℝ) ≤ if σ l = 0 then 0 else
          ‖ψ σ - ψ (σ - bd (d + 1) (d + 2) r a)‖ ^ 2 := by split_ifs <;> positivity
      have h4 := (sum_eq_zero_iff_of_nonneg fun σ _ ↦ sum_nonneg fun a _ ↦ hnn' σ a).1
        ((mul_eq_zero.1 h3).resolve_left hN) σ (mem_univ _)
      have h5 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn' σ a).1 h4 a (mem_univ _)
      rw [ite_eq_right hσ] at h5
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
    rintro σ _ ⟨μ, ν, r, a, l, hμν, h, hσ, rfl⟩
    -- the plaquette in the orientation used in the Hamiltonian
    have hdir : ∀ μ ν k : Fin 3, μ ≠ ν → k ≠ μ → k ≠ ν →
        (μ = k + 1 ∧ ν = k + 2) ∨ (ν = k + 1 ∧ μ = k + 2) := by decide
    rcases hdir μ ν l.2 hμν h.1 h.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h ⊢
      rw [key h σ hσ (-a), bd_neg, sub_neg_eq_add]
    · have h' : Perp l ν μ r := ⟨h.2.1, h.1, h.2.2.imp IsCorner.swap IsCorner.swap⟩
      rw [bd_swap ν μ]
      rw [h1, h2] at h' ⊢
      rw [key h' σ hσ a, bd_neg, sub_eq_add_neg]
  · intro h
    rw [LinearMap.mem_ker, hamiltonian]
    simp only [LinearMap.sum_apply]
    refine sum_eq_zero fun l _ ↦ sum_eq_zero fun d _ ↦ sum_eq_zero fun r _ ↦ ?_
    split_ifs with hp
    · funext σ
      rw [term, Module.End.mul_apply, projX_apply, projB_apply]
      split_ifs with h0
      · rfl
      · have hne : d + 1 ≠ d + 2 := (by decide : ∀ d : Fin 3, d + 1 ≠ d + 2) d
        have h1 (a : ZMod N) : ψ (σ - bd (d + 1) (d + 2) r a) = ψ σ :=
          (h _ _ ⟨d + 1, d + 2, r, -a, l, hne, hp, h0, by rw [bd_neg, sub_eq_add_neg]⟩).symm
        have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
        simp only [h1, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul, sub_self]; rfl
    · rfl

/-! ### The dimension -/

/-- The chain with the flux `w i` along the axis `i`. -/
def axes (w : Fin 3 → ZMod N) : TorusLink L → ZMod N :=
  fun l ↦ if ∀ j, j ≠ l.2 → l.1 j = 0 then w l.2 else 0

omit [NeZero N] in
lemma axes_mem_cycles (w : Fin 3 → ZMod N) :
    (axes w : TorusLink L → ZMod N) ∈ cycles L (ZMod N) := by
  refine sum_mem_cycles fun v ↦ sum_eq_zero fun i _ ↦ ?_
  have : (∀ j, j ≠ i → (v - u i : TorusVertex L) j = 0) ↔ ∀ j, j ≠ i → v j = 0 :=
    forall₂_congr fun j hj ↦ by simp [u_ne hj]
  simp only [axes, this, sub_self]

omit [NeZero N] in
lemma winding_axes (w : Fin 3 → ZMod N) (i : Fin 3) :
    winding i (axes w : TorusLink L → ZMod N) = w i := by
  rw [winding, sum_eq_single 0]
  · simp [axes]
  · intro v _ hv
    split_ifs with h0
    · refine ite_eq_right fun h ↦ hv (funext fun j ↦ ?_)
      by_cases hj : j = i
      · rw [hj, h0]; rfl
      · exact h j hj
    · rfl
  · simp

omit [NeZero N] in
lemma winding_zero (i : Fin 3) : winding i (0 : TorusLink L → ZMod N) = 0 := by simp [winding]

omit [NeZero N] in
/-- Every winding is that of a nonzero chain without divergence. -/
lemma exists_representative (hL : Wide L) (hN : 2 ≤ N) (w : Fin 3 → ZMod N) :
    ∃ σ : TorusLink L → ZMod N, σ ∈ cycles L (ZMod N) ∧ σ ≠ 0 ∧ ∀ i, winding i σ = w i := by
  have : Fact (1 < N) := ⟨hN⟩
  by_cases hw : w = 0
  · obtain ⟨r', l, -, hl⟩ := exists_disjoint (A := ZMod N) hL (μ := 0) (ν := 1) (by decide) 0
    refine ⟨bd 0 1 r' 1, bd_mem_cycles (by decide) _ _, fun h ↦ hl 1 one_ne_zero (by rw [h]; rfl),
      fun i ↦ ?_⟩
    rw [winding_bd (by decide), hw]; rfl
  · refine ⟨axes w, axes_mem_cycles w, fun h ↦ hw (funext fun i ↦ ?_), winding_axes w⟩
    rw [← winding_axes (L := L) w i, h, winding_zero]; rfl

lemma eq_of_rel {ψ : Wave L N} (h : ψ ∈ LinearMap.ker (hamiltonian L N))
    {σ τ : TorusLink L → ZMod N}
    (hr : Rel σ τ) : ψ σ = ψ τ := by
  induction hr with
  | rel σ τ h' => exact mem_ker_hamiltonian.1 h σ τ h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit [∀ i, NeZero (L i)] [NeZero N] in
/-- A move neither starts nor ends at zero. -/
lemma Step.ne_zero {σ τ : TorusLink L → ZMod N} (h : Step σ τ) : σ ≠ 0 ∧ τ ≠ 0 := by
  obtain ⟨μ, ν, r, a, l, -, h, hσ, rfl⟩ := h
  refine ⟨fun h' ↦ hσ (by rw [h']; rfl), fun h' ↦ hσ ?_⟩
  have := congrFun h' l
  have h0 : bd μ ν r a l = 0 := bd_third h.1 h.2.1 r l.1 a
  rwa [Pi.add_apply, h0, add_zero] at this

/-- **The ground space of the `ℤ_N` theory has dimension `N³ + 1`**, for every `N ≥ 2` and every
periodic cubic lattice with at most one extent equal to `1`. Stated without proof in
arXiv:2409.10612, Section `sec:discuss`, and proved there for `N = 2`. -/
theorem finrank_groundSpace (hL : Wide L) (hN : 2 ≤ N) :
    Module.finrank ℂ (groundSpace L N) = N ^ 3 + 1 := by
  classical
  choose rep hrc hr0 hrw using exists_representative (L := L) hL hN
  let T : groundSpace L N →ₗ[ℂ] (Option (Fin 3 → ZMod N) → ℂ) :=
    { toFun ψ x := x.elim (ψ.1 0) fun w ↦ ψ.1 (rep w)
      map_add' ψ φ := by funext x; cases x <;> rfl
      map_smul' c ψ := by funext x; cases x <;> rfl }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun ψ hψ ↦ Subtype.ext (funext fun σ ↦ ?_)
    have h0 : ψ.1 0 = 0 := congrFun hψ none
    have h1 (w) : ψ.1 (rep w) = 0 := congrFun hψ (some w)
    change ψ.1 σ = 0
    by_cases hc : σ ∈ cycles L (ZMod N)
    · by_cases hσ : σ = 0
      · rw [hσ, h0]
      · have : Fact (1 < N) := ⟨hN⟩
        rw [← h1 fun i ↦ winding i σ]
        refine eq_of_rel ψ.2.2 (rel_of_mem_boundaries hL hσ (hr0 _) ?_)
        refine mem_boundaries_of_winding_eq_zero (sub_mem (hrc _) hc) fun i ↦ ?_
        have := winding_add i (rep (fun i ↦ winding i σ) - σ) σ
        rw [sub_add_cancel, hrw] at this
        simpa using this.symm
    · exact mem_physical.1 ψ.2.1 σ hc
  have hsurj : Function.Surjective T := by
    intro f
    let ψ : Wave L N := fun σ ↦ if σ ∈ cycles L (ZMod N) then
      if σ = 0 then f none else f (some fun i ↦ winding i σ) else 0
    have hψ : ψ ∈ groundSpace L N := by
      refine ⟨mem_physical.2 fun σ hσ ↦ ite_eq_right hσ, mem_ker_hamiltonian.2 fun σ τ h ↦ ?_⟩
      obtain ⟨h1, h2⟩ := h.ne_zero
      obtain ⟨μ, ν, r, a, l, hμν, -, -, rfl⟩ := h
      have h3 : σ + bd μ ν r a ∈ cycles L (ZMod N) ↔ σ ∈ cycles L (ZMod N) :=
        AddSubgroup.add_mem_cancel_right _ (bd_mem_cycles hμν r a)
      simp only [ψ, h3, h1, h2, ite_false, winding_add, winding_bd hμν, add_zero]
    refine ⟨⟨ψ, hψ⟩, funext fun x ↦ ?_⟩
    cases x with
    | none => change ψ 0 = _; simp [ψ, zero_mem]
    | some w => change ψ (rep w) = _; simp [ψ, hrc, hr0, hrw]
  rw [(LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_option, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end LGT.WegnerDual
