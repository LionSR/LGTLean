/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.Gap

/-!
# Functions of the electric and magnetic operators; the clock Hamiltonian

`hamiltonian L N` is the sum of the products `P_l Q_p` of the projections on `X_l ≠ 1` and on
`B_p ≠ 1` (Potts-like terms). The authors of arXiv:2409.10612 later describe the generalization to
`ℤ_N` in arXiv:2512.04174, paragraph "Generalising to `ℤ_N` qudits": the projections `P = (1 - X)/2`
and `Q` of `N = 2` are replaced by `P + P†` and `Q + Q†`, that is by `1 - (X + X†)/2` and
`1 - (B + B†)/2` (clock-like terms); a footnote names Potts-like terms as an alternative.

Here `P_l`, `Q_p` are replaced by `f(X_l)`, `g(B_p)`, where `f k` and `g k` are the values at the
eigenvalue `e^{2πik/N}`. If `f` and `g` vanish at `0` and are positive elsewhere, the kernel and the
ground space are the same (`ker_hamiltonianFun`, `groundSpaceFun_eq`). If `f ≥ m` and `g ≥ m'` away
from `0`, the gap is at least `m m'` times that of `hasEigenvalue_hamiltonian`. For the clock
Hamiltonian this gives `(1 - cos (2π/N))² / (5250 * 18 ^ 28)` (`hasEigenvalue_clockHamiltonian`),
which tends to zero as `N → ∞`: no gap uniform in `N` is proved for the clock Hamiltonian.
-/

open Finset
open scoped InnerProductSpace ComplexOrder

namespace LGT.WegnerDual

variable {L : Fin 3 → ℕ} [∀ i, NeZero (L i)] {N : ℕ} [NeZero N]

/-! ### Spectral projections of a translation -/

section Spectral

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- The spectral projection of the translation by `φ 1` for the eigenvalue `e^{2πik/N}`. -/
noncomputable def specProj (φ : ZMod N →+ X) (k : ZMod N) :
    Module.End ℂ (EuclideanSpace ℂ X) where
  toFun ψ := WithLp.toLp 2 fun σ ↦ (N : ℂ)⁻¹ * ∑ a, ZMod.stdAddChar (-(k * a)) * ψ (σ - φ a)
  map_add' _ _ := by ext σ; simp [sum_add_distrib, mul_add]
  map_smul' _ _ := by ext σ; simp [mul_sum, mul_left_comm]

omit [Fintype X] in
lemma specProj_apply (φ : ZMod N →+ X) (k : ZMod N) (ψ : EuclideanSpace ℂ X) (σ : X) :
    specProj φ k ψ σ = (N : ℂ)⁻¹ * ∑ a, ZMod.stdAddChar (-(k * a)) * ψ (σ - φ a) := rfl

lemma specProj_isSymmetricProjection (φ : ZMod N →+ X) (k : ZMod N) :
    (specProj φ k).IsSymmetricProjection := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine ⟨LinearMap.ext fun ψ ↦ ?_, fun ξ ψ ↦ ?_⟩
  · ext σ
    have h (a : ZMod N) : ∑ b, ZMod.stdAddChar (-(k * a)) *
        (ZMod.stdAddChar (-(k * b)) * ψ (σ - φ a - φ b)) =
        ∑ b, ZMod.stdAddChar (-(k * b)) * ψ (σ - φ b) := by
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b ↦ ?_
      rw [Equiv.coe_addLeft, ← mul_assoc, ← AddChar.map_add_eq_mul, map_add φ a b, sub_sub,
        mul_add, neg_add]
    simp only [Module.End.mul_apply, specProj_apply, mul_left_comm _ (N : ℂ)⁻¹, ← mul_sum]
    simp only [mul_sum, h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    simp only [inv_mul_cancel_left₀ hN]
  · simp only [PiLp.inner_apply, RCLike.inner_apply, specProj_apply, map_mul, map_inv₀,
      map_natCast, map_sum, mul_sum, sum_mul]
    rw [sum_comm, sum_comm (s := univ (α := X))]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun a ↦ ?_
    refine Fintype.sum_equiv (Equiv.subRight (φ a)) _ _ fun σ ↦ ?_
    have h1 : (starRingEnd ℂ) (ZMod.stdAddChar (-(k * a))) = ZMod.stdAddChar (k * a) := by
      rw [← AddChar.map_neg_eq_conj, neg_neg]
    simp [h1, mul_left_comm, mul_assoc]

end Spectral

/-! ### The Hamiltonians -/

/-- The operator `f(X_l)`. -/
def funX (f : ZMod N → ℝ) (l : Link L) : Module.End ℂ (Wave L N) where
  toFun ψ σ := f (σ l) * ψ σ
  map_add' _ _ := by funext σ; simp [mul_add]
  map_smul' _ _ := by funext σ; simp [mul_left_comm]

/-- The operator `g(B_p)`: the sum of `g k` times the spectral projection
`(1/N) ∑_a e^{-2πika/N} B_p^a`. -/
noncomputable def funB (g : ZMod N → ℝ) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) :
    Module.End ℂ (Wave L N) :=
  ∑ k, (g k : ℂ) • (N : ℂ)⁻¹ • ∑ a, ZMod.stdAddChar (-(k * a)) • translate (bd μ ν r a)

variable (L) in
/-- The Hamiltonian `∑_{l ⟂ p} f(X_l) g(B_p)`. -/
noncomputable def hamiltonianFun (f g : ZMod N → ℝ) : Module.End ℂ (Wave L N) :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
    if Perp l (d + 1) (d + 2) r then funX f l * funB g (d + 1) (d + 2) r else 0

variable (L) in
/-- The gauge-invariant states annihilated by `hamiltonianFun`. -/
noncomputable def groundSpaceFun (f g : ZMod N → ℝ) : Submodule ℂ (Wave L N) :=
  physical L N ⊓ LinearMap.ker (hamiltonianFun L f g)

omit [∀ i, NeZero (L i)] in
lemma funB_apply (g : ZMod N → ℝ) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (ψ : Wave L N)
    (σ : Conf L N) :
    funB g μ ν r ψ σ = ∑ k, g k *
      ((N : ℂ)⁻¹ * ∑ a, ZMod.stdAddChar (-(k * a)) * ψ (σ - bd μ ν r a)) := by
  simp only [funB, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rfl

/-- The function `1` away from `0`. -/
def offZero (k : ZMod N) : ℝ := if k = 0 then 0 else 1

lemma sum_char_mul (b : ZMod N) :
    ∑ k : ZMod N, ZMod.stdAddChar (k * b) = if b = 0 then (N : ℂ) else 0 := by
  have := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  simpa [ZMod.card] using this

omit [∀ i, NeZero (L i)] in
/-- The kernel of `g(B_p)` in the electric basis. -/
lemma funB_apply' (g : ZMod N → ℝ) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (ψ : Wave L N)
    (σ : Conf L N) :
    funB g μ ν r ψ σ = (N : ℂ)⁻¹ * ∑ a, (∑ k, g k * ZMod.stdAddChar (-(k * a))) *
      ψ (σ - bd μ ν r a) := by
  rw [funB_apply]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun k _ ↦ by ring

omit [∀ i, NeZero (L i)] in
lemma projX_eq (l : Link L) : (projX l : Module.End ℂ (Wave L N)) = funX offZero l := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  rw [projX_apply]
  change _ = ((offZero (σ l) : ℝ) : ℂ) * ψ σ
  rw [offZero]; split_ifs <;> simp

omit [∀ i, NeZero (L i)] in
lemma projB_eq (μ ν : Fin 3) (r : CubicCells.TorusVertex L) :
    (projB μ ν r : Module.End ℂ (Wave L N)) = funB offZero μ ν r := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  have h (a : ZMod N) : ∑ k, (offZero k : ℂ) * ZMod.stdAddChar (-(k * a)) =
      (if a = 0 then (N : ℂ) else 0) - 1 := by
    have h1 (k : ZMod N) : (offZero k : ℂ) * ZMod.stdAddChar (-(k * a)) =
        ZMod.stdAddChar (k * -a) - if k = 0 then 1 else 0 := by
      rw [offZero, mul_neg]; split_ifs with h <;> simp [h]
    simp only [h1, sum_sub_distrib, sum_char_mul, neg_eq_zero, sum_ite_eq', mem_univ, ite_true]
  rw [projB_apply, funB_apply']
  simp only [h, sub_mul, sum_sub_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ,
    ite_true, bd_zero, sub_zero, mul_sub]
  rw [inv_mul_cancel_left₀ hN]

/-- The Hamiltonian with Potts-like terms. -/
lemma hamiltonian_eq : hamiltonian L N = hamiltonianFun L offZero offZero := by
  simp only [hamiltonian, hamiltonianFun, term, projX_eq, projB_eq]

/-! ### Positivity and comparison -/

/-- The product of the spectral projections of `X_l` and `B_p`. -/
noncomputable def jointProj (l : Link L) (p : Fin 3 × CubicCells.TorusVertex L) (j k : ZMod N) :
    Module.End ℂ (EuclideanSpace ℂ (Conf L N)) :=
  ind {σ | σ l = j} * specProj (bdHom N p) k

lemma jointProj_isSymmetricProjection {l : Link L} {p : Fin 3 × CubicCells.TorusVertex L}
    (h : Perp l (p.1 + 1) (p.1 + 2) p.2) (j k : ZMod N) :
    (jointProj l p j k).IsSymmetricProjection := by
  classical
  refine isSymmetricProjection_mul (ind_isSymmetricProjection _)
    (specProj_isSymmetricProjection _ _) (LinearMap.ext fun ψ ↦ ?_)
  ext σ
  have h0 (a : ZMod N) : (σ - bdHom N p a) l = σ l := by
    have : bdHom N p a l = 0 := bd_third h.1 h.2.1 p.2 l.1 a
    rw [Pi.sub_apply, this, sub_zero]
  simp only [Module.End.mul_apply, ind_apply, specProj_apply, Set.mem_ofPred_eq, h0]
  split_ifs <;> simp

variable (L) in
/-- `hamiltonianFun` on the Hilbert space, by the joint spectral projections. -/
noncomputable def hamiltonianFunE (f g : ZMod N → ℝ) :
    Module.End ℂ (EuclideanSpace ℂ (Conf L N)) :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
      if Perp l (d + 1) (d + 2) r then
    ∑ j, ∑ k, ((f j * g k : ℝ) : ℂ) • jointProj l (d, r) j k else 0

lemma hamiltonianFunE_apply (f g : ZMod N → ℝ) (ψ : EuclideanSpace ℂ (Conf L N)) :
    (hamiltonianFunE L f g ψ).ofLp = hamiltonianFun L f g ψ.ofLp := by
  classical
  funext σ
  simp only [hamiltonianFunE, hamiltonianFun, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, LinearMap.smul_apply,
      PiLp.smul_apply, jointProj, Module.End.mul_apply, ind_apply, Set.mem_ofPred_eq, smul_eq_mul]
    rw [sum_eq_single (σ l) (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    change _ = (f (σ l) : ℂ) * funB g (d + 1) (d + 2) r ψ.ofLp σ
    rw [funB_apply, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [ite_eq_left rfl, specProj_apply, Complex.ofReal_mul, mul_assoc]; rfl
  · rfl

/-- The energy as a sum of squares. -/
lemma re_inner_hamiltonianFunE (f g : ZMod N → ℝ) (v : EuclideanSpace ℂ (Conf L N)) :
    open Classical in (⟪hamiltonianFunE L f g v, v⟫_ℂ).re =
      ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L, if Perp l (d + 1) (d + 2) r then
        ∑ j, ∑ k, f j * g k * ‖jointProj l (d, r) j k v‖ ^ 2 else 0 := by
  classical
  simp only [hamiltonianFunE, LinearMap.sum_apply, sum_inner, Complex.re_sum]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun d _ ↦ sum_congr rfl fun r _ ↦ ?_
  split_ifs with h
  · simp only [LinearMap.sum_apply, sum_inner, Complex.re_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      re_inner_projection (jointProj_isSymmetricProjection (p := (d, r)) h j k)]
  · simp

lemma hamiltonianFunE_isSymmetric (f g : ZMod N → ℝ) : (hamiltonianFunE L f g).IsSymmetric := by
  classical
  refine LinearMap.isSymmetric_sum _ fun l _ ↦ LinearMap.isSymmetric_sum _ fun d _ ↦
    LinearMap.isSymmetric_sum _ fun r _ ↦ ?_
  split_ifs with h
  · exact LinearMap.isSymmetric_sum _ fun j _ ↦ LinearMap.isSymmetric_sum _ fun k _ ↦
      (jointProj_isSymmetricProjection (p := (d, r)) h j k).isSymmetric.smul
        (Complex.conj_ofReal _)
  · exact LinearMap.IsSymmetric.zero

/-- The energy is monotone in the products of the weights. -/
lemma re_inner_mono {f g f' g' : ZMod N → ℝ} {c : ℝ}
    (h : ∀ j k, c * (f j * g k) ≤ f' j * g' k) (v : EuclideanSpace ℂ (Conf L N)) :
    c * (⟪hamiltonianFunE L f g v, v⟫_ℂ).re ≤ (⟪hamiltonianFunE L f' g' v, v⟫_ℂ).re := by
  classical
  rw [re_inner_hamiltonianFunE, re_inner_hamiltonianFunE]
  simp only [mul_sum]
  refine sum_le_sum fun l _ ↦ sum_le_sum fun d _ ↦ sum_le_sum fun r _ ↦ ?_
  split_ifs
  · simp only [mul_sum]
    refine sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h j k) (sq_nonneg _)
  · simp

lemma hamiltonianFunE_isPositive {f g : ZMod N → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    (hamiltonianFunE L f g).IsPositive :=
  ⟨hamiltonianFunE_isSymmetric f g, fun v ↦ by
    have := re_inner_mono (f := 0) (g := 0) (c := 0)
      (fun j k ↦ by simpa using mul_nonneg (hf j) (hg k)) v
    rw [zero_mul] at this
    exact this⟩

/-- A lower and an upper bound of the weights by multiples of `offZero`. -/
lemma exists_bounds {f : ZMod N → ℝ} (h0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → 0 < f k) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ k, m * offZero k ≤ f k ∧ f k ≤ M * offZero k := by
  classical
  let F : ZMod N → ℝ := fun k ↦ if k = 0 then 1 else f k
  have hF (k) : 0 < F k := by
    by_cases h : k = 0
    · simp [F, h]
    · simpa [F, h] using hf k h
  obtain ⟨a, ha⟩ := Finite.exists_min F
  obtain ⟨b, hb⟩ := Finite.exists_max F
  refine ⟨F a, F b, hF a, hF b, fun k ↦ ?_⟩
  by_cases h : k = 0
  · simp [offZero, h, h0]
  · have h1 := ha k
    have h2 := hb k
    simp only [F, h, ite_false] at h1 h2
    simpa only [offZero, h, ite_false, mul_one] using ⟨h1, h2⟩

omit [NeZero N] in
lemma offZero_nonneg (k : ZMod N) : 0 ≤ offZero k := by
  rw [offZero]; split_ifs <;> norm_num

lemma mem_ker_hamiltonianFunE {f g : ZMod N → ℝ} (v : EuclideanSpace ℂ (Conf L N)) :
    v ∈ LinearMap.ker (hamiltonianFunE L f g) ↔
      v.ofLp ∈ LinearMap.ker (hamiltonianFun L f g) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hamiltonianFunE_apply]
  exact ⟨fun h ↦ congrArg _ h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- **The kernel does not depend on the weights**, if they vanish at `0` and are positive
elsewhere. -/
theorem ker_hamiltonianFun {f g : ZMod N → ℝ} (hf0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → 0 < f k)
    (hg0 : g 0 = 0) (hg : ∀ k, k ≠ 0 → 0 < g k) :
    LinearMap.ker (hamiltonianFun L f g) = LinearMap.ker (hamiltonian L N) := by
  obtain ⟨m, M, hm, hM, h⟩ := exists_bounds hf0 hf
  obtain ⟨m', M', hm', hM', h'⟩ := exists_bounds hg0 hg
  have hnn {f : ZMod N → ℝ} (h0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → 0 < f k) (k) : 0 ≤ f k := by
    by_cases hk : k = 0
    exacts [by rw [hk, h0], (hf k hk).le]
  have hP := hamiltonianFunE_isPositive (L := L) (hnn hf0 hf) (hnn hg0 hg)
  have hP0 := hamiltonianFunE_isPositive (L := L) (offZero_nonneg (N := N)) offZero_nonneg
  ext ψ
  rw [hamiltonian_eq, ← mem_ker_hamiltonianFunE (WithLp.toLp 2 ψ),
    ← mem_ker_hamiltonianFunE (WithLp.toLp 2 ψ), LinearMap.mem_ker, LinearMap.mem_ker]
  constructor <;> intro hv
  · refine hP0.apply_eq_zero_of_re_inner_eq_zero ?_
    have h1 := re_inner_mono (L := L) (c := m * m') (f := offZero) (g := offZero) (f' := f)
      (g' := g) (fun j k ↦ by
        have := mul_le_mul (h j).1 (h' k).1 (mul_nonneg hm'.le (offZero_nonneg k)) (hnn hf0 hf j)
        linarith) (WithLp.toLp 2 ψ)
    rw [hv, inner_zero_left, Complex.zero_re] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (mul_pos hm hm'))
      (hP0.re_inner_nonneg_left _)
  · refine hP.apply_eq_zero_of_re_inner_eq_zero ?_
    have hc := inv_pos.2 (mul_pos hM hM')
    have h1 := re_inner_mono (L := L) (c := (M * M')⁻¹) (f := f) (g := g) (f' := offZero)
      (g' := offZero) (fun j k ↦ by
        have := mul_le_mul (h j).2 (h' k).2 (hnn hg0 hg k) (mul_nonneg hM.le (offZero_nonneg j))
        rw [inv_mul_le_iff₀ (mul_pos hM hM')]
        linarith) (WithLp.toLp 2 ψ)
    rw [hv, inner_zero_left, Complex.zero_re] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (hP.re_inner_nonneg_left _)

/-- **The ground space does not depend on the weights.** With `finrank_groundSpace_iff` it has
dimension `N³ + 1` if and only if at most one extent is `1`. -/
theorem groundSpaceFun_eq {f g : ZMod N → ℝ} (hf0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → 0 < f k)
    (hg0 : g 0 = 0) (hg : ∀ k, k ≠ 0 → 0 < g k) :
    groundSpaceFun L f g = groundSpace L N := by
  rw [groundSpaceFun, ker_hamiltonianFun hf0 hf hg0 hg, groundSpace]

lemma hasEigenvalue_hamiltonianFunE {f g : ZMod N → ℝ} {μ : ℂ} :
    (hamiltonianFunE L f g).HasEigenvalue μ ↔ (hamiltonianFun L f g).HasEigenvalue μ := by
  constructor <;> intro h <;> obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := v.ofLp)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ hv.2 (WithLp.ofLp_injective 2 h)⟩
    rw [← hamiltonianFunE_apply, hv.apply_eq_smul]; rfl
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 v)
      ⟨Module.End.mem_eigenspace_iff.2 (WithLp.ofLp_injective 2 ?_),
        fun h ↦ hv.2 (congrArg WithLp.ofLp h)⟩
    rw [hamiltonianFunE_apply]; exact hv.apply_eq_smul

/-- **The gap for general weights.** -/
theorem hasEigenvalue_hamiltonianFun (hL : ∀ i, 6 ≤ L i) (hN : 2 ≤ N) {f g : ZMod N → ℝ}
    {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (hf0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → m ≤ f k)
    (hg0 : g 0 = 0) (hg : ∀ k, k ≠ 0 → m' ≤ g k) (μ : ℂ)
    (hμ : (hamiltonianFun L f g).HasEigenvalue μ) :
    μ = 0 ∨ ((m * m' / (5250 * 18 ^ 28) : ℝ) : ℂ) ≤ μ := by
  have hP0 := hamiltonianFunE_isPositive (L := L) (offZero_nonneg (N := N)) offZero_nonneg
  have hb {f : ZMod N → ℝ} {m : ℝ} (hm : 0 < m) (h0 : f 0 = 0) (hf : ∀ k, k ≠ 0 → m ≤ f k) (k) :
      m * offZero k ≤ f k ∧ 0 ≤ f k := by
    by_cases hk : k = 0
    · simp [offZero, hk, h0]
    · simpa [offZero, hk] using ⟨hf k hk, hm.le.trans (hf k hk)⟩
  have hle : ((m * m' : ℝ) : ℂ) • hamiltonianFunE L (offZero (N := N)) offZero ≤
      ((1 : ℝ) : ℂ) • hamiltonianFunE L f g := by
    refine ⟨((hamiltonianFunE_isSymmetric _ _).smul (Complex.conj_ofReal _)).sub
      ((hamiltonianFunE_isSymmetric _ _).smul (Complex.conj_ofReal _)), fun v ↦ ?_⟩
    rw [LinearMap.sub_apply, inner_sub_left, LinearMap.smul_apply, LinearMap.smul_apply,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, map_sub]
    change 0 ≤ (_ : ℂ).re - (_ : ℂ).re
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_mul, sub_nonneg]
    refine re_inner_mono (fun j k ↦ ?_) v
    have := mul_le_mul (hb hm hf0 hf j).1 (hb hm' hg0 hg k).1
      (mul_nonneg hm'.le (offZero_nonneg k)) (hb hm hf0 hf j).2
    linarith
  have hker : LinearMap.ker (hamiltonianFunE L (offZero (N := N)) offZero) =
      LinearMap.ker (hamiltonianFunE L f g) := by
    ext v
    rw [mem_ker_hamiltonianFunE, mem_ker_hamiltonianFunE, ← hamiltonian_eq,
      ker_hamiltonianFun hf0 (fun k hk ↦ hm.trans_le (hf k hk)) hg0
        (fun k hk ↦ hm'.trans_le (hg k hk))]
  have h := hP0.forall_hasEigenvalue_of_scaled_comparison (mul_pos hm hm') one_pos hle hker
    (fun μ hμ ↦ hasEigenvalue_hamiltonian hL hN μ (by
      rw [hamiltonian_eq]; exact hasEigenvalue_hamiltonianFunE.1 hμ)) μ
    (hasEigenvalue_hamiltonianFunE.2 hμ)
  rwa [mul_one_div, div_one] at h

/-! ### The clock Hamiltonian -/

/-- The operator `1 - (X_l + X_l†)/2`; here `X_l† = X_l^{N-1}`, as `X_l` is unitary and
`X_l^N = 1`. -/
noncomputable def clockX (l : Link L) : Module.End ℂ (Wave L N) :=
  1 - (2 : ℂ)⁻¹ • (opX l + opX l ^ (N - 1))

/-- The operator `1 - (B_p + B_p†)/2`. -/
noncomputable def clockB (μ ν : Fin 3) (r : CubicCells.TorusVertex L) : Module.End ℂ (Wave L N) :=
  1 - (2 : ℂ)⁻¹ • (opB μ ν r + opB μ ν r ^ (N - 1))

variable (L N) in
/-- **The clock Hamiltonian** `∑_{l ⟂ p} (P_l + P_l†)(Q_p + Q_p†)`, with `P = (1 - X)/2` and
`Q = (1 - B)/2`, of arXiv:2512.04174, paragraph "Generalising to `ℤ_N` qudits", without the
positive prefactor. -/
noncomputable def clockHamiltonian : Module.End ℂ (Wave L N) :=
  open Classical in ∑ l : Link L, ∑ d : Fin 3, ∑ r : CubicCells.TorusVertex L,
    if Perp l (d + 1) (d + 2) r then clockX l * clockB (d + 1) (d + 2) r else 0

/-- The value `1 - cos (2πk/N)`. -/
noncomputable def clockWeight (k : ZMod N) : ℝ := 1 - (ZMod.stdAddChar k : ℂ).re

lemma clockWeight_eq (k : ZMod N) : (clockWeight k : ℂ) =
    1 - (2 : ℂ)⁻¹ * (ZMod.stdAddChar k + ZMod.stdAddChar (-k)) := by
  have h : (ZMod.stdAddChar (-k) : ℂ) = (starRingEnd ℂ) (ZMod.stdAddChar k) :=
    AddChar.map_neg_eq_conj _ _
  rw [h, Complex.add_conj, clockWeight]; push_cast; ring

lemma cast_pred : ((N - 1 : ℕ) : ZMod N) = -1 := by
  rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]; simp

omit [∀ i, NeZero (L i)] in
lemma clockX_eq (l : Link L) : (clockX l : Module.End ℂ (Wave L N)) = funX clockWeight l := by
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  change ψ σ - (2 : ℂ)⁻¹ * (ZMod.stdAddChar (σ l) * ψ σ + (opX l ^ (N - 1)) ψ σ) =
    (clockWeight (σ l) : ℂ) * ψ σ
  rw [opX_pow_apply, cast_pred, clockWeight_eq, neg_one_mul]; ring

omit [∀ i, NeZero (L i)] in
lemma clockB_eq (μ ν : Fin 3) (r : CubicCells.TorusVertex L) :
    (clockB μ ν r : Module.End ℂ (Wave L N)) = funB clockWeight μ ν r := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  refine LinearMap.ext fun ψ ↦ funext fun σ ↦ ?_
  have e1 : clockB μ ν r ψ σ =
      ψ σ - (2 : ℂ)⁻¹ * (ψ (σ - bd μ ν r 1) + ψ (σ - bd μ ν r (-1))) := by
    rw [clockB, opB_pow, opB_eq, cast_pred]; rfl
  have h (a : ZMod N) : ∑ k, (clockWeight k : ℂ) * ZMod.stdAddChar (-(k * a)) =
      (if a = 0 then (N : ℂ) else 0) - (2 : ℂ)⁻¹ * ((if a = 1 then (N : ℂ) else 0) +
        if a = -1 then (N : ℂ) else 0) := by
    have h1 (k : ZMod N) : (clockWeight k : ℂ) * ZMod.stdAddChar (-(k * a)) =
        ZMod.stdAddChar (k * -a) - (2 : ℂ)⁻¹ * (ZMod.stdAddChar (k * (1 - a)) +
          ZMod.stdAddChar (k * (-1 - a))) := by
      have e1 : k * (1 - a) = k + k * -a := by ring
      have e2 : k * (-1 - a) = -k + k * -a := by ring
      rw [clockWeight_eq, e1, e2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_neg]; ring
    simp only [h1, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_char_mul, neg_eq_zero,
      sub_eq_zero, eq_comm (b := a)]
  rw [e1, funB_apply']
  simp only [h, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    bd_zero, sub_zero, mul_sub, mul_assoc, ← mul_sum, add_mul, sum_add_distrib]
  rw [inv_mul_cancel_left₀ hN, ← mul_add, mul_left_comm, inv_mul_cancel_left₀ hN]

lemma clockHamiltonian_eq :
    clockHamiltonian L N = hamiltonianFun L clockWeight clockWeight := by
  simp only [clockHamiltonian, hamiltonianFun, clockX_eq, clockB_eq]

lemma clockWeight_zero : clockWeight (0 : ZMod N) = 0 := by simp [clockWeight]

/-- The least value of `1 - cos (2πk/N)` for `k ≠ 0`. -/
lemma le_clockWeight {k : ZMod N} (hk : k ≠ 0) :
    1 - Real.cos (2 * Real.pi / N) ≤ clockWeight k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.2 (by rwa [ne_eq, ZMod.val_eq_zero])
  have h1 : (1 : ℝ) ≤ k.val := by exact_mod_cast h0
  have h2 : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.val_lt
  have e : (ZMod.stdAddChar k : ℂ).re = Real.cos (2 * Real.pi / N * k.val) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      show 2 * (Real.pi : ℂ) * Complex.I * k.val / N =
        ((2 * Real.pi / N * k.val : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [clockWeight, e]
  have hpi := Real.pi_pos
  set θ := 2 * Real.pi / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθN : θ * N = 2 * Real.pi := by rw [hθ]; field_simp
  refine sub_le_sub_left ?_ _
  rcases le_total (θ * k.val) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le h (by nlinarith)
  · rw [← Real.cos_two_pi_sub (θ * k.val)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) (by nlinarith)

omit [NeZero N] in
lemma one_sub_cos_pos (hN : 2 ≤ N) : 0 < 1 - Real.cos (2 * Real.pi / N) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h : 2 * Real.pi / N ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h (by positivity)
  rw [Real.cos_zero] at this
  linarith

/-- **The clock Hamiltonian has the same ground space**, for every `N ≥ 2` and all extents. -/
theorem physical_inf_ker_clockHamiltonian (hN : 2 ≤ N) :
    physical L N ⊓ LinearMap.ker (clockHamiltonian L N) = groundSpace L N := by
  have h (k : ZMod N) (hk : k ≠ 0) := (one_sub_cos_pos hN).trans_le (le_clockWeight hk)
  rw [clockHamiltonian_eq]
  exact groundSpaceFun_eq clockWeight_zero h clockWeight_zero h

/-- **The clock Hamiltonian is gapped for each `N ≥ 2`**, uniformly in the extents, all at least
`6`. The bound tends to zero as `N → ∞`. -/
theorem hasEigenvalue_clockHamiltonian (hL : ∀ i, 6 ≤ L i) (hN : 2 ≤ N) (μ : ℂ)
    (hμ : (clockHamiltonian L N).HasEigenvalue μ) :
    μ = 0 ∨ (((1 - Real.cos (2 * Real.pi / N)) ^ 2 / (5250 * 18 ^ 28) : ℝ) : ℂ) ≤ μ := by
  rw [clockHamiltonian_eq] at hμ
  rw [sq]
  exact hasEigenvalue_hamiltonianFun hL hN (one_sub_cos_pos hN) (one_sub_cos_pos hN)
    clockWeight_zero (fun k hk ↦ le_clockWeight hk) clockWeight_zero
    (fun k hk ↦ le_clockWeight hk) μ hμ

end LGT.WegnerDual
