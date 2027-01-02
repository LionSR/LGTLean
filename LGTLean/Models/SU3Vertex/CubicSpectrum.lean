/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicAction
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The cubic operator labels the states of a trivalent `SU(3)` vertex

The naive loop-string-hadron kets `ket n s t` of a trivalent `SU(3)` vertex have `n_IJ` directed
links from the leg `I` to the leg `J ≠ I` and `t` unpaired determinants of species `s`, and a sector
`sector w` is the span of the kets with given numbers of bosons of each species on each leg. Two
kets of a sector differ by replacing circuits `0 → 1 → 2 → 0` by reverse circuits. So the kets of a
sector form a chain: for `a * b * c = 0` its members are `chainKet s t a b c d e f i`, with
`a + i, b + i, c + i` links of the circuit and `d - i, e - i, f - i` links of the reverse circuit,
`0 ≤ i ≤ min(d, e, f)`.

The cubic operator `X` (`cubicOperator`) acts on the chain by a three-term formula
(`LGT.SU3Vertex.cubicOperator_ket`) whose off-diagonal coefficients do not vanish between two kets
of the sector. So the spectrum of `X` in a sector is nondegenerate, and its eigenvectors are given
by a three-term recurrence.

Kadam, Naskar, Raychowdhury and Stryker, arXiv:2407.19181v2, lines 687–691, ask for a Hermitian
operator that commutes with all `P_I` and `Q_I`, has a nondegenerate spectrum in every sector, and
has eigenstates that can be constructed systematically. The cubic operator has these properties.
That its eigenvalues on the multiplicity space of a tensor product are distinct is classical:
Pluhař, Smirnov and Tolstoy, J. Phys. A 19 (1986) 21, as cited in Crampé, Poulain d'Andecy and
Vinet, arXiv:2110.03521v1, lines 346–350. The statement here is for the naive kets of the vertex.

The naive kets are linearly independent because evaluation at a suitable one-parameter family of
configurations maps the `i`-th ket to `r ^ (a + i)`.

## Main definitions

* `LGT.SU3Vertex.chainKet`: the kets of a sector, numbered from an end of the chain.
* `LGT.SU3Vertex.chainLength`: the number of steps of the chain.

## Main results

* `LGT.SU3Vertex.finrank_sector_inf_cubic_eigenspace_le_one`: **the spectrum of the cubic operator
  is nondegenerate in every sector.**
* `LGT.SU3Vertex.exists_orthonormal_cubic`: **every sector has an orthonormal basis of eigenvectors
  with distinct real eigenvalues.**
* `LGT.SU3Vertex.finrank_sector`: the dimension of a sector is `min(d, e, f) + 1`.
* `LGT.SU3Vertex.linearIndependent_chainKet`: the naive kets of a sector are linearly independent.
* `LGT.SU3Vertex.cubicOperator_sum_chainKet`: the recurrence for the eigenvectors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### The chain of a sector -/

/-- The `i`-th ket of the chain that starts at the numbers of links
`n_01, n_12, n_20, n_10, n_21, n_02 = a, b, c, d, e, f`: the first three are raised and the last
three lowered by `i`. -/
def chainKet (s : Bool) (t a b c d e f i : ℕ) : Fock :=
  ket (quanta (a + i) (b + i) (c + i) (d - i) (e - i) (f - i)) s t

/-- The number `min(d, e, f)` of steps of the chain, which has `chainLength d e f + 1` kets. -/
def chainLength (d e f : ℕ) : ℕ := min d (min e f)

/-- A ket with the same labels as the first ket of a chain is one of the kets of the chain. -/
theorem quanta_of_label_eq {s s' : Bool} {t t' a b c d e f : ℕ} {n : Fin 3 → Fin 3 → ℕ}
    (h0 : a * b * c = 0) (hl : label n s' t' = label (quanta a b c d e f) s t) :
    ∃ i ≤ chainLength d e f, ket n s' t' = chainKet s t a b c d e f i := by
  obtain ⟨rfl, hs⟩ := label_of_label_eq hl
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  have l1 := congrFun hl (false, 0)
  have l2 := congrFun hl (false, 1)
  have l3 := congrFun hl (false, 2)
  have l4 := congrFun hl (true, 0)
  have l5 := congrFun hl (true, 1)
  have l6 := congrFun hl (true, 2)
  have hk : ket n s' t' = ket n s t' := by
    rcases hs with rfl | rfl
    · rfl
    · simp [ket]
  have hd : n 0 1 + n 0 2 = a + f ∧ n 1 2 + n 1 0 = b + d ∧ n 2 0 + n 2 1 = c + e ∧
      n 1 0 + n 2 0 = d + c ∧ n 0 1 + n 2 1 = a + e ∧ n 0 2 + n 1 2 = f + b := by
    rcases hs with rfl | rfl
    · cases s' <;> simp [label, he, quanta] at l1 l2 l3 l4 l5 l6 <;> omega
    · cases s <;> cases s' <;> simp [label, he, quanta] at l1 l2 l3 l4 l5 l6 <;> omega
  have h0' : a = 0 ∨ b = 0 ∨ c = 0 := by simpa [or_assoc] using h0
  refine ⟨n 0 1 - a, ?_, ?_⟩
  · simp only [chainLength, le_min_iff]
    omega
  · rw [hk, ket_eq_quanta, chainKet]
    congr 2 <;> omega

/-- Every nonzero sector contains a ket with `a * b * c = 0`, the first ket of a chain. -/
theorem exists_chain {w : Bool × Fin 3 → ℕ} (hw : sector w ≠ ⊥) :
    ∃ s t a b c d e f, a * b * c = 0 ∧ label (quanta a b c d e f) s t = w := by
  obtain ⟨n, s, t, rfl⟩ := exists_label_of_sector_ne_bot hw
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  let m := min (n 0 1) (min (n 1 2) (n 2 0))
  have hm : m ≤ n 0 1 ∧ m ≤ n 1 2 ∧ m ≤ n 2 0 ∧ (m = n 0 1 ∨ m = n 1 2 ∨ m = n 2 0) := by
    simp only [m]
    omega
  refine ⟨s, t, n 0 1 - m, n 1 2 - m, n 2 0 - m, n 1 0 + m, n 2 1 + m, n 0 2 + m, ?_, ?_⟩
  · simp only [mul_eq_zero]
    omega
  · generalize m = m at hm
    funext ⟨r, I⟩
    cases r <;> fin_cases I <;> simp [label, he, quanta] <;> omega

/-- All kets of a chain have the same labels. -/
theorem label_chain (s : Bool) (t a b c d e f : ℕ) {i : ℕ} (hi : i ≤ chainLength d e f) :
    label (quanta (a + i) (b + i) (c + i) (d - i) (e - i) (f - i)) s t =
      label (quanta a b c d e f) s t := by
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  simp only [chainLength, le_min_iff] at hi
  funext ⟨r, I⟩
  cases r <;> fin_cases I <;> simp [label, he, quanta] <;> omega

theorem chainKet_mem_sector (s : Bool) (t a b c d e f : ℕ) {i : ℕ} (hi : i ≤ chainLength d e f) :
    chainKet s t a b c d e f i ∈ sector (label (quanta a b c d e f) s t) :=
  Submodule.subset_span ⟨_, s, t, label_chain s t a b c d e f hi, rfl⟩

/-- The sector of the first ket of a chain is the span of the kets of the chain. -/
theorem sector_eq_span_chain (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    sector (label (quanta a b c d e f) s t) =
      Submodule.span ℂ (Set.range fun i : Fin (chainLength d e f + 1) ↦
        chainKet s t a b c d e f i) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨n, s', t', hl, rfl⟩
    obtain ⟨i, hi, h⟩ := quanta_of_label_eq h0 hl
    exact h ▸ Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact chainKet_mem_sector s t a b c d e f (by omega)

/-! ### The action on the chain -/

/-- The diagonal coefficient of the cubic operator on the `i`-th ket of the chain. -/
def chainDiagonal (t a b c d e f i : ℕ) : ℂ :=
  diagonalCoefficient ((a + i : ℕ) : ℂ) ((b + i : ℕ) : ℂ) ((c + i : ℕ) : ℂ) ((d - i : ℕ) : ℂ)
    ((e - i : ℕ) : ℂ) ((f - i : ℕ) : ℂ) t

/-- The number `4 (a + i) (b + i) (c + i)`. The cubic operator maps the `i`-th ket to a combination
in which the previous ket has the coefficient `-chainLower a b c i`. -/
def chainLower (a b c i : ℕ) : ℂ :=
  4 * (((a + i : ℕ) : ℂ) * ((b + i : ℕ) : ℂ) * ((c + i : ℕ) : ℂ))

/-- The number `4 (d - i) (e - i) (f - i)`, the coefficient of the next ket of the chain in the
image of the `i`-th ket under the cubic operator. -/
def chainUpper (d e f i : ℕ) : ℂ :=
  4 * (((d - i : ℕ) : ℂ) * ((e - i : ℕ) : ℂ) * ((f - i : ℕ) : ℂ))

/-- The coefficient of the next ket does not vanish before the end of the chain. -/
theorem chainUpper_ne_zero {d e f i : ℕ} (hi : i < chainLength d e f) :
    chainUpper d e f i ≠ 0 := by
  simp only [chainLength, lt_min_iff] at hi
  simp only [chainUpper, ne_eq, mul_eq_zero, Nat.cast_eq_zero, OfNat.ofNat_ne_zero, false_or]
  omega

theorem chainUpper_chainLength (d e f : ℕ) : chainUpper d e f (chainLength d e f) = 0 := by
  simp only [chainUpper, chainLength, mul_eq_zero, Nat.cast_eq_zero, OfNat.ofNat_ne_zero, false_or]
  omega

theorem chainLower_zero {a b c : ℕ} (h0 : a * b * c = 0) : chainLower a b c 0 = 0 := by
  have : ((a : ℂ) * b * c) = 0 := by exact_mod_cast h0
  simp [chainLower, this]

/-- The three-term action of the cubic operator on the kets of a chain after the first. -/
theorem cubicOperator_chainKet_succ (s : Bool) (t a b c d e f : ℕ) {i : ℕ}
    (hi : i + 1 ≤ chainLength d e f) :
    cubicOperator (chainKet s t a b c d e f (i + 1)) =
      chainDiagonal t a b c d e f (i + 1) • chainKet s t a b c d e f (i + 1) -
        chainLower a b c (i + 1) • chainKet s t a b c d e f i +
        chainUpper d e f (i + 1) • chainKet s t a b c d e f (i + 2) := by
  simp only [chainLength, le_min_iff] at hi
  have h1 : quanta (a + (i + 1) - 1) (b + (i + 1) - 1) (c + (i + 1) - 1) (d - (i + 1) + 1)
      (e - (i + 1) + 1) (f - (i + 1) + 1) =
      quanta (a + i) (b + i) (c + i) (d - i) (e - i) (f - i) := by
    congr 1 <;> omega
  rw [chainKet, cubicOperator_ket, h1]
  rfl

/-- The two-term action of the cubic operator on the first ket of a chain. -/
theorem cubicOperator_chainKet_zero (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) :
    cubicOperator (chainKet s t a b c d e f 0) =
      chainDiagonal t a b c d e f 0 • chainKet s t a b c d e f 0 +
        chainUpper d e f 0 • chainKet s t a b c d e f 1 := by
  have h : (4 * (((a + 0 : ℕ) : ℂ) * ((b + 0 : ℕ) : ℂ) * ((c + 0 : ℕ) : ℂ))) = 0 :=
    chainLower_zero h0
  rw [chainKet, cubicOperator_ket, h, zero_smul, sub_zero]
  rfl

theorem chainKet_mem_harmonic (s : Bool) (t a b c d e f i : ℕ) :
    chainKet s t a b c d e f i ∈ harmonic := ket_mem_harmonic _ _ _

theorem chainUpper_smul_mem (s : Bool) (t a b c d e f : ℕ) {i : ℕ} (hi : i ≤ chainLength d e f) :
    chainUpper d e f i • chainKet s t a b c d e f (i + 1) ∈
      sector (label (quanta a b c d e f) s t) := by
  rcases hi.lt_or_eq with h | rfl
  · exact Submodule.smul_mem _ _ (chainKet_mem_sector s t a b c d e f h)
  · rw [chainUpper_chainLength, zero_smul]
    exact zero_mem _

theorem cubicOperator_chainKet_mem (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) {i : ℕ} (hi : i ≤ chainLength d e f) :
    cubicOperator (chainKet s t a b c d e f i) ∈ sector (label (quanta a b c d e f) s t) := by
  have hm := chainKet_mem_sector s t a b c d e f hi
  have hu := chainUpper_smul_mem s t a b c d e f hi
  rcases i with _ | i
  · rw [cubicOperator_chainKet_zero s t d e f h0]
    exact add_mem (Submodule.smul_mem _ _ hm) hu
  · rw [cubicOperator_chainKet_succ s t a b c d e f hi]
    exact add_mem (sub_mem (Submodule.smul_mem _ _ hm)
      (Submodule.smul_mem _ _ (chainKet_mem_sector s t a b c d e f (Nat.le_of_succ_le hi)))) hu

theorem apply_mem_of_eq_span {V ι : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)
    {U : Submodule ℂ V} {g : ι → V} (hU : U = Submodule.span ℂ (Set.range g))
    (hT : ∀ i, T (g i) ∈ U) {v : V} (hv : v ∈ U) : T v ∈ U := by
  have h : Submodule.span ℂ (Set.range g) ≤ U.comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hT i
  rw [← hU] at h
  exact h hv

/-- **The cubic operator preserves every sector.** -/
theorem cubicOperator_mem_sector {w : Bool × Fin 3 → ℕ} {v : Fock} (hv : v ∈ sector w) :
    cubicOperator v ∈ sector w := by
  by_cases hw : sector w = ⊥
  · rw [hw, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  obtain ⟨s, t, a, b, c, d, e, f, h0, rfl⟩ := exists_chain hw
  exact apply_mem_of_eq_span cubicOperator (sector_eq_span_chain s t d e f h0)
    (fun i ↦ cubicOperator_chainKet_mem s t d e f h0 (Nat.le_of_lt_succ i.isLt)) hv

/-! ### The spectrum is nondegenerate -/

/-- An eigenvector of the cubic operator that is orthogonal to the first ket of the chain
vanishes. -/
theorem eq_zero_of_inner_chainKet_zero {s : Bool} {t a b c d e f : ℕ} (h0 : a * b * c = 0)
    {v : Fock} (hv : v ∈ sector (label (quanta a b c d e f) s t)) {μ : ℂ}
    (hμ : cubicOperator v = μ • v)
    (h : ⟪chainKet s t a b c d e f 0, v⟫_ℂ = 0) : v = 0 := by
  have hh := sector_le_harmonic _ hv
  have hsym : ∀ i, ⟪cubicOperator (chainKet s t a b c d e f i), v⟫_ℂ =
      μ * ⟪chainKet s t a b c d e f i, v⟫_ℂ := fun i ↦ by
    rw [inner_cubicOperator (chainKet_mem_harmonic s t a b c d e f i) hh, hμ, inner_smul_right]
  have step : ∀ i < chainLength d e f, ⟪chainKet s t a b c d e f i, v⟫_ℂ = 0 →
      (i = 0 ∨ ⟪chainKet s t a b c d e f (i - 1), v⟫_ℂ = 0) →
      ⟪chainKet s t a b c d e f (i + 1), v⟫_ℂ = 0 := by
    intro i hi h1 h2
    have h3 := hsym i
    have hu : (starRingEnd ℂ) (chainUpper d e f i) ≠ 0 := by
      simpa using chainUpper_ne_zero hi
    rcases i with _ | i
    · rw [cubicOperator_chainKet_zero s t d e f h0, inner_add_left, inner_smul_left,
        inner_smul_left, h1, mul_zero, mul_zero, zero_add] at h3
      exact (mul_eq_zero.mp h3).resolve_left hu
    · have h4 : ⟪chainKet s t a b c d e f i, v⟫_ℂ = 0 := h2.resolve_left (Nat.succ_ne_zero i)
      rw [cubicOperator_chainKet_succ s t a b c d e f hi.le, inner_add_left, inner_sub_left,
        inner_smul_left, inner_smul_left, inner_smul_left, h1, h4, mul_zero, mul_zero, mul_zero,
        sub_zero, zero_add] at h3
      exact (mul_eq_zero.mp h3).resolve_left hu
  have all : ∀ i, i ≤ chainLength d e f → ⟪chainKet s t a b c d e f i, v⟫_ℂ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | i
      · exact h
      · refine step i (by omega) (ih i (by omega) (by omega)) ?_
        rcases i with _ | i
        · exact Or.inl rfl
        · exact Or.inr (ih _ (by omega) (by omega))
  have hall : ∀ x ∈ sector (label (quanta a b c d e f) s t), ⟪x, v⟫_ℂ = 0 := fun x hx ↦ by
    rw [sector_eq_span_chain s t d e f h0] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact all i (by omega)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.mp (hall v hv)

/-- **The spectrum of the cubic operator is nondegenerate in every sector.** -/
theorem finrank_sector_inf_cubic_eigenspace_le_one (w : Bool × Fin 3 → ℕ) (μ : ℂ) :
    Module.finrank ℂ ↥(sector w ⊓ Module.End.eigenspace cubicOperator μ) ≤ 1 := by
  by_cases hw : sector w = ⊥
  · have h : sector w ⊓ Module.End.eigenspace cubicOperator μ = ⊥ := by rw [hw, bot_inf_eq]
    rw [h, finrank_bot]
    exact zero_le_one
  obtain ⟨s, t, a, b, c, d, e, f, h0, rfl⟩ := exists_chain hw
  let φ : ↥(sector (label (quanta a b c d e f) s t) ⊓ Module.End.eigenspace cubicOperator μ) →ₗ[ℂ]
      ℂ := (innerₛₗ ℂ (chainKet s t a b c d e f 0)).comp (Submodule.subtype _)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (eq_zero_of_inner_chainKet_zero h0 v.property.1
      (Module.End.mem_eigenspace_iff.mp v.property.2) (LinearMap.mem_ker.mp hv))
  simpa using LinearMap.finrank_le_finrank_of_injective hφ

/-- A symmetric operator with a nondegenerate spectrum on an invariant finite-dimensional subspace
has there an orthonormal basis of eigenvectors with distinct real eigenvalues. -/
theorem exists_orthonormal_of_nondegenerate {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (U : Submodule ℂ V) [FiniteDimensional ℂ U] (T : V →ₗ[ℂ] V)
    (hU : ∀ v ∈ U, T v ∈ U) (hT : ∀ x ∈ U, ∀ y ∈ U, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (h1 : ∀ μ : ℂ, ∀ x ∈ U, ∀ y ∈ U, x ≠ 0 → T x = μ • x → T y = μ • y → ∃ c : ℂ, y = c • x) :
    ∃ (n : ℕ) (b : Fin n → V) (μ : Fin n → ℝ), Orthonormal ℂ b ∧
      Submodule.span ℂ (Set.range b) = U ∧ Function.Injective μ ∧
        ∀ i, T (b i) = (μ i : ℂ) • b i := by
  have hS : (T.restrict hU).IsSymmetric := fun x y ↦ hT x x.property y y.property
  let b := hS.eigenvectorBasis rfl
  let μ := hS.eigenvalues rfl
  have hb : ∀ i, T (b i : V) = (μ i : ℂ) • (b i : V) := fun i ↦
    congrArg Subtype.val (hS.apply_eigenvectorBasis rfl i)
  have ho : Orthonormal ℂ fun i ↦ (b i : V) := b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  refine ⟨_, fun i ↦ (b i : V), μ, ho, ?_, fun i j hij ↦ ?_, hb⟩
  · have h := congrArg (Submodule.map U.subtype) b.toBasis.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    refine Eq.trans (congrArg (fun g ↦ Submodule.span ℂ (Set.range g)) (funext fun i ↦ ?_)) h
    simp
  · by_contra hne
    obtain ⟨c, hc⟩ := h1 _ _ (b i).property _ (b j).property (ho.ne_zero i) (hb i) (hij ▸ hb j)
    have h2 : ⟪(b i : V), (b j : V)⟫_ℂ = 0 := ho.2 hne
    rw [hc, inner_smul_right] at h2
    have hc0 : c ≠ 0 := fun h ↦ ho.ne_zero j (by rw [hc, h, zero_smul])
    exact ho.ne_zero i (inner_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc0))

/-- Two eigenvectors of the cubic operator in a sector with the same eigenvalue are
proportional. -/
theorem exists_eq_smul_of_cubicOperator_eq {w : Bool × Fin 3 → ℕ} {μ : ℂ} {x y : Fock}
    (hx : x ∈ sector w) (hy : y ∈ sector w) (hx0 : x ≠ 0) (hμx : cubicOperator x = μ • x)
    (hμy : cubicOperator y = μ • y) : ∃ c : ℂ, y = c • x := by
  have hw : sector w ≠ ⊥ := fun h ↦ hx0 (by rwa [h, Submodule.mem_bot] at hx)
  obtain ⟨s, t, a, b, c, d, e, f, h0, rfl⟩ := exists_chain hw
  have hk : ⟪chainKet s t a b c d e f 0, x⟫_ℂ ≠ 0 := fun h ↦
    hx0 (eq_zero_of_inner_chainKet_zero h0 hx hμx h)
  refine ⟨⟪chainKet s t a b c d e f 0, y⟫_ℂ / ⟪chainKet s t a b c d e f 0, x⟫_ℂ,
    sub_eq_zero.mp (eq_zero_of_inner_chainKet_zero h0
      (sub_mem hy (Submodule.smul_mem _ _ hx)) (μ := μ) ?_ ?_)⟩
  · rw [map_sub, map_smul, hμx, hμy, smul_sub, smul_comm]
  · rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hk, sub_self]

/-- **The six labels and the cubic operator separate the states**: every sector is spanned by an
orthonormal family of eigenvectors of the cubic operator with distinct real eigenvalues. -/
theorem exists_orthonormal_cubic (w : Bool × Fin 3 → ℕ) :
    ∃ (n : ℕ) (b : Fin n → Fock) (μ : Fin n → ℝ), Orthonormal ℂ b ∧
      Submodule.span ℂ (Set.range b) = sector w ∧ Function.Injective μ ∧
        ∀ i, cubicOperator (b i) = (μ i : ℂ) • b i :=
  exists_orthonormal_of_nondegenerate (sector w) cubicOperator
    (fun _ ↦ cubicOperator_mem_sector)
    (fun _ hx _ hy ↦ inner_cubicOperator (sector_le_harmonic _ hx) (sector_le_harmonic _ hy))
    (fun _ _ hx _ hy ↦ exists_eq_smul_of_cubicOperator_eq hx hy)

/-! ### Linear independence of the naive kets -/

/-- Evaluation at the point where the matrix of the species `s` is the identity and the other
species is such that the pairing `N_01` has the value `r`, the other pairings `N_IJ`, `I ≠ J`, have
the value `1`, and the traces `N_II` vanish. -/
def evalChain (s : Bool) (r : ℂ) : Fock →ₐ[ℂ] ℂ :=
  aeval fun m ↦ if m.1 = s then (if m.2.1 = m.2.2 then 1 else 0) else
    if m.2.1 = m.2.2 then 0 else
      if (m.2.1, m.2.2) = (if s = false then ((1 : Fin 3), (0 : Fin 3)) else (0, 1)) then r else 1

theorem evalChain_pair (s : Bool) (r : ℂ) (I J : Fin 3) : evalChain s r (pair false I J) =
    if I = J then 0 else if (I, J) = (0, 1) then r else 1 := by
  cases s <;> fin_cases I <;> fin_cases J <;>
    simp [evalChain, pair, Fin.sum_univ_three]

theorem evalChain_eq_zero_of_mem (s : Bool) (r : ℂ) {p : Fock} (hp : p ∈ traceIdeal) :
    evalChain s r p = 0 := by
  have h : traceIdeal ≤ RingHom.ker (evalChain s r) := Ideal.span_le.mpr <| by
    rintro _ ⟨I, rfl⟩
    change evalChain s r (pair false I I) = 0
    rw [evalChain_pair, ite_eq_left rfl]
  exact h hp

/-- The evaluation `evalChain s r` maps a ket with `n_01` links `0 → 1` and unpaired determinants of
species `s` to `r ^ n_01`. -/
theorem evalChain_ket (s : Bool) (r : ℂ) (n : Fin 3 → Fin 3 → ℕ) (t : ℕ) :
    evalChain s r (ket n s t) = r ^ n 0 1 := by
  have h := evalChain_eq_zero_of_mem s r (ket_sub_mem n s t)
  have ht : evalChain s r (triple s) = 1 := by
    rw [triple_eq]
    cases s <;> simp [evalChain]
  rw [map_sub, sub_eq_zero] at h
  rw [h, ketProduct]
  simp only [map_mul, map_pow, evalChain_pair, ht]
  simp

/-- **The naive kets of a sector are linearly independent.** The source calls this an empirical
observation (arXiv:2407.19181v2, lines 422–424). -/
theorem linearIndependent_chainKet (s : Bool) (t a b c d e f : ℕ) :
    LinearIndependent ℂ (fun i : Fin (chainLength d e f + 1) ↦ chainKet s t a b c d e f i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let P : Polynomial ℂ := ∑ i : Fin (chainLength d e f + 1), Polynomial.monomial (a + i.val) (g i)
  have hP : P = 0 := by
    refine Polynomial.funext fun r ↦ ?_
    have h := congrArg (evalChain s r) hg
    rw [map_sum, map_zero] at h
    rw [Polynomial.eval_zero, ← h, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, chainKet, evalChain_ket, Polynomial.eval_monomial, smul_eq_mul]
    rfl
  intro i
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff (a + i.val)) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    exact Finsupp.single_eq_of_ne fun h' ↦ hj (Fin.ext (Nat.add_left_cancel h').symm)
  · simp

/-- **The dimension of a sector** is the number `min(d, e, f) + 1` of kets of its chain. -/
theorem finrank_sector (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    Module.finrank ℂ (sector (label (quanta a b c d e f) s t)) = min d (min e f) + 1 := by
  rw [sector_eq_span_chain s t d e f h0,
    finrank_span_eq_card (linearIndependent_chainKet s t a b c d e f), Fintype.card_fin]
  rfl

/-! ### The eigenvectors -/

/-- **The recurrence for the eigenvectors.** A combination of the kets of a chain is an eigenvector
of the cubic operator for the eigenvalue `μ` if its coefficients `x i` satisfy the three-term
recurrence `4 (a+i+1) (b+i+1) (c+i+1) x (i+1) = (D i - μ) x i + 4 (d-i+1) (e-i+1) (f-i+1) x (i-1)`,
with `x (-1) = 0`, and `x` vanishes after the end of the chain. -/
theorem cubicOperator_sum_chainKet (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) (μ : ℂ) (x : ℕ → ℂ) (hx : x (chainLength d e f + 1) = 0)
    (hz : chainLower a b c 1 * x 1 = (chainDiagonal t a b c d e f 0 - μ) * x 0)
    (hs : ∀ i < chainLength d e f, chainLower a b c (i + 2) * x (i + 2) =
      (chainDiagonal t a b c d e f (i + 1) - μ) * x (i + 1) + chainUpper d e f i * x i) :
    cubicOperator (∑ i ∈ Finset.range (chainLength d e f + 1), x i • chainKet s t a b c d e f i) =
      μ • ∑ i ∈ Finset.range (chainLength d e f + 1), x i • chainKet s t a b c d e f i := by
  have key : ∀ m ≤ chainLength d e f,
      cubicOperator (∑ i ∈ Finset.range (m + 1), x i • chainKet s t a b c d e f i) =
      μ • (∑ i ∈ Finset.range (m + 1), x i • chainKet s t a b c d e f i) +
        (chainLower a b c (m + 1) * x (m + 1)) • chainKet s t a b c d e f m +
        (chainUpper d e f m * x m) • chainKet s t a b c d e f (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.sum_range_one, map_smul, cubicOperator_chainKet_zero s t d e f h0, hz]
      module
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, map_add, ih (Nat.le_of_succ_le hm), map_smul,
        cubicOperator_chainKet_succ s t a b c d e f hm, hs m hm]
      module
  rw [key _ le_rfl, hx, chainUpper_chainLength, mul_zero, zero_mul, zero_smul, zero_smul, add_zero,
    add_zero]

end SU3Vertex

end LGT
