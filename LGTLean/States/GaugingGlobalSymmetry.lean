/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import TNLean.MPS.Tensor.Defs
import LGTLean.States.GaugeTensorBlocks

/-!
# Gauging a global symmetry of a matter matrix product state

Proposition `thm:GaugeGlobSymm` of Kull, Molnár, Zohar and Cirac: if a matter tensor `A`
transforms under a global symmetry `Θ` as `Θ(g) · A = X(g)⁻¹ A X(g)` (`eq:AGlobalSymm`, the
conclusion of Theorem `thm:GlobalSymmVirtTrans`) with `X` a projective representation of
multiplier `γ`, then there are a gauge-field tensor `B` and projective representations `𝓡`, `𝓛`
with the inverse multipliers `γ`, `γ⁻¹` such that the matter and gauge field state `ψ_{AB}` has
the local symmetry of Definition `def:BABSymm` and the gauge field state `ψ_B` that of
Definition `def:BBSymm`.

The construction: the physical space of the gauge field is `ℂ^D ⊗ ℂ^D`, the tensor is the
family of matrix units `B^{(m,n)} = |m⟩⟨n|` (`LGT.MPS.matrixUnitTensor`), and

* `𝓡(g) = 1 ⊗ X(g)`, `𝓛(g) = X^∨(g) ⊗ 1` with `X^∨(g) = (X(g)⁻¹)ᵀ`, which is `\overline{X(g)}`
  for unitary `X` (`LGT.MPS.inv_transpose_eq_map_conj`).

Then `𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B`, and the invariance follows from the
cancellation of the virtual actions between neighbouring sites
(`LGT.MPS.pair_invariant_of_twist_eq`, `LGT.MPS.triple_invariant_of_twist_eq`; the converse
directions of Theorems `thm:OnlyFieldGaugeGroup` and `thm:VirtualGroupTrans`). The source
(lines 2575–2587) first block-diagonalizes `X = ⊕_j ⊕_q ⊕_{a_j} D_γ^{a_j}` and keeps only the
diagonal sectors, `B^{j,q,a;m,n} = |j,q,a;m⟩⟨j,q,a;n|` on `ℋ_B = ⊕ ℋ_{\bar a} ⊗ ℋ_a`; the full
`ℂ^D ⊗ ℂ^D` needs no decomposition. The proposition asserts existence, so either tensor proves
it.

The hypothesis is the source's: `Θ(g) · A = X(g)⁻¹ A X(g)` with `X` a projective
representation, the conclusion of Theorem `thm:GlobalSymmVirtTrans` with all `X_j` lifted to
one multiplier (the source's proof, line 2576, asserts the lift). Canonical form II of `A`,
unitarity of `Θ` and the global symmetry itself are not used (the relation implies the global
symmetry). `𝓡` and `𝓛` are unitary when `X` is (`LGT.MPS.gaugeR_mem_unitaryGroup`,
`LGT.MPS.gaugeL_mem_unitaryGroup`), as the source's convention requires (line 463).

The local symmetries are stated at every pair of neighbouring sites `K`, `K + 1` of the ring of
`N ≥ 2` sites (indices modulo `N`), through the translation invariance of the coefficients
(`LGT.MPS.mpv_comp_add`). For `N = 1` the two neighbouring sites coincide and the source's
operator is read as the product `𝓡(g) 𝓛(g)` at the one site (`LGT.MPS.single_invariant_of_twist_eq`,
`LGT.MPS.single_triple_invariant_of_twist_eq`); here `𝓡(g)` and `𝓛(g)` commute.

The lemmas on translation and on two-site operators (`mpv_comp_add`,
`sum_mul_mpv_update_update`) mention no gauge theory; they belong in TNLean next to
`MPTensor.mpv` and move there with the next TNLean pin.

Source: arXiv:1708.00362v2, Proposition `thm:GaugeGlobSymm` (line 1269, proof at
lines 2575–2587), Theorem `thm:GlobalSymmVirtTrans` (line 1246, `eq:AGlobalSymm`), Definitions
`def:BBSymm` (line 644) and `def:BABSymm` (line 666).

## Main results

* `LGT.MPS.mpv_comp_add` — the coefficients of a matrix product vector are invariant under
  translation.
* `LGT.MPS.pair_invariant_of_twist_eq` — Definition `def:BBSymm` from `𝓡 · B = B X` and
  `𝓛 · B = X⁻¹ B`.
* `LGT.MPS.triple_invariant_of_twist_eq` — Definition `def:BABSymm` from `𝓡 · B = B X`,
  `Θ · A = X⁻¹ A Y` and `𝓛 · B = Y⁻¹ B`.
* `LGT.MPS.exists_gauging_of_twist_eq` — Proposition `thm:GaugeGlobSymm`.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace MPS

open MPTensor

section Translation

variable {ι β : Type*} [Fintype β] [DecidableEq β]

/-- The coefficients of a matrix product vector are invariant under translation by one site:
`ψ(σ_1, …, σ_{N-1}, σ_0) = ψ(σ_0, …, σ_{N-1})`, by cyclicity of the trace. -/
theorem mpv_comp_add_one (M : MPTensor ι β) {m : ℕ} (σ : Fin (m + 1) → ι) :
    mpv M (fun i ↦ σ (i + 1)) = mpv M σ := by
  simp only [mpv_eq, coeff_eq]
  rw [List.ofFn_succ' (fun i ↦ σ (i + 1)), List.ofFn_succ (f := σ)]
  simp only [Fin.last_add_one, List.concat_eq_append, Kraus.evalWord_append,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.coeSucc_eq_succ]
  exact Matrix.trace_mul_comm _ _

/-- **Translation invariance.** The coefficients of a matrix product vector on the ring of
`N` sites are invariant under translation by any `K`: `ψ(σ_{i + K})_i = ψ(σ)`. -/
theorem mpv_comp_add (M : MPTensor ι β) {m : ℕ} (σ : Fin (m + 1) → ι) (K : Fin (m + 1)) :
    mpv M (fun i ↦ σ (i + K)) = mpv M σ := by
  induction K using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h : (fun i ↦ σ (i + k.succ)) = fun i ↦ (fun j ↦ σ (j + k.castSucc)) (i + 1) := by
      funext i
      rw [← Fin.coeSucc_eq_succ]
      congr 1
      abel
    rw [h]
    exact mpv_comp_add_one M fun j ↦ σ (j + k.castSucc)

/-- An operator on the first two sites, written as `Σ_t c_t |u_t, v_t⟩⟨i, k|`, fixes the
coefficients of a matrix product vector when it fixes the products of two letters. -/
theorem sum_mul_mpv_update_zero_one (M : MPTensor ι β) {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (u v : κ → ι) {n : ℕ} (τ : Fin (n + 2) → ι)
    (h : ∑ t, c t • (M (u t) * M (v t)) = M (τ 0) * M (τ 1)) :
    ∑ t, c t * mpv M (Function.update (Function.update τ 0 (u t)) 1 (v t)) = mpv M τ := by
  set W := Kraus.evalWord M (List.ofFn fun i : Fin n ↦ τ i.succ.succ)
  have key (x y : ι) :
      mpv M (Function.update (Function.update τ 0 x) 1 y) = (M x * M y * W).trace := by
    simp [mpv_eq, coeff_eq, List.ofFn_succ, Function.update_apply, Fin.succ_succ_ne_one,
      Matrix.mul_assoc, W]
  have hτ : Function.update (Function.update τ 0 (τ 0)) 1 (τ 1) = τ := by simp
  simp only [key]
  rw [← hτ, key, ← h]
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Two-site operators at any position.** If an operator `Σ_t c_{ik}(t) |u, v⟩⟨i, k|` on two
sites fixes every product of two letters, `Σ_t c_{ik}(t) M^{u(t)} M^{v(t)} = M^i M^k`, it fixes
the matrix product vector on the ring of `N ≥ 2` sites when it acts on any two neighbouring
sites `K`, `K + 1`. -/
theorem sum_mul_mpv_update_update (M : MPTensor ι β) {κ : Type*} [Fintype κ]
    (c : ι → ι → κ → ℂ) (u v : ι → ι → κ → ι)
    (h : ∀ i k, ∑ t, c i k t • (M (u i k t) * M (v i k t)) = M i * M k) {n : ℕ}
    (σ : Fin (n + 2) → ι) (K : Fin (n + 2)) :
    ∑ t, c (σ K) (σ (K + 1)) t * mpv M (Function.update (Function.update σ K
      (u (σ K) (σ (K + 1)) t)) (K + 1) (v (σ K) (σ (K + 1)) t)) = mpv M σ := by
  have h0 (i : Fin (n + 2)) : i + K = K ↔ i = 0 :=
    ⟨fun h ↦ by simpa using congrArg (· - K) h, fun h ↦ by simp [h]⟩
  have h1 (i : Fin (n + 2)) : i + K = K + 1 ↔ i = 1 := by
    rw [add_comm K 1]
    exact add_left_inj K
  have hupd (x y : ι) : (fun i ↦ Function.update (Function.update σ K x) (K + 1) y (i + K)) =
      Function.update (Function.update (fun i ↦ σ (i + K)) 0 x) 1 y := by
    funext i
    simp only [Function.update_apply, h0, h1]
  simp only [← mpv_comp_add M (Function.update (Function.update σ _ _) _ _) K, hupd]
  rw [← mpv_comp_add M σ K]
  refine sum_mul_mpv_update_zero_one M _ _ _ _ ?_
  simp only [zero_add, add_comm (1 : Fin (n + 2)) K]
  exact h _ _

end Translation

section Twist

variable {ι α κ β : Type*} [Fintype ι] [Fintype α] [Fintype κ] [Fintype β] [DecidableEq β]

/-- **Definition `def:BBSymm` from the virtual action.** If `𝓡 · B = B X` and `𝓛 · B = X' B`
with `X X' = 1`, then `𝓡 ⊗ 𝓛` on any two neighbouring sites `K`, `K + 1` of the ring of
`N ≥ 2` sites fixes the matrix product vector of `B`. This is the converse of Theorem
`thm:OnlyFieldGaugeGroup`. Source: arXiv:1708.00362v2, `def:BBSymm` (line 644) and
`eq:BLRTGroupransformation`. -/
theorem pair_invariant_of_twist_eq {B : MPTensor ι β} {R L : Matrix ι ι ℂ} {X X' : Matrix β β ℂ}
    (hXX' : X * X' = 1) (hR : ∀ i, ∑ j, R i j • B j = B i * X)
    (hL : ∀ i, ∑ j, L i j • B j = X' * B i) {n : ℕ} (σ : Fin (n + 2) → ι) (K : Fin (n + 2)) :
    ∑ j, ∑ l, R (σ K) j * L (σ (K + 1)) l *
      mpv B (Function.update (Function.update σ K j) (K + 1) l) = mpv B σ := by
  have := sum_mul_mpv_update_update B (κ := ι × ι) (fun i k t ↦ R i t.1 * L k t.2)
    (fun _ _ t ↦ t.1) (fun _ _ t ↦ t.2) (fun i k ↦ ?_) σ K
  · rwa [Fintype.sum_prod_type] at this
  · rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ l, (R i j * L k l) • (B j * B l) = (∑ j, R i j • B j) * ∑ l, L k l • B l := by
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [mul_comm (L k _)]
      _ = B i * B k := by
          rw [hR, hL, Matrix.mul_assoc, ← Matrix.mul_assoc X, hXX', Matrix.one_mul]

/-- **Definition `def:BBSymm` on one site.** On the ring of one site the two neighbouring sites
coincide; the product `𝓡 𝓛` fixes the matrix product vector of `B` under the hypotheses of
`pair_invariant_of_twist_eq`. -/
theorem single_invariant_of_twist_eq {B : MPTensor ι β} {R L : Matrix ι ι ℂ}
    {X X' : Matrix β β ℂ} (hXX' : X * X' = 1) (hR : ∀ i, ∑ j, R i j • B j = B i * X)
    (hL : ∀ i, ∑ j, L i j • B j = X' * B i) (σ : Fin 1 → ι) :
    ∑ j, (R * L) (σ 0) j * mpv B (Function.update σ 0 j) = mpv B σ := by
  have hRL : ∑ j, (R * L) (σ 0) j • B j = X' * B (σ 0) * X := by
    simp only [Matrix.mul_apply, Finset.sum_smul, ← smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hL, ← Matrix.mul_smul, ← Matrix.mul_sum, hR, Matrix.mul_assoc]
  have h := congrArg Matrix.trace hRL
  rw [Matrix.trace_sum, Matrix.trace_mul_cycle, hXX', Matrix.one_mul] at h
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_one, Fin.isValue, Function.update_self]
  simpa [Matrix.trace_smul] using h

variable {β₁ β₂ : Type*} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]
  {A : α → Matrix β₁ β₂ ℂ} {B : κ → Matrix β₂ β₁ ℂ}

/-- **Definition `def:BABSymm` from the virtual actions.** If `𝓡 · B = B X`, `Θ · A = X' A Y` and
`𝓛 · B = Y' B` with `X X' = 1` and `Y Y' = 1`, then `𝓡 ⊗ Θ ⊗ 𝓛` on the gauge field of any pair
`K` and the matter and gauge field of the next pair `K + 1` fixes the matrix product vector
`ψ_{AB}` of the ring of `N ≥ 2` pairs. This is the converse of Theorem `thm:VirtualGroupTrans`.
Source: arXiv:1708.00362v2, `def:BABSymm` (line 666), `eq:BRightGroupTrans` and
`eq:AGroupTrans`. -/
theorem triple_invariant_of_twist_eq {R L : Matrix κ κ ℂ} {Θ : Matrix α α ℂ}
    {X X' : Matrix β₁ β₁ ℂ} {Y Y' : Matrix β₂ β₂ ℂ} (hXX' : X * X' = 1) (hYY' : Y * Y' = 1)
    (hR : ∀ b, ∑ j, R b j • B j = B b * X) (hΘ : ∀ a, ∑ i, Θ a i • A i = X' * A a * Y)
    (hL : ∀ b, ∑ k, L b k • B k = Y' * B b) {n : ℕ} (σ : Fin (n + 2) → α × κ)
    (K : Fin (n + 2)) :
    ∑ j, ∑ i, ∑ k, R (σ K).2 j * Θ (σ (K + 1)).1 i * L (σ (K + 1)).2 k *
      mpv (fun q : α × κ ↦ A q.1 * B q.2)
        (Function.update (Function.update σ K ((σ K).1, j)) (K + 1) (i, k)) =
      mpv (fun q : α × κ ↦ A q.1 * B q.2) σ := by
  have := sum_mul_mpv_update_update (fun q : α × κ ↦ A q.1 * B q.2) (κ := κ × α × κ)
    (fun p q t ↦ R p.2 t.1 * Θ q.1 t.2.1 * L q.2 t.2.2)
    (fun p _ t ↦ (p.1, t.1)) (fun _ _ t ↦ (t.2.1, t.2.2)) (fun p q ↦ ?_) σ K
  · simpa only [Fintype.sum_prod_type] using this
  · simp only [Fintype.sum_prod_type]
    calc ∑ j, ∑ i, ∑ k, (R p.2 j * Θ q.1 i * L q.2 k) • (A p.1 * B j * (A i * B k)) =
        A p.1 * (∑ j, R p.2 j • B j) * ((∑ i, Θ q.1 i • A i) * ∑ k, L q.2 k • B k) := by
          simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
            Finset.smul_sum, smul_smul, Matrix.mul_assoc]
          refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans
            (Finset.sum_comm.trans ?_)
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
      _ = A p.1 * B p.2 * (A q.1 * B q.2) := by
          rw [hR, hΘ, hL]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc X X', hXX', Matrix.one_mul, ← Matrix.mul_assoc Y Y', hYY',
            Matrix.one_mul]

/-- **Definition `def:BABSymm` on one pair.** On the ring of one pair the gauge-field sites of
the two neighbouring pairs coincide; `Θ` on the matter site and `𝓡 𝓛` on the gauge-field site
fix `ψ_{AB}` under the hypotheses of `triple_invariant_of_twist_eq`. -/
theorem single_triple_invariant_of_twist_eq {R L : Matrix κ κ ℂ} {Θ : Matrix α α ℂ}
    {X X' : Matrix β₁ β₁ ℂ} {Y Y' : Matrix β₂ β₂ ℂ} (hXX' : X * X' = 1) (hYY' : Y * Y' = 1)
    (hR : ∀ b, ∑ j, R b j • B j = B b * X) (hΘ : ∀ a, ∑ i, Θ a i • A i = X' * A a * Y)
    (hL : ∀ b, ∑ k, L b k • B k = Y' * B b) (σ : Fin 1 → α × κ) :
    ∑ i, ∑ j, Θ (σ 0).1 i * (R * L) (σ 0).2 j *
      mpv (fun q : α × κ ↦ A q.1 * B q.2) (Function.update σ 0 (i, j)) =
      mpv (fun q : α × κ ↦ A q.1 * B q.2) σ := by
  have hRL : ∑ j, (R * L) (σ 0).2 j • B j = Y' * B (σ 0).2 * X := by
    simp only [Matrix.mul_apply, Finset.sum_smul, ← smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hL, ← Matrix.mul_smul, ← Matrix.mul_sum, hR, Matrix.mul_assoc]
  have h : ((∑ i, Θ (σ 0).1 i • A i) * ∑ j, (R * L) (σ 0).2 j • B j).trace =
      (A (σ 0).1 * B (σ 0).2).trace := by
    rw [hΘ, hRL]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y Y', hYY', Matrix.one_mul, Matrix.trace_mul_comm X',
      Matrix.mul_assoc, Matrix.mul_assoc, hXX', Matrix.mul_one]
  simp only [mpv_eq, coeff_eq, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
    Kraus.evalWord_nil, Matrix.mul_one, Fin.isValue, Function.update_self]
  rw [← h, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Twist

section Gauging

variable {D : ℕ}

/-- The gauge-field tensor of the matrix units, `B^{(m,n)} = |m⟩⟨n|` on the physical space
`ℂ^D ⊗ ℂ^D`. Source: arXiv:1708.00362v2, proof of `thm:GaugeGlobSymm` (line 2578), without
the restriction to the diagonal sectors of a decomposition of `X`. -/
def matrixUnitTensor (D : ℕ) : Fin D × Fin D → Matrix (Fin D) (Fin D) ℂ :=
  fun p ↦ Matrix.single p.1 p.2 1

/-- `(1 ⊗ Y) · B = B Y` for the matrix-unit tensor. -/
theorem sum_one_kronecker_smul_matrixUnitTensor (Y : Matrix (Fin D) (Fin D) ℂ)
    (p : Fin D × Fin D) :
    ∑ q, ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Y) p q • matrixUnitTensor D q =
      matrixUnitTensor D p * Y := by
  ext a b
  simp only [matrixUnitTensor, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, Fintype.sum_prod_type, Matrix.mul_apply, smul_eq_mul]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-- `(Zᵀ ⊗ 1) · B = Z B` for the matrix-unit tensor. -/
theorem sum_transpose_kronecker_one_smul_matrixUnitTensor (Z : Matrix (Fin D) (Fin D) ℂ)
    (p : Fin D × Fin D) :
    ∑ q, (Zᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) p q • matrixUnitTensor D q =
      Z * matrixUnitTensor D p := by
  ext a b
  simp only [matrixUnitTensor, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply, Fintype.sum_prod_type, Matrix.mul_apply, smul_eq_mul,
    transpose_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

variable {G : Type} [Group G] {γ : ScalarCocycle G}

/-- The right gauge transformation `𝓡(g) = 1 ⊗ X(g)` on `ℂ^D ⊗ ℂ^D`. Source:
arXiv:1708.00362v2, proof of `thm:GaugeGlobSymm` (line 2577, `𝓡(g) = X(g)`). -/
noncomputable def gaugeR (X : ProjectiveRepresentation (D := D) γ) (g : G) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (X.X g : Matrix (Fin D) (Fin D) ℂ)

/-- The left gauge transformation `𝓛(g) = X^∨(g) ⊗ 1`, `X^∨(g) = (X(g)⁻¹)ᵀ`, on
`ℂ^D ⊗ ℂ^D`; for unitary `X` it is `\overline{X(g)} ⊗ 1`. Source: arXiv:1708.00362v2, proof of
`thm:GaugeGlobSymm` (line 2577, `𝓛(g) = \overline{X(g)}`). -/
noncomputable def gaugeL (X : ProjectiveRepresentation (D := D) γ) (g : G) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᵀ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)

/-- `𝓡` is a projective representation with the multiplier `γ` of `X`. -/
theorem gaugeR_mul (X : ProjectiveRepresentation (D := D) γ) (g h : G) :
    gaugeR X g * gaugeR X h = (γ (g, h) : ℂ) • gaugeR X (g * h) := by
  rw [gaugeR, gaugeR, gaugeR, ← mul_kronecker_mul, X.map_mul, Matrix.one_mul, kronecker_smul]

/-- The inverse of a product in a projective representation:
`X(h)⁻¹ X(g)⁻¹ = γ(g, h)⁻¹ X(gh)⁻¹`. -/
theorem inv_mul_inv_eq_smul_inv (X : ProjectiveRepresentation (D := D) γ) (g h : G) :
    (↑(X.X h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) =
      (↑(γ (g, h))⁻¹ : ℂ) • (↑(X.X (g * h))⁻¹ : Matrix (Fin D) (Fin D) ℂ) := by
  set T := (↑(X.X h)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ)
  have hT : T * ((X.X g : Matrix (Fin D) (Fin D) ℂ) * X.X h) = 1 := by
    simp only [T, ← Units.val_mul, ← _root_.mul_inv_rev, inv_mul_cancel, Units.val_one]
  have hγ : ((γ (g, h) : ℂ) • (X.X (g * h) : Matrix (Fin D) (Fin D) ℂ)) *
      ((↑(γ (g, h))⁻¹ : ℂ) • (↑(X.X (g * h))⁻¹ : Matrix (Fin D) (Fin D) ℂ)) = 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      inv_mul_cancel, Units.val_one, one_smul]
  calc T = T * (((γ (g, h) : ℂ) • (X.X (g * h) : Matrix (Fin D) (Fin D) ℂ)) *
        ((↑(γ (g, h))⁻¹ : ℂ) • (↑(X.X (g * h))⁻¹ : Matrix (Fin D) (Fin D) ℂ))) := by
        rw [hγ, Matrix.mul_one]
    _ = _ := by rw [← X.map_mul, ← Matrix.mul_assoc, hT, Matrix.one_mul]

/-- `𝓛` is a projective representation with the inverse multiplier `γ⁻¹`. -/
theorem gaugeL_mul (X : ProjectiveRepresentation (D := D) γ) (g h : G) :
    gaugeL X g * gaugeL X h = (↑(γ (g, h))⁻¹ : ℂ) • gaugeL X (g * h) := by
  rw [gaugeL, gaugeL, gaugeL, ← mul_kronecker_mul, ← transpose_mul, inv_mul_inv_eq_smul_inv,
    Matrix.one_mul, transpose_smul, smul_kronecker]

/-- `𝓡` is unitary when `X` is. -/
theorem gaugeR_mem_unitaryGroup {X : ProjectiveRepresentation (D := D) γ}
    (hX : ∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ) (g : G) :
    gaugeR X g ∈ unitaryGroup (Fin D × Fin D) ℂ :=
  kronecker_mem_unitary (one_mem _) (hX g)

/-- `𝓛(g) = \overline{X(g)} ⊗ 1` is unitary when `X` is. -/
theorem gaugeL_mem_unitaryGroup {X : ProjectiveRepresentation (D := D) γ}
    (hX : ∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ) (g : G) :
    gaugeL X g ∈ unitaryGroup (Fin D × Fin D) ℂ := by
  rw [gaugeL, inv_transpose_eq_map_conj (hX g)]
  exact kronecker_mem_unitary (map_star_mem_unitaryGroup_iff.mpr (hX g)) (one_mem _)

/-- `𝓡(g) · B = B X(g)` for the matrix-unit tensor. -/
theorem sum_gaugeR_smul_matrixUnitTensor (X : ProjectiveRepresentation (D := D) γ) (g : G)
    (p : Fin D × Fin D) :
    ∑ q, gaugeR X g p q • matrixUnitTensor D q =
      matrixUnitTensor D p * (X.X g : Matrix (Fin D) (Fin D) ℂ) :=
  sum_one_kronecker_smul_matrixUnitTensor _ p

/-- `𝓛(g) · B = X(g)⁻¹ B` for the matrix-unit tensor. -/
theorem sum_gaugeL_smul_matrixUnitTensor (X : ProjectiveRepresentation (D := D) γ) (g : G)
    (p : Fin D × Fin D) :
    ∑ q, gaugeL X g p q • matrixUnitTensor D q =
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * matrixUnitTensor D p :=
  sum_transpose_kronecker_one_smul_matrixUnitTensor _ p

/-- `𝓡(g)` and `𝓛(g)` act on different factors of `ℂ^D ⊗ ℂ^D` and commute, so on the ring of
one site the source's operator `𝓡(g) 𝓛(g)` is unambiguous. -/
theorem gaugeR_mul_gaugeL (X : ProjectiveRepresentation (D := D) γ) (g : G) :
    gaugeR X g * gaugeL X g = gaugeL X g * gaugeR X g := by
  rw [gaugeR, gaugeL, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Proposition `thm:GaugeGlobSymm`.** Let `A` be a matter tensor of `D × D` matrices that
transforms under `Θ` as `Θ(g) · A = X(g)⁻¹ A X(g)` (`eq:AGlobalSymm`), with `X` a projective
representation of multiplier `γ`. Then there are a gauge-field tensor `B` and projective
representations `𝓡`, `𝓛` with multipliers `γ` and `γ⁻¹`, unitary when `X` is, such that, on
every ring of `N ≥ 2` sites or pairs and for every `g`:

* `𝓡(g) ⊗ 𝓛(g)` on any two neighbouring sites fixes `ψ_B` (Definition `def:BBSymm`);
* `𝓡(g) ⊗ Θ(g) ⊗ 𝓛(g)` on the gauge field of any pair and the matter and gauge field of the
  next pair fixes `ψ_{AB}` (Definition `def:BABSymm`).

Source: arXiv:1708.00362v2, `thm:GaugeGlobSymm`, line 1269 (proof at lines 2575–2587). -/
theorem exists_gauging_of_twist_eq {α : Type*} [Fintype α]
    (X : ProjectiveRepresentation (D := D) γ) (Θ : G → Matrix α α ℂ)
    (A : α → Matrix (Fin D) (Fin D) ℂ)
    (hA : ∀ g a, ∑ i, Θ g a i • A i =
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) * A a * (X.X g : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ (B : Fin D × Fin D → Matrix (Fin D) (Fin D) ℂ)
      (R L : G → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      (∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h)) ∧
      (∀ g h, L g * L h = (↑(γ (g, h))⁻¹ : ℂ) • L (g * h)) ∧
      ((∀ g, (X.X g : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ) →
        ∀ g, R g ∈ unitaryGroup (Fin D × Fin D) ℂ ∧ L g ∈ unitaryGroup (Fin D × Fin D) ℂ) ∧
      (∀ g (n : ℕ) (σ : Fin (n + 2) → Fin D × Fin D) (K : Fin (n + 2)),
        ∑ j, ∑ l, R g (σ K) j * L g (σ (K + 1)) l *
          mpv B (Function.update (Function.update σ K j) (K + 1) l) = mpv B σ) ∧
      ∀ g (n : ℕ) (σ : Fin (n + 2) → α × (Fin D × Fin D)) (K : Fin (n + 2)),
        ∑ j, ∑ i, ∑ k, R g (σ K).2 j * Θ g (σ (K + 1)).1 i * L g (σ (K + 1)).2 k *
          mpv (fun q : α × (Fin D × Fin D) ↦ A q.1 * B q.2)
            (Function.update (Function.update σ K ((σ K).1, j)) (K + 1) (i, k)) =
          mpv (fun q : α × (Fin D × Fin D) ↦ A q.1 * B q.2) σ := by
  have hXX' (g : G) : (X.X g : Matrix (Fin D) (Fin D) ℂ) *
      (↑(X.X g)⁻¹ : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨matrixUnitTensor D, gaugeR X, gaugeL X, gaugeR_mul X, gaugeL_mul X,
    fun hX g ↦ ⟨gaugeR_mem_unitaryGroup hX g, gaugeL_mem_unitaryGroup hX g⟩,
    fun g n σ K ↦ ?_, fun g n σ K ↦ ?_⟩
  · exact pair_invariant_of_twist_eq (hXX' g) (sum_gaugeR_smul_matrixUnitTensor X g)
      (sum_gaugeL_smul_matrixUnitTensor X g) σ K
  · exact triple_invariant_of_twist_eq (A := A) (hXX' g) (hXX' g)
      (sum_gaugeR_smul_matrixUnitTensor X g) (hA g) (sum_gaugeL_smul_matrixUnitTensor X g) σ K

end Gauging

end MPS

end LGT
