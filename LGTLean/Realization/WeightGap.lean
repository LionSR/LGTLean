/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.Submodule
import LGTLean.Realization.CompactLinkGap

/-!
# A lower bound for the electric energy of a link from one weight

Let `D` be a continuous unitary representation of a compact group and `E² = Σ_a E_a²` the electric
energy of a link in the normalization `tr(T_a T_b) = δ_{ab}/2`. Let `H` be an element of the Lie
algebra with `H³ = H`, so that `H` has the eigenvalues `0, ±1` in the representation `D`. Then

* **the weights are integers**: the electric field `E_H` has integral eigenvalues on the
  representative functions (`LGT.RepFunctions.exists_int_of_leftGen`);
* if `E² ≥ α E_H² + β E_H` as quadratic forms in `L²(G)` with `α, β ≥ 0`, for all `H` of a family
  that is closed under `H ↦ -H` and generates the Lie algebra as an ideal, **every nonzero
  eigenvalue of `E²` is at least `α + β`** (`LGT.RepFunctions.add_le_casimir_eigenvalue`), and for a
  connected group `α + β > 0` is a link gap (`LGT.RepFunctions.HasLinkGap.of_connected`).

The proof of the second statement: the fields `E_H` act on the eigenspace of `E²`, and not all of
them vanish there; so some `E_H` has there an eigenvalue `k ≥ 1`, and `E² ≥ α k² + β k ≥ α + β`.

The hypothesis is an identity between squares. If `X` belongs to the Lie algebra, so does `X†`, and
`‖E_X f‖² - ‖E_{X†} f‖² = ⟨f, E_{[X†, X]} f⟩` (`LGT.RepFunctions.haarInner_leftGen_self_sub`), hence
`‖E_X f‖² ≥ ⟨f, E_{[X†, X]} f⟩`. For the classical groups this gives the inequality with equality
on the defining representation, without the choice of a Cartan subalgebra, highest weight vectors
or `sl₂` triples: see `LGTLean/Realization/SpecialOrthogonalGap.lean` for `SO(N)` and
`LGTLean/Realization/CompactSymplecticGap.lean` for `Sp(N)`. The criterion does not apply to `SU(N)`
and `U(N)`, `N ≥ 3`, with their sharp constants, for which see
`LGTLean/Realization/SpecialLinearCasimir.lean`.

## Main results

* `LGT.RepFunctions.haarInner_leftGen_of_conjTranspose` — `E_{X†}` is the adjoint of `E_X`.
* `LGT.RepFunctions.re_haarInner_casimir_eq_units` — the electric energy as a sum of squares over
  the projections of the matrix units to the Lie algebra.
* `LGT.RepFunctions.exists_int_of_leftGen`, `LGT.RepFunctions.add_le_casimir_eigenvalue`,
  `LGT.RepFunctions.HasLinkGap.of_connected`.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### Integral weights -/

/-- **The representative functions are sums of eigenfunctions of `E_H` with integral eigenvalues**,
if `H³ = H`. -/
theorem iSup_eigenspace_leftGen {H : lieAlgebra D} (hH : H.val * H.val * H.val = H.val) :
    ⨆ k : ℤ, Module.End.eigenspace (leftGen D H) (k : ℂ) = ⊤ := by
  set A := leftGen D H with hA
  have hle : ∀ k : ℤ, Module.End.eigenspace A (k : ℂ) ≤
      ⨆ k : ℤ, Module.End.eigenspace A (k : ℂ) :=
    fun k ↦ le_iSup (fun k : ℤ ↦ Module.End.eigenspace A (k : ℂ)) k
  have key : ∀ x, A (A (A x)) = A x → x ∈ ⨆ k : ℤ, Module.End.eigenspace A (k : ℂ) := fun x hx ↦ by
    have h : x = (x - A (A x)) + (1 / 2 : ℂ) • (A (A x) + A x) +
        (1 / 2 : ℂ) • (A (A x) - A x) := by module
    rw [h]
    refine add_mem (add_mem (hle 0 ?_) (Submodule.smul_mem _ _ (hle 1 ?_)))
      (Submodule.smul_mem _ _ (hle (-1) ?_)) <;> rw [Module.End.mem_eigenspace_iff]
    · simp [hx]
    · simp [hx, add_comm]
    · simp [hx]
  have h1 : ∀ (M : Matrix n n ℂ) (a b : n), A (∑ c, M a c • coeff D c b) =
      -∑ c, (M * H.val) a c • coeff D c b := fun M a b ↦ by
    refine ext fun g ↦ ?_
    simp only [map_sum, map_smul, sum_smul_apply, neg_apply, hA, leftGen_coeff_apply, coeff_apply]
    simp only [mul_neg, Finset.sum_neg_distrib, ← Matrix.mul_apply, Matrix.mul_assoc]
  have h2 : ∀ (M : Matrix n n ℂ) (a b : n), A (∑ c, M c b • coeffInv D a c) =
      ∑ c, (H.val * M) c b • coeffInv D a c := fun M a b ↦ by
    refine ext fun g ↦ ?_
    simp only [map_sum, map_smul, sum_smul_apply, hA, leftGen_coeffInv_apply, coeffInv_apply]
    simp only [mul_comm (M _ _), mul_comm ((H.val * M) _ _), ← Matrix.mul_apply, Matrix.mul_assoc]
  refine eq_top_iff.2 fun f _ ↦ ?_
  induction f using induction with
  | coeff a b =>
    refine key _ ?_
    have h : coeff D a b = ∑ c, (1 : Matrix n n ℂ) a c • coeff D c b := by
      simp [Matrix.one_apply, ite_smul]
    rw [h, h1, map_neg, h1, neg_neg, h1, Matrix.one_mul, hH]
  | coeffInv a b =>
    refine key _ ?_
    have h : coeffInv D a b = ∑ c, (1 : Matrix n n ℂ) c b • coeffInv D a c := by
      simp [Matrix.one_apply, ite_smul]
    rw [h, h2, h2, h2, Matrix.mul_one, ← Matrix.mul_assoc, hH]
  | algebraMap r => exact key _ (by simp [hA])
  | add f f' hf hf' => exact add_mem (hf trivial) (hf' trivial)
  | mul f f' hf hf' =>
    refine (?_ : (⨆ k : ℤ, Module.End.eigenspace A (k : ℂ)) *
      (⨆ k : ℤ, Module.End.eigenspace A (k : ℂ)) ≤ _)
      (Submodule.mul_mem_mul (hf trivial) (hf' trivial))
    rw [Submodule.iSup_mul]
    refine iSup_le fun k ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun l ↦ Submodule.mul_le.2 fun x hx y hy ↦
      hle (k + l) (Module.End.mem_eigenspace_iff.2 ?_)
    rw [Module.End.mem_eigenspace_iff] at hx hy
    rw [hA, leftGen_mul, ← hA, hx, hy, mul_smul_comm, mul_smul_comm, mul_comm y, ← add_smul]
    push_cast
    rw [add_comm]

/-- **The weights are integers**: if `H³ = H`, the eigenvalues of `E_H` on the representative
functions are integers. -/
theorem exists_int_of_leftGen {H : lieAlgebra D} (hH : H.val * H.val * H.val = H.val)
    {f : Space D} (hf : f ≠ 0) {z : ℂ} (hz : leftGen D H f = z • f) : ∃ k : ℤ, z = k := by
  by_contra! h
  have h1 := (Module.End.eigenspaces_iSupIndep (leftGen D H)) z
  have h2 : (⊤ : Submodule ℂ (Space D)) ≤
      ⨆ w, ⨆ _ : w ≠ z, Module.End.eigenspace (leftGen D H) w := by
    rw [← iSup_eigenspace_leftGen hH]
    exact iSup_le fun k ↦ le_iSup₂_of_le (k : ℂ) (h k).symm le_rfl
  exact hf (Submodule.disjoint_def.1 h1 f (Module.End.mem_eigenspace_iff.2 hz) (h2 trivial))

/-- The components of an element of an invariant subspace in the eigenspaces of an operator with
integral eigenvalues belong to the subspace. -/
private theorem mem_of_sum_mem_of_eigenspace {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A : Module.End ℂ M} {W : Submodule ℂ M} (hW : ∀ f ∈ W, A f ∈ W) (s : Finset ℤ) :
    ∀ v : ℤ → M, (∀ k, A (v k) = (k : ℂ) • v k) → ∑ k ∈ s, v k ∈ W → ∀ k ∈ s, v k ∈ W := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro v hv hs
    have h1 : ∀ k ∈ s, v k ∈ W := fun k hk ↦ by
      have h2 := ih (fun k ↦ ((k : ℂ) - j) • v k)
        (fun k ↦ by rw [map_smul, hv, smul_comm]) (by
          have h3 := W.sub_mem (hW _ hs) (W.smul_mem (j : ℂ) hs)
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj, hv,
            sub_self, zero_add] at h3
          simpa only [hv, ← sub_smul] using h3) k hk
      refine (W.smul_mem_iff (sub_ne_zero.2 ?_)).1 h2
      exact_mod_cast fun h : k = j ↦ hj (h ▸ hk)
    rw [Finset.sum_insert hj] at hs
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (W.add_mem_iff_left (W.sum_mem h1)).1 hs
    · exact h1 k hk

/-- If `H³ = H` and `E_H` does not vanish on an invariant subspace, it has there an eigenvalue that
is a nonzero integer. -/
theorem exists_int_ne_zero_of_leftGen {H : lieAlgebra D} (hH : H.val * H.val * H.val = H.val)
    {W : Submodule ℂ (Space D)} (hW : ∀ f ∈ W, leftGen D H f ∈ W) {f : Space D} (hf : f ∈ W)
    (h0 : leftGen D H f ≠ 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ f' ∈ W, f' ≠ 0 ∧ leftGen D H f' = (k : ℂ) • f' := by
  have hf' : f ∈ ⨆ k : ℤ, Module.End.eigenspace (leftGen D H) (k : ℂ) :=
    iSup_eigenspace_leftGen hH ▸ Submodule.mem_top
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hf'
  by_contra! h
  refine h0 ?_
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have h1 := Module.End.mem_eigenspace_iff.1 (hv k)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [h1, Int.cast_zero, zero_smul]
  · exact absurd h1 (h k hk0 _ (mem_of_sum_mem_of_eigenspace hW v.support v
      (fun k ↦ Module.End.mem_eigenspace_iff.1 (hv k)) hf k hk) (Finsupp.mem_support_iff.1 hk))

/-- **The Casimir number in terms of matrix units**: with `u_{ij}` as in
`LGT.RepFunctions.IsColourBasis.casimir_eq_units`, `Σ_a T_a T_a = ½ Σ_{ij} u_{ij} u_{ji}`. -/
theorem IsColourBasis.sum_mul_self_eq_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {u : n → n → lieAlgebra D}
    (hu : ∀ i j a, ((u i j).val * (T a).val).trace = (T a).val j i) :
    ∑ a, (T a).val * (T a).val = (1 / 2 : ℂ) • ∑ i, ∑ j, (u i j).val * (u j i).val := by
  have h : ∀ (X Y : lieAlgebra D) a b,
      (leftGen D X (leftGen D Y (coeff D a b))).val 1 = (Y.val * X.val) a b := fun X Y a b ↦ by
    rw [leftGen_coeff, map_neg, map_sum, neg_apply, sum_apply, Matrix.mul_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_smul, smul_apply, leftGen_coeff_apply, map_one, Matrix.mul_one, mul_neg, neg_neg]
  ext a b
  have h1 := congrArg (fun f : Space D ↦ f.val 1) (hT.casimir_eq_units hu (coeff D a b))
  simp only [casimir_apply, sum_apply, smul_apply, h, ← Matrix.sum_apply] at h1
  rw [Finset.sum_comm] at h1
  exact h1

/-! ### Squares of electric fields -/

section Haar

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

theorem haarInner_add_left (f f' f'' : Space D) :
    haarInner μ hD hU (f + f') f'' = haarInner μ hD hU f f'' + haarInner μ hD hU f' f'' := by
  simp only [haarInner, conj_add, add_mul, map_add]

theorem haarInner_add_right (f f' f'' : Space D) :
    haarInner μ hD hU f (f' + f'') = haarInner μ hD hU f f' + haarInner μ hD hU f f'' := by
  simp only [haarInner, mul_add, map_add]

theorem haarInner_smul_left (r : ℂ) (f f' : Space D) :
    haarInner μ hD hU (r • f) f' = star r * haarInner μ hD hU f f' := by
  simp only [haarInner, conj_smul, smul_mul_assoc, map_smul, smul_eq_mul]

theorem haarInner_smul_right (r : ℂ) (f f' : Space D) :
    haarInner μ hD hU f (r • f') = r * haarInner μ hD hU f f' := by
  simp only [haarInner, mul_smul_comm, map_smul, smul_eq_mul]

variable [μ.IsMulLeftInvariant]

/-- **The adjoint of an electric field** in `L²(G)`: `⟨E_X f, f'⟩ = ⟨f, E_{X†} f'⟩`, for every `X`
in the Lie algebra. -/
theorem haarInner_leftGen_of_conjTranspose {X Y : lieAlgebra D} (h : Y.val = X.valᴴ)
    (f f' : Space D) :
    haarInner μ hD hU (leftGen D X f) f' = haarInner μ hD hU f (leftGen D Y f') := by
  have hA : (X + Y).val.IsHermitian := by
    change (X.val + Y.val).IsHermitian
    rw [h]
    exact isHermitian_add_conjTranspose _
  have hB : (Complex.I • (X - Y)).val.IsHermitian := by
    change (Complex.I • (X.val - Y.val)).IsHermitian
    rw [h]
    exact isHermitian_I_smul_sub_conjTranspose _
  have h1 : X = (1 / 2 : ℂ) • (X + Y) + (-Complex.I / 2) • (Complex.I • (X - Y)) := by
    rw [smul_smul, show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
      rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]]
    module
  have h2 : Y = (1 / 2 : ℂ) • (X + Y) + (Complex.I / 2) • (Complex.I • (X - Y)) := by
    rw [smul_smul, show Complex.I / 2 * Complex.I = (-1 / 2 : ℂ) by
      rw [div_mul_eq_mul_div, Complex.I_mul_I]]
    module
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  generalize X + Y = A at *
  generalize Complex.I • (X - Y) = B at *
  simp only [leftGen_add, leftGen_smul, LinearMap.add_apply, LinearMap.smul_apply,
    haarInner_add_left, haarInner_add_right, haarInner_smul_left, haarInner_smul_right,
    haarInner_leftGen μ hD hU hA, haarInner_leftGen μ hD hU hB]
  simp

/-- `‖E_X f‖² - ‖E_{X†} f‖² = ⟨f, E_{[X†, X]} f⟩` in `L²(G)`. -/
theorem haarInner_leftGen_self_sub {X Y : lieAlgebra D} (h : Y.val = X.valᴴ) (f : Space D) :
    haarInner μ hD hU (leftGen D X f) (leftGen D X f) -
      haarInner μ hD hU (leftGen D Y f) (leftGen D Y f) =
        haarInner μ hD hU f (leftGen D ⁅Y, X⁆ f) := by
  have h' : X.val = Y.valᴴ := by rw [h, conjTranspose_conjTranspose]
  rw [haarInner_leftGen_of_conjTranspose μ hD hU h, haarInner_leftGen_of_conjTranspose μ hD hU h',
    ← leftGen_lie, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_eq_add_neg,
    sub_eq_add_neg, haarInner_add_right, ← neg_one_smul ℂ (leftGen D X (leftGen D Y f)),
    haarInner_smul_right, neg_one_mul]

/-- **The bound of a square from below by a commutator**: `⟨f, E_{[X†, X]} f⟩ ≤ ‖E_X f‖²`. -/
theorem re_haarInner_lie_le {X Y : lieAlgebra D} (h : Y.val = X.valᴴ) (f : Space D) :
    (haarInner μ hD hU f (leftGen D ⁅Y, X⁆ f)).re ≤
      (haarInner μ hD hU (leftGen D X f) (leftGen D X f)).re := by
  rw [← haarInner_leftGen_self_sub μ hD hU h, Complex.sub_re]
  linarith [haarInner_self_nonneg μ hD hU (leftGen D Y f)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- **The electric energy as a sum of squares over the matrix units**: if `u_{ij}` are the
projections of the matrix units to the Lie algebra for the trace form, and `u_{ij}† = u_{ji}`, then
`⟨f, E² f⟩ = ½ Σ_{ij} ‖E_{u_{ij}} f‖²`. -/
theorem re_haarInner_casimir_eq_units (hT : IsColourBasis T) {u : n → n → lieAlgebra D}
    (hu : ∀ i j a, ((u i j).val * (T a).val).trace = (T a).val j i)
    (hu' : ∀ i j, (u i j).val = (u j i).valᴴ) (f : Space D) :
    (haarInner μ hD hU f (casimir T f)).re =
      (∑ i, ∑ j, (haarInner μ hD hU (leftGen D (u i j) f) (leftGen D (u i j) f)).re) / 2 := by
  rw [hT.casimir_eq_units hu, haarInner_smul_right, haarInner_sum_right]
  simp only [haarInner_sum_right, ← haarInner_leftGen_of_conjTranspose μ hD hU (hu' _ _)]
  rw [Finset.sum_comm, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]
  simp only [Complex.re_sum]
  ring

/-- The part of a sum of nonnegative numbers `q_{xy}` in two rows and two columns. -/
theorem sum_cross_le_sum {q : n → n → ℝ} (hq : ∀ x y, 0 ≤ q x y) {a b : n} (hab : a ≠ b) :
    q a a + q a b + q b a + q b b +
      ∑ y ∈ (Finset.univ.erase a).erase b, (q a y + q b y + q y a + q y b) ≤
        ∑ x, ∑ y, q x y := by
  have h : ∀ r : n → ℝ, ∑ x, r x = r a + (r b + ∑ y ∈ (Finset.univ.erase a).erase b, r y) :=
    fun r ↦ by
      rw [Finset.add_sum_erase _ _ (by simp [hab.symm]), Finset.add_sum_erase _ _ (by simp)]
  rw [h fun x ↦ ∑ y, q x y, h (q a), h (q b)]
  have h1 : ∑ y ∈ (Finset.univ.erase a).erase b, (q y a + q y b) ≤
      ∑ y ∈ (Finset.univ.erase a).erase b, ∑ z, q y z := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [h (q y)]
    linarith [Finset.sum_nonneg fun z (_ : z ∈ (Finset.univ.erase a).erase b) ↦ hq y z]
  simp only [Finset.sum_add_distrib] at h1 ⊢
  linarith

/-! ### The gap -/

omit [μ.IsMulLeftInvariant] in
include μ hD hU in
/-- **A lower bound for the nonzero eigenvalues of the electric energy from one weight.** Let `H_s`
be elements of the Lie algebra with `H_s³ = H_s`, closed under `H ↦ -H`, that generate the Lie
algebra as an ideal. If `α ‖E_{H_s} f‖² + β ⟨f, E_{H_s} f⟩ ≤ ⟨f, E² f⟩` for all `s` and all `f`,
with `α, β ≥ 0`, every nonzero eigenvalue of `E²` is at least `α + β`. -/
theorem add_le_casimir_eigenvalue [μ.IsOpenPosMeasure] (hT : IsColourBasis T) {κ : Type*}
    {H : κ → lieAlgebra D} (hH : ∀ s, (H s).val * (H s).val * (H s).val = (H s).val)
    (hneg : ∀ s, ∃ s', H s' = -H s)
    (hspan : LieSubmodule.lieSpan ℂ (lieAlgebra D) (Set.range H) = ⊤) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β)
    (hle : ∀ s f, α * (haarInner μ hD hU (leftGen D (H s) f) (leftGen D (H s) f)).re +
      β * (haarInner μ hD hU f (leftGen D (H s) f)).re ≤ (haarInner μ hD hU f (casimir T f)).re)
    {f : Space D} (hf : f ≠ 0) {t : ℝ} (ht : casimir T f = (t : ℂ) • f) : t = 0 ∨ α + β ≤ t := by
  refine or_iff_not_imp_left.2 fun ht0 ↦ ?_
  set W := Module.End.eigenspace (casimir T) (t : ℂ) with hW
  have hWi : ∀ X, ∀ f ∈ W, leftGen D X f ∈ W := fun X f hf ↦ by
    rw [hW, Module.End.mem_eigenspace_iff] at hf ⊢
    rw [← mul_apply_eq_comp, (commute_casimir_leftGen hT X).eq, mul_apply_eq_comp, hf, map_smul]
  -- a field `E_{H_s}` that does not vanish on the eigenspace
  obtain ⟨s, g, hg, hs⟩ : ∃ s, ∃ g ∈ W, leftGen D (H s) g ≠ 0 := by
    by_contra! h
    let I : LieIdeal ℂ (lieAlgebra D) :=
      { carrier := {X | ∀ f ∈ W, leftGen D X f = 0}
        add_mem' := fun {X Y} hX hY f hf ↦ by
          rw [leftGen_add, LinearMap.add_apply, hX f hf, hY f hf, add_zero]
        zero_mem' := fun f _ ↦ by rw [← leftGenₗ_apply, map_zero, LinearMap.zero_apply]
        smul_mem' := fun r X hX f hf ↦ by
          rw [leftGen_smul, LinearMap.smul_apply, hX f hf, smul_zero]
        lie_mem := fun {X Y} hY f hf ↦ by
          rw [← leftGen_lie, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hY f hf,
            hY _ (hWi X f hf), map_zero, sub_zero] }
    have h1 : (⊤ : LieIdeal ℂ (lieAlgebra D)) ≤ I := hspan ▸ LieSubmodule.lieSpan_le.2 (by
      rintro _ ⟨s, rfl⟩
      exact h s)
    have h2 : casimir T f = 0 := by
      rw [casimir_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [show leftGen D (T a) f = 0 from
        h1 (LieSubmodule.mem_top (T a)) f (Module.End.mem_eigenspace_iff.2 ht), map_zero]
    rw [ht] at h2
    exact (smul_ne_zero (Complex.ofReal_ne_zero.2 ht0) hf) h2
  obtain ⟨s, k, hk, g, hg, hg0, hgk⟩ : ∃ s, ∃ k : ℤ, 1 ≤ k ∧ ∃ g ∈ W, g ≠ 0 ∧
      leftGen D (H s) g = (k : ℂ) • g := by
    obtain ⟨k, hk, g', hg', hg0, hgk⟩ := exists_int_ne_zero_of_leftGen (hH s) (hWi _) hg hs
    rcases lt_or_gt_of_ne hk with hk | hk
    · obtain ⟨s', hs'⟩ := hneg s
      refine ⟨s', -k, by omega, g', hg', hg0, ?_⟩
      rw [hs', ← leftGenₗ_apply, map_neg, LinearMap.neg_apply, leftGenₗ_apply, hgk]
      push_cast
      rw [neg_smul]
    · exact ⟨s, k, hk, g', hg', hg0, hgk⟩
  have hN : 0 < (haarInner μ hD hU g g).re := (haarInner_self_nonneg μ hD hU g).lt_of_ne'
    fun h1 ↦ hg0 ((haarInner_self_eq_zero μ hD hU).1 (by
      rw [haarInner_self] at h1 ⊢
      rw [Complex.ofReal_re] at h1
      rw [h1, Complex.ofReal_zero]))
  have h1 := hle s g
  rw [hgk, Module.End.mem_eigenspace_iff.1 hg, haarInner_smul_left, haarInner_smul_right,
    haarInner_smul_right, Complex.re_ofReal_mul, show star (k : ℂ) = ((k : ℝ) : ℂ) by simp,
    show (k : ℂ) = ((k : ℝ) : ℂ) by simp, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_of_mul_le_mul_right (le_trans ?_ h1) hN
  have h2 : α ≤ α * (k * k) := le_mul_of_one_le_right hα (by nlinarith)
  have h3 : β ≤ β * k := le_mul_of_one_le_right hβ hk'
  nlinarith

end Haar

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

include hD hU in
/-- **The value of the link gap of a compact connected group** is any positive lower bound for the
nonzero eigenvalues of the electric energy, since only the constants have no electric energy. -/
theorem HasLinkGap.of_connected [ConnectedSpace G] (hT : IsColourBasis T) {c : ℝ} (hc : 0 < c)
    (h : ∀ f : Space D, f ≠ 0 → ∀ t : ℝ, casimir T f = (t : ℂ) • f → t = 0 ∨ c ≤ t) :
    HasLinkGap T c := by
  obtain ⟨c', hc'⟩ := exists_hasLinkGap hD hU hT
  exact .of_eigenvalue hc (fun f ↦ hc'.casimir_eq_zero_iff.1) h

/-! ### Invariant bilinear forms -/

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- **The Lie algebra of a group that preserves a bilinear form**: if `D(g) B D(g)ᵀ = B` for all
`g`, then `X B + B Xᵀ = 0` for `X` in the Lie algebra. -/
theorem mul_add_mul_transpose_eq_zero {B : Matrix n n ℂ} (hB : ∀ g, D g * B * (D g)ᵀ = B)
    (X : lieAlgebra D) : X.val * B + B * X.valᵀ = 0 := by
  ext a b
  have h : ∑ d, (∑ c, B c d • coeff D a c) * coeff D b d = algebraMap ℂ (Space D) (B a b) :=
    ext fun g ↦ by
      rw [sum_apply]
      have h1 := congrFun (congrFun (hB g) a) b
      rw [Matrix.mul_apply] at h1
      refine Eq.trans (Finset.sum_congr rfl fun d _ ↦ ?_) h1
      rw [mul_apply, sum_smul_apply, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [coeff_apply, mul_comm (B _ _)]
  have h2 := congrArg (fun f : Space D ↦ (leftGen D X f).val 1) h
  simp only [map_sum, leftGen_mul, leftGen_algebraMap, map_smul, sum_apply, add_apply, mul_apply,
    smul_apply, leftGen_coeff_apply, coeff_apply, map_one, Matrix.mul_one, Matrix.one_apply,
    Finset.sum_add_distrib] at h2
  replace h2 := h2.trans (rfl : _ = (0 : ℂ))
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_neg, Finset.sum_neg_distrib,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h2
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply]
  simp only [mul_comm (B _ _)] at h2 ⊢
  linear_combination -h2

end RepFunctions

end LGT

end
