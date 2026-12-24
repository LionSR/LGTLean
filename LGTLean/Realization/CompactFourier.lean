/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactPeterWeyl
import LGTLean.Realization.FiniteFourier
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.Holder

/-!
# The non-Abelian Fourier transform of a compact group

For a compact gauge group `G` the link space is `L²(G)` for the normalized Haar measure, with the
multiplication operators of the functions of the group element and the representation states
`|J m n⟩`, `⟨g | J m n⟩ = √(dim J) D^J_{mn}(g)` (arXiv:1409.3085v2, equation `Fourier`, lines
93–101, "any finite or compact Lie group"; `|G|` is the total mass of the Haar measure, here one).
This file proves, for every compact topological group:

* the great orthogonality theorem `∫ conj(D^J_{mn}) D^K_{m'n'} dg = δ / dim J`, from which the
  normalization follows (`LGT.CompactFourier.integral_star_mul_of_ne`,
  `LGT.CompactFourier.integral_star_mul_self`);
* the representation states form an orthonormal basis of `L²(G)`
  (`LGT.CompactFourier.representationBasis`), when `J` runs over the irreducible unitary
  representations; completeness is the Peter–Weyl theorem;
* such a family of representations exists (`LGT.CompactFourier.isIrrepFamily_out`);
* Proposition 3 (lines 460–483): the matrix elements of the link variable
  `⟨g|U^j_{mm'}|h⟩ = D^j_{mm'}(g) δ(g, h)` (`gUh`), the operator of multiplication by `D^j_{mm'}`
  (`LGT.CompactFourier.linkVariable`), are
  `⟨K N N'|U^j_{mm'}|J M M'⟩ = √(dim J/dim K) Σ_α ⟨J M j m|K N α⟩ ⟨K N' α|J M' j m'⟩`
  (`LGT.CompactFourier.inner_linkVariable_eq_sum`), with the multiplicity label `α` that the source
  omits, and as printed when `K` occurs in `J ⊗ j` once
  (`LGT.CompactFourier.inner_linkVariable_eq_mul`).

The finite group is the special case of the discrete topology and is treated, on the
group-algebra side, in `LGTLean/Realization/FiniteFourier.lean`. The family is given by its
properties, as there: irreducible, pairwise inequivalent, and complete
(`LGT.CompactGroup.IsComplete`).

**Local fix (multiplicity labels):** as in `LGTLean/Realization/FiniteFourier.lean`; see
`docs/paper-gaps/zb14_finite_fourier_scope.tex`.

## Main definitions

* `LGT.CompactFourier.IsIrrepFamily` — the irreducible unitary representations.
* `LGT.CompactFourier.repState` — the state `|J m n⟩`.
* `LGT.CompactFourier.representationBasis` — the orthonormal basis of the representation states.
* `LGT.CompactFourier.linkVariable` — the link variable `U^j_{mm'}`.
-/

open MeasureTheory Matrix LGT.CompactGroup
open scoped InnerProductSpace ComplexConjugate Kronecker

noncomputable section

namespace LGT

namespace CompactFourier

variable {G : Type*} [Group G] [TopologicalSpace G]

section Average

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The entrywise integral of a matrix-valued function. -/
def average {l l' : Type*} (F : G → Matrix l l' ℂ) : Matrix l l' ℂ :=
  Matrix.of fun i j ↦ ∫ g, F g i j ∂μ

/-- The averaged matrix `∫ A(g) X B(g)† dμ(g)`. -/
def twirl (A : G → Matrix m m ℂ) (B : G → Matrix n n ℂ) (X : Matrix m n ℂ) : Matrix m n ℂ :=
  average μ fun g ↦ A g * X * (B g)ᴴ

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem integrable_entry {l l' : Type*} {F : G → Matrix l l' ℂ} (hF : Continuous F) (i : l)
    (j : l') : Integrable (fun g ↦ F g i j) μ :=
  (hF.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem mul_average {l l' k : Type*} [Fintype l] {F : G → Matrix l l' ℂ} (hF : Continuous F)
    (Y : Matrix k l ℂ) : Y * average μ F = average μ fun g ↦ Y * F g := by
  ext i j
  simp only [average, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_entry μ hF a j).const_mul (Y i a)]
  simp only [integral_const_mul]

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem average_mul {l l' k : Type*} [Fintype l'] {F : G → Matrix l l' ℂ} (hF : Continuous F)
    (Z : Matrix l' k ℂ) : average μ F * Z = average μ fun g ↦ F g * Z := by
  ext i j
  simp only [average, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum _ fun a _ ↦ (integrable_entry μ hF i a).mul_const (Z a j)]
  simp only [integral_mul_const]

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem trace_average {l : Type*} [Fintype l] {F : G → Matrix l l ℂ} (hF : Continuous F) :
    (average μ F).trace = ∫ g, (F g).trace ∂μ :=
  (integral_finsetSum _ fun a _ ↦ integrable_entry μ hF a a).symm

/-- **The average intertwines**: `A(h) T = T B(h)` for `T = ∫ A(g) X B(g)† dμ(g)` and unitary
representations, by the invariance of the measure. -/
theorem mul_twirl_eq (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ) (hA : Continuous A)
    (hB : Continuous B) (hBu : ∀ g, B g ∈ unitaryGroup n ℂ) (X : Matrix m n ℂ) (h : G) :
    A h * twirl μ A B X = twirl μ A B X * B h := by
  have hBh : B h * (B h)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (hBu h)
  have hBh' : (B h)ᴴ * B h = 1 := Matrix.mem_unitaryGroup_iff'.1 (hBu h)
  have hF : Continuous fun g ↦ A g * X * (B g)ᴴ :=
    (hA.matrix_mul continuous_const).matrix_mul hB.matrix_conjTranspose
  have key : A h * twirl μ A B X * (B h)ᴴ = twirl μ A B X := by
    rw [twirl, mul_average μ hF, average_mul μ (continuous_const.matrix_mul hF)]
    ext i j
    rw [average, Matrix.of_apply, average, Matrix.of_apply,
      ← integral_mul_left_eq_self (fun g ↦ (A g * X * (B g)ᴴ) i j) h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc A h * twirl μ A B X = A h * twirl μ A B X * ((B h)ᴴ * B h) := by rw [hBh', Matrix.mul_one]
    _ = twirl μ A B X * B h := by rw [← Matrix.mul_assoc, key]

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] [DecidableEq m] [DecidableEq n] in
/-- The trace of the average against an intertwiner. -/
theorem trace_mul_twirl {A : G → Matrix m m ℂ} {B : G → Matrix n n ℂ} (hA : Continuous A)
    (hB : Continuous B) (X : Matrix m n ℂ) (Y : Matrix n m ℂ)
    (hY : ∀ g, (B g)ᴴ * Y * A g = Y) : (Y * twirl μ A B X).trace = (Y * X).trace := by
  have hF : Continuous fun g ↦ A g * X * (B g)ᴴ :=
    (hA.matrix_mul continuous_const).matrix_mul hB.matrix_conjTranspose
  have h : ∀ g, (Y * (A g * X * (B g)ᴴ)).trace = (Y * X).trace := fun g ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hY]
  rw [twirl, mul_average μ hF, trace_average μ (continuous_const.matrix_mul hF)]
  simp [h]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
/-- The average of a matrix unit is the matrix of integrals of products of coefficients. -/
theorem twirl_single_apply (A : G → Matrix m m ℂ) (B : G → Matrix n n ℂ) (a : m) (b : n) (i : m)
    (j : n) : twirl μ A B (Matrix.single a b 1) i j = ∫ g, A g i a * conj (B g j b) ∂μ := by
  simp only [twirl, average, Matrix.of_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

end Average

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-- **The irreducible unitary representations of a compact group**: a family of continuous unitary
matrix representations, irreducible, pairwise inequivalent, and containing every irreducible one up
to equivalence. Source: arXiv:1409.3085v2, lines 76–86. -/
structure IsIrrepFamily (D : ∀ J, G →* Matrix (d J) (d J) ℂ) : Prop where
  continuous : ∀ J, Continuous (D J)
  unitary : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ
  irreducible : ∀ J, (mulVecRepresentation (D J)).IsIrreducible
  inequivalent : Pairwise fun J K ↦
    IsEmpty ((mulVecRepresentation (D J)).Equiv (mulVecRepresentation (D K)))
  complete : IsComplete D

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {D : ∀ J, G →* Matrix (d J) (d J) ℂ} (hD : IsIrrepFamily D)
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

/-! ### The great orthogonality theorem -/

namespace IsIrrepFamily

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include hD in
/-- An irreducible representation has positive dimension. -/
theorem nonempty (J : ι) : Nonempty (d J) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hD.irreducible J
  obtain ⟨P, Q, hPQ⟩ := this.exists_pair_ne
  exact hPQ (Subrepresentation.ext (Subsingleton.elim _ _))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
include hD in
theorem card_ne_zero (J : ι) : (Fintype.card (d J) : ℂ) ≠ 0 := by
  have := hD.nonempty J
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

end IsIrrepFamily

include hD in
/-- **Great orthogonality, inequivalent representations**:
`∫ D^J_{ab}(g) conj(D^K_{cd}(g)) dμ(g) = 0` for `J ≠ K`. -/
theorem integral_star_mul_of_ne {J K : ι} (hJK : J ≠ K) (a b : d J) (c e : d K) :
    ∫ g, D J g a b * conj (D K g c e) ∂μ = 0 := by
  have := hD.irreducible J
  have := hD.irreducible K
  have := hD.inequivalent hJK.symm
  have h := FiniteFourier.eq_zero_of_isEmpty_equiv (D K) (D J)
    (mul_twirl_eq μ (D J) (D K) (hD.continuous J) (hD.continuous K) (hD.unitary K)
      (Matrix.single b e 1))
  rw [← twirl_single_apply, h, Matrix.zero_apply]

include hD in
/-- **Great orthogonality, one representation**:
`∫ D^J_{ab}(g) conj(D^J_{ce}(g)) dμ(g) = δ_{ac} δ_{be} / dim J`. -/
theorem integral_star_mul_self (J : ι) (a b c e : d J) :
    ∫ g, D J g a b * conj (D J g c e) ∂μ =
      if a = c ∧ b = e then (Fintype.card (d J) : ℂ)⁻¹ else 0 := by
  have := hD.irreducible J
  have hc := hD.continuous J
  obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (D J)
    (mul_twirl_eq μ (D J) (D J) hc hc (hD.unitary J) (Matrix.single b e 1))
  have htr := trace_mul_twirl μ hc hc (Matrix.single b e 1) 1 fun g ↦ by
    rw [Matrix.mul_one]
    exact Matrix.mem_unitaryGroup_iff'.1 (hD.unitary J g)
  rw [Matrix.one_mul, Matrix.one_mul, ← hz] at htr
  have hz' : (Fintype.card (d J) : ℂ) * z = if b = e then 1 else 0 := by
    rw [Matrix.scalar_apply, Matrix.trace_diagonal] at htr
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
    rw [htr]
    split_ifs with h
    · subst h; simp
    · exact Matrix.trace_single_eq_of_ne _ _ _ h
  rw [← twirl_single_apply, ← hz, Matrix.scalar_apply, Matrix.diagonal_apply]
  have h0 := hD.card_ne_zero J
  by_cases hac : a = c
  · simp only [hac, true_and, ite_true]
    have hz'' : z = (Fintype.card (d J) : ℂ)⁻¹ * if b = e then 1 else 0 := by
      rw [← hz', inv_mul_cancel_left₀ h0]
    rw [hz'']
    split_ifs <;> simp
  · simp [hac]

/-! ### The representation states -/

/-- **The representation state** `|J m n⟩`, `⟨g|J m n⟩ = √(dim J) D^J_{mn}(g)`.
Source: arXiv:1409.3085v2, `Fourier`, lines 93–96. -/
def repState (p : Σ J, d J × d J) : Lp ℂ 2 μ :=
  ((√(Fintype.card (d p.1) : ℝ) : ℝ) : ℂ) • toL2 μ (coeffMap D hD.continuous p.1 p.2.1 p.2.2)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
/-- The function of the state `|J m n⟩`. -/
theorem coeFn_repState (p : Σ J, d J × d J) :
    repState hD μ p =ᵐ[μ] fun g ↦
      ((√(Fintype.card (d p.1) : ℝ) : ℝ) : ℂ) * D p.1 g p.2.1 p.2.2 := by
  filter_upwards [Lp.coeFn_smul ((√(Fintype.card (d p.1) : ℝ) : ℝ) : ℂ)
      (toL2 μ (coeffMap D hD.continuous p.1 p.2.1 p.2.2)),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (coeffMap D hD.continuous p.1 p.2.1 p.2.2)]
    with g h h'
  rw [repState, h, Pi.smul_apply, h']
  rfl

/-- **The representation states are orthonormal**; the normalization is that of the great
orthogonality theorem (arXiv:1409.3085v2, lines 97–98). -/
theorem orthonormal_repState : Orthonormal ℂ (repState hD μ) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨J, m, n⟩ ⟨K, m', n'⟩
  simp only [repState, inner_smul_left, inner_smul_right, ContinuousMap.inner_toLp,
    coeffMap_apply, Complex.conj_ofReal]
  by_cases hJK : K = J
  · subst hJK
    rw [integral_star_mul_self hD μ]
    have h0 := hD.card_ne_zero K
    have hs : ((√(Fintype.card (d K) : ℝ) : ℝ) : ℂ) * ((√(Fintype.card (d K) : ℝ) : ℝ) : ℂ) =
        Fintype.card (d K) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    by_cases h : m' = m ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ite_true]
      rw [← mul_assoc, hs, mul_inv_cancel₀ h0]
    · have h' : ¬ ((⟨K, m, n⟩ : Σ J, d J × d J) = ⟨K, m', n'⟩) := fun e ↦ h (by
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at e
        exact ⟨e.1.symm, e.2.symm⟩)
      simp only [h, h', ite_false, mul_zero]
  · have h' : ¬ ((⟨J, m, n⟩ : Σ J, d J × d J) = ⟨K, m', n'⟩) := fun e ↦
      hJK (congrArg Sigma.fst e).symm
    rw [integral_star_mul_of_ne hD μ hJK]
    simp only [h', ite_false, mul_zero]

/-- **The representation basis**: the states `|J m n⟩` form an orthonormal basis of `L²(G)`.
Source: arXiv:1409.3085v2, lines 93–101. -/
def representationBasis : HilbertBasis (Σ J, d J × d J) ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_repState hD μ) <| by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦
      eq_zero_of_forall_inner_coeff_eq_zero D hD.continuous μ hD.complete fun J m n ↦ ?_
    have h := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨⟨J, m, n⟩, rfl⟩)
    rw [repState, inner_smul_left, mul_eq_zero] at h
    refine h.resolve_left ?_
    have := hD.nonempty J
    simp

@[simp]
theorem coe_representationBasis : ⇑(representationBasis hD μ) = repState hD μ :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The link variable -/

/-- **The link variable** `U^j_{mm'}` on `L²(G)`, `⟨g|U^j_{mm'}|h⟩ = D^j_{mm'}(g) δ(g, h)`: the
operator of multiplication by the matrix coefficient. Source: arXiv:1409.3085v2, `gUh`. -/
def linkVariable {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
    (hDj : Continuous Dj) (m m' : n) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2
    (ContinuousMap.toLp ⊤ μ ℂ ⟨fun g ↦ Dj g m m', hDj.matrix_elem m m'⟩)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
/-- `(U^j_{mm'} f)(g) = D^j_{mm'}(g) f(g)`. -/
theorem coeFn_linkVariable {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
    (hDj : Continuous Dj) (m m' : n) (f : Lp ℂ 2 μ) :
    linkVariable μ hDj m m' f =ᵐ[μ] fun g ↦ Dj g m m' * f g := by
  let D' : C(G, ℂ) := ⟨fun g ↦ Dj g m m', hDj.matrix_elem m m'⟩
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
      (ContinuousMap.toLp ⊤ μ ℂ D') f, ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μ D']
    with g h h'
  refine h.trans ?_
  rw [h']
  rfl

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
/-- **The link variable in the representation basis**, the matrix element from which the proof of
Proposition 3 starts (arXiv:1409.3085v2, lines 469–474):
`⟨K N N'|U^j_{mm'}|J M M'⟩ = √(dim J) √(dim K) ∫ D^K_{NN'}(g)^* D^j_{mm'}(g) D^J_{MM'}(g) dg`. -/
theorem inner_linkVariable {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
    (hDj : Continuous Dj) (m m' : n) (J K : ι) (M M' : d J) (N N' : d K) :
    ⟪repState hD μ ⟨K, N, N'⟩, linkVariable μ hDj m m' (repState hD μ ⟨J, M, M'⟩)⟫_ℂ =
      ((√(Fintype.card (d J) : ℝ) * √(Fintype.card (d K) : ℝ) : ℝ) : ℂ) *
        ∫ g, conj (D K g N N') * Dj g m m' * D J g M M' ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_repState hD μ ⟨K, N, N'⟩, coeFn_repState hD μ ⟨J, M, M'⟩,
    coeFn_linkVariable μ hDj m m' (repState hD μ ⟨J, M, M'⟩)] with g h1 h2 h3
  rw [h1, h3, h2, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- **Proposition 3 of arXiv:1409.3085v2 for a compact group** (`Uj`, lines 480–482, with the
multiplicity label): let `C_α`, `α` the multiplicity label, be the Clebsch–Gordan coefficients
`⟨K N α|J M j m⟩ = C_α(N, (M, m))` of `K` in `J ⊗ j`, that is, a basis of the intertwiners
`D_K(g) C = C (D_J(g) ⊗ D^j(g))`, orthonormal in the normalization
`Σ_{N M m} ⟨J M j m|K N α⟩ ⟨K N β|J M j m⟩ = dim K δ_{αβ}` of an isometric embedding. Then
`⟨K N N'|U^j_{mm'}|J M M'⟩ = √(dim J/dim K) Σ_α ⟨J M j m|K N α⟩ ⟨K N' α|J M' j m'⟩`. -/
theorem inner_linkVariable_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {Dj : G →* Matrix n n ℂ} (hDj : Continuous Dj) (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι)
    {α : Type*} [Fintype α] [DecidableEq α] (C : α → Matrix (d K) (d J × n) ℂ)
    (hC : ∀ a g, D K g * C a = C a * (D J g ⊗ₖ Dj g))
    (hCorth : ∀ a b, ((C a)ᴴ * C b).trace = if a = b then (Fintype.card (d K) : ℂ) else 0)
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ, (∀ g, D K g * T = T * (D J g ⊗ₖ Dj g)) →
      T ∈ Submodule.span ℂ (Set.range C))
    (m m' : n) (M M' : d J) (N N' : d K) :
    ⟪repState hD μ ⟨K, N, N'⟩, linkVariable μ hDj m m' (repState hD μ ⟨J, M, M'⟩)⟫_ℂ =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        ∑ a, conj (C a N (M, m)) * C a N' (M', m') := by
  -- the representation `J ⊗ j`
  let E : G →* Matrix (d J × n) (d J × n) ℂ :=
    { toFun := fun g ↦ D J g ⊗ₖ Dj g
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [Matrix.mul_kronecker_mul] }
  have hE : ∀ g, E g = D J g ⊗ₖ Dj g := fun _ ↦ rfl
  have hEc : Continuous E := continuous_matrix fun a b ↦
    ((hD.continuous J).matrix_elem a.1 b.1).mul (hDj.matrix_elem a.2 b.2)
  have hEu : ∀ g, E g ∈ unitaryGroup (d J × n) ℂ := fun g ↦
    Matrix.kronecker_mem_unitary (hD.unitary J g) (hUj g)
  have hKc := hD.continuous K
  have hcard : (Fintype.card (d K) : ℂ) ≠ 0 := hD.card_ne_zero K
  -- the twirl of the matrix unit `X`
  set X : Matrix (d K) (d J × n) ℂ := Matrix.single N' (M', m') 1
  set P := twirl μ (D K) E X with hP
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hCspan P (mul_twirl_eq μ (D K) E hKc hEc hEu X))
  have htr : ∀ b, ((C b)ᴴ * P).trace = conj (C b N' (M', m')) := fun b ↦ by
    rw [hP, trace_mul_twirl μ hKc hEc X (C b)ᴴ fun g ↦ ?_]
    · rw [Matrix.trace_mul_single]
      simp
    · have h1 : (D K g)ᴴ * C b * E g = C b := by
        rw [Matrix.mul_assoc, hE, ← hC, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
          Matrix.mem_unitaryGroup_iff'.1 (hD.unitary K g), Matrix.one_mul]
      conv_rhs => rw [← h1]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
  have hc' : ∀ b, c b = conj (C b N' (M', m')) / Fintype.card (d K) := fun b ↦ by
    have h := htr b
    rw [← hc, Matrix.mul_sum, Matrix.trace_sum] at h
    simp only [Matrix.mul_smul, Matrix.trace_smul, hCorth, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h, mul_div_cancel_right₀ _ hcard]
  -- the entry `(N, (M, m))` of the twirl
  have hentry : ∫ g, conj (D K g N N') * Dj g m m' * D J g M M' ∂μ =
      (Fintype.card (d K) : ℂ)⁻¹ * ∑ a, conj (C a N (M, m)) * C a N' (M', m') := by
    have h := congrFun₂ hc N (M, m)
    rw [hP, twirl_single_apply, Matrix.sum_apply] at h
    have h' := congrArg conj h
    rw [← integral_conj, map_sum] at h'
    calc _ = ∫ g, conj (D K g N N' * conj (E g (M, m) (M', m'))) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
          simp only [hE, Matrix.kronecker_apply, map_mul, Complex.conj_conj]
          ring
      _ = _ := by
          rw [← h', Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Matrix.smul_apply, smul_eq_mul, hc', map_mul, map_div₀, Complex.conj_conj,
            Complex.conj_natCast]
          ring
  rw [inner_linkVariable, hentry, ← mul_assoc]
  congr 1
  have hdK : (0 : ℝ) < Fintype.card (d K) := by
    have := hD.nonempty K
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.sqrt_div' _ hdK.le, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul]
  congr 1
  have ht : (√(Fintype.card (d K) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hdK).ne'
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  nth_rewrite 2 [← Real.mul_self_sqrt hdK.le]
  field_simp

/-- **Proposition 3 of arXiv:1409.3085v2 as printed** (`Uj`, lines 480–482), for a compact group and
`K` occurring in `J ⊗ j` once:
`⟨K N N'|U^j_{mm'}|J M M'⟩ = √(dim J/dim K) ⟨J M j m|K N⟩ ⟨K N'|J M' j m'⟩`. -/
theorem inner_linkVariable_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Dj : G →* Matrix n n ℂ} (hDj : Continuous Dj) (hUj : ∀ g, Dj g ∈ unitaryGroup n ℂ) (J K : ι)
    (C : Matrix (d K) (d J × n) ℂ) (hC : ∀ g, D K g * C = C * (D J g ⊗ₖ Dj g))
    (hCorth : (Cᴴ * C).trace = Fintype.card (d K))
    (hCspan : ∀ T : Matrix (d K) (d J × n) ℂ, (∀ g, D K g * T = T * (D J g ⊗ₖ Dj g)) →
      T ∈ ℂ ∙ C)
    (m m' : n) (M M' : d J) (N N' : d K) :
    ⟪repState hD μ ⟨K, N, N'⟩, linkVariable μ hDj m m' (repState hD μ ⟨J, M, M'⟩)⟫_ℂ =
      ((√((Fintype.card (d J) : ℝ) / Fintype.card (d K)) : ℝ) : ℂ) *
        (conj (C N (M, m)) * C N' (M', m')) := by
  rw [inner_linkVariable_eq_sum hD μ hDj hUj J K (fun _ : Unit ↦ C) (fun _ ↦ hC)
    (fun _ _ ↦ by simpa using hCorth) (fun T hT ↦ by simpa [Set.range_const] using hCspan T hT)]
  simp

/-! ### Existence of the family of irreducible representations -/

section Existence

variable (G)

/-- An irreducible continuous unitary matrix representation of `G`. -/
structure UnitaryIrrep where
  /-- The dimension. -/
  dim : ℕ
  /-- The representation. -/
  rep : G →* Matrix (Fin dim) (Fin dim) ℂ
  continuous : Continuous rep
  unitary : ∀ g, rep g ∈ unitaryGroup (Fin dim) ℂ
  irreducible : (mulVecRepresentation rep).IsIrreducible

/-- Equivalence of representations. -/
instance unitaryIrrepSetoid : Setoid (UnitaryIrrep G) where
  r A B := Nonempty ((mulVecRepresentation A.rep).Equiv (mulVecRepresentation B.rep))
  iseqv := ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- **The irreducible unitary representations form a family** as in `IsIrrepFamily`: one
representative of every equivalence class. -/
theorem isIrrepFamily_out :
    IsIrrepFamily fun J : Quotient (unitaryIrrepSetoid G) ↦ J.out.rep where
  continuous J := J.out.continuous
  unitary J := J.out.unitary
  irreducible J := J.out.irreducible
  inequivalent J K hJK := ⟨fun e ↦ hJK (Quotient.out_equiv_out.1 ⟨e⟩)⟩
  complete n A hA hAu hAi := by
    let B : UnitaryIrrep G := ⟨n, A, hA, hAu, hAi⟩
    have h : (Quotient.mk (unitaryIrrepSetoid G) B).out ≈ B := Quotient.mk_out B
    obtain ⟨e⟩ := h
    exact ⟨Quotient.mk (unitaryIrrepSetoid G) B, ⟨e.symm⟩⟩

end Existence

end CompactFourier

end LGT
