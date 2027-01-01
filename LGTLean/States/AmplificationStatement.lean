/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PoissonWordOmission
import LGTLean.States.AncillaNearProduct
import TNLean.PEPS.AreaLaw.AmplificationProof

/-!
# The amplification for a state and a family of local constraints

The amplification step in the proof of the area law for spins (Proposition 10.2 of the manuscript)
improves a bound of the mutual information of a region `X` and of the complement of a collar
`S₀ ⊇ X` to a power of the scale as small as needed, at a larger distance. In TNLean it is stated
for the ground state of a Hamiltonian with one bound of the number of constraints for all sites and
with `q` states at every site. Here is the statement for **a unit vector and a finite family of
local constraints**, with a number of states that depends on the site and a number of constraints at
a site that may grow with the distance from `S₀` (`LGT.AreaLawInterface.AmplificationAt`).

The running time `t`, the radius `r` and the width `w` are not chosen: the three conditions which
the choice has to satisfy are hypotheses.

The statement is that of (Amp*) in `docs/conjectures/area_law_scan.md`. It is proved here if all
sites have the same number of states (`LGT.AreaLawInterface.amplificationAt_const`), with constants
that do not depend on this number. The general case follows from this one in
`LGTLean/States/AmplificationPadding.lean`. The proof for one dimension is that of TNLean with two
changes: the omission of the distant constraints is estimated by
`ManyBody.domainConstraintWord_omission_of_growth`, and the retained constraints are counted at the
sites near `S₀` only.

## Main definitions

* `LGT.AreaLawInterface.ConstraintFamily` — a family of constraints of a vector: positive
  contractions that annihilate it, with a gap and with tails.
* `LGT.AreaLawInterface.AmplificationAt` — the amplification for a region of the plane and for given
  numbers of states at the sites.

## Main results

* `LGT.AreaLawInterface.isNearProduct_of_amplification` — the amplification for sites of one
  dimension, with the conclusion that the state of `X` and a distant set is close to a product
  state. The dimension of the sites does not enter.
* `LGT.AreaLawInterface.amplificationAt_const` — **the amplification for sites of one dimension**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 10.2, as formalized in TNLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Matrix MeasureTheory QuantumCircuit ManyBody TNLean.PEPS.AreaLaw
open scoped Kronecker NNReal ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-- **A family of local constraints of the vector `Ω`** on the sites of a region of the plane, with
the gap `g` and the tails `C e^{-c l^α}`. -/
structure ConstraintFamily {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ}
    (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))) (κ : Type) [Fintype κ] (g C c α : ℝ) where
  /-- The site at which a constraint is anchored. -/
  anchor : κ → ↥Λ
  /-- The constraints. -/
  term : κ → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ
  nonneg : ∀ i, 0 ≤ term i
  le_one : ∀ i, term i ≤ 1
  mulVec_eq_zero : ∀ i, term i *ᵥ WithLp.ofLp Ω = 0
  gap : (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤ ∑ i, term i
  tail : ∀ i (l : ℕ), ‖term i - regionExpectation (X := fun v ↦ Fin (q v))
    (graphBall (planeDomainGraph Λ) (anchor i) l) (term i)‖ ≤ C * Real.exp (-(c * (l : ℝ) ^ α))

open Classical in
/-- The number of constraints anchored at a site. -/
def ConstraintFamily.count {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ}
    {Ω : EuclideanSpace ℂ (∀ v, Fin (q v))} {κ : Type} [Fintype κ] {g C c α : ℝ}
    (F : ConstraintFamily Ω κ g C c α) (x : ↥Λ) : ℕ :=
  (Finset.univ.filter fun i ↦ F.anchor i = x).card

/-- **The amplification** for a region `Λ` of the plane with `q v` states at the site `v`, for
constraints with the tails `C e^{-c l^α}`, and with the constants `A`, `v₁`, `γ` in the three
conditions on the time `t` and the radius `r`.

Let `Ω` be a unit vector with a family of constraints of gap `g ≤ 1`, and `X ⊆ S₀` sets of sites,
with `∑_{v ∈ X} log q_v ≤ C₂ n²`. At most `μ` constraints, `μ ≥ 1`, are anchored at a site within
distance `r` of `S₀`, and at most `ν e^{θ d(x, s)^α}`, `ν ≥ 1`, at every site `x`, for `s ∈ S₀`,
with `θ = min (c / 2) (c / (4 · 2^α)) / 2`. The states on `X`, `S₀ ∖ X` and `S₀` have weight at most
`n^{-2K}` on the eigenvalues `p` with `|- log p - S| > w`, `K = 4 (M + 2)`. With
`M₀ = e^{(I(X : S₀ᶜ) + 3 w) / 2}` the three errors are at most `n^{-3K}`. Then every part of `X` has
mutual information at most `24 (1 + C₂) n^{-M}` with every set outside the `2 r`-neighborhood of
`S₀`. -/
def AmplificationAt (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (C c α A v₁ γ : ℝ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (g : ℝ) (Ω : EuclideanSpace ℂ (∀ v, Fin (q v))), ‖Ω‖ = 1 →
  ∀ (F : ConstraintFamily Ω κ g C c α) (X S₀ : Finset ↥Λ), X ⊆ S₀ →
  ∀ (M n r : ℕ) (t w μ ν C₂ : ℝ), 2 ≤ n → g ≤ 1 → 0 ≤ t → 0 ≤ w → 1 ≤ μ → 1 ≤ ν →
    ∑ v ∈ X, Real.log (q v) ≤ C₂ * (n : ℝ) ^ 2 →
    (∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r, (F.count x : ℝ) ≤ μ) →
    (∀ x, ∀ s ∈ S₀, (planeDomainGraph Λ).Reachable x s → (F.count x : ℝ) ≤
      ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
        ((planeDomainGraph Λ).dist x s : ℝ) ^ α)) →
    (∀ B ∈ ({X, S₀ \ X, S₀} : Finset (Finset ↥Λ)),
      Entropy.surprisalTail (regionState_isHermitian (X := fun v ↦ Fin (q v)) B Ω).eigenvalues
        (regionEntropy (X := fun v ↦ Fin (q v)) Ω B) w ≤ ((n : ℝ) ^ (2 * (4 * (M + 2))))⁻¹) →
    let M₀ := Real.exp ((regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X S₀ᶜ + 3 * w) / 2)
    M₀ ^ 2 * Real.exp (-(g * t)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    A * ν * t * S₀.card * M₀ * Real.exp ((v₁ * μ + 1) * t - γ * (r : ℝ) ^ α) ≤
      ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    A * μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * M₀ * Real.exp (-(c / 2 * (r : ℝ) ^ α)) ≤
      ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    ∀ X' ⊆ X, ∀ J : Finset ↥Λ,
      Disjoint J (graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r)) →
        regionMutualInformation (β := fun v ↦ Fin (q v)) Ω X' J ≤ 24 * (1 + C₂) * ((n : ℝ) ^ M)⁻¹

/-! ### Sites of one dimension -/

section Constant

variable {Λ : Finset (ℤ × ℤ)} {q : ℕ} {κ : Type} [Fintype κ]

/-- The truncation of the retained constraints to balls of radius `r`, with a bound of the number
of constraints at the sites within distance `r` of `S` only. -/
theorem constraintWord_truncation_of_near [NeZero q] {C μ c α : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (a : κ → ↥Λ) (k : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) (hk₀ : ∀ i, 0 ≤ k i)
    (hk₁ : ∀ i, k i ≤ 1)
    (htail : ∀ i (l : ℕ), ‖k i - regionExpectation (graphBall (planeDomainGraph Λ) (a i) l) (k i)‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α))) (S : Finset ↥Λ) (r : ℕ)
    (hμx : ∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S r,
      ((Finset.univ.filter fun i : κ ↦ a i = x).card : ℝ) ≤ μ) (t : ℝ≥0) :
    let P := fun i : κ ↦ a i ∈ graphNeighborhood (planeDomainGraph Λ) S r
    let D := fun w : PoissonWord.Word κ ↦ contractionWord (fun i : {i // P i} ↦ k i)
      (PoissonWord.partitionWords P w).1.1 (PoissonWord.partitionWords P w).1.2
    let L := fun w : PoissonWord.Word κ ↦ contractionWord (fun i : {i // P i} ↦
        regionExpectation (graphBall (planeDomainGraph Λ) (a i) r) (k i))
      (PoissonWord.partitionWords P w).1.1 (PoissonWord.partitionWords P w).1.2
    Integrable (fun w ↦ ‖D w - L w‖) (PoissonWord.measure κ t) ∧
      (∫ w, ‖D w - L w‖ ∂PoissonWord.measure κ t) ≤
        2 * √C * μ * t * S.card * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c / 2 * (r : ℝ) ^ α)) ∧
      ∀ w, ‖L w‖ ≤ 1 ∧ L w ∈ supportedOperators (fun _ ↦ Fin q)
        (graphNeighborhood (planeDomainGraph Λ) S (2 * r) : Finset ↥Λ) := by
  classical
  intro P D L
  let kr := fun i : {i // P i} ↦ regionExpectation (graphBall (planeDomainGraph Λ) (a i) r) (k i)
  have hkr₀ (i : {i // P i}) : 0 ≤ kr i := Matrix.nonneg_iff_posSemidef.mpr
    (posSemidef_regionExpectation (Matrix.nonneg_iff_posSemidef.mp (hk₀ i)))
  have hkr₁ (i : {i // P i}) : kr i ≤ 1 :=
    (regionExpectation_mono (hk₁ i)).trans_eq regionExpectation_one
  set ε := √C * Real.exp (-(c / 2 * (r : ℝ) ^ α)) with hε_def
  have hε (i : {i // P i}) : ‖CFC.sqrt (1 - k i) - CFC.sqrt (1 - kr i)‖ ≤ ε := by
    refine (norm_sqrt_one_sub_sub_le (hk₁ i) (hkr₁ i)).trans ?_
    calc √‖k i - kr i‖ ≤ √(C * Real.exp (-(c * (r : ℝ) ^ α))) := Real.sqrt_le_sqrt (htail i r)
      _ = ε := by
          rw [Real.sqrt_mul hC, ← Real.exp_half, hε_def]
          ring_nf
  obtain ⟨hint, hle⟩ := integrable_and_integral_norm_contractionWord_retained_sub_le P
    (fun i : {i // P i} ↦ k i) kr (fun i ↦ hk₀ i) hkr₀ hε t
  refine ⟨hint, hle.trans ?_, fun w ↦ ⟨norm_contractionWord_le_one kr hkr₀ _ _,
    contractionWord_regionExpectation_mem_supportedOperators a _ _ _⟩⟩
  -- the retained labels, counted by their anchors near `S`
  have hcardP : (Fintype.card {i // P i} : ℝ) ≤ 2 * μ * S.card * (1 + (r : ℝ)) ^ 2 := by
    have h := card_filter_anchor_mem_graphNeighborhood_le (fun i : {i // P i} ↦ a i) hμ
      (fun x ↦ ?_) S r
    · rwa [Finset.filter_true_of_mem fun i _ ↦ i.property, Finset.card_univ] at h
    · by_cases hx : x ∈ graphNeighborhood (planeDomainGraph Λ) S r
      · refine le_trans ?_ (hμx x hx)
        exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
          (fun i hi ↦ by simpa using hi) Subtype.val_injective.injOn
      · rw [Finset.filter_false_of_mem fun i _ h ↦ hx (by rw [← h]; exact i.property)]
        simpa using hμ
  have hε0 : 0 ≤ ε := by positivity
  calc ε * Fintype.card {i // P i} * t ≤ ε * (2 * μ * S.card * (1 + (r : ℝ)) ^ 2) * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcardP hε0) t.property
    _ = _ := by rw [hε_def]; ring

omit [Fintype κ] in
/-- The output bound on a good realization of the clocks. -/
private theorem isNearProduct_of_realization [NeZero q]
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    {X Y N J : Finset ↥Λ} (hXY : Disjoint X Y) (hXN : X ⊆ N) (hJ : Disjoint J N)
    {blank : RegionalConfiguration q X → ℂ} (hblank : ‖WithLp.toLp 2 blank‖ = 1)
    {p : RegionalConfiguration q X → ℝ}
    {φ η v : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ}
    (hφ : φ = restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringCopy blank blank (restoringVector Ω X Y hXY)).ofLp)
    (hη : η = restoringTransport Ω X Y hXY *ᵥ
      (Entropy.restoringRestored p (restoringVector Ω X Y hXY)).ofLp)
    (hφ1 : ‖WithLp.toLp 2 φ‖ = 1) (hη1 : ‖WithLp.toLp 2 η‖ = 1)
    {Rp Bp : Matrix ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X))
      ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X)) ℂ}
    (hRsupp : Rp.submatrix (ancillaSplit q X) (ancillaSplit q X) ∈
      supportedOperators (fun _ ↦ Fin q)
        (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)))
    (hcol : Rp *ᵥ φ = Bp *ᵥ v) {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hζn : ‖WithLp.toLp 2 (Rp *ᵥ φ)‖ ≤ M₀)
    {k : κ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hkle : ∀ i, k i ≤ 1) (hkΩ : ∀ i, k i *ᵥ WithLp.ofLp Ω = 0)
    (P : κ → Prop) [DecidablePred P]
    (u : PoissonWord.Word κ) {Lt : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hLt : Lt ∈ supportedOperators (fun _ ↦ Fin q) N) {M n : ℕ} (hn1 : 1 ≤ n) :
    let I₂ := (1 : Matrix (RegionalConfiguration q X × RegionalConfiguration q X)
      (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)
    let Pg := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
    let ε : ℝ := ((n : ℝ) ^ (4 * (M + 2)))⁻¹
    let Dl := fun l : List κ ↦
      ((l.reverse.map fun i ↦ CFC.sqrt (1 - k i)).prod ⊗ₖ I₂) *ᵥ (Bp *ᵥ v)
    let Dret := contractionWord (fun i : {i // P i} ↦ k i)
      (PoissonWord.partitionWords P u).1.1 (PoissonWord.partitionWords P u).1.2
    ‖WithLp.toLp 2 ((Pg ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ))‖ ≤ 1 →
    (∀ L : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ,
      ‖WithLp.toLp 2 ((L ⊗ₖ I₂ * Rp)ᴴ *ᵥ η) - WithLp.toLp 2 φ‖ ≤
        3 * ε + ‖WithLp.toLp 2 (Lᴴ *ᵥ WithLp.ofLp Ω) - Ω‖) →
    ‖toEuclideanLin (contractionWord k u.1 u.2 ⊗ₖ I₂)
        (toEuclideanLin ((1 - Pg) ⊗ₖ I₂) (WithLp.toLp 2 (Rp *ᵥ φ)))‖ ≤ ε →
    ‖WithLp.toLp 2
        (Dl (List.ofFn u.2) - Dl ((List.ofFn u.2).filter fun i ↦ decide (P i)))‖ ≤ ε →
    M₀ * ‖Dret - Lt‖ ≤ ε →
    IsNearProduct (β := fun _ ↦ Fin q) Ω (X ∪ J) X J
      (9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2)) := by
  intro I₂ Pg ε Dl Dret hgr hadj hXu hYu hZu
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn1))
  have hsubk (A B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ) :
      (A - B) ⊗ₖ I₂ = A ⊗ₖ I₂ - B ⊗ₖ I₂ := by
    ext i j
    simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  let Dfull := contractionWord k u.1 u.2
  have hLζ : ‖WithLp.toLp 2 ((Lt ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ) -
      (Pg ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ))‖ ≤ 3 * ε := by
    refine norm_truncated_restoring_sub_le (D := Dfull ⊗ₖ I₂)
      (Dret := Dret ⊗ₖ I₂) (M₀ := M₀) ?_ ?_ ?_ ?_ hζn
    · rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul,
        contractionWord_mul_vecMulVec_self k hkle hkΩ]
    · have hsub : Rp *ᵥ φ - (Pg ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ) = ((1 - Pg) ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ) := by
        rw [hsubk, sub_mulVec, one_kronecker_one, one_mulVec]
      rw [hsub]
      exact hXu
    · rw [sub_mulVec, hcol]
      have h1 : Dfull = ((List.ofFn u.2).reverse.map fun i ↦ CFC.sqrt (1 - k i)).prod :=
        contractionWord_eq_prod_reverse k _ _
      have h2 : Dret = (((List.ofFn u.2).filter fun i ↦ decide (P i)).reverse.map
          fun i ↦ CFC.sqrt (1 - k i)).prod := contractionWord_partitionWords_fst P k u
      rw [h1, h2]
      exact hYu
    · rw [← hsubk]
      exact (mul_le_mul_of_nonneg_left (l2_opNorm_kronecker_one_le _)
        (zero_le_one.trans hM₀)).trans hZu
  have hfix : toEuclideanCLM (𝕜 := ℂ) Dretᴴ Ω = Ω := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM]
    exact conjTranspose_contractionWord_mulVec_self (fun i : {i // P i} ↦ k i)
      (fun i ↦ hkle i) (fun i ↦ hkΩ i) _ _
  have hLΩ : ‖WithLp.toLp 2 (Ltᴴ *ᵥ WithLp.ofLp Ω) - Ω‖ ≤ ε :=
    norm_truncated_adjoint_sub_le (L' := Lt) hfix hΩ.le hM₀ hZu
  let sp := ancillaSplit q X
  have hvec (B : Matrix ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X))
      ((↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X)) ℂ)
      (w : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ) :
      B.submatrix sp sp *ᵥ (w ∘ sp) = (B *ᵥ w) ∘ sp := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hnorm (w : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ) :
      ‖WithLp.toLp 2 (w ∘ sp)‖ = ‖WithLp.toLp 2 w‖ := EuclideanSpace.norm_toLp_comp_equiv sp w
  have hsupp : ((Lt ⊗ₖ I₂) * Rp).submatrix sp sp ∈ supportedOperators (fun _ ↦ Fin q)
      (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
    rw [← submatrix_mul_equiv _ _ _ sp]
    exact mul_mem (kronecker_one_submatrix_ancillaSplit_mem_supportedOperators hLt) hRsupp
  obtain ⟨U, hUsupp, hUunit, hUerr⟩ := exists_supported_unitary_sub_le _ hsupp
    (φ := φ ∘ sp) (η := η ∘ sp) (a := 4 * ε) (b := 3 * ε)
    ((hnorm _).trans hφ1) ((hnorm _).trans hη1)
    (by
      rw [conjTranspose_submatrix, hvec, ← WithLp.toLp_sub]
      refine (hnorm (((Lt ⊗ₖ I₂) * Rp)ᴴ *ᵥ η - φ)).trans_le ?_
      rw [WithLp.toLp_sub]
      linarith only [hadj Lt, hLΩ])
    (by
      rw [hvec, hnorm, ← mulVec_mulVec]
      have htri := norm_add_le (WithLp.toLp 2 ((Lt ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ) -
        (Pg ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ))) (WithLp.toLp 2 ((Pg ⊗ₖ I₂) *ᵥ (Rp *ᵥ φ)))
      rw [← WithLp.toLp_add, sub_add_cancel] at htri
      linarith only [htri, hLζ, hgr])
  have hδ : ‖WithLp.toLp 2 (U *ᵥ (φ ∘ ancillaSplit q X)) -
      WithLp.toLp 2 (η ∘ ancillaSplit q X)‖ ≤
        9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2) := by
    rw [← sqrt_inv_pow_eq_rpow]
    exact hUerr.trans (unitary_error_le hε0 hε1)
  subst hφ hη
  exact isNearProduct_of_ancilla_unitary hΩ hXY hXN hJ hblank hblank hφ1 hη1 hUsupp hUunit hδ

/-- The constant `A` of the amplification: the sum of the prefactors of the omission and of the
truncation. -/
def amplificationPrefactorAt (C c α : ℝ) : ℝ := growthOmissionPrefactor C 2 c α + 2 * √C

/-- **The amplification for sites of one dimension, without the dimension.** Under the conditions of
`LGT.AreaLawInterface.AmplificationAt`, except for the bound of the dimension of `X`, the state of
`Ω` on `X` and a set `J` outside the `2 r`-neighborhood of `S₀` is within trace distance
`9 n^{-K/2}` of a product state, `K = 4 (M + 2)`. The number `q` of states of a site does not
enter. -/
theorem isNearProduct_of_amplification (Λ : Finset (ℤ × ℤ)) (q : ℕ) {C c α : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hα : 0 < α) (hα₁ : α ≤ 1) (κ : Type) [Fintype κ] (g : ℝ)
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1)
    (F : ConstraintFamily (q := fun _ ↦ q) Ω κ g C c α) (X S₀ : Finset ↥Λ) (hXS : X ⊆ S₀)
    (M n r : ℕ) (t w μ ν : ℝ) (hn : 2 ≤ n) (ht : 0 ≤ t) (hw : 0 ≤ w) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hnear : ∀ x ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r, (F.count x : ℝ) ≤ μ)
    (hgrow : ∀ x, ∀ s ∈ S₀, (planeDomainGraph Λ).Reachable x s → (F.count x : ℝ) ≤
      ν * Real.exp (min (c / 2) (c / (4 * (2 : ℝ) ^ α)) / 2 *
        ((planeDomainGraph Λ).dist x s : ℝ) ^ α))
    (htyp : ∀ B ∈ ({X, S₀ \ X, S₀} : Finset (Finset ↥Λ)),
      Entropy.surprisalTail (regionState_isHermitian (X := fun _ ↦ Fin q) B Ω).eigenvalues
        (regionEntropy (X := fun _ ↦ Fin q) Ω B) w ≤ ((n : ℝ) ^ (2 * (4 * (M + 2))))⁻¹) :
    let M₀ := Real.exp ((regionMutualInformation (β := fun _ ↦ Fin q) Ω X S₀ᶜ + 3 * w) / 2)
    M₀ ^ 2 * Real.exp (-(g * t)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    amplificationPrefactorAt C c α * ν * t * S₀.card * M₀ *
        Real.exp ((channelEventRowConstant C 2 1 c α * μ + 1) * t -
          growthOmissionExponent c α * (r : ℝ) ^ α) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    amplificationPrefactorAt C c α * μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * M₀ *
      Real.exp (-(c / 2 * (r : ℝ) ^ α)) ≤ ((n : ℝ) ^ (3 * (4 * (M + 2))))⁻¹ →
    ∀ J : Finset ↥Λ, Disjoint J (graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r)) →
      IsNearProduct (β := fun _ ↦ Fin q) Ω (X ∪ J) X J
        (9 * (n : ℝ) ^ (-((4 * (M + 2) : ℕ) : ℝ) / 2)) := by
  classical
  intro M₀ h1 h2 h3 J hJ
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  rcases isEmpty_or_nonempty ↥Λ with hΛ | ⟨⟨v₀⟩⟩
  · rw [Finset.eq_empty_of_isEmpty X, Finset.eq_empty_of_isEmpty J, Finset.empty_union]
    exact isNearProduct_empty (β := fun _ ↦ Fin q) hΩ (by positivity)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : IsEmpty (↥Λ → Fin 0) := ⟨fun c ↦ (c v₀).elim0⟩
    have hz : Ω = 0 := by
      ext c
      exact (IsEmpty.false c).elim
    rw [hz, norm_zero] at hΩ
    exact zero_ne_one hΩ
  have : NeZero q := ⟨hq0⟩
  set K := 4 * (M + 2) with hK
  set Y := S₀ \ X with hY
  have hXY : Disjoint X Y := Finset.disjoint_sdiff
  have hXYS : X ∪ Y = S₀ := Finset.union_sdiff_of_subset hXS
  have hI0 : 0 ≤ regionMutualInformation Ω X S₀ᶜ :=
    regionMutualInformation_nonneg _ Ω hΩ _ _ (disjoint_compl_right.mono_left hXS)
  have hM₀ : 1 ≤ M₀ := Real.one_le_exp (by positivity)
  have hM₀0 : 0 ≤ M₀ := zero_le_one.trans hM₀
  -- the typical projections and the restoring operator
  have hfail (B : Finset ↥Λ) (hB : B ∈ ({X, Y, S₀} : Finset (Finset ↥Λ))) :
      1 - (regionState Ω B * typicalProjection Λ q Ω B w).trace.re ≤ ((n : ℝ) ^ (2 * K))⁻¹ :=
    (typicalProjection_failure_le_surprisalTail Ω hΩ B w).2.2.2.trans (htyp B hB)
  let x₀ : RegionalConfiguration q X := fun _ ↦ 0
  let blank : RegionalConfiguration q X → ℂ := fun x ↦ if x = x₀ then 1 else 0
  have hblank : ‖WithLp.toLp 2 blank‖ = 1 := norm_toLp_single_eq_one x₀
  let U := restoringEigenbasis Ω X
  obtain ⟨-, hU'⟩ := restoringEigenbasis_unitary Ω X
  let 𝒲 := restoringTransport Ω X Y hXY
  let p := (regionState_isHermitian X Ω).eigenvalues
  let E := Entropy.typicalSet p (regionEntropy Ω X) w
  let Tq := typicalProjection Λ q Ω Y w
  let Q := restoringCutProjection Ω X Y hXY w
  let ψ := restoringVector Ω X Y hXY
  let Rp := 𝒲 * Entropy.restoringGlobal E p blank blank Q Tq * 𝒲ᴴ
  let Bp := 𝒲 * Entropy.restoringColumnGlobal E p blank blank Q Tq * 𝒲ᴴ
  let φ := 𝒲 *ᵥ (Entropy.restoringCopy blank blank ψ).ofLp
  let η := 𝒲 *ᵥ (Entropy.restoringRestored p ψ).ofLp
  let ξb : RegionalConfiguration q X × RegionalConfiguration q X → ℂ :=
    fun c ↦ blank c.1 * (U *ᵥ blank) c.2
  obtain ⟨hφ1, hη1, hRn, hBn, hcol, hgr, hadj⟩ := restoringTransport_estimates Ω hΩ X Y hXY w
    (((n : ℝ) ^ (2 * K))⁻¹) (hfail X (by simp)) (hfail Y (by simp))
    (by rw [hXYS]; exact hfail S₀ (by simp)) blank blank blank hblank hblank hblank
  have hφ1 : ‖WithLp.toLp 2 φ‖ = 1 := hφ1
  have hη1 : ‖WithLp.toLp 2 η‖ = 1 := hη1
  have hRn : ‖Rp‖ ≤ M₀ := by simpa only [hXYS] using hRn
  have hBn : ‖Bp‖ ≤ M₀ := by simpa only [hXYS] using hBn
  have hcol : Rp *ᵥ φ = Bp *ᵥ fun c ↦ Ω c.1 * ξb c.2 := hcol
  have hsqrt : √(((n : ℝ) ^ (2 * K))⁻¹) = ((n : ℝ) ^ K)⁻¹ := by
    rw [mul_comm 2 K, pow_mul, Real.sqrt_inv, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hadj
  -- the supports
  obtain ⟨PB, AB, hPB, hBsum⟩ :=
    restoringTransport_restoringColumnGlobal_eq_sum Ω X Y hXY E p blank blank Q Tq
  have hBsum : Bp = ∑ i ∈ E ×ˢ Finset.univ, PB i ⊗ₖ AB i := hBsum
  have hBblocks : ∀ x y : RegionalConfiguration q X × RegionalConfiguration q X,
      (Matrix.of fun σ τ ↦ Bp (σ, x) (τ, y)) ∈ supportedOperators (fun _ ↦ Fin q) S₀ := by
    intro x y
    rw [hBsum, ← hXYS]
    exact block_mem_supportedOperators_of_eq_sum _ hPB AB x y
  obtain ⟨PR, hPR, hRsum⟩ :=
    restoringTransport_restoringGlobal_eq_sum Ω X Y hXY E p blank blank Q Tq
  have hRsum : Rp = ∑ x ∈ E, PR x ⊗ₖ (Entropy.basisColumn x blank ⊗ₖ
      (1 : Matrix (RegionalConfiguration q X) (RegionalConfiguration q X) ℂ)) := hRsum
  let ζ : (↥Λ → Fin q) × (RegionalConfiguration q X × RegionalConfiguration q X) → ℂ := Rp *ᵥ φ
  have hζn : ‖WithLp.toLp 2 ζ‖ ≤ M₀ := by
    have h := Rp.l2_opNorm_mulVec (WithLp.toLp 2 φ)
    rw [hφ1, mul_one] at h
    exact h.trans hRn
  have hξb : ‖WithLp.toLp 2 ξb‖ = 1 := by
    have h := EuclideanSpace.norm_vecKron (WithLp.toLp 2 blank) (WithLp.toLp 2 (U *ᵥ blank))
    have hUb : ‖WithLp.toLp 2 (U *ᵥ blank)‖ = 1 := by
      rw [norm_toLp_mulVec_of_conjTranspose_mul_self hU', hblank]
    rw [hblank, hUb, mul_one] at h
    exact h
  -- the three random variables
  let tt : ℝ≥0 := ⟨t, ht⟩
  let Pr := fun i : κ ↦ F.anchor i ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r
  let I₂ := (1 : Matrix (RegionalConfiguration q X × RegionalConfiguration q X)
    (RegionalConfiguration q X × RegionalConfiguration q X) ℂ)
  let Pg := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
  let ξe := toEuclideanLin ((1 - Pg) ⊗ₖ I₂) (WithLp.toLp 2 ζ)
  have hξen : ‖ξe‖ ≤ M₀ := by
    have hPg : IsStarProjection Pg :=
      Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΩ)
    have h := ((1 - Pg) ⊗ₖ I₂).l2_opNorm_mulVec (WithLp.toLp 2 ζ)
    have h1 : ‖(1 - Pg) ⊗ₖ I₂‖ ≤ 1 := (l2_opNorm_kronecker_one_le _).trans hPg.one_sub.norm_le
    calc ‖ξe‖ ≤ _ := h
      _ ≤ 1 * M₀ := mul_le_mul h1 hζn (norm_nonneg _) zero_le_one
      _ = M₀ := one_mul _
  obtain ⟨hXint, hXle⟩ := Matrix.poissonContractionWord_excitedProjection_decay F.term F.le_one hΩ
    (fun i ↦ WithLp.ofLp_injective 2 (F.mulVec_eq_zero i)) F.gap (WithLp.toLp 2 ζ) tt
  obtain ⟨hYint, hYle⟩ := domainConstraintWord_omission_of_growth hC hμ hν hc hα hα₁ Λ κ F.anchor
    F.term F.nonneg F.le_one F.tail S₀ r hnear hgrow Ω hΩ F.mulVec_eq_zero _ Bp hBblocks ξb hξb tt
  obtain ⟨hZint, hZle, hLt⟩ := constraintWord_truncation_of_near hC hμ F.anchor F.term F.nonneg
    F.le_one F.tail S₀ r hnear tt
  have hAo : 0 ≤ growthOmissionPrefactor C 2 c α := growthOmissionPrefactor_nonneg _ _ _ _
  have hAt : 0 ≤ 2 * √C := by positivity
  set ε : ℝ := ((n : ℝ) ^ K)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hε3 : ((n : ℝ) ^ (3 * K))⁻¹ = ε ^ 3 := by rw [hε, inv_pow, ← pow_mul, mul_comm 3 K]
  have hεs : ε ≤ 1 / 4 := by
    rw [hε, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := by gcongr; exact_mod_cast hn
      _ ≤ (n : ℝ) ^ K := pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
  rw [hε3] at h1 h2 h3
  have hX3 := hXle.trans (le_trans (by
    calc Real.exp (-g * t) * ‖ξe‖ ^ 2 ≤ Real.exp (-g * t) * M₀ ^ 2 := by gcongr
      _ = M₀ ^ 2 * Real.exp (-(g * t)) := by rw [neg_mul, mul_comm]) h1)
  have hY3 := hYle.trans (le_trans (by
    rw [channelOmissionRate_eq, mul_comm μ]
    have h5 : growthOmissionPrefactor C 2 c α ≤ amplificationPrefactorAt C c α :=
      le_add_of_nonneg_right hAt
    calc growthOmissionPrefactor C 2 c α * ν * t * S₀.card * ‖Bp‖ * _
        ≤ amplificationPrefactorAt C c α * ν * t * S₀.card * M₀ * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr) hBn (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (hAo.trans h5) hν) ht) (Nat.cast_nonneg _)))
            (Real.exp_pos _).le) h2)
  have hZ3 := ((integral_const_mul M₀ _).trans_le (mul_le_mul_of_nonneg_left hZle hM₀0)).trans
    (le_trans (by
      have h5 : 2 * √C ≤ amplificationPrefactorAt C c α := le_add_of_nonneg_left hAo
      calc M₀ * (2 * √C * μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * Real.exp (-(c / 2 * (r : ℝ) ^ α)))
          = 2 * √C * (μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * M₀ *
              Real.exp (-(c / 2 * (r : ℝ) ^ α))) := by ring
        _ ≤ amplificationPrefactorAt C c α * (μ * t * S₀.card * (1 + (r : ℝ)) ^ 2 * M₀ *
              Real.exp (-(c / 2 * (r : ℝ) ^ α))) := by gcongr
        _ = _ := by ring) h3)
  obtain ⟨u, hXu, hYu, hZu⟩ := exists_le_of_integral_sq_le_of_integral_le hε0
    (μ := PoissonWord.measure κ tt) hXint
    (Filter.Eventually.of_forall fun u ↦ norm_nonneg _) hYint
    (Filter.Eventually.of_forall fun u ↦ mul_nonneg hM₀0 (norm_nonneg _)) (hZint.const_mul M₀)
    hX3 hY3 hZ3
    (by
      have e1 : ε ^ 3 / ε ^ 2 = ε := by field_simp
      have e2 : ε ^ 3 / ε = ε ^ 2 := by field_simp
      rw [e1, e2]
      nlinarith)
  -- the enlarged sites
  let N := graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r)
  have hS₀N : S₀ ⊆ N := subset_graphNeighborhood
  have hRsupp : Rp.submatrix (ancillaSplit q X) (ancillaSplit q X) ∈
      supportedOperators (fun _ ↦ Fin q)
        (N.disjSum (Finset.univ.disjSum ∅) : Finset (AncillaSites Λ X)) := by
    rw [hRsum]
    exact supportedOperators_mono (Finset.coe_subset.mpr
      (Finset.disjSum_mono (hXYS ▸ hS₀N) le_rfl))
      (sum_kronecker_submatrix_ancillaSplit_mem_supportedOperators E hPR _)
  exact isNearProduct_of_realization hΩ hXY (hXS.trans hS₀N) hJ hblank (p := p)
    (φ := φ) (η := η) rfl rfl hφ1 hη1 hRsupp hcol hM₀ hζn (k := F.term) F.le_one F.mulVec_eq_zero
    Pr u (hLt u).2 hn1 (M := M) hgr hadj hXu hYu hZu

/-- **The amplification for sites of one dimension.** The constants do not depend on the region or
on the number of states. -/
theorem amplificationAt_const (Λ : Finset (ℤ × ℤ)) (q : ℕ) {C c α : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    AmplificationAt Λ (fun _ ↦ q) C c α (amplificationPrefactorAt C c α)
      (channelEventRowConstant C 2 1 c α) (growthOmissionExponent c α) := by
  intro κ _ g Ω hΩ F X S₀ hXS M n r t w μ ν C₂ hn _ ht hw hμ hν hdim hnear hgrow htyp M₀ h1 h2 h3
    X' hX' J hJ
  have h4 := isNearProduct_of_amplification Λ q hC hc hα hα₁ κ g Ω hΩ F X S₀ hXS M n r t w μ ν hn ht
    hw (zero_le_one.trans hμ) (zero_le_one.trans hν) hnear hgrow htyp h1 h2 h3 J hJ
  exact h4.regionMutualInformation_le_inv_pow hΩ ((hJ.mono_right
    (hXS.trans subset_graphNeighborhood)).symm) (by omega) hdim X' hX'

end Constant

end AreaLawInterface

end LGT
