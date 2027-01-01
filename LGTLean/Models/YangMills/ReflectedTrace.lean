/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReflectedLattice

/-!
# Reflection positivity of a lattice gauge theory below an energy cutoff

The Hamiltonian `H = Σ_e a_e E_e² + Σ_e (t_e ψ†_x U_e ψ_y + h.c.) + β W` of a lattice gauge theory
with fermions is restricted to the states with an electric energy of at most `r` on every link. For
a lattice with a reflection (`LGT.YangMills.LatticeReflection`) this file writes it in terms of the
two halves and the cut links and proves

`tr (e^{-b₀ H} P (O₀ ⊗ Ō₀)) ≥ 0`

(`LGT.YangMills.LatticeReflection.trace_exp_nonneg`), under conditions on the signs of the hopping
amplitudes and for `β ≤ 0`. The parts are

* the electric energy (`halves_sum_linkEnergy`) and the hopping terms (`halves_sum_linkHop`);
* the squares through the cut (`squareBox`), whose variables are split
  (`isSplitBy_squareCut`) and whose left and right sides are mirror images (`isReflected_square`).

The form of the magnetic energy `W` and of the projection `P` in terms of the two halves are
hypotheses here. The statement is one for finite matrices.

The matrices of the library's Hamiltonian below the cutoff are computed in
`LGTLean/Models/YangMills/BoxSites.lean`.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FermionFock
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

namespace LatticeReflection

/-- The Kronecker product distributes over a sum in the first factor. -/
theorem sum_kronecker {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- The Kronecker product distributes over a sum in the second factor. -/
theorem kronecker_sum {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem neg_smul_kronecker {X Y : Type*} (x β : ℂ) (a b c : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : (-(x • (a + b + β • c))) ⊗ₖ B =
      -(x • (a ⊗ₖ B + b ⊗ₖ B + β • (c ⊗ₖ B))) := by
  ext p q
  simp only [kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

private theorem kronecker_neg_smul {X Y : Type*} (x β : ℂ) (a b c : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : B ⊗ₖ (-(x • (a + b + β • c))) =
      -(x • (B ⊗ₖ a + B ⊗ₖ b + β • (B ⊗ₖ c))) := by
  ext p q
  simp only [kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  ring

private theorem kronecker_neg_smul_one {X K : Type*} (x : ℂ) (A B : Matrix X X ℂ)
    (e : Matrix K K ℂ) : A ⊗ₖ ((-(x • e)) ⊗ₖ B) = -(x • (A ⊗ₖ (e ⊗ₖ B))) := by
  ext p q
  simp only [kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} (ev : κ → ℝ) (r : ℝ) [Fintype {k // ev k ≤ r}]

/-! ### The Hamiltonian of a lattice below the cutoff -/

section Terms

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The hopping terms of a link** from `x` to `y` with the amplitude `t`, in both directions. -/
def linkHop (rk : V → ℕ) (x y : V) (e : E) (t : ℂ) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  t • hopBox rk x y e (fun i j ↦ boxMatrix b (ev · ≤ r) (linkU D i j)) +
    star t • hopBox rk y x e (fun i j ↦ boxMatrix b (ev · ≤ r) (linkUrev D i j))

/-- **The electric energy of a link** with the coupling `a`. -/
def linkEnergy {ι : Type*} [Fintype ι] (T : ι → lieAlgebra D) (V : Type*) (n' : Type*)
    [Fintype n'] [Fintype V] [DecidableEq V] [DecidableEq n'] (e : E) (a : ℝ) :
    Matrix ((V → Finset n') × (E → {k // ev k ≤ r})) ((V → Finset n') × (E → {k // ev k ≤ r})) ℂ :=
  (a : ℂ) • ((1 : Matrix (V → Finset n') (V → Finset n') ℂ) ⊗ₖ
    oneSite e (boxMatrix b (ev · ≤ r) (casimir T)))

variable {b ev r} {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ}

/-- An even product of fermion operators commutes with the parity. -/
theorem commute_parity_hopBox (x y : V) (e : E)
    (U : n → n → Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) :
    Commute (parityMatrix n V ⊗ₖ (1 : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ))
      (hopBox rk x y e U) := by
  refine Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, ← Matrix.mul_assoc,
    parityMatrix_mul_stringMatrix _ (parity_anticomm_cdag i), Matrix.neg_mul, Matrix.mul_assoc,
    parityMatrix_mul_stringMatrix _ (parity_anticomm_c j), Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
  (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hTh hev

/-- **The mirror image of the hopping terms of a link.** -/
theorem isReflected_linkHop (hrk : Function.Injective rk) (hζ : ∀ v, star (ζ v) * ζ v = 1) {x y : V}
    (hxy : x ≠ y) (e : E) {t t' : ℂ}
    (ht : t' = if σ e then -(ζ x * star (ζ y)) * star t else -(star (ζ x) * ζ y) * t) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (linkHop b ev r rk x y e t)
      (linkHop b ev r rk (if σ e then y else x) (if σ e then x else y) e t') := by
  have h1 := isReflected_hopBox (hU := hU) (σ := σ) (b := b) (r := r) hrk hζ hxy (e := e) (e' := e)
    (U := fun i j ↦ boxMatrix b (ev · ≤ r) (linkU D i j))
    (U' := fun i j ↦ boxMatrix b (ev · ≤ r) (if σ e then linkU D i j else linkUrev D i j))
    fun i j ↦ by
      by_cases hσ : σ e = true
      · simpa [hσ] using isReflected_linkU (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh
          hev e j i
      · simpa [hσ] using isReflected_linkUrev (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT
          hTh hev e j i
  have h2 := isReflected_hopBox (hU := hU) (σ := σ) (b := b) (r := r) hrk hζ hxy.symm (e := e)
    (e' := e) (U := fun i j ↦ boxMatrix b (ev · ≤ r) (linkUrev D i j))
    (U' := fun i j ↦ boxMatrix b (ev · ≤ r) (if σ e then linkUrev D i j else linkU D i j))
    fun i j ↦ by
      by_cases hσ : σ e = true
      · simpa [hσ] using isReflected_linkUrev (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT
          hTh hev e j i
      · simpa [hσ] using isReflected_linkU (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh
          hev e j i
  have h3 := (h1.smul t).add (h2.smul (star t))
  refine Eq.trans h3 (congrArg _ ?_)
  subst ht
  by_cases hσ : σ e = true
  · simp only [hσ, ite_true, linkHop, smul_smul, star_star, star_mul', star_neg]
    congr 2 <;> ring
  · simp only [hσ, ite_false, linkHop, smul_smul, star_star, star_mul', star_neg,
      Bool.false_eq_true]
    rw [add_comm]
    congr 2 <;> ring

/-- **The mirror image of the electric energy.** -/
theorem isReflected_linkEnergy (e : E) (a : ℝ) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (linkEnergy b ev r T V n e a)
      (linkEnergy b ev r T V n e a) := by
  have h := (isReflected_linkPart_phase (ζ := ζ) (isReflected_casimir (V := V) (hU := hU)
    (rk := rk) (r := r) (σ := σ) hT hTh hev e)).smul (a : ℂ)
  rwa [Complex.star_def, Complex.conj_ofReal] at h

end Terms

/-! ### The cut links -/

section Cut

variable {C : Type*} [Fintype C] [DecidableEq C] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {b ev r}

variable (b hU ev r) in
/-- **The splitting of all cut links.** -/
def cutSplit (dir : C → Bool) :
    Matrix ((C → {k // ev k ≤ r}) × (C → {k // ev k ≤ r})) (C → {k // ev k ≤ r}) ℂ :=
  piSplit fun c ↦ cutMatrixDir b hU ev r (dir c)

variable (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hTh hev

/-- The energy of a cut link acts on either half. -/
theorem oneSite_casimir_mul_cutSplit (dir : C → Bool) (c : C) :
    (oneSite c (boxMatrix b (ev · ≤ r) (casimir T)) ⊗ₖ 1) * cutSplit b hU ev r dir =
        cutSplit b hU ev r dir * oneSite c (boxMatrix b (ev · ≤ r) (casimir T)) ∧
      (1 ⊗ₖ conjMatrix (oneSite c (boxMatrix b (ev · ≤ r) (casimir T)))) *
          cutSplit b hU ev r dir =
        cutSplit b hU ev r dir * oneSite c (boxMatrix b (ev · ≤ r) (casimir T)) := by
  have h1 : oneSite c (1 : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) = 1 := by
    rw [oneSite]
    simp only [ite_self, piKronecker_one]
  constructor
  · have h := sum_oneSite_mul_piSplit (w := fun c ↦ cutMatrixDir b hU ev r (dir c)) (κ := Unit) c
      (a := fun _ ↦ boxMatrix b (ev · ≤ r) (casimir T)) (b := fun _ ↦ 1)
      (Z := boxMatrix b (ev · ≤ r) (casimir T))
      (by simpa [conjMatrix_one] using casimir_cutMatrixDir_left (hU := hU) hT hTh hev (dir c))
    simp only [Fintype.sum_unique, conjMatrix_one, h1] at h
    exact h
  · have h := sum_oneSite_mul_piSplit (w := fun c ↦ cutMatrixDir b hU ev r (dir c)) (κ := Unit) c
      (a := fun _ ↦ 1) (b := fun _ ↦ boxMatrix b (ev · ≤ r) (casimir T))
      (Z := boxMatrix b (ev · ≤ r) (casimir T))
      (by simpa using casimir_cutMatrixDir_right (hU := hU) hT hTh hev (dir c))
    simp only [Fintype.sum_unique, h1] at h
    exact h

/-- The energy of all cut links acts on either half. -/
theorem sum_casimir_mul_cutSplit (dir : C → Bool) (a : C → ℝ) (b₀ : ℝ)
    {e₁ : Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ}
    (he₁ : e₁ = -((b₀ : ℂ) • ∑ c, (a c : ℂ) • oneSite c (boxMatrix b (ev · ≤ r) (casimir T)))) :
    (e₁ ⊗ₖ (1 : Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ)) *
        cutSplit b hU ev r dir = cutSplit b hU ev r dir * e₁ ∧
      ((1 : Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ) ⊗ₖ conjMatrix e₁) *
        cutSplit b hU ev r dir = cutSplit b hU ev r dir * e₁ := by
  have hreal : ∀ x : ℝ, star (x : ℂ) = x := fun x ↦ Complex.conj_ofReal x
  have h1 : e₁ ⊗ₖ (1 : Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ) =
      -((b₀ : ℂ) • ∑ c, (a c : ℂ) •
        (oneSite c (boxMatrix b (ev · ≤ r) (casimir T)) ⊗ₖ 1)) := by
    ext p q
    simp only [he₁, kroneckerMap_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, neg_mul, mul_assoc]
  have h2 : (1 : Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ) ⊗ₖ conjMatrix e₁ =
      -((b₀ : ℂ) • ∑ c, (a c : ℂ) •
        (1 ⊗ₖ conjMatrix (oneSite c (boxMatrix b (ev · ≤ r) (casimir T))))) := by
    ext p q
    simp only [he₁, kroneckerMap_apply, conjMatrix_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, star_neg, star_sum, star_mul', hreal,
      mul_neg]
    exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ by ring)
  constructor
  · rw [h1, he₁, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
      Matrix.mul_sum]
    refine congrArg (fun x ↦ -((b₀ : ℂ) • x)) (Finset.sum_congr rfl fun c _ ↦ ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg _ (oneSite_casimir_mul_cutSplit hT hTh hev dir c).1
  · rw [h2, he₁, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
      Matrix.mul_sum]
    refine congrArg (fun x ↦ -((b₀ : ℂ) • x)) (Finset.sum_congr rfl fun c _ ↦ ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg _ (oneSite_casimir_mul_cutSplit hT hTh hev dir c).2

/-- The variables of a cut link from left to right and from right to left are split. -/
theorem isSplitBy_oneSite (dir : C → Bool) (c : C) :
    IsSplitBy (cutSplit b hU ev r dir)
        (fun i j ↦ oneSite c (boxMatrix b (ev · ≤ r) (outward D (dir c) i j)))
        (fun i k ↦ oneSite c (boxMatrix b (ev · ≤ r) (linkU D i k))) ∧
      IsSplitBy (cutSplit b hU ev r dir)
        (fun i j ↦ oneSite c (boxMatrix b (ev · ≤ r) (inward D (dir c) j i)))
        fun i k ↦ oneSite c (boxMatrix b (ev · ≤ r) (linkUrev D k i)) :=
  ⟨IsSplitBy.oneSite (w := fun i ↦ cutMatrixDir b hU ev r (dir i)) c
      (isSplitBy_outward hT hTh hev (dir c)),
    IsSplitBy.oneSite (w := fun i ↦ cutMatrixDir b hU ev r (dir i)) c
      (isSplitBy_inward hT hTh hev (dir c))⟩

end Cut

/-! ### Squares through the cut -/

section Squares

variable {V E C : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype C]
  [DecidableEq C]

/-- The link variables of a square on the cut links `c`, `c'`, with the colours `α` on the left side
and `β` on the right side. The two orientations are `τ = false` and `τ = true`. -/
def squareCut (dir : C → Bool) (c c' : C) (τ : Bool) (α β : n × n) :
    Matrix (C → {k // ev k ≤ r}) (C → {k // ev k ≤ r}) ℂ :=
  oneSite (if τ then c' else c) (boxMatrix b (ev · ≤ r)
      (outward D (dir (if τ then c' else c)) α.1 β.1)) *
    oneSite (if τ then c else c') (boxMatrix b (ev · ≤ r)
      (inward D (dir (if τ then c else c')) β.2 α.2))

/-- The link variable of a square on the left side. -/
def squareLeft (V : Type*) [Fintype V] [DecidableEq V] (e : E) (τ : Bool) (α : n × n) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  linkPart ev r e (boxMatrix b (ev · ≤ r) (if τ then linkU D α.2 α.1 else linkUrev D α.2 α.1))

/-- The link variable of a square on the right side. -/
def squareRight (V : Type*) [Fintype V] [DecidableEq V] (e : E) (τ : Bool) (β : n × n) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  linkPart ev r e (boxMatrix b (ev · ≤ r) (if τ then linkUrev D β.1 β.2 else linkU D β.1 β.2))

/-- **A square through the cut**, in one of the two orientations: the cut links `c` at the source
and `c'` at the target of the link `e` of the left half, and the mirror image of `e`. -/
def squareBox (V : Type*) [Fintype V] [DecidableEq V] (dir : C → Bool) (e : E) (c c' : C)
    (τ : Bool) :
    Matrix (((V → Finset n) × (E → {k // ev k ≤ r})) × ((C → {k // ev k ≤ r}) ×
      ((V → Finset n) × (E → {k // ev k ≤ r})))) (((V → Finset n) × (E → {k // ev k ≤ r})) ×
        ((C → {k // ev k ≤ r}) × ((V → Finset n) × (E → {k // ev k ≤ r})))) ℂ :=
  ∑ α, ∑ β, squareLeft b ev r V e τ α ⊗ₖ (squareCut b ev r dir c c' τ α β ⊗ₖ
    squareRight b ev r V e τ β)

variable {b ev r} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ}

include hT hTh hev

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem isSplitBy_squareCut (dir : C → Bool) (c c' : C) (τ : Bool) :
    IsSplitBy (cutSplit b hU ev r dir) (squareCut b ev r dir c c' τ)
      fun (α k : n × n) ↦ oneSite (if τ then c' else c) (boxMatrix b (ev · ≤ r) (linkU D α.1 k.1)) *
        oneSite (if τ then c else c') (boxMatrix b (ev · ≤ r) (linkUrev D k.2 α.2)) := by
  have h1 := (isSplitBy_oneSite (hU := hU) (r := r) hT hTh hev dir (if τ then c' else c)).1
  have h2 := (isSplitBy_oneSite (hU := hU) (r := r) hT hTh hev dir (if τ then c else c')).2
  intro α β
  exact (h1.mul h2) α β

theorem isReflected_square {e : E} (he : σ e = false) (τ : Bool) (β : n × n) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (squareLeft b ev r V e τ β)
      (squareRight b ev r V e τ β) := by
  refine isReflected_linkPart_phase ?_
  cases τ
  · simpa [he] using isReflected_linkU (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh hev
      e β.1 β.2
  · simpa [he] using isReflected_linkUrev (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh
      hev e β.1 β.2

end Squares

/-! ### The theorem -/

section Trace

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)
  [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype V] [Fintype C]
  [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]

/-- Traces of exponentials on the configurations of the three parts. -/
theorem trace_halves_exp {F S : Type*} [Fintype F] [Fintype S] [DecidableEq F] [DecidableEq S]
    (X Y : Matrix ((VT → F) × (ET → S)) ((VT → F) × (ET → S)) ℂ) :
    (NormedSpace.exp (R.halves X) * R.halves Y).trace = (NormedSpace.exp X * Y).trace := by
  classical
  set e := R.halvesConfig F S
  let W := (1 : Matrix ((VT → F) × (ET → S)) ((VT → F) × (ET → S)) ℂ).submatrix e.symm id
  have hW : Wᴴ * W = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul,
      submatrix_id_id]
  have hW' : W * Wᴴ = 1 := by
    rw [conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
    exact submatrix_one_equiv e.symm
  have hX : ∀ X : Matrix ((VT → F) × (ET → S)) ((VT → F) × (ET → S)) ℂ,
      R.halves X * W = W * X := fun X ↦ by
    have h1 : R.halves X = X.submatrix e.symm e.symm := rfl
    have h2 : W * X = ((1 : Matrix _ _ ℂ) * X).submatrix e.symm id := rfl
    rw [h1, h2, submatrix_mul_equiv, Matrix.mul_one, Matrix.one_mul]
  rw [trace_exp_mul_eq_of_intertwines hW (hX X) (hX Y), hW', Matrix.mul_one]

variable {b ev r}

/-- The electric energy in the three parts. -/
theorem halves_sum_linkEnergy {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {a : ET → ℝ}
    (ha : ∀ e, a (R.link (.inr (.inr e))) = a (R.link (.inl e))) :
    R.halves (∑ e, linkEnergy b ev r T VT n e (a e)) =
      (∑ e, linkEnergy b ev r T V n e (a (R.link (.inl e)))) ⊗ₖ 1 +
        1 ⊗ₖ (1 ⊗ₖ ∑ e, linkEnergy b ev r T V n e (a (R.link (.inl e)))) +
        1 ⊗ₖ ((∑ c, (a (R.link (.inr (.inl c))) : ℂ) •
          oneSite c (boxMatrix b (ev · ≤ r) (casimir T))) ⊗ₖ 1) := by
  rw [map_sum, ← Equiv.sum_comp R.link, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [sum_kronecker, kronecker_sum]
  rw [add_assoc, add_comm (∑ e, _ ⊗ₖ (_ ⊗ₖ _)) (∑ c, _ ⊗ₖ _)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [linkEnergy, map_smul, halves_oneSite_left, linkEnergy, smul_kronecker]
  · refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [linkEnergy, map_smul, halves_oneSite_cut, smul_kronecker, kronecker_smul]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [linkEnergy, map_smul, halves_oneSite_right, linkEnergy, kronecker_smul, kronecker_smul,
        ha]

/-- The amplitude of a cut link for `ψ†` on the left side. -/
def outAmplitude (t : ET → ℂ) (c : C) : ℂ :=
  if R.dir c then star (t (R.link (.inr (.inl c)))) else t (R.link (.inr (.inl c)))

/-- The hopping terms in the three parts. -/
theorem halves_sum_linkHop {rk : VT → ℕ} (hrk : R.IsAdapted rk) (t : ET → ℂ) :
    R.halves (∑ e, linkHop b ev r rk (Λ.src e) (Λ.dst e) e (t e)) =
      (∑ e, linkHop b ev r (R.halfRank rk) (R.src e) (R.dst e) e (t (R.link (.inl e)))) ⊗ₖ 1 +
        1 ⊗ₖ (1 ⊗ₖ ∑ e, linkHop b ev r (R.halfRank rk) (if R.flip e then R.dst e else R.src e)
          (if R.flip e then R.src e else R.dst e) e (t (R.link (.inr (.inr e))))) +
        ∑ c, (R.outAmplitude t c • (∑ i, ∑ j,
          ((stringMatrix (R.halfRank rk) (R.foot c) (cdag i) ⊗ₖ 1) * (parityMatrix n V ⊗ₖ 1)) ⊗ₖ
            (oneSite c (boxMatrix b (ev · ≤ r) (outward D (R.dir c) i j)) ⊗ₖ
              (stringMatrix (R.halfRank rk) (R.foot c) (FermionFock.c j) ⊗ₖ 1))) -
          star (R.outAmplitude t c) • ∑ j, ∑ i,
          ((stringMatrix (R.halfRank rk) (R.foot c) (FermionFock.c j) ⊗ₖ 1) *
            (parityMatrix n V ⊗ₖ 1)) ⊗ₖ
            (oneSite c (boxMatrix b (ev · ≤ r) (inward D (R.dir c) i j)) ⊗ₖ
              (stringMatrix (R.halfRank rk) (R.foot c) (cdag i) ⊗ₖ 1))) := by
  rw [map_sum, ← Equiv.sum_comp R.link, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [sum_kronecker, kronecker_sum]
  rw [add_assoc, add_comm (∑ e, _ ⊗ₖ (_ ⊗ₖ _)) (∑ c, _)]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [R.src_left, R.dst_left, linkHop, map_add, map_smul, map_smul, halves_hopBox_left hrk,
      halves_hopBox_left hrk, linkHop, add_kronecker, smul_kronecker, smul_kronecker]
  · congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [R.src_cut, R.dst_cut, linkHop, map_add, map_smul, map_smul, outAmplitude]
      cases h : R.dir c
      · simp only [Bool.false_eq_true, ite_false]
        rw [halves_hopBox_out hrk, halves_hopBox_in hrk, smul_neg, ← sub_eq_add_neg]
        rfl
      · simp only [ite_true, star_star]
        rw [halves_hopBox_out hrk, halves_hopBox_in hrk, smul_neg, neg_add_eq_sub]
        rfl
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [R.src_right, R.dst_right, linkHop, map_add, map_smul, map_smul,
        halves_hopBox_right hrk, halves_hopBox_right hrk, linkHop, kronecker_add, kronecker_add,
        kronecker_smul, kronecker_smul, kronecker_smul, kronecker_smul]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D}

include hD in
/-- **Reflection positivity of a lattice gauge theory with fermions, below an energy cutoff.** For a
compact matrix group with an orthonormal basis `b` of eigenstates of `E²`, the links are restricted
to `E² ≤ r`. Let the lattice have a reflection `R`, with the left half first in the order of the
vertices, let `b₀ ≥ 0`, and let

* the electric couplings `a` be invariant under the reflection;
* the hopping amplitudes satisfy `t_{e'} = -ζ̄_x ζ_y t_e` for the mirror image `e'` of a link `e`
  from `x` to `y`, and `t_{e'} = -ζ_x ζ̄_y t̄_e` if it is reversed, for phases `ζ` at the vertices;
* the amplitude of a cut link at the vertex `v`, for the hop with `ψ†` on the left side, be
  `-i s τ_c ζ_v` with `τ_c ≥ 0` and **one sign `s = ±1` for all cut links**;
* the coupling of the squares be **`β ≤ 0`**, where the squares are operators `W_L` of the left
  half, their mirror images, and squares through two cut links, in both orientations.

Let the projection `P'` be the restriction of `Σ_j P_j ⊗ P̄_j` and the observable `O` that of
`O₀ ⊗ Ō₀`, with even operators `P_j`, `O₀`. Then `tr (e^{-b₀ H} P' O) ≥ 0` for

`H = Σ_e a_e E_e² + Σ_e (t_e ψ†_x U_e ψ_y + h.c.) + β W`. -/
theorem trace_exp_nonneg {rk : VT → ℕ} (hrk : R.IsAdapted rk) (hrki : Function.Injective rk)
    (hne : ∀ e, R.src e ≠ R.dst e) (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    -- the couplings
    {a : ET → ℝ} (ha : ∀ e, a (R.link (.inr (.inr e))) = a (R.link (.inl e))) {t : ET → ℂ}
    {ζ : V → ℂ} (hζ : ∀ v, star (ζ v) * ζ v = 1)
    (ht : ∀ e, t (R.link (.inr (.inr e))) = if R.flip e then
      -(ζ (R.src e) * star (ζ (R.dst e))) * star (t (R.link (.inl e))) else
        -(star (ζ (R.src e)) * ζ (R.dst e)) * t (R.link (.inl e)))
    {s : ℝ} (hs : s * s = 1) {τ : C → ℝ} (hτ : ∀ c, 0 ≤ τ c)
    (hcut : ∀ c, R.outAmplitude t c = -(s * τ c * Complex.I) * ζ (R.foot c))
    {β b₀ : ℝ} (hβ : β ≤ 0) (hb₀ : 0 ≤ b₀)
    -- the squares
    {Q : Type*} [Fintype Q] {qe : Q → E} {qc qc' : Q → C} (hq : ∀ q, R.flip (qe q) = false)
    {Wm : Matrix ((VT → Finset n) × (ET → {k // ev k ≤ r}))
      ((VT → Finset n) × (ET → {k // ev k ≤ r})) ℂ}
    {WL WR : Matrix ((V → Finset n) × (E → {k // ev k ≤ r}))
      ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ}
    (hWm : R.halves Wm = WL ⊗ₖ 1 + 1 ⊗ₖ (1 ⊗ₖ WR) +
      ∑ q, ∑ τ, squareBox b ev r V R.dir (qe q) (qc q) (qc' q) τ)
    (hWLR : IsReflected (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) WL WR)
    (hfW : Commute (parityMatrix n V ⊗ₖ 1) WL)
    -- the projection and the observable
    {η : Type*} [Fintype η]
    {P : η → Matrix (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r}))
      (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r})) ℂ}
    {O₀ : Matrix (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r}))
      (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r})) ℂ}
    (hfP : ∀ j, Commute ((parityMatrix n V ⊗ₖ 1) ⊗ₖ 1) (P j))
    (hfO : Commute ((parityMatrix n V ⊗ₖ 1) ⊗ₖ 1) O₀)
    {P' O : Matrix ((VT → Finset n) × (ET → {k // ev k ≤ r}))
      ((VT → Finset n) × (ET → {k // ev k ≤ r})) ℂ}
    (hP : (∑ j, P j ⊗ₖ conjMatrix (P j)) *
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) =
      gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) *
        R.halves P')
    (hO : (O₀ ⊗ₖ conjMatrix O₀) *
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) =
      gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) *
        R.halves O) :
    0 ≤ (NormedSpace.exp (-((b₀ : ℂ) • (∑ e, linkEnergy b ev r T VT n e (a e) +
      ∑ e, linkHop b ev r rk (Λ.src e) (Λ.dst e) e (t e) + (β : ℂ) • Wm))) * (P' * O)).trace := by
  classical
  have hrkh : Function.Injective (R.halfRank rk) := fun v w h ↦
    Sum.inl_injective (R.vert.injective (hrki h))
  set M := mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ with hMdef
  set w := cutSplit b hU ev r R.dir with hwdef
  set f := parityMatrix n V ⊗ₖ (1 : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ) with hf
  -- the splitting
  have hw : wᴴ * w = 1 :=
    piSplit_conjTranspose_mul_self fun c ↦ cutMatrixDir_conjTranspose_mul_self hT hTh hev hb _
  choose F q hq' using fun c ↦ exists_cutMatrixDir_mul_conjTranspose (r := r) hT hTh hev hb
    (R.dir c)
  have hwq := piSplit_mul_conjTranspose (ν := fun c ↦ F c) (q := q) hq'
  have hM : Mᴴ * M = 1 := mirrorHalfPhase_conjTranspose_mul_self hT hTh hev hb hζ
  have hff : f * f = 1 := by
    rw [hf, ← mul_kronecker_mul, parityMatrix_mul_self, Matrix.one_mul, one_kronecker_one]
  have hreal : ∀ x : ℝ, star (x : ℂ) = x := fun x ↦ Complex.conj_ofReal x
  have hfl : ∀ (e : E) (B : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ),
      Commute f (linkPart (V := V) (n := n) ev r e B) := fun e B ↦ by
    rw [hf, linkPart, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  -- the operators of the two halves
  set L := -((b₀ : ℂ) • (∑ e, linkEnergy b ev r T V n e (a (R.link (.inl e))) +
    ∑ e, linkHop b ev r (R.halfRank rk) (R.src e) (R.dst e) e (t (R.link (.inl e))) +
      (β : ℂ) • WL)) with hLdef
  set L' := -((b₀ : ℂ) • (∑ e, linkEnergy b ev r T V n e (a (R.link (.inl e))) +
    ∑ e, linkHop b ev r (R.halfRank rk) (if R.flip e then R.dst e else R.src e)
      (if R.flip e then R.src e else R.dst e) e (t (R.link (.inr (.inr e)))) +
      (β : ℂ) • WR)) with hL'def
  have hL : IsReflected M L L' := by
    have h1 := (((IsReflected.sum Finset.univ fun e _ ↦ isReflected_linkEnergy (V := V) (n := n)
      (hU := hU) (rk := R.halfRank rk) (σ := R.flip) (ζ := ζ) (r := r) hT hTh hev e
        (a (R.link (.inl e)))).add (IsReflected.sum Finset.univ fun e _ ↦
          isReflected_linkHop (hU := hU) (r := r) hT hTh hev hrkh hζ (hne e) e (ht e))).add
            (hWLR.smul (β : ℂ))).smul (-(b₀ : ℂ))
    rw [star_neg, hreal, hreal, neg_smul, neg_smul] at h1
    exact h1
  have hfL : Commute f L := by
    refine (Commute.smul_right (((Commute.sum_right _ _ _ fun e _ ↦ ?_).add_right
      (Commute.sum_right _ _ _ fun e _ ↦ ?_)).add_right (hfW.smul_right _)) _).neg_right
    · exact (hfl e _).smul_right _
    · exact ((commute_parity_hopBox _ _ _ _).smul_right _).add_right
        ((commute_parity_hopBox _ _ _ _).smul_right _)
  -- the energy of the cut links
  set e₁ := -((b₀ : ℂ) • ∑ c, (a (R.link (.inr (.inl c))) : ℂ) •
    oneSite c (boxMatrix b (ev · ≤ r) (casimir T))) with he₁
  obtain ⟨he, he'⟩ := sum_casimir_mul_cutSplit (hU := hU) hT hTh hev R.dir
    (fun c ↦ a (R.link (.inr (.inl c)))) b₀ he₁
  -- the exponent in the three parts
  rw [← R.trace_halves_exp, map_mul]
  have key := trace_exp_nonneg_of_gluing (T := Q × Bool) (T' := C × Bool) (ν := ∀ c, F c)
    (ι := fun _ ↦ n × n) (κ := fun _ ↦ n × n) (ι' := fun _ ↦ n) (κ' := fun _ ↦ n)
    hw hwq hM hff hs hL hfL he he'
    (Z := fun x ↦ squareCut b ev r R.dir (qc x.1) (qc' x.1) x.2)
    (hZ := fun x ↦ isSplitBy_squareCut hT hTh hev R.dir _ _ _)
    (B := fun x α ↦ (√(b₀ * -β) : ℂ) • squareLeft b ev r V (qe x.1) x.2 α)
    (B' := fun x α ↦ (√(b₀ * -β) : ℂ) • squareRight b ev r V (qe x.1) x.2 α)
    (hB := fun x α ↦ by
      have h1 := (isReflected_square (V := V) (hU := hU) (rk := R.halfRank rk) (ζ := ζ) (r := r)
        hT hTh hev (hq x.1) x.2 α).smul (√(b₀ * -β) : ℂ)
      rwa [hreal] at h1)
    (hfB := fun x α ↦ (hfl _ _).smul_right _)
    (Y := fun x i j ↦ if x.2 then
        oneSite x.1 (boxMatrix b (ev · ≤ r) (inward D (R.dir x.1) j i)) else
        oneSite x.1 (boxMatrix b (ev · ≤ r) (outward D (R.dir x.1) i j)))
    (y := fun x i j ↦ if x.2 then oneSite x.1 (boxMatrix b (ev · ≤ r) (linkUrev D j i)) else
        oneSite x.1 (boxMatrix b (ev · ≤ r) (linkU D i j)))
    (hY := fun x ↦ by
      obtain ⟨c, _ | _⟩ := x
      · exact (isSplitBy_oneSite hT hTh hev R.dir c).1
      · exact (isSplitBy_oneSite hT hTh hev R.dir c).2)
    (A := fun x i ↦ (√(b₀ * τ x.1) : ℂ) • vertexPart ev r
      (stringMatrix (R.halfRank rk) (R.foot x.1) (if x.2 then c i else cdag i)))
    (A' := fun x i ↦ (√(b₀ * τ x.1) : ℂ) • (if x.2 then star (ζ (R.foot x.1)) •
        vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1) (cdag i)) else
          ζ (R.foot x.1) • vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1) (c i))))
    (hA := fun x i ↦ by
      obtain ⟨c, _ | _⟩ := x
      · have h1 := (isReflected_c_phase (E := E) (b := b) (hU := hU) (ev := ev) (r := r)
          (rk := R.halfRank rk) (σ := R.flip) (ζ := ζ) (R.foot c) i).smul (√(b₀ * τ c) : ℂ)
        rw [hreal] at h1
        exact h1
      · have h1 := (isReflected_cdag_phase (E := E) (b := b) (hU := hU) (ev := ev) (r := r)
          (rk := R.halfRank rk) (σ := R.flip) hζ (R.foot c) i).smul (√(b₀ * τ c) : ℂ)
        rw [hreal] at h1
        exact h1)
    (hfA := fun x i ↦ by
      have h1 : f * vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1)
          (if x.2 then c i else cdag i)) = -(vertexPart ev r (stringMatrix (R.halfRank rk)
            (R.foot x.1) (if x.2 then c i else cdag i)) * f) := by
        rw [hf, vertexPart, ← mul_kronecker_mul, ← mul_kronecker_mul,
          parityMatrix_mul_stringMatrix]
        · ext p q
          simp [kroneckerMap_apply]
        · split_ifs
          · exact parity_anticomm_c i
          · exact parity_anticomm_cdag i
      rw [Matrix.mul_smul, h1, Matrix.smul_mul, smul_neg])
    hfP hfO hP hO
  refine key.trans_eq ?_
  congr 3
  have hsq : ∀ x : ℝ, 0 ≤ x → (√x : ℂ) * √x = x := fun x hx ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  have heven : ∑ x : Q × Bool, ∑ α, ∑ β',
      ((√(b₀ * -β) : ℂ) • squareLeft b ev r V (qe x.1) x.2 α) ⊗ₖ
      (squareCut b ev r R.dir (qc x.1) (qc' x.1) x.2 α β' ⊗ₖ
        ((√(b₀ * -β) : ℂ) • squareRight b ev r V (qe x.1) x.2 β')) =
      -((b₀ : ℂ) • ((β : ℂ) • ∑ q, ∑ τ, squareBox b ev r V R.dir (qe q) (qc q) (qc' q) τ)) := by
    rw [Fintype.sum_prod_type]
    simp only [squareBox, smul_kronecker, kronecker_smul, smul_smul, ← Finset.smul_sum]
    rw [hsq _ (mul_nonneg hb₀ (neg_nonneg.2 hβ)), ← neg_smul]
    push_cast
    ring_nf
  set I₁ : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ := 1 with hI₁
  have hodd : ((s : ℂ) * Complex.I) • ∑ x : C × Bool, ∑ i, ∑ j,
      (((√(b₀ * τ x.1) : ℂ) • vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1)
        (if x.2 then c i else cdag i))) * f) ⊗ₖ
        ((if x.2 then oneSite x.1 (boxMatrix b (ev · ≤ r) (inward D (R.dir x.1) j i)) else
          oneSite x.1 (boxMatrix b (ev · ≤ r) (outward D (R.dir x.1) i j))) ⊗ₖ
          ((√(b₀ * τ x.1) : ℂ) • (if x.2 then star (ζ (R.foot x.1)) •
            vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1) (cdag j)) else
              ζ (R.foot x.1) • vertexPart ev r (stringMatrix (R.halfRank rk) (R.foot x.1)
                (c j))))) =
      -((b₀ : ℂ) • ∑ c, (R.outAmplitude t c • (∑ i, ∑ j,
          ((stringMatrix (R.halfRank rk) (R.foot c) (cdag i) ⊗ₖ I₁) * (parityMatrix n V ⊗ₖ I₁)) ⊗ₖ
            (oneSite c (boxMatrix b (ev · ≤ r) (outward D (R.dir c) i j)) ⊗ₖ
              (stringMatrix (R.halfRank rk) (R.foot c) (FermionFock.c j) ⊗ₖ I₁))) -
          star (R.outAmplitude t c) • ∑ j, ∑ i,
          ((stringMatrix (R.halfRank rk) (R.foot c) (FermionFock.c j) ⊗ₖ I₁) *
            (parityMatrix n V ⊗ₖ I₁)) ⊗ₖ
            (oneSite c (boxMatrix b (ev · ≤ r) (inward D (R.dir c) i j)) ⊗ₖ
              (stringMatrix (R.halfRank rk) (R.foot c) (cdag i) ⊗ₖ I₁)))) := by
    rw [Fintype.sum_prod_type, ← smul_neg, ← Finset.sum_neg_distrib, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Matrix.smul_mul, smul_kronecker,
      kronecker_smul, smul_smul, ← Finset.smul_sum]
    have h1 : star (R.outAmplitude t c) = (s * τ c * Complex.I) * star (ζ (R.foot c)) := by
      rw [hcut]
      simp only [star_mul', star_neg, hreal, Complex.star_def, Complex.conj_I]
      ring
    have h2 := hsq _ (mul_nonneg hb₀ (hτ c))
    rw [smul_add, smul_smul, smul_smul, h1, hcut, neg_sub, smul_sub, smul_smul, smul_smul,
      sub_eq_add_neg, ← neg_smul]
    refine congrArg₂ (· + ·) (congrArg₂ (· • ·) ?_ rfl) (congrArg₂ (· • ·) ?_ rfl)
    · have h3 : (b₀ * τ c : ℂ) = √(b₀ * τ c) * √(b₀ * τ c) := by
        rw [h2]
        push_cast
        ring
      linear_combination (-(s : ℂ) * Complex.I * star (ζ (R.foot c))) * h3
    · have h3 : (b₀ * τ c : ℂ) = √(b₀ * τ c) * √(b₀ * τ c) := by
        rw [h2]
        push_cast
        ring
      linear_combination (-(s : ℂ) * Complex.I * ζ (R.foot c)) * h3
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl hodd) heven).trans ?_
  rw [he₁, kronecker_neg_smul_one, hLdef, hL'def, neg_smul_kronecker, kronecker_neg_smul,
    kronecker_neg_smul, map_neg, map_smul, map_add, map_add, map_smul, R.halves_sum_linkEnergy ha,
    R.halves_sum_linkHop hrk, hWm]
  module

end Trace

end LatticeReflection

end YangMills

end LGT

end
