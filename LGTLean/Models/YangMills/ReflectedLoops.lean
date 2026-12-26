/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReflectedGauge
import LGTLean.Realization.MirrorOccupation

/-!
# Reflection positivity of the law of the Polyakov loops, below an energy cutoff

Let `H = Σ_e a_e E_e² + β Σ_p (tr U_p + h.c.)` be the Hamiltonian of a lattice gauge theory without
matter, and let `Γ(g)` be the gauge transformation with the values `g_v`. The function
`Z(g) = tr (e^{-b₀ H} Γ(g))` is the weight of the Polyakov loops `g_v` in the partition function.

Let the lattice have a reflection (`LGT.YangMills.LatticeReflection`), and let the links be
restricted to an electric energy of at most `r`. For `β ≤ 0` and matrices of determinant one, the
function `Z(g, h)` of the values `g` on the left half and `h` on the right half is a **positive
definite kernel**: `Σ_{i j} c_i c̄_j Z(g_i, g_j) ≥ 0`
(`LGT.YangMills.LatticeReflection.sum_trace_loopGauge_nonneg`). The reflection moves the group
elements to the mirror images of the vertices and does not change them.

*Proof.* The theorem `LGT.YangMills.LatticeReflection.trace_exp_nonneg` for the theory with fermions
is used without hopping terms, on the states with no fermion on the left half and with all modes
occupied on the right half. The gauge transformations act on these states of the fermions with the
factor `det D = 1`. That the theorem holds for every determinant is expected, but not proved here.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FermionFock LGT.LocalCutoff
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

namespace LatticeReflection

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} (ev : κ → ℝ) (r : ℝ) [Fintype {k // ev k ≤ r}]

/-- **A gauge transformation of the links** below the cutoff. -/
def loopGauge {V E : Type*} [Fintype E] (src dst : E → V) (g : V → G) :
    Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ :=
  piKronecker fun e ↦ boxMatrix b (ev · ≤ r) (leftHom D (g (src e)) * rightHom D (g (dst e)))

/-- **The electric energy** `Σ_e a_e E_e²` below the cutoff. -/
def loopEnergy {ι : Type*} [Fintype ι] (T : ι → lieAlgebra D) {E : Type*} [Fintype E]
    [DecidableEq E] (a : E → ℝ) : Matrix (E → {k // ev k ≤ r}) (E → {k // ev k ≤ r}) ℂ :=
  ∑ e, (a e : ℂ) • oneSite e (boxMatrix b (ev · ≤ r) (casimir T))

variable {b ev r}

section Occupation

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)

/-- No fermion on the left half, and all modes occupied on the right half. -/
def filledRight (n : Type*) [Fintype n] (v : VT) : Finset n :=
  Sum.elim (fun _ ↦ ∅) (fun _ ↦ Finset.univ) (R.vert.symm v)

/-- The gauge transformations with determinant one fix these states of the fermions. -/
theorem prod_fockMatrix_filledRight [Fintype VT] (hdet : ∀ g, (D g).det = 1) (g : VT → G) :
    ∏ v, fockMatrix (secondQ (D (g v))) (R.filledRight n v) (R.filledRight n v) = 1 := by
  refine Finset.prod_eq_one fun v _ ↦ ?_
  rw [fockMatrix_apply, filledRight]
  rcases R.vert.symm v with w | w
  · simp only [Sum.elim_inl]
    rw [show basis n ∅ = 1 from basis_empty, secondQ_vacuum, ← basis_empty,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  · simp only [Sum.elim_inr]
    rw [secondQ_basis_univ, hdet, one_smul, Module.Basis.repr_self, Finsupp.single_eq_same]

end Occupation

/-! ### The kernel -/

section Kernel

set_option synthInstance.maxSize 1024

private theorem kron_sum' {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kron_neg {X Y : Type*} (B : Matrix Y Y ℂ) (A : Matrix X X ℂ) :
    -(B ⊗ₖ A) = B ⊗ₖ (-A) := by
  ext x y
  simp

private theorem kronecker_conjMatrix_sum {m X : Type*} [Fintype m] (c : m → ℂ)
    (A : m → Matrix X X ℂ) : (∑ i, c i • A i) ⊗ₖ conjMatrix (∑ i, c i • A i) =
      ∑ i, ∑ j, (c i * star (c j)) • (A i ⊗ₖ conjMatrix (A j)) := by
  ext x y
  simp only [kroneckerMap_apply, conjMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_sum, star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem exp_one_kronecker {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (A : Matrix Y Y ℂ) :
    NormedSpace.exp ((1 : Matrix X X ℂ) ⊗ₖ A) = 1 ⊗ₖ NormedSpace.exp A := by
  have h := Matrix.exp_kronecker_sum (0 : Matrix X X ℂ) A
  rwa [zero_kronecker, zero_add, NormedSpace.exp_zero] at h

private theorem trace_occupied {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (A B : Matrix Y Y ℂ) (F : Matrix X X ℂ) (x₀ : X) :
    (((1 : Matrix X X ℂ) ⊗ₖ A) * ((F ⊗ₖ B) * (diagonal (Pi.single x₀ 1) ⊗ₖ 1))).trace =
      F x₀ x₀ * (A * B).trace := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [trace, Finset.sum_eq_single x₀]
  · simp [Matrix.mul_diagonal]
  · intro x _ hx
    simp [Matrix.mul_diagonal, Pi.single_eq_of_ne hx]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
  {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)
  [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype V] [Fintype C]
  [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D}

omit [DecidableEq ι] [DecidableEq VT] [DecidableEq ET] [DecidableEq V] [DecidableEq C]
  [DecidableEq E] [DecidableEq κ] [Fintype VT] [Fintype ET] [Fintype V] [Fintype C] [Fintype E]
  [Fintype ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Group G] [Fintype {k // ev k ≤ r}] in
/-- The state of the fermions that is used, in the two halves. -/
theorem eq_filledRight_iff (x : VT → Finset n) : x = R.filledRight n ↔
    (fun v ↦ x (R.vert (.inl v))) = (fun _ ↦ ∅) ∧
      (fun v ↦ (x (R.vert (.inr v)))ᶜ) = fun _ ↦ ∅ := by
  constructor
  · rintro rfl
    simp [filledRight]
  · rintro ⟨h1, h2⟩
    funext v
    obtain ⟨v | v, rfl⟩ := R.vert.surjective v
    · simpa [filledRight] using congrFun h1 v
    · simpa [filledRight] using congrFun h2 v

include hD in
/-- **The weight of the Polyakov loops is a positive definite kernel** in the values on the two
halves, below an energy cutoff. Let the lattice have a reflection `R`, let the electric couplings be
invariant under it, `b₀ ≥ 0` and **`β ≤ 0`**, and let the squares have the form of
`LGT.YangMills.LatticeReflection.trace_exp_nonneg`. For a compact group of unitary matrices of
**determinant one**, numbers `c_i` and gauge transformations `g_i` of the left half,

`Σ_{i j} c_i c̄_j tr (e^{-b₀ H} Γ(g_i, g_j)) ≥ 0`, `H = Σ_e a_e E_e² + β W`,

where `Γ(g, h)` has the values `g_v` at the vertex `v` of the left half and `h_v` at its mirror
image. -/
theorem sum_trace_loopGauge_nonneg {rk : VT → ℕ} (hrk : R.IsAdapted rk)
    (hrki : Function.Injective rk) (hne : ∀ e, R.src e ≠ R.dst e) (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (hdet : ∀ g, (D g).det = 1)
    {a : ET → ℝ} (ha : ∀ e, a (R.link (.inr (.inr e))) = a (R.link (.inl e)))
    {β b₀ : ℝ} (hβ : β ≤ 0) (hb₀ : 0 ≤ b₀)
    {Q : Type*} [Fintype Q] {qe : Q → E} {qc qc' : Q → C} (hq : ∀ q, R.flip (qe q) = false)
    {W : Matrix (ET → {k // ev k ≤ r}) (ET → {k // ev k ≤ r}) ℂ}
    {WL WR : Matrix ((V → Finset n) × (E → {k // ev k ≤ r}))
      ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ}
    (hW : R.halves ((1 : Matrix (VT → Finset n) (VT → Finset n) ℂ) ⊗ₖ W) =
      WL ⊗ₖ 1 + 1 ⊗ₖ (1 ⊗ₖ WR) +
        ∑ q, ∑ τ, squareBox b ev r V R.dir (qe q) (qc q) (qc' q) τ)
    (hWLR : IsReflected (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip 1) WL WR)
    (hfW : Commute (parityMatrix n V ⊗ₖ 1) WL)
    {m : Type*} [Fintype m] (c : m → ℂ) (g : m → V → G) :
    0 ≤ ∑ i, ∑ j, c i * star (c j) * (NormedSpace.exp (-((b₀ : ℂ) • (loopEnergy b ev r T a +
      (β : ℂ) • W))) * loopGauge b ev r Λ.src Λ.dst (R.joinGauge (g i) (g j))).trace := by
  classical
  -- the function of the occupied modes
  let f : (V → Finset n) → ℂ := Pi.single (fun _ ↦ ∅) 1
  have hO := LGT.sum_mul_gluing (κ := Unit) (w := cutSplit b hU ev r R.dir)
    (A := vertexPart (E := E) ev r (diagonal f)) (a := fun _ ↦ 1) (b := fun _ ↦ 1) (Z := 1)
    (by rw [Fintype.sum_unique, conjMatrix_one, one_kronecker_one, Matrix.one_mul,
      Matrix.mul_one])
    (isReflected_diagonal (E := E) (b := b) (hU := hU) (ev := ev) (r := r) (rk := R.halfRank rk)
      (σ := R.flip) (ζ := 1) f)
  rw [Fintype.sum_unique] at hO
  have hO' : vertexPart (E := E) ev r (diagonal f) ⊗ₖ ((1 : Matrix (C → {k // ev k ≤ r}) _ ℂ) ⊗ₖ
      vertexPart (E := E) ev r (diagonal fun t ↦ star (f fun v ↦ (t v)ᶜ))) =
      R.halves ((diagonal (Pi.single (R.filledRight n) 1) : Matrix (VT → Finset n) _ ℂ) ⊗ₖ
        (1 : Matrix (ET → {k // ev k ≤ r}) _ ℂ)) := by
    ext x y
    rw [halves_apply]
    simp only [vertexPart, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, mul_one, one_mul]
      have h1 := R.eq_filledRight_iff ((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm x).1
      simp only [halvesConfig, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr] at h1
      by_cases h2 : ((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm x).1 = R.filledRight n
      · rw [h2, Pi.single_eq_same]
        obtain ⟨h3, h4⟩ := h1.1 h2
        simp only [f]
        rw [h4, show x.1.1 = fun _ ↦ ∅ from h3, Pi.single_eq_same, star_one, one_mul]
      · rw [Pi.single_eq_of_ne h2]
        by_cases h3 : x.1.1 = fun _ ↦ ∅
        · have h4 : (fun v ↦ (x.2.2.1 v)ᶜ) ≠ fun _ ↦ ∅ := fun h4 ↦ h2 (h1.2 ⟨h3, h4⟩)
          simp only [f]
          rw [Pi.single_eq_of_ne h4, star_zero, mul_zero]
        · simp only [f]
          rw [Pi.single_eq_of_ne h3, zero_mul]
    · have h2 : ¬(((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm x).1 =
          ((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm y).1 ∧
            ((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm x).2 =
              ((R.halvesConfig (Finset n) {k // ev k ≤ r}).symm y).2) := fun h ↦
        hxy ((R.halvesConfig _ _).symm.injective (Prod.ext h.1 h.2))
      have h3 : ¬(x.1.1 = y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
          x.2.2.2 = y.2.2.2) := fun h ↦
        hxy (Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1 h.2.2.2.2)))
      have h4 : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (u : ℂ), ¬(P₁ ∧ P₂) →
          (if P₁ then u else 0) * (if P₂ then (1 : ℂ) else 0) = 0 := fun P₁ P₂ _ _ u h ↦ by
        split_ifs <;> simp_all
      rw [h4 _ _ _ h2]
      by_contra h5
      refine h3 ?_
      simp only [mul_eq_zero, ite_eq_right_iff, not_or, not_forall, exists_prop] at h5
      obtain ⟨⟨⟨h6, -⟩, h7, -⟩, h8, ⟨h9, -⟩, h10, -⟩ := h5
      exact ⟨h6, h7, h8.1, h9, h10⟩
  rw [hO'] at hO
  -- the gauge transformations
  have hP : (∑ _ : Unit, (∑ i, c i • R.halfGauge b ev r (g i)) ⊗ₖ
      conjMatrix (∑ i, c i • R.halfGauge b ev r (g i))) *
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip 1) =
      gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip 1) *
        R.halves (∑ i, ∑ j, (c i * star (c j)) •
          gaugeBox b ev r Λ.src Λ.dst (R.joinGauge (g i) (g j))) := by
    have h1 : ∀ i j, (R.halfGauge b ev r (g i) ⊗ₖ conjMatrix (R.halfGauge b ev r (g j))) *
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip 1) =
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip 1) *
          R.halves (gaugeBox b ev r Λ.src Λ.dst (R.joinGauge (g i) (g j))) := fun i j ↦
      R.halfGauge_mul_gluing hT hTh hev hdet (g i) (g j)
    have h2 : (∑ i, c i • R.halfGauge b ev r (g i)) ⊗ₖ
        conjMatrix (∑ i, c i • R.halfGauge b ev r (g i)) = ∑ i, ∑ j, (c i * star (c j)) •
          (R.halfGauge b ev r (g i) ⊗ₖ conjMatrix (R.halfGauge b ev r (g j))) :=
      kronecker_conjMatrix_sum c _
    rw [Fintype.sum_unique, h2, map_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, h1]
  have h := R.trace_exp_nonneg (r := r) (hD := hD) hrk hrki hne hT hTh hev hb ha (t := 0) (ζ := 1)
    (fun v ↦ by simp) (fun e ↦ by simp) (s := 1) (by norm_num) (τ := 0) (fun _ ↦ le_rfl)
    (fun c ↦ by simp [outAmplitude]) hβ hb₀ hq hW hWLR hfW (η := Unit)
    (P := fun _ ↦ ∑ i, c i • R.halfGauge b ev r (g i)) (fun _ ↦ by
      refine Commute.sum_right _ _ _ fun i _ ↦ Commute.smul_right ?_ _
      rw [halfGauge, gaugeBox, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, parityMatrix, piKronecker_mul, piKronecker_mul]
      congr 3
      funext v
      rw [← map_mul, ← map_mul, (commute_parity_secondQ _).eq])
    (O₀ := vertexPart (E := E) ev r (diagonal f) ⊗ₖ 1) (by
      rw [vertexPart, Commute, SemiconjBy]
      simp only [← mul_kronecker_mul, Matrix.one_mul]
      rw [parityMatrix_mul_diagonal]) hP hO
  refine h.trans_eq ?_
  have hexp : ∑ e, linkEnergy b ev r T VT n e (a e) + ∑ e, linkHop b ev r rk (Λ.src e) (Λ.dst e) e
      ((0 : ET → ℂ) e) + (β : ℂ) • ((1 : Matrix (VT → Finset n) (VT → Finset n) ℂ) ⊗ₖ W) =
      (1 : Matrix (VT → Finset n) (VT → Finset n) ℂ) ⊗ₖ (loopEnergy b ev r T a + (β : ℂ) • W) := by
    rw [kronecker_add, kronecker_smul, loopEnergy, kron_sum']
    simp only [linkHop, Pi.zero_apply, star_zero, zero_smul, add_zero, Finset.sum_const_zero,
      kronecker_smul]
    rfl
  rw [hexp, ← kronecker_smul, kron_neg, exp_one_kronecker]
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [gaugeBox, trace_occupied, piKronecker_apply, R.prod_fockMatrix_filledRight hdet, one_mul]
  rfl

end Kernel

end LatticeReflection

end YangMills

end LGT

end
