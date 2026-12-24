/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RepresentationBasis
import QICLean.Algebra.Kronecker.PiKronecker

/-!
# The Clebsch–Gordan vertex tensor

Zohar and Burrello build the vertex tensor of a gauge-invariant PEPS on the square lattice from
three Clebsch–Gordan coefficients,

`A^{j_p m_p}_{l r u d} = Σ_{j₁ j₂} α^{j_p j₁ j₂}_{j_l j_r j_u j_d}
  ⟨j_l m_l j_d m_d | j₁ m₁⟩ ⟨j₁ m₁ j_p m_p | j₂ m₂⟩ ⟨j₂ m₂ | j_r m_r j_u m_u⟩`

(`CGtensor`): the legs `l` and `d` at the targets of their links are fused into `j₁`, `j₁` and
the matter `p` into `j₂`, and `j₂` is split into the legs `r` and `u` at the sources of their
links. The weights `α` are free and depend only on the irreducible representations.

The proof of the virtual Gauss law `eqsym1` (Appendix A of the source) uses the
Clebsch–Gordan coefficients only through their intertwining property. This file proves it in
that generality, at a vertex of any lattice:

* `C₁` intertwines a representation on a space `K₁` with the tensor power of `D` on the legs at
  the targets of the links at the vertex;
* `C₂` intertwines a representation on `K₂` with the product of that on `K₁` and the matter
  representation;
* `C₃` intertwines the tensor power of `D` on the legs at the sources with the representation
  on `K₂`;
* `α` is any function of the sectors of the legs, of the matter, and of `K₁` and `K₂`.

On the square lattice the legs at the targets are `l` and `d` and those at the sources `r` and
`u`, and the Clebsch–Gordan coefficients of the source are such intertwiners; the spaces `K₁`
and `K₂` may carry several copies of an irreducible representation, as the source requires.

The intertwining lemmas of the first section mention no gauge theory and move to QICLean with
the next QICLean pin.

**Scope restriction (finite virtual and physical alphabets):** see
`docs/paper-gaps/zb15_finite_alphabets.tex`. The instance with the Clebsch–Gordan coefficients
of `SU(2)` (`LGTLean/TauCeti/RepresentationTheory/SU2/ClebschGordan/`), which intertwine the
Wigner matrices, is `LGTLean/Examples/PEPS/SU2ClebschGordanVertex.lean`; there the finite statement
is applied to the finitely many spins of a configuration of the legs, which gives `eqsym1` for all
spins.

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331), `eqsym1`
(lines 306–311) and Appendix A (lines 788–866).

## Main definitions

* `LGT.PEPS.RepBasis.cgMatrix` — the contraction `Σ_{k₁ k₂} α C₁ C₂ C₃`, a matrix from the
  legs at the sources to the legs at the targets and the matter.
* `LGT.PEPS.RepBasis.ofSplit` — the vertex tensor of such a matrix.

## Main results

* `LGT.PEPS.RepBasis.cgMatrix_intertwines` — the contraction is an intertwiner.
* `LGT.PEPS.RepBasis.ofSplit_sym` — a vertex tensor whose matrix is an intertwiner satisfies
  the virtual Gauss law `eqsym1`.
* `LGT.PEPS.RepBasis.gpeps_cg_invariant` — the Clebsch–Gordan vertex tensors with the link
  tensors of `eqBten2` give a gauge-invariant state.
-/

open Matrix
open scoped Kronecker

namespace LGT

namespace PEPS

namespace RepBasis

/-! ### Intertwiners that respect sectors -/

section Intertwiner

variable {m n : Type*}

/-- A matrix that does not mix sectors. -/
def PreservesLabels {L : Type*} (ℓ : m → L) (R : Matrix m m ℂ) : Prop :=
  ∀ x y, R x y ≠ 0 → ℓ x = ℓ y

/-- **A family of intertwiners indexed by sectors** assembles into an intertwiner, when both
representations respect the sectors. -/
theorem mul_of_labelFamily [Fintype m] [Fintype n] {L L' : Type*} {ℓ : m → L} {ℓ' : n → L'}
    {R : Matrix m m ℂ} {S : Matrix n n ℂ} (hR : PreservesLabels ℓ R) (hS : PreservesLabels ℓ' S)
    (T : L → L' → Matrix m n ℂ) (hT : ∀ a b, R * T a b = T a b * S) :
    R * Matrix.of (fun x y ↦ T (ℓ x) (ℓ' y) x y) =
      Matrix.of (fun x y ↦ T (ℓ x) (ℓ' y) x y) * S := by
  ext x y
  have h1 : (R * Matrix.of fun x y ↦ T (ℓ x) (ℓ' y) x y) x y = (R * T (ℓ x) (ℓ' y)) x y := by
    simp only [Matrix.mul_apply, of_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h : R x z = 0
    · simp [h]
    · rw [hR x z h]
  have h2 : ((Matrix.of fun x y ↦ T (ℓ x) (ℓ' y) x y) * S) x y = (T (ℓ x) (ℓ' y) * S) x y := by
    simp only [Matrix.mul_apply, of_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h : S z y = 0
    · simp [h]
    · rw [hS z y h]
  rw [h1, h2, hT]

theorem PreservesLabels.kronecker {P L L' : Type*} {ℓ : m → L} {ℓ' : P → L'}
    {R : Matrix m m ℂ} {Q : Matrix P P ℂ} (hR : PreservesLabels ℓ R) (hQ : PreservesLabels ℓ' Q) :
    PreservesLabels (fun x : m × P ↦ (ℓ x.1, ℓ' x.2)) (R ⊗ₖ Q) := by
  intro x y h
  rw [kroneckerMap_apply, mul_ne_zero_iff] at h
  simp only [hR _ _ h.1, hQ _ _ h.2]

theorem PreservesLabels.kronecker_fst {P L : Type*} {ℓ : m → L} {R : Matrix m m ℂ}
    (hR : PreservesLabels ℓ R) (Q : Matrix P P ℂ) :
    PreservesLabels (fun x : m × P ↦ ℓ x.1) (R ⊗ₖ Q) := by
  intro x y h
  rw [kroneckerMap_apply, mul_ne_zero_iff] at h
  exact hR _ _ h.1

theorem PreservesLabels.piKronecker {S X L : Type*} [Fintype S] {ℓ : X → L}
    {R : Matrix X X ℂ} (hR : PreservesLabels ℓ R) :
    PreservesLabels (fun η : S → X ↦ ℓ ∘ η) (Matrix.piKronecker fun _ : S ↦ R) := by
  intro η η' h
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at h
  funext p
  exact hR _ _ (h p (Finset.mem_univ p))

end Intertwiner

/-! ### The contraction of three intertwiners -/

section Contraction

variable {I O P K₁ K₂ : Type*} [Fintype I] [Fintype O] [Fintype P] [Fintype K₁] [Fintype K₂]
  [DecidableEq P] {LI LP L₁ L₂ LO : Type*}

/-- The Clebsch–Gordan contraction
`(α C₁ C₂ C₃)_{(i, s), o} = Σ_{k₁ k₂} α(ℓ i, ℓ s, ℓ k₁, ℓ k₂, ℓ o) C₁_{i k₁} C₂_{(k₁, s) k₂}
C₃_{k₂ o}`. For Clebsch–Gordan coefficients `C₁ = ⟨l d | j₁⟩`, `C₂ = ⟨j₁ p | j₂⟩` and
`C₃ = ⟨j₂ | r u⟩` this is `CGtensor` of arXiv:1511.08426 (lines 325–331). -/
def cgMatrix (ℓI : I → LI) (ℓP : P → LP) (ℓ₁ : K₁ → L₁) (ℓ₂ : K₂ → L₂) (ℓO : O → LO)
    (α : LI → LP → L₁ → L₂ → LO → ℂ) (C₁ : Matrix I K₁ ℂ) (C₂ : Matrix (K₁ × P) K₂ ℂ)
    (C₃ : Matrix K₂ O ℂ) : Matrix (I × P) O ℂ :=
  Matrix.of fun x y ↦ ∑ k₁, ∑ k₂,
    α (ℓI x.1) (ℓP x.2) (ℓ₁ k₁) (ℓ₂ k₂) (ℓO y) * (C₁ x.1 k₁ * C₂ (k₁, x.2) k₂ * C₃ k₂ y)

/-- The middle factor, with the weights for fixed outer sectors. -/
def cgMiddle (ℓP : P → LP) (ℓ₁ : K₁ → L₁) (ℓ₂ : K₂ → L₂) (α : LI → LP → L₁ → L₂ → LO → ℂ)
    (a : LI) (b : LO) (C₂ : Matrix (K₁ × P) K₂ ℂ) : Matrix (K₁ × P) K₂ ℂ :=
  Matrix.of fun q k₂ ↦ α a (ℓP q.2) (ℓ₁ q.1) (ℓ₂ k₂) b * C₂ q k₂

omit [Fintype I] [Fintype O] in
/-- The contraction is the product `(C₁ ⊗ 1) C₂' C₃` with the weights in the middle factor. -/
theorem cgMatrix_eq (ℓI : I → LI) (ℓP : P → LP) (ℓ₁ : K₁ → L₁) (ℓ₂ : K₂ → L₂) (ℓO : O → LO)
    (α : LI → LP → L₁ → L₂ → LO → ℂ) (C₁ : Matrix I K₁ ℂ) (C₂ : Matrix (K₁ × P) K₂ ℂ)
    (C₃ : Matrix K₂ O ℂ) :
    cgMatrix ℓI ℓP ℓ₁ ℓ₂ ℓO α C₁ C₂ C₃ = Matrix.of fun x y ↦
      ((C₁ ⊗ₖ (1 : Matrix P P ℂ)) * cgMiddle ℓP ℓ₁ ℓ₂ α (ℓI x.1) (ℓO y) C₂ * C₃) x y := by
  ext x y
  simp only [cgMatrix, cgMiddle, of_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  ring

omit [DecidableEq P] in
/-- **The Clebsch–Gordan contraction is an intertwiner**: if `C₁`, `C₂` and `C₃` intertwine
and the representations respect the sectors, then so does `Σ α C₁ C₂ C₃`, for any weights `α`.
Source: arXiv:1511.08426, Appendix A. -/
theorem cgMatrix_intertwines {ℓI : I → LI} {ℓP : P → LP} {ℓ₁ : K₁ → L₁} {ℓ₂ : K₂ → L₂}
    {ℓO : O → LO} (α : LI → LP → L₁ → L₂ → LO → ℂ) {RI : Matrix I I ℂ} {Q : Matrix P P ℂ}
    {R₁ : Matrix K₁ K₁ ℂ} {R₂ : Matrix K₂ K₂ ℂ} {RO : Matrix O O ℂ} (hRI : PreservesLabels ℓI RI)
    (hQ : PreservesLabels ℓP Q) (hR₁ : PreservesLabels ℓ₁ R₁) (hR₂ : PreservesLabels ℓ₂ R₂)
    (hRO : PreservesLabels ℓO RO) {C₁ : Matrix I K₁ ℂ} {C₂ : Matrix (K₁ × P) K₂ ℂ}
    {C₃ : Matrix K₂ O ℂ} (h₁ : RI * C₁ = C₁ * R₁) (h₂ : (R₁ ⊗ₖ Q) * C₂ = C₂ * R₂)
    (h₃ : R₂ * C₃ = C₃ * RO) :
    (RI ⊗ₖ Q) * cgMatrix ℓI ℓP ℓ₁ ℓ₂ ℓO α C₁ C₂ C₃ =
      cgMatrix ℓI ℓP ℓ₁ ℓ₂ ℓO α C₁ C₂ C₃ * RO := by
  classical
  have hmid : ∀ a b, (R₁ ⊗ₖ Q) * cgMiddle ℓP ℓ₁ ℓ₂ α a b C₂ =
      cgMiddle ℓP ℓ₁ ℓ₂ α a b C₂ * R₂ := fun a b ↦ by
    have h := mul_of_labelFamily (ℓ := fun q : K₁ × P ↦ (ℓ₁ q.1, ℓP q.2)) (ℓ' := ℓ₂)
      (hR₁.kronecker hQ) hR₂ (fun c d ↦ α a c.2 c.1 d b • C₂)
      (fun c d ↦ by rw [Matrix.mul_smul, h₂, Matrix.smul_mul])
    simpa only [cgMiddle, Matrix.smul_apply, smul_eq_mul] using h
  rw [cgMatrix_eq]
  refine mul_of_labelFamily (hRI.kronecker_fst Q) hRO
    (fun a b ↦ (C₁ ⊗ₖ (1 : Matrix P P ℂ)) * cgMiddle ℓP ℓ₁ ℓ₂ α a b C₂ * C₃) fun a b ↦ ?_
  have hk : (RI ⊗ₖ Q) * (C₁ ⊗ₖ (1 : Matrix P P ℂ)) = (C₁ ⊗ₖ (1 : Matrix P P ℂ)) * (R₁ ⊗ₖ Q) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁, Matrix.mul_one,
      Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hk, Matrix.mul_assoc _ (R₁ ⊗ₖ Q), hmid,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, h₃, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

omit [Fintype I] [Fintype O] in
theorem kronecker_one_mul_apply {I' : Type*} [Fintype I'] (A : Matrix I I' ℂ)
    (N : Matrix (I' × P) O ℂ) (i : I) (s : P) (y : O) :
    ((A ⊗ₖ (1 : Matrix P P ℂ)) * N) (i, s) y = ∑ a, A i a * N (a, s) y := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype O] [DecidableEq P] in
theorem one_kronecker_mul_apply [DecidableEq I] (B : Matrix P P ℂ) (N : Matrix (I × P) O ℂ)
    (i : I) (s : P) (y : O) :
    (((1 : Matrix I I ℂ) ⊗ₖ B) * N) (i, s) y = ∑ s', B s s' * N (i, s') y := by
  simp [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_irrel]

end Contraction

/-! ### The vertex tensor of a matrix -/

variable {G : Type*} [Group G] {X ι : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι]
  {j : X → ι} {D : G →* Matrix X X ℂ}

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

open TNLean.Network.DependentBondNetwork

/-- The legs at a vertex that sit at the targets of their links (`l` and `d` on the square
lattice). -/
abbrev InLeg (v : V) := {p : IncidentEndpoint Λ.src Λ.dst v // p.val.2 = true}

/-- The legs at a vertex that sit at the sources of their links (`r` and `u` on the square
lattice). -/
abbrev OutLeg (v : V) := {p : IncidentEndpoint Λ.src Λ.dst v // ¬p.val.2 = true}

/-- The vertex tensor `A(η, s) = M_{(η_in, s), η_out}` of a matrix from the legs at the sources
to the legs at the targets and the matter. -/
def ofSplit {P : Type*} (v : V) (M : Matrix ((InLeg Λ v → X) × P) (OutLeg Λ v → X) ℂ) :
    LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P → ℂ :=
  fun η s ↦ M ((fun p ↦ η p.val), s) (fun p ↦ η p.val)

omit [DecidableEq ι] [DecidableEq E] in
/-- The action on the virtual legs splits into `D(g⁻¹)` on the legs at the targets and
`D(g)ᵀ` on the legs at the sources. -/
theorem legAction_eq_split (g : G) (v : V) (η η' : LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v) :
    legAction D Λ g v η η' =
      Matrix.piKronecker (fun _ : InLeg Λ v ↦ D g⁻¹) (fun p ↦ η p.val) (fun p ↦ η' p.val) *
        Matrix.piKronecker (fun _ : OutLeg Λ v ↦ D g) (fun p ↦ η' p.val) (fun p ↦ η p.val) := by
  simp only [legAction, gaugeAction, endpointAction, piKronecker_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun p : IncidentEndpoint Λ.src Λ.dst v ↦
    p.val.2 = true)]
  congr 1
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [p.property]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [p.property]

omit [DecidableEq ι] in
/-- **A vertex tensor whose matrix is an intertwiner satisfies the virtual Gauss law**
`eqsym1`: if `(D^{⊗in}(g) ⊗ Q(g)) M = M D^{⊗out}(g)`, then the vertex tensor of `M` carries
`Q(g)` on the matter into the action of `g` on the virtual legs. Source: arXiv:1511.08426,
`eqsym1`, lines 306–311. -/
theorem ofSplit_sym {P : Type*} [Fintype P] [DecidableEq P] (Q : G →* Matrix P P ℂ) (v : V)
    (M : Matrix ((InLeg Λ v → X) × P) (OutLeg Λ v → X) ℂ)
    (hM : ∀ g, (Matrix.piKronecker (fun _ : InLeg Λ v ↦ D g) ⊗ₖ Q g) * M =
      M * Matrix.piKronecker (fun _ : OutLeg Λ v ↦ D g))
    (g : G) (η : LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v) (s : P) :
    ∑ s', Q g s s' * ofSplit Λ v M η s' =
      ∑ η', legAction D Λ g v η η' * ofSplit Λ v M η' s := by
  let PI := fun h : G ↦ Matrix.piKronecker (fun _ : InLeg Λ v ↦ D h)
  let PO := fun h : G ↦ Matrix.piKronecker (fun _ : OutLeg Λ v ↦ D h)
  let e := Equiv.piEquivPiSubtypeProd (fun p : IncidentEndpoint Λ.src Λ.dst v ↦ p.val.2 = true)
    (fun _ ↦ X)
  let ηi : InLeg Λ v → X := fun p ↦ η p.val
  let ηo : OutLeg Λ v → X := fun p ↦ η p.val
  have hsplit : ∑ η', legAction D Λ g v η η' * ofSplit Λ v M η' s =
      ∑ a, ∑ b, PI g⁻¹ ηi a * PO g b ηo * M (a, s) b := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun η' ↦ ?_
    rw [legAction_eq_split]
    rfl
  have hinv : PI g⁻¹ * PI g = 1 := by
    simp only [PI, piKronecker_mul, ← map_mul, inv_mul_cancel, map_one, piKronecker_one]
  calc ∑ s', Q g s s' * ofSplit Λ v M η s'
      = (((1 : Matrix (InLeg Λ v → X) (InLeg Λ v → X) ℂ) ⊗ₖ Q g) * M) (ηi, s) ηo :=
        (one_kronecker_mul_apply _ _ _ _ _).symm
    _ = ((((PI g⁻¹ * PI g) ⊗ₖ ((1 : Matrix P P ℂ) * Q g)) * M :
          Matrix ((InLeg Λ v → X) × P) (OutLeg Λ v → X) ℂ)) (ηi, s) ηo := by
        rw [hinv, Matrix.one_mul]
    _ = ((PI g⁻¹ ⊗ₖ (1 : Matrix P P ℂ)) * ((PI g ⊗ₖ Q g) * M)) (ηi, s) ηo := by
        rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    _ = ((PI g⁻¹ ⊗ₖ (1 : Matrix P P ℂ)) * (M * PO g)) (ηi, s) ηo := by rw [hM g]
    _ = ∑ a, PI g⁻¹ ηi a * (M * PO g) (a, s) ηo := kronecker_one_mul_apply _ _ _ _ _
    _ = _ := by
        rw [hsplit]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring

/-! ### Gauge invariance -/

variable [Fintype V] {P : V → Type*} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]
  {K₁ K₂ : V → Type*} [∀ v, Fintype (K₁ v)] [∀ v, Fintype (K₂ v)] [∀ v, DecidableEq (K₁ v)]
  [∀ v, DecidableEq (K₂ v)]

/-- **The Clebsch–Gordan vertex tensor** at `v`:
`A(η, s) = Σ_{k₁ k₂} α(j(η_in), j(s), j(k₁), j(k₂), j(η_out)) (C₁)_{η_in k₁}
(C₂)_{(k₁, s) k₂} (C₃)_{k₂ η_out}`, with every sector labelled by the irreducible
representations `ι`. Source: arXiv:1511.08426, `CGtensor`, lines 325–331. -/
def cgTensor (j : X → ι) (jP : (v : V) → P v → ι) (j₁ : (v : V) → K₁ v → ι)
    (j₂ : (v : V) → K₂ v → ι)
    (α : (v : V) → (InLeg Λ v → ι) → ι → ι → ι → (OutLeg Λ v → ι) → ℂ)
    (C₁ : (v : V) → Matrix (InLeg Λ v → X) (K₁ v) ℂ) (C₂ : (v : V) → Matrix (K₁ v × P v) (K₂ v) ℂ)
    (C₃ : (v : V) → Matrix (K₂ v) (OutLeg Λ v → X) ℂ) (v : V) :
    LocalConfig Λ.src Λ.dst (fun _ : E ↦ X) v → P v → ℂ :=
  ofSplit Λ v (cgMatrix (fun a ↦ j ∘ a) (jP v) (j₁ v) (j₂ v) (fun b ↦ j ∘ b) (α v) (C₁ v) (C₂ v)
    (C₃ v))

/-- **Gauge invariance of the Clebsch–Gordan PEPS**: with intertwiners `C₁`, `C₂`, `C₃` and any
weights `α`, the Clebsch–Gordan vertex tensors and the link tensors of `eqBten2` give a
gauge-invariant state. Source: arXiv:1511.08426, `CGtensor` (lines 325–331), Appendix A and
lines 403–437. -/
theorem gpeps_cg_invariant (hD : ∀ g x y, D g x y ≠ 0 → j x = j y)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) (jP : (v : V) → P v → ι)
    (hQ : ∀ v g, PreservesLabels (jP v) (Q v g))
    (D₁ : (v : V) → G →* Matrix (K₁ v) (K₁ v) ℂ) (D₂ : (v : V) → G →* Matrix (K₂ v) (K₂ v) ℂ)
    (j₁ : (v : V) → K₁ v → ι) (j₂ : (v : V) → K₂ v → ι)
    (hD₁ : ∀ v g, PreservesLabels (j₁ v) (D₁ v g)) (hD₂ : ∀ v g, PreservesLabels (j₂ v) (D₂ v g))
    (C₁ : (v : V) → Matrix (InLeg Λ v → X) (K₁ v) ℂ) (C₂ : (v : V) → Matrix (K₁ v × P v) (K₂ v) ℂ)
    (C₃ : (v : V) → Matrix (K₂ v) (OutLeg Λ v → X) ℂ)
    (h₁ : ∀ v g, Matrix.piKronecker (fun _ : InLeg Λ v ↦ D g) * C₁ v = C₁ v * D₁ v g)
    (h₂ : ∀ v g, (D₁ v g ⊗ₖ Q v g) * C₂ v = C₂ v * D₂ v g)
    (h₃ : ∀ v g, D₂ v g * C₃ v = C₃ v * Matrix.piKronecker (fun _ : OutLeg Λ v ↦ D g))
    (α : (v : V) → (InLeg Λ v → ι) → ι → ι → ι → (OutLeg Λ v → ι) → ℂ) (β : E → ι → ℂ)
    (k : V → G) :
    gaugeOp Λ Q (fun _ ↦ leftHom D) (fun _ ↦ rightHom D) k
        (gpeps Λ (fun _ ↦ X) (cgTensor Λ j jP j₁ j₂ α C₁ C₂ C₃) fun e ↦ linkTensor j (β e)) =
      gpeps Λ (fun _ ↦ X) (cgTensor Λ j jP j₁ j₂ α C₁ C₂ C₃) fun e ↦ linkTensor j (β e) := by
  refine gpeps_invariant Λ hD _ Q (fun v g η s ↦ ofSplit_sym Λ (Q v) v _ (fun g ↦ ?_) g η s) β k
  have hDl : PreservesLabels j (D g) := hD g
  exact cgMatrix_intertwines (α v) hDl.piKronecker (hQ v g) (hD₁ v g) (hD₂ v g)
    hDl.piKronecker (h₁ v g) (h₂ v g) (h₃ v g)

end RepBasis

end PEPS

end LGT
