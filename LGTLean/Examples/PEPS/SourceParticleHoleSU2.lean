/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteCoefficient
import LGTLean.Examples.PEPS.SourceSymmetrySU2
import LGTLean.States.PEPS.Fermionic.ParticleHole

/-!
# The exchange of virtual particles and holes for the `SU(2)` state

Consider the state with one matrix `T` in the legs `ψ, l, d, r, u` at every vertex of a bipartite
graph at which every vertex has exactly one leg of each kind, as on the even torus. The exchange of
the particles and holes of all virtual modes (`LGT.FermionicPEPS.gaussianHole`), followed by the
matrix `i ε` on every virtual doublet, which intertwines the contragredient representation with the
original one and restores the singlets of the links, gives the state of another matrix `N`
(`LGT.FermionicPEPS.SU2.exists_projectedState_legState_eq_smul`). The two states in a background
field are proportional, with a constant that does not depend on the field.

For the matrix `T(t, x, z)` of the source the result is of the same form. For the pure gauge theory,
`t = 0`, the parameters `(x, z)` and

`x' = x / (x² - z²)`, `z' = z / (x² - z²)`

describe the same state if `x² ≠ z²` (`LGT.FermionicPEPS.SU2.exists_projectedState_eq_smul_zero`).
This is the inversion over the hyperbolae `x² - z² = ±1`. With matter,

`(t, x, z)` and `(i t / (x + σ z), x / (x² - z²), -z / (x² - z²))`

describe the same state, where `σ = ±1` is the sign in `1 + η² = σ √2 η`
(`LGT.FermionicPEPS.SU2.exists_projectedState_sourceState_eq_smul`). The source treats `t = 0`; the
statement with matter is not in the source.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `Hyptran`, lines
1103–1201 and 1599.

## Main definitions

* `LGT.FermionicPEPS.SU2.hyperbolicInversion` — the map `(x, z) ↦ (x', z')`.

## Main results

* `LGT.FermionicPEPS.SU2.exists_projectedState_legState_eq_smul` — any matrix in the legs.
* `LGT.FermionicPEPS.SU2.exists_projectedState_sourceState_eq_smul` — the matrix `T(t, x, z)`.
* `LGT.FermionicPEPS.SU2.exists_projectedState_eq_smul_zero` — `Hyptran`.
* `LGT.FermionicPEPS.SU2.exists_mem_region` — the region between the hyperbolae in the first
  quadrant contains all states of the pure gauge theory with real parameters.
* `LGT.FermionicPEPS.SU2.legIndex_squareTorus_bijective` — the torus satisfies the hypothesis.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

/-! ### The blocks of the legs -/

/-- The matrix on the doublet of a leg that follows the exchange of particles and holes: `1` for the
matter and `i ε` for the virtual legs. -/
def holeLeg (p : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p = 0 then 1 else Complex.I • ε

/-- The sign `1` of the right legs `ψ, l, d` and `-1` of the left legs `r, u`. -/
def legSign (p : Fin 5) : ℂ :=
  if p < 3 then 1 else -1

private def legFrame (p : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ := if p < 3 then 1 else ε

private theorem ε_transpose : εᵀ = -ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ε]

private theorem ε_mul_ε : ε * ε = -1 := by
  rw [← neg_neg (ε * ε), ← Matrix.mul_neg, ← ε_transpose, ε_mul_transpose]

private theorem legFrame_mul_ε (p : Fin 5) : legFrame p * ε = ε * legFrame p := by
  unfold legFrame
  split_ifs <;> simp

private theorem legFrame_transpose_mul (p : Fin 5) : (legFrame p)ᵀ * legFrame p = 1 := by
  unfold legFrame
  split_ifs <;> simp [ε_transpose, ε_mul_ε]

private theorem legFrame_mul_transpose (p : Fin 5) : legFrame p * (legFrame p)ᵀ = 1 := 
  mul_eq_one_comm.mp (legFrame_transpose_mul p)

private theorem ε_mul_legFrame_transpose (p : Fin 5) : ε * (legFrame p)ᵀ = (legFrame p)ᵀ * ε := by
  unfold legFrame
  split_ifs <;> simp [ε_transpose]

private theorem legBlock_eq (T : Matrix (Fin 5) (Fin 5) ℂ) (p q : Fin 5) :
    legBlock T p q = (legSign p * T p q) • (legFrame p * (legFrame q)ᵀ * ε) := by
  unfold legBlock legSign legFrame
  split_ifs <;> simp [ε_transpose, ε_mul_ε]

theorem holeLeg_mul_self (p : Fin 5) : holeLeg p * holeLeg p = 1 := by
  unfold holeLeg
  split_ifs <;> simp [smul_smul, ε_mul_ε]

private theorem legBlock_mul_holeLeg (T N : Matrix (Fin 5) (Fin 5) ℂ) (p : Fin 5) {r : Fin 5}
    (hr : r ≠ 0) (q : Fin 5) :
    legBlock T p r * (holeLeg r * legBlock N r q) =
      -(Complex.I * legSign p * (T p r * legSign r * N r q)) •
        (legFrame p * (legFrame q)ᵀ * ε) := by
  rw [legBlock_eq, legBlock_eq, holeLeg, ite_eq_right hr]
  have h : legFrame p * (legFrame r)ᵀ * ε * (ε * (legFrame r * (legFrame q)ᵀ * ε)) =
      -(legFrame p * (legFrame q)ᵀ * ε) := by
    calc _ = legFrame p * (legFrame r)ᵀ * (ε * ε) * legFrame r * (legFrame q)ᵀ * ε := by
          simp only [Matrix.mul_assoc]
      _ = -(legFrame p * ((legFrame r)ᵀ * legFrame r) * (legFrame q)ᵀ * ε) := by
          rw [ε_mul_ε]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [legFrame_transpose_mul, Matrix.mul_one]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h,
    smul_smul, smul_smul,
    smul_neg, neg_smul]
  congr 2
  ring

/-- **The relation between the matrices of two states that are exchanged**, in the list of legs.
With `s = diag(1, 1, 1, -1, -1)` and `v` the virtual legs, `T_{vv} s N_{vv} = s`,
`i N_{0v} + T_{0v} s N_{vv} = 0`, `-i T_{vv} s N_{v0} = T_{v0}` and
`N_{00} - i T_{0v} s N_{v0} = T_{00}`. -/
structure IsLegHole (T N : Matrix (Fin 5) (Fin 5) ℂ) : Prop where
  /-- The columns of the virtual legs. -/
  virtual : ∀ p q, q ≠ 0 → (if p = 0 then Complex.I * N 0 q else 0) +
    ∑ r with r ≠ 0, T p r * legSign r * N r q = if p = q then legSign p else 0
  /-- The column of the matter. -/
  matter : ∀ p, (if p = 0 then N 0 0 else 0) -
    Complex.I * ∑ r with r ≠ 0, T p r * legSign r * N r 0 = T p 0

private theorem IsLegHole.sum_legBlock {T N : Matrix (Fin 5) (Fin 5) ℂ} (h : IsLegHole T N)
    (p q : Fin 5) :
    (if p = 0 then holeLeg p * legBlock N p q * (holeLeg q)ᵀ else 0) +
        ∑ r with r ≠ 0, legBlock T p r * (holeLeg r * legBlock N r q * (holeLeg q)ᵀ) =
      if q = 0 then legBlock T p 0 else if p = q then 1 else 0 := by
  have h1 : ∑ r with r ≠ 0, legBlock T p r * (holeLeg r * legBlock N r q * (holeLeg q)ᵀ) =
      -(Complex.I * legSign p * ∑ r with r ≠ 0, T p r * legSign r * N r q) •
        (legFrame p * (legFrame q)ᵀ * ε * (holeLeg q)ᵀ) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← Matrix.mul_assoc, legBlock_mul_holeLeg T N p (Finset.mem_filter.mp hr).2 q,
      Matrix.smul_mul]
  have h2 : (if p = 0 then holeLeg p * legBlock N p q * (holeLeg q)ᵀ else 0) =
      (legSign p * if p = 0 then N p q else 0) •
        (legFrame p * (legFrame q)ᵀ * ε * (holeLeg q)ᵀ) := by
    split_ifs with hp
    · rw [holeLeg, ite_eq_left hp, Matrix.one_mul, legBlock_eq, Matrix.smul_mul]
    · simp
  rw [h1, h2, ← add_smul]
  by_cases hq : q = 0
  · subst hq
    rw [ite_eq_left rfl, legBlock_eq, ← h.matter p, holeLeg, ite_eq_left rfl, transpose_one,
      Matrix.mul_one]
    congr 1
    split_ifs with hp
    · subst hp
      ring
    · ring
  · have h3 : legFrame p * (legFrame q)ᵀ * ε * (holeLeg q)ᵀ =
        Complex.I • (legFrame p * (legFrame q)ᵀ) := by
      rw [holeLeg, ite_eq_right hq, transpose_smul, Matrix.mul_smul, Matrix.mul_assoc _ ε,
        ε_mul_transpose, Matrix.mul_one]
    have h4 := h.virtual p q hq
    rw [ite_eq_right hq, h3, smul_smul]
    have h5 : (legSign p * (if p = 0 then N p q else 0) +
        -(Complex.I * legSign p * ∑ r with r ≠ 0, T p r * legSign r * N r q)) * Complex.I =
        legSign p * if p = q then legSign p else 0 := by
      rw [← h4]
      split_ifs with hp
      · subst hp
        linear_combination -legSign 0 * (∑ r with r ≠ 0, T 0 r * legSign r * N r q) *
          Complex.I_mul_I
      · linear_combination -legSign p * (∑ r with r ≠ 0, T p r * legSign r * N r q) *
          Complex.I_mul_I
    rw [h5]
    split_ifs with hpq
    · subst hpq
      rw [legFrame_mul_transpose]
      unfold legSign
      split_ifs <;> simp
    · simp

/-- **The matrix `T(t, x, z)` of the source is exchanged with a matrix of the same form.** For
`x X - z Z = 1` and `x Z = z X`, that is `X = x / (x² - z²)` and `Z = z / (x² - z²)`, and
`1 + η² = σ √2 η` with `σ = ±1`, the matrices `T(τ (x + σ z), x, z)` and `T(i τ, X, -Z)` are
related. Source: arXiv:1607.08115, `Hyptran`, lines 1179–1190, for `t = 0`. -/
theorem isLegHole_sourceMatrix {η τ X Z x z σ : ℂ} (hη : η ≠ 0) (hσ : σ ^ 2 = 1)
    (h : 1 + η ^ 2 = σ * √2 * η) (h1 : x * X - z * Z = 1) (h2 : x * Z = z * X) :
    IsLegHole (sourceMatrix η (τ * (x + σ * z)) x z) (sourceMatrix η (Complex.I * τ) X (-Z)) := by
  have hc : (((√2 : ℝ) : ℂ))⁻¹ ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr : ((√2 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ)⁻¹ := by
    have : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
    field_simp at hc ⊢
    linear_combination -hc
  have hu : 1 + η⁻¹ ^ 2 = 2 * σ * ((√2 : ℝ) : ℂ)⁻¹ * η⁻¹ := by
    rw [hr] at h
    field_simp at h ⊢
    linear_combination h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hs : ∀ f : Fin 5 → ℂ, ∑ r with r ≠ 0, f r = f 1 + f 2 + f 3 + f 4 := fun f ↦ by
    rw [Finset.sum_filter, Fin.sum_univ_five]
    simp
  clear hr h
  constructor
  all_goals simp only [sourceMatrix, div_eq_mul_inv, hs, legSign]
  all_goals
    generalize ((√2 : ℝ) : ℂ)⁻¹ = c at *
    generalize η⁻¹ = u at *
    generalize Complex.I = i at *
  · intro p q hq
    fin_cases p <;> fin_cases q <;> simp at hq ⊢ <;> grind
  · intro p
    fin_cases p <;> simp <;> grind

/-! ### The state of a graph -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {dir : E → Bool}

/-- The modes at a vertex with one leg of each kind, as the pairs of a leg and a component. -/
private def legModeEquiv {v : V} (hv : Function.Bijective (legIndex (Λ := Λ) dir v)) :
    VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v ≃ Fin 5 × Fin 2 :=
  (vertexLegEquiv Λ v).trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.ofBijective _ hv) (Equiv.refl _)))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem legModeEquiv_apply {v : V} (hv : Function.Bijective (legIndex (Λ := Λ) dir v))
    (i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v) :
    legModeEquiv hv i = (label dir i.val, component i.val) := by
  obtain ⟨⟨_, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hi⟩ := i <;> rfl

/-- A family of blocks as one matrix. -/
private def ofBlocks (C : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 5 × Fin 2) (Fin 5 × Fin 2) ℂ :=
  Matrix.of fun i j ↦ C i.1 j.1 i.2 j.2

private theorem ofBlocks_mul (C D : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    ofBlocks C * ofBlocks D = ofBlocks fun p q ↦ ∑ r, C p r * D r q := by
  ext i j
  simp only [ofBlocks, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private abbrev virtualLegs : Finset (Fin 5 × Fin 2) :=
  Finset.univ.filter fun i ↦ i.1 ≠ 0

private theorem holeDenom_ofBlocks (C : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    holeDenom virtualLegs (ofBlocks C) =
      ofBlocks fun p r ↦ if r = 0 then (if p = 0 then 1 else 0) else C p r := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [holeDenom, modeProj, Matrix.add_apply, mul_diagonal, Matrix.sub_apply, Matrix.one_apply,
    diagonal_apply]
  by_cases hq : q = 0 <;> by_cases hp : p = 0 <;> by_cases hab : a = b <;> by_cases hpq : p = q <;>
    simp_all [ofBlocks]

private theorem holeNumer_ofBlocks (C : Fin 5 → Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) :
    holeNumer virtualLegs (ofBlocks C) =
      ofBlocks fun p q ↦ if q = 0 then C p 0 else if p = q then 1 else 0 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  rw [holeNumer, Matrix.mul_sub, Matrix.mul_one, modeProj, Matrix.add_apply, Matrix.sub_apply,
    mul_diagonal, diagonal_apply]
  by_cases hq : q = 0 <;> by_cases hp : p = q <;> by_cases hab : a = b <;>
    simp_all [ofBlocks]

private theorem holeDenom_mul_ofBlocks {T N : Matrix (Fin 5) (Fin 5) ℂ} (h : IsLegHole T N) :
    holeDenom virtualLegs (ofBlocks (legBlock T)) *
        ofBlocks (fun p q ↦ holeLeg p * legBlock N p q * (holeLeg q)ᵀ) =
      holeNumer virtualLegs (ofBlocks (legBlock T)) := by
  rw [holeDenom_ofBlocks, holeNumer_ofBlocks, ofBlocks_mul]
  congr 1
  funext p q
  rw [← h.sum_legBlock p q, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  by_cases hp : p = 0
  · simp [hp]
  · simp [hp]

omit [Fintype V] in
private theorem vertexMatrix_eq_submatrix {T : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) {v : V}
    (hv : Function.Bijective (legIndex (Λ := Λ) dir v)) :
    vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
        (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v)ᵀ =
      (ofBlocks (legBlock T)).submatrix (legModeEquiv hv) (legModeEquiv hv) := by
  ext i j
  rw [vertexMatrix_leg_apply dir hT, submatrix_apply, legModeEquiv_apply, legModeEquiv_apply]
  rfl

omit [DecidableEq E] in
private theorem mem_virtualModesAt_iff {v : V} (hv : Function.Bijective (legIndex (Λ := Λ) dir v))
    (i : Fin 5 × Fin 2) :
    i ∈ virtualLegs ↔ (legModeEquiv hv).symm i ∈
      virtualModesAt (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v := by
  obtain ⟨j, rfl⟩ := (legModeEquiv hv).surjective i
  rw [Equiv.symm_apply_apply, legModeEquiv_apply, virtualModesAt, Finset.mem_filter,
    Finset.mem_filter]
  obtain ⟨⟨_, i⟩ | ⟨e, i⟩ | ⟨e, i⟩, hi⟩ := j
  · simp [label]
  · cases h : dir e <;> simp [label, h]
  · cases h : dir e <;> simp [label, h]

variable {even : V → Prop} [DecidablePred even] {hbip : ∀ e, even (Λ.dst e) ↔ ¬even (Λ.src e)}

private theorem dualHom_stagger_doublet (p : Prop) [Decidable p] :
    dualHom (stagger p doublet) = stagger (¬p) doublet := by
  have h : dualHom (dualHom doublet) = doublet := MonoidHom.ext fun g ↦ by
    rw [dualHom_apply, dualHom_apply, transpose_transpose, inv_inv]
  by_cases hp : p
  · rw [stagger_of_pos hp, stagger_of_neg (not_not.mpr hp)]
  · rw [stagger_of_neg hp, stagger_of_pos hp, h]

private theorem det_stagger_doublet (p : Prop) [Decidable p] (g : SU2) :
    (stagger p doublet g).det = 1 := by
  have h : ∀ g : SU2, (doublet g).det = 1 := fun g ↦ g.property.2
  by_cases hp : p
  · rw [stagger_of_pos hp, h]
  · rw [stagger_of_neg hp, dualHom_apply, det_transpose, h]

private theorem singletBond_mul_inv :
    ((singletBond 1 - (singletBond 1)ᵀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) *
        fromBlocks 0 (-ε) (-ε) 0 = 1 := by
  rw [singletBond_sub_transpose, one_smul, fromBlocks_multiply]
  simp [ε_mul_ε]

private theorem exists_legState_eq_gaussian {T : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T) :
    ∃ hA hB, legState dir hbip hT = gaussian (Dm := fun x : V ↦ stagger (even x) doublet)
      (Dout := fun e : E ↦ stagger (¬even (Λ.src e)) doublet)
      (Din := fun e : E ↦ stagger (even (Λ.dst e)) doublet)
      (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v))
      (fun _ ↦ singletBond 1) hA hB := by
  unfold legState staggeredState staggeredGaussian
  exact Exists.intro _ (Exists.intro _ (Eq.refl (gaussian _ _ _ _)))

/-- The matrix `i ε` on the virtual legs carries the state with particles and holes exchanged to the
state of the matrix `N` in the legs, with the original representations. -/
private theorem isSymmetry_gaussianHole
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {T N : Matrix (Fin 5) (Fin 5) ℂ}
    (hN : IsLegForm N) {hT hB}
    (hTd : ∀ v, IsUnit (holeDenom
      (virtualModesAt (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v)
      (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
        (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v)
          (legIndex dir v)) v)ᵀ)).det)
    (hTH : ∀ v, holeMatrix
      (virtualModesAt (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v)
      (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
        (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v)ᵀ) =
      (ofBlocks fun p q ↦ holeLeg p * legBlock N p q * (holeLeg q)ᵀ).submatrix
        (legModeEquiv (hleg v)) (legModeEquiv (hleg v))) :
    IsSymmetry (Lattice.Iso.refl Λ) (MonoidHom.id SU2)
      (gaussianHole (Dm := fun x : V ↦ stagger (even x) doublet)
        (Dout := fun e : E ↦ stagger (¬even (Λ.src e)) doublet)
        (Din := fun e : E ↦ stagger (even (Λ.dst e)) doublet)
        (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v))
        (fun _ ↦ singletBond 1) hT hB hTd) (legState dir hbip hN)
      (isoMatrix (Lattice.Iso.refl Λ) (legSiteMatrix Λ dir fun _ ↦ holeLeg)) (fun _ ↦ 1)
      fun _ ↦ 1 := by
  have hstar : ∀ p, (holeLeg p)ᴴ * holeLeg p = 1 := fun p ↦ by
    refine Eq.trans (congrArg (· * _) ?_) (holeLeg_mul_self p)
    unfold holeLeg
    split_ifs
    · exact conjTranspose_one
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ε]
  unfold legState staggeredState staggeredGaussian gaussianHole
  refine isSymmetry_gaussian_isoMatrix (K := legSiteMatrix Λ dir fun _ ↦ holeLeg)
    (Lattice.Iso.refl Λ) (fun _ ↦ hstar 0) (fun _ ↦ hstar _) (fun _ ↦ hstar _) _ _ _ _
    (fun v ↦ ?_) (fun e ↦ ?_) fun e k ↦ ?_
  · rw [half_smul_sub_transpose (holeMatrix_transpose (hTd v) (by simp)), hTH v]
    ext i j
    rw [legSiteMatrix_mul_mul_transpose_apply (fun _ ↦ holeLeg) (C := fun p q ↦
      holeLeg p * legBlock N p q * (holeLeg q)ᵀ) fun i j ↦ by
        rw [submatrix_apply, legModeEquiv_apply, legModeEquiv_apply]; rfl]
    have h3 : ∀ p q, holeLeg p * (holeLeg p * legBlock N p q * (holeLeg q)ᵀ) * (holeLeg q)ᵀ =
        legBlock N p q := fun p q ↦ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, holeLeg_mul_self, Matrix.one_mul,
        Matrix.mul_assoc, ← transpose_mul, holeLeg_mul_self, transpose_one, Matrix.mul_one]
    have h4 : ∀ i : VertexMode (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v,
        (isoVertexMode (Lattice.Iso.refl Λ) i).val = i.val := by
      rintro ⟨i | i | i, h⟩ <;> rfl
    rw [h3, submatrix_apply, vertexMatrix_leg_apply dir hN, h4, h4]
  · have h3 : ∀ b, outLabel b ≠ 0 ∧ inLabel b ≠ 0 := by decide
    have h4 : (singletBond 1 - (singletBond 1)ᵀ)⁻¹ = fromBlocks 0 (-ε) (-ε) 0 :=
      inv_eq_right_inv singletBond_mul_inv
    have h5 : (Complex.I • ε) * -ε * (Complex.I • ε)ᵀ = ε := by
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.I_mul_I, Matrix.mul_neg, ε_mul_ε, neg_neg, Matrix.one_mul, ε_transpose]
      simp
    rw [half_smul_sub_transpose (inv_sub_transpose_transpose _), h4]
    change fromBlocks (holeLeg (outLabel (dir e))) 0 0 (holeLeg (inLabel (dir e))) * _ *
      (fromBlocks (holeLeg (outLabel (dir e))) 0 0 (holeLeg (inLabel (dir e))))ᵀ =
        singletBond 1 - (singletBond 1)ᵀ
    rw [holeLeg, holeLeg, ite_eq_right (h3 _).1, ite_eq_right (h3 _).2, singletBond_sub_transpose,
      one_smul, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, transpose_zero, h5]
  · have h3 : ∀ b, outLabel b ≠ 0 := by decide
    change holeLeg (outLabel (dir e)) * dualHom (stagger (¬even (Λ.src e)) doublet) k =
      stagger (¬even (Λ.src e)) doublet k * holeLeg (outLabel (dir e))
    rw [holeLeg, ite_eq_right (h3 _), dualHom_stagger_doublet, Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg _ (ε_mul_stagger _ k)

private theorem isUnit_det_holeDenom_leg
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {T N : Matrix (Fin 5) (Fin 5) ℂ}
    (hT : IsLegForm T) (h : IsLegHole T N) (v : V) :
    IsUnit (holeDenom
      (virtualModesAt (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v)
      (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
        (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v)
          (legIndex dir v)) v)ᵀ)).det := by
  have hd := isUnit_det_holeDenom_of_mul (holeDenom_mul_ofBlocks h)
  rw [vertexMatrix_eq_submatrix hT (hleg v)]
  have h1 := holeDenom_submatrix (legModeEquiv (hleg v)).symm (mem_virtualModesAt_iff (hleg v))
    (ofBlocks (legBlock T))
  simp only [Equiv.symm_symm] at h1
  rw [h1, det_submatrix_equiv_self]
  exact hd

private theorem holeMatrix_leg
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {T N : Matrix (Fin 5) (Fin 5) ℂ}
    (hT : IsLegForm T) (h : IsLegHole T N) (v : V) :
    holeMatrix
      (virtualModesAt (fun _ : V ↦ Fin 2) (fun _ : E ↦ Fin 2) (fun _ ↦ Fin 2) Λ v)
      (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v -
        (vertexMatrix (fun v ↦ T.submatrix (legIndex (Λ := Λ) dir v) (legIndex dir v)) v)ᵀ) =
      (ofBlocks fun p q ↦ holeLeg p * legBlock N p q * (holeLeg q)ᵀ).submatrix
        (legModeEquiv (hleg v)) (legModeEquiv (hleg v)) := by
  have hW := holeDenom_mul_ofBlocks h
  rw [vertexMatrix_eq_submatrix hT (hleg v)]
  have h1 := holeMatrix_submatrix (legModeEquiv (hleg v)).symm (mem_virtualModesAt_iff (hleg v))
      (ofBlocks (legBlock T))
  simp only [Equiv.symm_symm] at h1
  rw [h1, ← eq_holeMatrix (isUnit_det_holeDenom_of_mul hW) hW]

/-- **The exchange of the virtual particles and holes for one matrix in the legs**: if every vertex
has one leg of each kind and the matrices `T` and `N` are related by
`LGT.FermionicPEPS.SU2.IsLegHole`, then their states in a background field are proportional, and the
constant does not depend on the field. Source: arXiv:1607.08115, lines 1103–1183, for the matrix of
the source and `t = 0`. -/
theorem exists_projectedState_legState_eq_smul
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {T N : Matrix (Fin 5) (Fin 5) ℂ}
    (hT : IsLegForm T) (hN : IsLegForm N) (h : IsLegHole T N) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : E → SU2, (legState dir hbip hT).projectedState g =
      c • (legState dir hbip hN).projectedState g := by
  have hBd : IsUnit (singletBond 1 - (singletBond 1)ᵀ).det := by
    have h1 := congrArg det singletBond_mul_inv
    rw [det_mul, det_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  obtain ⟨hA, hB, hS⟩ := exists_legState_eq_gaussian (dir := dir) (hbip := hbip) hT
  obtain ⟨c, hc, h1⟩ := exists_projectedState_eq_smul_gaussianHole hA hB
    (isUnit_det_holeDenom_leg hleg hT h) fun _ ↦ hBd
  refine ⟨c, hc, fun g ↦ ?_⟩
  have hsym := isSymmetry_gaussianHole (hbip := hbip) (hT := hA) (hB := hB) hleg hN
    (isUnit_det_holeDenom_leg hleg hT h) (holeMatrix_leg hleg hT h)
  have h2 := hsym.secondQ_projectedState_isoMatrix g
  have hK : (legSiteMatrix Λ dir fun _ ↦ holeLeg).1 = 1 := funext fun _ ↦ by
    change holeLeg 0 = 1
    exact ite_eq_left rfl
  rw [hK, physicalIsoMatrix_refl_one, secondQ_one, one_apply_eq_self] at h2
  have h3 := h1 g
  rw [Finset.prod_congr rfl fun e _ ↦ det_stagger_doublet (¬even (Λ.src e)) (g e)⁻¹,
    Finset.prod_const_one, mul_one, h2, ← hS] at h3
  exact h3

/-! ### The state of the source -/

/-- The sign `σ` in `1 + η² = σ √2 η` for a phase with `η⁴ = -1`. -/
theorem exists_sign_of_pow_four {η : ℂ} (hη : η ^ 4 = -1) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ 1 + η ^ 2 = σ * √2 * η := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h : (1 + η ^ 2 - √2 * η) * (1 + η ^ 2 + √2 * η) = 0 := by
    linear_combination hη - η ^ 2 * h2
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨1, Or.inl rfl, by linear_combination h⟩
  · exact ⟨-1, Or.inr rfl, by linear_combination h⟩

/-- **The exchange of the virtual particles and holes for the state of the source, with matter**: if
every vertex has one leg of each kind and `x² ≠ z²`, the parameters `(t, x, z)` and
`(i t / (x + σ z), x / (x² - z²), -z / (x² - z²))` give proportional states in every background
field, with a constant independent of the field. The sign `σ` depends on `η` only. For `t ≠ 0` this
is not in the source; the case `t = 0` is
`LGT.FermionicPEPS.SU2.exists_projectedState_eq_smul_zero`. -/
theorem exists_projectedState_sourceState_eq_smul
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {η σ : ℂ} (hη : η ^ 4 = -1)
    (hσ : σ = 1 ∨ σ = -1) (hησ : 1 + η ^ 2 = σ * √2 * η) (t : ℂ) {x z : ℂ} (hxz : x ^ 2 ≠ z ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : E → SU2, (sourceState dir hbip η t x z).projectedState g =
      c • (sourceState dir hbip η (Complex.I * (t / (x + σ * z))) (x / (x ^ 2 - z ^ 2))
        (-(z / (x ^ 2 - z ^ 2)))).projectedState g := by
  have hη0 : η ≠ 0 := by
    rintro rfl
    norm_num at hη
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hd : x ^ 2 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hxz
  have hs : x + σ * z ≠ 0 := fun h ↦ hd (by linear_combination (x - σ * z) * h + z ^ 2 * hσ2)
  have h := isLegHole_sourceMatrix (x := x) (z := z) (τ := t / (x + σ * z))
    (X := x / (x ^ 2 - z ^ 2)) (Z := z / (x ^ 2 - z ^ 2)) hη0 hσ2 hησ (by field_simp) (by ring)
  rw [div_mul_cancel₀ t hs] at h
  exact exists_projectedState_legState_eq_smul hleg _ _ h

/-- **`Hyptran`**: for the pure gauge theory, `t = 0`, the parameters `(x, z)` and
`(x / (x² - z²), z / (x² - z²))` give the same state up to a constant, if `x² ≠ z²` and every vertex
has one leg of each kind. Source: arXiv:1607.08115, `Hyptran`, lines 1179–1190. -/
theorem exists_projectedState_eq_smul_zero
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {η : ℂ} (hη : η ^ 4 = -1) {x z : ℂ}
    (hxz : x ^ 2 ≠ z ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : E → SU2, (sourceState dir hbip η 0 x z).projectedState g =
      c • (sourceState dir hbip η 0 (x / (x ^ 2 - z ^ 2)) (z / (x ^ 2 - z ^ 2))).projectedState
        g := by
  obtain ⟨σ, hσ, hησ⟩ := exists_sign_of_pow_four hη
  obtain ⟨c, hc, h⟩ := exists_projectedState_sourceState_eq_smul (hbip := hbip) hleg hη hσ hησ 0 hxz
  refine ⟨c, hc, fun g ↦ (h g).trans ?_⟩
  rw [zero_div, mul_zero, (projectedState_neg η _ _ g).2]

/-! ### The inversion over the hyperbolae -/

/-- **The inversion over the hyperbolae** `x² - z² = ±1`, `(x, z) ↦ (x', z')`. Source:
arXiv:1607.08115, `Hyptran`, lines 1184–1190. -/
def hyperbolicInversion (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (p.1 ^ 2 - p.2 ^ 2), p.2 / (p.1 ^ 2 - p.2 ^ 2))

/-- `x' ± z' = 1 / (x ∓ z)`: **the lines `|x ± z| = 1` are mapped among themselves.** Source:
arXiv:1607.08115, lines 1197–1201. -/
theorem hyperbolicInversion_add_sub {p : ℝ × ℝ} (h : p.1 ^ 2 ≠ p.2 ^ 2) :
    (hyperbolicInversion p).1 + (hyperbolicInversion p).2 = (p.1 - p.2)⁻¹ ∧
      (hyperbolicInversion p).1 - (hyperbolicInversion p).2 = (p.1 + p.2)⁻¹ := by
  have hd : (p.1 - p.2) * (p.1 + p.2) ≠ 0 := fun h' ↦ h (by linear_combination h')
  have h1 := left_ne_zero_of_mul hd
  have h2 := right_ne_zero_of_mul hd
  have h3 : p.1 ^ 2 - p.2 ^ 2 = (p.1 - p.2) * (p.1 + p.2) := by ring
  rw [hyperbolicInversion, h3]
  constructor <;> field_simp

/-- `x'² - z'² = 1 / (x² - z²)`: the region between the hyperbolae and the region outside them are
exchanged. Source: arXiv:1607.08115, lines 1190–1196. -/
theorem hyperbolicInversion_sq_sub_sq {p : ℝ × ℝ} (h : p.1 ^ 2 ≠ p.2 ^ 2) :
    (hyperbolicInversion p).1 ^ 2 - (hyperbolicInversion p).2 ^ 2 = (p.1 ^ 2 - p.2 ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := hyperbolicInversion_add_sub h
  rw [sq_sub_sq, h1, h2, sq_sub_sq, _root_.mul_inv_rev]

/-- The inversion over the hyperbolae is an involution. -/
theorem hyperbolicInversion_hyperbolicInversion {p : ℝ × ℝ} (h : p.1 ^ 2 ≠ p.2 ^ 2) :
    hyperbolicInversion (hyperbolicInversion p) = p := by
  have hd := sub_ne_zero.mpr h
  have h1 := hyperbolicInversion_sq_sub_sq h
  rw [hyperbolicInversion, h1]
  ext <;> simp only [hyperbolicInversion] <;> field_simp

/-- **The hyperbolae are the fixed points**, up to the signs of `x` and `z`. Source:
arXiv:1607.08115, line 1190. -/
theorem abs_hyperbolicInversion_eq_iff {p : ℝ × ℝ} (h : p.1 ^ 2 ≠ p.2 ^ 2) :
    |(hyperbolicInversion p).1| = |p.1| ∧ |(hyperbolicInversion p).2| = |p.2| ↔
      |p.1 ^ 2 - p.2 ^ 2| = 1 := by
  have hd := abs_ne_zero.mpr (sub_ne_zero.mpr h)
  rw [hyperbolicInversion, abs_div, abs_div, div_eq_iff hd, div_eq_iff hd]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have h3 : ∀ a : ℝ, |a| = |a| * |p.1 ^ 2 - p.2 ^ 2| → a = 0 := fun a ha ↦ by
      have h4 : |a| * (|p.1 ^ 2 - p.2 ^ 2| - 1) = 0 := by linear_combination -ha
      exact abs_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hne))
    exact h (by rw [h3 _ h1, h3 _ h2])
  · intro h1
    rw [h1, mul_one, mul_one]
    exact ⟨rfl, rfl⟩

/-- **The region between the hyperbolae in the first quadrant contains all states of the pure gauge
theory** with real parameters. Source: arXiv:1607.08115, lines 1190–1196. -/
theorem exists_mem_region (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {η : ℂ}
    (hη : η ^ 4 = -1) (x z : ℝ) :
    ∃ x' z' : ℝ, 0 ≤ x' ∧ 0 ≤ z' ∧ |x' ^ 2 - z' ^ 2| ≤ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ g : E → SU2,
      (sourceState dir hbip η 0 x z).projectedState g =
        c • (sourceState dir hbip η 0 x' z').projectedState g := by
  have habs : ∀ (a b : ℝ) (g : E → SU2), (sourceState dir hbip η 0 a b).projectedState g =
      (sourceState dir hbip η 0 (|a| : ℝ) (|b| : ℝ)).projectedState g := fun a b g ↦ by
    have hneg := fun x z ↦ projectedState_neg (dir := dir) (hbip := hbip) η x z g
    rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;> rw [ha, hb]
    · rw [Complex.ofReal_neg, (hneg _ _).2]
    · rw [Complex.ofReal_neg, (hneg _ _).1]
    · rw [Complex.ofReal_neg, Complex.ofReal_neg, (hneg _ _).1, (hneg _ _).2]
  by_cases h : |x ^ 2 - z ^ 2| ≤ 1
  · refine ⟨|x|, |z|, abs_nonneg _, abs_nonneg _, by rwa [sq_abs, sq_abs], 1, one_ne_zero,
      fun g ↦ ?_⟩
    rw [one_smul, habs]
  · have hxz : x ^ 2 ≠ z ^ 2 := fun h' ↦ h (by rw [h', sub_self, abs_zero]; exact zero_le_one)
    obtain ⟨c, hc, h1⟩ := exists_projectedState_eq_smul_zero (hbip := hbip) hleg hη (x := x)
      (z := z) (by exact_mod_cast hxz)
    have h2 := hyperbolicInversion_sq_sub_sq (p := (x, z)) hxz
    refine ⟨|(hyperbolicInversion (x, z)).1|, |(hyperbolicInversion (x, z)).2|, abs_nonneg _,
      abs_nonneg _, ?_, c, hc, fun g ↦ ?_⟩
    · rw [sq_abs, sq_abs, h2, abs_inv]
      exact inv_le_one_of_one_le₀ (not_le.mp h).le
    · rw [h1 g, ← habs, hyperbolicInversion]
      push_cast
      rfl

/-- **`(z, x = 0)` and `(1/z, x = 0)` describe the same state.** Source: arXiv:1607.08115, line
1599. -/
theorem exists_projectedState_eq_smul_inv
    (hleg : ∀ v, Function.Bijective (legIndex (Λ := Λ) dir v)) {η : ℂ} (hη : η ^ 4 = -1) {z : ℂ}
    (hz : z ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : E → SU2, (sourceState dir hbip η 0 0 z).projectedState g =
      c • (sourceState dir hbip η 0 0 z⁻¹).projectedState g := by
  obtain ⟨c, hc, h⟩ := exists_projectedState_eq_smul_zero (hbip := hbip) hleg hη (x := 0) (z := z)
    (by rw [zero_pow two_ne_zero]; exact (pow_ne_zero 2 hz).symm)
  refine ⟨c, hc, fun g ↦ (h g).trans ?_⟩
  rw [zero_div, show z / (0 ^ 2 - z ^ 2) = -z⁻¹ by field_simp; ring, (projectedState_neg η _ _ g).2]

/-! ### The torus -/

section Torus

open SquareTorus

variable {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]

omit [NeZero L] in
/-- Every vertex of the square torus has one leg of each kind. -/
theorem legIndex_squareTorus_bijective (v : ZMod L × ZMod L) :
    Function.Bijective (legIndex (Λ := squareTorus L) Prod.snd v) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨![.inl (.inl ()),
    .inl (.inr ⟨((v.1 - 1, v.2), false), Prod.ext (sub_add_cancel _ _) rfl⟩),
    .inl (.inr ⟨((v.1, v.2 - 1), true), Prod.ext rfl (sub_add_cancel _ _)⟩),
    .inr ⟨(v, false), rfl⟩, .inr ⟨(v, true), rfl⟩], ?_, ?_⟩
  · rintro ((_ | ⟨⟨a, _ | _⟩, rfl⟩) | ⟨⟨a, _ | _⟩, rfl⟩)
    · rfl
    · refine congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact add_sub_cancel_right a.1 1
    · refine congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl))
      exact add_sub_cancel_right a.2 1
    · rfl
    · rfl
  · intro p
    fin_cases p <;> rfl

/-- **`Hyptran` on the torus.** Source: arXiv:1607.08115, lines 1179–1190. -/
theorem exists_projectedState_torusState_eq_smul_zero
    {hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)} {η : ℂ}
    (hη : η ^ 4 = -1) {x z : ℂ} (hxz : x ^ 2 ≠ z ^ 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g : (ZMod L × ZMod L) × Bool → SU2,
      (torusState hbip η 0 x z).projectedState g =
        c • (torusState hbip η 0 (x / (x ^ 2 - z ^ 2)) (z / (x ^ 2 - z ^ 2))).projectedState g :=
  exists_projectedState_eq_smul_zero legIndex_squareTorus_bijective hη hxz

end Torus

end SU2

end FermionicPEPS

end LGT

end
