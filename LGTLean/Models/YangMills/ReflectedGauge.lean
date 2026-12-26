/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSitesSymmetry
import LGTLean.Models.YangMills.ReflectedTrace
import LGTLean.Net.ReflectionProjection

/-!
# The Gauss law of a lattice with a reflection

For a lattice with a reflection (`LGT.YangMills.LatticeReflection`) let the links be restricted to
an electric energy of at most `r`. A gauge transformation `g` on the left half acts on the left
half and on the first halves of the cut links (`LGT.YangMills.LatticeReflection.halfGauge`). For a
gauge group with **matrices of determinant one**, the gauge transformation with the values `g` on
the left and `h` on the right half is the operator `Γ(g) ⊗ Γ(h)‾` on the two halves
(`halfGauge_mul_gluing`). The determinant enters since the reflection exchanges particles and holes.

So the projection onto the gauge-invariant states is `P ⊗ P̄` with an even projection `P` of the
left half (`exists_gaugeProjection`).
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.FermionFock LGT.LocalCutoff
open scoped Kronecker

noncomputable section

namespace LGT

namespace YangMills

namespace LatticeReflection

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} (ev : κ → ℝ) (r : ℝ) [Fintype {k // ev k ≤ r}]

/-- **A gauge transformation below the cutoff**, for links from `src` to `dst`. -/
def gaugeBox {V E : Type*} [Fintype V] [Fintype E] (src dst : E → V) (g : V → G) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  (piKronecker fun v ↦ fockMatrix (secondQ (D (g v)))) ⊗ₖ
    piKronecker fun e ↦ boxMatrix b (ev · ≤ r) (leftHom D (g (src e)) * rightHom D (g (dst e)))

private theorem conjMatrix_piKronecker' {C S : Type*} [Fintype C] (A : C → Matrix S S ℂ) :
    conjMatrix (piKronecker A) = piKronecker fun v ↦ conjMatrix (A v) := by
  ext x y
  simp only [conjMatrix_apply, piKronecker_apply, star_prod]

private theorem conjMatrix_kronecker {X Y : Type*} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    conjMatrix (A ⊗ₖ B) = conjMatrix A ⊗ₖ conjMatrix B := by
  ext x y
  simp only [conjMatrix_apply, kroneckerMap_apply, star_mul']

variable {b ev r}

omit [DecidableEq κ] [Fintype {k // ev k ≤ r}] in
/-- The gauge transformations of the library's Hamiltonian below the cutoff. -/
theorem siteBox_gauge {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Λ : Lattice V E} {o : κ} (g : V → G) :
    MatterSites.siteBox o ev r
      (((MatterSites.siteSystem b (basis n) Λ fun _ ↦ matter D).gauge g).val) =
        gaugeBox b ev r Λ.src Λ.dst g := by
  refine MatterSites.siteBox_of_isSiteProduct (L := fun e ↦
    leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (M := fun v ↦ secondQ (D (g v))) ?_
  have h := MatterSites.isSiteProduct_gauge (b := b) (bm := basis n) (Λ := Λ)
    (matter := fun _ ↦ matter D) g
  convert h using 1
  funext s
  rcases s with e | v <;> rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- The electric energy commutes with the gauge transformations of a link. -/
theorem commute_casimir_leftHom_mul_rightHom (hT : IsColourBasis T) (g h : G) :
    Commute (casimir T) (leftHom D g * rightHom D h) :=
  (commute_casimir_leftHom hT g).mul_right (commute_casimir_rightHom T h)

omit [DecidableEq κ] in
theorem gaugeBox_mul {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (hT : IsColourBasis T) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (src dst : E → V)
    (g h : V → G) : gaugeBox b ev r src dst (g * h) =
      gaugeBox b ev r src dst g * gaugeBox b ev r src dst h := by
  rw [gaugeBox, gaugeBox, gaugeBox, ← mul_kronecker_mul, piKronecker_mul, piKronecker_mul]
  congr 1
  · refine congrArg _ (funext fun v ↦ ?_)
    rw [← map_mul, ← secondQ_mul, Pi.mul_apply, map_mul]
  · refine congrArg _ (funext fun e ↦ ?_)
    rw [← boxMatrix_mul_of_commute_left hev (commute_casimir_leftHom_mul_rightHom hT _ _)]
    congr 1
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (leftHom D (h _)), ← mul_assoc (rightHom D (g _)),
      (commute_leftHom_rightHom (h (src e)) (g (dst e))).eq]

/-! ### The left half -/

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)
  [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype V] [Fintype C]
  [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]

variable (b ev r) in
/-- **A gauge transformation of the left half**, with the first halves of the cut links. -/
def halfGauge (g : V → G) :
    Matrix (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r}))
      (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r})) ℂ :=
  gaugeBox b ev r R.src R.dst g ⊗ₖ
    piKronecker fun c ↦ boxMatrix b (ev · ≤ r) (leftHom D (g (R.foot c)))

/-- The gauge transformation with the values `g` on the left and `h` on the right half. -/
def joinGauge (g h : V → G) (v : VT) : G := Sum.elim g h (R.vert.symm v)

variable (hT : IsColourBasis T) (hTh : ∀ a, (T a).val.IsHermitian)
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)

include hT hev

omit [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [DecidableEq κ] in
theorem halfGauge_mul (g h : V → G) :
    R.halfGauge b ev r (g * h) = R.halfGauge b ev r g * R.halfGauge b ev r h := by
  rw [halfGauge, halfGauge, halfGauge, ← mul_kronecker_mul, gaugeBox_mul hT hev, piKronecker_mul]
  congr 1
  refine congrArg _ (funext fun c ↦ ?_)
  rw [← boxMatrix_mul_of_commute_left hev (commute_casimir_leftHom hT _), Pi.mul_apply, map_mul]

include hTh

/-- **The mirror image of a gauge transformation of the left half.** -/
theorem isReflected_gaugeBox (hdet : ∀ g, (D g).det = 1) {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ}
    (src dst : E → V) (g : V → G) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (gaugeBox b ev r src dst g)
      (gaugeBox b ev r (fun e ↦ if σ e then dst e else src e)
        (fun e ↦ if σ e then src e else dst e) g) := by
  have h1 : IsReflected (mirrorHalf b hU ev r rk σ) (gaugeBox b ev r src dst g)
      (gaugeBox b ev r (fun e ↦ if σ e then dst e else src e)
        (fun e ↦ if σ e then src e else dst e) g) := by
    rw [IsReflected, gaugeBox, conjMatrix_kronecker, conjMatrix_piKronecker',
      conjMatrix_piKronecker', mirrorHalf, mirrorVertices, gaugeBox, ← mul_kronecker_mul,
      ← mul_kronecker_mul, piKronecker_mul, piKronecker_mul, piKronecker_mul, piKronecker_mul]
    congr 1
    · refine congrArg _ (funext fun v ↦ ?_)
      rw [conjMatrix_fockMatrix, conjEnd_secondQ, ← map_mul, ← map_mul,
        mirrorVertex_mul_secondQ _ (hU _) (hdet _)]
    · refine congrArg _ (funext fun e ↦ ?_)
      refine isReflected_boxMatrix hT hTh hev ?_
      cases σ e
      · exact (isMirror_leftHom _).mul (isMirror_rightHom _)
      · have h2 := (isMirror_rightHom_inversion (hU := hU) (g (src e))).mul
          (isMirror_leftHom_inversion (g (dst e)))
        rwa [← (commute_leftHom_rightHom (g (dst e)) (g (src e))).eq] at h2
  refine h1.mul_right_of_eq ?_
  rw [gaugeBox, vertexPart, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, phaseMatrix, piKronecker_mul, piKronecker_mul]
  congr 1
  exact congrArg _ (funext fun v ↦ fockMatrix_secondQ_mul_cardPhase _ _)

omit [DecidableEq κ] in
/-- **The gauge transformations of the cut links.** -/
theorem kronecker_mul_cutSplit (dir : C → Bool) (g h : C → G) :
    ((piKronecker fun c ↦ boxMatrix b (ev · ≤ r) (leftHom D (g c))) ⊗ₖ
        conjMatrix (piKronecker fun c ↦ boxMatrix b (ev · ≤ r) (leftHom D (h c)))) *
          cutSplit b hU ev r dir =
      cutSplit b hU ev r dir * piKronecker fun c ↦
        boxMatrix b (ev · ≤ r) (leftEnd D (dir c) (g c) * rightEnd D (dir c) (h c)) := by
  classical
  have h1 : ∀ c, IsSplitBy (cutMatrixDir b hU ev r (dir c))
      (fun x y ↦ boxMatrix b (ev · ≤ r) (leftEnd D (dir c) x * rightEnd D (dir c) y))
      fun x (_ : Unit) ↦ boxMatrix b (ev · ≤ r) (leftHom D x) := fun c x y ↦ by
    have h2 : boxMatrix b (ev · ≤ r) (leftHom D x) ⊗ₖ
        conjMatrix (boxMatrix b (ev · ≤ r) (leftHom D y)) =
        (boxMatrix b (ev · ≤ r) (leftHom D x) ⊗ₖ 1) *
          (1 ⊗ₖ conjMatrix (boxMatrix b (ev · ≤ r) (leftHom D y))) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have h3 : Commute (casimir T) (leftEnd D (dir c) x) := by
      rw [leftEnd]
      split_ifs
      exacts [commute_casimir_rightHom T x, commute_casimir_leftHom hT x]
    rw [Fintype.sum_unique, h2, Matrix.mul_assoc, rightEnd_cutMatrixDir hT hTh hev,
      ← Matrix.mul_assoc, leftEnd_cutMatrixDir hT hTh hev, Matrix.mul_assoc]
    exact congrArg _ (boxMatrix_mul_of_commute_left hev h3 _).symm
  have h2 := IsSplitBy.pi h1 g h
  rw [Fintype.sum_unique] at h2
  exact h2

/-- **A gauge transformation of the lattice in the two halves.** -/
theorem halfGauge_mul_gluing (hdet : ∀ g, (D g).det = 1) {rk : V → ℕ} {ζ : V → ℂ} (g h : V → G) :
    (R.halfGauge b ev r g ⊗ₖ conjMatrix (R.halfGauge b ev r h)) *
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) =
      gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) *
        R.halves (gaugeBox b ev r Λ.src Λ.dst (R.joinGauge g h)) := by
  have h1 : R.halves (gaugeBox b ev r Λ.src Λ.dst (R.joinGauge g h)) =
      gaugeBox b ev r R.src R.dst g ⊗ₖ ((piKronecker fun c ↦ boxMatrix b (ev · ≤ r)
        (leftEnd D (R.dir c) (g (R.foot c)) * rightEnd D (R.dir c) (h (R.foot c)))) ⊗ₖ
          gaugeBox b ev r (fun e ↦ if R.flip e then R.dst e else R.src e)
            (fun e ↦ if R.flip e then R.src e else R.dst e) h) := by
    rw [gaugeBox, halves_kronecker]
    simp only [joinGauge, Equiv.symm_apply_apply, R.src_left, R.dst_left, R.src_right, R.dst_right,
      R.src_cut, R.dst_cut, Sum.elim_inl, Sum.elim_inr, gaugeBox]
    congr 2
    refine congrArg _ (funext fun c ↦ ?_)
    cases R.dir c
    · simp [leftEnd, rightEnd]
    · simp only [ite_true, Sum.elim_inl, Sum.elim_inr, leftEnd, rightEnd]
      rw [(commute_leftHom_rightHom _ _).eq]
  have h2 := kronecker_mul_cutSplit (hU := hU) (r := r) hT hTh hev R.dir (fun c ↦ g (R.foot c))
    fun c ↦ h (R.foot c)
  have h3 := LGT.sum_mul_gluing (κ := Unit) (A := gaugeBox b ev r R.src R.dst g)
    (a := fun _ ↦ piKronecker fun c ↦ boxMatrix b (ev · ≤ r) (leftHom D (g (R.foot c))))
    (b := fun _ ↦ piKronecker fun c ↦ boxMatrix b (ev · ≤ r) (leftHom D (h (R.foot c))))
    (by rw [Fintype.sum_unique]; exact h2)
    (isReflected_gaugeBox (hU := hU) (rk := rk) (σ := R.flip) (ζ := ζ) hT hTh hev hdet R.src
      R.dst h)
  rw [Fintype.sum_unique] at h3
  rw [h1]
  exact h3

/-! ### The projection onto the gauge-invariant states -/

omit [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [DecidableEq ι] hT hTh hev
  [Fintype {k // ev k ≤ r}] [DecidableEq V] [DecidableEq C] [DecidableEq E] in
theorem halfGauge_one : R.halfGauge b ev r (1 : V → G) = 1 := by
  rw [halfGauge, gaugeBox]
  simp only [Pi.one_apply, map_one, secondQ_one, mul_one, boxMatrix_one, piKronecker_one,
    one_kronecker_one]

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')

omit [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [DecidableEq ι] hT hTh hev
  [DecidableEq κ] [Fintype {k // ev k ≤ r}] [DecidableEq V] [DecidableEq C] [DecidableEq E] in
include hD hb in
theorem halfGauge_conjTranspose (g : V → G) :
    (R.halfGauge b ev r g)ᴴ = R.halfGauge b ev r g⁻¹ := by
  have h1 : ∀ x : G, (fockMatrix (secondQ (D x)))ᴴ = fockMatrix (secondQ (D x⁻¹)) := fun x ↦ by
    ext s t
    rw [conjTranspose_apply, fockMatrix_apply, fockMatrix_apply, ← basisInner_basis_right,
      ← basisInner_basis_left, ← fockInner_eq_basisInner, fockInner_secondQ_left,
      ← star_eq_conjTranspose, ← D.map_inv_eq_star (hU x)]
  have h2 : ∀ x y : G, (boxMatrix b (ev · ≤ r) (leftHom D x * rightHom D y))ᴴ =
      boxMatrix b (ev · ≤ r) (leftHom D x⁻¹ * rightHom D y⁻¹) := fun x y ↦ by
    ext k l
    rw [conjTranspose_apply, boxMatrix_apply, boxMatrix_apply, ← basisInner_basis_right,
      ← basisInner_basis_left, ← hb, ← hb, mul_apply_eq_comp, mul_apply_eq_comp,
      ← haarInner_leftHom μ hD hU x (b k), ← haarInner_rightHom μ hD hU y (leftHom D x (b k))]
    congr 1
    · rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (commute_leftHom_rightHom x y).eq]
    · rw [← mul_apply_eq_comp (leftHom D x), ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h3 : ∀ x : G, (boxMatrix b (ev · ≤ r) (leftHom D x))ᴴ =
      boxMatrix b (ev · ≤ r) (leftHom D x⁻¹) := fun x ↦ by
    simpa using h2 x 1
  rw [halfGauge, halfGauge, gaugeBox, gaugeBox, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_piKronecker, conjTranspose_piKronecker, conjTranspose_piKronecker]
  simp only [h1, h2, h3, Pi.inv_apply]

set_option synthInstance.maxSize 1024 in
include hD hb in
/-- **The projection onto the gauge-invariant states** below the cutoff is `P_L ⊗ P̄_L` with an even
projection `P_L` of the left half. It is a combination of gauge transformations. -/
theorem exists_gaugeProjection (hdet : ∀ g, (D g).det = 1) {rk : V → ℕ} {ζ : V → ℂ}
    (hζ : ∀ v, star (ζ v) * ζ v = 1) :
    ∃ (PL : Matrix (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r}))
        (((V → Finset n) × (E → {k // ev k ≤ r})) × (C → {k // ev k ≤ r})) ℂ)
      (P : Matrix ((VT → Finset n) × (ET → {k // ev k ≤ r}))
        ((VT → Finset n) × (ET → {k // ev k ≤ r})) ℂ),
      Commute ((parityMatrix n V ⊗ₖ 1) ⊗ₖ 1) PL ∧
      (PL ⊗ₖ conjMatrix PL) *
          gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) =
        gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) *
          R.halves P ∧
      Pᴴ = P ∧ P * P = P ∧ (∀ g, gaugeBox b ev r Λ.src Λ.dst g * P = P) ∧
      (∀ N, (∀ g, Commute (gaugeBox b ev r Λ.src Λ.dst g) N) → Commute P N) ∧
      ∀ x, (∀ g, gaugeBox b ev r Λ.src Λ.dst g *ᵥ x = x) → P *ᵥ x = x := by
  have hw : (cutSplit b hU ev r R.dir)ᴴ * cutSplit b hU ev r R.dir = 1 :=
    piSplit_conjTranspose_mul_self fun c ↦ cutMatrixDir_conjTranspose_mul_self hT hTh hev hb _
  have hM := mirrorHalfPhase_conjTranspose_mul_self (hU := hU) (r := r) (rk := rk) (σ := R.flip)
    hT hTh hev hb hζ
  obtain ⟨PL, P, h1, h2, h3, h4, h5, h6, h7⟩ := exists_reflected_projection
    (Γ := R.halfGauge b ev r) R.halfGauge_one (R.halfGauge_mul hT hev)
    (R.halfGauge_conjTranspose hb) (gluing_conjTranspose_mul_self hw hM)
    (Δ := fun g h ↦ R.halves (gaugeBox b ev r Λ.src Λ.dst (R.joinGauge g h)))
    (R.halfGauge_mul_gluing hT hTh hev hdet) (F := (parityMatrix n V ⊗ₖ 1) ⊗ₖ 1) fun g ↦ by
      rw [halfGauge, gaugeBox, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, parityMatrix, piKronecker_mul, piKronecker_mul]
      congr 3
      funext v
      rw [← map_mul, ← map_mul, (commute_parity_secondQ _).eq]
  have hsymm : ∀ A, R.halves (F := Finset n) (S := {k // ev k ≤ r}) (R.halves.symm A) = A :=
    R.halves.apply_symm_apply
  have hjoin : ∀ g : VT → G,
      R.joinGauge (fun v ↦ g (R.vert (.inl v))) (fun v ↦ g (R.vert (.inr v))) = g :=
    fun g ↦ by
      funext v
      obtain ⟨v | v, rfl⟩ := R.vert.surjective v <;> simp [joinGauge]
  refine ⟨PL, R.halves.symm P, h1, ?_, ?_, ?_, fun g ↦ ?_, fun N hN ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hsymm]
    exact h2
  · have h8 : (R.halves.symm P)ᴴ = R.halves.symm Pᴴ := rfl
    rw [h8, h3]
  · rw [← map_mul, h4]
  · refine R.halves.injective ?_
    have h8 := h5 (fun v ↦ g (R.vert (.inl v))) fun v ↦ g (R.vert (.inr v))
    simp only [hjoin] at h8
    rw [map_mul, hsymm, h8]
  · have h8 := h6 (R.halves N) fun g h ↦ (hN (R.joinGauge g h)).map R.halves
    have h9 := h8.map R.halves.symm
    rwa [R.halves.symm_apply_apply] at h9
  · have h8 : ∀ (A : Matrix _ _ ℂ), (R.halves A *ᵥ fun y ↦ x ((R.halvesConfig _ _).symm y)) =
        fun y ↦ (A *ᵥ x) ((R.halvesConfig _ _).symm y) := fun A ↦ funext fun y ↦ by
      simp only [Matrix.mulVec, dotProduct, halves_apply]
      exact Equiv.sum_comp (R.halvesConfig _ _).symm fun z ↦
        A ((R.halvesConfig _ _).symm y) z * x z
    have h9 := h7 (fun y ↦ x ((R.halvesConfig _ _).symm y)) fun g h ↦ by rw [h8, hx]
    rw [← hsymm P, h8] at h9
    funext z
    have h10 := congrFun h9 (R.halvesConfig _ _ z)
    simpa using h10

end LatticeReflection

end YangMills

end LGT

end
