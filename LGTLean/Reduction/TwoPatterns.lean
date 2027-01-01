/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyStep

/-!
# Two patterns that are exchanged by a symmetry

Let `h_b ≥ 0` be energies of the configurations of finitely many sites that vanish on two
configurations `p₀`, `p₁`, and let `C` be a unitary operator that preserves every `h_b` and maps
the state at `p₀` to a multiple of the state at `p₁`, such as the exchange of particles and holes
for the two vacua of massless staggered quarks. Consider the even operators on a set `X` of sites,
for fermions or for spins, that commute with `C`, and possibly with other symmetries such as gauge
transformations, and that do not change the energies `h_b` that are not inside `X`, for the sets
`X` of a class `𝒮` (`LGT.PatternGap.symmetricSpace`). These spaces satisfy the hypotheses of the
theorem on the gap above several patterns (`LGT.PatternGap.exists_gap`), if

* every configuration without energy in a set `X ∈ 𝒮` with fewer than `n₀` sites is `p₀` or `p₁` on
  `X`, and
* the configuration that is `p₁` on such an `X` and `p₀` elsewhere has energy

(`LGT.PatternGap.isPatternSpace_symmetricSpace`).

*Proof.* A matrix element between `p₀` and `p₁` on `X` does not depend on the configuration outside
`X`, up to a sign. If the latter is `p₀`, the element changes an energy that is not inside `X`, so
it vanishes. The diagonal elements at `p₀` and `p₁` agree because of `C`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B B' : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {h : B → (𝔼 → κ) → ℝ}
  {h' : B' → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {I' : B' → Finset 𝔼}
  {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]
  {𝒮 : Set (Finset 𝔼)} {𝒲 : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {n₀ : ℕ} {p₀ p₁ : 𝔼 → κ}
  {X Y : Finset 𝔼} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-! ### Matrix elements of the even operators of a region -/

/-- The matrix elements between two configurations that agree outside `X` vanish or not, whatever
the configuration outside `X` is. -/
theorem apply_eq_zero_congr (hA : A ∈ fermionRegion p r X) {x y x' y' : 𝔼 → κ}
    (hx : ∀ e ∈ X, x e = x' e) (hy : ∀ e ∈ X, y e = y' e) (hxy : ∀ e ∉ X, x e = y e)
    (hxy' : ∀ e ∉ X, x' e = y' e) (h0 : A (ketL2 y') x' = 0) : A (ketL2 y) x = 0 := by
  have h1 := (mem_fermionRegion_iff.1 hA).1.2 x y x' y' hx hy hxy hxy'
  rw [h0, mul_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left fun h2 ↦ by
    simpa [h2] using norm_paritySign (cutExponent p r X x + cutExponent p r X y)

/-- The diagonal matrix elements do not depend on the configuration outside `X`. -/
theorem apply_self_congr (hA : A ∈ fermionRegion p r X) {x x' : 𝔼 → κ}
    (hx : ∀ e ∈ X, x e = x' e) : A (ketL2 x) x = A (ketL2 x') x' := by
  have h1 := (mem_fermionRegion_iff.1 hA).1.2 x x x' x' hx hx (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have h2 (a : ZMod 2) : paritySign (a + a) = 1 := by rw [CharTwo.add_self_eq_zero, paritySign_zero]
  rwa [h2, h2, one_mul, one_mul] at h1

/-- The even operators of a region form a closed space. -/
theorem isClosed_fermionRegion :
    IsClosed (fermionRegion p r X : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) := by
  have hc (x y : 𝔼 → κ) : Continuous fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x := by
    simp only [← inner_ketL2 x]
    fun_prop
  have h1 : (fermionRegion p r X : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) =
      {A | ((∀ x y : 𝔼 → κ, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) ∧
        ∀ x y x' y' : 𝔼 → κ, (∀ e ∈ X, x e = x' e) → (∀ e ∈ X, y e = y' e) →
          (∀ e ∉ X, x e = y e) → (∀ e ∉ X, x' e = y' e) →
          paritySign (cutExponent p r X x + cutExponent p r X y) * A (ketL2 y) x =
            paritySign (cutExponent p r X x' + cutExponent p r X y') * A (ketL2 y') x') ∧
        ∀ x y, parity (X := fun _ : 𝔼 ↦ κ) p x ≠ parity (X := fun _ : 𝔼 ↦ κ) p y →
          A (ketL2 y) x = 0} := by
    ext A
    rw [SetLike.mem_coe, mem_fermionRegion_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
    exact ⟨fun h2 h3 ↦ by_contra fun h4 ↦ h3 (h2 h4), fun h2 h3 ↦ by_contra fun h4 ↦ h3 (h2 h4)⟩
  rw [h1]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_eq (hc x y) continuous_const).inter (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun x' ↦ isClosed_iInter fun y' ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_const.mul (hc x y)) (continuous_const.mul (hc x' y')))).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_eq (hc x y) continuous_const)

/-! ### The spaces -/

open Classical in
variable (h I p r 𝒮 𝒲) in
/-- **The local operators with symmetries**: for `X` in the class `𝒮` the even operators on `X` that
commute with every operator in `𝒲`, such as the exchange of the patterns and the gauge
transformations, and do not change the energies `h_b` that are not inside `X`, and zero for the
other sets. -/
def symmetricSpace (X : Finset 𝔼) : Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  if X ∈ 𝒮 then
    { carrier := {A | A ∈ fermionRegion p r X ∧ IsAdmissible h I X A ∧ ∀ U ∈ 𝒲, Commute U A}
      zero_mem' := ⟨zero_mem _, fun _ _ _ _ hxy ↦ (hxy rfl).elim, fun _ _ ↦ Commute.zero_right _⟩
      add_mem' := fun hA hA' ↦ ⟨add_mem hA.1 hA'.1, hA.2.1.add hA'.2.1,
        fun U hU ↦ (hA.2.2 U hU).add_right (hA'.2.2 U hU)⟩
      smul_mem' := fun c _ hA ↦
        ⟨Subalgebra.smul_mem _ hA.1 c, hA.2.1.smul c, fun U hU ↦ (hA.2.2 U hU).smul_right c⟩ }
  else ⊥

theorem mem_symmetricSpace (hX : X ∈ 𝒮) : A ∈ symmetricSpace h I p r 𝒮 𝒲 X ↔
    A ∈ fermionRegion p r X ∧ IsAdmissible h I X A ∧ ∀ U ∈ 𝒲, Commute U A := by
  rw [symmetricSpace, ite_eq_left hX]
  rfl

theorem eq_zero_of_mem_symmetricSpace (hX : X ∉ 𝒮) (hA : A ∈ symmetricSpace h I p r 𝒮 𝒲 X) :
    A = 0 := by
  rwa [symmetricSpace, ite_eq_right hX, Submodule.mem_bot] at hA

/-- **A function of the sites in `X` that the symmetries preserve** is in the space of `X`. -/
theorem diagonal_mem_symmetricSpace (hX : X ∈ 𝒮) {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {g : (𝔼 → κ) → ℂ} (hD : ∀ ψ x, D ψ x = g x * ψ x)
    (hg : ∀ x y, (∀ e ∈ X, x e = y e) → g x = g y)
    (hC : ∀ U ∈ 𝒲, ∀ x y, U (ketL2 y) x ≠ 0 → g x = g y) :
    D ∈ symmetricSpace h I p r 𝒮 𝒲 X := by
  classical
  have hel (x y : 𝔼 → κ) : D (ketL2 y) x = if x = y then g x else 0 := by
    rw [hD, ketL2_apply]
    split_ifs <;> simp
  have hne {x y : 𝔼 → κ} (hxy : D (ketL2 y) x ≠ 0) : x = y := by
    by_contra h0
    exact hxy ((hel x y).trans (ite_eq_right h0))
  refine (mem_symmetricSpace hX).2 ⟨mem_fermionRegion_iff.2 ⟨⟨fun x y ⟨e, _, he⟩ ↦ ?_,
    fun x y x' y' hx hy hxy hxy' ↦ ?_⟩, fun x y hxy ↦ by rw [hne hxy]⟩,
      fun b _ x y hxy ↦ by rw [hne hxy], fun U hU ↦ ?_⟩
  · rw [hel, ite_eq_right fun h0 ↦ he (congrFun h0 e)]
  · have h1 : x = y ↔ x' = y' := by
      constructor <;> intro h0 <;> funext e <;> by_cases he : e ∈ X
      · rw [← hx e he, h0, hy e he]
      · exact hxy' e he
      · rw [hx e he, h0, hy e he]
      · exact hxy e he
    rw [hel, hel]
    by_cases h0 : x = y
    · obtain rfl := h1.1 h0
      subst h0
      have h2 (a : ZMod 2) : paritySign (a + a) = 1 := by
          rw [CharTwo.add_self_eq_zero, paritySign_zero]
      rw [ite_eq_left rfl, ite_eq_left rfl, h2, h2, hg x x' hx]
    · rw [ite_eq_right h0, ite_eq_right fun h2 ↦ h0 (h1.2 h2), mul_zero, mul_zero]
  · refine ext_ketL2_apply fun x y ↦ ?_
    have h1 : D (ketL2 y) = g y • ketL2 y := lp.ext (funext fun z ↦ by
      change D (ketL2 y) z = g y * ketL2 y z
      rw [hel, ketL2_apply]
      split_ifs with hz
      · rw [hz, mul_one]
      · rw [mul_zero])
    change U (D (ketL2 y)) x = D (U (ketL2 y)) x
    rw [h1, map_smul, hD]
    change g y * U (ketL2 y) x = _
    by_cases h0 : U (ketL2 y) x = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hC U hU x y h0]

/-- **The spaces are local**: closed under adjoints and under products of sets that meet. The
energies `h'` may be other ones than those of the definition, if an operator that changes the sites
of a set `X ∈ 𝒮` only cannot change an energy `h'_b` that is not inside `X`. -/
theorem isLocalSpace_symmetricSpace (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hU : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮)
    (hC : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hh' : ∀ X ∈ 𝒮, ∀ A ∈ symmetricSpace h I p r 𝒮 𝒲 X, IsAdmissible h' I' X A) :
    IsLocalSpace h' I' (symmetricSpace h I p r 𝒮 𝒲) where
  isClosed X := by
    by_cases hX : X ∈ 𝒮
    · have hc (x y : 𝔼 → κ) :
          Continuous fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 y) x := by
        simp only [← inner_ketL2 x]
        fun_prop
      have h1 : (symmetricSpace h I p r 𝒮 𝒲 X : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) =
          (fermionRegion p r X : Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) ∩
            ({A | ∀ b, ¬I b ⊆ X → ∀ x y, h b x ≠ h b y → A (ketL2 y) x = 0} ∩
              {A | ∀ U ∈ 𝒲, U * A = A * U}) := by
        ext A
        rw [SetLike.mem_coe, mem_symmetricSpace hX]
        refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
        refine forall₂_congr fun b _ ↦ forall₂_congr fun x y ↦ ?_
        exact ⟨fun h2 h3 ↦ by_contra fun h4 ↦ h3 (h2 h4),
          fun h2 h3 ↦ by_contra fun h4 ↦ h3 (h2 h4)⟩
      rw [h1]
      refine isClosed_fermionRegion.inter (IsClosed.inter ?_ ?_)
      all_goals simp only [Set.ofPred_forall]
      swap
      · exact isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop)
          (by fun_prop)
      exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
        isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_eq (hc x y) continuous_const
    · rw [symmetricSpace, ite_eq_right hX]
      exact isClosed_singleton
  admissible X A hA := by
    by_cases hX : X ∈ 𝒮
    · exact hh' X hX A hA
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact fun _ _ _ _ hxy ↦ (hxy rfl).elim
  star_mem X A hA := by
    by_cases hX : X ∈ 𝒮
    · obtain ⟨h1, h2, h3⟩ := (mem_symmetricSpace hX).1 hA
      refine (mem_symmetricSpace hX).2 ⟨star_mem_fermionRegion h1, h2.star, fun C hCW ↦ ?_⟩
      have h4 : star A * star C = star C * star A := by
        rw [← star_mul, ← star_mul, (h3 C hCW).eq]
      obtain ⟨h5, h6⟩ := Unitary.mem_iff.1 (hC C hCW)
      calc C * star A = C * star A * (star C * C) := by rw [h5, mul_one]
        _ = C * (star A * star C) * C := by simp only [mul_assoc]
        _ = C * star C * star A * C := by rw [h4]; simp only [mul_assoc]
        _ = star A * C := by rw [h6, one_mul]
    · rw [eq_zero_of_mem_symmetricSpace hX hA, star_zero]
      exact zero_mem _
  mul_mem X Y hXY A hA A' hA' := by
    by_cases hX : X ∈ 𝒮
    · by_cases hY : Y ∈ 𝒮
      · obtain ⟨h1, h2, h3⟩ := (mem_symmetricSpace hX).1 hA
        obtain ⟨h1', h2', h3'⟩ := (mem_symmetricSpace hY).1 hA'
        exact (mem_symmetricSpace (hU X hX Y hY hXY)).2
          ⟨mul_mem ((fermionNet hr).mono Finset.subset_union_left h1)
            ((fermionNet hr).mono Finset.subset_union_right h1'), h2.mul h2',
            fun U hU ↦ (h3 U hU).mul_right (h3' U hU)⟩
      · rw [eq_zero_of_mem_symmetricSpace hY hA', mul_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_symmetricSpace hX hA, zero_mul]
      exact zero_mem _
  commute X Y hXY A hA A' hA' := by
    by_cases hX : X ∈ 𝒮
    · by_cases hY : Y ∈ 𝒮
      · exact (fermionNet hr).commute_of_disjoint
          (Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hXY))
          ((mem_symmetricSpace hX).1 hA).1 ((mem_symmetricSpace hY).1 hA').1
      · rw [eq_zero_of_mem_symmetricSpace hY hA']
        exact Commute.zero_right _
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact Commute.zero_left _

/-- **Two patterns that are exchanged by a symmetry**: the hypotheses of the module docstring. -/
structure IsTwoPattern (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (𝒮 : Set (Finset 𝔼))
    (C : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (p₀ p₁ : 𝔼 → κ) (n₀ : ℕ) : Prop where
  /-- The first pattern has no energy. -/
  energy_zero : ∀ b, h b p₀ = 0
  /-- The second pattern has no energy. -/
  energy_one : ∀ b, h b p₁ = 0
  /-- A configuration without energy in a small set of the class is one of the patterns there. -/
  eq_or_eq : ∀ X ∈ 𝒮, X.card < n₀ → ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₀ e) ∨ ∀ e ∈ X, x e = p₁ e
  /-- The second pattern on a small set of the class, inside the first, has energy. -/
  separates : ∀ X ∈ 𝒮, X.card < n₀ → ∃ b, h b (X.piecewise p₁ p₀) ≠ 0
  /-- The symmetry exchanges the patterns. -/
  map : ∃ z : ℂ, ‖z‖ = 1 ∧ C (ketL2 p₀) = z • ketL2 p₁

omit [Fintype 𝔼] in
/-- The diagonal matrix elements at the two patterns agree. -/
theorem IsTwoPattern.apply_eq (hp : IsTwoPattern h I 𝒮 C p₀ p₁ n₀)
    (hC : C ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (hA : Commute C A) :
    A (ketL2 p₁) p₁ = A (ketL2 p₀) p₀ := by
  obtain ⟨z, hz, h1⟩ := hp.map
  have h2 : ⟪C (ketL2 p₀), A (C (ketL2 p₀))⟫_ℂ = A (ketL2 p₀) p₀ := by
    have h3 : A (C (ketL2 p₀)) = C (A (ketL2 p₀)) := (DFunLike.congr_fun hA.eq (ketL2 p₀)).symm
    rw [h3, ← ContinuousLinearMap.adjoint_inner_right]
    have h4 : (ContinuousLinearMap.adjoint C) (C (A (ketL2 p₀))) = A (ketL2 p₀) :=
      DFunLike.congr_fun (Unitary.mem_iff.1 hC).1 (A (ketL2 p₀))
    rw [h4, inner_ketL2]
  rw [h1, map_smul, inner_smul_left, inner_smul_right, inner_ketL2, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one,
    one_mul] at h2
  exact h2

/-- The spaces contain the products with the functions of the energies `h'` inside `X`, if the
symmetry preserves these energies. -/
theorem diagonal_mul_mem_symmetricSpace
    (hh : ∀ b x y, (∀ e ∈ I' b, x e = y e) → h' b x = h' b y)
    (hCh : ∀ U ∈ 𝒲, ∀ b x y, U (ketL2 y) x ≠ 0 → h' b x = h' b y)
    (hA : A ∈ symmetricSpace h I p r 𝒮 𝒲 X)
    {D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {g : (B' → ℝ) → ℂ}
    (hD : ∀ ψ x, D ψ x = g (energyLabel h' I' X x) * ψ x) :
    D * A ∈ symmetricSpace h I p r 𝒮 𝒲 X := by
  by_cases hX : X ∈ 𝒮
  · have h1 : D ∈ symmetricSpace h I p r 𝒮 𝒲 X := diagonal_mem_symmetricSpace hX hD
      (fun x y hxy ↦ congrArg g (funext fun b ↦ by
        rw [energyLabel, energyLabel]
        split_ifs with hb
        exacts [hh b x y fun e he ↦ hxy e (hb he), rfl]))
      fun U hU x y hxy ↦
        congrArg g (funext fun b ↦ by rw [energyLabel, energyLabel, hCh U hU b x y hxy])
    obtain ⟨h2, h3, h4⟩ := (mem_symmetricSpace hX).1 h1
    obtain ⟨h2', h3', h4'⟩ := (mem_symmetricSpace hX).1 hA
    refine (mem_symmetricSpace hX).2 ⟨mul_mem h2 h2', ?_, fun U hU ↦ (h4 U hU).mul_right (h4' U hU)⟩
    simpa using h3.mul h3'
  · rw [eq_zero_of_mem_symmetricSpace hX hA, mul_zero]
    exact zero_mem _

/-- **The same spaces for other energies** `h'` that the symmetry preserves, if the operators on `X`
do not change those that are not inside `X`. There is no condition on the patterns of `h'`, and
`n₀ = 0`. -/
theorem isPatternSpace_symmetricSpace_zero [Fintype B'] (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hU : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮)
    (hC : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hh' : ∀ X ∈ 𝒮, ∀ A ∈ symmetricSpace h I p r 𝒮 𝒲 X, IsAdmissible h' I' X A)
    (hh : ∀ b x y, (∀ e ∈ I' b, x e = y e) → h' b x = h' b y)
    (hCh : ∀ U ∈ 𝒲, ∀ b x y, U (ketL2 y) x ≠ 0 → h' b x = h' b y) :
    IsPatternSpace h' I' (symmetricSpace h I p r 𝒮 𝒲) 0 where
  toIsLocalSpace := isLocalSpace_symmetricSpace hr hU hC hh'
  diagonal_mul _ _ hA _ _ hD := diagonal_mul_mem_symmetricSpace hh hCh hA hD
  scalar _ hX := (Nat.not_lt_zero _ hX).elim

/-- **The spaces of the local operators with the symmetry satisfy the hypotheses of the theorem on
the gap above several patterns.** -/
theorem isPatternSpace_symmetricSpace [Fintype B] (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r)
    (hU : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮)
    (hC : ∀ U ∈ 𝒲, U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ))
    (hh : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y)
    (hCh : ∀ U ∈ 𝒲, ∀ b x y, U (ketL2 y) x ≠ 0 → h b x = h b y) (hCW : C ∈ 𝒲)
    (hp : IsTwoPattern h I 𝒮 C p₀ p₁ n₀) :
    IsPatternSpace h I (symmetricSpace h I p r 𝒮 𝒲) n₀ where
  toIsLocalSpace := isLocalSpace_symmetricSpace hr hU hC
    fun _ hX _ hA ↦ ((mem_symmetricSpace hX).1 hA).2.1
  diagonal_mul _ _ hA _ _ hD := diagonal_mul_mem_symmetricSpace hh hCh hA hD
  scalar X hXn A hA hAs := by
    classical
    by_cases hX : X ∈ 𝒮
    swap
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact ⟨0, by simp [patternPart], by simp⟩
    obtain ⟨hA1, hA2, hA3⟩ := (mem_symmetricSpace hX).1 hA
    have hreal : ((A (ketL2 p₀) p₀).re : ℂ) = A (ketL2 p₀) p₀ := by
      refine Complex.conj_eq_iff_re.1 ?_
      have h1 := star_ketL2_apply A p₀ p₀
      rw [hAs.star_eq] at h1
      exact h1.symm
    refine ⟨(A (ketL2 p₀) p₀).re, ?_, ?_⟩
    swap
    · refine Submodule.sub_mem _ hA (Submodule.smul_mem _ _ ((mem_symmetricSpace hX).2
        ⟨one_mem _, fun b _ x y hxy ↦ ?_, fun U _ ↦ Commute.one_right U⟩))
      by_contra h0
      refine hxy ?_
      change ketL2 y x = 0
      rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (by rw [h1])]
    rw [hreal]
    -- no matrix element from `p₀` to `p₁`
    have h01 {x y : 𝔼 → κ} (hx : ∀ e ∈ X, x e = p₁ e) (hy : ∀ e ∈ X, y e = p₀ e)
        (hxy : ∀ e ∉ X, x e = y e) {A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        (hA' : A' ∈ fermionRegion p r X) (hA'' : IsAdmissible h I X A') : A' (ketL2 y) x = 0 := by
      refine apply_eq_zero_congr hA' (x' := X.piecewise p₁ p₀) (y' := p₀)
        (fun e he ↦ by rw [hx e he, Finset.piecewise_eq_of_mem _ _ _ he]) hy hxy
        (fun e he ↦ Finset.piecewise_eq_of_notMem _ _ _ he) ?_
      obtain ⟨b, hb⟩ := hp.separates X hX hXn
      by_contra h0
      refine hb ((hA'' b (fun hbX ↦ hb ?_) _ _ h0).trans (hp.energy_zero b))
      rw [hh b _ p₁ fun e he ↦ Finset.piecewise_eq_of_mem _ _ _ (hbX he), hp.energy_one]
    have hcut (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
        patternCut h I X ψ x = if ∀ b, I b ⊆ X → h b x = 0 then ψ x else 0 := by
      rw [patternCut, labelCut_apply]
      refine if_congr ⟨fun h1 b hb ↦ ?_, fun h1 ↦ funext fun b ↦ ?_⟩ rfl rfl
      · have h2 := congrFun h1 b
        rwa [energyLabel, ite_eq_left hb] at h2
      · rw [energyLabel]
        split_ifs with hb
        exacts [h1 b hb, rfl]
    refine ext_ketL2_apply fun x y ↦ ?_
    change patternCut h I X (A (patternCut h I X (ketL2 y))) x =
      A (ketL2 p₀) p₀ * patternCut h I X (ketL2 y) x
    have hket : patternCut h I X (ketL2 y) =
        if ∀ b, I b ⊆ X → h b y = 0 then ketL2 y else 0 := lp.ext (funext fun z ↦ by
      rw [hcut]
      by_cases hz : z = y
      · subst hz
        split_ifs <;> rfl
      · have h1 : ketL2 y z = 0 := by rw [ketL2_apply, ite_eq_right hz]
        split_ifs
        exacts [rfl, h1, h1.symm, rfl])
    rw [hket]
    by_cases hy : ∀ b, I b ⊆ X → h b y = 0
    swap
    · rw [ite_eq_right hy, map_zero, map_zero]
      simp
    rw [ite_eq_left hy, hcut]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left hy, ketL2_apply, ite_eq_left rfl, mul_one]
      rcases hp.eq_or_eq X hX hXn x hy with h1 | h1
      · exact apply_self_congr hA1 h1
      · exact (apply_self_congr hA1 h1).trans (hp.apply_eq (hC C hCW) (hA3 C hCW))
    · rw [ketL2_apply, ite_eq_right hxy, mul_zero]
      split_ifs with hx
      swap
      · rfl
      by_cases hout : ∃ e ∉ X, x e ≠ y e
      · exact apply_eq_zero_of_mem_fermionRegion hA1 hout
      push Not at hout
      rcases hp.eq_or_eq X hX hXn x hx with h1 | h1 <;>
        rcases hp.eq_or_eq X hX hXn y hy with h2 | h2
      · exact (hxy (funext fun e ↦ by
          by_cases he : e ∈ X
          exacts [(h1 e he).trans (h2 e he).symm, hout e he])).elim
      · have h3 := h01 h2 h1 (fun e he ↦ (hout e he).symm) (star_mem_fermionRegion hA1) hA2.star
        rw [star_ketL2_apply] at h3
        exact star_eq_zero.1 h3
      · exact h01 h1 h2 hout hA1 hA2
      · exact (hxy (funext fun e ↦ by
          by_cases he : e ∈ X
          exacts [(h1 e he).trans (h2 e he).symm, hout e he])).elim

end PatternGap

end LGT

end
