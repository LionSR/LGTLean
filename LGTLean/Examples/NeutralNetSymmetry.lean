/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeTerms
import LGTLean.Examples.FreeVertexTranslation
import LGTLean.Examples.NeutralNetPart
import LGTLean.Models.YangMills.GaugeProductSymmetry
import LGTLean.Realization.FermionInvariant
import LGTLean.Reduction.ProductVacuum.StringReorder

/-!
# The symmetries of an infinite lattice on the neutral operators

A symmetry `σ` of a finite or infinite lattice moves the sites, and the order of the vertices that
fixes the signs of the fermions is moved with them. On the states it is the permutation of the sites
times a sign of the change of the order (`LGT.YangMills.MatterSites.latticeSymmetry`).

`LGT.YangMills.MatterSites.latticeSymmetry_conj_mem`: **it carries the neutral gauge-invariant local
operators on `Y` to those on `σ Y`.**
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] {b : Module.Basis κ ℂ (Space D)}
  {Λ : Lattice V E} {o : κ} {r : V ↪ ℕ} {σV : Equiv.Perm V} {σE : Equiv.Perm E}

local notation "𝐏" => MatterLattice.siteEquiv σV σE

variable (r σV) in
/-- The exponents of the sign of the change from the moved order of the vertices to the order
itself. -/
abbrev IsMovedExponent (a : (E ⊕ V → κ × Finset n) → ZMod 2) : Prop :=
  IsReorderExponent (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
    (vertexStrings E (rankStrings (movedRank r σV))) (vertexStrings E (rankStrings r)) a

/-- **The symmetry of the lattice on the states**: the permutation of the sites, and then the sign
of the change of the order. -/
def latticeSymmetry (a : (E ⊕ V → κ × Finset n) → ZMod 2) (σV : Equiv.Perm V) (σE : Equiv.Perm E) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  signOp a * relabelL2 (MatterLattice.siteEquiv σV σE)

variable {a : (E ⊕ V → κ × Finset n) → ZMod 2}

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype n] in
theorem latticeSymmetry_apply (φ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n) :
    latticeSymmetry a σV σE φ x = paritySign (a x) * φ (x ∘ 𝐏) := by
  change signOp a (relabelL2 (𝐏) φ) x = _
  rw [signOp_apply, relabelL2_apply]

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype n] in
theorem latticeSymmetry_mem_unitary : latticeSymmetry a σV σE ∈
    unitary (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) := by
  have h1 : (relabelL2 (𝐏) :
      ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ unitary _ := by
    have h2 : star (relabelL2 (𝐏) :
        ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) *
          relabelL2 (𝐏) = 1 :=
      ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
        change ⟪ψ, star (relabelL2 (𝐏)) (relabelL2 (𝐏) φ)⟫_ℂ = ⟪ψ, φ⟫_ℂ
        rw [← inner_star_left, inner_relabelL2]
    refine Unitary.mem_iff.2 ⟨h2, ?_⟩
    have h3 := relabelL2_mul_symm (κ := κ × Finset n) (𝐏)
    have h4 : star (relabelL2 (𝐏)) = (relabelL2 (𝐏).symm :
        ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) := by
      rw [← mul_one (star _), ← h3, ← mul_assoc, h2, one_mul]
    rw [h4, h3]
  refine mul_mem (Unitary.mem_iff.2 ?_) h1
  have h2 : star (signOp a) = signOp a := (isSelfAdjoint_mulOp _ _ _).star_eq
  rw [h2, signOp_mul_self]
  exact ⟨rfl, rfl⟩

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype n] in
theorem star_latticeSymmetry : star (latticeSymmetry a σV σE) =
    relabelL2 (𝐏).symm * signOp a := by
  have h1 := (Unitary.mem_iff.1 (latticeSymmetry_mem_unitary (a := a) (σV := σV) (σE := σE))).1
  have h2 : latticeSymmetry a σV σE * (relabelL2 (𝐏).symm * signOp a) = 1 := by
    rw [latticeSymmetry, mul_assoc, ← mul_assoc (relabelL2 _), relabelL2_mul_symm, one_mul,
      signOp_mul_self]
  rw [← mul_one (star _), ← h2, ← mul_assoc, h1, one_mul]

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype n] in
/-- The matrix elements of a moved operator. -/
theorem latticeSymmetry_conj_apply
    (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
    (x y : E ⊕ V → κ × Finset n) :
    (latticeSymmetry a σV σE * A * star (latticeSymmetry a σV σE)) (ketL2 y) x =
      paritySign (a x + a y) * A (ketL2 (y ∘ 𝐏)) (x ∘ 𝐏) := by
  have h1 : latticeSymmetry a σV σE * A * star (latticeSymmetry a σV σE) =
      signOp a * (relabelL2 (𝐏) * A * relabelL2 (𝐏).symm) *
        signOp a := by
    rw [star_latticeSymmetry, latticeSymmetry]
    simp only [mul_assoc]
  rw [h1, signOp_mul_mul_apply]
  congr 1
  change relabelL2 (𝐏) (A (relabelL2 (𝐏).symm (ketL2 y))) x = _
  rw [relabelL2_apply, relabelL2_ketL2, Equiv.symm_symm]

/-- The even operators on `Y` are carried to those on `σ Y`. -/
theorem latticeSymmetry_conj_mem_stringRegion (ha : IsMovedExponent r σV a)
    {Y : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ stringRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
      (vertexStrings E (rankStrings r)) Y) :
    latticeSymmetry a σV σE * A * star (latticeSymmetry a σV σE) ∈
      stringRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
        (vertexStrings E (rankStrings r)) (Y.map (𝐏).toEmbedding) := by
  have h1 := relabelL2_conj_mem_stringRegion
    (N' := vertexStrings E (rankStrings (movedRank r σV))) (π := 𝐏)
    (fun c a ↦ by rcases c with e | v <;> rfl) (fun c ↦ ?_) hA
  · have h2 := ha.conj_mem_stringRegion
      (isOddOrder_vertexStrings (mem_rankStrings_iff_notMem _) _ _)
      (isOddOrder_vertexStrings (mem_rankStrings_iff_notMem _) _ _) h1
    rw [star_latticeSymmetry, latticeSymmetry]
    simpa only [mul_assoc] using h2
  · rcases c with e | v
    · rfl
    · have h3 : rankStrings (movedRank r σV) (σV v) =
          (rankStrings r v).map σV.toEmbedding := by
        ext w
        obtain ⟨w, rfl⟩ := σV.surjective w
        simp [movedRank]
      change (rankStrings (movedRank r σV) (σV v)).map Function.Embedding.inr =
        ((rankStrings r v).map Function.Embedding.inr).map _
      rw [h3, Finset.map_map, Finset.map_map]
      rfl

omit [LinearOrder n] [DecidableEq V] [DecidableEq E] [Fintype n] in
/-- A permutation of the sites as an embedding of the lattice in itself. -/
theorem relabelL2_eq_extend (y : E ⊕ V → κ × Finset n) (f : ConfigL2 (E ⊕ V) (κ × Finset n)) :
    relabelL2 (𝐏) f =
      extendL2ᵢ (siteEmb σV.toEmbedding σE.toEmbedding) y f := by
  refine lp.ext (funext fun x ↦ ?_)
  have h4 : ∀ c, 𝐏 c = siteEmb σV.toEmbedding σE.toEmbedding c :=
    fun c ↦ by rcases c with e | v <;> rfl
  have h3 : extendEmb (siteEmb σV.toEmbedding σE.toEmbedding) y
      (x ∘ 𝐏) = x := funext fun c ↦ by
    obtain ⟨c, rfl⟩ := (𝐏).surjective c
    rw [h4]
    refine (extendEmb_apply _ _ _ c).trans ?_
    rw [← h4]
    rfl
  rw [relabelL2_apply]
  nth_rw 2 [← h3]
  exact (embedL2_apply_map _ _ _).symm

/-- An operator that commutes with `U'` is carried by `W` to one that commutes with `U`, if
`U W = W U'`. -/
theorem commute_conj_of_mul_eq {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] {W U U' A : 𝓗 →L[ℂ] 𝓗} (hW : W ∈ unitary (𝓗 →L[ℂ] 𝓗)) (h : U * W = W * U')
    (hA : Commute U' A) : Commute U (W * A * star W) := by
  obtain ⟨hW1, hW2⟩ := Unitary.mem_iff.1 hW
  have h2 : star W * U = U' * star W := by
    calc star W * U = star W * (U * W) * star W := by
          rw [mul_assoc (star W), mul_assoc U, hW2, mul_one]
      _ = _ := by rw [h, ← mul_assoc (star W), hW1, one_mul]
  change U * (W * A * star W) = W * A * star W * U
  calc U * (W * A * star W) = U * W * A * star W := by simp only [mul_assoc]
    _ = W * (U' * A) * star W := by rw [h]; simp only [mul_assoc]
    _ = W * (A * U') * star W := by rw [hA.eq]
    _ = W * A * (U' * star W) := by simp only [mul_assoc]
    _ = _ := by rw [← h2]; simp only [mul_assoc]

section Gauge

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hsrc : ∀ e, Λ.src (σE e) = σV (Λ.src e)) (hdst : ∀ e, Λ.dst (σE e) = σV (Λ.dst e))
include hl hr hU

/-- A product of gauge factors conserves the parities of the sites. -/
theorem vertexParity_eq_of_siteGauge_ne_zero {Z : Finset (E ⊕ V)} {g : V → G}
    {x y : E ⊕ V → κ × Finset n} (hxy : siteGauge b Λ Z g (ketL2 y) x ≠ 0) (c : E ⊕ V) :
    vertexParity (E := E) (κ := κ) (fockSign V n) ∅ c (x c) =
      vertexParity (E := E) (κ := κ) (fockSign V n) ∅ c (y c) := by
  rw [siteGauge, extendL2_ketL2_apply (isL2Bounded_siteProduct (isAdjoint_gaugeFactor hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
      (gaugeFactor_inv_mul g) Z)] at hxy
  refine eq_of_siteProduct_ne_zero (f := vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
    (fun c a a' h ↦ ?_) hxy c
  rcases c with l | v
  · rfl
  · have h1 := gaugeMatrices_inr (b := b) (bm := FermionFock.basis n) (Λ := Λ)
      (matter := fun _ : V ↦ FermionFock.matter D) g v a' a
    have h2 : gaugeMatrices b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g
        (.inr v) a' a ≠ 0 := h
    rw [h1] at h2
    have h5 : a'.2.card = a.2.card := by
      by_contra hne
      exact right_ne_zero_of_mul h2
        (FermionFock.repr_secondQ_basis_of_card_ne (D (g v)) (Ne.symm hne))
    change (if (-1 : ℂ) ^ a'.2.card = (-1 : ℂ) ^ (∅ : Finset n).card then (0 : ZMod 2) else 1) =
      if (-1 : ℂ) ^ a.2.card = (-1 : ℂ) ^ (∅ : Finset n).card then 0 else 1
    rw [h5]

/-- The sign of the change of the order commutes with the gauge transformations. -/
theorem commute_siteGauge_signOp (ha : IsMovedExponent r σV a) (Z : Finset (E ⊕ V))
    (g : V → G) : Commute (siteGauge b Λ Z g) (signOp a) := by
  refine commute_signOp_iff.2 fun x y hxy ↦ ?_
  have h1 := vertexParity_eq_of_siteGauge_ne_zero hl hr hU hxy
  have h2 : ∀ c ∉ Z, x c = y c := fun c hc ↦ by
    by_contra hne
    exact hxy ((mem_configNet_region_iff.1 (siteProduct_mem_region (isAdjoint_gaugeFactor hl hr
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
        (gaugeFactor_inv_mul g) Z)).1 x y ⟨c, hc, hne⟩)
  have h3 := ha Z x y h2
  have h4 : ∀ T, reorderSum (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
      (vertexStrings E (rankStrings (movedRank r σV))) (vertexStrings E (rankStrings r)) T x =
      reorderSum (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
      (vertexStrings E (rankStrings (movedRank r σV))) (vertexStrings E (rankStrings r)) T y :=
    fun T ↦ Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ by rw [h1, h1]
  rw [h4, CharTwo.add_self_eq_zero] at h3
  exact CharTwo.add_eq_zero.1 h3

include hsrc hdst

theorem siteGauge_mul_relabelL2 (y : E ⊕ V → κ × Finset n)
    (Z : Finset (E ⊕ V)) (g : V → G) :
    siteGauge b Λ (Z.map (𝐏).toEmbedding) g *
        relabelL2 (𝐏) =
      relabelL2 (𝐏) * siteGauge b Λ Z (g ∘ σV) := by
  have h5 : Z.map (𝐏).toEmbedding =
      Z.map (siteEmb σV.toEmbedding σE.toEmbedding) :=
    congrArg (fun f ↦ Z.map f) (Function.Embedding.ext fun c ↦ by rcases c with e | v <;> rfl)
  have h6 := fun φ ↦ siteGauge_extend (Z := Z) hl hr hU y g (iV := σV.toEmbedding)
    (iE := σE.toEmbedding) (Λ' := Λ) (fun e _ ↦ ⟨hsrc e, hdst e⟩) φ
  rw [h5]
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  have h7 := h6 φ
  rw [← relabelL2_eq_extend, ← relabelL2_eq_extend] at h7
  exact h7

/-- **The symmetry permutes the gauge transformations.** -/
theorem siteGauge_mul_latticeSymmetry (y : E ⊕ V → κ × Finset n) (ha : IsMovedExponent r σV a)
    (Z : Finset (E ⊕ V)) (g : V → G) :
    siteGauge b Λ (Z.map (𝐏).toEmbedding) g * latticeSymmetry a σV σE =
      latticeSymmetry a σV σE * siteGauge b Λ Z (g ∘ σV) := by
  rw [latticeSymmetry, ← mul_assoc, (commute_siteGauge_signOp hl hr hU ha _ g).eq, mul_assoc,
    siteGauge_mul_relabelL2 hl hr hU hsrc hdst y, mul_assoc]

/-- **A symmetry of the lattice carries the neutral gauge-invariant local operators on `Y` to those
on `σ Y`.** -/
theorem latticeSymmetry_conj_mem (ha : IsMovedExponent r σV a) {Y : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ (neutralNet b Λ (mem_rankStrings_iff_notMem r) o).region Y) :
    latticeSymmetry a σV σE * A * star (latticeSymmetry a σV σE) ∈
      (neutralNet b Λ (mem_rankStrings_iff_notMem r) o).region
        (Y.map (𝐏).toEmbedding) := by
  classical
  obtain ⟨h1, h2, h3⟩ := (mem_neutralNet _).1 hA
  refine (mem_neutralNet _).2 ⟨latticeSymmetry_conj_mem_stringRegion ha h1, fun Z g hg ↦ ?_,
    fun q hq x y hxy ↦ ?_⟩
  · -- the gauge transformations
    obtain ⟨Z, rfl⟩ : ∃ Z', Z = Z'.map (𝐏).toEmbedding :=
      ⟨Z.map (𝐏).symm.toEmbedding, by ext c; simp⟩
    have h4 := siteGauge_mul_latticeSymmetry hl hr hU hsrc hdst (fun _ ↦ (o, ∅)) ha Z g
    have h5 := h2 Z (g ∘ σV) fun c hc ↦ by
      have h6 := hg (𝐏 c) fun h ↦ hc ((Finset.mem_map' _).1 h)
      have h7 := gaugeFactor_siteEmb (D := D) (Λ := Λ) (Λ' := Λ) (iV := σV.toEmbedding)
        (iE := σE.toEmbedding) g (c := c) fun e _ ↦ ⟨hsrc e, hdst e⟩
      refine h7.symm.trans (Eq.trans ?_ h6)
      rcases c with e | v <;> rfl
    exact commute_conj_of_mul_eq latticeSymmetry_mem_unitary h4 h5
  · rw [latticeSymmetry_conj_apply] at hxy
    have h4 := right_ne_zero_of_mul hxy
    rcases hq with rfl | ⟨c, rfl⟩
    · have h5 := h3 _ (.inl rfl) _ _ h4
      have h6 := tailEnergy_comp_sub (π := 𝐏) (u := siteQuarks)
        (u' := siteQuarks) (x := x) (y := y) (S := Y)
        (fun c a ↦ by rcases c with e | v <;> rfl) fun c hc ↦ by
          by_contra hne
          exact h4 (apply_eq_zero_of_mem_stringRegion h1 ⟨c, hc, hne⟩)
      rw [h5, sub_self, sub_eq_zero] at h6
      exact h6
    · obtain ⟨c, rfl⟩ := (𝐏).surjective c
      have h5 := h3 _ (.inr ⟨c, rfl⟩) _ _ h4
      have h6 : ∀ x : E ⊕ V → κ × Finset n, idleLabel o c (x ∘ 𝐏) =
          idleLabel o (𝐏 c) x := fun x ↦ by rcases c with e | v <;> rfl
      rwa [h6, h6] at h5

end Gauge

/-! ### Finite lattices -/

/-- **On a finite lattice it is the symmetry of** `LGT.YangMills.MatterSites.fockSymmetry`, for the
sum over all pairs of vertices. -/
theorem fockSymmetry_eq_latticeSymmetry [Fintype V] [Fintype E] (r : V ↪ ℕ)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    fockSymmetry b Λ r σV σE = latticeSymmetry (reorderSum
      (vertexParity (E := E) (κ := κ) (fockSign V n) ∅)
        (vertexStrings E (rankStrings (movedRank r σV))) (vertexStrings E (rankStrings r))
          Finset.univ) σV σE := by
  refine ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ ?_)
  rw [fockSymmetry_apply_eq r hU, latticeSymmetry_apply]
  congr 1
  have h1 : ∀ v, fockSign V n v (x (.inr v)).2 =
      paritySign (vertexParity (E := E) (κ := κ) (fockSign V n) ∅ (.inr v) (x (.inr v))) :=
    fun v ↦ by
      change _ = paritySign (if (-1 : ℂ) ^ (x (.inr v)).2.card = (-1 : ℂ) ^ (∅ : Finset n).card
        then 0 else 1)
      rw [Finset.card_empty, pow_zero]
      rcases neg_one_pow_eq_or ℂ (x (.inr v)).2.card with h | h
      · rw [ite_eq_left h, paritySign_zero]
        exact h
      · rw [ite_eq_right (by rw [h]; norm_num), paritySign_one]
        exact h
  rw [orderValue_eq_paritySign _ _ h1, reorderSum, Fintype.sum_sum_type]
  congr 1
  simp only [Fintype.sum_sum_type]
  have h3 : ∀ e : E, vertexParity (E := E) (κ := κ) (fockSign V n) ∅ (.inl e) (x (.inl e)) = 0 :=
    fun _ ↦ rfl
  simp only [h3, zero_mul, mul_zero, ite_self, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [vertexStrings, Sum.elim_inr, Finset.mem_map, mem_rankStrings,
    Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right, mul_comm]

theorem exists_fockSymmetry_eq [Fintype V] [Fintype E] (r : V ↪ ℕ)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    ∃ a : (E ⊕ V → κ × Finset n) → ZMod 2, IsMovedExponent r σV a ∧
      fockSymmetry b Λ r σV σE = latticeSymmetry a σV σE :=
  ⟨_, isReorderExponent_univ, fockSymmetry_eq_latticeSymmetry r hU⟩

end MatterSites

end YangMills

end LGT

end
