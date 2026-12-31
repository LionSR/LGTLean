/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Models.YangMills.PositionTerms
import LGTLean.Reduction.EdgeString
import LGTLean.Reduction.FiniteTerm
import LGTLean.Reduction.ProductVacuum.ParityParts

/-!
# Even operators of fermions with a `ℤ₂` field on a graph of positions

The hopping terms of fermions are dressed by a `ℤ₂` field on the edges of a graph of positions
(`LGT.YangMills.MatterSites.exists_isDressed_hopping`). This file has the same for **every even
operator** of the links and fermions in a set `S`, strings included, that acts between finitely many
states of the sites of `S`.

Let `O_Q` be the part of the operator that changes the parity at the vertices of `Q`
(`LGT.ProductVacuum.parityPart`), `|Q|` even, and let there be paths of edges from the positions of
the vertices of `Q` to one position. The strings of `O_Q` are absorbed by the sign `W` if the edges
of these paths are flipped, and what is left is an operator on the sites of `S` and on the vertices
with the same positions (`LGT.YangMills.MatterSites.exists_isDressed_parityPart`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem PositionParity

/-- Operators on the vectors of finite support are equal if their extensions are. -/
theorem eq_of_extendL2_eq {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis X ℂ M} {A A' : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded B A C)
    (hA' : IsL2Bounded B A' C') (h : extendL2 B A = extendL2 B A') : A = A' := by
  refine LinearMap.ext fun v ↦ toL2_injective B ?_
  rw [← extendL2_toL2 hA, ← extendL2_toL2 hA', h]

/-- Operators on the vectors of finite support commute if their extensions do. -/
theorem commute_of_commute_extendL2 {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis X ℂ M} {A A' : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded B A C)
    (hA' : IsL2Bounded B A' C') (h : Commute (extendL2 B A) (extendL2 B A')) : Commute A A' := by
  refine LinearMap.ext fun v ↦ toL2_injective B ?_
  have h1 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (toL2 B v)) h.eq
  simp only [mul_apply_eq_comp, extendL2_toL2 hA, extendL2_toL2 hA'] at h1
  exact h1

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P F : Type*}
  [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ} {μ₀ : m} {S Q : Finset (E ⊕ V)}
  {O : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐩" => vertexParity (E := E) (κ := κ) q μ₀

/-- The sites of the vertices of `J`. -/
def vertexSites (E : Type*) (J : Finset V) : Finset (E ⊕ V) := J.map Function.Embedding.inr

omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The parity of a set of sites is that of its vertices. -/
theorem parityOn_eq (A : Finset (E ⊕ V)) (J : Finset V) (hJ : ∀ v, v ∈ J ↔ .inr v ∈ A)
    (k : E ⊕ V → κ × m) : parityOn 𝐩 A k = parityOn 𝐩 (vertexSites E J) k := by
  classical
  rw [parityOn, parityOn, vertexSites]
  refine (Finset.sum_subset (fun s hs ↦ ?_) fun s hs hs' ↦ ?_).symm
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hs
    exact (hJ v).1 hv
  · rcases s with e | v
    · rfl
    · exact absurd (Finset.mem_map_of_mem _ ((hJ v).2 hs)) hs'

section Fermions

variable (hF : IsFermionMatter bm matter τ q)

include hF

omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem prod_sign_vertices (J : Finset V) (k : E ⊕ V → κ × m) :
    ∏ v ∈ J, q v (k (.inr v)).2 =
      (∏ v ∈ J, q v μ₀) * paritySign (parityOn 𝐩 (vertexSites E J) k) := by
  rw [parityOn, vertexSites, Finset.sum_map, paritySign_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦
    stringValue_eq (E := E) (μ₀ := μ₀) hF.string_apply hF.mul_self v (k (.inr v))

omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem prod_vacuum_mul_self (J : Finset V) :
    (∏ v ∈ J, q v μ₀) * ∏ v ∈ J, q v μ₀ = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ string_value_mul_self hF.string_apply hF.mul_self v μ₀

omit [Fintype V] [Fintype E] in
theorem isL2Bounded_jwStringOn (J : Finset V) : IsL2Bounded 𝐁 ((𝐒).jwStringOn τ J) 1 := by
  have h0 : (𝐒).jwStringOn τ J = diagonalEnd 𝐁 fun k ↦ ∏ v ∈ J, q v (k (.inr v)).2 :=
    (𝐁).ext fun k ↦ by rw [jwStringOn_basis hF, diagonalEnd_basis]
  rw [h0]
  refine isL2Bounded_diagonalEnd zero_le_one fun k ↦ ?_
  have h1 : (∏ v ∈ J, q v (k (.inr v)).2) * ∏ v ∈ J, q v (k (.inr v)).2 = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ string_value_mul_self hF.string_apply hF.mul_self v _
  exact (norm_eq_one_of_mul_self h1).le

/-- The string over a set of vertices as a bounded operator. -/
theorem extendL2_jwStringOn (J : Finset V) : extendL2 𝐁 ((𝐒).jwStringOn τ J) =
    (∏ v ∈ J, q v μ₀) • signOp (parityOn 𝐩 (vertexSites E J)) := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun k ↦ ?_)
  rw [extendL2_apply_of_eigen (isL2Bounded_jwStringOn hF J) (jwStringOn_basis hF J),
    prod_sign_vertices (μ₀ := μ₀) hF J k, mul_assoc]
  change _ = (∏ v ∈ J, q v μ₀) * signOp _ ψ k
  rw [signOp_apply]

omit [Fintype V] [Fintype E] in
/-- The sign of a site that changes with the parity. -/
theorem siteSign_eq_of_parity (s : E ⊕ V) (a a' : κ × m)
    (h : 𝐩 s a = 𝐩 s a' + (if s ∈ Q then 1 else 0)) :
    siteSign E κ q s a = siteSign E κ q s a' * bitSign (decide (s ∈ Q)) := by
  classical
  rcases s with e | v
  · have h1 : ¬(Sum.inl e : E ⊕ V) ∈ Q := fun h1 ↦ by
      rw [ite_eq_left h1] at h
      exact zero_ne_one h
    simp [siteSign, h1, bitSign]
  · have h1 := stringValue_eq (E := E) (μ₀ := μ₀) hF.string_apply hF.mul_self v a
    have h2 := stringValue_eq (E := E) (μ₀ := μ₀) hF.string_apply hF.mul_self v a'
    change q v a.2 = q v a'.2 * _
    rw [h1, h2, h, paritySign_add]
    by_cases h3 : (Sum.inr v : E ⊕ V) ∈ Q <;> simp [h3, bitSign, paritySign_one]

end Fermions

/-- The parities of a set of sites between two configurations that a part of an even operator
connects. -/
theorem parityOn_eq_add_of_ne_zero (hO : O ∈ fermionRegion 𝐩 vertexRel S) (hQ : Q ⊆ S)
    {x y : E ⊕ V → κ × m} (h : parityPart 𝐩 S Q O (ketL2 y) x ≠ 0) (A : Finset (E ⊕ V)) :
    parityOn 𝐩 A x = parityOn 𝐩 A y + ((A ∩ Q).card : ZMod 2) := by
  classical
  obtain ⟨h1, h2⟩ := apply_ne_zero_of_parityPart h
  have h3 : ∀ s, 𝐩 s (x s) = 𝐩 s (y s) + (if s ∈ Q then 1 else 0) := fun s ↦ by
    by_cases hs : s ∈ S
    · exact h2 s hs
    · rw [by_contra fun hne ↦ h1 ((mem_fermionRegion_iff.1 hO).1.1 x y ⟨s, hs, fun h ↦ hne h⟩),
        ite_eq_right fun h ↦ hs (hQ h), add_zero]
  rw [parityOn, parityOn, Finset.sum_congr rfl fun s _ ↦ h3 s, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The product of a string with a part of an even operator, in the two orders. -/
theorem signOp_mul_parityPart (hO : O ∈ fermionRegion 𝐩 vertexRel S) (hQ : Q ⊆ S)
    (A : Finset (E ⊕ V)) : signOp (parityOn 𝐩 A) * parityPart 𝐩 S Q O =
      paritySign ((A ∩ Q).card : ZMod 2) • (parityPart 𝐩 S Q O * signOp (parityOn 𝐩 A)) := by
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : (signOp (parityOn 𝐩 A) * parityPart 𝐩 S Q O) (ketL2 y) x =
      paritySign (parityOn 𝐩 A x) * parityPart 𝐩 S Q O (ketL2 y) x := signOp_apply _ _ x
  have h2 : (paritySign ((A ∩ Q).card : ZMod 2) • (parityPart 𝐩 S Q O * signOp (parityOn 𝐩 A)))
      (ketL2 y) x = paritySign ((A ∩ Q).card : ZMod 2) *
        (paritySign (parityOn 𝐩 A y) * parityPart 𝐩 S Q O (ketL2 y) x) := by
    change _ * (parityPart 𝐩 S Q O (signOp _ (ketL2 y)) x) = _
    rw [signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
  by_cases h0 : parityPart 𝐩 S Q O (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero, mul_zero]
  · rw [parityOn_eq_add_of_ne_zero hO hQ h0, paritySign_add]
    ring

section Dressed

variable (hF : IsFermionMatter bm matter τ q)

include hF

/-- **A part of an even operator is dressed by the `ℤ₂` field on the edges.** Let the vertices be
ordered by their positions, let `O` be a self-adjoint even operator of the links and fermions in
`S`, strings included, with `‖O‖ ≤ 1`, that acts between the states in the finite set `K` of the
sites of `S`, and let `Q` be an even number of vertices of `S`. Let there be a path of edges from
the position of every site to `x₀`. The part of `O` that changes the parities at `Q` is dressed by
the flips of edges `R` of the paths and the signs of edges `Z` that touch them. The dressed term is
an operator on the sites of `S` and the vertices with the positions of those of `Q`. It commutes
with every operator that commutes with `O` and with the strings. -/
theorem exists_isDressed_parityPart {Γ : Lattice P F} {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    {pos : E ⊕ V → P} (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w) {K : Finset (κ × m)}
    {f : κ × m → ℕ} (hf : ∀ l ∈ K, f l = 0) (hO : O ∈ fermionRegion 𝐩 vertexRel S) (hO1 : ‖O‖ ≤ 1)
    (hOs : IsSelfAdjoint O) (hK : ∀ x y, O (ketL2 y) x ≠ 0 → ∀ s ∈ S, x s ∈ K ∧ y s ∈ K) {x₀ : P}
    (path : ∀ s : E ⊕ V, Γ.Path (pos s) x₀) (hQ : Q ⊆ S) (hQv : ∀ s ∈ Q, ∃ v, s = .inr v)
    (hev : Even Q.card) :
    ∃ (I : Finset P) (R Z : Finset F) (J : Finset V)
      (X Y Y' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)),
      extendL2 𝐁 X = parityPart 𝐩 S Q O ∧ IsL2Bounded 𝐁 X 1 ∧
      IsDressed Γ (positionParity κ σ pos q) R Z X X Y Y' ∧
      IsSiteTerm f (S ∪ vertexSites E J) Y Y' 1 (K.card ^ (2 * S.card)) ∧
      IsEdgeString Γ I R Z ∧ (∀ v ∈ J, .inr v ∈ S ∨ ∃ s ∈ Q, pos (.inr v) = pos s) ∧
      (∀ g ∈ R, ∃ s ∈ Q, g ∈ (path s).links) ∧
      (∀ g ∈ Z, ∃ s ∈ Q, ∃ f ∈ (path s).links, g ∈ Γ.dressing f) ∧
      ∀ (W : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)), IsL2Bounded 𝐁 W 1 →
        Commute (extendL2 𝐁 W) O → (∀ J, Commute ((𝐒).jwStringOn τ J) W) →
          Commute W Y ∧ Commute W Y' := by
  classical
  obtain ⟨I, R, Z, h1, h2, h3, h4, h5⟩ := exists_isEdgeString_paths path Q
  have h1' := h1
  obtain ⟨c, hc, hcs⟩ := h1'
  set W₀ := parityPart 𝐩 S Q O with hW₀
  set A := verticesAt pos I with hA
  set T := stringSites (vertexRel (E := E)) S Q with hT
  set J : Finset V := Finset.univ.filter fun v ↦ ¬(.inr v ∈ T ↔ v ∈ A) with hJ
  -- the states
  have hsupp (x y : E ⊕ V → κ × m) (h : W₀ (ketL2 y) x ≠ 0) :=
    apply_ne_zero_of_parityPart h
  have hoff : ∀ x y : E ⊕ V → κ × m, (∃ e ∉ S, x e ≠ y e) → W₀ (ketL2 y) x = 0 := fun x y h ↦
    by_contra fun h0 ↦ (hsupp x y h0).1 ((mem_fermionRegion_iff.1 hO).1.1 x y h)
  have hKW : ∀ x y, W₀ (ketL2 y) x ≠ 0 → ∀ s ∈ S, x s ∈ K ∧ y s ∈ K := fun x y h ↦
    hK x y (hsupp x y h).1
  have hW1 : ‖W₀‖ ≤ 1 := norm_parityPart_le.trans hO1
  have hWs : IsSelfAdjoint W₀ := isSelfAdjoint_parityPart hOs
  -- the operator without its string
  set U := signOp (parityOn 𝐩 T) * W₀ with hU
  have hUmem : U ∈ (configNet (E ⊕ V) (κ × m)).region S := signOp_mul_parityPart_mem hO hQ
  have hTW : Commute W₀ (signOp (parityOn 𝐩 T)) := commute_signOp_iff.2 fun x y h ↦
    Finset.sum_congr rfl fun s hs ↦ by
      rw [by_contra fun hne ↦ h (hoff x y ⟨s, Finset.mem_compl.1 (Finset.mem_filter.1 hs).1,
        fun h' ↦ hne h'⟩)]
  have hU1 : ‖U‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul (norm_signOp_le_one _) hW1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hUK : ∀ x y, U (ketL2 y) x ≠ 0 → ∀ s ∈ S, x s ∈ K ∧ y s ∈ K := fun x y h ↦
    hKW x y fun h0 ↦ h (by
      change signOp _ (W₀ (ketL2 y)) x = 0
      rw [signOp_apply, h0, mul_zero])
  obtain ⟨X₁, X₁', hX₁, hX₁', hXs⟩ := exists_isSiteTerm_of_finite hf hUmem hU1 hUK
  -- the strings
  have hTJ : signOp (parityOn 𝐩 T) * signOp (parityOn 𝐩 (vertexSites E J)) =
      signOp (parityOn 𝐩 (vertexSites E A)) := by
    rw [signOp_mul]
    congr 1
    funext k
    rw [Pi.add_apply, parityOn_eq (μ₀ := μ₀) T (Finset.univ.filter fun v ↦ .inr v ∈ T)
      (fun v ↦ by simp) k]
    simp only [parityOn, vertexSites, Finset.sum_map, hJ, Finset.sum_filter]
    have h8 (g : V → ZMod 2) : ∑ v ∈ A, g v = ∑ v, if v ∈ A then g v else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← Finset.sum_add_distrib, h8]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hz : ∀ u : ZMod 2, u + u = 0 := by decide
    by_cases h6 : (Sum.inr v : E ⊕ V) ∈ T <;> by_cases h7 : v ∈ A <;> simp [h6, h7, hz]
  set u : ℂ := paritySign ((vertexSites E J ∩ Q).card : ZMod 2) with hu
  have hJQ : vertexSites E J ∩ Q = vertexSites E A ∩ Q := by
    ext s
    rw [Finset.mem_inter, Finset.mem_inter]
    refine and_congr_left fun hs ↦ ?_
    obtain ⟨v, rfl⟩ := hQv s hs
    have h6 : (Sum.inr v : E ⊕ V) ∉ T := fun h6 ↦
      Finset.mem_compl.1 (Finset.mem_filter.1 h6).1 (hQ hs)
    simp [vertexSites, hJ, h6]
  -- the constants
  set CJ := ∏ v ∈ J, q v μ₀ with hCJ
  set c₁ : ℂ := c * (∏ x ∈ I, σ x) * ∏ v ∈ A, q v μ₀ with hc₁
  have hCJ2 : CJ * CJ = 1 := prod_vacuum_mul_self hF J
  have hCA2 := prod_vacuum_mul_self (μ₀ := μ₀) hF A
  have hσ2 : (∏ x ∈ I, σ x) * ∏ x ∈ I, σ x = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ hσ x
  have hc₁2 : c₁ * c₁ = 1 := by
    rw [hc₁]
    linear_combination ((∏ x ∈ I, σ x) * ∏ x ∈ I, σ x) * ((∏ v ∈ A, q v μ₀) *
      ∏ v ∈ A, q v μ₀) * hc + ((∏ v ∈ A, q v μ₀) * ∏ v ∈ A, q v μ₀) * hσ2 + hCA2
  have hstar {z : ℂ} (hz : z * z = 1) : star z = z := by
    rcases mul_self_eq_one_iff.1 hz with rfl | rfl <;> simp
  have hu2 : u * u = 1 := paritySign_mul_self _
  have hc2 : (c₁ * CJ) * (c₁ * CJ) = 1 := by linear_combination CJ * CJ * hc₁2 + hCJ2
  set SA := signOp (parityOn 𝐩 (vertexSites E A)) with hSA
  set SJ := signOp (parityOn 𝐩 (vertexSites E J)) with hSJ
  have hstrJ : extendL2 𝐁 ((𝐒).jwStringOn τ J) = CJ • SJ := extendL2_jwStringOn hF J
  have hbJ := isL2Bounded_jwStringOn (b := b) (Λ := Λ) (matter := matter) hF J
  -- the adjoint of the operator without its string
  have hUs : star U = U := by
    have h6 : star (signOp (parityOn 𝐩 T)) = signOp (parityOn 𝐩 T) :=
      (isSelfAdjoint_mulOp _ 1 _).star_eq
    rw [hU, star_mul, h6, hWs.star_eq, hTW.eq]
  have hSJU : SJ * U = u • (U * SJ) := by
    have h6 : SJ * signOp (parityOn 𝐩 T) = signOp (parityOn 𝐩 T) * SJ := by
      rw [hSJ, signOp_mul, signOp_mul, add_comm]
    rw [hU, ← mul_assoc, h6, mul_assoc, signOp_mul_parityPart hO hQ, mul_smul_comm, mul_assoc]
  have hcomm : (𝐒).jwStringOn τ J * X₁' = u • (X₁' * (𝐒).jwStringOn τ J) := by
    refine eq_of_extendL2_eq (hbJ.mul zero_le_one hXs.isL2Bounded_adjoint)
      ((hXs.isL2Bounded_adjoint.mul zero_le_one hbJ).smul u) ?_
    rw [extendL2_mul zero_le_one hbJ hXs.isL2Bounded_adjoint,
      extendL2_smul (hXs.isL2Bounded_adjoint.mul zero_le_one hbJ),
      extendL2_mul zero_le_one hXs.isL2Bounded_adjoint hbJ, hX₁', hUs, hstrJ, smul_mul_assoc, hSJU,
      mul_smul_comm, smul_comm]
  have hterm := (isSiteTerm_mul_jwStringOn (b := b) (Λ := Λ) (matter := matter) hF hXs J
    (norm_paritySign _).le hcomm).smul_of_norm_le (c := c₁ * CJ)
    (norm_eq_one_of_mul_self hc2).le
  set Y := (c₁ * CJ) • (X₁ * (𝐒).jwStringOn τ J) with hY
  set Y' := star (c₁ * CJ) • (u • (X₁' * (𝐒).jwStringOn τ J)) with hY'
  have hUSJ : U * SJ = W₀ * SA := by rw [hU, ← hTW.eq, mul_assoc, hTJ]
  have hYe : extendL2 𝐁 Y = c₁ • (W₀ * SA) := by
    rw [hY, extendL2_smul (hXs.isL2Bounded.mul zero_le_one hbJ),
      extendL2_mul zero_le_one hXs.isL2Bounded hbJ, hX₁, hstrJ, mul_smul_comm, hUSJ, smul_smul]
    congr 1
    linear_combination c₁ * hCJ2
  have hYe' : extendL2 𝐁 Y' = (c₁ * u) • (W₀ * SA) := by
    rw [hY', extendL2_smul ((hXs.isL2Bounded_adjoint.mul zero_le_one hbJ).smul u),
      extendL2_smul (hXs.isL2Bounded_adjoint.mul zero_le_one hbJ),
      extendL2_mul zero_le_one hXs.isL2Bounded_adjoint hbJ, hX₁', hUs, hstrJ, mul_smul_comm, hUSJ,
      hstar hc2, smul_smul, smul_smul]
    congr 1
    linear_combination c₁ * u * hCJ2
  -- the change of the parities
  have hshift : ShiftsParity Γ (positionParity κ σ pos q) (bitsOf R) W₀ := fun k j hj x ↦ by
    have h6 : ∀ s, siteSign E κ q s (j s) = siteSign E κ q s (k s) * bitSign (decide (s ∈ Q)) :=
      fun s ↦ siteSign_eq_of_parity (μ₀ := μ₀) hF s _ _ (by
        have h7 := parityOn_eq_add_of_ne_zero hO hQ hj {s}
        rw [parityOn, parityOn, Finset.sum_singleton, Finset.sum_singleton] at h7
        rw [h7]
        congr 1
        by_cases h8 : s ∈ Q
        · rw [Finset.singleton_inter_of_mem h8, ite_eq_left h8]; simp
        · rw [Finset.singleton_inter_of_notMem h8, ite_eq_right h8]; simp)
    have h7 : vertexSign Γ (bitsOf R) x =
        ∏ s, if pos s = x then bitSign (decide (s ∈ Q)) else 1 := by
      have h8 := h3 x
      rw [show (bitsOf R) = fun f ↦ decide (f ∈ R) from rfl, h8]
      obtain ⟨l, hl⟩ := hev
      have h9 : bitSign (decide (x = x₀)) ^ Q.card = 1 := by
        rw [hl, ← two_mul, pow_mul, pow_two, bitSign_mul_self, one_pow]
      rw [h9, mul_one, ← Finset.prod_subset (Finset.subset_univ Q)]
      · refine Finset.prod_congr rfl fun s hs ↦ ?_
        by_cases h10 : pos s = x
        · simp [h10, hs]
        · simp [h10, Ne.symm h10, bitSign]
      · intro s _ hs
        simp [hs, bitSign]
    rw [h7]
    simp only [positionParity, PositionParity.siteParity]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [h6 s, mul_comm]
    · rw [one_mul]
  have hshift' (z : ℂ) : ShiftsParity Γ (positionParity κ σ pos q) (bitsOf R) (z • (W₀ * SA)) :=
    fun k j hj ↦ hshift k j fun h0 ↦ hj (by
      change z * (W₀ (SA (ketL2 k)) j) = 0
      rw [hSA, signOp_ketL2, map_smul, lp.coeFn_smul, Pi.smul_apply, h0, smul_zero, mul_zero])
  -- the string on the functions that obey the Gauss law
  have hgauss (ε : F → Bool) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
      c₁ • SA (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) =
        (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
          cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ := by
    refine lp.ext (funext fun k ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, hSA, signOp_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    by_cases hk : k ∈ {k | IsSolution Γ (positionParity κ σ pos q) ε k}
    · congr 1
      have h6 := prod_sign_vertices (μ₀ := μ₀) hF A k
      rw [hA, prod_positionParity hσ, ← Finset.prod_congr rfl fun x _ ↦ hk x, hcs ε, ← hA] at h6
      change _ * (c * (edgeSign Γ (addBits ε (bitsOf R)) * _ * _)) = _ at h6
      rw [hc₁]
      linear_combination -(c * ∏ x ∈ I, σ x) * h6 + (edgeSign Γ (addBits ε (bitsOf R)) *
        edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) * (hc + c * c * hσ2)
    · rw [cut_apply_of_notMem hk, mul_zero, mul_zero]
  have he2 (ε : F → Bool) :
      (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) *
        (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) = 1 := by
    linear_combination (edgeSign Γ ε * edgeSign Γ ε) * ((∏ g ∈ Z, bitSign (ε g)) *
      ∏ g ∈ Z, bitSign (ε g)) * edgeSign_mul_self (Γ := Γ) (addBits ε (bitsOf R)) +
      ((∏ g ∈ Z, bitSign (ε g)) * ∏ g ∈ Z, bitSign (ε g)) * edgeSign_mul_self (Γ := Γ) ε +
      prod_bitSign_mul_self Z ε
  have hdress (ε : F → Bool) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
      W₀ (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) =
        (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
          (c₁ • (W₀ * SA)) (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) := by
    change _ = _ • (c₁ • W₀ (SA _))
    rw [← map_smul W₀ c₁, hgauss, map_smul, smul_smul, he2, one_smul]
  -- the sign of the adjoint of the edge operator
  have hadj : (∏ f : F, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1) = u := by
    have h6 : (∏ f : F, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1) =
        ∏ g ∈ Z, bitSign (bitsOf R g) := by
      rw [← Finset.prod_subset (Finset.subset_univ Z)]
      · exact Finset.prod_congr rfl fun g hg ↦ by
          by_cases h7 : g ∈ R <;> simp [bitsOf, hg, h7, bitSign]
      · intro g _ hg
        simp [bitsOf, hg]
    have h7 := hcs fun _ ↦ false
    have h8 := hcs (bitsOf R)
    change _ = c * (edgeSign Γ (addBits (fun _ ↦ false) (bitsOf R)) * _ * _) at h7
    change _ = c * (edgeSign Γ (addBits (bitsOf R) (bitsOf R)) * _ * _) at h8
    rw [addBits_self] at h8
    rw [addBits_comm, addBits_zero] at h7
    simp only [vertexSign_zero, Finset.prod_const_one, bitSign] at h7
    have h9 : ∏ x ∈ I, vertexSign Γ (bitsOf R) x = ∏ g ∈ Z, bitSign (bitsOf R g) := by
      rw [h8]
      simp only [Bool.false_eq_true, ite_false, Finset.prod_const_one, mul_one] at h7
      linear_combination -(∏ g ∈ Z, bitSign (bitsOf R g)) * h7
    have h3' : ∏ x ∈ I, vertexSign Γ (bitsOf R) x = ∏ x ∈ I, ((∏ s ∈ Q,
        bitSign (decide (x = pos s))) * bitSign (decide (x = x₀)) ^ Q.card) :=
      Finset.prod_congr rfl fun x _ ↦ h3 x
    rw [h6, ← h9, h3', Finset.prod_mul_distrib, hu, hJQ]
    obtain ⟨l, hl⟩ := hev
    have h10 : ∏ x ∈ I, bitSign (decide (x = x₀)) ^ Q.card = 1 := Finset.prod_eq_one fun x _ ↦ by
      rw [hl, ← two_mul, pow_mul, pow_two, bitSign_mul_self, one_pow]
    rw [h10, mul_one, Finset.prod_comm]
    have h11 : ∀ s ∈ Q, ∏ x ∈ I, bitSign (decide (x = pos s)) =
        if s ∈ vertexSites E A then (-1 : ℂ) else 1 := fun s hs ↦ by
      obtain ⟨v, rfl⟩ := hQv s hs
      have h12 : (Sum.inr v : E ⊕ V) ∈ vertexSites E A ↔ pos (.inr v) ∈ I := by
        simp [vertexSites, hA, verticesAt]
      by_cases h13 : pos (.inr v) ∈ I
      · rw [ite_eq_left (h12.2 h13), Finset.prod_eq_single_of_mem _ h13 fun x _ hx ↦ by
          simp [hx, bitSign]]
        simp [bitSign]
      · rw [ite_eq_right (h12.not.2 h13)]
        exact Finset.prod_eq_one fun x hx ↦ by
          have : x ≠ pos (.inr v) := fun h ↦ h13 (h ▸ hx)
          simp [this, bitSign]
    rw [Finset.prod_congr rfl h11, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one, Finset.filter_mem_eq_inter, Finset.inter_comm]
    generalize (vertexSites E A ∩ Q).card = l'
    induction l' with
    | zero => simp
    | succ l' ih => rw [pow_succ, ih, Nat.cast_succ, paritySign_add, paritySign_one]
  have hYb' : IsL2Bounded 𝐁 Y' 1 := hterm.isL2Bounded_adjoint
  refine ⟨I, R, Z, J, columnEnd 𝐁 W₀ (finite_column hoff hKW), Y, Y', extendL2_columnEnd,
    isL2Bounded_columnEnd.mono hW1, ⟨?_, ?_, ?_, ?_, fun ε ψ ↦ ?_, fun ε ψ ↦ ?_⟩, hterm, h1,
    fun v hv ↦ ?_, h4, h5, fun W hW hWO hWs' ↦ ?_⟩
  · rw [extendL2_columnEnd]; exact hshift
  · rw [extendL2_columnEnd]; exact hshift
  · rw [hYe]; exact hshift' _
  · rw [hYe']; exact hshift' _
  · rw [extendL2_columnEnd, hYe]; exact hdress ε ψ
  · rw [extendL2_columnEnd, hadj, extendL2_smul hYb', hYe', smul_smul,
      show u * (c₁ * u) = c₁ by linear_combination c₁ * hu2]
    exact hdress ε ψ
  · -- the vertices of the remaining string
    by_contra hne
    push Not at hne
    obtain ⟨hvS, hvQ⟩ := hne
    refine (Finset.mem_filter.1 hv).2 ?_
    have h6 : (Sum.inr v : E ⊕ V) ∈ T ↔ Odd (Q.filter fun s ↦ pos s ≤ pos (.inr v)).card := by
      rw [hT, stringSites, Finset.mem_filter, Finset.mem_compl, and_iff_right hvS]
      have h7 : (Q.filter fun s ↦ vertexRel s (.inr v)) = Q.filter fun s ↦ pos s ≤ pos (.inr v) :=
        Finset.filter_congr fun s hs ↦ by
          obtain ⟨w, rfl⟩ := hQv s hs
          change w < v ↔ _
          rcases lt_trichotomy (pos (.inr w)) (pos (.inr v)) with h8 | h8 | h8
          · exact iff_of_true (hpos _ _ h8) h8.le
          · exact absurd h8.symm (hvQ _ hs)
          · exact iff_of_false (hpos _ _ h8).not_gt h8.not_ge
      rw [h7]
    rw [h6]
    change _ ↔ v ∈ verticesAt pos I
    rw [verticesAt, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    set z := pos (.inr v) with hz
    have h7 := h2 (fun x ↦ if x = z then (-1 : ℂ) else 1) fun x ↦ by split_ifs <;> norm_num
    have h8 (B : Finset P) : ∏ x ∈ B, (if x = z then (-1 : ℂ) else 1) =
        if z ∈ B then -1 else 1 := by rw [Finset.prod_ite_eq']
    simp only [h8, upperSet, Finset.mem_filter, Finset.mem_univ, true_and] at h7
    obtain ⟨l, hl⟩ := hev
    have h9 : (if x₀ ≤ z then (-1 : ℂ) else 1) ^ Q.card = 1 := by
      rw [hl, ← two_mul, pow_mul]
      split_ifs <;> simp
    rw [h9, mul_one, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h7
    constructor
    · intro h10
      rw [h10.neg_one_pow] at h7
      by_contra h11
      rw [ite_eq_right h11] at h7
      norm_num at h7
    · intro h10
      rw [ite_eq_left h10] at h7
      by_contra h11
      rw [(Nat.not_odd_iff_even.1 h11).neg_one_pow] at h7
      norm_num at h7
  · -- the operators that commute with the operator and the strings
    have h6 : ∀ B : Finset (E ⊕ V), Commute (extendL2 𝐁 W) (signOp (parityOn 𝐩 B)) := fun B ↦ by
      set JB : Finset V := Finset.univ.filter fun v ↦ .inr v ∈ B
      have h7 : signOp (parityOn 𝐩 B) = signOp (parityOn 𝐩 (vertexSites E JB)) := by
        congr 1
        exact funext fun k ↦ parityOn_eq B JB (fun v ↦ by simp [JB]) k
      have h8 : Commute (extendL2 𝐁 W) (extendL2 𝐁 ((𝐒).jwStringOn τ JB)) := by
        have hb := isL2Bounded_jwStringOn (b := b) (Λ := Λ) (matter := matter) hF JB
        rw [Commute, SemiconjBy, ← extendL2_mul zero_le_one hW hb, ← (hWs' JB).eq,
          extendL2_mul zero_le_one hb hW]
      rw [extendL2_jwStringOn (μ₀ := μ₀) hF] at h8
      have h9 := h8.smul_right (∏ v ∈ JB, q v μ₀)
      rwa [smul_smul, prod_vacuum_mul_self hF, one_smul, ← h7] at h9
    have h7 : Commute (extendL2 𝐁 W) (W₀ * SA) := (commute_parityPart hWO h6).mul_right (h6 _)
    exact ⟨commute_of_commute_extendL2 hW hterm.isL2Bounded (by rw [hYe]; exact h7.smul_right _),
      commute_of_commute_extendL2 hW hYb' (by rw [hYe']; exact h7.smul_right _)⟩

end Dressed

end MatterSites

end YangMills

end LGT

end
