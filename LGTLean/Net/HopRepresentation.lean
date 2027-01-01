/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Hops on a chain and their commutators

Operators `T_v` that move a particle from the vertex `v + 1` to the vertex `v` of a chain with `m`
vertices, with their adjoints `T_v†` and the numbers `n_v` of the particles, such that

`[T_v, T_w†] = δ_{vw} (n_v - n_{v+1})`, `[n_u, T_v†] = (δ_{u,v+1} - δ_{u,v}) T_v†`

(`LGT.IsHopRep`). These are relations of the Lie algebra `gl_m`; the Serre relations are not used.

* `LGT.IsHopRep.le_of_killed`: a subspace that is stable under the `T_v†` and contains all vectors
  that the `T_v` annihilate is the whole space.
* `LGT.exists_isometry`: two such representations with vectors `Ω` that the `T_v`
  annihilate, with the same numbers, are unitarily equivalent on the spaces that the `T_v†` generate
  from `Ω`. The reason is that the inner products of the vectors `T_{v_1}† ⋯ T_{v_j}† Ω` follow from
  the relations.

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace LGT

noncomputable section

variable {κ κ' M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {b : Module.Basis κ ℂ M} {b' : Module.Basis κ' ℂ M'}

/-- **Hops on a chain with `m` vertices**: `T v` moves a particle from `v + 1` to `v`, `R v` is the
adjoint, and `n v` the number of the particles at `v`. -/
structure IsHopRep (b : Module.Basis κ ℂ M) (m : ℕ) (T R n : ℕ → Module.End ℂ M) : Prop where
  adjoint : ∀ v, v + 1 < m → IsAdjoint b (T v) (R v)
  number_adjoint : ∀ u, IsAdjoint b (n u) (n u)
  commutator : ∀ v w, v + 1 < m → w + 1 < m →
    T v * R w = R w * T v + if v = w then n v - n (v + 1) else 0
  number : ∀ u v, v + 1 < m →
    n u * R v = R v * n u + ((if u = v + 1 then 1 else 0) - if u = v then 1 else 0 : ℂ) • R v

variable {m m' : ℕ} {T R n : ℕ → Module.End ℂ M} {T' R' n' : ℕ → Module.End ℂ M'}

theorem IsHopRep.mono (h : IsHopRep b m T R n) (hm : m' ≤ m) : IsHopRep b m' T R n where
  adjoint v hv := h.adjoint v (by omega)
  number_adjoint := h.number_adjoint
  commutator v w hv hw := h.commutator v w (by omega) (by omega)
  number u v hv := h.number u v (by omega)

/-- The first moment of the positions. -/
def firstMoment (m : ℕ) (n : ℕ → Module.End ℂ M) : Module.End ℂ M :=
  ∑ u ∈ Finset.range m, (u : ℂ) • n u

theorem IsHopRep.firstMoment_mul (h : IsHopRep b m T R n) {v : ℕ} (hv : v + 1 < m) :
    firstMoment m n * R v = R v * firstMoment m n + R v := by
  rw [firstMoment, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ u ∈ Finset.range m, (u : ℂ) • n u * R v = R v * (u : ℂ) • n u +
      ((if u = v + 1 then (u : ℂ) else 0) - if u = v then (u : ℂ) else 0) • R v := fun u _ ↦ by
    rw [smul_mul_assoc, h.number u v hv, smul_add, mul_smul_comm, smul_smul]
    congr 2
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hv),
    ite_eq_left (Finset.mem_range.2 (by omega))]
  push_cast
  rw [add_sub_cancel_left, one_smul]

theorem IsHopRep.isAdjoint_firstMoment (h : IsHopRep b m T R n) :
    IsAdjoint b (firstMoment m n) (firstMoment m n) := by
  refine IsAdjoint.sum _ fun u _ ↦ ?_
  have h1 := (h.number_adjoint u).smul (u : ℂ)
  rwa [Complex.star_def, Complex.conj_natCast] at h1

/-- `T_v` lowers the first moment by one. -/
theorem IsHopRep.mul_firstMoment (h : IsHopRep b m T R n) {v : ℕ} (hv : v + 1 < m) (x : M) :
    firstMoment m n (T v x) = T v (firstMoment m n x) - T v x := by
  have hD := h.isAdjoint_firstMoment
  refine sub_eq_zero.1 ((basisInner_self_eq_zero_iff b).1 ?_)
  generalize hy : firstMoment m n (T v x) - (T v (firstMoment m n x) - T v x) = y
  have h1 := LinearMap.congr_fun (h.firstMoment_mul hv) y
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at h1
  nth_rw 1 [← hy]
  have e1 : basisInner b (firstMoment m n (T v x)) y =
      basisInner b x (R v (firstMoment m n y)) := by
    rw [hD, h.adjoint v hv]
  have e2 : basisInner b (T v (firstMoment m n x)) y =
      basisInner b x (firstMoment m n (R v y)) := by
    rw [h.adjoint v hv, hD]
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, e1, e2, h1, map_add,
    h.adjoint v hv]
  ring

/-- **The vectors that the hops annihilate generate everything**: a subspace `W` of `S` that is
stable under the `R_v` and the numbers, and contains the vectors of `S` that all `T_v` annihilate,
is equal to `S`. -/
theorem IsHopRep.le_of_killed (h : IsHopRep b m T R n) {S W : Submodule ℂ M}
    [FiniteDimensional ℂ S] (hWS : W ≤ S) (hST : ∀ v, v + 1 < m → ∀ x ∈ S, T v x ∈ S)
    (hSn : ∀ u, ∀ x ∈ S, n u x ∈ S) (hWR : ∀ v, v + 1 < m → ∀ x ∈ W, R v x ∈ W)
    (hWn : ∀ u, ∀ x ∈ W, n u x ∈ W)
    (hkill : ∀ x ∈ S, (∀ v, v + 1 < m → T v x = 0) → x ∈ W) : S ≤ W := by
  -- the orthogonal complement of `W` in `S`
  let U : Submodule ℂ M :=
    { carrier := {x | x ∈ S ∧ ∀ w ∈ W, basisInner b w x = 0}
      add_mem' := fun ⟨h1, h2⟩ ⟨g1, g2⟩ ↦ ⟨add_mem h1 g1, fun w hw ↦ by
        rw [map_add, h2 w hw, g2 w hw, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun w _ ↦ map_zero _⟩
      smul_mem' := fun c x ⟨h1, h2⟩ ↦ ⟨S.smul_mem c h1, fun w hw ↦ by
        rw [map_smul, h2 w hw, smul_zero]⟩ }
  have hUS : U ≤ S := fun x hx ↦ hx.1
  have hDW : ∀ x ∈ W, firstMoment m n x ∈ W := fun x hx ↦ by
    rw [firstMoment, LinearMap.sum_apply]
    exact W.sum_mem fun u _ ↦ W.smul_mem _ (hWn u x hx)
  have hUT : ∀ v, v + 1 < m → ∀ x ∈ U, T v x ∈ U := fun v hv x hx ↦
    ⟨hST v hv x hx.1, fun w hw ↦ by rw [← (h.adjoint v hv).symm, hx.2 _ (hWR v hv w hw)]⟩
  have hUD : ∀ x ∈ U, firstMoment m n x ∈ U := fun x hx ↦ by
    refine ⟨?_, fun w hw ↦ by rw [← h.isAdjoint_firstMoment, hx.2 _ (hDW w hw)]⟩
    rw [firstMoment, LinearMap.sum_apply]
    exact S.sum_mem fun u _ ↦ S.smul_mem _ (hSn u x hx.1)
  have hU : U = ⊥ := by
    by_contra hU
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
    have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUS
    set D : Module.End ℂ U := (firstMoment m n).restrict hUD with hD
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue D
    obtain ⟨μ, hμ, hmin⟩ := Set.exists_min_image {μ | D.HasEigenvalue μ} Complex.re
      (Module.End.finite_hasEigenvalue D) ⟨μ₀, hμ₀⟩
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx1 : firstMoment m n x.val = μ • x.val := congrArg Subtype.val hx.apply_eq_smul
    have hx0 : x.val ≠ 0 := fun h0 ↦ hx.2 (Subtype.ext h0)
    refine hx0 ((basisInner_self_eq_zero_iff b).1 (x.property.2 _ (hkill _ x.property.1
      fun v hv ↦ ?_)))
    by_contra h0
    have h1 : D ⟨T v x, hUT v hv _ x.property⟩ = (μ - 1) • ⟨T v x, hUT v hv _ x.property⟩ := by
      refine Subtype.ext ?_
      change firstMoment m n (T v x) = (μ - 1) • T v x
      rw [h.mul_firstMoment hv, hx1, map_smul, sub_smul, one_smul]
    have h2 := hmin (μ - 1) (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 h1, fun h2 ↦ h0 (congrArg Subtype.val h2)⟩)
    simp at h2
    linarith
  -- the dimensions agree
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWS
  let B := Module.finBasis ℂ W
  let L : S →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    LinearMap.pi fun i ↦ (basisInner b (B i).val).comp S.subtype
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx ↦ Subtype.ext ?_
    have h1 : x.val ∈ U := by
      refine ⟨x.property, fun w hw ↦ ?_⟩
      have h2 : (⟨w, hw⟩ : W) = ∑ i, B.repr ⟨w, hw⟩ i • B i := (B.sum_repr _).symm
      have h3 : w = ∑ i, B.repr ⟨w, hw⟩ i • (B i).val := by
        have h4 := congrArg W.subtype h2
        rw [map_sum] at h4
        simpa only [map_smul, Submodule.subtype_apply] using h4
      rw [h3, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smulₛₗ, LinearMap.smul_apply, show basisInner b (B i).val x.val = 0 from
        congrFun hx i, smul_zero]
    rw [hU] at h1
    exact h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  rw [Module.finrank_fin_fun] at h1
  exact (Submodule.eq_of_le_of_finrank_le hWS h1).ge

/-! ### The vectors generated from one vector -/

/-- The links of a chain with `m` vertices. -/
abbrev Link (m : ℕ) : Type := {v : ℕ // v + 1 < m}

/-- A vector `Ω` of norm one that all `T_v` annihilate, with the numbers `c`. -/
structure IsTop (b : Module.Basis κ ℂ M) (m : ℕ) (T n : ℕ → Module.End ℂ M) (c : ℕ → ℂ) (Ω : M) :
    Prop where
  inner : basisInner b Ω Ω = 1
  killed : ∀ v, v + 1 < m → T v Ω = 0
  number : ∀ u, n u Ω = c u • Ω

/-- The vector `R_{v_1} ⋯ R_{v_j} Ω`. -/
def word (R : ℕ → Module.End ℂ M) (Ω : M) (l : List (Link m)) : M :=
  l.foldr (fun v x ↦ R v.val x) Ω

/-- The linear combinations of the words. -/
def words (R : ℕ → Module.End ℂ M) (Ω : M) : (List (Link m) →₀ ℂ) →ₗ[ℂ] M :=
  Finsupp.linearCombination ℂ (word R Ω)

/-- The hop `R_v` on the combinations of words. -/
def consWord (v : Link m) : (List (Link m) →₀ ℂ) →ₗ[ℂ] (List (Link m) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (List.cons v)

/-- The numbers on the words. -/
def weightWord (c : ℕ → ℂ) (u : ℕ) (l : List (Link m)) : ℂ :=
  l.foldr (fun v x ↦ x + ((if u = v.val + 1 then 1 else 0) - if u = v.val then 1 else 0)) (c u)

/-- The hop `T_v` on the words. -/
def removeWord (c : ℕ → ℂ) (v : Link m) : List (Link m) → (List (Link m) →₀ ℂ)
  | [] => 0
  | w :: l => consWord w (removeWord c v l) + if v = w then
      Finsupp.single l (weightWord c v.val l - weightWord c (v.val + 1) l) else 0

variable {c : ℕ → ℂ} {Ω : M} {Ω' : M'}

theorem words_single (l : List (Link m)) (a : ℂ) :
    words R Ω (Finsupp.single l a) = a • word R Ω l := by
  rw [words, Finsupp.linearCombination_single]

theorem words_consWord (v : Link m) (p : List (Link m) →₀ ℂ) :
    words R Ω (consWord v p) = R v.val (words R Ω p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single l a =>
    rw [consWord, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, words_single, words_single,
      map_smul]
    rfl

section

variable (h : IsHopRep b m T R n) (hΩ : IsTop b m T n c Ω)
include h hΩ

theorem number_word (u : ℕ) (l : List (Link m)) :
    n u (word R Ω l) = weightWord c u l • word R Ω l := by
  induction l with
  | nil => exact hΩ.number u
  | cons v l ih =>
    change n u (R v.val (word R Ω l)) = weightWord c u (v :: l) • R v.val (word R Ω l)
    rw [← mul_apply_eq_comp, h.number u v.val v.property, LinearMap.add_apply,
      mul_apply_eq_comp, ih, map_smul, LinearMap.smul_apply, ← add_smul]
    rfl

theorem hop_word (v : Link m) (l : List (Link m)) :
    T v.val (word R Ω l) = words R Ω (removeWord c v l) := by
  induction l with
  | nil => rw [removeWord, map_zero]; exact hΩ.killed v.val v.property
  | cons w l ih =>
    change T v.val (R w.val (word R Ω l)) = _
    rw [← mul_apply_eq_comp, h.commutator _ _ v.property w.property, LinearMap.add_apply,
      mul_apply_eq_comp, ih, removeWord, map_add, words_consWord]
    congr 1
    by_cases hvw : v = w
    · rw [ite_eq_left (congrArg Subtype.val hvw), ite_eq_left hvw, words_single,
        LinearMap.sub_apply, number_word h hΩ, number_word h hΩ, sub_smul]
    · rw [ite_eq_right (fun h' ↦ hvw (Subtype.ext h')), ite_eq_right hvw, map_zero,
        LinearMap.zero_apply]

/-- `T_v` on the combinations of words. -/
theorem hop_words (v : Link m) (p : List (Link m) →₀ ℂ) :
    T v.val (words R Ω p) = words R Ω (Finsupp.linearCombination ℂ (removeWord c v) p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single l a =>
    rw [words_single, map_smul, hop_word h hΩ, Finsupp.linearCombination_single, map_smul]

theorem number_words (u : ℕ) (p : List (Link m) →₀ ℂ) :
    n u (words R Ω p) = words R Ω (Finsupp.linearCombination ℂ
      (fun l ↦ Finsupp.single l (weightWord c u l)) p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single l a =>
    rw [words_single, map_smul, number_word h hΩ, Finsupp.linearCombination_single, map_smul,
      words_single]

/-- **The inner products of the words follow from the relations.** -/
theorem basisInner_words (h' : IsHopRep b' m T' R' n') (hΩ' : IsTop b' m T' n' c Ω')
    (p q : List (Link m) →₀ ℂ) :
    basisInner b (words R Ω p) (words R Ω q) = basisInner b' (words R' Ω' p) (words R' Ω' q) := by
  have key : ∀ (l : List (Link m)) (q : List (Link m) →₀ ℂ),
      basisInner b (word R Ω l) (words R Ω q) = basisInner b' (word R' Ω' l) (words R' Ω' q) := by
    intro l
    induction l with
    | nil =>
      intro q
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
      | single l a =>
        rw [words_single, words_single, map_smul, map_smul]
        congr 1
        rcases l with _ | ⟨v, l⟩
        · exact hΩ.inner.trans hΩ'.inner.symm
        · change basisInner b Ω (R v.val (word R Ω l)) =
            basisInner b' Ω' (R' v.val (word R' Ω' l))
          rw [← h.adjoint _ v.property, ← h'.adjoint _ v.property, hΩ.killed _ v.property,
            hΩ'.killed _ v.property]
          simp
    | cons v l ih =>
      intro q
      change basisInner b (R v.val (word R Ω l)) _ = basisInner b' (R' v.val (word R' Ω' l)) _
      rw [(h.adjoint _ v.property).symm, (h'.adjoint _ v.property).symm, hop_words h hΩ,
        hop_words h' hΩ', ih]
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | single l a =>
    rw [words_single, words_single, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply,
      LinearMap.smul_apply, key]

/-- **Two representations with the same numbers of the top vector are equivalent.** If the words
of the second one span the space, there is a linear isometry `U` from it to the first one that
intertwines the hops and the numbers, with the span of the words as its range. -/
theorem exists_isometry (h' : IsHopRep b' m T' R' n') (hΩ' : IsTop b' m T' n' c Ω')
    (hsurj : LinearMap.range (words (m := m) R' Ω') = ⊤) :
    ∃ U : M' →ₗ[ℂ] M, (∀ x y, basisInner b (U x) (U y) = basisInner b' x y) ∧
      (∀ v, v + 1 < m → ∀ x, U (R' v x) = R v (U x)) ∧
      (∀ v, v + 1 < m → ∀ x, U (T' v x) = T v (U x)) ∧ (∀ u x, U (n' u x) = n u (U x)) ∧
      U Ω' = Ω ∧ LinearMap.range U = LinearMap.range (words (m := m) R Ω) := by
  have hinner := basisInner_words h hΩ h' hΩ'
  obtain ⟨g, hg⟩ := (words (m := m) R' Ω').exists_rightInverse_of_surjective hsurj
  have hg' : ∀ x, words R' Ω' (g x) = x := fun x ↦ LinearMap.congr_fun hg x
  -- combinations with the same image in the second space have the same image in the first
  have hker : ∀ p q, words R' Ω' p = words R' Ω' q → words R Ω p = words R Ω q := fun p q hpq ↦ by
    refine sub_eq_zero.1 ((basisInner_self_eq_zero_iff b).1 ?_)
    rw [← map_sub, hinner, map_sub, hpq, sub_self]
    simp
  have hU : ∀ p, words R Ω (g (words R' Ω' p)) = words R Ω p := fun p ↦ hker _ _ (hg' _)
  refine ⟨words R Ω ∘ₗ g, fun x y ↦ ?_, fun v hv x ↦ ?_, fun v hv x ↦ ?_, fun u x ↦ ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hinner, hg', hg']
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    nth_rw 1 [← hg' x]
    rw [← words_consWord ⟨v, hv⟩, hU, words_consWord]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    nth_rw 1 [← hg' x]
    rw [hop_words h' hΩ' ⟨v, hv⟩, hU, ← hop_words h hΩ ⟨v, hv⟩]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    nth_rw 1 [← hg' x]
    rw [number_words h' hΩ', hU, ← number_words h hΩ]
  · have h1 : words R' Ω' (Finsupp.single ([] : List (Link m)) 1) = Ω' := by
      rw [words_single, one_smul]
      rfl
    rw [LinearMap.comp_apply, ← h1, hU, words_single, one_smul]
    rfl
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨words R' Ω' p, hU p⟩

omit h hΩ in
/-- The span of the words is stable under the reversed hops. -/
theorem range_words_stable (v : Link m) {x : M} (hx : x ∈ LinearMap.range (words (m := m) R Ω)) :
    R v.val x ∈ LinearMap.range (words (m := m) R Ω) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨_, words_consWord v p⟩

end

end

end LGT
