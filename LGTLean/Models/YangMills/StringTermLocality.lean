/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringTerms

/-!
# The hopping terms of an infinite lattice are local in the net of the even operators

The Jordan–Wigner string of a hop from `y` to `x` passes through the vertices between them in the
order of the vertices, and it can be long although `x` and `y` are neighbours. In the net of the
even operators on infinitely many sites (`LGT.ProductVacuum.stringNet`) the hop belongs to the
region of the link and of its two ends, and a plaquette to that of its links
(`LGT.YangMills.MatterSites.IsFermionMatter.stringCoupling_mem_stringRegion`). So the terms of the
Hamiltonian of an infinite lattice have at most four sites, and every site is in a bounded number of
them.

*Proof.* The sign `W_S` of the strings of the sites of `S` outside `S` changes under an operator of
the vertex `v` of `S` that changes the parity by the sign of the string of `v` outside `S`. So
`W_S ψ†_x U ψ_y W_S` is the hop with the parts of the strings inside `S`.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*}

/-! ### Signs as operators on the functions of finite support -/

/-- The multiplication by `(-1)^{a(x)}` on the functions of finite support. -/
def signEnd (a : (𝔼 → κ) → ZMod 2) : Module.End ℂ ((𝔼 → κ) →₀ ℂ) :=
  diagonalEnd (configBasisL2 𝔼 κ) fun x ↦ paritySign (a x)

theorem signEnd_basis (a : (𝔼 → κ) → ZMod 2) (x : 𝔼 → κ) :
    signEnd a (configBasisL2 𝔼 κ x) = paritySign (a x) • configBasisL2 𝔼 κ x :=
  diagonalEnd_basis _ _

theorem signEnd_mul (a a' : (𝔼 → κ) → ZMod 2) : signEnd a * signEnd a' = signEnd (a + a') :=
  (configBasisL2 𝔼 κ).ext fun x ↦ by
    rw [mul_apply_eq_comp, signEnd_basis, map_smul, signEnd_basis, signEnd_basis, smul_smul,
      Pi.add_apply, paritySign_add, mul_comm]

theorem signEnd_mul_self (a : (𝔼 → κ) → ZMod 2) : signEnd a * signEnd a = 1 := by
  rw [signEnd_mul]
  refine (configBasisL2 𝔼 κ).ext fun x ↦ ?_
  rw [signEnd_basis, Pi.add_apply, CharTwo.add_self_eq_zero, paritySign_zero, one_smul]
  rfl

/-- The sign as a unit. -/
def signEndUnit (a : (𝔼 → κ) → ZMod 2) : (Module.End ℂ ((𝔼 → κ) →₀ ℂ))ˣ :=
  ⟨signEnd a, signEnd a, signEnd_mul_self a, signEnd_mul_self a⟩

/-- The conjugation with a sign. -/
def signConj (a : (𝔼 → κ) → ZMod 2) :
    Module.End ℂ ((𝔼 → κ) →₀ ℂ) ≃ₐ[ℂ] Module.End ℂ ((𝔼 → κ) →₀ ℂ) :=
  conjAlgEquiv ℂ (signEndUnit a)

theorem signConj_apply (a : (𝔼 → κ) → ZMod 2) (A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :
    signConj a A = signEnd a * A * signEnd a := rfl

/-- The conjugation with a sign and the extension to bounded operators. -/
theorem signOp_mul_extendL2_mul {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C C' : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) A C) (a : (𝔼 → κ) → ZMod 2)
    (hA' : IsL2Bounded (configBasisL2 𝔼 κ) (signConj a A) C') :
    signOp a * extendL2 (configBasisL2 𝔼 κ) A * signOp a =
      extendL2 (configBasisL2 𝔼 κ) (signConj a A) := by
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [signOp_mul_mul_apply, extendL2_ketL2_apply hA, extendL2_ketL2_apply hA', signConj_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, signEnd_basis, map_smul, map_smul, signEnd,
    map_smul, Finsupp.smul_apply, repr_diagonalEnd, paritySign_add, smul_eq_mul]
  ring

/-- **An operator of the site `s`** that changes the parity `p` by one, conjugated with a sign whose
exponent changes with the parity of `s` by `g`. -/
theorem signConj_siteAction [DecidableEq 𝔼] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) {a g : (𝔼 → κ) → ZMod 2} {s : 𝔼} {p : κ → ZMod 2} {c : ZMod 2}
    (ha : ∀ k x, a (Function.update k s x) = a k + (p x + p (k s)) * g k)
    {A : Module.End ℂ M} (hA : ∀ x x', B.repr (A (B x)) x' ≠ 0 → p x' = p x + c) :
    signConj a (siteAction B s A) = siteAction B s A * signEnd fun k ↦ c * g k := by
  refine (configBasisL2 𝔼 κ).ext fun k ↦ ?_
  have h1 : ∀ k : 𝔼 → κ, siteAction B s A (configBasisL2 𝔼 κ k) =
      (B.repr (A (B (k s)))).sum fun x z ↦ z • configBasisL2 𝔼 κ (Function.update k s x) :=
    (isFactorAction_siteAction B s).apply_basis A
  rw [signConj_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, signEnd_basis,
    signEnd_basis, map_smul, map_smul, map_smul, h1, Finsupp.sum, map_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h2 := hA _ _ (Finsupp.mem_support_iff.1 hx)
  have h3 : paritySign (a k) * paritySign (a (Function.update k s x)) = paritySign (c * g k) := by
    rw [← paritySign_add, ha, h2]
    congr 1
    linear_combination CharTwo.add_self_eq_zero (a k) + g k * CharTwo.add_self_eq_zero (p (k s))
  rw [map_smul, signEnd_basis, smul_smul, smul_smul, smul_smul]
  congr 1
  linear_combination B.repr (A (B (k s))) x * h3

/-! ### The sign of the strings -/

variable [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {N : 𝔼 → Finset 𝔼}

theorem stringExponent_apply (S : Finset 𝔼) (x : 𝔼 → κ) : stringExponent p N S x =
    ∑ e' ∈ S, p e' (x e') * parityOn p (N e' \ S) x := by
  rw [stringExponent, pairExponent, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  rw [parityOn, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun e _ ↦ mul_comm _ _
  ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨⟨e', he', h.1⟩, h.2⟩, h.1⟩⟩

/-- The sign of the strings changes with the parity of a site of `S` by the sign of the string of
the site outside `S`. -/
theorem stringExponent_update {S : Finset 𝔼} {s : 𝔼} (hs : s ∈ S) (k : 𝔼 → κ) (x : κ) :
    stringExponent p N S (Function.update k s x) =
      stringExponent p N S k + (p s x + p s (k s)) * parityOn p (N s \ S) k := by
  have h1 : ∀ e', parityOn p (N e' \ S) (Function.update k s x) = parityOn p (N e' \ S) k :=
    fun e' ↦ parityOn_congr fun e he ↦ Function.update_of_ne
      (by rintro rfl; exact (Finset.mem_sdiff.1 he).2 hs) _ _
  rw [stringExponent_apply, stringExponent_apply, ← Finset.add_sum_erase _ _ hs,
    ← Finset.add_sum_erase _ _ hs, Function.update_self, h1]
  have h2 : ∑ e' ∈ S.erase s, p e' (Function.update k s x e') *
      parityOn p (N e' \ S) (Function.update k s x) =
        ∑ e' ∈ S.erase s, p e' (k e') * parityOn p (N e' \ S) k :=
    Finset.sum_congr rfl fun e' he' ↦ by
      rw [h1, Function.update_of_ne (Finset.ne_of_mem_erase he')]
  rw [h2]
  linear_combination -(parityOn p (N s \ S) k) * CharTwo.add_self_eq_zero (p s (k s))

theorem parityOn_update {S : Finset 𝔼} {s : 𝔼} (hs : s ∈ S) (k : 𝔼 → κ) (x : κ) :
    parityOn p S (Function.update k s x) = parityOn p S k + (p s x + p s (k s)) := by
  rw [parityOn, parityOn, ← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hs,
    Function.update_self, Finset.sum_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]]
  linear_combination -CharTwo.add_self_eq_zero (p s (k s))

omit [DecidableEq 𝔼] in
/-- A sign of the sites of `S` is a bounded local operator. -/
theorem isBoundedLocal_signEnd {S : Finset 𝔼} {a : (𝔼 → κ) → ZMod 2}
    (ha : ∀ x x' : 𝔼 → κ, (∀ e ∈ S, x e = x' e) → a x = a x') : IsBoundedLocal S (signEnd a) := by
  have h1 : IsL2Bounded (configBasisL2 𝔼 κ) (signEnd a) 1 :=
    isL2Bounded_diagonalEnd zero_le_one fun k ↦ (norm_paritySign _).le
  refine ⟨1, zero_le_one, h1, ?_⟩
  have h2 : extendL2 (configBasisL2 𝔼 κ) (signEnd a) = signOp a := by
    refine ext_ketL2_apply fun x y ↦ ?_
    rw [extendL2_ketL2_apply h1, signOp_ketL2, signEnd_basis, map_smul, Finsupp.smul_apply,
      lp.coeFn_smul, Pi.smul_apply, ← toL2_configBasisL2, toL2_apply]
  rw [h2]
  exact mulOp_mem_configNet _ fun x x' h ↦ by rw [ha x x' h]

/-- A contraction on a site of `S` is a bounded local operator. -/
theorem isBoundedLocal_siteAction {M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis κ ℂ M) {S : Finset 𝔼} (s : 𝔼) (hs : s ∈ S) {A : Module.End ℂ M}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) (siteAction B s A) 1) :
    IsBoundedLocal S (siteAction B s A) :=
  IsBoundedLocal.mono ⟨1, zero_le_one, hA, extendL2_siteAction_mem s hA⟩
    (Finset.singleton_subset_iff.2 hs)

/-- **A criterion for the regions of the net of the even operators.** -/
theorem extendL2_mem_stringRegion {S : Finset 𝔼} {A : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {C : ℝ}
    (hA : IsL2Bounded (configBasisL2 𝔼 κ) A C)
    (h1 : IsBoundedLocal S (signConj (stringExponent p N S) A))
    (h2 : signConj (parityOn p S) A = A) :
    extendL2 (configBasisL2 𝔼 κ) A ∈ stringRegion p N S := by
  obtain ⟨C', -, h3, h4⟩ := h1
  refine mem_stringRegion.2 ⟨by rwa [signOp_mul_extendL2_mul hA _ h3], ?_⟩
  have h5 := signOp_mul_extendL2_mul hA (parityOn p S) (C' := C) (by rwa [h2])
  rw [h2] at h5
  have h6 := signOp_mul_self (parityOn p S)
  calc _ = (signOp (parityOn p S) * extendL2 (configBasisL2 𝔼 κ) A * signOp (parityOn p S)) *
        signOp (parityOn p S) := by rw [h5]
    _ = _ := by rw [mul_assoc, h6, mul_one]

end ProductVacuum

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Strings

variable {V E κ m : Type*} [DecidableEq V] [DecidableEq E]

/-- The strings of the vertices, as sets of sites. The links have no strings. -/
def vertexStrings (E : Type*) (N : V → Finset V) : E ⊕ V → Finset (E ⊕ V) :=
  Sum.elim (fun _ ↦ ∅) fun v ↦ (N v).map Function.Embedding.inr

omit [DecidableEq V] [DecidableEq E] in
/-- Of two different vertices exactly one is in the string of the other. -/
theorem isOddOrder_vertexStrings {N : V → Finset V} (hN : ∀ v w, v ≠ w → (w ∈ N v ↔ v ∉ N w))
    (q : V → m → ℂ) (μ₀ : m) : IsOddOrder (X := fun _ : E ⊕ V ↦ κ × m) (vertexParity q μ₀)
      (inString (vertexStrings E N))
  | .inr v, .inr w, _, _, hne, _, _ => by
    simpa [inString, vertexStrings] using hN v w fun h ↦ hne (congrArg _ h)
  | .inr _, .inl _, _, _, _, _, h => absurd h zero_ne_one
  | .inl _, _, _, _, _, h, _ => absurd h zero_ne_one

theorem mem_vertexStrings_sdiff {N : V → Finset V} {S : Finset (E ⊕ V)} (v : V) :
    vertexStrings E N (.inr v) \ S =
      ((N v).filter fun w ↦ .inr w ∉ S).map Function.Embedding.inr := by
  ext s
  simp only [vertexStrings, Sum.elim_inr, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
    Function.Embedding.inr_apply]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨w, ⟨hw, h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h⟩

end Strings

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : V → Finset V}
  {μ₀ : m} (h : IsFermionMatter bm matter τ q) (hq : ∀ v, q v μ₀ = 1)

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐩" => vertexParity (E := E) (κ := κ) q μ₀

include h hq

/-- **A string is a sign.** -/
theorem jwStringOn_eq_signEnd (T : Finset V) :
    (𝐒).jwStringOn τ T = signEnd (parityOn 𝐩 (T.map Function.Embedding.inr)) := by
  refine (𝐁).ext fun k ↦ ?_
  rw [signEnd_basis, parityOn, Finset.sum_map]
  induction T using Finset.induction_on with
  | empty => rw [jwStringOn_empty, Finset.sum_empty, paritySign_zero, one_smul]; rfl
  | insert v T hv ih =>
    have h0 : (𝐒).matterEmb v (τ v) (𝐁 k) = paritySign (𝐩 (.inr v) (k (.inr v))) • 𝐁 k := by
      have h1 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
          q v a.2 • b.tensorProduct bm a := fun a ↦ by
        rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, h.string_apply,
          TensorProduct.tmul_smul]
      have h2 : (𝐒).matterEmb v (τ v) =
          siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
      rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self,
        stringValue_eq (E := E) (μ₀ := μ₀) h.string_apply h.mul_self v (k (.inr v)), hq, one_mul]
    rw [Finset.insert_eq, (𝐒).jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, ← Finset.insert_eq,
      Finset.sum_insert hv, h0, smul_smul, paritySign_add]
    congr 1
    exact mul_comm _ _

omit hq in
/-- An odd operator of a vertex, conjugated with a sign. -/
theorem signConj_matterAlg {a g : (E ⊕ V → κ × m) → ZMod 2} {v : V}
    (ha : ∀ k x, a (Function.update k (.inr v) x) =
      a k + (𝐩 (.inr v) x + 𝐩 (.inr v) (k (.inr v))) * g k)
    {A : Module.End ℂ Mm} (hA : τ v * A = -(A * τ v)) :
    signConj a (matterAlg E b bm v A) = matterAlg E b bm v A * signEnd g := by
  have h1 := signConj_siteAction (b.tensorProduct bm) (c := 1) ha
    (A := A.lTensor (Space D)) fun x x' hx ↦
      vertexParity_eq_add_one (E := E) (μ₀ := μ₀) h.string_apply h.mul_self hA hx
  simp only [one_mul] at h1
  exact h1

omit h hq [DecidableEq V] in
/-- An operator of a link, conjugated with a sign. -/
theorem signConj_linkAlg [DecidableEq V] {a g : (E ⊕ V → κ × m) → ZMod 2} {e : E}
    (ha : ∀ k x, a (Function.update k (.inl e) x) =
      a k + (𝐩 (.inl e) x + 𝐩 (.inl e) (k (.inl e))) * g k) (A : Module.End ℂ (Space D)) :
    signConj a (linkAlg V b bm e A) = linkAlg V b bm e A := by
  have h1 := signConj_siteAction (b.tensorProduct bm) (c := 0) ha
    (A := A.rTensor Mm) fun x x' _ ↦ (zero_add _).symm
  have h2 : signEnd (fun _ : E ⊕ V → κ × m ↦ (0 : ZMod 2)) = 1 :=
    (𝐁).ext fun x ↦ by rw [signEnd_basis, paritySign_zero, one_smul]; rfl
  simp only [zero_mul, h2, mul_one] at h1
  exact h1

/-- **An odd operator of a vertex of `S` with its string**, conjugated with the sign of the strings
of `S` outside `S`: the part of the string outside `S` is removed. -/
theorem signConj_string_mul {S : Finset (E ⊕ V)} {v : V} (hv : .inr v ∈ S) (hN : v ∉ N v)
    {A : Module.End ℂ Mm} (hA : τ v * A = -(A * τ v)) :
    signConj (stringExponent 𝐩 (vertexStrings E N) S)
        ((𝐒).jwStringOn τ (N v) * matterAlg E b bm v A) =
      (𝐒).jwStringOn τ ((N v).filter fun w ↦ .inr w ∈ S) * matterAlg E b bm v A := by
  have h1 : signConj (stringExponent 𝐩 (vertexStrings E N) S) ((𝐒).jwStringOn τ (N v)) =
      (𝐒).jwStringOn τ (N v) := by
    rw [h.jwStringOn_eq_signEnd hq, signConj_apply, signEnd_mul, signEnd_mul]
    congr 1
    funext k
    change stringExponent _ _ _ k + _ + stringExponent _ _ _ k = _
    linear_combination CharTwo.add_self_eq_zero (stringExponent 𝐩 (vertexStrings E N) S k)
  have h2 := h.signConj_matterAlg (b := b) (μ₀ := μ₀)
    (a := stringExponent 𝐩 (vertexStrings E N) S)
    (g := parityOn 𝐩 (vertexStrings E N (.inr v) \ S)) (stringExponent_update hv) hA
  rw [mem_vertexStrings_sdiff, ← h.jwStringOn_eq_signEnd (Λ := Λ) (b := b) hq] at h2
  have h3 : N v = (N v).filter (fun w ↦ .inr w ∈ S) ∪ (N v).filter fun w ↦ .inr w ∉ S :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have h4 : (𝐒).jwStringOn τ (N v) = (𝐒).jwStringOn τ ((N v).filter fun w ↦ .inr w ∈ S) *
      (𝐒).jwStringOn τ ((N v).filter fun w ↦ .inr w ∉ S) := by
    conv_lhs => rw [h3]
    exact (𝐒).jwStringOn_union τ (Finset.disjoint_filter_filter_not _ _ _)
  have h5 : Commute ((𝐒).jwStringOn τ ((N v).filter fun w ↦ .inr w ∉ S)) (matterAlg E b bm v A) :=
    (𝐒).commute_jwStringOn_matterEmb τ (fun h' ↦ hN (Finset.mem_filter.1 h').1) A
  rw [map_mul, h1, h2, ← h5.eq, h4, ← mul_assoc, mul_assoc ((𝐒).jwStringOn τ _),
    (𝐒).jwStringOn_mul_self τ h.mul_self, mul_one]

/-- An odd operator of a vertex of `S` changes the parity of `S`. -/
theorem signConj_parityOn_string_mul {S : Finset (E ⊕ V)} {v : V} (hv : .inr v ∈ S)
    {T : Finset V} {A : Module.End ℂ Mm} (hA : τ v * A = -(A * τ v)) :
    signConj (parityOn 𝐩 S) ((𝐒).jwStringOn τ T * matterAlg E b bm v A) =
      -((𝐒).jwStringOn τ T * matterAlg E b bm v A) := by
  have h1 : signConj (parityOn 𝐩 S) ((𝐒).jwStringOn τ T) = (𝐒).jwStringOn τ T := by
    rw [h.jwStringOn_eq_signEnd hq, signConj_apply, signEnd_mul, signEnd_mul]
    congr 1
    funext k
    change parityOn _ _ k + _ + parityOn _ _ k = _
    linear_combination CharTwo.add_self_eq_zero (parityOn 𝐩 S k)
  have h2 := h.signConj_matterAlg (b := b) (a := parityOn 𝐩 S) (g := fun _ ↦ 1)
    (fun k x ↦ by rw [parityOn_update hv, mul_one]) hA
  have h3 : signEnd (fun _ : E ⊕ V → κ × m ↦ (1 : ZMod 2)) = -1 :=
    (𝐁).ext fun x ↦ by
      rw [signEnd_basis, paritySign_one, neg_one_smul]
      rfl
  rw [map_mul, h1, h2, h3, mul_neg, mul_one, mul_neg]

/-- **A hop, conjugated with the sign of the strings outside `S`**: the parts of the strings inside
`S` remain. -/
theorem signConj_hopThrough {S : Finset (E ⊕ V)} (hN : ∀ v, v ∉ N v) {e : E} {v w : V}
    (he : .inl e ∈ S) (hv : .inr v ∈ S) (hw : .inr w ∈ S)
    (U : Matrix n n (Module.End ℂ (Space D))) :
    signConj (stringExponent 𝐩 (vertexStrings E N) S) (hopThrough b bm Λ matter τ N e v w U) =
      hopThrough b bm Λ matter τ (fun v ↦ (N v).filter fun w ↦ .inr w ∈ S) e v w U := by
  rw [hopThrough, hopThrough, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, h.signConj_string_mul hq hv (hN v) ((h.string v).anticomm_ψdag i), map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, h.signConj_string_mul hq hw (hN w) ((h.string w).anticomm_ψ j),
    signConj_linkAlg (stringExponent_update he)]

/-- A hop preserves the parity of a region that contains its ends. -/
theorem signConj_parityOn_hopThrough {S : Finset (E ⊕ V)} {e : E} {v w : V}
    (he : .inl e ∈ S) (hv : .inr v ∈ S) (hw : .inr w ∈ S)
    (U : Matrix n n (Module.End ℂ (Space D))) :
    signConj (parityOn 𝐩 S) (hopThrough b bm Λ matter τ N e v w U) =
      hopThrough b bm Λ matter τ N e v w U := by
  rw [hopThrough, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, h.signConj_parityOn_string_mul hq hv ((h.string v).anticomm_ψdag i), map_sum,
    neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, h.signConj_parityOn_string_mul hq hw ((h.string w).anticomm_ψ j), mul_neg, neg_neg,
    signConj_linkAlg (g := fun _ ↦ 1) fun k x ↦ by rw [parityOn_update he, mul_one]]

omit h hq in
/-- The entries of a Wilson line, conjugated with a sign that commutes with its links. -/
theorem signConj_wilsonLine {a : (E ⊕ V → κ × m) → ZMod 2} {S : Finset (E ⊕ V)}
    (ha : ∀ e, .inl e ∈ S → ∀ A, signConj a (linkAlg V b bm e A) = linkAlg V b bm e A) :
    ∀ {x y : V} (p : Λ.Path x y), (∀ e ∈ p.links, .inl e ∈ S) → ∀ i j : n,
      signConj a ((𝐒).wilsonLine p i j) = (𝐒).wilsonLine p i j
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [map_one _, map_zero _]
  | _, _, .forward e p, hp, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at hp
    rw [wilsonLine_forward, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, signConj_wilsonLine ha p hp.2]
      exact congrArg (· * _) (ha e hp.1 (linkU D i k))
  | _, _, .backward e p, hp, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at hp
    rw [wilsonLine_backward, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, signConj_wilsonLine ha p hp.2]
      exact congrArg (· * _) (ha e hp.1 (linkUrev D i k))

variable (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
include hU

omit h hq hU in
theorem isBoundedLocal_linkAlg {S : Finset (E ⊕ V)} {e : E} (he : .inl e ∈ S)
    {A : Module.End ℂ (Space D)} (hA : IsL2Bounded 𝐁 (linkAlg V b bm e A) 1) :
    IsBoundedLocal S (linkAlg V b bm e A) := by
  have h1 : linkAlg V b bm e A =
      siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm) := rfl
  rw [h1] at hA ⊢
  exact isBoundedLocal_siteAction _ _ he hA

omit h hq hU in
theorem isBoundedLocal_matterAlg_of_isL2Bounded {S : Finset (E ⊕ V)} {v : V} (hv : .inr v ∈ S)
    {A : Module.End ℂ Mm} (hA : IsL2Bounded 𝐁 (matterAlg E b bm v A) 1) :
    IsBoundedLocal S (matterAlg E b bm v A) := by
  have h1 : matterAlg E b bm v A =
      siteAction (b.tensorProduct bm) (.inr v) (A.lTensor (Space D)) := rfl
  rw [h1] at hA ⊢
  exact isBoundedLocal_siteAction _ _ hv hA

omit h hq hU in
/-- The entries of a unitary matrix of operators of a link are contractions. -/
theorem isL2Bounded_linkAlg_entry (e : E) {W W' : Matrix n n (Module.End ℂ (Space D))}
    (hW : ∀ i j, IsAdjoint b (W i j) (W' j i)) (h1 : W' * W = 1) (i j : n) :
    IsL2Bounded 𝐁 (linkAlg V b bm e (W i j)) 1 := by
  refine isL2Bounded_entry (W := W.map (linkAlg V b bm e)) (W' := W'.map (linkAlg V b bm e))
    (fun i j ↦ isAdjoint_linkAlg e (hW i j)) ?_ i j
  have h2 := congrArg (linkAlg V b bm e).mapMatrix h1
  rwa [map_mul, map_one] at h2

omit h hq in
/-- The link variables are bounded local operators. -/
theorem isBoundedLocal_linkU {S : Finset (E ⊕ V)} {e : E} (he : .inl e ∈ S) (i j : n) :
    IsBoundedLocal S (linkAlg V b bm e (linkU D i j)) ∧
      IsBoundedLocal S (linkAlg V b bm e (linkUrev D i j)) := by
  exact ⟨isBoundedLocal_linkAlg he (isL2Bounded_linkAlg_entry e hU.isAdjoint hU.inv_mul i j),
    isBoundedLocal_linkAlg he (isL2Bounded_linkAlg_entry e (fun i j ↦ (hU.isAdjoint j i).symm)
      hU.mul_inv i j)⟩

omit hq hU in
/-- The operators of a vertex are bounded local operators. -/
theorem isBoundedLocal_matterAlg {S : Finset (E ⊕ V)} {v : V} (hv : .inr v ∈ S) (a : n) :
    IsBoundedLocal S (matterAlg E b bm v ((matter v).ψ a)) ∧
      IsBoundedLocal S (matterAlg E b bm v ((matter v).ψdag a)) := by
  have h1 : (matter v).ψ a * (matter v).ψdag a + (matter v).ψdag a * (matter v).ψ a = 1 := by
    simpa using (h.car v).ψ_ψdag a a
  have h2 : IsAdjoint 𝐁 (matterAlg E b bm v ((matter v).ψ a))
      (matterAlg E b bm v ((matter v).ψdag a)) :=
    isAdjoint_matterAlg v ((h.unitary v).annihilation a).isAdjoint
  exact ⟨isBoundedLocal_matterAlg_of_isL2Bounded hv
      (h2.isL2Bounded_of_car (by rw [← map_mul, ← map_mul, ← map_add, h1, map_one])),
    isBoundedLocal_matterAlg_of_isL2Bounded hv (h2.symm.isL2Bounded_of_car (by
      rw [← map_mul, ← map_mul, ← map_add, add_comm, h1, map_one]))⟩

omit hU in
/-- The strings are bounded local operators. -/
theorem isBoundedLocal_jwStringOn {S : Finset (E ⊕ V)} {T : Finset V}
    (hT : ∀ w ∈ T, .inr w ∈ S) : IsBoundedLocal S ((𝐒).jwStringOn τ T) := by
  rw [h.jwStringOn_eq_signEnd hq]
  refine isBoundedLocal_signEnd fun x x' hx ↦ parityOn_congr fun e he ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 he
  exact hx _ (hT w hw)

omit hU in
/-- A hop with strings in `S` is a bounded local operator. -/
theorem isBoundedLocal_hopThrough {S : Finset (E ⊕ V)}
    (hNS : ∀ v, ∀ w ∈ N v, .inr w ∈ S) {e : E} {v w : V} (hv : .inr v ∈ S) (hw : .inr w ∈ S)
    {U : Matrix n n (Module.End ℂ (Space D))}
    (hUS : ∀ i j, IsBoundedLocal S (linkAlg V b bm e (U i j))) :
    IsBoundedLocal S (hopThrough b bm Λ matter τ N e v w U) :=
  .sum _ fun i _ ↦ ((h.isBoundedLocal_jwStringOn hq (hNS v)).mul
    (h.isBoundedLocal_matterAlg hv i).2).mul (.sum _ fun j _ ↦ (hUS i j).mul
      ((h.isBoundedLocal_jwStringOn hq (hNS w)).mul (h.isBoundedLocal_matterAlg hw j).1))

omit h hq in
/-- The entries of a Wilson line are bounded local operators. -/
theorem isBoundedLocal_wilsonLine {S : Finset (E ⊕ V)} :
    ∀ {x y : V} (p : Λ.Path x y), (∀ e ∈ p.links, .inl e ∈ S) → ∀ i j : n,
      IsBoundedLocal S ((𝐒).wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [.one, .zero]
  | _, _, .forward e p, hp, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at hp
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact .sum _ fun k _ ↦ (isBoundedLocal_linkU hU hp.1 i k).1.mul
      (isBoundedLocal_wilsonLine p hp.2 k j)
  | _, _, .backward e p, hp, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at hp
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact .sum _ fun k _ ↦ (isBoundedLocal_linkU hU hp.1 i k).2.mul
      (isBoundedLocal_wilsonLine p hp.2 k j)

/-- **The plaquettes and the hopping terms are even operators of their links and vertices**, on a
finite or infinite lattice, however long the strings are: a hop belongs to the region of its link
and the two ends. -/
theorem stringCoupling_mem_stringRegion (hN : ∀ v, v ∉ N v) (i : P ⊕ E) :
    stringCoupling b bm Λ matter τ N plaq β t i ∈
      stringRegion 𝐩 (vertexStrings E N) (fermionSites plaq i) := by
  set S := fermionSites plaq i with hS
  -- the terms, conjugated with the two signs
  have key : (IsBoundedLocal S (signConj (stringExponent 𝐩 (vertexStrings E N) S)
        (stringTerm b bm Λ matter τ N plaq i)) ∧
      signConj (parityOn 𝐩 S) (stringTerm b bm Λ matter τ N plaq i) =
        stringTerm b bm Λ matter τ N plaq i) ∧
      IsBoundedLocal S (signConj (stringExponent 𝐩 (vertexStrings E N) S)
        (stringTermAdjoint b bm Λ matter τ N plaq i)) ∧
      signConj (parityOn 𝐩 S) (stringTermAdjoint b bm Λ matter τ N plaq i) =
        stringTermAdjoint b bm Λ matter τ N plaq i := by
    have hlink : ∀ e, .inl e ∈ S → ∀ A,
        signConj (stringExponent 𝐩 (vertexStrings E N) S) (linkAlg V b bm e A) =
            linkAlg V b bm e A ∧
          signConj (parityOn 𝐩 S) (linkAlg V b bm e A) = linkAlg V b bm e A := fun e he A ↦
      ⟨signConj_linkAlg (stringExponent_update he) A,
        signConj_linkAlg (g := fun _ ↦ 1) (fun k x ↦ by rw [parityOn_update he, mul_one]) A⟩
    rcases i with p | e
    · have hloop : ∀ {x : V} (p : Λ.Path x x), (∀ e ∈ p.links, .inl e ∈ S) →
          IsBoundedLocal S (signConj (stringExponent 𝐩 (vertexStrings E N) S)
              ((𝐒).wilsonLoop p)) ∧
            signConj (parityOn 𝐩 S) ((𝐒).wilsonLoop p) = (𝐒).wilsonLoop p := fun p hp ↦ by
        have h1 : (𝐒).wilsonLoop p = ∑ i, (𝐒).wilsonLine p i i := rfl
        rw [h1, map_sum, map_sum]
        refine ⟨.sum _ fun i _ ↦ ?_, Finset.sum_congr rfl fun i _ ↦
          signConj_wilsonLine (fun e he A ↦ (hlink e he A).2) p hp i i⟩
        rw [signConj_wilsonLine (fun e he A ↦ (hlink e he A).1) p hp i i]
        exact isBoundedLocal_wilsonLine hU p hp i i
      exact ⟨hloop _ fun e he ↦ Finset.mem_map_of_mem _ he, hloop _ fun e he ↦
        Finset.mem_map_of_mem _ (by rwa [Lattice.Path.links_reverse] at he)⟩
    · have h1 : (.inr (Λ.src e) : E ⊕ V) ∈ S := by simp [hS, fermionSites, hopSites]
      have h2 : (.inr (Λ.dst e) : E ⊕ V) ∈ S := by simp [hS, fermionSites, hopSites]
      have h3 : (.inl e : E ⊕ V) ∈ S := by simp [hS, fermionSites, hopSites]
      have h5 : ∀ v, ∀ w ∈ (N v).filter fun w ↦ (.inr w : E ⊕ V) ∈ S, (.inr w : E ⊕ V) ∈ S :=
        fun v w h' ↦ (Finset.mem_filter.1 h').2
      refine ⟨⟨?_, h.signConj_parityOn_hopThrough hq h3 h1 h2 _⟩, ?_,
        h.signConj_parityOn_hopThrough hq h3 h2 h1 _⟩
      · change IsBoundedLocal S (signConj _ (hopThrough b bm Λ matter τ N e _ _ _))
        rw [h.signConj_hopThrough hq hN h3 h1 h2]
        exact h.isBoundedLocal_hopThrough hq h5 h1 h2 fun i j ↦
          (isBoundedLocal_linkU hU h3 i j).1
      · change IsBoundedLocal S (signConj _ (hopThrough b bm Λ matter τ N e _ _ _))
        rw [h.signConj_hopThrough hq hN h3 h2 h1]
        exact h.isBoundedLocal_hopThrough hq h5 h2 h1 fun i j ↦
          (isBoundedLocal_linkU hU h3 i j).2
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := key
  refine extendL2_mem_stringRegion (h.isL2Bounded_smul_stringTerm hU hN _ i) ?_ ?_
  · rw [map_add, map_smul, map_smul]
    exact (k1.smul _).add (k3.smul _)
  · rw [map_add, map_smul, map_smul, k2, k4]

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
