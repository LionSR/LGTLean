/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargedVertex
import LGTLean.Models.YangMills.StringFlux
import LGTLean.Models.YangMills.StringProjection

/-!
# The bare string of flux on a path of a finite lattice

On a path without self-intersections on a finite lattice of any dimension, the sum of the
configurations `LGT.YangMills.MatterSites.colourConfig` over the colours of the inner vertices,
with fixed colours at the two ends, is the state of a string of flux in the representation `A`
between two static charges: it is invariant under the gauge transformations at all other vertices,
and transforms like `A` at one end and like the complex conjugate of `A` at the other
(`LGT.YangMills.MatterSites.exists_pathState`). It is, up to a factor, a matrix element of the
product of the link variables along the path.

`LGT.YangMills.MatterSites.IsChargePair` is the sector of the two static charges. On the open chain
it is `LGT.YangMills.MatterSites.IsStringState`.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : V → m}
  {A : ι} {s : Fin r → E} {p : Fin (r + 1) → V}

/-! ### The sector of two static charges -/

variable (R b bm Λ matter) in
/-- **The states with a static charge `A` at `x` and its antiparticle at `y`**: they transform like
a vector `u` of `A` under the rotations at `x`, like a vector `u'` of the complex conjugate of `A`
at `y`, and they are invariant at the other vertices. -/
structure IsChargePair (A : ι) (x y : V) (u u' : d A → ℂ)
    (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) : Prop where
  fixed : ∀ v, v ≠ x → v ≠ y → ∀ h, gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ = ψ
  left : ψ ∈ TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle x g)) (R.rep A) u
  right : ψ ∈ TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle y g))
    (conjRep (R.rep A)) u'

variable (R b bm Λ matter) in
/-- The sector of two static charges as a subspace. -/
def chargePairSpace (A : ι) (x y : V) (u u' : d A → ℂ) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) where
  carrier := {ψ | IsChargePair R b bm Λ matter A x y u u' ψ}
  zero_mem' := ⟨fun _ _ _ _ ↦ map_zero _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {ψ φ} hψ hφ ↦ ⟨fun v h1 h2 h ↦ by
    rw [map_add, hψ.fixed v h1 h2 h, hφ.fixed v h1 h2 h], Submodule.add_mem _ hψ.left hφ.left,
    Submodule.add_mem _ hψ.right hφ.right⟩
  smul_mem' := fun c ψ hψ ↦ ⟨fun v h1 h2 h ↦ by rw [map_smul, hψ.fixed v h1 h2 h],
    Submodule.smul_mem _ _ hψ.left, Submodule.smul_mem _ _ hψ.right⟩

theorem isClosed_chargePairSpace {x y : V} {u u' : d A → ℂ} :
    IsClosed (chargePairSpace R b bm Λ matter A x y u u' :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) := by
  have h1 : (chargePairSpace R b bm Λ matter A x y u u' :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) =
      (⋂ v, ⋂ _ : v ≠ x, ⋂ _ : v ≠ y, ⋂ h, {ψ | gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ = ψ}) ∩
      ((TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle x g)) (R.rep A) u : Set _) ∩
        (TransformsLike (fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle y g))
          (conjRep (R.rep A)) u' : Set _)) := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.fixed, h.left, h.right⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [h1]
  exact (isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun h ↦ isClosed_eq (ContinuousLinearMap.continuous _) continuous_id).inter
      ((isClosed_transformsLike _ _ _).inter (isClosed_transformsLike _ _ _))

/-- The gauge-invariant operators preserve the sector. -/
theorem apply_mem_chargePairSpace {x y : V} {u u' : d A → ℂ}
    {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hT : ∀ g, Commute T (gaugeL2 b bm Λ matter g))
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ chargePairSpace R b bm Λ matter A x y u u') :
    T ψ ∈ chargePairSpace R b bm Λ matter A x y u u' where
  fixed v h1 h2 h := by
    rw [← mul_apply_eq_comp, ← (hT _).eq, mul_apply_eq_comp, hψ.fixed v h1 h2 h]
  left := apply_mem_transformsLike (fun _ ↦ (hT _).symm) hψ.left
  right := apply_mem_transformsLike (fun _ ↦ (hT _).symm) hψ.right

/-! ### The bare string -/

open Classical in
variable (o μ₀ μ s) in
/-- The configuration without flux and with the matter in the reference state. -/
def emptyConfig : E ⊕ V → (Σ J, d J × d J) × m
  | .inl _ => (o, μ₀)
  | .inr v => (o, μ v)

variable (o μ₀ μ s) in
/-- The configuration of the string with the colours `c` of the vertices. -/
def pathConfig (c : Fin (r + 1) → d A) : E ⊕ V → (Σ J, d J × d J) × m :=
  colourConfig μ₀ s Finset.univ (emptyConfig o μ₀ μ) c

variable (o μ₀ μ s) in
/-- **The bare string**, not normalized, with the colours `a` and `q` at the ends. -/
def pathVector (a q : d A) : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) :=
  ∑ c : Fin (r + 1) → d A with c 0 = a ∧ c (Fin.last r) = q, ketL2 (pathConfig o μ₀ μ s c)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] in
theorem isRefOn_pathConfig (hs : Function.Injective s) (c : Fin (r + 1) → d A) :
    IsRefOn o μ₀ μ A s Finset.univ (pathConfig (V := V) o μ₀ μ s c) where
  off e he h' := by
    rw [pathConfig, colourConfig_off c fun k _ h1 ↦ h' k (Sum.inl_injective h1).symm]
    rfl
  idle e he := by
    by_cases h1 : ∃ k, s k = e
    · obtain ⟨k, rfl⟩ := h1
      rw [pathConfig, colourConfig_on hs c he]
    · push Not at h1
      rw [pathConfig, colourConfig_off c fun k _ h2 ↦ h1 k (Sum.inl_injective h2).symm]
      rfl
  site v hv := rfl
  on k hk := by rw [pathConfig, colourConfig_on hs c hk]

omit [DecidableEq V] [DecidableEq E] in
theorem isRefOn_of_pathVector_ne_zero (hs : Function.Injective s) {a q : d A}
    {x : E ⊕ V → (Σ J, d J × d J) × m} (h : pathVector (V := V) o μ₀ μ s a q x ≠ 0) :
    IsRefOn o μ₀ μ A s Finset.univ x := by
  classical
  rw [pathVector, lp.coeFn_sum, Finset.sum_apply] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ketL2_apply] at hc
  have h1 : x = pathConfig o μ₀ μ s c := by_contra fun h0 ↦ hc (ite_eq_right h0)
  rw [h1]
  exact isRefOn_pathConfig hs c

omit [DecidableEq V] [DecidableEq E] in
theorem pathVector_ne_zero (hr' : 0 < r) (a q : d A) :
    pathVector (V := V) o μ₀ μ s a q ≠ 0 := by
  classical
  intro h
  let c₀ : Fin (r + 1) → d A := Function.update (fun _ ↦ a) (Fin.last r) q
  have h0 : c₀ 0 = a ∧ c₀ (Fin.last r) = q := by
    refine ⟨Function.update_of_ne (fun h ↦ ?_) _ _, Function.update_self _ _ _⟩
    have := congrArg Fin.val h
    simp at this
    omega
  let z := pathConfig (V := V) o μ₀ μ s c₀
  have h1 : (pathVector (V := V) o μ₀ μ s a q z).re = 0 := by rw [h]; rfl
  rw [pathVector, lp.coeFn_sum, Finset.sum_apply, Complex.re_sum] at h1
  have h2 : ∀ c : Fin (r + 1) → d A,
      0 ≤ (ketL2 (pathConfig (V := V) o μ₀ μ s c) z : ℂ).re := fun c ↦ by
    rw [ketL2_apply]
    split_ifs <;> simp
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ h2 c).1 h1 c₀
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
  rw [ketL2_apply, ite_eq_left rfl] at h3
  exact one_ne_zero h3

/-- Changing one value in all functions of a set that is closed under these changes. -/
private theorem sum_sum_update {S C M : Type*} [Fintype S] [DecidableEq S] [Fintype C]
    [AddCommMonoid M] (P : (S → C) → Prop) [DecidablePred P] (i : S)
    (hP : ∀ c t, P c → P (Function.update c i t)) (F : (S → C) → M) :
    ∑ c with P c, ∑ t : C, F (Function.update c i t) =
      Fintype.card C • ∑ c with P c, F c := by
  have h1 : Fintype.card C • ∑ c with P c, F c = ∑ c with P c, ∑ _t : C, F c := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_const, Finset.card_univ]
  rw [h1, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ (Function.update x.1 i x.2, x.1 i))
    (fun x ↦ (Function.update x.1 i x.2, x.1 i)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) fun x _ ↦ rfl
  all_goals simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Function.update_idem, Function.update_self, Function.update_eq_self, Prod.mk.eta] at *
  all_goals exact hP _ _ hx

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hp : IsStringPath Λ s p) (hO : IsTrivialIrrep R o.1)
  (hc : ∀ v g, ((matter v).charge g).val (bm (μ v)) = bm (μ v))

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem gaugeL2_eq_partialL2 (g : V → G) :
    gaugeL2 b bm Λ matter g = partialL2 b bm Λ matter Finset.univ g := by
  rw [partialL2, partialEnd_univ]
  rfl

include hl hr hM hb hp hO hc

/-- The rotations at an inner vertex fix the bare string. -/
theorem gaugeL2_pathVector_inner {k l : Fin r} (hkl : k.succ = l.castSucc) (h : G) (a q : d A) :
    gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h) (pathVector (V := V) o μ₀ μ s a q) =
      pathVector o μ₀ μ s a q := by
  classical
  have hs := hp.link_injective
  have hne : s k ≠ s l := fun h ↦ by
    have h1 := hs h
    subst h1
    exact absurd hkl (Fin.castSucc_lt_succ (i := k)).ne'
  -- the rows of a unitary matrix
  have hrow : ∀ α γ, ∑ t, R.rep A h α t * star (R.rep A h γ t) = if α = γ then 1 else 0 :=
    fun α γ ↦ by
      have h3 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (R.unitary A h)) α) γ
      rwa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h3
  have h1 : ∀ c : Fin (r + 1) → d A, ∑ t, gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h)
      (ketL2 (pathConfig (V := V) o μ₀ μ s (Function.update c k.succ t))) =
      ∑ t, ketL2 (pathConfig (V := V) o μ₀ μ s (Function.update c k.succ t)) := fun c ↦ by
    have hn : IsNeutralAt R bm Λ matter (p k.succ) Finset.univ {.inl (s k), .inl (s l)}
        (pathConfig (V := V) o μ₀ μ s c) :=
      (isRefOn_pathConfig hs c).toIsQuietOn.isNeutralAt hp hO hc _ fun j _ h ↦ by
        rcases h with h | h
        · rw [hkl] at h
          rw [Fin.castSucc_injective _ h]; simp
        · rw [Fin.succ_injective _ h]; simp
    have h2 : ∀ t, gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h)
        (ketL2 (pathConfig (V := V) o μ₀ μ s (Function.update c k.succ t))) =
        ∑ a', ∑ c', (R.rep A h a' t * star (R.rep A h c' t)) • ketL2 (Function.update
          (Function.update (pathConfig (V := V) o μ₀ μ s c) (.inl (s l))
            (⟨A, a', c l.succ⟩, μ₀)) (.inl (s k)) (⟨A, c k.castSucc, c'⟩, μ₀)) := fun t ↦ by
      rw [gaugeL2_eq_partialL2, pathConfig, colourConfig_update_pair hs c hkl
        (Finset.mem_univ _) (Finset.mem_univ _)]
      exact partialL2_ketL2_pair hl hr hM hb hne (Finset.mem_univ _) (Finset.mem_univ _)
        (hp.dst k)
        (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne (hp.injective h))
        (by rw [hp.src, hkl])
        (by rw [hp.dst, hkl]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h))
        hn h t (c l.succ) μ₀ (c k.castSucc) t μ₀
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hrow]
    rw [Finset.sum_eq_single α (fun γ _ hγ ↦ by rw [ite_eq_right hγ.symm, zero_smul])
      fun h ↦ (h (Finset.mem_univ α)).elim, ite_eq_left rfl, one_smul]
    exact congrArg ketL2 (colourConfig_update_pair hs c hkl (Finset.mem_univ _)
      (Finset.mem_univ _) α).symm
  have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
  have hkl' : k.succ ≠ Fin.last r := by rw [hkl]; exact (Fin.castSucc_lt_last l).ne
  have h3 := fun F ↦ sum_sum_update (M := ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))
    (fun c : Fin (r + 1) → d A ↦ c 0 = a ∧ c (Fin.last r) = q) k.succ
    (fun c t hc ↦ by
      rw [Function.update_of_ne hk0.symm, Function.update_of_ne hkl'.symm]
      exact hc) F
  have : Nonempty (d A) := ⟨a⟩
  have hN : (Fintype.card (d A) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h4 : Fintype.card (d A) • gaugeL2 b bm Λ matter (Pi.mulSingle (p k.succ) h)
      (pathVector (V := V) o μ₀ μ s a q) = Fintype.card (d A) • pathVector o μ₀ μ s a q := by
    rw [pathVector, map_sum, ← h3, ← h3 fun c ↦ ketL2 (pathConfig (V := V) o μ₀ μ s c)]
    exact Finset.sum_congr rfl fun c _ ↦ h1 c
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h4
  exact smul_right_injective _ hN h4

/-- The rotations at the first vertex. -/
theorem gaugeL2_pathVector_first (hr' : 0 < r) (h : G) (a q : d A) :
    gaugeL2 b bm Λ matter (Pi.mulSingle (p 0) h) (pathVector (V := V) o μ₀ μ s a q) =
      ∑ a', R.rep A h a' a • pathVector o μ₀ μ s a' q := by
  classical
  have hs := hp.link_injective
  let l : Fin r := ⟨0, hr'⟩
  have hl0 : l.castSucc = 0 := rfl
  have hlast : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  have hin : ∀ k : Fin r, k.succ = l.castSucc →
      (.inl (s k) : E ⊕ V) ∉ (Finset.univ : Finset (E ⊕ V)) := fun k h ↦
    absurd h (Fin.succ_ne_zero k)
  have h1 : ∀ c : Fin (r + 1) → d A, gaugeL2 b bm Λ matter (Pi.mulSingle (p 0) h)
      (ketL2 (pathConfig (V := V) o μ₀ μ s c)) =
      ∑ a', R.rep A h a' (c 0) • ketL2 (pathConfig o μ₀ μ s (Function.update c 0 a')) :=
    fun c ↦ by
    have hn : IsNeutralAt R bm Λ matter (p l.castSucc) Finset.univ {.inl (s l)}
        (pathConfig (V := V) o μ₀ μ s c) :=
      (isRefOn_pathConfig hs c).toIsQuietOn.isNeutralAt hp hO hc _ fun j hj h ↦ by
        rcases h with h | h
        · rw [Fin.castSucc_injective _ h]; simp
        · exact (hin j h hj).elim
    have h2 := partialL2_ketL2_out (K := A) hl hr hM hb (Finset.mem_univ _) (hp.src l)
      (by rw [hp.dst]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h)) hn h
      (c 0) (c l.succ) μ₀
    have h3 : ∀ t, Function.update (pathConfig (V := V) o μ₀ μ s c) (.inl (s l))
        ((⟨A, t, c l.succ⟩, μ₀) : (Σ J, d J × d J) × m) =
        pathConfig o μ₀ μ s (Function.update c 0 t) := fun t ↦
      (colourConfig_update_out hs c (Finset.mem_univ _) hin t).symm
    simp only [h3, Function.update_eq_self] at h2
    rw [gaugeL2_eq_partialL2]
    exact h2
  rw [pathVector, map_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [pathVector, Finset.smul_sum]
  refine Finset.sum_nbij' (fun c ↦ Function.update c 0 a') (fun c ↦ Function.update c 0 a)
    (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) fun c hc' ↦ ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Function.update_self _ _ _, ?_⟩
    rw [Function.update_of_ne hlast.symm]
    exact (Finset.mem_filter.1 hc').2.2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Function.update_self _ _ _, ?_⟩
    rw [Function.update_of_ne hlast.symm]
    exact (Finset.mem_filter.1 hc').2.2
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hc').2.1, Function.update_eq_self]
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hc').2.1, Function.update_eq_self]
  · rw [(Finset.mem_filter.1 hc').2.1]

/-- The rotations at the last vertex. -/
theorem gaugeL2_pathVector_last (hr' : 0 < r) (h : G) (a q : d A) :
    gaugeL2 b bm Λ matter (Pi.mulSingle (p (Fin.last r)) h) (pathVector (V := V) o μ₀ μ s a q) =
      ∑ q', star (R.rep A h q' q) • pathVector o μ₀ μ s a q' := by
  classical
  have hs := hp.link_injective
  let l : Fin r := ⟨r - 1, by omega⟩
  have hl0 : l.succ = Fin.last r := Fin.ext (by simp only [Fin.val_succ, l, Fin.val_last]; omega)
  have hlast : (0 : Fin (r + 1)) ≠ Fin.last r := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  have hout : ∀ k : Fin r, l.succ = k.castSucc →
      (.inl (s k) : E ⊕ V) ∉ (Finset.univ : Finset (E ⊕ V)) := fun k h ↦ by
    rw [hl0] at h
    exact absurd h (Fin.castSucc_lt_last k).ne'
  rw [← hl0] at hlast ⊢
  have h1 : ∀ c : Fin (r + 1) → d A, gaugeL2 b bm Λ matter (Pi.mulSingle (p l.succ) h)
      (ketL2 (pathConfig (V := V) o μ₀ μ s c)) =
      ∑ a', star (R.rep A h a' (c l.succ)) •
        ketL2 (pathConfig o μ₀ μ s (Function.update c l.succ a')) := fun c ↦ by
    have hn : IsNeutralAt R bm Λ matter (p l.succ) Finset.univ {.inl (s l)}
        (pathConfig (V := V) o μ₀ μ s c) :=
      (isRefOn_pathConfig hs c).toIsQuietOn.isNeutralAt hp hO hc _ fun j hj h ↦ by
        rcases h with h | h
        · exact (hout j h.symm hj).elim
        · rw [Fin.succ_injective _ h]; simp
    have h2 := partialL2_ketL2_in (J := A) hl hr hM hb (Finset.mem_univ _) (hp.dst l)
      (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne (hp.injective h)) hn h
      (c l.castSucc) (c l.succ) μ₀
    have h3 : ∀ t, Function.update (pathConfig (V := V) o μ₀ μ s c) (.inl (s l))
        ((⟨A, c l.castSucc, t⟩, μ₀) : (Σ J, d J × d J) × m) =
        pathConfig o μ₀ μ s (Function.update c l.succ t) := fun t ↦
      (colourConfig_update_in hs c (Finset.mem_univ _) hout t).symm
    simp only [h3, Function.update_eq_self] at h2
    rw [gaugeL2_eq_partialL2]
    exact h2
  rw [pathVector, map_sum, ← hl0]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [pathVector, Finset.smul_sum, ← hl0]
  refine Finset.sum_nbij' (fun c ↦ Function.update c l.succ a')
    (fun c ↦ Function.update c l.succ q)
    (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) (fun c hc' ↦ ?_) fun c hc' ↦ ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Function.update_self _ _ _⟩
    rw [Function.update_of_ne hlast]
    exact (Finset.mem_filter.1 hc').2.1
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Function.update_self _ _ _⟩
    rw [Function.update_of_ne hlast]
    exact (Finset.mem_filter.1 hc').2.1
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hc').2.2, Function.update_eq_self]
  · rw [Function.update_idem, ← (Finset.mem_filter.1 hc').2.2, Function.update_eq_self]
  · rw [(Finset.mem_filter.1 hc').2.2]

/-- The rotations at a vertex that is not on the string. -/
theorem gaugeL2_pathVector_outer {v : V} (hv : ∀ i, p i ≠ v) (h : G) (a q : d A) :
    gaugeL2 b bm Λ matter (Pi.mulSingle v h) (pathVector (V := V) o μ₀ μ s a q) =
      pathVector o μ₀ μ s a q := by
  have hs := hp.link_injective
  rw [pathVector, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hR := isRefOn_pathConfig (V := V) (o := o) (μ₀ := μ₀) (μ := μ) hs c
  rw [gaugeL2_eq_partialL2]
  refine partialL2_ketL2_neutral hl hr hM hb ⟨fun e he _ hve ↦ ?_, fun hv' h ↦ ?_⟩ h
  · rw [hR.off e he fun k hk ↦ ?_]
    · exact hO
    · rw [← hk, hp.src, hp.dst] at hve
      exact hve.elim (hv _) (hv _)
  · rw [hR.site v hv']
    exact hc v h

/-- **The bare string is in the sector of the static charges.** -/
theorem isChargePair_pathVector (hr' : 0 < r) (a q : d A) :
    IsChargePair R b bm Λ matter A (p 0) (p (Fin.last r)) (Pi.single a 1) (Pi.single q 1)
      (pathVector o μ₀ μ s a q) where
  fixed v h1 h2 h := by
    by_cases h3 : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := h3
      have hi0 : i ≠ 0 := fun h ↦ h1 (by rw [h])
      have hil : i ≠ Fin.last r := fun h ↦ h2 (by rw [h])
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi0
      obtain ⟨l, hl'⟩ := Fin.exists_castSucc_eq.2 hil
      exact gaugeL2_pathVector_inner hl hr hM hb hp hO hc hl'.symm h a q
    · push Not at h3
      exact gaugeL2_pathVector_outer hl hr hM hb hp hO hc h3 h a q
  left := fun w hw ↦ by
    have h2 : ∀ a', ∑ g ∈ w.support, w g * R.rep A g a' a = 0 := fun a' ↦ by
      have h3 := congrFun hw a'
      simpa [Finsupp.sum, Finset.sum_apply] using h3
    simp only [Finsupp.sum, gaugeL2_pathVector_first hl hr hM hb hp hO hc hr', Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2, zero_smul, Finset.sum_const_zero]
  right := fun w hw ↦ by
    have h2 : ∀ q', ∑ g ∈ w.support, w g * star (R.rep A g q' q) = 0 := fun q' ↦ by
      have h3 := congrFun hw q'
      simpa [Finsupp.sum, Finset.sum_apply, conjRep] using h3
    simp only [Finsupp.sum, gaugeL2_pathVector_last hl hr hM hb hp hO hc hr', Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2, zero_smul, Finset.sum_const_zero]

/-- **A unit vector with a string of flux exists** in the sector of the static charges. -/
theorem exists_pathState (hr' : 0 < r) (a q : d A) :
    ∃ Ω : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m), ‖Ω‖ = 1 ∧
      IsChargePair R b bm Λ matter A (p 0) (p (Fin.last r)) (Pi.single a 1) (Pi.single q 1) Ω ∧
      ∀ x, Ω x ≠ 0 → IsRefOn o μ₀ μ A s Finset.univ x := by
  set Ψ := pathVector (V := V) o μ₀ μ s a q with hΨ
  have h0 : ‖Ψ‖ ≠ 0 := norm_ne_zero_iff.2 (pathVector_ne_zero hr' a q)
  have h1 : Ψ ∈ chargePairSpace R b bm Λ matter A (p 0) (p (Fin.last r)) (Pi.single a 1)
      (Pi.single q 1) := isChargePair_pathVector hl hr hM hb hp hO hc hr' a q
  refine ⟨((‖Ψ‖⁻¹ : ℝ) : ℂ) • Ψ, ?_, Submodule.smul_mem _ _ h1, fun x hx ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    exact isRefOn_of_pathVector_ne_zero hp.link_injective (right_ne_zero_of_mul hx)

end MatterSites

end YangMills

end LGT

end
