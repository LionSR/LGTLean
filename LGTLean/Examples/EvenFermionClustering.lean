/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionClustering
import LGTLean.Gauge.Baryon
import LGTLean.Models.YangMills.EvenFermionNet

/-!
# Exponential clustering with fermions for every compact matrix group

Let `H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **canonical fermions** on a finite lattice of any shape
and dimension, on the untruncated link spaces, written with the Jordan–Wigner strings of an order of
the vertices. Let `Ω` be a ground state with a gap `Δ` **on the gauge-invariant states**. **There is
no condition on the group**: `SU(N)` with odd `N`, such as `SU(3)`, is included.

For even operators `B` and `X` of the links and fermions in `Y` and `Z`
(`LGT.YangMills.MatterSites.evenNet`), `B` gauge invariant,

`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ ℓ}`

(`LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`), where `ℓ` is the distance of `Z` from
`Y` in steps of one term. `C` and `κ₀ > 0` depend on `Δ`, on the bound of the couplings `β_p`, `t_e`
and on the number of terms at a site and of sites of a term. They do not depend on the lattice, the
order of the vertices, the masses and the electric couplings. **The gap is a hypothesis.**

The strings are not removed: the even operators of disjoint regions commute, strings included, and
the proof uses only this. Examples of gauge-invariant even operators:

* the mesons `ψ†_x U(p) ψ_y` (`LGT.YangMills.MatterSites.IsFermionMatter.fermionMeson_mem_evenNet`),
  whose correlations decay
  (`LGT.YangMills.IsLinkBasis.exists_evenFermionMeson_correlation_le`);
* the Wilson loops (`LGT.YangMills.MatterSites.IsFermionMatter.wilsonLoop_mem_evenNet`);
* for matrices of determinant one, the pairs `B†_x B_y` of a baryon and an antibaryon
  (`LGT.YangMills.MatterSites.IsFermionMatter.baryonPair_mem_evenNet`), whose correlations decay
  (`LGT.YangMills.IsLinkBasis.exists_baryonPair_correlation_le`).

The theorem concerns the correlation of one pair with another pair far away. The correlation `⟨B†_x
B_y⟩` of a single baryon and a single antibaryon at a large distance, odd operators for an odd
number of colours, is in `LGTLean/Examples/OddFermionClustering.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Products of an even number of odd operators -/

section EvenProducts

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)]
  {o : Config X} {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis (Config X) ℂ M}
  {σ : ExchangeFactor o} {p : ∀ e, X e → ZMod 2} {S : Finset E}

omit [DecidableEq E] in
/-- **A product of an even number of odd local operators is local.** -/
theorem ProductVacuum.list_prod_mem_localAlgebra : ∀ l : List (Module.End ℂ M),
    (∀ A ∈ l, IsOddLocal b p σ S A) → Even l.length → l.prod ∈ localAlgebra b σ S
  | [], _, _ => one_mem _
  | [_], _, h => by simp at h
  | A :: A' :: l, h, hl => by
    have h1 := (h A (by simp)).mul_mul_mem (one_mem _) (h A' (by simp))
    rw [mul_one] at h1
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    refine mul_mem h1 (list_prod_mem_localAlgebra l (fun B hB ↦ h B (by simp [hB])) ?_)
    simpa [Nat.even_add_one] using hl

/-- An element that anticommutes with every factor commutes with a product of an even number of
factors. -/
theorem commute_list_prod_of_even {A : Type*} [Ring A] {a : A} : ∀ l : List A,
    (∀ b ∈ l, a * b = -(b * a)) → Even l.length → Commute a l.prod
  | [], _, _ => Commute.one_right _
  | [_], _, h => by simp at h
  | b :: b' :: l, h, hl => by
    have h1 : Commute a (b * b') := by
      rw [Commute, SemiconjBy, ← mul_assoc, h b (by simp), neg_mul, mul_assoc, h b' (by simp),
        mul_neg, neg_neg, mul_assoc]
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    refine h1.mul_right (commute_list_prod_of_even l (fun c hc ↦ h c (by simp [hc])) ?_)
    simpa [Nat.even_add_one] using hl

end EvenProducts

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {f : κ → ℕ} {o : κ} {μ₀ : m}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

variable (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (r : V ↪ ℕ)

include h hU

/-! ### Mesons and Wilson loops -/

theorem norm_fermionMeson_le {x y : V} (p : Λ.Path x y) :
    ‖fermionMeson b bm Λ matter τ r p‖ ≤ Fintype.card n := by
  let _ := rankOrder r
  exact norm_extendL2_le (Nat.cast_nonneg _) ((h.isUnitary hU).isL2Bounded_fermionHopping p)

/-- **A meson is an even operator on its two ends and the links of its path**, whatever the order
of the vertices. -/
theorem fermionMeson_mem_evenNet [Nonempty κ] {x y : V} (p : Λ.Path x y) :
    fermionMeson b bm Λ matter τ r p ∈ (evenNet (E := E) κ q μ₀ r).region (mesonSites p) := by
  classical
  let _ := rankOrder r
  refine h.extendL2_mem_evenNet (b := b) (Λ := Λ) r (Classical.arbitrary κ)
    ((h.isUnitary hU).isL2Bounded_fermionHopping p) ?_
    (commute_jwStringOn_fermionHopping h.string p)
  exact fermionHopping_mem_localAlgebra h.string_apply h.mul_self h.string p
    (by simp [mesonSites]) (by simp [mesonSites]) fun e he ↦ by simp [mesonSites, he]

/-- **A Wilson loop is an even operator on its links.** -/
theorem wilsonLoop_mem_evenNet [Nonempty κ] {x : V} (p : Λ.Path x x) :
    extendL2 𝐁 ((𝐒).wilsonLoop p) ∈
      (evenNet (E := E) κ q μ₀ r).region (p.links.map Function.Embedding.inl) := by
  classical
  let _ := rankOrder r
  exact h.extendL2_mem_evenNet (b := b) (Λ := Λ) r (Classical.arbitrary κ)
    ((h.isUnitary hU).isL2Bounded_wilsonLoop p)
    (wilsonLoop_mem_localAlgebra p fun e he ↦ Finset.mem_map_of_mem _ he)
    (commute_jwStringOn_wilsonLoop p)

omit h hU in
/-- The signs of the idle factors commute with the products of link and matter operators. -/
theorem idle_mem (s : E ⊕ V) :
    (∀ e A, linkAlg V b bm e A ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s}) ∧
      ∀ v A, matterAlg E b bm v A ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := by
  obtain ⟨h1, h2⟩ := MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
  exact ⟨fun e A ↦ (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact (h1 e A).eq),
    fun v A ↦ (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact (h2 v A).eq)⟩

omit h hU in
theorem idle_string_mem (s : E ⊕ V) (I : Finset V) :
    (𝐒).jwStringOn τ I ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} :=
  (Subalgebra.mem_centralizer_iff ℂ).2 (by
    rintro _ rfl
    exact (Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s).2 v _ :
        Commute (idleSign b bm o μ₀ s) ((𝐒).jwStringOn τ I)).eq)

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))

include hl hr

/-- **The mesons are gauge invariant.** -/
theorem isPhysicalOperator_fermionMeson {x y : V} (p : Λ.Path x y) :
    IsPhysicalOperator b bm Λ matter o μ₀ (fermionMeson b bm Λ matter τ r p) := by
  let _ := rankOrder r
  refine isPhysicalOperator_extendL2 hl hr h.unitary
    ((h.isUnitary hU).isL2Bounded_fermionHopping p)
    (fun g ↦ (𝐒).conj_gauge_fermionHopping (fun v ↦ (h.string v).mem_invariants) g p) fun s ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 (sum_mem fun _ _ ↦ mul_mem
      (mul_mem (idle_string_mem s _) ((idle_mem s).2 _ _)) (sum_mem fun _ _ ↦
        mul_mem (wilsonLine_mem (idle_mem s).1 p _ _)
          (mul_mem (idle_string_mem s _) ((idle_mem s).2 _ _)))) _ rfl

/-- **The Wilson loops are gauge invariant.** -/
theorem isPhysicalOperator_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsPhysicalOperator b bm Λ matter o μ₀ (extendL2 𝐁 ((𝐒).wilsonLoop p)) :=
  isPhysicalOperator_extendL2 hl hr h.unitary ((h.isUnitary hU).isL2Bounded_wilsonLoop p)
    (fun g ↦ (𝐒).conj_gauge_wilsonLoop g p) fun s ↦
    (Subalgebra.mem_centralizer_iff ℂ).1
      (sum_mem fun _ _ ↦ wilsonLine_mem (idle_mem s).1 p _ _) _ rfl

end IsFermionMatter

/-! ### Baryons -/

section Baryon

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ)

/-- **A baryon at `x` and an antibaryon at `y`**, `∏_a ψ†_{x,a} ∏_a ψ_{y,a}`, with the
Jordan–Wigner strings of the order `r`, as a bounded operator. -/
def baryonPair (x y : V) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).baryonCreation τ x *
    (siteSystem b bm Λ matter).baryonAnnihilation τ y)

variable {b bm Λ matter τ} {q : V → m → ℂ} {f : κ → ℕ} {o : κ} {μ₀ : m}

namespace IsFermionMatter

variable (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

include h hU

omit [Fintype E] h hU in
/-- The pair of a baryon and an antibaryon is a product of an even number of fermion operators. -/
private theorem baryonPair_list (x y : V) : letI := rankOrder r
    ∃ l : List (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)),
      (siteSystem b bm Λ matter).baryonCreation τ x *
        (siteSystem b bm Λ matter).baryonAnnihilation τ y = l.prod ∧ Even l.length ∧
      ∀ A ∈ l, (∃ a, A = (siteSystem b bm Λ matter).jwCreation τ x a) ∨
        ∃ a, A = (siteSystem b bm Λ matter).jwAnnihilation τ y a := by
  let _ := rankOrder r
  refine ⟨_, (List.prod_append).symm, ?_, fun A hA ↦ ?_⟩
  · rw [List.length_append, List.length_ofFn, List.length_ofFn]
    exact Even.add_self _
  · rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
      exact .inl ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hA
      exact .inr ⟨_, rfl⟩

theorem isL2Bounded_baryonPair (x y : V) : letI := rankOrder r
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((siteSystem b bm Λ matter).baryonCreation τ x *
      (siteSystem b bm Λ matter).baryonAnnihilation τ y) 1 := by
  let _ := rankOrder r
  obtain ⟨l, h1, -, h3⟩ := baryonPair_list (b := b) (bm := bm) (Λ := Λ) (matter := matter)
    (τ := τ) r x y
  rw [h1]
  have hS := h.isUnitary (Λ := Λ) hU
  have h4 : ∀ A ∈ l, IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A 1 := fun A hA ↦ by
    rcases h3 A hA with ⟨a, rfl⟩ | ⟨a, rfl⟩
    exacts [hS.isL2Bounded_jwCreation x a, hS.isL2Bounded_jwAnnihilation y a]
  clear h1 h3
  induction l with
  | nil => exact .one
  | cons A l ih =>
    rw [List.prod_cons, ← one_mul (1 : ℝ)]
    exact (h4 A (by simp)).mul zero_le_one (ih fun B hB ↦ h4 B (by simp [hB]))

theorem norm_baryonPair_le (x y : V) : ‖baryonPair b bm Λ matter τ r x y‖ ≤ 1 :=
  norm_extendL2_le zero_le_one (h.isL2Bounded_baryonPair r hU x y)

/-- **A pair of a baryon and an antibaryon is an even operator on the two vertices**: no link and no
other vertex is needed. -/
theorem baryonPair_mem_evenNet [Nonempty κ] (x y : V) :
    baryonPair b bm Λ matter τ r x y ∈
      (evenNet (E := E) κ q μ₀ r).region {.inr x, .inr y} := by
  classical
  let _ := rankOrder r
  have hb := h.isL2Bounded_baryonPair (Λ := Λ) r hU x y
  obtain ⟨l, h1, h2, h3⟩ := baryonPair_list (b := b) (bm := bm) (Λ := Λ) (matter := matter)
    (τ := τ) r x y
  refine h.extendL2_mem_evenNet (b := b) (Λ := Λ) r (Classical.arbitrary κ) hb ?_ ?_ <;> rw [h1]
  · refine list_prod_mem_localAlgebra (p := vertexParity q μ₀) l (fun A hA ↦ ?_) h2
    rcases h3 A hA with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact isOddLocal_jwString_mul h.string_apply h.mul_self (by simp)
        ((h.string x).anticomm_ψdag a)
    · exact isOddLocal_jwString_mul h.string_apply h.mul_self (by simp)
        ((h.string y).anticomm_ψ a)
  · refine commute_list_prod_of_even l (fun A hA ↦ ?_) h2
    rcases h3 A hA with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (siteSystem b bm Λ matter).jwStringOn_univ_mul_jwCreation h.string x a
    · exact (siteSystem b bm Λ matter).jwStringOn_univ_mul_jwAnnihilation h.string y a

/-- **A pair of a baryon and an antibaryon is gauge invariant** for matrices of determinant one. -/
theorem isPhysicalOperator_baryonPair (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hD : ∀ g, (D g).det = 1) (x y : V) :
    IsPhysicalOperator b bm Λ matter o μ₀ (baryonPair b bm Λ matter τ r x y) := by
  let _ := rankOrder r
  refine isPhysicalOperator_extendL2 hl hr h.unitary (h.isL2Bounded_baryonPair r hU x y)
    (fun g ↦ (siteSystem b bm Λ matter).conj_gauge_baryonPair h.string h.car hD g x y) fun s ↦ ?_
  obtain ⟨l, h1, -, h3⟩ := baryonPair_list (b := b) (bm := bm) (Λ := Λ) (matter := matter)
    (τ := τ) r x y
  rw [h1]
  have h4 : l.prod ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := list_prod_mem fun A hA ↦ ?_
  · exact (Subalgebra.mem_centralizer_iff ℂ).1 h4 _ rfl
  rcases h3 A hA with ⟨a, rfl⟩ | ⟨a, rfl⟩
  exacts [mul_mem (idle_string_mem s _) ((idle_mem s).2 _ _),
    mul_mem (idle_string_mem s _) ((idle_mem s).2 _ _)]

end IsFermionMatter

end Baryon

end MatterSites

open RepFunctions MatterSites MatterLattice

/-- The sum of the norms of the terms that meet a given one. -/
private theorem sum_near_norm_le {J 𝔼 A : Type*} [Fintype J] [DecidableEq 𝔼]
    [SeminormedAddCommGroup A] {S : J → Finset 𝔼} {F : J → A} {v : ℝ} (hv0 : 0 ≤ v)
    (hF : ∀ j, ‖F j‖ ≤ v) {k : ℕ} (hk : ∀ j, (S j).card ≤ k)
    (hk' : ∀ s, (Finset.univ.filter fun j ↦ s ∈ S j).card ≤ k) (j : J) :
    ∑ i ∈ near S j, ‖F i‖ ≤ k * (k * v) + 1 := by
  refine (sum_near_le_sum_sites (fun i ↦ norm_nonneg _) j).trans ?_
  have h1 (s : 𝔼) : ∑ i with s ∈ S i, ‖F i‖ ≤ k * v := by
    refine (Finset.sum_le_card_nsmul _ _ v fun i _ ↦ hF i).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk' s) hv0
  refine (Finset.sum_le_card_nsmul _ _ _ fun s _ ↦ h1 s).trans ?_
  rw [nsmul_eq_mul]
  have h2 : ((S j).card : ℝ) ≤ k := by exact_mod_cast hk j
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ k * v)
  linarith

/-- The constant of the clustering bound for baryon operators. -/
theorem baryon_bound {C e κ N N' u : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hN' : 0 ≤ N')
    (h : N ≤ 1) (h' : N' ≤ 1) (hκ : κ ≤ 2) (he : 0 ≤ e) (hu : u ≤ C * (κ + 1) * N * N' * e) :
    u ≤ C * 3 * e := by
  have h1 : C * (κ + 1) ≤ C * 3 := mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : N * N' ≤ 1 := (mul_le_mul h h' hN' zero_le_one).trans (one_mul 1).le
  have h3 : C * (κ + 1) * (N * N') ≤ C * 3 * 1 :=
    mul_le_mul h1 h2 (mul_nonneg hN hN') (by positivity)
  calc u ≤ C * (κ + 1) * (N * N') * e := by rwa [← mul_assoc]
    _ ≤ C * 3 * 1 * e := mul_le_mul_of_nonneg_right h3 he
    _ = _ := by ring

/-- The correlation of the adjoint of an operator with another one, as inner products. -/
private theorem inner_star_mul {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] (O O' : 𝓗 →L[ℂ] 𝓗) (Ω : 𝓗) :
    ⟪Ω, (star O * O') Ω⟫_ℂ - ⟪Ω, star O Ω⟫_ℂ * ⟪Ω, O' Ω⟫_ℂ =
      ⟪O Ω, O' Ω⟫_ℂ - ⟪O Ω, Ω⟫_ℂ * ⟪Ω, O' Ω⟫_ℂ := by
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

private theorem norm_star_le {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] {O : 𝓗 →L[ℂ] 𝓗} {N : ℝ} (h : ‖O‖ ≤ N) : ‖star O‖ ≤ N := by
  rwa [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map]

variable {G : Type*} [Group G]

/-- **Exponential clustering with canonical fermions, for a net that contains the even operators.**
This is `LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`, for operators `B` and `X` in any
net that contains the even operators and leaves the other sites unchanged. -/
theorem IsLinkBasis.exists_clustering_fermions_of_net {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {𝔄 : LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))},
      IsSiteNet 𝔄 → (∀ S, (evenNet (E := E) κ q μ₀ r).region S ≤ 𝔄.region S) →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {ℓ : ℕ}, 1 ≤ ℓ → (∀ z ∈ Z, ℓ ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        B ∈ 𝔄.region Y → IsPhysicalOperator b bm Λ matter o μ₀ B →
        X ∈ 𝔄.region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  set v : ℝ := 2 * β₀ * Fintype.card n with hv
  have hv0 : 0 ≤ v := by positivity
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_of_net hT hTh bm μ₀ hΔ
    (v := k * (k * v) + 1) (by positivity)
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ω E₀ h hF hk hk' r hΩ 𝔄 h𝔄 hle d hd Y
    Z hY ℓ hℓ hZ B X hB hBp hX
  set F := fermionCoupling b bm Λ matter τ r pl β t with hFdef
  have hnorm (p) : ‖F p‖ ≤ v := by
    refine (norm_extendL2_le (by positivity) (hF.isL2Bounded_smul_add hf r _ p)).trans ?_
    have h1 := IsFermionMatter.norm_coupling_le (β := β) (t := t) h.plaquette_le h.hopping_le p
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (Nat.cast_nonneg _)
  exact H (S := fermionSites pl) (F := F) h𝔄 h.unitary h.mass_invariant
    (fun p ↦ hle _ (hF.fermionCoupling_mem_evenNet r hf p)) (fun p ↦ hF.isSelfAdjoint hf r p)
    (fun p ↦ ⟨fun g ↦ hF.commute_gaugeL2 hf r hl hr g p, fun s ↦
      hF.commute_idleSign hf r o μ₀ s p⟩) (sum_near_norm_le hv0 hnorm hk hk') hΩ hd hY hℓ hZ hB
    hBp hX

/-- **Exponential clustering with canonical fermions for every compact matrix group, without a
cutoff.** Let `b` be an orthonormal basis of eigenvectors of the electric energy of a link. For all
`Δ > 0`, `β₀` and `k` there are `C` and `κ₀ > 0` such that: on a finite lattice with plaquettes, let
`|β_p|, |t_e| ≤ β₀`, let the matter be canonical fermions, and let `Ω` be a normalized
gauge-invariant ground state of
`H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, with the
strings of any order `r` of the vertices, with **(hypothesis)** the gap `Δ` on the gauge-invariant
states. Let every term have at most `k` links and vertices, let at most `k` terms contain a given
one, and let `d` change by at most one within the links and vertices of a term. For even operators
`B` on links and vertices with `d = 0`, `B` gauge invariant, and `X` on the links and vertices `Z`
with `d ≥ ℓ ≥ 1`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ ℓ}`.

**There is no condition on the group.** The constants do not depend on the lattice, the order of the
vertices, the masses and the electric couplings. -/
theorem IsLinkBasis.exists_clustering_evenFermions {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {ℓ : ℕ}, 1 ≤ ℓ → (∀ z ∈ Z, ℓ ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        B ∈ (evenNet (E := E) κ q μ₀ r).region Y → IsPhysicalOperator b bm Λ matter o μ₀ B →
        X ∈ (evenNet (E := E) κ q μ₀ r).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * ℓ) := by
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_fermions_of_net hT hTh bm μ₀ k hβ₀ hΔ
  exact ⟨C, κ₀, hC, hκ₀, fun h hF hk hk' r hΩ ↦
    H h hF hk hk' r hΩ (isSiteNet_evenNet _ μ₀ r) fun _ ↦ le_rfl⟩

/-- **Exponential decay of the meson correlations with fermions, for every compact matrix group.**
In the setting of `LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`, let `p` and `p'` be
two paths, with `d = 0` at the ends and the links of `p`, and `d ≥ ℓ ≥ 1` at the ends and the links
of `p'`, the sites `S(p')`. The mesons `M(p) = ψ†_x U(p) ψ_y`, with their strings, satisfy
`|⟨M(p)† M(p')⟩ - ⟨M(p)†⟩ ⟨M(p')⟩| ≤ C (|S(p')| + 1) e^{-κ₀ ℓ}`. -/
theorem IsLinkBasis.exists_evenFermionMeson_correlation_le {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {x y x' y' : V} (p : Λ.Path x y) (p' : Λ.Path x' y'), (∀ s ∈ mesonSites p, d s = 0) →
      ∀ {ℓ : ℕ}, 1 ≤ ℓ → (∀ s ∈ mesonSites p', ℓ ≤ d s) →
        ‖⟪fermionMeson b bm Λ matter τ r p Ω, fermionMeson b bm Λ matter τ r p' Ω⟫_ℂ -
          ⟪fermionMeson b bm Λ matter τ r p Ω, Ω⟫_ℂ *
            ⟪Ω, fermionMeson b bm Λ matter τ r p' Ω⟫_ℂ‖ ≤
          C * ((mesonSites p').card + 1) * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_evenFermions hT hTh bm μ₀ k hβ₀ hΔ
  refine ⟨C * (Fintype.card n + 1) ^ 2, κ₀, by positivity, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ω E₀ h hF hk hk' r hΩ d hd x y x' y' p p'
    hp ℓ hℓ hp'
  have h1 := H h hF hk hk' r hΩ hd hp hℓ hp'
    (star_mem_evenNet (hF.fermionMeson_mem_evenNet (μ₀ := μ₀) hf r p))
    ((hF.isPhysicalOperator_fermionMeson hf r hl hr p).star hl hr h.unitary)
    (hF.fermionMeson_mem_evenNet hf r p')
  rw [inner_star_mul] at h1
  have h2 := norm_star_le ((hF.norm_fermionMeson_le (Λ := Λ) hf r p).trans
    (le_add_of_nonneg_right zero_le_one))
  have h3 := (hF.norm_fermionMeson_le (Λ := Λ) hf r p').trans (le_add_of_nonneg_right zero_le_one)
  refine h1.trans ?_
  calc _ ≤ C * ((mesonSites p').card + 1) * (Fintype.card n + 1) * (Fintype.card n + 1) *
        Real.exp (-κ₀ * ℓ) := by gcongr
    _ = _ := by ring

/-- **Exponential decay of the correlations of baryon pairs**, for matrices of determinant one, such
as those of `SU(3)`. In the setting of `LGT.YangMills.IsLinkBasis.exists_clustering_evenFermions`,
let `d = 0` at the vertices `x` and `y`, and `d ≥ ℓ ≥ 1` at `x'` and `y'`. The pairs
`P(x, y) = B†_x B_y` of a baryon `B†_x = ∏_a ψ†_{x,a}` and an antibaryon satisfy
`|⟨P(x, y)† P(x', y')⟩ - ⟨P(x, y)†⟩ ⟨P(x', y')⟩| ≤ C e^{-κ₀ ℓ}`. -/
theorem IsLinkBasis.exists_baryonPair_correlation_le {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hdet : ∀ g, (D g).det = 1) (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (k : ℕ) {β₀ Δ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ → IsFermionMatter bm matter τ q →
      (∀ p, (fermionSites pl p).card ≤ k) →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ k) → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ},
      (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {x y x' y' : V}, d (.inr x) = 0 → d (.inr y) = 0 → ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      ℓ ≤ d (.inr x') → ℓ ≤ d (.inr y') →
        ‖⟪baryonPair b bm Λ matter τ r x y Ω, baryonPair b bm Λ matter τ r x' y' Ω⟫_ℂ -
          ⟪baryonPair b bm Λ matter τ r x y Ω, Ω⟫_ℂ *
            ⟪Ω, baryonPair b bm Λ matter τ r x' y' Ω⟫_ℂ‖ ≤ C * Real.exp (-κ₀ * ℓ) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have _ : Nonempty κ := ⟨o⟩
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_evenFermions hT hTh bm μ₀ k hβ₀ hΔ
  refine ⟨C * 3, κ₀, by positivity, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ τ q Ω E₀ h hF hk hk' r hΩ d hd x y x' y' hx hy
    ℓ hℓ hx' hy'
  have hB := star_mem_evenNet (hF.baryonPair_mem_evenNet (μ₀ := μ₀) (Λ := Λ) r hf x y)
  have hBp := (hF.isPhysicalOperator_baryonPair (o := o) (μ₀ := μ₀) (Λ := Λ) r hf hl hr hdet x
    y).star hl hr h.unitary
  have hX := hF.baryonPair_mem_evenNet (μ₀ := μ₀) (Λ := Λ) r hf x' y'
  have hY : ∀ s ∈ ({.inr x, .inr y} : Finset (E ⊕ V)), d s = 0 := by simp [hx, hy]
  have hZ : ∀ s ∈ ({.inr x', .inr y'} : Finset (E ⊕ V)), ℓ ≤ d s := by simp [hx', hy']
  have h1 := H h hF hk hk' r hΩ hd hY hℓ hZ hB hBp hX
  rw [inner_star_mul] at h1
  exact baryon_bound hC.le (norm_nonneg _) (norm_nonneg _)
    (norm_star_le (hF.norm_baryonPair_le r hf x y))
    (hF.norm_baryonPair_le r hf x' y') (by exact_mod_cast Finset.card_le_two) (Real.exp_pos _).le h1

end YangMills

end LGT

end
