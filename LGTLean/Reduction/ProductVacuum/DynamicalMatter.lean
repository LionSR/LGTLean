/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.VacuumEnergy
import LGTLean.Reduction.ProductVacuum.InfiniteSites

/-!
# The gap at strong coupling with dynamical fermions

Consider a Kogut–Susskind Hamiltonian on a finite lattice,

  `H = Σ_e C_e + Σ_v B_v + Σ_p β_p Tr U_p + Σ_h t_h ψ†_{x_h} W(p_h) ψ_{y_h}`,

for any gauge group and any link spaces with unitary link variables, truncated or not, and fermions
at the vertices with a Jordan–Wigner ordering (`LGT.GaugeSystem.KogutSusskind.fermionicHamiltonian`
on a tensor product of the spaces of the links and vertices). Let `C_e` be diagonal in an
orthonormal basis of the link `e` and `B_v` and the parity `τ_v` in one of the vertex `v`, with a
lowest state separated by a gap `Δ` from the others
(`LGT.GaugeSystem.KogutSusskind.IsGappedSites`), the vacuum `o`. If the couplings are small,

  `2 e 2^{k/2} v d (k + 1) ≤ Δ`,

where `n |β_p| ≤ v` and `n |t_h| ≤ v` with `n` the dimension of the representation, every term
involves at most `k` links and vertices, and at most `d` terms involve a given one
(`LGT.GaugeSystem.KogutSusskind.IsWeak`), then the second min–max value of `H` is at least
`E₀ + δ` with `δ = Δ - 2 e 2^{k/2} v d > 0`
(`LGT.GaugeSystem.KogutSusskind.IsWeak.add_gap_le_of_mem_minMaxBoundsOn`), and the lowest one is
attained in the range of every orthogonal projection that commutes with `H` and with its
unperturbed part and fixes the vacuum, for example the projection on the gauge-invariant states
(`LGT.GaugeSystem.KogutSusskind.IsWeak.minMaxValueOn_range_eq`). The constants do not depend on the
size of the lattice.

*Fermions.* The hopping terms are not local as operators on a tensor product, because of the
strings. They are local for the exchange factor of fermions
(`LGT.ProductVacuum.ExchangeFactor.fermionic`): the sites are the vertices and the links, a link has
only even states, and the parity of a state of a vertex is that of `τ_v` **relative to the vacuum
state** `o_v`. With a staggered mass the vertices of one sublattice are filled in the vacuum, their
excitations are holes, and the parities count the holes. A vertex with several modes has excited
states of either parity. The pairs that the hopping creates are even, and only the even excitations
have to commute.
-/

open Finset ManyBody
open scoped TensorProduct Matrix

noncomputable section

universe u

namespace LGT

namespace GaugeSystem

open ProductVacuum

/-! ### The sites: the vertices and the links -/

section Sites

variable {V E : Type*} {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)]
  [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type u} {κL : E → Type u}

variable (κM κL) in
/-- The labels of the states of the vertices and of the links. -/
abbrev SiteLabel : V ⊕ E → Type u :=
  Sum.elim κM κL

open Classical in
instance : ∀ s, DecidableEq (SiteLabel κM κL s) := fun _ ↦ inferInstance

/-- A state of every vertex and of every link. -/
def siteConfig (oM : ∀ v, κM v) (oL : ∀ e, κL e) : Config (SiteLabel κM κL)
  | .inl v => oM v
  | .inr e => oL e

/-- **The product basis with the vertices and the links as sites.** -/
def vertexLinkBasis [Finite V] [Finite E] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) :
    Module.Basis (Config (SiteLabel κM κL)) ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  (productBasis bM bL).reindex (Equiv.sumPiEquivProdPi (SiteLabel κM κL)).symm

theorem vertexLinkBasis_apply [Finite V] [Finite E] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) (q : Config (SiteLabel κM κL)) :
    vertexLinkBasis bM bL q = productBasis bM bL (fun v ↦ q (.inl v), fun e ↦ q (.inr e)) :=
  Module.Basis.reindex_apply _ _ _

/-- The order of the vertices, as a relation on the sites. -/
def vertexOrder [LT V] : V ⊕ E → V ⊕ E → Prop
  | .inl v, .inl v' => v < v'
  | _, _ => False

instance [LT V] [DecidableLT V] : DecidableRel (vertexOrder (V := V) (E := E))
  | .inl v, .inl v' => inferInstanceAs (Decidable (v < v'))
  | .inl _, .inr _ => isFalse id
  | .inr _, _ => isFalse id

open Classical in
/-- **The parities relative to the vacuum**: a state of a vertex is even if the string `τ_v` has the
same eigenvalue `t` on it as on the vacuum state. The states of the links are even. -/
def siteParity (t : ∀ v, κM v → ℂ) (oM : ∀ v, κM v) : ∀ s, SiteLabel κM κL s → ZMod 2
  | .inl v, m => if t v m = t v (oM v) then 0 else 1
  | .inr _, _ => 0

theorem siteParity_siteConfig (t : ∀ v, κM v → ℂ) (oM : ∀ v, κM v) (oL : ∀ e, κL e) :
    ∀ s, siteParity t oM s (siteConfig oM oL s) = 0
  | .inl _ => ite_eq_left rfl
  | .inr _ => rfl

theorem isOddOrder_siteParity [LinearOrder V] (t : ∀ v, κM v → ℂ) (oM : ∀ v, κM v) :
    IsOddOrder (siteParity (κL := κL) t oM) vertexOrder
  | .inl v, .inl v', _, _, hne, _, _ => by
    have h : v ≠ v' := fun h ↦ hne (congrArg _ h)
    change v < v' ↔ ¬ v' < v
    exact ⟨fun h1 ↦ h1.le.not_gt, fun h1 ↦ lt_of_le_of_ne (not_lt.1 h1) h⟩
  | .inl _, .inr _, _, _, _, _, h => absurd h zero_ne_one
  | .inr _, _, _, _, _, h, _ => absurd h zero_ne_one

/-- **The exchange factor of the vertices and links** for the parities `t` of the strings. -/
def siteExchange [Fintype V] [Fintype E] [LinearOrder V] (t : ∀ v, κM v → ℂ) (oM : ∀ v, κM v)
    (oL : ∀ e, κL e) : ExchangeFactor (siteConfig oM oL) :=
  .fermionic (siteParity t oM) vertexOrder (siteParity_siteConfig t oM oL)

end Sites

/-! ### The terms are local -/

section Local

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type u} {κL : E → Type u}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)}
  {τ : ∀ v, Module.End ℂ (MM v)} {t : ∀ v, κM v → ℂ} {oM : ∀ v, κM v} {oL : ∀ e, κL e}
  {S : Finset (V ⊕ E)}

local notation "𝐒" => GaugeSystem.tensor Λ link matter

omit [Fintype V] [Fintype E] in
private theorem update_link (q : Config (SiteLabel κM κL)) (e : E) (m : κL e) :
    ((fun v ↦ q (.inl v), Function.update (fun e ↦ q (.inr e)) e m) : (∀ v, κM v) × ∀ e, κL e) =
      (fun v ↦ Function.update q (.inr e) m (.inl v),
        fun e' ↦ Function.update q (.inr e) m (.inr e')) := by
  refine Prod.ext (funext fun v ↦ (Function.update_of_ne Sum.inl_ne_inr m q).symm)
    (funext fun e' ↦ ?_)
  by_cases h : e' = e
  · subst h
    have h1 : Function.update (fun e ↦ q (.inr e)) e' m e' = m := Function.update_self ..
    have h2 : Function.update q (.inr e') m (.inr e') = m := Function.update_self ..
    exact h1.trans h2.symm
  · have h1 : Function.update (fun e ↦ q (.inr e)) e m e' = q (.inr e') :=
      Function.update_of_ne h ..
    have h2 : Function.update q (.inr e) m (.inr e') = q (.inr e') :=
      Function.update_of_ne (fun h' ↦ h (Sum.inr_injective h')) ..
    exact h1.trans h2.symm

omit [Fintype V] [Fintype E] in
private theorem update_vertex (q : Config (SiteLabel κM κL)) (v : V) (m : κM v) :
    ((Function.update (fun v ↦ q (.inl v)) v m, fun e ↦ q (.inr e)) : (∀ v, κM v) × ∀ e, κL e) =
      (fun v' ↦ Function.update q (.inl v) m (.inl v'),
        fun e ↦ Function.update q (.inl v) m (.inr e)) := by
  refine Prod.ext (funext fun v' ↦ ?_)
    (funext fun e ↦ (Function.update_of_ne Sum.inr_ne_inl m q).symm)
  by_cases h : v' = v
  · subst h
    have h1 : Function.update (fun v ↦ q (.inl v)) v' m v' = m := Function.update_self ..
    have h2 : Function.update q (.inl v') m (.inl v') = m := Function.update_self ..
    exact h1.trans h2.symm
  · have h1 : Function.update (fun v ↦ q (.inl v)) v m v' = q (.inl v') :=
      Function.update_of_ne h ..
    have h2 : Function.update q (.inl v) m (.inl v') = q (.inl v') :=
      Function.update_of_ne (fun h' ↦ h (Sum.inl_injective h')) ..
    exact h1.trans h2.symm

omit [Fintype V] [Fintype E] in
theorem linkEmb_vertexLinkBasis [Finite V] [Finite E] (e : E) (A : Module.End ℂ (ML e))
    (q : Config (SiteLabel κM κL)) : (𝐒).linkEmb e A (vertexLinkBasis bM bL q) =
      Finsupp.linearCombination ℂ (fun m : κL e ↦ vertexLinkBasis bM bL
        (Function.update q (.inr e) m)) ((bL e).repr (A (bL e (q (.inr e))))) := by
  rw [vertexLinkBasis_apply, (isFactorAction_linkEmb Λ link matter bM bL e).apply_basis,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [vertexLinkBasis_apply]
  exact congrArg _ (congrArg _ (update_link q e m))

omit [Fintype V] [Fintype E] in
theorem matterEmb_vertexLinkBasis [Finite V] [Finite E] (v : V) (A : Module.End ℂ (MM v))
    (q : Config (SiteLabel κM κL)) : (𝐒).matterEmb v A (vertexLinkBasis bM bL q) =
      Finsupp.linearCombination ℂ (fun m : κM v ↦ vertexLinkBasis bM bL
        (Function.update q (.inl v) m)) ((bM v).repr (A (bM v (q (.inl v))))) := by
  rw [vertexLinkBasis_apply, (isFactorAction_matterEmb Λ link matter bM bL v).apply_basis,
    Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [vertexLinkBasis_apply]
  exact congrArg _ (congrArg _ (update_vertex q v m))

/-- The operators of a link are local. -/
theorem linkEmb_mem_localAlgebra {e : E} (he : .inr e ∈ S) (A : Module.End ℂ (ML e)) :
    (𝐒).linkEmb e A ∈ localAlgebra (vertexLinkBasis bM bL) (siteExchange t oM oL) S := by
  exact IsSiteOperator.mem_localAlgebra (siteParity_siteConfig t oM oL) (isOddOrder_siteParity t oM)
    (e := .inr e) (c := fun m ↦ (bL e).repr (A (bL e m))) (fun _ _ _ ↦ rfl)
    (fun q ↦ (linkEmb_vertexLinkBasis e A q).trans (one_smul _ _).symm) he

/-- The entries of a Wilson line are local on its links. -/
theorem wilsonLine_mem_localAlgebra : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, .inr e ∈ S) → ∀ i j : n, (𝐒).wilsonLine p i j ∈
      localAlgebra (vertexLinkBasis bM bL) (siteExchange t oM oL) S
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact one_mem _
    · rw [ite_eq_right h]
      exact zero_mem _
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward]
    rw [Lattice.Path.links, forall_mem_insert] at h
    exact Subalgebra.matrix_mul_apply_mem (A := Module.End ℂ _)
      (fun i j ↦ show (𝐒).linkEmb e ((link e).U i j) ∈ _ from linkEmb_mem_localAlgebra h.1 _)
      (wilsonLine_mem_localAlgebra p h.2) i j
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward]
    rw [Lattice.Path.links, forall_mem_insert] at h
    exact Subalgebra.matrix_mul_apply_mem (A := Module.End ℂ _)
      (fun i j ↦ show (𝐒).linkEmb e ((link e).Urev i j) ∈ _ from linkEmb_mem_localAlgebra h.1 _)
      (wilsonLine_mem_localAlgebra p h.2) i j

/-- A Wilson loop is local on its links. -/
theorem wilsonLoop_mem_localAlgebra {x : V} (p : Λ.Path x x) (h : ∀ e ∈ p.links, .inr e ∈ S) :
    (𝐒).wilsonLoop p ∈ localAlgebra (vertexLinkBasis bM bL) (siteExchange t oM oL) S :=
  sum_mem fun i _ ↦ wilsonLine_mem_localAlgebra p h i i

section String

variable (ht : ∀ v m, τ v (bM v m) = t v m • bM v m) (hτ : ∀ v, τ v * τ v = 1)

include ht hτ

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- The eigenvalues of the strings are signs. -/
theorem string_eigenvalue_mul_self (v : V) (m : κM v) : t v m * t v m = 1 := by
  have h1 := LinearMap.congr_fun (hτ v) (bM v m)
  rw [mul_apply_eq_comp, ht, map_smul, ht, smul_smul, one_apply_eq_self] at h1
  have h2 := congrArg (fun x ↦ (bM v).repr x m) h1
  simpa using h2

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem string_eigenvalue_eq (v : V) (m : κM v) :
    t v m = t v (oM v) * paritySign (siteParity (κL := κL) t oM (.inl v) m) := by
  have h1 := string_eigenvalue_mul_self ht hτ v m
  have h2 := string_eigenvalue_mul_self ht hτ v (oM v)
  by_cases h : t v m = t v (oM v)
  · simp [siteParity, h]
  · have h3 : (t v m - t v (oM v)) * (t v m + t v (oM v)) = 0 := by linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
    have h5 : siteParity (κL := κL) t oM (.inl v) m = 1 := ite_eq_right h
    rw [h5, paritySign_one]
    linear_combination h4

omit [Fintype V] [Fintype E] in
/-- The string of a set of vertices is diagonal: a constant times the sign of the parity. -/
theorem jwStringOn_vertexLinkBasis [Finite V] [Finite E] (s : Finset V)
    (q : Config (SiteLabel κM κL)) :
    (𝐒).jwStringOn τ s (vertexLinkBasis bM bL q) =
      ((∏ l ∈ s, t l (oM l)) *
        paritySign (∑ l ∈ s, siteParity (κL := κL) t oM (.inl l) (q (.inl l)))) •
          vertexLinkBasis bM bL q := by
  induction s using Finset.induction_on with
  | empty => simp [jwStringOn_empty]
  | insert v s hv ih =>
    rw [Finset.insert_eq, jwStringOn_union _ _ (disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, ← Finset.insert_eq, prod_insert hv,
      sum_insert hv, vertexLinkBasis_apply,
      (isFactorAction_matterEmb Λ link matter bM bL v).apply_of_eigen (ht v), smul_smul,
          paritySign_add,
      string_eigenvalue_eq (κL := κL) (oM := oM) ht hτ v (q (.inl v))]
    congr 1
    ring

omit [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- An operator of a vertex that anticommutes with the string shifts the parity by one. -/
theorem siteParity_eq_add_one {v : V} {A : Module.End ℂ (MM v)} (hA : τ v * A = -(A * τ v))
    {m m' : κM v} (h : (bM v).repr (A (bM v m)) m' ≠ 0) :
    siteParity (κL := κL) t oM (.inl v) m' = siteParity (κL := κL) t oM (.inl v) m + 1 := by
  have h1 : t v m' = -t v m := by
    refine eq_of_eigenvector_of_repr_ne_zero (ht v) (x := A (bM v m)) ?_ h
    have h2 := LinearMap.congr_fun hA (bM v m)
    rw [mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp, ht, map_smul] at h2
    rw [h2, neg_smul]
  have h2 := string_eigenvalue_eq (κL := κL) (oM := oM) ht hτ v m
  have h3 := string_eigenvalue_eq (κL := κL) (oM := oM) ht hτ v m'
  have h4 : t v (oM v) ≠ 0 := fun h0 ↦ by
    have := string_eigenvalue_mul_self ht hτ v (oM v)
    simp [h0] at this
  rw [h1, h2, ← mul_neg] at h3
  exact eq_add_one_of_neg_sign (mul_left_cancel₀ h4 h3)

/-- **An odd operator of a vertex with its string is odd and local.** -/
theorem isOddLocal_jwString_mul {v : V} (hv : .inl v ∈ S) {A : Module.End ℂ (MM v)}
    (hA : τ v * A = -(A * τ v)) :
    IsOddLocal (vertexLinkBasis bM bL) (siteParity t oM) (siteExchange t oM oL) S
      ((𝐒).jwString τ v * (𝐒).matterEmb v A) := by
  refine IsSiteOperator.isOddLocal (siteParity_siteConfig t oM oL) (isOddOrder_siteParity t oM)
    (e := .inl v) (c := fun m ↦ (∏ l with l < v, t l (oM l)) • (bM v).repr (A (bM v m)))
    (fun m m' h ↦ siteParity_eq_add_one ht hτ hA fun h0 ↦ h ?_) (fun q ↦ ?_) hv
  · exact (congrArg (_ • ·) h0).trans (smul_zero _)
  · have h1 : (∑ l, if vertexOrder l (.inl v) then siteParity t oM l (q l) else 0) =
        ∑ l with l < v, siteParity (κL := κL) t oM (.inl l) (q (.inl l)) := by
      rw [Fintype.sum_sum_type, sum_filter]
      exact (add_eq_left.2 (Finset.sum_eq_zero fun e _ ↦ ite_eq_right id)).trans
        (sum_congr rfl fun l _ ↦ rfl)
    rw [((𝐒).commute_jwString_matterEmb τ le_rfl A).eq, mul_apply_eq_comp, jwString,
      jwStringOn_vertexLinkBasis (oM := oM) ht hτ, map_smul, matterEmb_vertexLinkBasis]
    refine Eq.trans ?_ (congrArg₂ (· • ·) (congrArg paritySign h1.symm)
      (((Finsupp.linearCombination ℂ _).map_smul _ _).symm))
    rw [smul_smul, mul_comm]
    rfl

/-- **A hopping term is local** on the links of its path and its two end vertices. -/
theorem fermionHopping_mem_localAlgebra (hJ : ∀ v, (matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) (hx : .inl x ∈ S) (hy : .inl y ∈ S) (h : ∀ e ∈ p.links, .inr e ∈ S) :
    (𝐒).fermionHopping τ p ∈
      localAlgebra (vertexLinkBasis bM bL) (siteExchange t oM oL) S := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, mul_sum, ← mul_assoc]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦
    (isOddLocal_jwString_mul ht hτ hx ((hJ x).anticomm_ψdag a)).mul_mul_mem
      (wilsonLine_mem_localAlgebra p h a b)
      (isOddLocal_jwString_mul ht hτ hy ((hJ y).anticomm_ψ b))

/-- **An operator that commutes with the total parity preserves the parity of the excitations.** -/
theorem parity_eq_of_repr_ne_zero {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    (hA : Commute ((𝐒).jwStringOn τ univ) A) {q q' : Config (SiteLabel κM κL)}
    (h : (vertexLinkBasis bM bL).repr (A (vertexLinkBasis bM bL q')) q ≠ 0) :
    parity (siteParity t oM) q = parity (siteParity t oM) q' := by
  have h1 := eq_of_eigenvector_of_repr_ne_zero
    (jwStringOn_vertexLinkBasis (Λ := Λ) (link := link) (matter := matter) (bL := bL) (oM := oM) ht
      hτ univ) (x := A (vertexLinkBasis bM bL q')) (by
        rw [← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp,
          jwStringOn_vertexLinkBasis (oM := oM) ht hτ, map_smul]) h
  have h2 : ∏ v, t v (oM v) ≠ 0 := prod_ne_zero_iff.2 fun v _ h0 ↦ by
    have := string_eigenvalue_mul_self ht hτ v (oM v)
    simp [h0] at this
  have h3 : ∀ q : Config (SiteLabel κM κL), parity (siteParity t oM) q =
      ∑ v, siteParity t oM (.inl v) (q (.inl v)) := fun q ↦ by
    rw [parity, Fintype.sum_sum_type]
    simp [siteParity]
  rw [h3, h3]
  exact paritySign_injective (mul_left_cancel₀ h2 h1)

omit [Fintype E] ht hτ in
/-- A Wilson loop commutes with the total parity. -/
theorem commute_jwStringOn_wilsonLoop {x : V} (p : Λ.Path x x) :
    Commute ((𝐒).jwStringOn τ univ) ((𝐒).wilsonLoop p) :=
  (noncommProd_commute _ _ _ _ fun l _ ↦
    (Commute.sum_right _ _ _ fun i _ ↦ (𝐒).commute_matterEmb_wilsonLine l (τ l) p i i).symm).symm

omit [Fintype E] ht hτ in
/-- A hopping term commutes with the total parity. -/
theorem commute_jwStringOn_fermionHopping (hJ : ∀ v, (matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) : Commute ((𝐒).jwStringOn τ univ) ((𝐒).fermionHopping τ p) := by
  have hW : ∀ i j, Commute ((𝐒).jwStringOn τ univ) ((𝐒).wilsonLine p i j) := fun i j ↦
    (noncommProd_commute _ _ _ _ fun l _ ↦
      ((𝐒).commute_matterEmb_wilsonLine l (τ l) p i j).symm).symm
  simp only [fermionHopping, dotProduct, Matrix.mulVec, mul_sum]
  refine Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦ ?_
  have h1 := (𝐒).jwStringOn_univ_mul_jwCreation hJ x a
  have h2 := (𝐒).jwStringOn_univ_mul_jwAnnihilation hJ y b
  change _ * _ = _ * _
  rw [← mul_assoc, h1, neg_mul, mul_assoc, ← mul_assoc _ ((𝐒).wilsonLine p a b), (hW a b).eq,
    mul_assoc, h2, mul_neg, mul_neg, neg_neg]
  simp only [mul_assoc]

end String

end Local

/-! ### Small couplings -/

namespace KogutSusskind

section Weak

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [Ring 𝒜] [Algebra ℂ 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  [Fintype P] [Fintype H]

/-- **Small couplings**: with `n` the dimension of the representation, the couplings of the
plaquettes and the hopping terms are at most `v / n`; a loop has at most `k` links, and a hopping
term at most `k` links and end vertices; at most `d` of the loops and hopping terms involve a given
link or vertex; and `2 e 2^{k/2} v d (k + 1) ≤ Δ`. A Hermitian Hamiltonian lists every loop and
every path with its reverse. -/
structure IsWeak (K : S.KogutSusskind P H) (Δ v : ℝ) (k d : ℕ) : Prop where
  /-- The gap of a link and of a vertex is positive. -/
  gap_pos : 0 < Δ
  /-- The bound on the couplings is not negative. -/
  nonneg : 0 ≤ v
  /-- The couplings of the loops. -/
  plaquette_le : ∀ p, Fintype.card n * ‖K.plaquetteCoupling p‖ ≤ v
  /-- The couplings of the hopping terms. -/
  hop_le : ∀ h, Fintype.card n * ‖K.hopCoupling h‖ ≤ v
  /-- The bound on the size of the terms is not zero. -/
  one_le : 1 ≤ k
  /-- The size of the terms. -/
  card_support_le : ∀ i : P ⊕ H, (K.support (.inr (.inr i))).card ≤ k
  /-- The number of terms at a link or vertex. -/
  card_terms_le : ∀ s, (univ.filter fun i : P ⊕ H ↦ s ∈ K.support (.inr (.inr i))).card ≤ d
  /-- The couplings are small. -/
  weak : 2 * Real.exp 1 * (√2 ^ k * v) * d * (k + 1) ≤ Δ

end Weak

section Gap

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type u} {κL : E → Type u}
  {P H : Type*} [Fintype P] [Fintype H]

/-- **A gap of every link and every vertex.** In the orthonormal bases `bL e` and `bM v` the
electric operator of the link `e` has the eigenvalues `a e`, and the mass operator and the string of
the vertex `v` have the eigenvalues `w v` and `t v`. The states `oL e` and `oM v`, the vacuum, have
the lowest energies, and the other states have energies at least `Δ` higher. The vacuum state of a
vertex may be filled, as with a staggered mass. -/
structure IsGappedSites (K : (GaugeSystem.tensor Λ link matter).KogutSusskind P H)
    (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))
    (τ : ∀ v, Module.End ℂ (MM v)) (oM : ∀ v, κM v) (oL : ∀ e, κL e) (t : ∀ v, κM v → ℂ)
    (w : ∀ v, κM v → ℝ) (a : ∀ e, κL e → ℝ) (Δ : ℝ) : Prop where
  /-- The electric operators are diagonal. -/
  electric_apply : ∀ e m, K.electric e (bL e m) = (a e m : ℂ) • bL e m
  /-- The mass operators are diagonal. -/
  mass_apply : ∀ v m, K.mass v (bM v m) = (w v m : ℂ) • bM v m
  /-- The strings are diagonal in the same basis. -/
  string_apply : ∀ v m, τ v (bM v m) = t v m • bM v m
  /-- The gap of a link. -/
  le_electric : ∀ e m, m ≠ oL e → a e (oL e) + Δ ≤ a e m
  /-- The gap of a vertex. -/
  le_mass : ∀ v m, m ≠ oM v → w v (oM v) + Δ ≤ w v m

/-- The energies of the states of the vertices and links above the vacuum. -/
def siteEnergy (oM : ∀ v, κM v) (oL : ∀ e, κL e) (w : ∀ v, κM v → ℝ) (a : ∀ e, κL e → ℝ) :
    ∀ s, SiteLabel κM κL s → ℝ
  | .inl v, m => w v m - w v (oM v)
  | .inr e, m => a e m - a e (oL e)

/-- The energy of the vacuum without the loops and the hopping terms. -/
def bareVacuumEnergy (oM : ∀ v, κM v) (oL : ∀ e, κL e) (w : ∀ v, κM v → ℝ)
    (a : ∀ e, κL e → ℝ) : ℝ :=
  ∑ e, a e (oL e) + ∑ v, w v (oM v)

variable {K : (GaugeSystem.tensor Λ link matter).KogutSusskind P H}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)}
  {τ : ∀ v, Module.End ℂ (MM v)} {oM : ∀ v, κM v} {oL : ∀ e, κL e} {t : ∀ v, κM v → ℂ}
  {w : ∀ v, κM v → ℝ} {a : ∀ e, κL e → ℝ} {Δ v : ℝ} {k d : ℕ}

variable (K τ) in
/-- The loops and the hopping terms. -/
abbrev couplingTerm (i : P ⊕ H) : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  K.fermionicTerm τ (.inr (.inr i))

omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem basisInner_vertexLinkBasis [Finite V] [Finite E] :
    basisInner (vertexLinkBasis bM bL) = basisInner (productBasis bM bL) :=
  basisInner_reindex _ _

omit [Fintype P] [Fintype H] in
/-- **The electric and mass terms** are the energy of the bare vacuum plus the energies of the
excited links and vertices. -/
theorem IsGappedSites.sum_electric_add_sum_mass (hg : K.IsGappedSites bM bL τ oM oL t w a Δ) :
    ∑ e, (GaugeSystem.tensor Λ link matter).linkEmb e (K.electric e) +
        ∑ v, (GaugeSystem.tensor Λ link matter).matterEmb v (K.mass v) =
      ((bareVacuumEnergy oM oL w a : ℝ) : ℂ) • 1 +
        energyEnd (vertexLinkBasis bM bL) (siteEnergy oM oL w a) := by
  refine (vertexLinkBasis bM bL).ext fun q ↦ ?_
  rw [LinearMap.add_apply (_ • 1), LinearMap.smul_apply, one_apply_eq_self, energyEnd_basis,
    ← add_smul, vertexLinkBasis_apply,
    sum_linkEmb_add_sum_matterEmb_apply Λ link matter bM bL hg.electric_apply hg.mass_apply]
  congr 1
  rw [← Complex.ofReal_add, Complex.ofReal_inj, energy, Fintype.sum_sum_type, bareVacuumEnergy]
  simp only [siteEnergy, sum_sub_distrib]
  ring

/-- The Hamiltonian as the energy of the bare vacuum plus a perturbed sum over the sites. -/
theorem IsGappedSites.fermionicHamiltonian_eq (hg : K.IsGappedSites bM bL τ oM oL t w a Δ) :
    K.fermionicHamiltonian τ = ((bareVacuumEnergy oM oL w a : ℝ) : ℂ) • 1 +
      (energyEnd (vertexLinkBasis bM bL) (siteEnergy oM oL w a) + ∑ i, K.couplingTerm τ i) := by
  rw [← add_assoc, ← hg.sum_electric_add_sum_mass, fermionicHamiltonian, Fintype.sum_sum_type,
    Fintype.sum_sum_type, add_assoc]
  rfl

omit [Fintype E] in
/-- The loops and the hopping terms have norm at most `v`. -/
theorem IsWeak.isL2Bounded_couplingTerm [Finite E]
    (hS : (GaugeSystem.tensor Λ link matter).IsUnitary τ (productBasis bM bL))
    (hK : K.IsWeak Δ v k d) (i : P ⊕ H) :
    IsL2Bounded (productBasis bM bL) (K.couplingTerm τ i) v := by
  rcases i with p | h
  · exact ((hS.isL2Bounded_wilsonLoop _).smul _).mono (by rw [mul_comm]; exact hK.plaquette_le p)
  · exact ((hS.isL2Bounded_fermionHopping _).smul _).mono (by rw [mul_comm]; exact hK.hop_le h)

variable (hS : (GaugeSystem.tensor Λ link matter).IsUnitary τ (productBasis bM bL))
  (hg : K.IsGappedSites bM bL τ oM oL t w a Δ) (hK : K.IsWeak Δ v k d)

omit [Fintype P] [Fintype H] in
include hS hg in
/-- The loops and the hopping terms are local for the exchange factor of the fermions. -/
theorem IsGappedSites.couplingTerm_mem_localAlgebra (i : P ⊕ H) :
    K.couplingTerm τ i ∈ localAlgebra (vertexLinkBasis bM bL) (siteExchange t oM oL)
      (K.support (.inr (.inr i))) := by
  rcases i with p | h
  · exact Subalgebra.smul_mem _ (wilsonLoop_mem_localAlgebra _ fun e he ↦
      mem_disjSum.2 (.inr ⟨e, he, rfl⟩)) _
  · exact Subalgebra.smul_mem _ (fermionHopping_mem_localAlgebra hg.string_apply
      (fun v ↦ (hS.string v).mul_self) hS.string _
      (mem_disjSum.2 (.inl ⟨_, mem_insert_self _ _, rfl⟩))
      (mem_disjSum.2 (.inl ⟨_, mem_insert_of_mem (mem_singleton_self _), rfl⟩)) fun e he ↦
        mem_disjSum.2 (.inr ⟨e, he, rfl⟩)) _

omit [Fintype P] [Fintype H] in
include hS hg in
/-- The loops and the hopping terms preserve the parity of the excitations. -/
theorem IsGappedSites.parity_eq (i : P ⊕ H) (q q' : Config (SiteLabel κM κL))
    (h : (vertexLinkBasis bM bL).repr (K.couplingTerm τ i (vertexLinkBasis bM bL q')) q ≠ 0) :
    parity (siteParity t oM) q = parity (siteParity t oM) q' := by
  refine parity_eq_of_repr_ne_zero (Λ := Λ) (link := link) (matter := matter) hg.string_apply
    (fun v ↦ (hS.string v).mul_self) ?_ h
  rcases i with p | j
  · exact Commute.smul_right (commute_jwStringOn_wilsonLoop (K.plaquette p).2) _
  · exact Commute.smul_right (commute_jwStringOn_fermionHopping hS.string (K.hop j).2.2) _

variable (hH : IsAdjoint (productBasis bM bL) (∑ i, K.couplingTerm τ i) (∑ i, K.couplingTerm τ i))

include hS hg hK hH

/-- **The loops and hopping terms are a weak perturbation of the vacuum of the vertices and
links.** -/
theorem IsWeak.isWeakPerturbationOn :
    IsWeakPerturbationOn (vertexLinkBasis bM bL) (siteExchange t oM oL) (siteEnergy oM oL w a)
      (fun i : P ⊕ H ↦ K.support (.inr (.inr i))) (K.couplingTerm τ) Δ v k d where
  energy_vacuum
    | .inl _ => sub_self _
    | .inr _ => sub_self _
  le_energy
    | .inl v, m, hm => by
      have := hg.le_mass v m hm
      change Δ ≤ w v m - w v (oM v)
      linarith
    | .inr e, m, hm => by
      have := hg.le_electric e m hm
      change Δ ≤ a e m - a e (oL e)
      linarith
  gap_pos := hK.gap_pos
  card_support_le := hK.card_support_le
  one_le := hK.one_le
  card_terms_le := by
    intro s
    convert hK.card_terms_le s
  nonneg := mul_nonneg (by positivity) hK.nonneg
  weak := hK.weak
  mem_localAlgebra := hg.couplingTerm_mem_localAlgebra hS
  bounded i := (hK.isL2Bounded_couplingTerm hS i).of_basisInner_eq basisInner_vertexLinkBasis
  isAdjoint x y := by
    rw [basisInner_vertexLinkBasis]
    exact hH x y

/-- The min–max values of the Hamiltonian in terms of those of the perturbed sum over the sites. -/
theorem IsWeak.minMaxValueOn_zero_eq {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    (hL : L ≠ ⊥) : minMaxValueOn (productBasis bM bL) (K.fermionicHamiltonian τ) L 0 =
      minMaxValueOn (vertexLinkBasis bM bL)
        (energyEnd (vertexLinkBasis bM bL) (siteEnergy oM oL w a) + ∑ i, K.couplingTerm τ i) L 0 +
          bareVacuumEnergy oM oL w a := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  rw [hg.fermionicHamiltonian_eq, ← minMaxValueOn_smul_one_add
    (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      (finrank_span_singleton hx0))
    ⟨_, fun e he ↦ le_of_mem_minMaxBoundsOn
      (fun x _ ↦ (hK.isWeakPerturbationOn hS hg hH).neg_le_re_basisInner x) he⟩]
  simp only [minMaxValueOn, minMaxBoundsOn, basisInner_vertexLinkBasis]

/-- **The gap at strong coupling with dynamical fermions**, uniformly in the size of the lattice and
without truncation of the links. If every link and every vertex has a gap `Δ` above its vacuum state
and the couplings are small, `2 e 2^{k/2} v d (k + 1) ≤ Δ`, every Rayleigh bound of the Hamiltonian
on a two-dimensional space of states is at least `E₀ + Δ - 2 e 2^{k/2} v d`, `E₀` the lowest min–max
value: at most one state has energy below. -/
theorem IsWeak.add_gap_le_of_mem_minMaxBoundsOn {e : ℝ}
    (he : e ∈ minMaxBoundsOn (productBasis bM bL) (K.fermionicHamiltonian τ) ⊤ 1) :
    minMaxValueOn (productBasis bM bL) (K.fermionicHamiltonian τ) ⊤ 0 +
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ≤ e := by
  have h := hK.isWeakPerturbationOn hS hg hH
  have htop : (⊤ : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))) ≠ ⊥ := fun h0 ↦
    (vertexLinkBasis bM bL).ne_zero (siteConfig oM oL)
      ((Submodule.mem_bot ℂ).1 (h0 ▸ Submodule.mem_top))
  rw [hK.minMaxValueOn_zero_eq hS hg hH htop]
  have he' : e - bareVacuumEnergy oM oL w a ∈ minMaxBoundsOn (vertexLinkBasis bM bL)
      (energyEnd (vertexLinkBasis bM bL) (siteEnergy oM oL w a) + ∑ i, K.couplingTerm τ i) ⊤ 1 := by
    rw [← add_mem_minMaxBoundsOn_iff (c := bareVacuumEnergy oM oL w a), sub_add_cancel,
      ← hg.fermionicHamiltonian_eq]
    simpa only [minMaxBoundsOn, basisInner_vertexLinkBasis] using he
  have h1 := h.add_le_of_mem_minMaxBoundsOn (q := parity (siteParity t oM))
    (fun x y ↦ parity_join (siteParity_siteConfig t oM oL))
    (fun x ↦ isCentral_fermionic (siteParity_siteConfig t oM oL) (isOddOrder_siteParity t oM))
    (hg.parity_eq hS) he'
  linarith

/-- **The ground state at strong coupling has the symmetries of the vacuum**: the lowest min–max
value on the range of an orthogonal projection that commutes with the electric and mass terms and
with the loops and hopping terms, and fixes the vacuum, is the one on all states. -/
theorem IsWeak.minMaxValueOn_range_eq
    {Q : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    (hQ : IsAdjoint (productBasis bM bL) Q Q) (hQ2 : Q * Q = Q)
    (hQ0 : Commute Q (∑ e, (GaugeSystem.tensor Λ link matter).linkEmb e (K.electric e) +
      ∑ v, (GaugeSystem.tensor Λ link matter).matterEmb v (K.mass v)))
    (hQA : Commute Q (∑ i, K.couplingTerm τ i))
    (hQo : Q (productBasis bM bL (oM, oL)) = productBasis bM bL (oM, oL)) :
    minMaxValueOn (productBasis bM bL) (K.fermionicHamiltonian τ) (LinearMap.range Q) 0 =
      minMaxValueOn (productBasis bM bL) (K.fermionicHamiltonian τ) ⊤ 0 := by
  have h := hK.isWeakPerturbationOn hS hg hH
  have ho : vertexLinkBasis bM bL (siteConfig oM oL) = productBasis bM bL (oM, oL) :=
    vertexLinkBasis_apply _ _ _
  have hne := (vertexLinkBasis bM bL).ne_zero (siteConfig oM oL)
  have htop : (⊤ : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))) ≠ ⊥ := fun h0 ↦
    hne ((Submodule.mem_bot ℂ).1 (h0 ▸ Submodule.mem_top))
  have hran : LinearMap.range Q ≠ ⊥ := fun h0 ↦ hne ((Submodule.mem_bot ℂ).1 (h0 ▸
    (⟨_, by rw [ho]; exact hQo⟩ : vertexLinkBasis bM bL (siteConfig oM oL) ∈ LinearMap.range Q)))
  rw [hK.minMaxValueOn_zero_eq hS hg hH htop, hK.minMaxValueOn_zero_eq hS hg hH hran]
  congr 1
  refine h.minMaxValueOn_range_eq (q := parity (siteParity t oM))
    (fun x y ↦ parity_join (siteParity_siteConfig t oM oL))
    (fun x ↦ isCentral_fermionic (siteParity_siteConfig t oM oL) (isOddOrder_siteParity t oM))
    (hg.parity_eq hS) (fun x y ↦ by rw [basisInner_vertexLinkBasis]; exact hQ x y) hQ2 ?_ hQA
    (by rw [ho]; exact hQo)
  have h1 : energyEnd (vertexLinkBasis bM bL) (siteEnergy oM oL w a) =
      ∑ e, (GaugeSystem.tensor Λ link matter).linkEmb e (K.electric e) +
        ∑ v, (GaugeSystem.tensor Λ link matter).matterEmb v (K.mass v) -
          ((bareVacuumEnergy oM oL w a : ℝ) : ℂ) • 1 := by
    rw [hg.sum_electric_add_sum_mass, add_sub_cancel_left]
  rw [h1]
  exact hQ0.sub_right ((Commute.one_right Q).smul_right _)

end Gap

end KogutSusskind

end GaugeSystem

end LGT

end
