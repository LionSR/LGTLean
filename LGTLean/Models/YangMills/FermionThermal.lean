/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionEntropy
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Reduction.ThermalAreaLaw

/-!
# The thermal area law for a lattice gauge theory with fermions, at every coupling

The Hamiltonian is `H = ∑_s u_s + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, with
energies `u_s ≥ 0` of the links and vertices that are not bounded, for a group of `N × N` matrices
and canonical fermions with the Jordan–Wigner strings of an order `r` of the vertices
(`LGTLean/Models/YangMills/FermionTerms.lean`).

**The regions.** For a set `A` of vertices the order is changed to `r'`, in which the vertices of
`A` come first. In this order the terms on the vertices of `A` and the links that begin there are
operators on these sites, and **so are the terms on the vertices and links of the complement**,
because the parts of the strings on `A` cancel
(`LGT.YangMills.MatterSites.IsFermionMatter.fermionCoupling_mem_region`). The entropies of the two
parts are those of the sites in this order. On the operators of even parity in the fermions this is
the state of the fermions in `A` and of those in the complement.

**The theorem** (`LGT.YangMills.MatterSites.IsFermionMatter.thermal_siteEntropy_add_le`). Let `ρ` be
a Gibbs state of `H` at the inverse temperature `β`, and let `|β_p|, |t_e| ≤ B`. For every `A`

`S(ρ_A) + S(ρ_{Aᶜ}) ≤ S(ρ) + 4 β N B |∂A|`,

with `∂A` the plaquettes and hopping terms that act on sites of both parts. There is no condition on
the size of the couplings, on the temperature, or on the masses, and there is no gap in the
hypotheses.
-/

open ManyBody Matrix LGT.FluxTail
open scoped InnerProductSpace TensorProduct lp ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {f : κ → ℕ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-! ### The operators of a set of sites -/

theorem isBoundedLocal_matterEmb {S : Finset (E ⊕ V)} {v : V} (hv : .inr v ∈ S)
    {a a' : Module.End ℂ Mm} (ha : HasDefect bm a a') :
    IsBoundedLocal S ((𝐒).matterEmb v a) := by
  have h1 : IsL2Bounded 𝐁 ((𝐒).matterEmb v a) 1 :=
    (ha.map (b' := 𝐁) (matterAlg E b bm v) (isAdjoint_matterAlg v)).isL2Bounded
  have h2 : (𝐒).matterEmb v a =
      siteAction (b.tensorProduct bm) (.inr v) (a.lTensor (Space D)) := rfl
  refine IsBoundedLocal.mono (Λ := {.inr v}) ⟨1, zero_le_one, h1, ?_⟩
    (Finset.singleton_subset_iff.2 hv)
  rw [h2] at h1 ⊢
  exact extendL2_siteAction_mem _ h1

theorem isBoundedLocal_linkAlg {S : Finset (E ⊕ V)} {e : E} (he : .inl e ∈ S)
    {a a' : Module.End ℂ (Space D)} (ha : HasDefect b a a') :
    IsBoundedLocal S (linkAlg V b bm e a) := by
  have h1 : IsL2Bounded 𝐁 (linkAlg V b bm e a) 1 :=
    (ha.map (b' := 𝐁) (linkAlg V b bm e) (isAdjoint_linkAlg e)).isL2Bounded
  have h2 : linkAlg V b bm e a =
      siteAction (b.tensorProduct bm) (.inl e) (a.rTensor Mm) := rfl
  refine IsBoundedLocal.mono (Λ := {.inl e}) ⟨1, zero_le_one, h1, ?_⟩
    (Finset.singleton_subset_iff.2 he)
  rw [h2] at h1 ⊢
  exact extendL2_siteAction_mem _ h1

theorem isBoundedLocal_sum {ι : Type*} {S : Finset (E ⊕ V)}
    {F : ι → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (s : Finset ι)
    (h : ∀ i ∈ s, IsBoundedLocal S (F i)) : IsBoundedLocal S (∑ i ∈ s, F i) :=
  Finset.sum_induction _ (IsBoundedLocal S) (fun _ _ h h' ↦ h.add h') .zero h

theorem isBoundedLocal_wilsonLine (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    {S : Finset (E ⊕ V)} : ∀ {x y : V} (p : Λ.Path x y), (∀ e ∈ p.links, .inl e ∈ S) →
      ∀ i j : n, IsBoundedLocal S ((𝐒).wilsonLine p i j)
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [.one, .zero]
  | _, _, .forward e p, h, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at h
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact isBoundedLocal_sum _ fun k _ ↦ (isBoundedLocal_linkAlg h.1
      (HasDefect.of_unitary hU.isAdjoint hU.inv_mul i k)).mul
        (isBoundedLocal_wilsonLine hU p h.2 k j)
  | _, _, .backward e p, h, i, j => by
    rw [Lattice.Path.links, Finset.forall_mem_insert] at h
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact isBoundedLocal_sum _ fun k _ ↦ (isBoundedLocal_linkAlg h.1
      (HasDefect.of_unitary hU.symm.isAdjoint hU.symm.inv_mul i k)).mul
        (isBoundedLocal_wilsonLine hU p h.2 k j)

theorem isBoundedLocal_jwStringOn (hτ : ∀ v, τ v * τ v = 1) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))
    {S : Finset (E ⊕ V)} (s : Finset V) (hs : ∀ v ∈ s, .inr v ∈ S) :
    IsBoundedLocal S ((𝐒).jwStringOn τ s) := by
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty]; exact .one
  | insert w s hw ih =>
    rw [Finset.forall_mem_insert] at hs
    rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 hw),
      jwStringOn_singleton]
    exact (isBoundedLocal_matterEmb hs.1 (.of_involution (hτa w) (hτ w))).mul (ih hs.2)

/-- **A hopping term whose strings agree on a set `K` of vertices** acts on the other vertices of
the strings, its two ends and its links. -/
theorem isBoundedLocal_fermionHopping (hτ : ∀ v, τ v * τ v = 1)
    (hτa : ∀ v, IsAdjoint bm (τ v) (τ v)) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : V ↪ ℕ) {S : Finset (E ⊕ V)} {K : Finset V}
    {x y : V} (p : Λ.Path x y) (hx : x ∉ K) (hxS : .inr x ∈ S) (hyS : .inr y ∈ S)
    (hp : ∀ e ∈ p.links, .inl e ∈ S)
    (hKx : K ⊆ rankBelow r x) (hKy : K ⊆ rankBelow r y)
    (hSx : ∀ v ∈ rankBelow r x, v ∉ K → .inr v ∈ S)
    (hSy : ∀ v ∈ rankBelow r y, v ∉ K → .inr v ∈ S) :
    letI := rankOrder r
    IsBoundedLocal S ((𝐒).fermionHopping τ p) := by
  let _ := rankOrder r
  have hstr : ∀ v : V, K ⊆ rankBelow r v → (𝐒).jwString τ v =
      (𝐒).jwStringOn τ K * (𝐒).jwStringOn τ (rankBelow r v \ K) := fun v hK ↦ by
    rw [← (𝐒).jwStringOn_union τ Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK]
    rfl
  set Z := (𝐒).jwStringOn τ K with hZ
  have hZ2 : Z * Z = 1 := (𝐒).jwStringOn_mul_self τ hτ K
  have h1 : (𝐒).fermionHopping τ p = ∑ i, ((𝐒).jwStringOn τ (rankBelow r x \ K) *
      (𝐒).creation x i) * ∑ j, (𝐒).wilsonLine p i j *
        ((𝐒).jwStringOn τ (rankBelow r y \ K) * (𝐒).annihilation y j) := by
    simp only [fermionHopping, dotProduct, Matrix.mulVec, jwCreation, jwAnnihilation, hstr x hKx,
      hstr y hKy]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 : Commute Z ((𝐒).jwStringOn τ (rankBelow r x \ K) * (𝐒).creation x i) :=
      ((𝐒).commute_jwStringOn τ Finset.disjoint_sdiff).mul_right
        ((𝐒).commute_jwStringOn_matterEmb τ hx _)
    have h3 : Commute Z ((𝐒).wilsonLine p i j) :=
      Finset.noncommProd_commute _ _ _ _ (fun v _ ↦
        ((𝐒).commute_matterEmb_wilsonLine v _ p i j).symm) |>.symm
    set X := (𝐒).jwStringOn τ (rankBelow r x \ K) * (𝐒).creation x i
    set Y := (𝐒).jwStringOn τ (rankBelow r y \ K) * (𝐒).annihilation y j
    set W := (𝐒).wilsonLine p i j
    calc _ = Z * X * (W * (Z * Y)) := by simp only [X, Y, mul_assoc]
      _ = X * Z * (Z * W * Y) := by rw [h2.eq, h3.eq]; simp only [mul_assoc]
      _ = X * (Z * Z) * W * Y := by simp only [mul_assoc]
      _ = _ := by rw [hZ2, mul_one, mul_assoc]
  rw [h1]
  refine isBoundedLocal_sum _ fun i _ ↦ IsBoundedLocal.mul (.mul ?_ ?_)
    (isBoundedLocal_sum _ fun j _ ↦ .mul (isBoundedLocal_wilsonLine hU p hp i j) (.mul ?_ ?_))
  · exact isBoundedLocal_jwStringOn hτ hτa _ fun v hv ↦
      hSx v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  · exact isBoundedLocal_matterEmb hxS ((hM x).creation i)
  · exact isBoundedLocal_jwStringOn hτ hτa _ fun v hv ↦
      hSy v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  · exact isBoundedLocal_matterEmb hyS ((hM y).annihilation j)

namespace IsFermionMatter

variable (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

include h hU

/-- A term is an operator on every set `S` of sites that contains its sites and, for every vertex of
`S`, the vertices before it that are not in a set `K` before all vertices of `S`. -/
theorem fermionCoupling_mem_region_of {r : V ↪ ℕ} {p : P ⊕ E} {S : Finset (E ⊕ V)} {K : Finset V}
    (hK : ∀ x, .inr x ∈ S → x ∉ K ∧ K ⊆ rankBelow r x ∧ ∀ v ∈ rankBelow r x, v ∉ K → .inr v ∈ S)
    (hS : fermionSites plaq p ⊆ S) :
    fermionCoupling b bm Λ matter τ r plaq β t p ∈ (configNet (E ⊕ V) (κ × m)).region S := by
  let _ := rankOrder r
  suffices h1 : IsBoundedLocal S (Sum.elim β t p • fermionTerm b bm Λ matter τ r plaq p +
      star (Sum.elim β t p) • fermionTermAdjoint b bm Λ matter τ r plaq p) from h1.choose_spec.2.2
  have hloop : ∀ {x : V} (c : Λ.Path x x), (∀ e ∈ c.links, .inl e ∈ S) →
      IsBoundedLocal S ((𝐒).wilsonLoop c) := fun c hc ↦
    isBoundedLocal_sum _ fun i _ ↦ isBoundedLocal_wilsonLine hU c hc i i
  have hhop : ∀ {x y : V} (c : Λ.Path x y), .inr x ∈ S → .inr y ∈ S →
      (∀ e ∈ c.links, .inl e ∈ S) → IsBoundedLocal S ((𝐒).fermionHopping τ c) :=
    fun {x y} c hx hy hc ↦ isBoundedLocal_fermionHopping h.mul_self h.isAdjoint_string hU
      h.unitary r c (hK x hx).1 hx hy hc (hK x hx).2.1 (hK y hy).2.1
      (hK x hx).2.2 (hK y hy).2.2
  refine IsBoundedLocal.add (.smul ?_ _) (.smul ?_ _)
  · rcases p with p | e
    · exact hloop _ fun e he ↦ hS (Finset.mem_map_of_mem _ he)
    · refine hhop (.forward e (.nil _)) (hS (by simp [fermionSites, hopSites]))
        (hS (by simp [fermionSites, hopSites])) fun e' he' ↦ hS ?_
      obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
      simp [fermionSites, hopSites]
  · rcases p with p | e
    · exact hloop _ fun e he ↦ hS (Finset.mem_map_of_mem _
        (by rwa [Lattice.Path.links_reverse] at he))
    · refine hhop (.backward e (.nil _)) (hS (by simp [fermionSites, hopSites]))
        (hS (by simp [fermionSites, hopSites])) fun e' he' ↦ hS ?_
      obtain rfl : e' = e := by simpa [Lattice.Path.links] using he'
      simp [fermionSites, hopSites]

/-- **The terms on one side of the cut are operators on this side**, in an order in which the
vertices of `A` come first, for every set `S` of sites with the vertices `A`. -/
theorem fermionCoupling_mem_region' {r : V ↪ ℕ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w ∉ A, r v < r w) {S : Finset (E ⊕ V)} (hSA : ∀ v, .inr v ∈ S ↔ v ∈ A)
    (p : P ⊕ E) :
    (fermionSites plaq p ⊆ S → fermionCoupling b bm Λ matter τ r plaq β t p ∈
        (configNet (E ⊕ V) (κ × m)).region S) ∧
    (fermionSites plaq p ⊆ Sᶜ → fermionCoupling b bm Λ matter τ r plaq β t p ∈
        (configNet (E ⊕ V) (κ × m)).region Sᶜ) := by
  constructor
  · refine h.fermionCoupling_mem_region_of hU (K := ∅) fun x hx ↦
      ⟨Finset.notMem_empty x, Finset.empty_subset _, fun v hv _ ↦ ?_⟩
    rw [hSA] at hx ⊢
    by_contra hvA
    exact (hA x hx v hvA).not_gt (Finset.mem_filter.1 hv).2
  · refine h.fermionCoupling_mem_region_of hU (K := A) fun x hx ↦ ?_
    rw [Finset.mem_compl, hSA] at hx
    refine ⟨hx, fun v hv ↦ Finset.mem_filter.2 ⟨Finset.mem_univ v, hA v hv x hx⟩, fun v _ hvA ↦ ?_⟩
    rwa [Finset.mem_compl, hSA]

/-- **The terms on one side of the cut are operators on this side**, in an order in which the
vertices of `A` come first: the terms on the vertices of `A` and the links that begin there, and
those on the vertices of the complement and the links that begin there. -/
theorem fermionCoupling_mem_region {r : V ↪ ℕ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w ∉ A, r v < r w) (p : P ⊕ E) :
    (fermionSites plaq p ⊆ regionSites Λ A →
      fermionCoupling b bm Λ matter τ r plaq β t p ∈
        (configNet (E ⊕ V) (κ × m)).region (regionSites Λ A)) ∧
    (fermionSites plaq p ⊆ (regionSites Λ A)ᶜ →
      fermionCoupling b bm Λ matter τ r plaq β t p ∈
        (configNet (E ⊕ V) (κ × m)).region (regionSites Λ A)ᶜ) :=
  h.fermionCoupling_mem_region' hU hA (fun _ ↦ inr_mem_regionSites) p

/-- The norm of a term. -/
theorem norm_fermionCoupling_le' (r : V ↪ ℕ) {B : ℝ} (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B)
    (p : P ⊕ E) : ‖fermionCoupling b bm Λ matter τ r plaq β t p‖ ≤ 2 * Fintype.card n * B := by
  refine (norm_extendL2_le (by positivity) (h.isL2Bounded_smul_add hU r _ p)).trans ?_
  have hB := norm_coupling_le hβ ht p
  calc 2 * ‖(Sum.elim β t p : ℂ)‖ * Fintype.card n ≤ 2 * B * Fintype.card n := by gcongr
    _ = _ := by ring

variable [Fintype P] {η : Type*} {u : E ⊕ V → κ × m → ℝ} {β₀ : ℝ}
  {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam w : η → ℝ} {z : ℝ}

omit hU in
variable (b bm Λ matter τ) in
/-- The eigenvectors in the order in which the vertices of `A` come first. -/
def reorderedFamily (r : V ↪ ℕ) (A : Finset V) (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (k : η) :
    ConfigL2 (E ⊕ V) (κ × m) := reorderL2 b bm Λ matter τ r (firstRank r A) (ψ k)

/-- The eigenvectors in the new order are a Gibbs state of the Hamiltonian in the new order. -/
theorem isThermalFamily_reorder (r : V ↪ ℕ) (A : Finset V)
    (hψ : IsThermalFamily (fun k ↦ ∑ s, u s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam w z) :
    IsThermalFamily (fun k ↦ ∑ s, u s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ (firstRank r A) plaq β t p) β₀
      (reorderedFamily b bm Λ matter τ r A ψ) lam w z := by
  classical
  set r' := firstRank r A with hr'
  set R := reorderL2 b bm Λ matter τ r r' with hR
  have hRi : ∀ x y, ⟪R x, R y⟫_ℂ = ⟪x, y⟫_ℂ :=
    reorderL2_isometry h.string_apply h.mul_self h.isAdjoint_string r r'
  have hRx : ∀ x k, R x k = orderValue q r r' k * x k :=
    reorderL2_apply h.string_apply h.mul_self h.isAdjoint_string r r'
  exact
    { orthonormal := by
        have h2 := hψ.orthonormal
        rw [orthonormal_iff_ite] at h2 ⊢
        intro i j
        exact (hRi _ _).trans (h2 i j)
      eigen := fun k x ↦ by
        have h2 : (∑ p, fermionCoupling b bm Λ matter τ r' plaq β t p) * R =
            R * ∑ p, fermionCoupling b bm Λ matter τ r plaq β t p := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ h.fermionCoupling_reorderL2 hU r r' p
        have h3 := DFunLike.congr_fun h2 (ψ k)
        rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
        change _ * R (ψ k) x + (∑ p, fermionCoupling b bm Λ matter τ r' plaq β t p) (R (ψ k)) x =
          _ * R (ψ k) x
        rw [h3, hRx, hRx]
        linear_combination orderValue q r r' x * hψ.eigen k x
      pos := hψ.pos
      weight_eq := hψ.weight_eq
      hasSum := hψ.hasSum }

open Classical in
/-- The plaquettes and hopping terms that act on sites of the region of `A` and on others. -/
def _root_.LGT.YangMills.MatterSites.crossingTerms (plaq : P → Σ x : V, Λ.Path x x)
    (A : Finset V) : Finset (P ⊕ E) :=
  Finset.univ.filter fun p ↦
    ¬fermionSites plaq p ⊆ regionSites Λ A ∧ ¬fermionSites plaq p ⊆ (regionSites Λ A)ᶜ

/-- **The thermal area law for a lattice gauge theory with fermions**, without a cutoff, at every
coupling and every temperature. Let `ψ_k` be an orthonormal basis of eigenvectors of
`H = ∑_s u_s + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, `u_s ≥ 0`, with the Gibbs
weights at the inverse temperature `β₀ > 0`, and let `|β_p|, |t_e| ≤ B`. For every set `A` of
vertices the entropies of the region of `A` and of its complement add up to at most
`S(ρ) + 4 β₀ N B |∂A|`, `N` the size of the matrices. -/
theorem thermal_siteEntropy_add_le (r : V ↪ ℕ)
    (hψ : IsThermalFamily (fun k ↦ ∑ s, u s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam w z)
    (hψ1 : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) (hu : ∀ s k, 0 ≤ u s k)
    (hβ₀ : 0 < β₀) {B : ℝ} (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (A : Finset V) :
    siteEntropy (reorderedFamily b bm Λ matter τ r A ψ) w (regionSites Λ A) +
        siteEntropy (reorderedFamily b bm Λ matter τ r A ψ) w (regionSites Λ A)ᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (w k)) +
        ENNReal.ofReal (4 * β₀ * Fintype.card n * B * (crossingTerms plaq A).card) := by
  classical
  set r' := firstRank r A with hr'
  set R := reorderL2 b bm Λ matter τ r r' with hR
  have hR2 : ∀ x, R (R x) = x :=
    reorderL2_reorderL2 h.string_apply h.mul_self h.isAdjoint_string r r'
  have hRi : ∀ x y, ⟪R x, R y⟫_ℂ = ⟪x, y⟫_ℂ :=
    reorderL2_isometry h.string_apply h.mul_self h.isAdjoint_string r r'
  have h1 := h.isThermalFamily_reorder hU r A hψ
  have h2 := h1.siteEntropy_add_le (fun x ↦ by
      have h3 := hψ1 (R x)
      have h4 : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h5 := hRi x x
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
        exact_mod_cast h5
      rw [h4] at h3
      refine h3.congr_fun fun k ↦ ?_
      rw [← hRi (ψ k), hR2]
      rfl) hu (fun p ↦ h.isSelfAdjoint hU r' p) hβ₀ (regionSites Λ A)
    (C := crossingTerms plaq A) fun p hp ↦ by
      have h3 := h.fermionCoupling_mem_region (β := β) (t := t) (plaq := plaq) hU
        (firstRank_lt r A) p
      by_cases h4 : fermionSites plaq p ⊆ regionSites Λ A
      · exact .inl (h3.1 h4)
      · refine .inr (h3.2 ?_)
        by_contra h5
        exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h4, h5⟩)
  refine h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have h3 := Finset.sum_le_card_nsmul (crossingTerms plaq A) _ _ fun p _ ↦
    h.norm_fermionCoupling_le' (Λ := Λ) (plaq := plaq) hU r' hβ ht p
  rw [nsmul_eq_mul] at h3
  calc _ ≤ 2 * β₀ * ((crossingTerms plaq A).card * (2 * Fintype.card n * B)) := by gcongr
    _ = _ := by ring

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
