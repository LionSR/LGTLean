/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ChargeDecayTorus

/-!
# No condensate of baryons at positive temperature in one and two dimensions

The baryon operators `B†_v = ψ†_{v,1} ⋯ ψ†_{v,N}` of fermions with `N` colours raise the number of
fermions by `N`. By `LGTLean/Examples/ChargeDecayTorus.lean` their correlations `ρ(B†_v B_w)` in the
Gibbs state on the gauge-invariant states decay in one and two dimensions, at every coupling and
every positive temperature, uniformly in the size of the torus:

* `LGT.YangMills.IsLinkBasis.norm_baryon_correlation_le_one`: exponentially in one dimension;
* `LGT.YangMills.IsLinkBasis.norm_baryon_correlation_le_two`: with a power of the distance in two.

The operators that change the number of fermions by a definite amount at each vertex are
`LGT.YangMills.MatterSites.IsCharged`; they are closed under products and contain the creation and
annihilation operators with their strings.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open GaugeSystem

section Charged

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {par : V → m → ℂ} {N : m → ℕ} {f : κ → ℕ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-- **An operator that raises the number of fermions at every vertex `v` by `c_v`.** -/
def IsCharged (N : m → ℕ) (c : V → ℝ) (X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) : Prop :=
  ∀ x y, (𝐁).repr (X (𝐁 y)) x ≠ 0 → ∀ v, (N (x (.inr v)).2 : ℝ) - N (y (.inr v)).2 = c v

omit [DecidableEq V] [DecidableEq E] in
theorem IsCharged.mul {c c' : V → ℝ} {X Y : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (hX : IsCharged N c X) (hY : IsCharged N c' Y) : IsCharged N (c + c') (X * Y) := by
  classical
  intro x y hxy v
  have h1 : (𝐁).repr ((X * Y) (𝐁 y)) x =
      ((𝐁).repr (Y (𝐁 y))).sum fun w z ↦ z * (𝐁).repr (X (𝐁 w)) x := by
    conv_lhs => rw [mul_apply_eq_comp, ← (𝐁).linearCombination_repr (Y (𝐁 y)),
      Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
    exact Finsupp.sum_congr fun w _ ↦ by
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [h1] at hxy
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hxy
  have h2 := hX x w (right_ne_zero_of_mul hw) v
  have h3 := hY w y (left_ne_zero_of_mul hw) v
  rw [Pi.add_apply, ← h2, ← h3]
  ring

omit [DecidableEq V] [DecidableEq E] in
theorem isCharged_one : IsCharged N 0 (1 : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) := by
  classical
  intro x y hxy v
  rw [one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply, ite_ne_right_iff] at hxy
  rw [hxy.1, sub_self, Pi.zero_apply]

omit [DecidableEq V] [DecidableEq E] in
/-- The charge of a product of operators of the same charge. -/
theorem isCharged_list_prod {c : V → ℝ} : ∀ {l : List (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))},
    (∀ X ∈ l, IsCharged N c X) → IsCharged N ((l.length : ℝ) • c) l.prod
  | [], _ => by simpa using isCharged_one
  | X :: l, h => by
    have h1 := (h X List.mem_cons_self).mul
      (isCharged_list_prod fun Y hY ↦ h Y (List.mem_cons_of_mem _ hY))
    rw [List.prod_cons, List.length_cons]
    convert h1 using 1
    push_cast
    rw [add_smul, one_smul, add_comm]

omit [DecidableEq V] [DecidableEq E] in
theorem isL2Bounded_list_prod : ∀ {l : List (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))},
    (∀ X ∈ l, IsL2Bounded 𝐁 X 1) → IsL2Bounded 𝐁 l.prod 1
  | [], _ => IsL2Bounded.one
  | X :: l, h => by
    rw [List.prod_cons]
    exact ((h X List.mem_cons_self).mul zero_le_one
      (isL2Bounded_list_prod fun Y hY ↦ h Y (List.mem_cons_of_mem _ hY))).mono (one_mul 1).le

variable [Fintype V] [Fintype E]

theorem isCharged_of_isPhased {c : V → ℝ} {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    (h : ∀ v, IsPhased (twist bm N b Λ matter 1 fun w ↦ expRealUnit ((Pi.single v 1 : V → ℝ) w)).val
      (Real.exp (c v) : ℂ) X) : IsCharged N c X := fun x y hxy v ↦ by
  have h1 := weightedNumber_sub_eq_of_isPhased (h v) hxy
  have h2 : ∀ x : E ⊕ V → κ × m,
      weightedNumber N (Pi.single v 1 : V → ℝ) x = N (x (.inr v)).2 := fun x ↦ by
    rw [weightedNumber, sum_eq_single v (fun w _ hw ↦ by rw [Pi.single_eq_of_ne hw, zero_mul])
      fun h ↦ absurd (mem_univ _) h, Pi.single_eq_same, one_mul]
  rwa [h2, h2] at h1

variable (hF : IsFermionMatter bm matter τ par) (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ)

include hF hN

/-- The operator `ψ†_v` raises the number at `v` by one, and `ψ_v` lowers it by one. -/
theorem isCharged_jw (v : V) (a : n) :
    letI := rankOrder r
    IsCharged N (Pi.single v 1) ((𝐒).jwCreation τ v a) ∧
      IsCharged N (Pi.single v (-1)) ((𝐒).jwAnnihilation τ v a) := by
  let _ := rankOrder r
  have key : ∀ w, ∃ ζ : V → ℂˣ, ζ = (fun u ↦ expRealUnit ((Pi.single w 1 : V → ℝ) u)) ∧
      (twist bm N b Λ matter 1 ζ).val = ((𝐒).matterRotation fun v ↦ numberUnit bm N (ζ v)).val ∧
      ((ζ v : ℂˣ) : ℂ) = Real.exp ((Pi.single v 1 : V → ℝ) w) ∧
      (((ζ v)⁻¹ : ℂˣ) : ℂ) = Real.exp ((Pi.single v (-1) : V → ℝ) w) := fun w ↦ by
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · have h1 : (𝐒).linkTranslation (1 : E → G) = 1 := by
        refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun e _ ↦ ?_).trans (one_pow _)
        change Units.map _ (((𝐒).link e).left 1) = 1
        rw [map_one, map_one]
      rw [twist, h1, mul_one]
    · change (Real.exp _ : ℂ) = _
      by_cases h : v = w
      · subst h
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]
    · rw [Units.val_inv_eq_inv_val]
      change (Real.exp _ : ℂ)⁻¹ = _
      rw [← Complex.ofReal_inv, ← Real.exp_neg]
      by_cases h : v = w
      · subst h
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), neg_zero]
  constructor <;> refine isCharged_of_isPhased (b := b) (bm := bm) (Λ := Λ) (matter := matter) fun w
    ↦ ?_ <;>
    obtain ⟨ζ, rfl, h1, h2, h3⟩ := key w <;> rw [h1]
  · rw [← h2, ← one_mul ((_ : ℂˣ) : ℂ)]
    exact (IsPhased.of_commute ((𝐒).commute_matterRotation_jwStringOn (fun v ↦
      commute_numberUnit (hF.string_apply v)) _)).mul
        ((𝐒).isPhased_matterRotation_matterEmb _ (hN.isPhased_creation _ v a))
  · rw [← h3, ← one_mul ((_ : ℂˣ) : ℂ)]
    exact (IsPhased.of_commute ((𝐒).commute_matterRotation_jwStringOn (fun v ↦
      commute_numberUnit (hF.string_apply v)) _)).mul
        ((𝐒).isPhased_matterRotation_matterEmb _ (hN.isPhased_annihilation _ v a))

end Charged

section Baryon

variable {G : Type*} [Group G] {Nc : ℕ} {D : G →* Matrix (Fin Nc) (Fin Nc) ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (b : Module.Basis κ ℂ (Space D))
  (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))
  (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ) {par : V → m → ℂ} {N : m → ℕ} {f : κ → ℕ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-- **The operator `ψ†_{v,1} ⋯ ψ†_{v,N}`** that creates a baryon at the vertex `v`. -/
def baryonCreation (v : V) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  ((List.finRange Nc).map ((𝐒).jwCreation τ v)).prod

/-- **The operator `ψ_{v,N} ⋯ ψ_{v,1}`** that annihilates a baryon at the vertex `v`. -/
def baryonAnnihilation (v : V) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  letI := rankOrder r
  ((List.finRange Nc).reverse.map ((𝐒).jwAnnihilation τ v)).prod

variable {b bm Λ matter τ} (hF : IsFermionMatter bm matter τ par)

include hF

theorem isAdjoint_baryonCreation (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (v : V) :
    IsAdjoint 𝐁 (baryonCreation b bm Λ matter τ r v) (baryonAnnihilation b bm Λ matter τ r v) := by
  let _ := rankOrder r
  have hS := hF.isUnitary (Λ := Λ) hU
  rw [baryonCreation, baryonAnnihilation]
  induction List.finRange Nc with
  | nil => exact IsAdjoint.one
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    exact (hS.isAdjoint_jwAnnihilation v a).symm.mul ih

theorem isL2Bounded_baryon (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (v : V) :
    IsL2Bounded 𝐁 (baryonCreation b bm Λ matter τ r v) 1 ∧
      IsL2Bounded 𝐁 (baryonAnnihilation b bm Λ matter τ r v) 1 := by
  let _ := rankOrder r
  have hS := hF.isUnitary (Λ := Λ) hU
  constructor <;> refine isL2Bounded_list_prod fun X hX ↦ ?_ <;>
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hX
  · exact hS.isL2Bounded_jwCreation v a
  · exact hS.isL2Bounded_jwAnnihilation v a

/-- The operators of a baryon change the number of fermions at their vertex by `N`. -/
theorem isCharged_baryon (hN : IsNumberedMatter bm matter N) (v : V) :
    IsCharged N (Pi.single v (Nc : ℝ)) (baryonCreation b bm Λ matter τ r v) ∧
      IsCharged N (Pi.single v (-Nc : ℝ)) (baryonAnnihilation b bm Λ matter τ r v) := by
  let _ := rankOrder r
  constructor
  · have h1 := isCharged_list_prod (N := N) (c := Pi.single v 1)
      (l := (List.finRange Nc).map ((𝐒).jwCreation τ v)) fun X hX ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hX
        exact (isCharged_jw hF hN r v a).1
    rwa [List.length_map, List.length_finRange, ← Pi.single_smul, smul_eq_mul, mul_one] at h1
  · have h1 := isCharged_list_prod (N := N) (c := Pi.single v (-1))
      (l := (List.finRange Nc).reverse.map ((𝐒).jwAnnihilation τ v)) fun X hX ↦ by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hX
        exact (isCharged_jw hF hN r v a).2
    rwa [List.length_map, List.length_reverse, List.length_finRange, ← Pi.single_smul, smul_eq_mul,
      mul_neg_one] at h1

end Baryon

/-- An operator that moves the charge `q` from `w` to `v` satisfies the hypothesis of the theorems
on the decay of charged correlations. -/
theorem IsCharged.transfer {κ m V E : Type*} [DecidableEq V] {N : m → ℕ} {v w : V} (hvw : v ≠ w)
    {q : ℝ} {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ}
    (hXb : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) X C)
    (hX : IsCharged N (Pi.single v q + Pi.single w (-q)) X) (x y : E ⊕ V → κ × m)
    (hxy : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) X (ketL2 y) x ≠ 0) :
    (∀ u, u ∉ ({w} : Finset V) → u ∉ ({v} : Finset V) → N (x (.inr u)).2 = N (y (.inr u)).2) ∧
      ∑ u ∈ ({v} : Finset V), ((N (x (.inr u)).2 : ℝ) - N (y (.inr u)).2) = q := by
  rw [LocalCutoff.extendL2_ketL2_apply hXb] at hxy
  have h1 := hX x y hxy
  constructor
  · intro u hw hv
    have h2 := h1 u
    rw [Pi.add_apply, Pi.single_eq_of_ne (by simpa using hv), Pi.single_eq_of_ne (by simpa using
      hw),
      add_zero, sub_eq_zero] at h2
    exact_mod_cast h2
  · rw [sum_singleton, h1 v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hvw, add_zero]

end MatterSites

open MatterSites MatterLattice GaugeSystem

/-- **No condensate of baryons in one dimension**, at every coupling and every positive
temperature. In the Gibbs state on the gauge-invariant states of a compact group of `N × N` matrices
with fermions on the cycle of length `L`, the correlation of the operators
`B†_v = ψ†_{v,1} ⋯ ψ†_{v,N}` of two vertices `v ≠ w` satisfies

`|ρ(B†_v B_w)| ≤ exp (-N |v - w| / (4 (8 t₀ β₀ + 1)))`,

for all `L`, all electric couplings `a_e ≥ 0`, all couplings `β_p` of any finite set of loops and
all masses `M_v ≥ 0`. -/
theorem IsLinkBasis.norm_baryon_correlation_le_one {G : Type*} [Group G] {Nc : ℕ}
  {D : G →* Matrix (Fin Nc) (Fin Nc) ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin Nc) ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {P η : Type*} [Fintype P] {L : ℕ}
    [NeZero L]
    {matter : (Fin 1 → ZMod L) → Matter D (Module.End ℂ Mm)} {τ : (Fin 1 → ZMod L) → Module.End ℂ
    Mm} {par : (Fin 1 → ZMod L) → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : Fin 1 → ZMod L, (hypercubicTorus L 1).Path x x}
    {a : (Fin 1 → ZMod L) × Fin 1 → ℝ} {M : (Fin 1 → ZMod L) → m → ℝ} {β : P → ℂ}
    {t : (Fin 1 → ZMod L) × Fin 1 → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : (Fin 1 → ZMod L) ↪ ℕ) (ha : ∀ e, 0 ≤ a e)
    (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × m)} {lam p : η → ℝ}
    {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm
    (hypercubicTorus L 1) matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm (hypercubicTorus L 1) matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm (hypercubicTorus L 1) matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (ht₀ : 0 ≤ t₀) {v w : Fin 1 → ZMod L} (hvw : v ≠ w) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, extendL2
      (configBasisL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × m))
      (baryonCreation b bm (hypercubicTorus L 1) matter τ r v * baryonAnnihilation b bm
      (hypercubicTorus L 1) matter τ r w)
      (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ Real.exp (-((Nc : ℝ) / (4 * (8 * t₀ * β₀ + 1)) * latticeDist w v)) := by
  have hX := (isCharged_baryon (b := b) (Λ := hypercubicTorus L 1) r hF hN v).1.mul
    (isCharged_baryon (b := b) (Λ := hypercubicTorus L 1) r hF hN w).2
  have hXb := ((isL2Bounded_baryon (b := b) (Λ := hypercubicTorus L 1) r hF hf v).1.mul zero_le_one
    (isL2Bounded_baryon (b := b) (Λ := hypercubicTorus L 1) r hF hf w).2).mono (one_mul 1).le
  have h1 := hb.norm_charged_mean_le_one hT hc₀ hf hF hN r ha hM hmass ht hβ₀ hψ hψP hψc
    (singleton_nonempty w) (hX.transfer hvw hXb) (ℓ := latticeDist w v) (fun u hu u' hu' ↦ by
      rw [mem_singleton.1 hu, mem_singleton.1 hu']) ht₀ hx₀
  refine h1.trans ((mul_le_of_le_one_left (by positivity) (norm_extendL2_le zero_le_one
    hXb)).trans_eq
    ?_)
  rw [card_singleton, Nat.cast_one, mul_one, Fintype.card_fin, Nat.abs_cast]
  have h2 : ((Nc : ℝ) ^ 2 / (4 * (8 * Nc * t₀ * β₀ + Nc))) = Nc / (4 * (8 * t₀ * β₀ + 1)) := by
    rcases eq_or_ne (Nc : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [h2]

/-- **No condensate of baryons in two dimensions**, at every coupling and every positive
temperature. In the Gibbs state on the gauge-invariant states of a compact group of `N × N` matrices
with fermions on the torus `(ℤ/L)²`, the correlation of the operators
`B†_v = ψ†_{v,1} ⋯ ψ†_{v,N}` of two vertices `v ≠ w` satisfies

`|ρ(B†_v B_w)| ≤ (|v - w| + 1)^{-η}` with `η = N / (4 (32 t₀ β₀ + 1))`,

for all `L`, all electric couplings `a_e ≥ 0`, all couplings `β_p` of any finite set of loops and
all masses `M_v ≥ 0`. -/
theorem IsLinkBasis.norm_baryon_correlation_le_two {G : Type*} [Group G] {Nc : ℕ}
  {D : G →* Matrix (Fin Nc) (Fin Nc) ℂ} {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm]
    [Module ℂ Mm] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin Nc) ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {bm : Module.Basis m ℂ Mm}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T) (hc₀ : 0 < c₀) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {μ₀ : m} {P η : Type*} [Fintype P] {L : ℕ}
    [NeZero L]
    {matter : (Fin 2 → ZMod L) → Matter D (Module.End ℂ Mm)} {τ : (Fin 2 → ZMod L) → Module.End ℂ
    Mm} {par : (Fin 2 → ZMod L) → m → ℂ}
    {N : m → ℕ} {plaq : P → Σ x : Fin 2 → ZMod L, (hypercubicTorus L 2).Path x x}
    {a : (Fin 2 → ZMod L) × Fin 2 → ℝ} {M : (Fin 2 → ZMod L) → m → ℝ} {β : P → ℂ}
    {t : (Fin 2 → ZMod L) × Fin 2 → ℂ} {β₀ t₀ : ℝ} (hF : IsFermionMatter bm matter τ par)
    (hN : IsNumberedMatter bm matter N) (r : (Fin 2 → ZMod L) ↪ ℕ) (ha : ∀ e, 0 ≤ a e)
    (hM : ∀ v ν, 0 ≤ M v ν)
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ)))
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hβ₀ : 0 < β₀)
    {ψ : η → ConfigL2 (((Fin 2 → ZMod L) × Fin 2) ⊕ (Fin 2 → ZMod L)) (κ × m)} {lam p : η → ℝ}
    {z : ℝ}
    (hψ : IsThermalFamily (latticeEnergy ev a M) (∑ i, fermionCoupling b bm
    (hypercubicTorus L 2) matter τ r plaq β t i)
      β₀ ψ lam p z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm (hypercubicTorus L 2) matter o μ₀)
    (hψc : ∀ x ∈ physicalSubspace b bm (hypercubicTorus L 2) matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (ht₀ : 0 ≤ t₀) {v w : Fin 2 → ZMod L} (hvw : v ≠ w) {x₀ : ℂ}
    (hx₀ : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, extendL2
      (configBasisL2 (((Fin 2 → ZMod L) × Fin 2) ⊕ (Fin 2 → ZMod L)) (κ × m))
      (baryonCreation b bm (hypercubicTorus L 2) matter τ r v * baryonAnnihilation b bm
      (hypercubicTorus L 2) matter τ r w)
      (ψ k)⟫_ℂ) x₀) :
    ‖x₀‖ ≤ ((latticeDist w v : ℝ) + 1) ^ (-((Nc : ℝ) / (4 * (32 * t₀ * β₀ + 1)))) := by
  have hX := (isCharged_baryon (b := b) (Λ := hypercubicTorus L 2) r hF hN v).1.mul
    (isCharged_baryon (b := b) (Λ := hypercubicTorus L 2) r hF hN w).2
  have hXb := ((isL2Bounded_baryon (b := b) (Λ := hypercubicTorus L 2) r hF hf v).1.mul zero_le_one
    (isL2Bounded_baryon (b := b) (Λ := hypercubicTorus L 2) r hF hf w).2).mono (one_mul 1).le
  have h1 := hb.norm_charged_mean_le_two hT hc₀ hf hF hN r ha hM hmass ht hβ₀ hψ hψP hψc
    (singleton_nonempty w) (hX.transfer hvw hXb) (ℓ := latticeDist w v) (fun u hu u' hu' ↦ by
      rw [mem_singleton.1 hu, mem_singleton.1 hu']) ht₀ hx₀
  refine h1.trans ((mul_le_of_le_one_left (by positivity) (norm_extendL2_le zero_le_one
    hXb)).trans_eq
    ?_)
  rw [card_singleton, Nat.cast_one, mul_one, Fintype.card_fin, Nat.abs_cast]
  have h2 : ((Nc : ℝ) ^ 2 / (4 * (32 * Nc * t₀ * β₀ + Nc))) = Nc / (4 * (32 * t₀ * β₀ + 1)) := by
    rcases eq_or_ne (Nc : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [h2]

end YangMills

end LGT
