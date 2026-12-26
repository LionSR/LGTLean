/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.CreatedStates
import LGTLean.Reduction.EnergyLevels
import LGTLean.Reduction.SecondOrderBand
import LGTLean.Reduction.SinglePattern

/-!
# A band above one pattern as a space of localized excitations

Let `H = ∑_b h_b + ∑_X V_X` as in `LGT.PatternGap.exists_levels`: the energies `h_b` vanish together
in the configuration `p` only, and the `V_X` have the size `a` relative to the energy. Let the sets
`X` belong to a class `𝒮` that contains the unions of its sets that meet, for example the connected
sets. Let `ε₀` be a value of `H₀ = ∑_b h_b` with the distance `δ` from the other values, and let
`Q` be the projection on the functions supported where `H₀ = ε₀`. If `a` is small, there are
operators `Z` and `h` with `Z* Z = Q` and `H Z = Z h` (`LGT.PatternGap.exists_local_band`), and the
matrix elements of `h - (E + ε₀) Q` between states with energy on the sets `B` and `B'` are at most

`C a (ε₀ + J) e^{-(κ₀ / 2) (N(B ∪ B') - N(B))}`,

where `N(B)` is the least number of sites of a set in `𝒮` that contains `B`
(`LGT.PatternGap.coverSize`). So `Z` maps the states of the unperturbed band to an orthonormal
frame of an invariant subspace of `H`, and in this frame `H` is a hopping matrix whose elements
decay exponentially with the distance of the excitations. The matrix elements `⟨Z φ, A Ω⟩` with the
state that a local operator `A` creates from the ground state `Ω` are those of `⟨φ, A 1_p⟩`, up to a
common factor and an error of the order `a` that decays in the same way. The constants do not depend
on the number of the sites.

*Proof.* The unitary operator of `LGT.PatternGap.exists_transform_family`, then
`LGT.exists_band_frame`, with the functions `F(x) = (κ₀ / 2) N(B ∪ {e : x_e ≠ p_e})`. If two
configurations with energy inside `X ∈ 𝒮` agree outside `X`, then their values of `N` differ at
most by `|X|`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-- The restrictions to the sets `{d ≤ n}` converge. -/
theorem tendsto_cut_le {X : Type*} (d : X → ℝ) (ψ : ℓ²(X, ℂ)) :
    Tendsto (fun n : ℕ ↦ cut {x | d x ≤ n} ψ) atTop (𝓝 ψ) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.1 (tendsto_cut ψ)) ε hε
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ x ∈ S, |d x|)
  refine ⟨n, fun m hm ↦ lt_of_le_of_lt ?_ (hS S le_rfl)⟩
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev, norm_sub_rev _ ψ]
  have h1 : ψ - cut {x | d x ≤ m} ψ =
      cut {x | d x ≤ m}ᶜ (ψ - cut (S : Set X) ψ) := by
    rw [sub_cut_apply, sub_cut_apply]
    refine lp.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ {x | d x ≤ m}ᶜ
    · have hxS : x ∈ (S : Set X)ᶜ := fun h0 ↦ hx (by
        have h2 := Finset.single_le_sum (f := fun x ↦ |d x|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_coe.1 h0)
        have h3 : (n : ℝ) ≤ m := by exact_mod_cast hm
        exact (le_abs_self (d x)).trans (h2.trans (hn.trans h3)))
      rw [cut_apply_of_mem hx, cut_apply_of_mem hx, cut_apply_of_mem hxS]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  rw [h1]
  exact norm_cut_apply_le _ _

/-- **The transform of an operator preserves a subspace** that the operator, the transformation, its
inverse and the bounded functions of `d ≥ 0` preserve. -/
theorem IsEquivalent.apply_mem_of_mem {X : Type*} {d : X → ℝ}
    {U A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : IsEquivalent d U A A') {F : Submodule ℂ ℓ²(X, ℂ)}
    (hF : IsClosed (F : Set ℓ²(X, ℂ)))
    (hd : ∀ (G : ℝ → ℝ) (M : ℝ) (hG : ∀ x, |G (d x)| ≤ M), ∀ ψ ∈ F,
      mulOp (fun x ↦ G (d x)) M hG ψ ∈ F)
    (hU : ∀ ψ ∈ F, U ψ ∈ F) (hU' : ∀ ψ ∈ F, star U ψ ∈ F) (hA : ∀ ψ ∈ F, A ψ ∈ F)
    (hd0 : ∀ x, 0 ≤ d x) : ∀ ψ ∈ F, A' ψ ∈ F := by
  classical
  have hcut : ∀ (n : ℕ), ∀ ψ ∈ F, cut {x | d x ≤ n} ψ ∈ F := fun n ψ hψ ↦ by
    have h1 := hd (fun t ↦ if t ≤ n then 1 else 0) 1 (fun x ↦ by split_ifs <;> simp) ψ hψ
    convert h1 using 1
    refine lp.ext (funext fun x ↦ ?_)
    rw [mulOp_apply]
    by_cases hx : d x ≤ n
    · rw [cut_apply_of_mem (show x ∈ {x | d x ≤ n} from hx), ite_eq_left hx, Complex.ofReal_one,
        one_mul]
    · rw [cut_apply_of_notMem (show x ∉ {x | d x ≤ n} from hx), ite_eq_right hx,
        Complex.ofReal_zero, zero_mul]
  -- `d ψ` for `ψ` in the domain
  have hdom : ∀ ψ ∈ F, ∀ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) → φ ∈ F := fun ψ hψ φ hφ ↦ by
    refine hF.mem_of_tendsto (tendsto_cut_le d φ) (.of_forall fun n ↦ ?_)
    have h1 := hd (fun t ↦ if 0 ≤ t ∧ t ≤ n then t else 0) n (fun x ↦ by
      split_ifs with h0
      · rw [abs_of_nonneg h0.1]; exact h0.2
      · simp) ψ hψ
    change cut {x | d x ≤ n} φ ∈ F
    convert h1 using 1
    refine lp.ext (funext fun x ↦ ?_)
    rw [mulOp_apply]
    by_cases hx : d x ≤ n
    · rw [cut_apply_of_mem (show x ∈ {x | d x ≤ n} from hx), ite_eq_left ⟨hd0 x, hx⟩, hφ]
    · rw [cut_apply_of_notMem (show x ∉ {x | d x ≤ n} from hx), ite_eq_right fun h0 ↦ hx h0.2,
        Complex.ofReal_zero, zero_mul]
  intro ψ hψ
  refine hF.mem_of_tendsto ((A'.continuous.tendsto _).comp (tendsto_cut_le d ψ))
    (.of_forall fun n ↦ ?_)
  set χ := cut {x | d x ≤ n} ψ with hχ
  have hχF : χ ∈ F := hcut n ψ hψ
  let ξ : ℓ²(X, ℂ) := mulOp (fun x ↦ if 0 ≤ d x ∧ d x ≤ n then d x else 0) n (fun x ↦ by
      split_ifs with h0
      · rw [abs_of_nonneg h0.1]; exact h0.2
      · simp) ψ
  have hξ : ∀ x, ξ x = d x * χ x := fun x ↦ by
    change ((if 0 ≤ d x ∧ d x ≤ n then d x else 0 : ℝ) : ℂ) * ψ x = _
    by_cases hx : d x ≤ n
    · rw [hχ, cut_apply_of_mem (show x ∈ {x | d x ≤ n} from hx), ite_eq_left ⟨hd0 x, hx⟩]
    · rw [hχ, cut_apply_of_notMem (show x ∉ {x | d x ≤ n} from hx),
        ite_eq_right fun h0 ↦ hx h0.2, Complex.ofReal_zero, zero_mul, mul_zero]
  obtain ⟨φ, hφ⟩ := h.exists_star χ ξ hξ
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 h.mem_unitary).2
  have h2 : A' χ = U (φ + A (star U χ)) - ξ := lp.ext (funext fun x ↦ by
    have h3 := h.isConjugate _ _ hφ x
    rw [hU1, ← hξ] at h3
    rw [lp.coeFn_sub, Pi.sub_apply, map_add, h3, add_sub_cancel_left])
  change A' χ ∈ F
  rw [h2]
  exact F.sub_mem (hU _ (F.add_mem (hdom _ (hU' _ hχF) φ hφ) (hA _ (hU' _ hχF))))
    (hdom _ hχF ξ hξ)

namespace PatternGap

/-! ### The least size of a covering set -/

section Cover

variable {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {𝒮 : Set (Finset 𝔼)} {A B X : Finset 𝔼}

open Classical in
/-- **The least number of sites of a set in the class `𝒮` that contains `A`**, or the number of all
sites if there is none. -/
def coverSize (𝒮 : Set (Finset 𝔼)) (A : Finset 𝔼) : ℕ :=
  if ∃ S ∈ 𝒮, A ⊆ S then sInf {n | ∃ S ∈ 𝒮, A ⊆ S ∧ S.card = n} else Fintype.card 𝔼

theorem coverSize_le {S : Finset 𝔼} (hS : S ∈ 𝒮) (hA : A ⊆ S) : coverSize 𝒮 A ≤ S.card := by
  classical
  rw [coverSize, ite_eq_left ⟨S, hS, hA⟩]
  exact Nat.sInf_le ⟨S, hS, hA, rfl⟩

/-- Either there is a least set, or no set. -/
theorem exists_card_eq_coverSize (𝒮 : Set (Finset 𝔼)) (A : Finset 𝔼) :
    (∃ S ∈ 𝒮, A ⊆ S ∧ S.card = coverSize 𝒮 A) ∨ coverSize 𝒮 A = Fintype.card 𝔼 := by
  classical
  by_cases h : ∃ S ∈ 𝒮, A ⊆ S
  · left
    obtain ⟨S, hS, hA⟩ := h
    have h1 : sInf {n | ∃ S ∈ 𝒮, A ⊆ S ∧ S.card = n} ∈ {n | ∃ S ∈ 𝒮, A ⊆ S ∧ S.card = n} :=
      Nat.sInf_mem ⟨_, S, hS, hA, rfl⟩
    rwa [coverSize, ite_eq_left ⟨S, hS, hA⟩]
  · exact .inr (ite_eq_right h)

theorem coverSize_le_card (𝒮 : Set (Finset 𝔼)) (A : Finset 𝔼) :
    coverSize 𝒮 A ≤ Fintype.card 𝔼 := by
  rcases exists_card_eq_coverSize 𝒮 A with ⟨S, -, -, h⟩ | h
  · exact h ▸ Finset.card_le_univ S
  · exact h.le

/-- A set of the class that meets `A` adds at most its number of sites. -/
theorem coverSize_le_add (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) (hX : X ∈ 𝒮)
    (hAX : (A ∩ X).Nonempty) (hB : B ⊆ A ∪ X) : coverSize 𝒮 B ≤ coverSize 𝒮 A + X.card := by
  rcases exists_card_eq_coverSize 𝒮 A with ⟨S, hS, hA, h⟩ | h
  · rw [← h]
    refine (coverSize_le (h𝒮 S hS X hX (hAX.mono (Finset.inter_subset_inter_right hA)))
      (hB.trans (Finset.union_subset_union_left hA))).trans (Finset.card_union_le _ _)
  · rw [h]
    exact (coverSize_le_card 𝒮 B).trans (Nat.le_add_right _ _)

end Cover

/-! ### The band -/

section Band

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]

open Classical in
/-- The sites where a configuration differs from `p`. -/
def excitedSites (p x : 𝔼 → κ) : Finset 𝔼 := Finset.univ.filter fun e ↦ x e ≠ p e

omit [DecidableEq 𝔼] in
theorem mem_excitedSites {p x : 𝔼 → κ} {e : 𝔼} : e ∈ excitedSites p x ↔ x e ≠ p e := by
  classical
  rw [excitedSites, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- **The covering number changes at most by `|X|`** if the configuration changes inside `X ∈ 𝒮`
only and has energy inside `X`. -/
theorem coverSize_excitedSites_le {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    {𝒮 : Set (Finset 𝔼)} {p : 𝔼 → κ} (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮)
    (hhI : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y) (hp : ∀ b, h b p = 0) (A : Finset 𝔼)
    {X : Finset 𝔼} (hX : X ∈ 𝒮) {x y : 𝔼 → κ} (hxy : ∀ e ∉ X, x e = y e)
    (hx : energyLabel h I X x ≠ 0) : coverSize 𝒮 (A ∪ excitedSites p y) ≤
      coverSize 𝒮 (A ∪ excitedSites p x) + X.card := by
  have hlabel : (excitedSites p x ∩ X).Nonempty := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
    have hbX : I b ⊆ X := by
      by_contra h0
      exact hb (ite_eq_right h0)
    rw [energyLabel, ite_eq_left hbX] at hb
    by_contra h0
    refine hb ((hhI b x p fun e he ↦ ?_).trans (hp b))
    by_contra h1
    exact h0 ⟨e, Finset.mem_inter.2 ⟨mem_excitedSites.2 h1, hbX he⟩⟩
  refine coverSize_le_add h𝒮 hX (hlabel.mono
    (Finset.inter_subset_inter_right Finset.subset_union_right)) fun e he ↦ ?_
  rcases Finset.mem_union.1 he with h0 | h0
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
  · by_cases heX : e ∈ X
    · exact Finset.mem_union_right _ heX
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem_excitedSites.2 ?_))
      rw [hxy e heX]
      exact mem_excitedSites.1 h0

/-- The covering numbers as a weight. -/
theorem abs_coverSize_sub_le {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {c : ℝ} (hc : 0 ≤ c)
    {𝒮 : Set (Finset 𝔼)} {p : 𝔼 → κ} (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮)
    (hhI : ∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y) (hp : ∀ b, h b p = 0) (A : Finset 𝔼)
    {X : Finset 𝔼} (hX : X ∈ 𝒮) {x y : 𝔼 → κ} (hxy : ∀ e ∉ X, x e = y e)
    (hx : energyLabel h I X x ≠ 0) (hy : energyLabel h I X y ≠ 0) :
    |c * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) - c * coverSize 𝒮 (A ∪ excitedSites p y)| ≤
      c * X.card := by
  have h1 : (coverSize 𝒮 (A ∪ excitedSites p y) : ℝ) ≤
      coverSize 𝒮 (A ∪ excitedSites p x) + X.card := by
    exact_mod_cast coverSize_excitedSites_le h𝒮 hhI hp A hX hxy hx
  have h2 : (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) ≤
      coverSize 𝒮 (A ∪ excitedSites p y) + X.card := by
    exact_mod_cast coverSize_excitedSites_le h𝒮 hhI hp A hX (fun e he ↦ (hxy e he).symm) hy
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_le]
  constructor <;> linarith

/-- The operators that preserve a closed subspace, with their adjoints. -/
def preservingAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Submodule ℂ H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {A | (∀ ψ ∈ F, A ψ ∈ F) ∧ ∀ ψ ∈ F, star A ψ ∈ F}
  mul_mem' {A A'} hA hA' := ⟨fun ψ hψ ↦ hA.1 _ (hA'.1 ψ hψ), fun ψ hψ ↦ by
    rw [star_mul]
    exact hA'.2 _ (hA.2 ψ hψ)⟩
  one_mem' := ⟨fun _ h ↦ h, fun _ h ↦ by rw [star_one]; exact h⟩
  add_mem' {A A'} hA hA' := ⟨fun ψ hψ ↦ F.add_mem (hA.1 ψ hψ) (hA'.1 ψ hψ), fun ψ hψ ↦ by
    rw [star_add]
    exact F.add_mem (hA.2 ψ hψ) (hA'.2 ψ hψ)⟩
  zero_mem' := ⟨fun _ _ ↦ F.zero_mem, fun _ _ ↦ by rw [star_zero]; exact F.zero_mem⟩
  algebraMap_mem' z := ⟨fun ψ hψ ↦ F.smul_mem z hψ, fun ψ hψ ↦ by
    rw [← algebraMap_star_comm]
    exact F.smul_mem (star z) hψ⟩
  star_mem' {A} hA := ⟨hA.2, fun ψ hψ ↦ by rw [star_star]; exact hA.1 ψ hψ⟩

/-- The transformed interaction preserves a subspace, together with its adjoint, if the interaction,
the transformation, its inverse and the bounded functions of `d ≥ 0` preserve it. -/
theorem _root_.LGT.IsEquivalent.mem_preservingAlgebra {X : Type*} {d : X → ℝ}
    {U A W V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {E : ℝ} (h : IsEquivalent d U A ((E : ℂ) • 1 + W + V'))
    {F : Submodule ℂ ℓ²(X, ℂ)} (hF : IsClosed (F : Set ℓ²(X, ℂ)))
    (hd : ∀ (G : ℝ → ℝ) (M : ℝ) (hG : ∀ x, |G (d x)| ≤ M), ∀ ψ ∈ F,
      mulOp (fun x ↦ G (d x)) M hG ψ ∈ F)
    (hU : ∀ ψ ∈ F, U ψ ∈ F) (hU' : ∀ ψ ∈ F, star U ψ ∈ F) (hA : ∀ ψ ∈ F, A ψ ∈ F)
    (hd0 : ∀ x, 0 ≤ d x) (hW : IsSelfAdjoint W) (hV' : IsSelfAdjoint V') :
    V' + W ∈ preservingAlgebra F := by
  have h1 : ∀ ψ ∈ F, (V' + W) ψ ∈ F := fun ψ hψ ↦ by
    have h3 := h.apply_mem_of_mem hF hd hU hU' hA hd0 ψ hψ
    have h4 : (V' + W) ψ = ((E : ℂ) • 1 + W + V') ψ - (E : ℂ) • ψ := by
      change V' ψ + W ψ = (E : ℂ) • ψ + W ψ + V' ψ - (E : ℂ) • ψ
      abel
    rw [h4]
    exact F.sub_mem h3 (F.smul_mem _ hψ)
  have h3 : star (V' + W) = V' + W := by rw [star_add, hW.star_eq, hV'.star_eq]
  exact ⟨h1, by rw [h3]; exact h1⟩

theorem isClosed_preservingAlgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : Submodule ℂ H} (hF : IsClosed (F : Set H)) :
    IsClosed (preservingAlgebra F : Set (H →L[ℂ] H)) := by
  have h1 : (preservingAlgebra F : Set (H →L[ℂ] H)) =
      ⋂ ψ ∈ F, {A : H →L[ℂ] H | A ψ ∈ F} ∩ {A | star A ψ ∈ F} := by
    ext A
    simp only [Set.mem_iInter]
    exact ⟨fun h ψ hψ ↦ ⟨h.1 ψ hψ, h.2 ψ hψ⟩,
      fun h ↦ ⟨fun ψ hψ ↦ (h ψ hψ).1, fun ψ hψ ↦ (h ψ hψ).2⟩⟩
  rw [h1]
  refine isClosed_biInter fun ψ _ ↦ (hF.preimage (by fun_prop)).inter (hF.preimage ?_)
  have h2 : Continuous fun A : H →L[ℂ] H ↦ star A := continuous_star
  exact h2.clm_apply continuous_const

/-- The remainder is as small as one likes for large `n₀`. -/
private theorem exists_remainder_le {κ₀ ε : ℝ} (hκ : 0 < κ₀) (c c' : ℝ) (hε : 0 < ε) (m : ℕ) :
    ∃ n₀ : ℕ, m < n₀ ∧ c * (c' * Real.exp (-(κ₀ / 2 * n₀))) ≤ ε := by
  have h1 : Tendsto (fun n₀ : ℕ ↦ c * (c' * Real.exp (-(κ₀ / 2 * n₀)))) atTop
      (𝓝 (c * (c' * 0))) := by
    refine Tendsto.const_mul _ (Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_))
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  rw [mul_zero, mul_zero] at h1
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  exact ⟨n₁ + (m + 1), by omega, hn₁ _ (Nat.le_add_right _ _)⟩

private theorem third_sizes {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    C * a ^ 2 + (C * a ^ 3 + a ^ 3) ≤ (C + 1) * a := by
  have h1 : a ^ 2 ≤ a / 2 := by nlinarith
  have h2 : a ^ 3 ≤ a / 4 := by nlinarith [mul_nonneg ha0 ha0]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC, mul_nonneg hC ha0]

/-- The sizes in the statement on the second order. -/
private theorem third_order_size {J C a ε₀ δ : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 2) (hε : 0 ≤ ε₀) (hδ : 0 < δ) :
    240 * ((ε₀ + J) * (((ε₀ + J) / J * (1 + (ε₀ + J) / δ)) ^ 2 * ((C + 1) * a) ^ 3)) +
        (ε₀ + J) * (C * a ^ 3 + a ^ 3 + 3 * ((1 + (ε₀ + J) / δ) * ((C + 1) * a *
          (C * a ^ 2 + (C * a ^ 3 + a ^ 3))))) ≤
      247 * (C + 1) ^ 3 * ((ε₀ + J) * (((ε₀ + J) / J * (1 + (ε₀ + J) / δ)) ^ 2 * a ^ 3)) := by
  set q := 1 + (ε₀ + J) / δ with hq
  set Λ := (ε₀ + J) / J * q with hΛ
  have hq1 : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have h1 : 1 ≤ (ε₀ + J) / J := (one_le_div hJ).2 (by linarith)
  have hqΛ : q ≤ Λ := le_mul_of_one_le_left (by linarith) h1
  have hΛ1 : 1 ≤ Λ := hq1.trans hqΛ
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hD : 1 ≤ C + 1 := by linarith
  have hD3 : C + 1 ≤ (C + 1) ^ 3 := le_self_pow₀ hD (by norm_num)
  have hD2 : (C + 1) ^ 2 ≤ (C + 1) ^ 3 := pow_le_pow_right₀ hD (by norm_num)
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have h2 : C * a ^ 3 + a ^ 3 ≤ (C + 1) ^ 3 * (Λ ^ 2 * a ^ 3) := by
    have h3 : a ^ 3 ≤ Λ ^ 2 * a ^ 3 := le_mul_of_one_le_left ha3 (hΛ1.trans hΛ2)
    calc C * a ^ 3 + a ^ 3 = (C + 1) * a ^ 3 := by ring
      _ ≤ _ := mul_le_mul hD3 h3 ha3 (by positivity)
  have h4 : C * a ^ 2 + (C * a ^ 3 + a ^ 3) ≤ 2 * ((C + 1) * a ^ 2) := by
    have h5 : a ^ 3 ≤ a ^ 2 := pow_le_pow_of_le_one ha0 (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h5 hC, mul_nonneg hC (sq_nonneg a), sq_nonneg a]
  have h6 : q * ((C + 1) * a * (C * a ^ 2 + (C * a ^ 3 + a ^ 3))) ≤
      2 * ((C + 1) ^ 3 * (Λ ^ 2 * a ^ 3)) := by
    calc _ ≤ Λ ^ 2 * ((C + 1) * a * (2 * ((C + 1) * a ^ 2))) :=
          mul_le_mul (hqΛ.trans hΛ2) (mul_le_mul_of_nonneg_left h4 (by positivity))
            (by positivity) (by positivity)
      _ = 2 * ((C + 1) ^ 2 * (Λ ^ 2 * a ^ 3)) := by ring
      _ ≤ _ := by gcongr
  have hc : 0 ≤ ε₀ + J := by linarith
  calc _ ≤ 240 * ((ε₀ + J) * (Λ ^ 2 * ((C + 1) * a) ^ 3)) + (ε₀ + J) *
        ((C + 1) ^ 3 * (Λ ^ 2 * a ^ 3) + 3 * (2 * ((C + 1) ^ 3 * (Λ ^ 2 * a ^ 3)))) := by gcongr
    _ = _ := by ring

/-- The sizes in the statement on the created states. -/
private theorem created_size {J C a η Λ m n ν M c₀ : ℝ} (hJ : 0 < J) (hC : 0 ≤ C) (ha0 : 0 < a)
    (hη0 : 0 ≤ η) (hΛ1 : 1 ≤ Λ) (hCa : C * a ≤ 1 / 4) (hn0 : 0 ≤ n) (hn : n ≤ m) (hc₀0 : 0 ≤ c₀)
    (hν : ν ≤ M) (hη2 : Real.exp (2 * M) * η * (1 + 4 * m) ≤ J * a) (hM0 : 0 ≤ M) :
    Real.exp (-ν) * ((8 * Λ * (C + 1) * a * (1 + C * a) + C * a) * c₀) + n * (4 * η / J) ≤
      a * Real.exp (-ν) * (11 * Λ * (C + 1) * c₀ + 1) := by
  have h1 : 8 * Λ * (C + 1) * a * (1 + C * a) + C * a ≤ 11 * Λ * (C + 1) * a := by
    have h3 : 0 ≤ Λ * (C + 1) * a := by positivity
    have h4 : C * a ≤ Λ * (C + 1) * a := mul_le_mul_of_nonneg_right
      ((by linarith : C ≤ C + 1).trans (le_mul_of_one_le_left (by linarith) hΛ1)) ha0.le
    nlinarith
  have hm : 0 ≤ m := hn0.trans hn
  have h2 : n * (4 * η / J) ≤ a * Real.exp (-ν) := by
    have h3 : n * (4 * η / J) ≤ η * (1 + 4 * m) / J := by
      calc _ ≤ m * (4 * η / J) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = η * (4 * m) / J := by ring
        _ ≤ _ := by gcongr; linarith
    have h4 : η * (1 + 4 * m) / J ≤ Real.exp (-(2 * M)) * a := by
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        div_le_iff₀ hJ]
      linarith
    refine h3.trans (h4.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ha0.le
  calc _ ≤ Real.exp (-ν) * (11 * Λ * (C + 1) * a * c₀) + a * Real.exp (-ν) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hc₀0)
          (Real.exp_pos _).le) h2
    _ = _ := by ring

/-- An operator with `Z* Z = Q`, `‖Q‖ ≤ 1`, does not increase the norm. -/
theorem norm_apply_le_of_star_mul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Z Q : H →L[ℂ] H} (hZ : star Z * Z = Q) (hQ : ‖Q‖ ≤ 1) (φ : H) :
    ‖Z φ‖ ≤ ‖φ‖ := by
  have h1 : ‖Z φ‖ ^ 2 = (⟪φ, Q φ⟫_ℂ).re := by
    rw [← hZ]
    change _ = (⟪φ, star Z (Z φ)⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (⟪φ, Q φ⟫_ℂ).re ≤ ‖φ‖ * (1 * ‖φ‖) := (Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((Q.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))) (norm_nonneg _)))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h1]
  linarith [sq ‖φ‖]

/-- **The states that local operators create, in the frame of the band.** The setting is that of the
proof of `LGT.PatternGap.exists_local_band`: `U` is the transformation, `Z` the frame after it, and
`Ω` a normalized eigenvector of `H` with an eigenvalue near `E`. For a self-adjoint `A ∈ 𝒞_{X₀}`
with the bound `α` relative to the energy the matrix elements `⟨U* Z φ, A Ω⟩` are those of
`⟨φ, A 1_p⟩`, up to a number `ζ`, a small error that decays with the distance, and an error of the
size of the remainder `η`. -/
theorem exists_norm_inner_created_le [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    {J κ₀ r ω η E e : ℝ} {𝒮 : Set (Finset 𝔼)}
    {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {V V' : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v' : Finset 𝔼 → ℝ}
    {U W Z Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {p : 𝔼 → κ} {Ω : ConfigL2 𝔼 κ} {M : ℝ}
    (hκ : 0 < κ₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hI : ∀ b, (I b).Nonempty)
    (hloc : ∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0)
    (h𝒞𝒮 : ∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → X ∈ 𝒮) (hp : ∀ b, h b p = 0)
    (hpu : ∀ x, (∀ b, h b x = 0) → x = p)
    (hU : IsEquivalent (fun x ↦ ∑ b, h b x) U (∑ X, V X) ((E : ℂ) • 1 + W + ∑ X, V' X))
    (hW : ‖W‖ ≤ η) (hV' : IsBoundedFamily h I J 𝒞 V' v') (hVs' : ∀ X, IsSelfAdjoint (V' X))
    (hVP' : ∀ X, V' X * patternCut h I X = 0) (hw' : HasWeight (κ₀ / 2) v' r)
    (hr : r ≤ 1 / 4) (hQL : IsQuasiLocal h I J 𝒞 κ₀ (κ₀ / 2) r U)
    (hM : ∀ A x, |κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ)| ≤ M)
    (hZ1 : ∀ φ, ‖Z φ‖ ≤ ‖φ‖)
    (hZ : ∀ A, ‖expConj (fun x ↦ -(κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ))) M
      (abs_neg_le (hM A)) (Z - Q)‖ ≤ ω)
    (hη : 4 * η / J ≤ 1 / 2) (hΩ : ‖Ω‖ = 1) (he : |e - E| ≤ η)
    (hΩe : ∀ x, ((∑ b, h b x : ℝ) : ℂ) * Ω x + (∑ X, V X) Ω x = e * Ω x) :
    ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (X₀ : Finset 𝔼), X₀.Nonempty → X₀ ∈ 𝒮 →
      ∀ A ∈ 𝒞 X₀, IsSelfAdjoint A → ∀ α : ℝ, 0 ≤ α → HasEnergyColumn h I J X₀ A α →
      ∀ (A' : Finset 𝔼) (φ : ConfigL2 𝔼 κ), Q φ = φ → (∀ x, φ x ≠ 0 → excitedSites p x = A') →
        ‖⟪star U (Z φ), A Ω⟫_ℂ - ζ * ⟪φ, A (ketL2 p)⟫_ℂ‖ ≤
          (Real.exp (-(κ₀ / 2 * (coverSize 𝒮 (X₀ ∪ A') : ℝ))) *
            ((ω * (1 + r) + r) * (Real.exp (κ₀ * X₀.card) * (α * J))) +
              ‖A‖ * (4 * η / J)) * ‖φ‖ := by
  classical
  have hU1 : ∀ ψ, U (star U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).2
  have hU2 : ∀ ψ, star U (U ψ) = ψ := DFunLike.congr_fun (Unitary.mem_iff.1 hU.mem_unitary).1
  have hUn : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitary hU.mem_unitary
  set χ := U Ω with hχ
  have hχ1 : ‖χ‖ = 1 := by
    refine le_antisymm ((U.le_opNorm Ω).trans (by rw [hΩ, mul_one]; exact hUn)) ?_
    have h1 : ‖Ω‖ ≤ 1 * ‖χ‖ := by
      calc ‖Ω‖ = ‖star U χ‖ := by rw [hχ, hU2]
        _ ≤ ‖star U‖ * ‖χ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖χ‖ := mul_le_mul_of_nonneg_right ((norm_star U).trans_le hUn) (norm_nonneg _)
    rwa [hΩ, one_mul] at h1
  -- the ground state after the transformation
  have hχe : ∀ x, ((∑ b, h b x : ℝ) : ℂ) * χ x + (∑ X, V' X) χ x + W χ x =
      ((e - E : ℝ) : ℂ) * χ x := fun x ↦ by
    have h1 : ∀ x, ((e : ℂ) • Ω - (∑ X, V X) Ω) x = ((∑ b, h b x : ℝ) : ℂ) * Ω x := fun x ↦ by
      change (e : ℂ) * Ω x - (∑ X, V X) Ω x = _
      rw [← hΩe]
      ring
    have h2 := hU.isConjugate _ _ h1 x
    have h3 : U ((e : ℂ) • Ω - (∑ X, V X) Ω) + U ((∑ X, V X) Ω) = (e : ℂ) • χ := by
      rw [map_sub, map_smul, sub_add_cancel]
    rw [h3] at h2
    change (e : ℂ) * χ x = _ + ((E : ℂ) * χ x + W χ x + (∑ X, V' X) χ x) at h2
    rw [Complex.ofReal_sub]
    linear_combination -h2
  have hu := norm_sub_vacuum_le hV' hVs' hVP' hh hJ hI (by linarith : 0 ≤ κ₀ / 2) hw' hr hW hp hpu
    he hχ1 hχe
  set ζ := χ p with hζ
  set u := χ - ζ • ketL2 p with hudef
  have hζn : ‖ζ • ketL2 p‖ = ‖ζ‖ := by rw [norm_smul, LocalCutoff.norm_ketL2_eq_one, mul_one]
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rw [hζ, ← inner_ketL2]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [LocalCutoff.norm_ketL2_eq_one, hχ1, mul_one]
  refine ⟨ζ, ?_, hζ1, fun X₀ hX₀ hX₀𝒮 A hA hAs α hα hAα A' φ hQφ hφ ↦ ?_⟩
  · have h1 : ‖χ‖ ≤ ‖u‖ + ‖ζ • ketL2 p‖ := by
      have h2 : χ = u + ζ • ketL2 p := by rw [hudef, sub_add_cancel]
      nth_rewrite 1 [h2]
      exact norm_add_le _ _
    rw [hχ1, hζn] at h1
    linarith
  obtain ⟨W', w', hW', -, hWX', hWw', hUA⟩ := hQL.single X₀ hα hA hAs hAα
  obtain ⟨e₀, he₀⟩ := hX₀
  set F : (𝔼 → κ) → ℝ := fun x ↦ κ₀ / 2 * (coverSize 𝒮 (X₀ ∪ excitedSites p x) : ℝ) with hF
  have hFX : ∀ X ∈ 𝒮, X₀ ⊆ X → ∀ x, (∀ e ∉ X, x e = p e) → F x ≤ κ₀ / 2 * X.card := by
    intro X hX hXX x hx
    have h1 : coverSize 𝒮 (X₀ ∪ excitedSites p x) ≤ X.card :=
      coverSize_le hX (Finset.union_subset hXX fun e he ↦ by
        by_contra h0
        exact mem_excitedSites.1 he (hx e h0))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by linarith)
  set c₀ := Real.exp (κ₀ * X₀.card) * (α * J) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hξ : ‖weightOp F M (hM X₀) (A (ketL2 p))‖ ≤ c₀ := by
    refine (norm_weightOp_vacuum_le hJ.le hp (hloc X₀ A hA) hAα (hM X₀)
      (hFX X₀ hX₀𝒮 subset_rfl)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
        (by positivity))
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hξ' : ‖weightOp F M (hM X₀) ((∑ X, W' X) (ketL2 p))‖ ≤ r * c₀ := by
    rw [_root_.sum_apply, map_sum]
    have h1 : ∀ X, ‖weightOp F M (hM X₀) (W' X (ketL2 p))‖ ≤
        (if e₀ ∈ X then Real.exp (κ₀ / 2 * X.card) * w' X else 0) * J := fun X ↦ by
      by_cases h0 : W' X = 0
      · rw [h0]
        change ‖weightOp F M (hM X₀) 0‖ ≤ _
        rw [map_zero, norm_zero]
        refine mul_nonneg ?_ hJ.le
        split_ifs
        exacts [mul_nonneg (Real.exp_pos _).le (hW'.nonneg X), le_rfl]
      · have hXX : X₀ ⊆ X := by
          by_contra h2
          exact h0 (hWX' X h2)
        rw [ite_eq_left (hXX he₀), mul_assoc]
        exact norm_weightOp_vacuum_le hJ.le hp (hloc X _ (hW'.mem X)) (hW'.column X) (hM X₀)
          (hFX X (h𝒞𝒮 X _ (hW'.mem X) h0) hXX)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ h1 X).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_filter]
    refine (mul_le_mul_of_nonneg_right (hWw' e₀) hJ.le).trans (le_of_eq ?_)
    rw [hc₀]
    ring
  have hmain := norm_inner_frame_sub_le (r := κ₀ / 2 * (coverSize 𝒮 (X₀ ∪ A') : ℝ)) (hM X₀)
    (φ := φ) (fun x hx ↦ by rw [hφ x hx]) hQφ (hZ X₀) hξ hξ'
  -- the rest of the ground state
  have h1 : ⟪star U (Z φ), A Ω⟫_ℂ = ζ * ⟪Z φ, A (ketL2 p) + (∑ X, W' X) (ketL2 p)⟫_ℂ +
      ⟪Z φ, (U * A * star U) u⟫_ℂ := by
    have h2 : ⟪star U (Z φ), A Ω⟫_ℂ = ⟪Z φ, (U * A * star U) χ⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      change _ = ⟪Z φ, U (A (star U (U Ω)))⟫_ℂ
      rw [hU2]
    have h3 : χ = ζ • ketL2 p + u := by rw [hudef]; abel
    rw [h2]
    nth_rewrite 1 [h3]
    rw [map_add, map_smul, inner_add_right, inner_smul_right]
    congr 2
    rw [hUA]
    rfl
  have h2 : ‖⟪Z φ, (U * A * star U) u⟫_ℂ‖ ≤ ‖A‖ * (4 * η / J) * ‖φ‖ := by
    have h3 : ‖(U * A * star U) u‖ ≤ ‖A‖ * (4 * η / J) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hu (norm_nonneg _)
        (norm_nonneg _))
      calc _ ≤ ‖U‖ * ‖A‖ * ‖star U‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖A‖ * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hUn (norm_nonneg _))
              ((norm_star U).trans_le hUn) (norm_nonneg _) (by positivity)
        _ = ‖A‖ := by ring
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hZ1 φ) h3 (norm_nonneg _)
      (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))
  have h3 : ⟪star U (Z φ), A Ω⟫_ℂ - ζ * ⟪φ, A (ketL2 p)⟫_ℂ =
      ζ * (⟪Z φ, A (ketL2 p) + (∑ X, W' X) (ketL2 p)⟫_ℂ - ⟪φ, A (ketL2 p)⟫_ℂ) +
        ⟪Z φ, (U * A * star U) u⟫_ℂ := by rw [h1]; ring
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    ((mul_le_mul hζ1 hmain (norm_nonneg _) zero_le_one))) h2).trans (le_of_eq ?_))
  ring

/-- **A band above one pattern is a space of localized excitations.** The hypotheses on `h`, `𝒞`,
`V`, `p`, `F` are those of `LGT.PatternGap.exists_levels`. Moreover, `h_b` depends on the
sites in `I_b`, the operators in `𝒞_X` have no matrix elements between configurations that differ
outside `X`, and `𝒞_X = 0` for the sets `X` outside a class `𝒮` that contains the unions of its
sets that meet. Let `ε₀` be a value of `H₀ = ∑_b h_b` with the distance `δ` from the others, let `Q`
be the projection on the functions supported where `H₀ = ε₀`, let `F` be preserved by the bounded
functions of `H₀`, and let `16 Λ C a ≤ 1` with `Λ = ((ε₀ + J) / J) (1 + (ε₀ + J) / δ)`. Then for
every `m ≥ 0` there are operators `Z`, `k` that preserve `F` and a number `E` with

* `Z* Z = Q`, `Z Q = Z`, `Q k = k = k Q` and `H Z = Z k`;
* `|E_0 - E| ≤ J a` for the lowest level `E_0` of `H` on `F`;
* `‖k - (E + ε₀) Q‖ ≤ 4 (ε₀ + J) C a`;
* `|⟨φ, (k - (E + ε₀) Q) ψ⟩| ≤ 4 (ε₀ + J) C a e^{-(κ₀ / 2) (N(A ∪ A') - N(A))} ‖φ‖ ‖ψ‖` for
  states `φ` and `ψ` supported on the configurations that differ from `p` at the sites in `A` and
  in `A'`, respectively, where `N` is `LGT.PatternGap.coverSize 𝒮`;
* for states `φ` and `ψ` of the energy `ε₀` of this kind, `⟨φ, (k - (E + ε₀) Q) ψ⟩` is the second
  order of perturbation theory `LGT.PatternGap.secondForm` up to an error
  `C₂ (ε₀ + J) Λ² a³ e^{-(κ₀ / 2) (N(A ∪ A') - N(A))} ‖φ‖ ‖ψ‖`;
* if the energies vanish together in `p` only, and `Ω` is a normalized eigenvector of `H` with the
  eigenvalue `E_0`, then there is a number `ζ`, `1/2 ≤ |ζ| ≤ 1`, with
  `|⟨Z φ, A Ω⟩ - ζ ⟨φ, A 1_p⟩| ≤ a e^{-κ₀ N(X₀ ∪ A') / 2} (11 Λ C e^{κ₀ |X₀|} α J + 1) ‖φ‖` for all
  self-adjoint `A ∈ 𝒞_{X₀}`, `∅ ≠ X₀ ∈ 𝒮`, with `‖A‖ ≤ m` and the bound `α` relative to the energy,
  and for all states `φ = Q φ` supported on the configurations that differ from `p` at the sites in
  `A'`. -/
theorem exists_local_band {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C C₂ : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < C₂ ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      ∀ (hJ : 0 < J), (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      (∀ b x y, (∀ e ∈ I b, x e = y e) → h b x = h b y) →
      (∀ n₀, IsPatternSpace h I 𝒞 n₀) →
      (∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) →
      (∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) →
      (∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → X ∈ 𝒮) → IsBoundedFamily h I J 𝒞 V v →
      (∀ X, IsSelfAdjoint (V X)) → HasWeight κ₀ v a → 0 < a → a ≤ a₀ →
      ∀ {p : 𝔼 → κ} {F : Submodule ℂ (ConfigL2 𝔼 κ)} {ε₀ δ : ℝ}, (∀ b, h b p = 0) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → ketL2 p ∈ F → (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ (G : ℝ → ℝ) (M : ℝ) (hG : ∀ x, |G (∑ b, h b x)| ≤ M), ∀ ψ ∈ F,
        mulOp (fun x ↦ G (∑ b, h b x)) M hG ψ ∈ F) →
      0 ≤ ε₀ → ∀ (hδ : 0 < δ) (hgap : ∀ x, ∑ b, h b x = ε₀ ∨ δ ≤ |∑ b, h b x - ε₀|)
      (hgap₀ : ∀ x, ∑ b, h b x = 0 ∨ J ≤ |∑ b, h b x - 0|),
      16 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * (C * a))) ≤ 1 → ∀ m : ℝ, 0 ≤ m →
      ∃ (Z k : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        star Z * Z = bandCut (fun x ↦ ∑ b, h b x) ε₀ ∧
        Z * bandCut (fun x ↦ ∑ b, h b x) ε₀ = Z ∧
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * k = k ∧ k * bandCut (fun x ↦ ∑ b, h b x) ε₀ = k ∧
        (∀ ψ ∈ F, Z ψ ∈ F) ∧ (∀ ψ ∈ F, k ψ ∈ F) ∧
        (∀ ψ x, ((∑ b, h b x : ℝ) : ℂ) * Z ψ x + (∑ X, V X) (Z ψ) x = Z (k ψ) x) ∧
        |level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 - E| ≤ J * a ∧
        ‖k - ((E + ε₀ : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) ε₀‖ ≤
          4 * ((ε₀ + J) * (C * a)) ∧
        (∀ (A A' : Finset 𝔼) (φ ψ : ConfigL2 𝔼 κ), (∀ x, φ x ≠ 0 → excitedSites p x = A) →
          (∀ x, ψ x ≠ 0 → excitedSites p x = A') →
          ‖⟪φ, (k - ((E + ε₀ : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) ε₀) ψ⟫_ℂ‖ ≤
            4 * ((ε₀ + J) * (C * a)) * Real.exp (-(κ₀ / 2 *
              ((coverSize 𝒮 (A ∪ A') : ℝ) - coverSize 𝒮 A))) * ‖φ‖ * ‖ψ‖) ∧
        (∀ (A A' : Finset 𝔼) (φ ψ : ConfigL2 𝔼 κ),
          (∀ x, φ x ≠ 0 → ∑ b, h b x = ε₀ ∧ excitedSites p x = A) →
          (∀ x, ψ x ≠ 0 → ∑ b, h b x = ε₀ ∧ excitedSites p x = A') →
          ‖⟪φ, (k - ((E + ε₀ : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) ε₀) ψ⟫_ℂ -
              secondForm (fun x ↦ ∑ b, h b x) ε₀ δ J hδ hJ hgap hgap₀ (∑ X, V X) p φ ψ‖ ≤
            C₂ * ((ε₀ + J) * (((ε₀ + J) / J * (1 + (ε₀ + J) / δ)) ^ 2 * a ^ 3)) *
              Real.exp (-(κ₀ / 2 * ((coverSize 𝒮 (A ∪ A') : ℝ) - coverSize 𝒮 A))) *
                ‖φ‖ * ‖ψ‖) ∧
        ((∀ x, (∀ b, h b x = 0) → x = p) → ∀ Ω : ConfigL2 𝔼 κ, ‖Ω‖ = 1 →
          (∀ x, ((∑ b, h b x : ℝ) : ℂ) * Ω x + (∑ X, V X) Ω x =
            level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 * Ω x) →
          ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (X₀ : Finset 𝔼), X₀.Nonempty → X₀ ∈ 𝒮 →
            ∀ A ∈ 𝒞 X₀, IsSelfAdjoint A → ‖A‖ ≤ m → ∀ α : ℝ, 0 ≤ α → HasEnergyColumn h I J X₀ A α →
            ∀ (A' : Finset 𝔼) (φ : ConfigL2 𝔼 κ), bandCut (fun x ↦ ∑ b, h b x) ε₀ φ = φ →
              (∀ x, φ x ≠ 0 → excitedSites p x = A') →
              ‖⟪Z φ, A Ω⟫_ℂ - ζ * ⟪φ, A (ketL2 p)⟫_ℂ‖ ≤
                a * Real.exp (-(κ₀ / 2 * (coverSize 𝒮 (X₀ ∪ A') : ℝ))) *
                  (11 * ((ε₀ + J) / J * (1 + (ε₀ + J) / δ)) * C *
                    (Real.exp (κ₀ * X₀.card) * (α * J)) + 1) * ‖φ‖) := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_second hκ
  refine ⟨min a₀ (1 / 2), C + 1, 247 * (C + 1) ^ 3, lt_min ha₀ (by norm_num), by linarith,
    by positivity, ?_⟩
  intro 𝔼 κ B _ _ _ h I J 𝒮 𝒞 V v a hJ hh hI hhI h𝒞 hloc h𝒮 h𝒞𝒮 hV hVs hw ha0 ha' p F ε₀ δ hp
    hFc hpF hF𝒞 hFd hε hδ hgap hgap₀ hsmall m hm
  classical
  have ha : a ≤ a₀ := ha'.trans (min_le_left _ _)
  have ha2 : a ≤ 1 / 2 := ha'.trans (min_le_right _ _)
  have ha3 : a ^ 3 ≤ a := pow_le_of_le_one ha0.le (by linarith) (by norm_num)
  set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ b, h b x with hd
  have hCa' : C * a ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ha hC).trans hCa
  have hpos : ∀ x, 0 ≤ d x := fun x ↦ Finset.sum_nonneg fun b _ ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  -- a remainder that is small in comparison with all weights
  set M : ℝ := κ₀ / 2 * Fintype.card 𝔼 with hM
  obtain ⟨n₀, hn₀, hη⟩ := exists_remainder_le hκ (Real.exp (2 * M)) (3 * J * Fintype.card 𝔼)
    (by positivity : 0 < J * a ^ 3 / (1 + 4 * m)) (Fintype.card 𝔼)
  have hM0 : 0 ≤ M := by positivity
  set η := 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hm1 : 1 ≤ 1 + 4 * m := le_add_of_nonneg_right (by positivity)
  have hη3 := (le_div_iff₀ (by linarith)).1 hη
  have hη4 : Real.exp (2 * M) * η ≤ J * a ^ 3 :=
    (le_mul_of_one_le_right (by positivity) hm1).trans hη3
  have hη2 := hη3.trans (mul_le_mul_of_nonneg_left ha3 hJ.le)
  replace hη : Real.exp (2 * M) * η ≤ J * a := hη4.trans (mul_le_mul_of_nonneg_left ha3 hJ.le)
  have hη1 : η ≤ J * a := (le_mul_of_one_le_left hη0 (Real.one_le_exp (by positivity))).trans hη
  obtain ⟨U, E, hU, hUF, hform, hQL, W, V', Y, v', hA, hWn, hWs, hV', hVs', hVP', hw', hVN, hN₀,
    hN₁, hY⟩ := H hJ hn₀ hh hI hp (h𝒞 n₀) hV hVs hw ha0.le ha
  have hUF' := star_apply_mem_of_forall (h𝒞 n₀).star_mem hUF hFc hF𝒞
  -- the lowest level
  have hrel : IsRelativeTransform F d (∑ X, V X) U E (C * a) η :=
    ⟨hU, hUF F hFc hF𝒞, hUF', hA.exists_star, fun ψ φ hφ ↦ ⟨U φ + U ((∑ X, V X) ψ) -
      ((E : ℂ) • 1 + W + ∑ X, V' X) (U ψ), fun x ↦ by
        have h1 := hA.isConjugate ψ φ hφ x
        rw [lp.coeFn_sub, Pi.sub_apply, h1]
        ring⟩, fun ψ φ hφ ↦ (hform ψ φ hφ).2⟩
  have hne : (ketL2 p : ConfigL2 𝔼 κ) ≠ 0 :=
    norm_pos_iff.1 (by rw [LocalCutoff.norm_ketL2_eq_one]; exact one_pos)
  have hE : |level F d (∑ X, V X) 0 - E| ≤ η :=
    hrel.abs_level_zero_sub_le hpos (mul_nonneg hC ha0.le) (by linarith) hpF hne fun x ↦ by
      by_cases hx : x = p
      · rw [hx, hd]
        simp only [hp, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul]
      · rw [ketL2_apply, ite_eq_right hx, mul_zero]
  -- the weights
  let N : Finset 𝔼 → (𝔼 → κ) → ℝ := fun A x ↦ κ₀ / 2 * coverSize 𝒮 (A ∪ excitedSites p x)
  have hN : ∀ A x, |N A x| ≤ M := fun A x ↦ by
    have h1 : (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) ≤ Fintype.card 𝔼 := by
      exact_mod_cast coverSize_le_card _ _
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hNabs' : ∀ A X, ∀ T ∈ 𝒞 X, T ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |N A x - N A y| ≤ κ₀ / 2 * X.card := fun A X T hT hX x y hxy hx hy ↦
    abs_coverSize_sub_le (by linarith) h𝒮 hhI hp A (h𝒞𝒮 X _ hT hX) hxy hx hy
  have hNabs : ∀ A X, V' X ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |N A x - N A y| ≤ κ₀ / 2 * X.card := fun A X hX ↦
    hNabs' A X _ (hV'.mem X) hX
  -- the smallness of the interaction
  set K := ∑ X, V' X + W with hK
  set R := rootOp d J hJ hpos with hR
  have hbound : ∀ (f : (𝔼 → κ) → ℝ) (hf : ∀ x, |f x| ≤ M), (∀ X, V' X ≠ 0 → ∀ x y,
      (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 → energyLabel h I X y ≠ 0 →
        |f x - f y| ≤ κ₀ / 2 * X.card) → ‖expConj f M hf (R * K * R)‖ ≤ (C + 1) * a := by
    intro f hf hfX
    refine (norm_relative_expConj_le hV' hVs' hVP' (fun X x y hxy ↦
      hloc X _ (hV'.mem X) x y hxy) hh hJ hI le_rfl hw' (mul_nonneg hC ha0.le) hf hfX W
        hpos).trans ?_
    have h1 : Real.exp (2 * M) * ‖W‖ / J ≤ a := by
      rw [div_le_iff₀ hJ, mul_comm a J]
      exact (mul_le_mul_of_nonneg_left hWn (Real.exp_pos _).le).trans hη
    linarith
  have hKn : ‖R * K * R‖ ≤ (C + 1) * a := by
    have h1 := hbound (fun _ ↦ 0) (fun _ ↦ by rwa [abs_zero]) fun X _ x y _ _ _ ↦ by
      rw [sub_self, abs_zero]
      positivity
    rwa [expConj_zero] at h1
  have hNK : ∀ A, ‖expConj (N A) M (hN A) (R * K * R)‖ ≤ (C + 1) * a := fun A ↦
    hbound _ _ (hNabs A)
  have hNK' : ∀ A, ‖expConj (fun x ↦ -N A x) M (abs_neg_le (hN A)) (R * K * R)‖ ≤ (C + 1) * a :=
    fun A ↦ hbound _ _ fun X hX x y hxy hx hy ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact hNabs A X hX x y hxy hx hy
  obtain ⟨Z, k, hZ1, hZ2, hk1, hk2, hZH, hZb, hZM⟩ :=
    exists_band_frame hJ hpos hε hδ hgap hKn hsmall
  set Q := bandCut d ε₀ with hQ
  -- the subspace
  have hKm : K ∈ preservingAlgebra F := hA.mem_preservingAlgebra hFc hFd (hUF F hFc hF𝒞) hUF'
    (fun ψ hψ ↦ by
      rw [_root_.sum_apply]
      exact Submodule.sum_mem _ fun X _ ↦ hF𝒞 X _ (hV.mem X) ψ hψ) hpos hWs
    (isSelfAdjoint_sum _ fun X _ ↦ hVs' X)
  have hGm : ∀ (G : ℝ → ℝ) (M : ℝ) (hG : ∀ x, |G (d x)| ≤ M),
      mulOp (fun x ↦ G (d x)) M hG ∈ preservingAlgebra F := fun G M hG ↦
    ⟨hFd G M hG, by
      rw [(isSelfAdjoint_mulOp _ _ _ : IsSelfAdjoint (mulOp (fun x ↦ G (d x)) M hG)).star_eq]
      exact hFd G M hG⟩
  obtain ⟨hZm, hkm⟩ := hZM _ (isClosed_preservingAlgebra hFc) hKm hGm
  have hQm : Q ∈ preservingAlgebra F := hGm (fun t ↦ if t = ε₀ then 1 else 0) 1 _
  have hUU : U * star U = 1 := (Unitary.mem_iff.1 hU).2
  have hQQ : Q * Q = Q := bandCut_mul_self
  have hkE : k + (E : ℂ) • Q - ((E + ε₀ : ℝ) : ℂ) • Q = k - (ε₀ : ℂ) • Q := by
    rw [Complex.ofReal_add, add_smul]
    abel
  refine ⟨star U * Z, k + (E : ℂ) • Q, E, ?_, ?_, ?_, ?_, fun ψ hψ ↦ hUF' _ (hZm.1 ψ hψ),
    fun ψ hψ ↦ F.add_mem (hkm.1 ψ hψ) (F.smul_mem _ (hQm.1 ψ hψ)), fun ψ x ↦ ?_, hE.trans hη1, ?_,
    fun A A' φ ψ hφ hψ ↦ ?_, fun A A' φ ψ hφ hψ ↦ ?_, fun hpu Ω hΩ hΩe ↦ ?_⟩
  · calc _ = star Z * (U * star U) * Z := by rw [star_mul, star_star]; simp only [mul_assoc]
      _ = Q := by rw [hUU, mul_one, hZ1]
  · rw [mul_assoc, hZ2]
  · rw [mul_add, hk1, mul_smul_comm, hQQ]
  · rw [add_mul, hk2, smul_mul_assoc, hQQ]
  · -- the equation
    have h1 : ∀ x, (Z (k ψ) - K (Z ψ)) x = d x * Z ψ x := fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, ← hZH ψ x, add_sub_cancel_right]
    refine (hA.star_apply h1 x).trans ?_
    have h2 : Z (k ψ) - K (Z ψ) + ((E : ℂ) • 1 + W + ∑ X, V' X) (Z ψ) =
        Z ((k + (E : ℂ) • Q) ψ) := by
      have h3 : Z (Q ψ) = Z ψ := DFunLike.congr_fun hZ2 ψ
      change _ - ((∑ X, V' X) (Z ψ) + W (Z ψ)) +
        ((E : ℂ) • Z ψ + W (Z ψ) + (∑ X, V' X) (Z ψ)) = Z (k ψ + (E : ℂ) • Q ψ)
      rw [map_add, map_smul, h3]
      abel
    rw [h2]
    rfl
  · rw [hkE]
    have h1 := (hZb (fun _ ↦ 0) M (fun _ ↦ by rwa [abs_zero]) (by rwa [expConj_zero])
      (by simp only [neg_zero]; rwa [expConj_zero])).2.1
    rwa [expConj_zero] at h1
  · rw [hkE]
    have h1 := (hZb (fun x ↦ -N A x) M (abs_neg_le (hN A)) (hNK' A)
      (by simp only [neg_neg]; exact hNK A)).2.1
    refine (norm_inner_le_of_expConj (hN A) _ (r := κ₀ / 2 * coverSize 𝒮 A)
      (r' := κ₀ / 2 * coverSize 𝒮 (A ∪ A')) (fun x hx ↦ ?_) fun x hx ↦ ?_).trans ?_
    · change κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) = _
      rw [hφ x hx, Finset.union_self]
    · change κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) = _
      rw [hψ x hx]
    · have h2 : κ₀ / 2 * (coverSize 𝒮 A : ℝ) - κ₀ / 2 * coverSize 𝒮 (A ∪ A') =
          -(κ₀ / 2 * ((coverSize 𝒮 (A ∪ A') : ℝ) - coverSize 𝒮 A)) := by ring
      rw [h2, mul_comm (4 * _)]
      gcongr
  · -- the second order
    rw [hkE]
    have h1 := (hZb (fun x ↦ -N A x) M (abs_neg_le (hN A)) (hNK' A)
      (by simp only [neg_neg]; exact hNK A)).2.2
    have hWr : Real.exp (2 * M) * ‖W‖ / J ≤ a ^ 3 := by
      rw [div_le_iff₀ hJ, mul_comm (a ^ 3)]
      exact (mul_le_mul_of_nonneg_left hWn (Real.exp_pos _).le).trans hη4
    have h2 := norm_expConj_sub_second_le (s := (C + 1) * a) hJ hh hI hloc hN₀ hN₁ hY hVN
      (by positivity) (by positivity) (by positivity) (abs_neg_le (hN A))
      (fun X T hT hX x y hxy hx hy ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact hNabs' A X T hT hX x y hxy hx hy) hpos hWr (by linarith) (third_sizes hC ha0.le ha2)
      hε hδ hgap h1
    have h3 := norm_inner_sub_secondForm_le (h𝒞 n₀) hJ hh hI hn₀ hp hV hVs hδ hgap hgap₀ (hN A) h2
      (fun x hx ↦ (hφ x hx).1) (fun x hx ↦ (hψ x hx).1) (w := κ₀ / 2 * coverSize 𝒮 A)
      (w' := κ₀ / 2 * coverSize 𝒮 (A ∪ A')) (fun x hx ↦ by
        change κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) = _
        rw [(hφ x hx).2, Finset.union_self]) fun x hx ↦ by
        change κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) = _
        rw [(hψ x hx).2]
    refine h3.trans ?_
    have h4 : κ₀ / 2 * (coverSize 𝒮 A : ℝ) - κ₀ / 2 * coverSize 𝒮 (A ∪ A') =
        -(κ₀ / 2 * ((coverSize 𝒮 (A ∪ A') : ℝ) - coverSize 𝒮 A)) := by ring
    rw [h4, mul_comm (Real.exp _)]
    gcongr
    exact third_order_size hJ hC ha0.le ha2 hε hδ
  · -- the created states
    set Λ := (ε₀ + J) / J * (1 + (ε₀ + J) / δ) with hΛ
    have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le ((one_le_div hJ).2 (by linarith))
      (le_add_of_nonneg_right (by positivity))
    have hω : 8 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * ((C + 1) * a))) = 8 * Λ * (C + 1) * a := by
      rw [hΛ]; ring
    have hΛa : Λ * (C + 1) * a ≤ 1 / 16 := by
      have h1 := hsmall
      rw [show 16 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * ((C + 1) * a))) =
        16 * (Λ * (C + 1) * a) by rw [hΛ]; ring] at h1
      linarith
    have hΛC : 1 ≤ Λ * (C + 1) := one_le_mul_of_one_le_of_one_le hΛ1 (by linarith)
    have ha16 : a ≤ 1 / 16 := (le_mul_of_one_le_left ha0.le hΛC).trans hΛa
    obtain ⟨ζ, hζ, hζ', hcr⟩ := exists_norm_inner_created_le (Z := Z) (Q := Q) (Ω := Ω) (M := M)
      (ω := 8 * Λ * (C + 1) * a) hκ hJ hh hI hloc h𝒞𝒮 hp hpu hA hWn hV' hVs' hVP' hw' hCa' hQL hN
      (norm_apply_le_of_star_mul_self hZ1 norm_bandCut_le)
      (fun A ↦ by
        rw [← hω]
        exact (hZb (fun x ↦ -N A x) M (abs_neg_le (hN A)) (hNK' A)
          (by simp only [neg_neg]; exact hNK A)).1)
      (by rw [div_le_iff₀ hJ]; nlinarith) hΩ hE hΩe
    refine ⟨ζ, hζ, hζ', fun X₀ hX₀ hX₀𝒮 A hA hAs hAm α hα hAα A' φ hQφ hφ ↦
      (hcr X₀ hX₀ hX₀𝒮 A hA hAs α hα hAα A' φ hQφ hφ).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    refine created_size hJ hC ha0 hη0 hΛ1 hCa' (norm_nonneg _) hAm (by positivity)
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) hη2 hM0
    exact_mod_cast coverSize_le_card _ _

end Band

end PatternGap

end LGT

end
