/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.EnergyLevels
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
decay exponentially with the distance of the excitations. The constants do not depend on the number
of the sites.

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

/-- **A matrix element with weights.** If `F` has the value `r` on the support of `φ` and `r'` on
that of `ψ`, then `|⟨φ, A ψ⟩| ≤ e^{r - r'} ‖e^{-F} A e^F‖ ‖φ‖ ‖ψ‖`. -/
theorem norm_inner_le_of_expConj {X : Type*} {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {φ ψ : ℓ²(X, ℂ)} {r r' : ℝ} (hφ : ∀ x, φ x ≠ 0 → F x = r)
    (hψ : ∀ x, ψ x ≠ 0 → F x = r') : ‖⟪φ, A ψ⟫_ℂ‖ ≤
      Real.exp (r - r') * ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) A‖ * ‖φ‖ * ‖ψ‖ := by
  have h1 : weightOp (fun x ↦ -F x) M (abs_neg_le hF) φ = (Real.exp (-r) : ℂ) • φ :=
    lp.ext (funext fun x ↦ by
      change (Real.exp (-F x) : ℂ) * φ x = (Real.exp (-r) : ℂ) * φ x
      by_cases h : φ x = 0
      · rw [h, mul_zero, mul_zero]
      · rw [hφ x h])
  have h2 : weightOp (fun x ↦ - -F x) M (abs_neg_le (abs_neg_le hF)) ψ = (Real.exp r' : ℂ) • ψ :=
    lp.ext (funext fun x ↦ by
      change (Real.exp (- -F x) : ℂ) * ψ x = (Real.exp r' : ℂ) * ψ x
      by_cases h : ψ x = 0
      · rw [h, mul_zero, mul_zero]
      · rw [neg_neg, hψ x h])
  have h3 : ⟪φ, expConj (fun x ↦ -F x) M (abs_neg_le hF) A ψ⟫_ℂ =
      (Real.exp (r' - r) : ℂ) * ⟪φ, A ψ⟫_ℂ := by
    calc _ = ⟪weightOp (fun x ↦ -F x) M (abs_neg_le hF) φ,
          A (weightOp (fun x ↦ - -F x) M (abs_neg_le (abs_neg_le hF)) ψ)⟫_ℂ :=
          ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
            (isSelfAdjoint_mulOp _ _ _ : IsSelfAdjoint (weightOp (fun x ↦ -F x) M
              (abs_neg_le hF)))) φ _).symm
      _ = _ := by
          rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, ← Real.exp_add]
          congr 3
          ring
  have h4 : ⟪φ, A ψ⟫_ℂ = (Real.exp (r - r') : ℂ) *
      ⟪φ, expConj (fun x ↦ -F x) M (abs_neg_le hF) A ψ⟫_ℂ := by
    rw [h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel, sub_self,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (r - r') * (‖φ‖ * (‖expConj (fun x ↦ -F x) M (abs_neg_le hF) A‖ * ‖ψ‖)) :=
        mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (Real.exp_pos _).le
    _ = _ := by ring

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

/-- **A band above one pattern is a space of localized excitations.** The hypotheses on `h`, `𝒞`,
`V`, `p`, `F` are those of `LGT.PatternGap.exists_levels`. Moreover, `h_b` depends on the
sites in `I_b`, the operators in `𝒞_X` have no matrix elements between configurations that differ
outside `X`, and `𝒞_X = 0` for the sets `X` outside a class `𝒮` that contains the unions of its
sets that meet. Let `ε₀` be a value of `H₀ = ∑_b h_b` with the distance `δ` from the others, let `Q`
be the projection on the functions supported where `H₀ = ε₀`, let `F` be preserved by the bounded
functions of `H₀`, and let `16 ((ε₀ + J) / J) (1 + (ε₀ + J) / δ) C a ≤ 1`. Then there are operators
`Z`, `k` that preserve `F` and a number `E` with

* `Z* Z = Q`, `Z Q = Z`, `Q k = k = k Q` and `H Z = Z k`;
* `|E_0 - E| ≤ J a` for the lowest level `E_0` of `H` on `F`;
* `‖k - (E + ε₀) Q‖ ≤ 4 (ε₀ + J) C a`;
* `|⟨φ, (k - (E + ε₀) Q) ψ⟩| ≤ 4 (ε₀ + J) C a e^{-(κ₀ / 2) (N(A ∪ A') - N(A))} ‖φ‖ ‖ψ‖` for
  states `φ` and `ψ` supported on the configurations that differ from `p` at the sites in `A` and
  in `A'`, respectively, where `N` is `LGT.PatternGap.coverSize 𝒮`. -/
theorem exists_local_band {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 < C ∧ ∀ {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
      [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {𝒮 : Set (Finset 𝔼)}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {V : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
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
      0 ≤ ε₀ → 0 < δ → (∀ x, ∑ b, h b x = ε₀ ∨ δ ≤ |∑ b, h b x - ε₀|) →
      16 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * (C * a))) ≤ 1 →
      ∃ (Z k : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (E : ℝ),
        star Z * Z = bandCut (fun x ↦ ∑ b, h b x) ε₀ ∧
        Z * bandCut (fun x ↦ ∑ b, h b x) ε₀ = Z ∧
        bandCut (fun x ↦ ∑ b, h b x) ε₀ * k = k ∧ k * bandCut (fun x ↦ ∑ b, h b x) ε₀ = k ∧
        (∀ ψ ∈ F, Z ψ ∈ F) ∧ (∀ ψ ∈ F, k ψ ∈ F) ∧
        (∀ ψ x, ((∑ b, h b x : ℝ) : ℂ) * Z ψ x + (∑ X, V X) (Z ψ) x = Z (k ψ) x) ∧
        |level F (fun x ↦ ∑ b, h b x) (∑ X, V X) 0 - E| ≤ J * a ∧
        ‖k - ((E + ε₀ : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) ε₀‖ ≤
          4 * ((ε₀ + J) * (C * a)) ∧
        ∀ (A A' : Finset 𝔼) (φ ψ : ConfigL2 𝔼 κ), (∀ x, φ x ≠ 0 → excitedSites p x = A) →
          (∀ x, ψ x ≠ 0 → excitedSites p x = A') →
          ‖⟪φ, (k - ((E + ε₀ : ℝ) : ℂ) • bandCut (fun x ↦ ∑ b, h b x) ε₀) ψ⟫_ℂ‖ ≤
            4 * ((ε₀ + J) * (C * a)) * Real.exp (-(κ₀ / 2 *
              ((coverSize 𝒮 (A ∪ A') : ℝ) - coverSize 𝒮 A))) * ‖φ‖ * ‖ψ‖ := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_family hκ
  refine ⟨a₀, C + 1, ha₀, by linarith, ?_⟩
  intro 𝔼 κ B _ _ _ h I J 𝒮 𝒞 V v a hJ hh hI hhI h𝒞 hloc h𝒮 h𝒞𝒮 hV hVs hw ha0 ha p F ε₀ δ hp hFc
    hpF hF𝒞 hFd hε hδ hgap hsmall
  classical
  set d : (𝔼 → κ) → ℝ := fun x ↦ ∑ b, h b x with hd
  have hs : C * a < 1 := ((mul_le_mul_of_nonneg_left ha hC).trans hCa).trans_lt (by norm_num)
  have hpos : ∀ x, 0 ≤ d x := fun x ↦ Finset.sum_nonneg fun b _ ↦ by
    rcases hh b x with h0 | h0
    exacts [h0.ge, hJ.le.trans h0]
  -- a remainder that is small in comparison with all weights
  set M : ℝ := κ₀ / 2 * Fintype.card 𝔼 with hM
  obtain ⟨n₀, hn₀, hη⟩ : ∃ n₀ : ℕ, 0 < n₀ ∧ Real.exp (2 * M) *
      (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀))) ≤ J * a := by
    have h1 : Tendsto (fun n₀ : ℕ ↦ Real.exp (2 * M) *
        (3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)))) atTop
          (𝓝 (Real.exp (2 * M) * (3 * J * Fintype.card 𝔼 * 0))) := by
      refine Tendsto.const_mul _ (Tendsto.const_mul _
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_))
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    rw [mul_zero, mul_zero] at h1
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually_le_const (by positivity : 0 < J * a))
    exact ⟨n₁ + 1, Nat.succ_pos _, hn₁ _ (Nat.le_succ _)⟩
  have hM0 : 0 ≤ M := by positivity
  set η := 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ J * a := (le_mul_of_one_le_left hη0 (Real.one_le_exp (by positivity))).trans hη
  obtain ⟨U, E, hU, hUF, -, hform, -, -, W, V', v', hA, hWn, hWs, hV', hVs', hVP', hw'⟩ :=
    H hJ hn₀ hh hI (h𝒞 n₀) hV hVs hw ha0.le ha
  have hUF' := star_apply_mem_of_forall (h𝒞 n₀).star_mem hUF hFc hF𝒞
  -- the lowest level
  have hrel : IsRelativeTransform F d (∑ X, V X) U E (C * a) η :=
    ⟨hU, hUF F hFc hF𝒞, hUF', hA.exists_star, fun ψ φ hφ ↦ ⟨U φ + U ((∑ X, V X) ψ) -
      ((E : ℂ) • 1 + W + ∑ X, V' X) (U ψ), fun x ↦ by
        have h1 := hA.isConjugate ψ φ hφ x
        rw [lp.coeFn_sub, Pi.sub_apply, h1]
        ring⟩, fun ψ φ hφ ↦ (hform ψ φ hφ).2⟩
  have hne : (ketL2 p : ConfigL2 𝔼 κ) ≠ 0 := fun h0 ↦ by
    have h2 := LocalCutoff.norm_ketL2_eq_one p
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  have hE : |level F d (∑ X, V X) 0 - E| ≤ J * a :=
    (hrel.abs_level_zero_sub_le hpos (mul_nonneg hC ha0.le) hs hpF hne fun x ↦ by
      by_cases hx : x = p
      · rw [hx, hd]
        simp only [hp, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul]
      · rw [ketL2_apply, ite_eq_right hx, mul_zero]).trans hη1
  -- the weights
  let N : Finset 𝔼 → (𝔼 → κ) → ℝ := fun A x ↦ κ₀ / 2 * coverSize 𝒮 (A ∪ excitedSites p x)
  have hN : ∀ A x, |N A x| ≤ M := fun A x ↦ by
    have h1 : (coverSize 𝒮 (A ∪ excitedSites p x) : ℝ) ≤ Fintype.card 𝔼 := by
      exact_mod_cast coverSize_le_card _ _
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hNle : ∀ A X, X ∈ 𝒮 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      N A y ≤ N A x + κ₀ / 2 * X.card := fun A X hX x y hxy hx ↦ by
    have h1 := coverSize_excitedSites_le h𝒮 hhI hp A hX hxy hx
    have h2 : (coverSize 𝒮 (A ∪ excitedSites p y) : ℝ) ≤
        coverSize 𝒮 (A ∪ excitedSites p x) + X.card := by exact_mod_cast h1
    calc N A y ≤ κ₀ / 2 * (coverSize 𝒮 (A ∪ excitedSites p x) + X.card) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hNabs : ∀ A X, V' X ≠ 0 → ∀ x y, (∀ e ∉ X, x e = y e) → energyLabel h I X x ≠ 0 →
      energyLabel h I X y ≠ 0 → |N A x - N A y| ≤ κ₀ / 2 * X.card := fun A X hX x y hxy hx hy ↦ by
    have hX𝒮 := h𝒞𝒮 X _ (hV'.mem X) hX
    rw [abs_le]
    constructor
    · linarith [hNle A X hX𝒮 x y hxy hx]
    · linarith [hNle A X hX𝒮 y x (fun e he ↦ (hxy e he).symm) hy]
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
  have hzero : ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      expConj (fun _ ↦ (0 : ℝ)) M (fun _ ↦ by rwa [abs_zero]) A = A := fun A ↦
    ext_ketL2_apply fun x y ↦ by
      rw [expConj_ketL2_apply, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hKn : ‖R * K * R‖ ≤ (C + 1) * a := by
    have h1 := hbound (fun _ ↦ 0) (fun _ ↦ by rwa [abs_zero]) fun X _ x y _ _ _ ↦ by
      rw [sub_self, abs_zero]
      positivity
    rwa [hzero] at h1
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
  have hKm : K ∈ preservingAlgebra F := by
    have h1 : ∀ ψ ∈ F, K ψ ∈ F := fun ψ hψ ↦ by
      have h3 := hA.apply_mem_of_mem hFc (fun G M hG ↦ hFd G M hG) (hUF F hFc hF𝒞) hUF'
        (fun ψ hψ ↦ by
          rw [_root_.sum_apply]
          exact Submodule.sum_mem _ fun X _ ↦ hF𝒞 X _ (hV.mem X) ψ hψ) hpos ψ hψ
      have h4 : K ψ = ((E : ℂ) • 1 + W + ∑ X, V' X) ψ - (E : ℂ) • ψ := by
        change (∑ X, V' X) ψ + W ψ = (E : ℂ) • ψ + W ψ + (∑ X, V' X) ψ - (E : ℂ) • ψ
        abel
      rw [h4]
      exact F.sub_mem h3 (F.smul_mem _ hψ)
    have h3 : star K = K := by
      rw [hK, star_add, hWs.star_eq, star_sum]
      simp only [(hVs' _).star_eq]
    exact ⟨h1, by rw [h3]; exact h1⟩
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
    fun ψ hψ ↦ F.add_mem (hkm.1 ψ hψ) (F.smul_mem _ (hQm.1 ψ hψ)), fun ψ x ↦ ?_, hE, ?_,
    fun A A' φ ψ hφ hψ ↦ ?_⟩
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
    have h1 := (hZb (fun _ ↦ 0) M (fun _ ↦ by rwa [abs_zero]) (by rwa [hzero])
      (by simp only [neg_zero]; rwa [hzero])).2
    rwa [hzero] at h1
  · rw [hkE]
    have h1 := (hZb (fun x ↦ -N A x) M (abs_neg_le (hN A)) (hNK' A)
      (by simp only [neg_neg]; exact hNK A)).2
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

end Band

end PatternGap

end LGT

end
