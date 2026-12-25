/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.FillingBound
import LGTLean.Reduction.ProductVacuum.OperatorNorm
import LGTLean.Reduction.ProductVacuum.Symmetry

/-!
# The gap of a product vacuum perturbed by terms that fill it

Let `H = Σ_e ε_e + Σ_i A_i`, with one-site energies that vanish on the vacuum state of the site and
are at least `Δ > 0` elsewhere, and terms `A_i` that leave no site of their support in the vacuum
(`LGT.ProductVacuum.IsFilling`). The general theory of a weak perturbation
(`LGTLean/Reduction/ProductVacuum/Gap.lean`) asks for `2 e v d (k + 1) ≤ Δ`. For filling terms the
condition is weaker (`LGT.ProductVacuum.IsFillingPerturbation`): with `u = r / m`, `q = 1 + u Y`,

`c d (q^k + μ r) ≤ Δ r`,

where `m` is the least number of excited sites of the configurations on which the functions of a
subspace `L` are supported, and `L` is preserved by the cluster equation. In a gauge theory `L`
consists of the gauge-invariant functions, and `m = 4` on the square lattice. The energy of an
excited site is then at least `Δ - c d μ`.

This is the expansion of `docs/conjectures/compact_group_gap.md`. For the terms of an abelian gauge
theory, which permute the configurations, the scheme is that of
`docs/conjectures/compact_qed_gap.md`.

This file mentions no gauge theory; it belongs in QICLean, with the other files of this directory.

## Main results

* `LGT.ProductVacuum.IsFillingPerturbation.exists_isDressing` — the dressing of the vacuum.
* `LGT.ProductVacuum.IsFillingPerturbation.exists_isSymmetricDressing` — the dressing commutes with
  the product symmetries, when `L` is contained in the functions that they fix.
* `LGT.ProductVacuum.isFilling_two` — the bound of a filling term from operator norms.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {A : ι → Matrix (Config X) (Config X) ℂ} {σ : ExchangeFactor o} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **The numbers of the expansion for filling terms.** `θ` is the weight of an excited site of the
support of a term, `r` the radius of the ball in which the cluster equation is solved, `k` the
number of sites of a term, `m` the least number of sites of an excitation, `u = r / m`. The numbers
`Y`, `Q` and `μ` are bounds for `θ^j / j`, for `θ^j q^{k - j}` with `q = 1 + u Y`, and for
`(θ^j q^{k - j} + u Q / (1 + u)) / j`, `1 ≤ j ≤ k`. -/
structure IsFillingBounds (θ r Y Q μ : ℝ) (k m : ℕ) : Prop where
  /-- The radius is not negative. -/
  radius_nonneg : 0 ≤ r
  /-- An excitation has at least one site. -/
  size_pos : 0 < m
  /-- The bound for `θ^j / j` is not negative. -/
  weight_nonneg : 0 ≤ Y
  /-- The bound for `θ^j / j`. -/
  pow_le : ∀ j : ℕ, 1 ≤ j → j ≤ k → θ ^ j ≤ Y * j
  /-- The bound for `θ^j q^{k - j}`. -/
  pow_mul_le : ∀ j : ℕ, 1 ≤ j → j ≤ k → θ ^ j * (1 + r / m * Y) ^ (k - j) ≤ Q
  /-- The bound for a commutator is not negative. -/
  commutator_nonneg : 0 ≤ μ
  /-- The bound for a commutator. -/
  commutator_le : ∀ j : ℕ, 1 ≤ j → j ≤ k →
    θ ^ j * (1 + r / m * Y) ^ (k - j) + r / m * Q / (1 + r / m) ≤ μ * j

/-- **A perturbation of a product vacuum by filling terms.** The one-site energies vanish on the
vacuum state and are at least `Δ` elsewhere, the terms fill the vacuum sites of their supports and
are bounded by `c` in the weighted norms, a support has at most `k` sites and a site is in at most
`d` supports, and `c d (q^k + μ r) ≤ Δ r`. The functions of the subspace `L`, preserved by the
cluster equation, vanish on the configurations with fewer than `m` excited sites. -/
structure IsFillingPerturbation (σ : ExchangeFactor o) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ε : ∀ e, X e → ℝ) (S : ι → Finset E) (A : ι → Matrix (Config X) (Config X) ℂ)
    (L : Submodule ℂ (Config X → ℂ)) (Δ c θ r Y Q μ : ℝ) (k d m : ℕ) : Prop
    extends IsWeakCoupling o ε S Δ 0 k d, IsFillingBounds θ r Y Q μ k m where
  /-- The bound of the terms is not negative. -/
  bound_nonneg : 0 ≤ c
  /-- The terms fill the vacuum sites of their supports. -/
  isFilling : ∀ i, IsFilling p σ (S i) (A i) θ (r / m) c
  /-- The functions of the subspace are central. -/
  central : ∀ T ∈ L, σ.IsCentralFun T
  /-- The subspace is preserved by the cluster equation. -/
  step_mem : ∀ T ∈ L, clusterStep ε σ A T ∈ L
  /-- The excitations of the subspace have at least `m` sites. -/
  le_card : ∀ T ∈ L, ∀ x ≠ o, T x ≠ 0 → m ≤ (excited o x).card
  /-- The perturbation is weak: the ball of radius `r` is mapped into itself. -/
  ball_le : c * d * ((1 + r / m * Y) ^ k + μ * r) ≤ Δ * r
  /-- The perturbation is weak: the energy of an excited site is positive. -/
  gap_pos' : c * d * μ < Δ

omit [Fintype E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The numbers of sites of an excitation in the supports of the terms add up to at most `d` times
its number of sites. -/
theorem IsWeakCoupling.sum_card_inter_le {Δ v : ℝ} {k d : ℕ} (h : IsWeakCoupling o ε S Δ v k d)
    (I : Finset E) : ∑ i, (I ∩ S i).card ≤ d * I.card := by
  calc ∑ i, (I ∩ S i).card = ∑ i, ∑ e ∈ I, if e ∈ S i then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ e ∈ I, (Finset.univ.filter fun i ↦ e ∈ S i).card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
    _ ≤ I.card • d := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ h.card_terms_le e
    _ = _ := by rw [smul_eq_mul, mul_comm]

/-- The norms with the weights `|I ∩ S i|` add up to at most `d` times the norm with the weight
`|I|`. -/
theorem IsWeakCoupling.sum_blockNorm_card_inter_le {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakCoupling o ε S Δ v k d) (f : Config X → ℂ) :
    ∑ i, blockNorm p o (weigh o (fun I ↦ ((I ∩ S i).card : ℝ)) f) ≤
      d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f) := by
  rw [sum_blockNorm_weigh p o Finset.univ fun i I ↦ Nat.cast_nonneg _,
    ← blockNorm_weigh_mul p o (Nat.cast_nonneg d)]
  refine blockNorm_weigh_mono p o (fun I ↦ by positivity) (fun I ↦ ?_) f
  exact_mod_cast h.sum_card_inter_le I

/-- **The new function in the cluster equation at a site** is bounded by the excitations at this
site of the separate terms: `ε(x) ≥ Δ |supp x|` cancels the weight `|supp x|`. -/
theorem IsWeakCoupling.siteNorm_clusterStep_le_sum {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakCoupling o ε S Δ v k d) (T : Config X → ℂ) (e : E) :
    siteNorm o p (clusterStep ε σ A T) e ≤
      Δ⁻¹ * ∑ i, blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)))) := by
  have hΔ := h.gap_pos
  set F : ι → Config X → ℂ := fun i ↦
    WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)) with hF
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have hsum : WithLp.ofLp (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o)) =
      ∑ i, F i := by
    rw [ofMatrix_sum, conjExp_sum]
    simp only [sum_apply, WithLp.ofLp_sum, hF]
  have h2 : siteNorm o p (clusterStep ε σ A T) e ≤
      blockNorm p o (((Δ⁻¹ : ℝ) : ℂ) • weigh o w (∑ i, F i)) := by
    refine blockNorm_mono p o fun x ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, weigh, weigh, hw]
    by_cases hx : e ∈ excited o x
    · have hxo : x ≠ o := fun h ↦ (mem_excited o).mp hx (congrFun h e)
      have hpos := h.energy_pos hxo
      have hE := h.mul_card_le_energy x
      rw [clusterStep, hsum]
      simp only [ite_eq_left hx, Complex.ofReal_one, one_mul, norm_mul, norm_div, norm_neg,
        Complex.norm_real, Real.norm_natCast, Real.norm_of_nonneg hpos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le)]
      rw [mul_div_assoc', div_le_iff₀ hpos, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hΔ]
      calc _ = Δ * (excited o x).card * ‖(∑ i, F i) x‖ := by ring
        _ ≤ energy ε x * ‖(∑ i, F i) x‖ := by gcongr
        _ = _ := mul_comm _ _
    · simp [hx]
  refine h2.trans ?_
  rw [blockNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le)]
  gcongr
  have h3 : weigh o w (∑ i, F i) = ∑ i, weigh o w (F i) := by
    funext x
    simp only [weigh, Finset.sum_apply, Finset.mul_sum]
  rw [h3]
  exact blockNorm_sum_le p o _ _

namespace IsFillingPerturbation

variable {L : Submodule ℂ (Config X → ℂ)} {Δ c θ r Y Q μ : ℝ} {k d m : ℕ}

theorem ratio_nonneg (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) : 0 ≤ r / m :=
  div_nonneg h.radius_nonneg (Nat.cast_nonneg _)

theorem one_le_base (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) :
    1 ≤ 1 + r / m * Y :=
  le_add_of_nonneg_right (mul_nonneg h.ratio_nonneg h.weight_nonneg)

/-- A function of the subspace in the ball is small at every site: its excitations have at least `m`
sites. -/
theorem isSmallAt (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) {T : Config X → ℂ}
    (hTL : T ∈ L) (hT : ∀ e, siteNorm o p T e ≤ r) (s : Finset E) : IsSmallAt p σ s T (r / m) := by
  refine ⟨h.central T hTL, fun e _ ↦ ?_⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast h.size_pos
  rw [le_div_iff₀ hm, mul_comm, ← blockNorm_weigh_mul p o hm.le]
  refine le_trans (blockNorm_mono p o fun x ↦ ?_) (hT e)
  simp only [weigh, norm_mul, Complex.norm_real]
  by_cases hx : T x = 0
  · simp [hx]
  by_cases he : e ∈ excited o x
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [ite_eq_left he, ite_eq_left he, norm_one, mul_one, Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast h.le_card T hTL x (fun h0 ↦ (mem_excited o).1 he (congrFun h0 e)) hx
  · simp [he]

theorem pow_le_of_card (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) (i : ι) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ (S i).card) : θ ^ j ≤ Y * j :=
  h.pow_le j h1 (h2.trans (h.card_support_le i))

theorem pow_mul_pow_le (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) (i : ι) (j : ℕ) :
    θ ^ j * (1 + r / m * Y) ^ ((S i).card - j) ≤ θ ^ j * (1 + r / m * Y) ^ (k - j) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le_base (Nat.sub_le_sub_right
    (h.card_support_le i) j)) (pow_nonneg (zero_le_one.trans (h.isFilling i).one_le) _)

/-- The commutator of a dressed term with a creation operator. -/
theorem blockNorm_commutator_le (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m)
    {T : Config X → ℂ} (hTL : T ∈ L) (hT : ∀ e, siteNorm o p T e ≤ r) (i : ι) (f : Config X → ℂ) :
    blockNorm p o (WithLp.ofLp ((conjExp (creation σ T) (ofMatrix (A i)) * creation σ f -
        creation σ f * conjExp (creation σ T) (ofMatrix (A i))) (ket o))) ≤
      c * μ * blockNorm p o (weigh o (fun I ↦ ((I ∩ S i).card : ℝ)) f) :=
  (h.isFilling i).blockNorm_commutator_le (h.isSmallAt hTL hT _) h.weight_nonneg
    (h.pow_le_of_card i) h.commutator_nonneg
    (fun j h1 h2 ↦ (h.pow_mul_pow_le i j).trans
      (h.pow_mul_le j h1 (h2.trans (h.card_support_le i))))
    (fun j h1 h2 ↦ (add_le_add_left (h.pow_mul_pow_le i j) _).trans
      (h.commutator_le j h1 (h2.trans (h.card_support_le i)))) f

/-- **The cluster equation maps the ball of radius `r` in `L` into itself.** -/
theorem siteNorm_clusterStep_le (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m)
    {T : Config X → ℂ} (hTL : T ∈ L) (hT : ∀ e, siteNorm o p T e ≤ r) (e : E) :
    siteNorm o p (clusterStep ε σ A T) e ≤ r := by
  have hc := h.bound_nonneg
  have hΔ := h.gap_pos
  have hμ := h.commutator_nonneg
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have hq0 : 0 ≤ (1 + r / m * Y) ^ k := pow_nonneg (zero_le_one.trans h.one_le_base) _
  have h1 : ∀ i, blockNorm p o (weigh o w
      (WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)))) ≤
      c * (1 + r / m * Y) ^ k * (if e ∈ S i then 1 else 0) +
        c * μ * blockNorm p o (weigh o (fun I ↦ ((I ∩ S i).card : ℝ)) (weigh o w T)) := by
    intro i
    have hnn := blockNorm_nonneg p o (weigh o (fun I ↦ ((I ∩ S i).card : ℝ)) (weigh o w T))
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine (blockNorm_mono p o fun x ↦ ?_).trans (((h.isFilling i).blockNorm_conjExp_ket_le
        (h.isSmallAt hTL hT _) h.weight_nonneg (h.pow_le_of_card i)).trans ?_)
      · simp only [weigh, hw]
        split_ifs <;> simp
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le_base (h.card_support_le i)) hc
    · rw [ite_eq_right he, mul_zero, zero_add,
        weigh_conjExp_creation_ket (h.isFilling i).isLocal (h.central T hTL) he]
      exact h.blockNorm_commutator_le hTL hT i _
  have h2 : blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) (weigh o w T)) = siteNorm o p T e := by
    rw [siteNorm, weigh_weigh]
    simp only [hw, mul_ite, mul_one, mul_zero]
  refine (h.siteNorm_clusterStep_le_sum T e).trans ?_
  rw [inv_mul_le_iff₀ hΔ]
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
  have h3 := (h.sum_blockNorm_card_inter_le (p := p) (weigh o w T)).trans
    (mul_le_mul_of_nonneg_left (h2.le.trans (hT e)) (Nat.cast_nonneg d))
  have h4 : ((Finset.univ.filter fun i ↦ e ∈ S i).card : ℝ) ≤ d := by
    exact_mod_cast h.card_terms_le e
  calc _ ≤ c * (1 + r / m * Y) ^ k * d + c * μ * (d * r) := by gcongr
    _ = c * d * ((1 + r / m * Y) ^ k + μ * r) := by ring
    _ ≤ _ := h.ball_le

/-- **The dressing of a product vacuum perturbed by filling terms.** There is `T` in `L` such that
`e^T` dresses the vacuum of `H = Σ_e ε_e + Σ_i A_i`, with the energy `δ = Δ - c d μ` of an excited
site. The bounds do not depend on the number of sites, of states of a site, or of terms. -/
theorem exists_isDressing (h : IsFillingPerturbation σ p ε S A L Δ c θ r Y Q μ k d m) :
    ∃ T ∈ L, ∃ E₀, IsDressing σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - c * d * μ) T E₀ := by
  have hc := h.bound_nonneg
  have hμ := h.commutator_nonneg
  obtain ⟨T, hTL, hT0, hT, heq⟩ := h.exists_cluster_solution_of_ball (p := p) L h.step_mem
    h.radius_nonneg fun T hTL hT ↦ h.siteNorm_clusterStep_le hTL hT
  refine ⟨T, hTL, conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o,
    h.isDressing_of_sub_le (p := p) hT0 (by positivity) h.gap_pos' fun f ↦ ?_⟩
  rw [h.conjExp_sub_eq_sum_commutator (h.central T hTL) heq f]
  refine (blockNorm_sum_le p o _ _).trans ((Finset.sum_le_sum fun i _ ↦
    h.blockNorm_commutator_le hTL hT i f).trans ?_)
  rw [← Finset.mul_sum]
  calc _ ≤ c * μ * (d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f)) := by
        gcongr
        exact h.sum_blockNorm_card_inter_le f
    _ = _ := by ring

end IsFillingPerturbation

/-- **The symmetric dressing of a product vacuum perturbed by filling terms**, for a set `𝒲` of
product matrices `⊗_e w_e` that fix the functions of `L`. -/
theorem IsFillingPerturbation.exists_isSymmetricDressing {L : Submodule ℂ (Config X → ℂ)}
    {Δ c θ r Y Q μ : ℝ} {k d m : ℕ}
    (h : IsFillingPerturbation (.trivial o) p ε S A L Δ c θ r Y Q μ k d m)
    (𝒲 : Set (∀ e, Matrix (X e) (X e) ℂ)) (h𝒲 : ∀ w ∈ 𝒲, FixesVacuum o w)
    (hL : ∀ T ∈ L, ∀ w ∈ 𝒲, Matrix.piKronecker w *ᵥ T = T) :
    ∃ S E₀, IsSymmetricDressing o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - c * d * μ) (Matrix.piKronecker '' 𝒲) S E₀ := by
  obtain ⟨T, hTL, E₀, hT⟩ := h.exists_isDressing
  obtain ⟨S, hS⟩ := hT.exists_isSymmetricDressing 𝒲 h𝒲 (hL T hTL)
  exact ⟨S, E₀, hS⟩

/-! ### Filling terms of bounded operator norm -/

/-- **Filling terms in operator norm.** Let `A` be local on `s`, let it leave no site of `s` in the
vacuum, and let `‖A g‖₂ ≤ c ν^{|J ∩ s|} ‖g‖₂` for `g` with the excited set `J`. Then `A` is a
filling term in the norm `Σ_I ‖P_I f‖₂` for the weight `θ = ν √(1 + (1 + u)²)`: the excited set
after `A` is given by the sites of `J ∩ s` that return to the vacuum, and the sum over their sets is
estimated by the Cauchy–Schwarz inequality. The dimensions of the sites do not enter. -/
theorem isFilling_two {A : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hA : IsLocal σ s A)
    (hfill : ∀ x y, A x y ≠ 0 → ∀ e ∈ s, y e = o e → x e ≠ o e) {c ν u : ℝ} (hc : 0 ≤ c)
    (hν : 1 ≤ ν) (hu : 0 ≤ u)
    (hbound : ∀ (J : Finset E) (g : Config X → ℂ), (∀ x, g x ≠ 0 → excited o x = J) →
      ‖WithLp.toLp 2 (A *ᵥ g)‖ ≤ c * ν ^ (J ∩ s).card * ‖WithLp.toLp 2 g‖) :
    IsFilling 2 σ s A (ν * √(1 + (1 + u) ^ 2)) u c := by
  have hs1 : 1 ≤ √(1 + (1 + u) ^ 2) := by
    rw [Real.one_le_sqrt]
    linarith [sq_nonneg (1 + u)]
  have hθ : 1 ≤ ν * √(1 + (1 + u) ^ 2) := one_le_mul_of_one_le_of_one_le hν hs1
  refine ⟨hA, hfill, hθ, hu, hc, fun ψ ↦ ?_⟩
  rw [← blockNorm_weigh_mul 2 o hc]
  refine blockNorm_weigh_le_of_block 2 o (fun J ↦ by positivity)
    (fun ψ ↦ blockNorm 2 o (weigh o (fun K ↦ (1 + u) ^ (s \ K).card) (A *ᵥ ψ))) ?_
    (fun f f' ↦ ?_) (fun J g hg ↦ ?_) ψ
  · have h0 : weigh o (fun K ↦ (1 + u) ^ (s \ K).card) (A *ᵥ (0 : Config X → ℂ)) = 0 := by
      rw [Matrix.mulVec_zero]
      funext x
      simp [weigh]
    rw [h0, blockNorm_zero]
  · rw [Matrix.mulVec_add, weigh_add]
    exact blockNorm_add_le 2 o _ _
  set a : Finset E → ℝ := fun K ↦
    ‖WithLp.toLp 2 fun x ↦ if excited o x = K then (A *ᵥ g) x else 0‖ with ha
  set φ : Finset E → Finset E := fun B ↦ (J ∪ s) \ B with hφ
  have hinj : Set.InjOn φ (J ∩ s).powerset := by
    intro B hB B' hB' h
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hB hB'
    have hsub : J ∩ s ⊆ J ∪ s := Finset.inter_subset_left.trans Finset.subset_union_left
    rw [← Finset.sdiff_sdiff_eq_self (hB.trans hsub), ← Finset.sdiff_sdiff_eq_self
      (hB'.trans hsub)]
    exact congrArg ((J ∪ s) \ ·) h
  have hzero : ∀ K ∉ (J ∩ s).powerset.image φ, a K = 0 := by
    intro K hK
    rw [ha, norm_eq_zero]
    ext x
    change (if excited o x = K then (A *ᵥ g) x else 0) = 0
    split_ifs with hx
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_contra h
      have h1 := hg y (right_ne_zero_of_mul h)
      have h2 : A x y ≠ 0 := left_ne_zero_of_mul h
      refine hK (Finset.mem_image.2 ⟨(J ∩ s) \ K, Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩)
      subst hx h1
      ext e
      simp only [hφ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, mem_excited]
      by_cases he : e ∈ s
      · have := hfill x y h2 e he
        tauto
      · have := hA.excited_iff x y h2 e he
        tauto
    · rfl
  have h1 : blockNorm 2 o (weigh o (fun K ↦ (1 + u) ^ (s \ K).card) (A *ᵥ g)) =
      ∑ B ∈ (J ∩ s).powerset, (1 + u) ^ B.card * a (φ B) := by
    rw [blockNorm_weigh 2 o fun K ↦ by positivity]
    rw [← Finset.sum_subset (Finset.subset_univ ((J ∩ s).powerset.image φ)) fun K _ hK ↦ by
      rw [show ‖WithLp.toLp 2 fun x ↦ if excited o x = K then (A *ᵥ g) x else 0‖ = 0 from
        hzero K hK, mul_zero], Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have h2 : s \ φ B = B := by
      have h3 := Finset.mem_powerset.1 hB
      ext e
      have h4 := @h3 e
      simp only [hφ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at h4 ⊢
      tauto
    rw [h2]
  have h2 : ∑ B ∈ (J ∩ s).powerset, a (φ B) ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ g)‖ ^ 2 := by
    rw [← sum_norm_sq_block o, ← Finset.sum_image (f := fun K ↦ a K ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have h3 : ∑ B ∈ (J ∩ s).powerset, ((1 + u) ^ B.card) ^ 2 =
      (√(1 + (1 + u) ^ 2) ^ (J ∩ s).card) ^ 2 := by
    have h4 := Finset.sum_pow_mul_eq_add_pow ((1 + u) ^ 2) (1 : ℝ) (J ∩ s)
    simp only [one_pow, mul_one] at h4
    have h5 : (√(1 + (1 + u) ^ 2) ^ (J ∩ s).card) ^ 2 = ((1 + u) ^ 2 + 1) ^ (J ∩ s).card := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (by positivity), add_comm]
    rw [h5, ← h4]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]
  have h4 := hbound J g hg
  have h5 := Finset.sum_mul_sq_le_sq_mul_sq (J ∩ s).powerset (fun B ↦ (1 + u) ^ B.card)
    fun B ↦ a (φ B)
  rw [h1, blockNorm_eq_norm 2 o hg]
  refine (abs_le_of_sq_le_sq' (h5.trans ?_) (by positivity)).2
  rw [h3]
  calc _ ≤ (√(1 + (1 + u) ^ 2) ^ (J ∩ s).card) ^ 2 *
        (c * ν ^ (J ∩ s).card * ‖WithLp.toLp 2 g‖) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg _)
        gcongr
    _ = _ := by rw [mul_pow ν]; ring

end ProductVacuum

end LGT

end
