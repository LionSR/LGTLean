/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.State
import LGTLean.Reduction.LinkNetDynamics
import LGTLean.Reduction.PositiveEnergy

/-!
# Limits of states with small fluxes on every link

Let `ψ_n` be normalized states in `ℓ²(X)`, `X` a group of fluxes on the links `E` of a lattice, for
example the ground states of larger and larger finite volumes. The space of states of the local
algebra is compact only in a weak sense, and since the algebra of a finite region is that of all
bounded operators on an infinite-dimensional space, a weak limit of the states `⟨ψ_n, · ψ_n⟩` need
not be given by a density matrix in any region: the flux of a link may escape to infinity. It does
not if the sequence is **tight** (`LGT.FluxTail.IsTight`): for every link `e` and every `ε > 0` there
is a finite set of fluxes that contains `l_e` with probability at least `1 - ε` in all `ψ_n`.

Let `E` be countable. A tight sequence has a subsequence along which `⟨ψ_n, A ψ_n⟩` converges for
**every** element `A` of the C*-algebra of the local operators
(`LGT.FluxTail.IsTight.exists_tendsto_vectorState`). *The argument.* Let `P` be the projection on
the fluxes that lie in fixed finite sets for the links `e ∈ Y`, a local operator
(`LGT.FluxTail.fluxProj`). The operators `P A P`, `A` localized in `Y`, form a finite-dimensional
space (`LGT.FluxTail.fg_compressed`), because their matrix elements depend only on the finitely many
fluxes in `Y`. Tightness makes `⟨ψ_n, A ψ_n⟩ - ⟨ψ_n, P A P ψ_n⟩` small uniformly in `n`. So a
countable set of operators determines the convergence.

The limit is a state, and it inherits every bound that is uniform in `n`. If the weight of the
`ψ_n` outside the range of `P` is at most `δ`, then `ω(1 - P) ≤ δ` and
`|ω(A) - ω(P A P)| ≤ 2 ‖A‖ √δ` for all `A` (`LGT.FluxTail.norm_limit_one_sub_fluxProj_le`,
`LGT.FluxTail.norm_limit_sub_compress_le`): up to `2 √δ` the limit is on the operators of `Y` a
functional on finite matrices. This is the quantitative form of the statement that the limit is
locally normal. Regularity of a limit of states of finite volumes is proved for gauge theories with
a compact gauge group in arXiv:1512.06319, Lemma 3.7, by other means and with no rate.

The statements mention no gauge theory beyond the fluxes; the file moves to QICLean with
`LGT.FluxTail.fluxNet`.

## Main definitions

* `LGT.FluxTail.fluxProj` — the projection on finitely many fluxes on finitely many links.
* `LGT.FluxTail.IsTight` — **the tight sequences of states**.

## Main results

* `LGT.FluxTail.fg_compressed` — finitely many operators span the compressions.
* `LGT.FluxTail.IsTight.exists_tendsto_vectorState` — **compactness**.
* `LGT.FluxTail.norm_limit_sub_compress_le`, `LGT.FluxTail.norm_limit_one_sub_fluxProj_le` —
  **the limit is locally normal**, with a rate.
* `LGT.FluxTail.norm_limit_mulOp_le` — mean values of functions of the fluxes in the limit.
-/

open Filter Topology ManyBody ManyBody.LocalNet
open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X E F : Type*} [AddCommGroup X] [AddCommGroup F] {c : FluxConfig X E F}

/-! ### Finitely many fluxes on finitely many links -/

variable (c) in
/-- The configurations with fluxes in the finite sets `β e` on the links `e ∈ Y`. -/
def fluxBox (Y : Finset E) (β : E → Finset F) : Set X :=
  {x | ∀ e ∈ Y, c.flux x e ∈ β e}

/-- The projection on the fluxes in finite sets is localized. -/
theorem cut_fluxBox_mem (Y : Finset E) (β : E → Finset F) :
    cut (fluxBox c Y β) ∈ (fluxNet c).region Y := by
  classical
  refine mulOp_mem_linkRegion _ fun x y hxy ↦ ?_
  have h : x ∈ fluxBox c Y β ↔ y ∈ fluxBox c Y β :=
    forall₂_congr fun e he ↦ by rw [hxy e he]
  by_cases hx : x ∈ fluxBox c Y β
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h.1 hx)]
    rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.2 hx)]

variable (c) in
/-- **The projection on the fluxes in the finite sets `β e` on the links `e ∈ Y`**, as an element of
the C*-algebra of the local operators. -/
def fluxProj (Y : Finset E) (β : E → Finset F) : quasiLocal (isCommutantNet c) :=
  ⟨cut (fluxBox c Y β), mem_quasiLocal_of_mem_region _ (cut_fluxBox_mem Y β)⟩

/-- The weight outside the finite sets is at most the sum of the weights link by link. -/
theorem norm_cut_compl_fluxBox_sq_le (Y : Finset E) (β : E → Finset F) (ψ : ℓ²(X, ℂ)) :
    ‖cut (fluxBox c Y β)ᶜ ψ‖ ^ 2 ≤ ∑ e ∈ Y, ‖cut {x | c.flux x e ∉ β e} ψ‖ ^ 2 := by
  rw [← Finset.sum_coe_sort Y]
  refine norm_sq_cut_le_sum (fun x hx ↦ ?_) ψ
  rw [Set.mem_compl_iff, fluxBox, Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨e, he, h⟩ := hx
  exact ⟨⟨e, he⟩, h⟩

variable (c) in
/-- The operators `P A P`, `A` localized in `Y` and `P` the projection on finitely many fluxes on
the links of `Y`. -/
def compressed (Y : Finset E) (β : E → Finset F) :
    Submodule ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  ((fluxNet c).region Y).toSubmodule.map
    ((LinearMap.mulRight ℂ (cut (fluxBox c Y β))).comp
      (LinearMap.mulLeft ℂ (cut (fluxBox c Y β))))

theorem compress_mem_compressed {Y : Finset E} (β : E → Finset F)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : A ∈ (fluxNet c).region Y) :
    cut (fluxBox c Y β) * A * cut (fluxBox c Y β) ∈ compressed c Y β :=
  Submodule.mem_map.2 ⟨A, hA, rfl⟩

/-- There are finitely many configurations with the fluxes on the links of `Y` in finite sets and
no flux elsewhere. -/
theorem finite_fluxBox_inter (Y : Finset E) (β : E → Finset F) :
    (fluxBox c Y β ∩ {x | ∀ e ∉ Y, c.flux x e = 0}).Finite := by
  classical
  refine Set.Finite.of_injOn (f := fun x (e : Y) ↦ c.flux x e)
    (t := Set.univ.pi fun e : Y ↦ (β e : Set F)) (fun x hx e _ ↦ hx.1 e e.2) (fun x hx y hy h ↦ ?_)
    (Set.Finite.pi fun e : Y ↦ (β e).finite_toSet)
  refine c.injective (funext fun e ↦ ?_)
  by_cases he : e ∈ Y
  · exact congrFun h ⟨e, he⟩
  · rw [hx.2 e he, hy.2 e he]

/-- **The compressions `P A P` of the operators localized in `Y` span a finite-dimensional space**,
`P` the projection on finitely many fluxes on the links of `Y`. -/
theorem fg_compressed (Y : Finset E) (β : E → Finset F) : (compressed c Y β).FG := by
  classical
  set R : Set X := fluxBox c Y β ∩ {x | ∀ e ∉ Y, c.flux x e = 0} with hR
  have : Finite R := finite_fluxBox_inter Y β
  -- the matrix elements between the configurations without flux outside `Y`
  let Θ : compressed c Y β →ₗ[ℂ] (R × R → ℂ) :=
    { toFun := fun A p ↦ kernel (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective Θ := by
    refine (injective_iff_map_eq_zero Θ).2 ?_
    rintro ⟨M, hM⟩ h0
    obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hM
    set P := cut (fluxBox c Y β) with hP
    refine Subtype.ext (ext_kernel fun x z ↦ ?_)
    change kernel (P * A * P) x z = 0
    have hmem : P * A * P ∈ linkRegion c Y :=
      mul_mem (mul_mem (cut_fluxBox_mem Y β) hA) (cut_fluxBox_mem Y β)
    by_contra hne
    -- both configurations have fluxes in the finite sets
    have hx : x ∈ fluxBox c Y β := by
      by_contra hx
      exact hne (cut_apply_of_notMem hx _)
    have hz : z ∈ fluxBox c Y β := by
      by_contra hz
      refine hne ?_
      have h1 : P (lp.single 2 z 1) = 0 := by
        rw [hP, cut, mulOp_single, Set.indicator_of_notMem hz, Complex.ofReal_zero, zero_smul]
      change P (A (P (lp.single 2 z 1))) x = 0
      rw [h1, map_zero, map_zero]
      rfl
    -- and they agree outside `Y`
    obtain ⟨x₀, hx₀, hx₀'⟩ := c.exists_restrict Y x
    have hv : ∀ e ∈ Y, c.flux (x - x₀) e = 0 := fun e he ↦ by
      rw [map_sub, Pi.sub_apply, hx₀ e he, sub_self]
    have h1 := kernel_add_of_mem hmem x₀ (z - (x - x₀)) hv
    rw [add_sub_cancel, sub_add_cancel] at h1
    have hx₀R : x₀ ∈ R := ⟨fun e he ↦ by rw [hx₀ e he]; exact hx e he, hx₀'⟩
    have hz₀R : z - (x - x₀) ∈ R := by
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rw [map_sub, Pi.sub_apply, hv e he, sub_zero]
        exact hz e he
      · rw [map_sub, Pi.sub_apply, map_sub, Pi.sub_apply, hx₀' e he, sub_zero,
          eq_of_kernel_ne_zero_of_mem hmem hne he, sub_self]
    exact hne (h1.trans (congrFun h0 (⟨x₀, hx₀R⟩, ⟨_, hz₀R⟩)))
  exact Module.Finite.iff_fg.1 (FiniteDimensional.of_injective Θ hinj)

/-! ### Compactness -/

variable (c) in
/-- **A tight sequence of states**: for every link `e` and every `ε > 0` there is a finite set of
fluxes such that the weight of the fluxes of `e` outside it is at most `ε` in all states of the
sequence. -/
def IsTight (ψ : ℕ → ℓ²(X, ℂ)) : Prop :=
  ∀ e, ∀ ε : ℝ, 0 < ε → ∃ β : Finset F, ∀ n, ‖cut {x | c.flux x e ∉ β} (ψ n)‖ ^ 2 ≤ ε

omit [AddCommGroup X] in
/-- The compression of a state to a set of configurations that contains all but the weight `δ`. -/
theorem norm_vectorFunctional_sub_cut_le {ψ : ℓ²(X, ℂ)} (hψ : ‖ψ‖ = 1) {B : Set X} {δ : ℝ}
    (hδ : ‖cut Bᶜ ψ‖ ^ 2 ≤ δ) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖vectorFunctional ψ A - vectorFunctional ψ (cut B * A * cut B)‖ ≤ 2 * ‖A‖ * √δ := by
  refine (norm_vectorFunctional_sub_compress_le ψ A (isSelfAdjoint_cut B)
    (norm_cut_apply_le B ψ)).trans ?_
  rw [hψ, one_mul, sub_cut_apply]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hδ) (by positivity)

/-- **Compactness.** Let the set of links be countable and let `ψ_n` be a tight sequence of
normalized states. There is a subsequence along which `⟨ψ_n, A ψ_n⟩` converges for every element `A`
of the C*-algebra generated by the bounded operators on the finite sets of links. -/
theorem IsTight.exists_tendsto_vectorState [Countable E] {ψ : ℕ → ℓ²(X, ℂ)} (h : IsTight c ψ)
    (hψ : ∀ n, ‖ψ n‖ = 1) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : quasiLocal (isCommutantNet c) →L[ℂ] ℂ,
        ∀ A, Tendsto (fun n ↦ vectorState _ (ψ (φ n)) A) atTop (𝓝 (ω A)) := by
  classical
  -- finite sets of fluxes for every accuracy
  choose β hβ using fun (k : ℕ) (e : E) ↦ h e (1 / ((k : ℝ) + 1)) (by positivity)
  choose G hG using fun p : Finset E × ℕ ↦ fg_compressed (c := c) p.1 (β p.2)
  obtain ⟨φ, hφ, hlim⟩ := exists_strictMono_forall_exists_tendsto
    (D := ⋃ p, (G p : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))))
    (Set.countable_iUnion fun p ↦ (G p).countable_toSet)
    (ρ := fun n ↦ vectorFunctional (ψ n)) (C := 1) fun n ↦ by
      simpa [hψ n] using norm_vectorFunctional_le (ψ n)
  have hA : ∀ A ∈ quasiLocal (isCommutantNet c),
      ∃ a, Tendsto (fun n ↦ vectorFunctional (ψ (φ n)) A) atTop (𝓝 a) := by
    refine fun A hA ↦ hlim A fun ε hε ↦ ?_
    obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt _ hA (half_pos hε)
    -- the accuracy that is needed for `Y` and `B`
    have h0 : Tendsto (fun k : ℕ ↦ 2 * ‖B‖ * √(Y.card * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Y.card : ℝ)
      have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul (2 * ‖B‖)
      simpa using h2
    obtain ⟨k, hk⟩ := (h0.eventually_le_const (half_pos hε)).exists
    refine ⟨cut (fluxBox c Y (β k)) * B * cut (fluxBox c Y (β k)), ?_, fun n ↦ ?_⟩
    · refine Submodule.span_mono (Set.subset_iUnion _ (Y, k)) ?_
      rw [hG]
      exact compress_mem_compressed _ hB
    · have h1 : ‖vectorFunctional (ψ n) A - vectorFunctional (ψ n) B‖ ≤ ε / 2 := by
        rw [← map_sub]
        refine (norm_vectorFunctional_apply_le _ _).trans ?_
        rw [hψ n, one_pow, mul_one]
        exact hAB.le
      have h2 := norm_vectorFunctional_sub_cut_le (hψ n) (B := fluxBox c Y (β k))
        ((norm_cut_compl_fluxBox_sq_le Y (β k) (ψ n)).trans
          (Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hβ k e n)) B
      rw [nsmul_eq_mul] at h2
      exact (norm_sub_le_norm_sub_add_norm_sub _ (vectorFunctional (ψ n) B) _).trans
        ((add_le_add h1 (h2.trans hk)).trans_eq (add_halves ε))
  choose a ha using fun A : quasiLocal (isCommutantNet c) ↦ hA A A.2
  exact ⟨φ, hφ, continuousLinearMapOfTendsto (fun n ↦ vectorState _ (ψ (φ n)))
    (tendsto_pi_nhds.2 ha), ha⟩

/-! ### Bounds in the limit -/

section Limit

variable {ι : Type*} {l : Filter ι} [l.NeBot] {ψ : ι → ℓ²(X, ℂ)}
  {ω : quasiLocal (isCommutantNet c) →L[ℂ] ℂ}
  (hlim : ∀ A, Tendsto (fun i ↦ vectorState _ (ψ i) A) l (𝓝 (ω A)))

include hlim

/-- The limit of normalized vector states is a state. -/
theorem isState_of_tendsto_vectorState (hψ : ∀ i, ‖ψ i‖ = 1) : IsState ω :=
  .of_tendsto (fun i ↦ isState_vectorState _ (hψ i)) hlim

/-- **The fluxes stay finite in the limit**: if the weight outside the finite sets `β e`, `e ∈ Y`,
is at most `δ` in the states of the sequence, then `ω(1 - P) ≤ δ` for the projection `P` on these
fluxes. -/
theorem norm_limit_one_sub_fluxProj_le {Y : Finset E} {β : E → Finset F} {δ : ℝ}
    (hδ : ∀ᶠ i in l, ‖cut (fluxBox c Y β)ᶜ (ψ i)‖ ^ 2 ≤ δ) : ‖ω (1 - fluxProj c Y β)‖ ≤ δ := by
  refine le_of_tendsto (hlim _).norm (hδ.mono fun i hi ↦ le_trans (le_of_eq ?_) hi)
  have h1 : vectorState (quasiLocal (isCommutantNet c)) (ψ i) (1 - fluxProj c Y β) =
      inner ℂ (ψ i) (cut (fluxBox c Y β)ᶜ (ψ i)) := by
    rw [← sub_cut_apply]
    rfl
  have h2 : cut (fluxBox c Y β)ᶜ (cut (fluxBox c Y β)ᶜ (ψ i)) = cut (fluxBox c Y β)ᶜ (ψ i) := by
    refine lp.ext <| funext fun x ↦ ?_
    by_cases hx : x ∈ (fluxBox c Y β)ᶜ
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  have h3 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
    (isSelfAdjoint_cut (fluxBox c Y β)ᶜ)) (ψ i) (cut (fluxBox c Y β)ᶜ (ψ i))
  change inner ℂ (cut (fluxBox c Y β)ᶜ (ψ i)) _ = inner ℂ (ψ i) (cut _ _) at h3
  rw [h2] at h3
  rw [h1, ← h3, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- **The limit is locally normal, with a rate**: if the weight outside the finite sets `β e`,
`e ∈ Y`, is at most `δ` in the states of the sequence, then `|ω(A) - ω(P A P)| ≤ 2 ‖A‖ √δ` for the
projection `P` on these fluxes and every element `A` of the algebra. For `A` localized in `Y` the
operators `P A P` form a finite-dimensional space (`LGT.FluxTail.fg_compressed`). -/
theorem norm_limit_sub_compress_le (hψ : ∀ i, ‖ψ i‖ = 1) {Y : Finset E} {β : E → Finset F} {δ : ℝ}
    (hδ : ∀ᶠ i in l, ‖cut (fluxBox c Y β)ᶜ (ψ i)‖ ^ 2 ≤ δ)
    (A : quasiLocal (isCommutantNet c)) :
    ‖ω A - ω (fluxProj c Y β * A * fluxProj c Y β)‖ ≤ 2 * ‖A‖ * √δ :=
  le_of_tendsto ((hlim A).sub (hlim _)).norm (hδ.mono fun i hi ↦
    norm_vectorFunctional_sub_cut_le (hψ i) hi (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))

/-- **Mean values of functions of the fluxes in the limit**: a bounded function `G ≥ 0` of the
fluxes on the links of `Y` whose mean value is at most `C` in the states of the sequence has a mean
value of at most `C` in the limit. -/
theorem norm_limit_mulOp_le {Y : Finset E} {G : X → ℝ} {K : ℝ} (hG : ∀ x, |G x| ≤ K)
    (hG0 : ∀ x, 0 ≤ G x) (hY : ∀ x y, (∀ e ∈ Y, c.flux x e = c.flux y e) → G x = G y) {C : ℝ}
    (hC : ∀ᶠ i in l, ∑' x, G x * ‖ψ i x‖ ^ 2 ≤ C) :
    ‖ω ⟨mulOp G K hG, mem_quasiLocal_of_mem_region _ (mulOp_mem_linkRegion hG hY)⟩‖ ≤ C := by
  refine le_of_tendsto (hlim _).norm (hC.mono fun i hi ↦ le_trans (le_of_eq ?_) hi)
  have h1 : inner ℂ (ψ i) (mulOp G K hG (ψ i)) = ((∑' x, G x * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [mulOp_apply, RCLike.inner_apply', mul_left_comm, Complex.conj_mul']
    push_cast
    rfl
  change ‖inner ℂ (ψ i) (mulOp G K hG (ψ i))‖ = _
  rw [h1, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg fun x ↦ mul_nonneg (hG0 x) (sq_nonneg _))]

end Limit

end FluxTail

end LGT
