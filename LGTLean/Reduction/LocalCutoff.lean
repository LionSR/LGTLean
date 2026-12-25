/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.GroundStateBox

/-!
# A cutoff with one height for every site

Let `𝔼` be a set of sites, `κ` the set of basis states of one site and `f : κ → ℕ` a height, for
example the electric flux of a link. On `ℓ²(𝔼 → κ)` let `H = d + Σ_p T_p + R` with a real diagonal
term `d`, unbounded in general, and bounded operators such that

* `T_p` acts on the sites in a finite set `S_p`, and `‖T_p‖ ≤ τ`;
* `R` commutes with the cutoffs, for example a penalty for the violation of Gauss' law, which is a
  function of the gauge transformations.

Let `Ω` be a ground state of `H` with a gap `Δ`, and let `B` be the set of the configurations with
the height at most `M_e` at the site `e`. **What `H` carries across the boundary of `B` is a sum
over the sites of the terms**: a term `T_p` commutes with the cutoffs at the sites outside `S_p`, so
that

`‖1_B T_p 1_{Bᶜ} Ω‖ ≤ ‖T_p‖ Σ_{e ∈ S_p} ‖1_{f(k_e) > M_e} Ω‖`

(`LGT.LocalCutoff.norm_cut_apply_cut_compl_le`). If at most `n` terms act on a site and `w` is the
sum of the norms `‖1_{f(k_e) > M_e} Ω‖` over the sites, then for `w ≤ 1/2` and `4 n τ w ≤ Δ` the
Hamiltonian on `B` has a unique ground state `Φ`, with a gap of at least `Δ/2`, and
`‖Ω - Φ‖ ≤ 2 w + 4 n τ w / Δ` (`LGT.LocalCutoff.exists_isGapped_boxMatrix_of_tails`). The sum over
the sites is finite uniformly in the volume if the heights `M_e` grow with the distance from a
point.

The terms are arbitrary operators of the local algebras and not weighted permutations of the
configurations, as in `LGT.FluxTail.HopData`. This is needed for a nonabelian gauge group, where a
link variable maps a basis state to a combination of basis states. The gap is a hypothesis on all of
`ℓ²(𝔼 → κ)`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open scoped ENNReal lp InnerProductSpace
open Matrix ManyBody LGT.FluxTail

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P I : Type*}

/-- **The configurations with the height at most `M e` at the site `e`.** -/
def heightBox (f : κ → ℕ) (M : 𝔼 → ℕ) : Set (𝔼 → κ) := {k | ∀ e, f (k e) ≤ M e}

/-- The configurations with a height above `M e` at the site `e`. -/
def aboveHeight (f : κ → ℕ) (M : 𝔼 → ℕ) (e : 𝔼) : Set (𝔼 → κ) := {k | M e < f (k e)}

/-- **An operator on the sites in `S` commutes with every cutoff that looks at the other sites
only.** -/
theorem cut_apply_comm {S : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hT : T ∈ (configNet 𝔼 κ).region S) {U : Set (𝔼 → κ)}
    (hU : ∀ x y : 𝔼 → κ, (∀ e ∉ S, x e = y e) → (x ∈ U ↔ y ∈ U)) (ψ : ConfigL2 𝔼 κ) :
    cut U (T ψ) = T (cut U ψ) := by
  classical
  have key : cut U ∘L T = T ∘L cut U := ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
    have hy : cut U (ketL2 y) = if y ∈ U then ketL2 y else 0 := lp.ext (funext fun z ↦ by
      by_cases hz : z ∈ U
      · rw [cut_apply_of_mem hz]
        by_cases hyU : y ∈ U
        · rw [ite_eq_left hyU]
        · rw [ite_eq_right hyU, ketL2_apply, ite_eq_right fun h : z = y ↦ hyU (h ▸ hz)]
          rfl
      · rw [cut_apply_of_notMem hz]
        by_cases hyU : y ∈ U
        · rw [ite_eq_left hyU, ketL2_apply, ite_eq_right fun h : z = y ↦ hz (h ▸ hyU)]
        · rw [ite_eq_right hyU]
          rfl)
    change cut U (T (ketL2 y)) x = T (cut U (ketL2 y)) x
    rw [hy]
    by_cases hxy : ∀ e ∉ S, x e = y e
    · by_cases hx : x ∈ U
      · rw [cut_apply_of_mem hx, ite_eq_left ((hU x y hxy).1 hx)]
      · rw [cut_apply_of_notMem hx, ite_eq_right fun h ↦ hx ((hU x y hxy).2 h), map_zero]
        rfl
    · push Not at hxy
      have h0 := (mem_configNet_region_iff.1 hT).1 x y (by simpa using hxy)
      have h1 : cut U (T (ketL2 y)) x = 0 := by
        by_cases hx : x ∈ U
        · rw [cut_apply_of_mem hx, h0]
        · exact cut_apply_of_notMem hx _
      rw [h1]
      split_ifs
      · exact h0.symm
      · rw [map_zero]
        rfl)
  exact congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A ψ) key

theorem cut_cut (U V : Set (𝔼 → κ)) (ψ : ConfigL2 𝔼 κ) : cut U (cut V ψ) = cut (U ∩ V) ψ :=
  lp.ext (funext fun x ↦ by
    by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;>
      simp [cut_apply_of_mem, cut_apply_of_notMem, hU, hV])

/-- **What a local term carries across the boundary of the box** is bounded by the weight of the
function above the heights at the sites of the term. -/
theorem norm_cut_apply_cut_compl_le (f : κ → ℕ) (M : 𝔼 → ℕ) {S : Finset 𝔼}
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : T ∈ (configNet 𝔼 κ).region S)
    (ψ : ConfigL2 𝔼 κ) :
    ‖cut (heightBox f M) (T (cut (heightBox f M)ᶜ ψ))‖ ≤
      ‖T‖ * ∑ e ∈ S, ‖cut (aboveHeight f M e) ψ‖ := by
  set B := heightBox f M with hB
  -- the cutoff at the sites outside `S`
  set U : Set (𝔼 → κ) := {k | ∀ e ∉ S, f (k e) ≤ M e} with hU
  have hUS : ∀ x y : 𝔼 → κ, (∀ e ∉ S, x e = y e) → (x ∈ U ↔ y ∈ U) := fun x y h ↦
    forall₂_congr fun e he ↦ by rw [h e he]
  have hBU : B ∩ U = B := Set.inter_eq_left.2 fun k hk e _ ↦ hk e
  have h1 : cut B (T (cut Bᶜ ψ)) = cut B (T (cut (U ∩ Bᶜ) ψ)) := by
    rw [← cut_cut U, ← cut_apply_comm hT hUS, cut_cut, hBU]
  rw [h1]
  refine (norm_cut_apply_le _ _).trans ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  refine norm_cut_le_sum S (fun k hk ↦ ?_) ψ
  obtain ⟨hkU, hkB⟩ := hk
  have hkB' : ¬ ∀ e, f (k e) ≤ M e := hkB
  push Not at hkB'
  obtain ⟨e, he⟩ := hkB'
  exact ⟨e, by_contra fun h ↦ (hkU e h).not_gt he, he⟩

variable [Fintype 𝔼] [Fintype P] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- **The weight outside the box, and what the terms carry across its boundary**, for `T_p` on the
sites in `S_p` with norm at most `τ`, at most `n` terms at a site, and weights
`‖1_{f(k_e) > M_e} Ω‖` of the sites that add up to at most `w`. -/
theorem norm_cut_compl_le_of_tails [DecidableEq 𝔼] {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {S : P → Finset 𝔼} (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) {τ : ℝ}
    (hτ : ∀ p, ‖T p‖ ≤ τ) (hτ0 : 0 ≤ τ) {n : ℕ}
    (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ n) {f : κ → ℕ} {M : 𝔼 → ℕ}
    {Ω : ConfigL2 𝔼 κ} {w : ℝ} (hw : ∑ e, ‖cut (aboveHeight f M e) Ω‖ ≤ w) (e : I ↪ (𝔼 → κ))
    (he : Set.range e = heightBox f M) :
    ‖cut (Set.range e)ᶜ Ω‖ ≤ w ∧
      ‖cut (Set.range e) ((∑ p, T p) (cut (Set.range e)ᶜ Ω))‖ ≤ n * τ * w := by
  constructor
  · refine le_trans ?_ hw
    refine norm_cut_le_sum Finset.univ (fun k hk ↦ ?_) Ω
    rw [he] at hk
    have hk' : ¬ ∀ e, f (k e) ≤ M e := hk
    push Not at hk'
    exact hk'.imp fun e h ↦ ⟨Finset.mem_univ e, h⟩
  · rw [he, _root_.sum_apply, map_sum]
    calc ‖∑ p, cut (heightBox f M) (T p (cut (heightBox f M)ᶜ Ω))‖
        ≤ ∑ p, τ * ∑ e ∈ S p, ‖cut (aboveHeight f M e) Ω‖ :=
          norm_sum_le_of_le _ fun p _ ↦ (norm_cut_apply_cut_compl_le f M (hT p) Ω).trans
            (mul_le_mul_of_nonneg_right (hτ p) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      _ = τ * ∑ e, ((Finset.univ.filter fun p ↦ e ∈ S p).card : ℝ) *
            ‖cut (aboveHeight f M e) Ω‖ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm' (t' := Finset.univ)
            (s' := fun e ↦ Finset.univ.filter fun p ↦ e ∈ S p) (by simp)]
          exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ τ * ∑ e, (n : ℝ) * ‖cut (aboveHeight f M e) Ω‖ := by
          gcongr with e
          exact hn e
      _ ≤ τ * (n * w) := by
          rw [← Finset.mul_sum]
          gcongr
      _ = n * τ * w := by ring

/-- **The ground state of the Hamiltonian with one height for every site.** Let `Ω` be a normalized
ground state with gap `Δ` of `d + Σ_p T_p + R` on `ℓ²(𝔼 → κ)`, where `T_p` acts on the sites in
`S_p` with norm at most `τ`, at most `n` terms act on a site, and `R` commutes with the cutoff. Let
the weights `‖1_{f(k_e) > M_e} Ω‖` of the sites add up to at most `w ≤ 1/2`, with `4 n τ w ≤ Δ`. The
Hamiltonian on the configurations with heights at most `M_e` has a unique ground state `Φ`, of
energy at most `E₀ + 2 n τ w` and with a gap of at least `Δ/2`, and `‖Ω - Φ‖ ≤ 2 w + 4 n τ w / Δ`.
-/
theorem exists_isGapped_boxMatrix_of_tails [DecidableEq 𝔼] {d : (𝔼 → κ) → ℝ}
    {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {R : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hsa : IsSelfAdjoint (∑ p, T p + R)) {S : P → Finset 𝔼}
    (hT : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) {τ : ℝ} (hτ : ∀ p, ‖T p‖ ≤ τ) (hτ0 : 0 ≤ τ)
    {n : ℕ} (hn : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ n) {f : κ → ℕ} {M : 𝔼 → ℕ}
    (hR : ∀ ψ, cut (heightBox f M) (R ψ) = R (cut (heightBox f M) ψ)) {Ω : ConfigL2 𝔼 κ}
    {E₀ Δ : ℝ} (hΔ : 0 < Δ) (h : IsGappedGroundState d (∑ p, T p + R) Ω E₀ Δ) {w : ℝ}
    (hw : ∑ e, ‖cut (aboveHeight f M e) Ω‖ ≤ w) (hw2 : w ≤ 1 / 2) (hwΔ : 4 * (n * τ * w) ≤ Δ)
    (e : I ↪ (𝔼 → κ)) (he : Set.range e = heightBox f M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), E₁ ≤ E₀ + 2 * (n * τ * w) ∧ ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix e d (∑ p, T p + R)) E₁ (Δ / 2) ∧
      groundSpace (boxMatrix e d (∑ p, T p + R)) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl e Φ‖ ≤ 2 * w + 4 * (n * τ * w) / Δ := by
  obtain ⟨hweight, hcross'⟩ := norm_cut_compl_le_of_tails (f := f) (M := M) hT hτ hτ0 hn hw e he
  have hcross : ‖cut (Set.range e) ((∑ p, T p + R) (cut (Set.range e)ᶜ Ω))‖ ≤ n * τ * w := by
    have hRB : cut (heightBox f M) (R (cut (heightBox f M)ᶜ Ω)) = 0 := by
      rw [hR, cut_cut, Set.inter_compl_self]
      have h0 : cut (∅ : Set (𝔼 → κ)) Ω = 0 :=
        lp.ext (funext fun x ↦ cut_apply_of_notMem (Set.notMem_empty x) Ω)
      rw [h0, map_zero]
    rw [_root_.add_apply, map_add]
    rw [← he] at hRB
    rwa [hRB, add_zero]
  exact exists_isGapped_boxMatrix_of_crossing hsa hΔ h hweight hw2 hcross hwΔ

end LocalCutoff

end LGT

end
