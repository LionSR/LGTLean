/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDChargePenalty
import LGTLean.Examples.StrongCouplingAreaLawUntruncated
import LGTLean.States.PEPS.StrongCouplingPEPS

/-!
# A cutoff `log L / log log L` for a gapped ground state of compact QED

Let `Ω` be the ground state of the untruncated Kogut–Susskind Hamiltonian of compact QED among the
states without static charges, and let the energy have **a gap `Δ` above it among these states; the
gap is a hypothesis**. The coupling `g ≠ 0` is arbitrary. Cut the Hamiltonian to the fluxes
`|l_e| ≤ M` on every link. For `0 < δ ≤ 1` let `Y` be a number with

`Y ≥ e`, `Y ≥ 64 n² / g⁸` and `Y ≥ log (2 √(8|E|) (1 + 2|P| / (g² Δ)) / δ)`,

for a lattice with `|E|` links and `|P|` plaquettes, at most `n` of them at a link. If

`M ≥ 4 Y / log Y`,

the truncated Hamiltonian on the states without static charges has a unique ground state `Φ`, with a
gap of at least `Δ / 2`, and `‖Ω - Φ‖ ≤ δ` for a suitable phase of `Φ`
(`LGT.CompactQED.exists_isGapped_neutralMatrix`). On the `L × L` square lattice the error `L^(-k)`
needs `Y` of order `(k + 3) log L` only, so that a cutoff of order `log L / log log L` is enough
(`LGT.CompactQED.exists_isGapped_neutralMatrix_square`). All constants are explicit.

*Proof.* The weight of `Ω` on `|l_e| ≥ 2 Λ₀` is at most `8 exp (-4 Λ₀ arsinh (g² Λ₀ / (4 √(2n))))`
(`LGT.CompactQED.tsum_flux_tail_le`), as the energy of `Ω` is the least one on all fluxes
(`LGT.CompactQED.isLowerBound_of_isGappedGroundStateOn`). The truncated Hamiltonian is compared with
the untruncated one by `LGT.FluxTail.exists_isGapped_boxMatrix`, where the bound `|P| / g²` of the
magnetic energy enters.

The same bound holds for every Hamiltonian with the same magnetic term of which `Ω` is a gapped
ground state on all fluxes, for example the one with the penalty of
`LGT.CompactQED.isGappedGroundState_penalized`; see
`LGT.CompactQED.exists_isGapped_boxMatrix_of_le`.

The order `log L / log log L` of the cutoff is not new. For compact QED on the three-dimensional
periodic lattice, arXiv:2611.14188 obtains it for the approximation of the states of a low-energy
window by their restrictions, without a gap (`setup.tex`, line 84), and bounds the ordered energies
of the truncated Hamiltonian. For a class of models with unbounded local quantum numbers,
arXiv:2110.06942 bounds the tail of an eigenstate that is separated from the rest of the spectrum by
a gap (`main_quantum.tex`, lines 440–456), with a cutoff that is a power of `log (1 / ε)`. That a
truncation which changes the ground state little keeps the gap up to a constant is also known, for
systems in one dimension in arXiv:2203.16012 (`TEXT_prlsuppl.tex`, `thm:robustness` and
`lem:robustness_first_step`, lines 393–445). The statements here combine these facts for compact QED
on any finite lattice. They are not taken from a source: the gap is assumed among the states without
static charges only, and all constants are explicit.

## Main definitions

* `LGT.CompactQED.neutralEmb` — the configurations without static charges with fluxes `|l_e| ≤ M`.

## Main results

* `LGT.CompactQED.le_two_mul_arsinh` — the size of the cutoff.
* `LGT.CompactQED.norm_cut_compl_le_of_le` — the weight outside the cutoff.
* `LGT.CompactQED.exists_isGapped_neutralMatrix` — **the ground state of the truncated theory**.
* `LGT.CompactQED.exists_isGapped_neutralMatrix_square` — the square lattice, with the error
  `L^(-k)`.
-/

open LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open ManyBody Matrix
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-! ### The size of the cutoff -/

/-- `Λ₀ ≥ 2 Y / log Y` solves `2 Λ₀ arsinh (c Λ₀) ≥ Y`, if `Y ≥ e` and `Y ≥ (2 c)^(-4)`. -/
theorem le_two_mul_arsinh {c Y x : ℝ} (hc : 0 < c) (hY : Real.exp 1 ≤ Y)
    (hcY : ((2 * c) ^ 4)⁻¹ ≤ Y) (hx : 2 * Y / Real.log Y ≤ x) :
    Y ≤ 2 * x * Real.arsinh (c * x) := by
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hl : 1 ≤ Real.log Y := by rwa [Real.le_log_iff_exp_le hY0]
  have hl0 : 0 < Real.log Y := by linarith
  have hs0 : 0 < √Y := Real.sqrt_pos.2 hY0
  -- `x ≥ √Y`
  have h1 : Real.log Y ≤ 2 * √Y := by
    have h2 := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hY0.le] at h2
    linarith
  have hxs : √Y ≤ x := by
    refine le_trans ?_ hx
    rw [le_div_iff₀ hl0]
    nlinarith [Real.mul_self_sqrt hY0.le]
  have hx0 : 0 < x := hs0.trans_le hxs
  -- `arsinh (c x) ≥ log Y / 4`
  have h3 : -(Real.log Y / 4) ≤ Real.log (2 * c) := by
    have h4 := Real.log_le_log (by positivity) hcY
    rw [Real.log_inv, Real.log_pow] at h4
    push_cast at h4
    linarith
  have h5 : Real.log Y / 4 ≤ Real.arsinh (c * x) := by
    have h6 : Real.log (2 * c * √Y) ≤ Real.arsinh (c * x) := by
      rw [Real.arsinh]
      refine Real.log_le_log (by positivity) ?_
      have h7 : c * x ≤ √(1 + (c * x) ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hxs hc.le]
    rw [Real.log_mul (by positivity) hs0.ne', Real.log_sqrt hY0.le] at h6
    linarith
  calc Y = 2 * (2 * Y / Real.log Y) * (Real.log Y / 4) := by field_simp; ring
    _ ≤ 2 * x * Real.arsinh (c * x) := by gcongr

section General

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ}

omit [Fintype V] [DecidableEq V] in
/-- **The weight outside the cutoff.** Let `Ω` be a normalized eigenvector whose energy `E₀` is a
lower bound of the energy, on a lattice with at most `n` plaquettes at a link, each passing it at
most once. Let `Y ≥ e` and `Y ≥ 64 n² / g⁸`. For `M ≥ 4 Y / log Y` the weight of `Ω` outside a set
that contains the configurations of its support with `|l_e| ≤ M` for all `e` is at most
`8 |E| exp (-2 Y)`. -/
theorem norm_cut_compl_le_of_le (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ} (hnorm : ‖Ω‖ = 1)
    (heigen : ∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l)
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {Y : ℝ}
    (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y) {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M)
    {B : Set (E → ℤ)} (hB : ∀ l, Ω l ≠ 0 → (∀ e, |l e| ≤ M) → l ∈ B) :
    ‖cut Bᶜ Ω‖ ≤ √(8 * Fintype.card E) * Real.exp (-Y) := by
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hl0 : 0 < Real.log Y :=
    lt_of_lt_of_le one_pos (by rwa [Real.le_log_iff_exp_le hY0])
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : 0 < M := by exact_mod_cast hM0
  set Λ₀ : ℕ := (M + 1) / 2 with hΛ
  have hΛ₀ : 0 < Λ₀ := by omega
  have hΛM : (M : ℝ) ≤ 2 * Λ₀ := by
    have : M ≤ 2 * Λ₀ := by omega
    exact_mod_cast this
  have hg2 : 0 < g ^ 2 := by positivity
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set c : ℝ := g ^ 2 / (4 * √(2 * n)) with hc
  have hc0 : 0 < c := by positivity
  have hcY : ((2 * c) ^ 4)⁻¹ ≤ Y := by
    refine le_of_eq_of_le ?_ hYg
    have h1 : √(2 * n : ℝ) ^ 4 = (2 * n) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hc, mul_pow, div_pow, mul_pow, h1]
    field_simp
    ring
  have hrate : Y ≤ 2 * Λ₀ * Real.arsinh (c * Λ₀) :=
    le_two_mul_arsinh hc0 hY hcY (by
      rw [mul_div_assoc] at hM ⊢
      linarith)
  -- the tail of every link
  have ho : Orthonormal ℂ fun _ : Unit ↦ Ω :=
    ⟨fun _ ↦ hnorm, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hW := isWindow_span (hopData Λ plaq g) ho (ε := fun _ ↦ E₀) (fun _ ↦ heigen)
    (E₀ := E₀) (ω := 0) (fun _ ↦ le_rfl) (fun _ ↦ (add_zero E₀).ge) le_rfl
  have h2 : ‖cut Bᶜ Ω‖ ^ 2 ≤ 8 * Fintype.card E * Real.exp (-(2 * Y)) := by
    have h3 : cut Bᶜ Ω = cut Bᶜ (cut {l : E → ℤ | ∃ e, 2 * (Λ₀ : ℤ) ≤ |l e|} Ω) := by
      refine lp.ext <| funext fun l ↦ ?_
      by_cases hl : l ∈ B
      · rw [cut_apply_of_notMem (by simpa using hl), cut_apply_of_notMem (by simpa using hl)]
      · rw [cut_apply_of_mem hl, cut_apply_of_mem hl]
        by_cases h4 : l ∈ {l : E → ℤ | ∃ e, 2 * (Λ₀ : ℤ) ≤ |l e|}
        · rw [cut_apply_of_mem h4]
        · rw [cut_apply_of_notMem h4]
          by_contra hne
          refine hl (hB l hne fun e ↦ ?_)
          have h5 : |l e| < 2 * (Λ₀ : ℤ) := not_le.1 fun h ↦ h4 ⟨e, h⟩
          omega
    have h4 : ‖cut {l : E → ℤ | ∃ e, 2 * (Λ₀ : ℤ) ≤ |l e|} Ω‖ ^ 2 ≤
        8 * Fintype.card E * Real.exp (-(2 * Y)) := by
      refine (norm_sq_cut_le_sum (S := fun e ↦ {l : E → ℤ | 2 * (Λ₀ : ℤ) ≤ |l e|})
        (fun l hl ↦ hl) Ω).trans ?_
      refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ ↦ ?_).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul, mul_comm (8 : ℝ), mul_assoc])
      rw [norm_cut_sq]
      refine (tsum_flux_tail_le hg hE hW e (fun p ↦ hflow p e) hn0 (hn e) hΛ₀ (by positivity)
        (Submodule.subset_span ⟨(), rfl⟩)).trans ?_
      rw [hnorm, one_pow, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      have h5 : g ^ 2 * Λ₀ / (4 * √(2 * n)) = c * Λ₀ := by rw [hc]; ring
      rw [h5]
      linarith
    rw [h3]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_cut_apply_le _ _) 2).trans h4
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  refine h2.trans_eq ?_
  push_cast
  congr 2
  ring

omit [Fintype V] [DecidableEq V] in
theorem norm_hoppingPart_hopData_le :
    ‖hoppingPart (hopData Λ plaq g)‖ ≤ Fintype.card P / g ^ 2 := by
  refine (norm_hoppingPart_le _).trans_eq ?_
  simp only [hopData, abs_of_nonneg (show 0 ≤ (g ^ 2)⁻¹ / 2 by positivity), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype V] [DecidableEq V] in
/-- **The ground state of the truncated Hamiltonian**, for a Hamiltonian on all fluxes with the
magnetic term of compact QED and any diagonal term, such as compact QED with a penalty for static
charges. Let `Ω` be a normalized ground state with gap `Δ`; it is an eigenvector of compact QED and
its energy `E₀` there is the least one. Let `0 < δ ≤ 1` and `M ≥ 4 Y / log Y`, `Y` as in the module
docstring. The matrix of the Hamiltonian on a finite set of configurations that contains those of
the support of `Ω` with `|l_e| ≤ M` for all `e` has a unique ground state `Φ`, with a gap of at
least `Δ / 2`, and `‖Ω - Φ‖ ≤ δ`. -/
theorem exists_isGapped_boxMatrix_of_le (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    {𝓗 : HopData (E → ℤ) P} (hT : hoppingPart 𝓗 = hoppingPart (hopData Λ plaq g))
    (h : 𝓗.IsGappedGroundState Ω E₀ Δ) (heigen : ∀ l, (hopData Λ plaq g).act Ω l = E₀ * Ω l)
    (hE : (hopData Λ plaq g).IsLowerBound E₀) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn0 : 0 < n) (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) {I : Type*} [Fintype I] [DecidableEq I]
    (e : I ↪ (E → ℤ)) (he : ∀ l, Ω l ≠ 0 → (∀ e, |l e| ≤ M) → l ∈ Set.range e) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), E₁ ≤ E₀ + Δ * δ / 2 ∧ ‖Φ‖ = 1 ∧
      IsGapped (boxMatrix e 𝓗.diag (hoppingPart 𝓗)) E₁ (Δ / 2) ∧
      groundSpace (boxMatrix e 𝓗.diag (hoppingPart 𝓗)) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl e Φ‖ ≤ δ := by
  have hg2 : 0 < g ^ 2 := by positivity
  set τ : ℝ := Fintype.card P / g ^ 2 with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set η : ℝ := √(8 * Fintype.card E) * Real.exp (-Y) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηδ : 2 * η * (1 + 2 * τ / Δ) ≤ δ := by
    have h1 := (Real.le_exp_log _).trans (Real.exp_le_exp.2 hYδ)
    rw [div_le_iff₀ hδ] at h1
    have h2 : 2 * τ / Δ = 2 * Fintype.card P / (g ^ 2 * Δ) := by rw [hτ]; field_simp
    calc 2 * η * (1 + 2 * τ / Δ) = 2 * √(8 * Fintype.card E) *
          (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) * Real.exp (-Y) := by rw [h2, hη]; ring
      _ ≤ Real.exp Y * δ * Real.exp (-Y) := by gcongr
      _ = δ := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hr : 2 * (2 * τ * η) ≤ Δ * δ := by
    have h1 : Δ * (2 * η * (2 * τ / Δ)) = 2 * (2 * τ * η) := by field_simp
    rw [← h1]
    refine mul_le_mul_of_nonneg_left ?_ hΔ.le
    linarith
  have hη2 : η ≤ 1 / 2 := by
    have : 0 ≤ 2 * η * (2 * τ / Δ) := by positivity
    linarith
  have hτ' : ‖hoppingPart 𝓗‖ ≤ τ := by
    rw [hT]
    exact norm_hoppingPart_hopData_le
  have hsmall : 4 * τ * η ≤ Δ := by
    have : Δ * δ ≤ Δ := mul_le_of_le_one_right hΔ.le hδ1
    linarith
  have hcut : ‖cut (Set.range e)ᶜ Ω‖ ≤ η :=
    norm_cut_compl_le_of_le hg h.norm_eq_one heigen hE hflow hn0 hn hY hYg hM he
  obtain ⟨E₁, Φ, hE₁, hΦ, hgap, hspan, hd⟩ := exists_isGapped_boxMatrix (e := e)
    (isSelfAdjoint_hoppingPart 𝓗) hτ' hΔ h.isGappedGroundState hcut hη2 hsmall
  exact ⟨E₁, Φ, by linarith, hΦ, hgap, hspan, hd.trans hηδ⟩

/-! ### The states without static charges -/

variable (Λ) in
/-- **The configurations without static charges with fluxes `|l_e| ≤ M`**, among all
configurations. -/
def neutralEmb (M : ℕ) : {y : E → (Finset.Icc (-(M : ℤ)) M : Finset ℤ) //
    Λ.divergence (fun e ↦ (y e : ℤ)) = 0} ↪ (E → ℤ) :=
  ⟨fun y e ↦ y.val e, fun _ _ h ↦ Subtype.ext (funext fun e ↦ Subtype.ext (congrFun h e))⟩

omit [Fintype V] [DecidableEq E] in
theorem mem_range_neutralEmb {M : ℕ} {l : E → ℤ} :
    l ∈ Set.range (neutralEmb Λ M) ↔ l ∈ fluxSector Λ 0 ∧ ∀ e, |l e| ≤ M := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.property, fun e ↦ abs_le.2 (Finset.mem_Icc.1 (y.val e).property)⟩
  · rintro ⟨h0, hl⟩
    exact ⟨⟨fun e ↦ ⟨l e, Finset.mem_Icc.2 (abs_le.1 (hl e))⟩, h0⟩, rfl⟩

variable (Λ plaq g) in
/-- **The Hamiltonian of compact QED cut to the fluxes `|l_e| ≤ M`, on the states without static
charges.** -/
def neutralMatrix (M : ℕ) :=
  boxMatrix (neutralEmb Λ M) (hopData Λ plaq g).diag (hoppingPart (hopData Λ plaq g))

/-- **A cutoff for a gapped ground state of compact QED.** Let `Ω` be a normalized ground state of
the untruncated Hamiltonian among the states without static charges, with a gap `Δ > 0` among these
states, on any finite lattice with at most `n` plaquettes at a link, each passing it at most once,
and at any coupling `g ≠ 0`. Let `0 < δ ≤ 1`, let `Y` be at least `e`, `64 n² / g⁸` and
`log (2 √(8|E|) (1 + 2|P| / (g² Δ)) / δ)`, and let `M ≥ 4 Y / log Y`. Then the Hamiltonian cut to
the fluxes `|l_e| ≤ M`, on the states without static charges, has a unique ground state `Φ`, its gap
is at least `Δ / 2`, and `‖Ω - Φ‖ ≤ δ`. -/
theorem exists_isGapped_neutralMatrix (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n)
    {δ Y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hY : Real.exp 1 ≤ Y) (hYg : 64 * n ^ 2 / g ^ 8 ≤ Y)
    (hYδ : Real.log (2 * √(8 * Fintype.card E) * (1 + 2 * Fintype.card P / (g ^ 2 * Δ)) / δ) ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ _), E₁ ≤ E₀ + Δ * δ / 2 ∧ ‖Φ‖ = 1 ∧
      IsGapped (neutralMatrix Λ plaq g M) E₁ (Δ / 2) ∧
      groundSpace (neutralMatrix Λ plaq g M) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (neutralEmb Λ M) Φ‖ ≤ δ := by
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ h
  have hpen := h.penalize (W := Δ) (fun p l ↦ by
    simp only [fluxSector, Set.mem_ofPred_eq, divergence_perm]) hE le_rfl
  have hbox : boxMatrix (neutralEmb Λ M) ((hopData Λ plaq g).penalize (fluxSector Λ 0) Δ).diag
      (hoppingPart ((hopData Λ plaq g).penalize (fluxSector Λ 0) Δ)) =
        neutralMatrix Λ plaq g M := by
    rw [neutralMatrix, HopData.hoppingPart_penalize, boxMatrix, boxMatrix]
    congr 2
    funext i
    rw [HopData.penalize_diag_of_mem _ _ (mem_range_neutralEmb.1 ⟨i, rfl⟩).1]
  have key := exists_isGapped_boxMatrix_of_le hg hΔ (HopData.hoppingPart_penalize _ _ _) hpen
    h.eigen hE hflow hn0 hn hδ hδ1 hY hYg hYδ hM (neutralEmb Λ M) fun l hl hlM ↦
      mem_range_neutralEmb.2 ⟨by_contra fun h0 ↦ hl (h.eq_zero l h0), hlM⟩
  rwa [hbox] at key

end General

/-! ### The square lattice -/

/-- A plaquette of the square lattice passes a link at most once. -/
theorem abs_flow_plaquette_le {L : ℕ} (p : Corner L) (e : Link L) : |(plaquette p).flow e| ≤ 1 := by
  have h1 : p.right ≠ p.val := fun h ↦ by
    simpa [Corner.right, Fin.ext_iff] using congrArg Prod.fst h
  have h2 : p.up ≠ p.val := fun h ↦ by
    simpa [Corner.up, Fin.ext_iff] using congrArg Prod.snd h
  obtain ⟨v, b⟩ := e
  simp only [plaquette, Lattice.Path.flow, Lattice.Path.flow_cast, Pi.add_apply,
    Pi.single_apply, Prod.mk.injEq]
  fin_cases b
  · by_cases hv : v = p.val
    · subst hv
      simp [h2.symm]
    · by_cases hu : v = p.up <;> simp [hv, hu, h2]
  · by_cases hv : v = p.val
    · subst hv
      simp [h1.symm]
    · by_cases hu : v = p.right <;> simp [hv, hu, h1]

/-- **A cutoff of order `log L / log log L` on the `L × L` square lattice.** For every coupling
`g ≠ 0`, every `Δ > 0` and every power `k` let

`Y ≥ e`, `Y ≥ 256 / g⁸`, `Y ≥ log (8 (1 + 2 / (g² Δ))) + (k + 3) log L`.

If `Ω` is a normalized ground state of compact QED among the states without static charges on the
`L × L` lattice, `L ≥ 1`, with a gap `Δ` among these states, then for every `M ≥ 4 Y / log Y` the
Hamiltonian cut to `|l_e| ≤ M` on these states has a unique ground state `Φ`, its gap is at least
`Δ / 2`, and `‖Ω - Φ‖ ≤ L^(-k)`. -/
theorem exists_isGapped_neutralMatrix_square {g : ℝ} (hg : g ≠ 0) {L : ℕ} (hL : 0 < L)
    {Ω : ℓ²(Link L → ℤ, ℂ)} {E₀ Δ : ℝ} (hΔ : 0 < Δ)
    (h : (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
      (fluxSector (squareLinks L) 0) Ω E₀ Δ) (k : ℕ) {Y : ℝ} (hY : Real.exp 1 ≤ Y)
    (hYg : 256 / g ^ 8 ≤ Y)
    (hYL : Real.log (8 * (1 + 2 / (g ^ 2 * Δ))) + (k + 3) * Real.log L ≤ Y)
    {M : ℕ} (hM : 4 * Y / Real.log Y ≤ M) :
    ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ _), E₁ ≤ E₀ + Δ / (2 * L ^ k) ∧ ‖Φ‖ = 1 ∧
      IsGapped (neutralMatrix (squareLinks L) (plaquettes L) g M) E₁ (Δ / 2) ∧
      groundSpace (neutralMatrix (squareLinks L) (plaquettes L) g M) E₁ = Submodule.span ℂ {Φ} ∧
      ‖Ω - boxIncl (neutralEmb (squareLinks L) M) Φ‖ ≤ ((L : ℝ) ^ k)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hg2 : 0 < g ^ 2 := by positivity
  have hcE : (Fintype.card (Link L) : ℝ) = 2 * L ^ 2 := by
    simp [Fintype.card_prod]
    ring
  have hcP : (Fintype.card (Corner L) : ℝ) ≤ L ^ 2 := by
    have := Fintype.card_subtype_le fun v : SquareLatticeVertex L L ↦
      (v.1 : ℕ) + 1 < L ∧ (v.2 : ℕ) + 1 < L
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at this
    exact_mod_cast this
  have hlog : Real.log (2 * √(8 * Fintype.card (Link L)) *
      (1 + 2 * Fintype.card (Corner L) / (g ^ 2 * Δ)) / ((L : ℝ) ^ k)⁻¹) ≤ Y := by
    refine le_trans ?_ hYL
    have h2 : √(8 * Fintype.card (Link L) : ℝ) = 4 * L := by
      rw [hcE, show (8 : ℝ) * (2 * L ^ 2) = (4 * L) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : 1 + 2 * (Fintype.card (Corner L) : ℝ) / (g ^ 2 * Δ) ≤
        (1 + 2 / (g ^ 2 * Δ)) * L ^ 2 := by
      have h4 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
      have h5 : 2 * (Fintype.card (Corner L) : ℝ) / (g ^ 2 * Δ) ≤ 2 * L ^ 2 / (g ^ 2 * Δ) := by
        gcongr
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith
    have h6 : Real.log (8 * (1 + 2 / (g ^ 2 * Δ))) + (k + 3) * Real.log L =
        Real.log (8 * (1 + 2 / (g ^ 2 * Δ)) * (L : ℝ) ^ (k + 3)) := by
      rw [Real.log_mul (y := (L : ℝ) ^ (k + 3)) (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    rw [h6, h2, div_inv_eq_mul]
    refine Real.log_le_log (by positivity) ?_
    calc 2 * (4 * (L : ℝ)) * (1 + 2 * Fintype.card (Corner L) / (g ^ 2 * Δ)) * L ^ k
        ≤ 2 * (4 * (L : ℝ)) * ((1 + 2 / (g ^ 2 * Δ)) * L ^ 2) * L ^ k := by gcongr
      _ = 8 * (1 + 2 / (g ^ 2 * Δ)) * (L : ℝ) ^ (k + 3) := by ring
  have hflow : ∀ (p : Corner L) (e : Link L), |(plaquettes L p).2.flow e| ≤ 1 :=
    abs_flow_plaquette_le
  have hn : ∀ e : Link L,
      (Finset.univ.filter fun p : Corner L ↦ (plaquettes L p).2.flow e ≠ 0).card ≤ 2 := fun e ↦ by
    refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_filter_mem_links_plaquette_le e)
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, by_contra fun hne ↦ hp.2 ((plaquette p).flow_eq_zero_of_notMem_links hne)⟩
  have hδ : ((L : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hYg' : 64 * ((2 : ℕ) : ℝ) ^ 2 / g ^ 8 ≤ Y := by
    rw [show 64 * ((2 : ℕ) : ℝ) ^ 2 = 256 by norm_num]
    exact hYg
  obtain ⟨E₁, Φ, h1, h2, h3, h4, h5⟩ := exists_isGapped_neutralMatrix hg hΔ h hflow two_pos hn
    (δ := ((L : ℝ) ^ k)⁻¹) (by positivity) hδ hY hYg' hlog hM
  refine ⟨E₁, Φ, h1.trans_eq ?_, h2, h3, h4, h5⟩
  field_simp

end CompactQED

end LGT

end
