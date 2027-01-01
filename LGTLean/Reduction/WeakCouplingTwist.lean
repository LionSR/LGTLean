/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundStateClustering
import LGTLean.Net.LocalPerturbation
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.OperatorNorm

/-!
# A twist along a few terms, and the observables that it changes by a phase

Let `H = Σ_x ε_x + Σ_e h_e` be a weak perturbation of a product vacuum on finitely many sites, and
let `W` be a unitary matrix that commutes with every `h_e` for `e` not in a set `γ` of terms, and
with the energies `ε_x`. Then `W H W†` is `H` with the terms `h_e`, `e ∈ γ`, replaced by
`W h_e W†`. Let `A` satisfy `W† A W = ω A`, and let it commute with all terms at a distance less
than `r` from those of `γ`. Then in the ground state `Ω` of `H`

`|1 - ω| |⟨Ω, A Ω⟩| ≤ 2 |γ| (4 ‖A‖ e^{-δ r/(4 w)} + C₀ r/(2 w) e^{-r/2})`

(`LGT.ProductVacuum.norm_one_sub_mul_norm_expectation_le_of_twist`), with constants that do not
depend on the number of the sites. `A` need not be local. It follows from a statement for any change
of the terms of `γ` (`LGT.ProductVacuum.norm_expectation_sub_le_of_change`).

*Proof.* Twist the terms of `γ` one after the other. Every Hamiltonian on the way is a weak
perturbation of the product vacuum, so the gap is at least `δ`, and every step is a small local
change far from `A` (`ManyBody.norm_expectation_sub_le_of_chain`). At the end the expectation value
of `A` is that of `W† A W`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {P ι : Type*} [Fintype P] [DecidableEq P] [Fintype ι] {X : P → Type*}
  [∀ x, Fintype (X x)] [∀ x, DecidableEq (X x)]

/-- The Hamiltonian `Σ_x ε_x + Σ_e h_e`. -/
def twistHamiltonian (ε : ∀ x, X x → ℝ) (h : ι → Matrix (Config X) (Config X) ℂ) :
    Matrix (Config X) (Config X) ℂ :=
  diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ e, h e

variable {o : ∀ x, X x} {ε : ∀ x, X x → ℝ} {S : ι → Finset P} {Δ v : ℝ} {k d : ℕ}

omit [DecidableEq P] [∀ x, Fintype (X x)] in
private theorem isHermitian_energy :
    (diagonal (fun x : Config X ↦ (energy ε x : ℂ))).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

omit [DecidableEq P] [∀ x, Fintype (X x)] in
theorem isHermitian_twistHamiltonian {h : ι → Matrix (Config X) (Config X) ℂ}
    (hh : ∀ e, (h e).IsHermitian) : (twistHamiltonian ε h).IsHermitian :=
  isHermitian_energy.add (isSelfAdjoint_sum _ fun e _ ↦ hh e)

/-- **The gap at weak coupling**, in the form of a unique ground vector. -/
theorem exists_ground_twistHamiltonian (hw : IsWeakCoupling o ε S Δ (√2 ^ k * v) k d)
    {h : ι → Matrix (Config X) (Config X) ℂ} (hhS : ∀ e, h e ∈ supportedOperators X (S e))
    (hh : ∀ e, (h e).IsHermitian) (hv : ∀ e, ‖h e‖ ≤ v) :
    ∃ (E : ℝ) (Ω : EuclideanSpace ℂ (Config X)), ‖Ω‖ = 1 ∧
      IsGapped (twistHamiltonian ε h) E (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ∧
      groundSpace (twistHamiltonian ε h) E = Submodule.span ℂ {Ω} := by
  let Φ : Interaction X S := ⟨h, hhS⟩
  have hΦ : IsWeakPerturbationL2 o ε Φ Δ v k d := ⟨hw, hv⟩
  obtain ⟨E₀, ψ, hD⟩ := hΦ.exists_isDressedVacuum (q := fun _ ↦ (0 : ℤ)) (fun _ _ _ ↦ by simp)
    fun _ _ _ _ ↦ rfl
  have hH : (diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian).IsHermitian :=
    isHermitian_twistHamiltonian (ε := ε) hh
  obtain ⟨h1, h2⟩ := hD.isGapped hH
  have hψ : WithLp.toLp 2 ψ ≠ 0 := fun h0 ↦ hD.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  refine ⟨E₀.re, (‖WithLp.toLp 2 ψ‖ : ℂ)⁻¹ • WithLp.toLp 2 ψ, norm_smul_inv_norm hψ, h1, ?_⟩
  refine h2.trans ?_
  rw [Submodule.span_singleton_smul_eq]
  exact isUnit_iff_ne_zero.2 (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hψ))

omit [DecidableEq P] [∀ x, Fintype (X x)] in
/-- The energies are a sum of operators on the sites. -/
private theorem diagonal_energy_eq_sum :
    diagonal (fun x : Config X ↦ (energy ε x : ℂ)) =
      ∑ p, diagonal fun x : Config X ↦ (ε p (x p) : ℂ) := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst h; simp [energy]
  · simp [h]

private theorem diagonal_site_mem (p : P) :
    (diagonal fun x : Config X ↦ (ε p (x p) : ℂ)) ∈ supportedOperators X {p} := by
  refine mem_supportedOperators_iff.2 ⟨fun σ τ ⟨v, _, h⟩ ↦
    diagonal_apply_ne _ fun h1 ↦ h (h1 ▸ rfl), fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  have h5 := h1 p (Finset.mem_singleton_self p)
  have h6 := h2 p (Finset.mem_singleton_self p)
  by_cases h : σ = τ
  · have h' : σ' = τ' := funext fun v ↦ by
      by_cases hv : v ∈ ({p} : Finset P)
      · rw [← h1 v hv, ← h2 v hv, h]
      · exact h4 v hv
    subst h h'
    rw [diagonal_apply_eq, diagonal_apply_eq, h5]
  · have h' : σ' ≠ τ' := fun h' ↦ h (funext fun v ↦ by
      by_cases hv : v ∈ ({p} : Finset P)
      · rw [h1 v hv, h2 v hv, h']
      · exact h3 v hv)
    rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h']

private theorem ground_energy_le {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    {E E' δ : ℝ} (hδ : 0 < δ) (h : IsGapped H E δ) (h' : IsGapped H E' δ) : E ≤ E' := by
  have h1 : Module.End.HasEigenvalue (toEuclideanLin H) (E' : ℂ) :=
    Module.End.hasEigenvalue_iff.2 h'.1
  rcases h.2 _ h1 with h2 | h2
  · exact (Complex.ofReal_inj.1 h2).ge
  · have h3 : E + δ ≤ E' := by exact_mod_cast h2
    linarith

/-- The expectation value in the ground state does not depend on the choice of the unit vector. -/
private theorem expectation_eq_of_ground {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    {E E' δ : ℝ} (hδ : 0 < δ) (h : IsGapped H E δ) (h' : IsGapped H E' δ)
    {Ω Ω' : EuclideanSpace ℂ n} (hl : groundSpace H E = Submodule.span ℂ {Ω})
    (hl' : groundSpace H E' = Submodule.span ℂ {Ω'}) (hΩ : ‖Ω‖ = 1) (hΩ' : ‖Ω'‖ = 1)
    (A : Matrix n n ℂ) :
    ⟪Ω', toEuclideanLin A Ω'⟫_ℂ = ⟪Ω, toEuclideanLin A Ω⟫_ℂ := by
  obtain rfl : E = E' := le_antisymm (ground_energy_le hδ h h') (ground_energy_le hδ h' h)
  have h1 : Ω' ∈ Submodule.span ℂ {Ω} := by
    rw [← hl, hl']; exact Submodule.mem_span_singleton_self Ω'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  have hc : ‖c‖ = 1 := by rwa [norm_smul, hΩ, mul_one] at hΩ'
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hc]
  simp

/-- The ground state of a Hamiltonian conjugated with a unitary. -/
theorem ground_conj {n : Type*} [Fintype n] [DecidableEq n] {H W A : Matrix n n ℂ}
    (hW : W ∈ unitaryGroup n ℂ) {E δ : ℝ} (hgap : IsGapped H E δ) {Ω : EuclideanSpace ℂ n}
    (hline : groundSpace H E = Submodule.span ℂ {Ω}) (hΩ : ‖Ω‖ = 1) {ω : ℂ}
    (hA : Wᴴ * A * W = ω • A) :
    IsGapped (W * H * Wᴴ) E δ ∧
      groundSpace (W * H * Wᴴ) E = Submodule.span ℂ {toEuclideanLin W Ω} ∧
      ‖toEuclideanLin W Ω‖ = 1 ∧
      ⟪toEuclideanLin W Ω, toEuclideanLin A (toEuclideanLin W Ω)⟫_ℂ =
        ω * ⟪Ω, toEuclideanLin A Ω⟫_ℂ := by
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.1 hW
  have hWW' : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have hmul (M N : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
      toEuclideanLin M (toEuclideanLin N ψ) = toEuclideanLin (M * N) ψ := by
    rw [toLpLin_mul_same]; rfl
  let F : EuclideanSpace ℂ n ≃ₗ[ℂ] EuclideanSpace ℂ n :=
    { toEuclideanLin W with
      invFun := toEuclideanLin Wᴴ
      left_inv := fun ψ ↦ (hmul _ _ _).trans (by rw [hWW, toLpLin_one]; rfl)
      right_inv := fun ψ ↦ (hmul _ _ _).trans (by rw [hWW', toLpLin_one]; rfl) }
  have hF (ψ) : F ψ = toEuclideanLin W ψ := rfl
  have hint (ψ) : toEuclideanLin (W * H * Wᴴ) (F ψ) = F (toEuclideanLin H ψ) := by
    rw [hF, hF, hmul, hmul, Matrix.mul_assoc, hWW, Matrix.mul_one]
  have hadj (φ ψ) : ⟪toEuclideanLin W φ, ψ⟫_ℂ = ⟪φ, toEuclideanLin Wᴴ ψ⟫_ℂ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine ⟨(isGapped_iff_of_intertwine F hint).2 hgap, ?_, ?_, ?_⟩
  · rw [groundSpace_eq_map_of_intertwine F hint, hline, Submodule.map_span, Set.image_singleton]
  · rw [@norm_eq_sqrt_re_inner ℂ, hadj, hmul, hWW, toLpLin_one, LinearMap.id_apply,
      ← @norm_eq_sqrt_re_inner ℂ, hΩ]
  · rw [hadj, hmul, hmul, hA, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- **A distant change of the terms changes the ground state little.** Let
`H = Σ_x ε_x + Σ_e h_e` be a weak perturbation of a product vacuum, with the gap
`δ = Δ - 2 e 2^{k/2} v d` on all states, terms of norm at most `v` on at most `k` sites and at most
`d` at a site, `k, d ≥ 1`, `v > 0`, `2 v ≤ δ/4`. Let `h'` be terms with the same properties and
`h'_e = h_e` for `e ∉ γ`. For every `e ∈ γ` let `d_e` be a function of the sites that vanishes on
`S e` and changes by at most one within the support of a term, and let there be a set `N` of terms,
each with a site with `d_e ≥ r`, such that the evolution of `A` under the energies commutes with
`h_{e'}` and `h'_{e'}` for all `e' ∉ N`. Then, with `u = k d v` and `w = 2 e u`, the expectation
values of `A` in the two ground states differ by at most
`2 |γ| (4 ‖A‖ e^{-δ r/(4 w)} + 4 ‖A‖ v (|N| v/u) r/(2 w) e^{-r/2})`. -/
theorem norm_expectation_sub_le_of_change
    (hw : IsWeakCoupling o ε S Δ (√2 ^ k * v) k d) (hd : 1 ≤ d) (hv0 : 0 < v)
    {h h' : ι → Matrix (Config X) (Config X) ℂ} (hhS : ∀ e, h e ∈ supportedOperators X (S e))
    (hh : ∀ e, (h e).IsHermitian) (hv : ∀ e, ‖h e‖ ≤ v)
    (hhS' : ∀ e, h' e ∈ supportedOperators X (S e))
    (hh' : ∀ e, (h' e).IsHermitian) (hv' : ∀ e, ‖h' e‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ = Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) (hvδ : 2 * v ≤ δ / 4) {γ : Finset ι}
    (hγ : ∀ e ∉ γ, h' e = h e) {A : Matrix (Config X) (Config X) ℂ}
    {N : Finset ι} {dist : ι → P → ℕ} {r : ℕ}
    (hdist : ∀ e ∈ γ, ∀ e', ∀ x ∈ S e', ∀ y ∈ S e', dist e x ≤ dist e y + 1)
    (hdist0 : ∀ e ∈ γ, ∀ x ∈ S e, dist e x = 0) (hN : ∀ e ∈ γ, ∀ e' ∈ N, ∃ x ∈ S e', r ≤ dist e x)
    (hNγ : ∀ e ∈ γ, e ∉ N)
    (hAh : ∀ e ∉ N, ∀ t, Commute (h e)
      (heisenbergEvolution (diagonal (fun x ↦ (energy ε x : ℂ))) t A))
    (hAh' : ∀ e ∉ N, ∀ t, Commute (h' e)
      (heisenbergEvolution (diagonal (fun x ↦ (energy ε x : ℂ))) t A))
    {E E₁ : ℝ} {Ω Ω₁ : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1) (hΩ₁ : ‖Ω₁‖ = 1)
    (hline : groundSpace (twistHamiltonian ε h) E = Submodule.span ℂ {Ω})
    (hgap : IsGapped (twistHamiltonian ε h) E δ)
    (hline₁ : groundSpace (twistHamiltonian ε h') E₁ = Submodule.span ℂ {Ω₁})
    (hgap₁ : IsGapped (twistHamiltonian ε h') E₁ δ) :
    ‖⟪Ω₁, toEuclideanLin A Ω₁⟫_ℂ - ⟪Ω, toEuclideanLin A Ω⟫_ℂ‖ ≤
      2 * γ.card * (4 * ‖A‖ * Real.exp (-(δ * r) / (4 * (2 * Real.exp 1 * (k * d * v)))) +
        (2 * ‖A‖ * (2 * v) * (N.card * v / (k * d * v))) *
          (r / (2 * (2 * Real.exp 1 * (k * d * v)))) * Real.exp (-r / 2)) := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hw.one_le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu0 : 0 < k * d * v := by positivity
  -- the chain
  obtain ⟨l, hl, hlγ⟩ : ∃ l : List ι, l.Nodup ∧ l.toFinset = γ :=
    ⟨γ.toList, γ.nodup_toList, γ.toList_toFinset⟩
  have hlen : l.length = γ.card := by rw [← hlγ, List.toFinset_card_of_nodup hl]
  set f : ℕ → ι → Matrix (Config X) (Config X) ℂ := fun j e ↦ if e ∈ l.take j then h' e else h e
    with hf
  have hfS (j e) : f j e ∈ supportedOperators X (S e) := by
    simp only [hf]; split_ifs; exacts [hhS' e, hhS e]
  have hfh (j e) : (f j e).IsHermitian := by simp only [hf]; split_ifs; exacts [hh' e, hh e]
  have hfv (j e) : ‖f j e‖ ≤ v := by simp only [hf]; split_ifs; exacts [hv' e, hv e]
  have hfA (j) (e) (he : e ∉ N) (t : ℝ) : Commute (f j e)
      (heisenbergEvolution (diagonal (fun x ↦ (energy ε x : ℂ))) t A) := by
    simp only [hf]; split_ifs; exacts [hAh' e he t, hAh e he t]
  choose E' Ω' hΩ' hgap' hline' using fun j ↦ exists_ground_twistHamiltonian hw (hfS j) (hfh j)
    (hfv j)
  rw [← hδ] at hgap'
  have hstep (j) (hj : j < l.length) : twistHamiltonian ε (f (j + 1)) - twistHamiltonian ε (f j) =
      h' l[j] - h l[j] := by
    have h1 (e) : f (j + 1) e - f j e = if e = l[j] then h' l[j] - h l[j] else 0 := by
      have h2 : l.take (j + 1) = l.take j ++ [l[j]] := (List.take_concat_get' l j hj).symm
      have h3 : l[j] ∉ l.take j := fun h3 ↦ by
        have h4 := List.nodup_iff_injective_get.1 hl
        obtain ⟨i, hi, h5⟩ := List.mem_take_iff_getElem.1 h3
        have h6 := (List.Nodup.getElem_inj_iff hl).1 h5
        omega
      simp only [hf, h2, List.mem_append, List.mem_singleton]
      by_cases he : e = l[j]
      · subst he; simp [h3]
      · simp [he]
    rw [twistHamiltonian, twistHamiltonian, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnear (j j' : _) : ∑ e ∈ ManyBody.near S j', ‖f j e‖ ≤ k * d * v := by
    refine (sum_near_le_sum_sites (fun e ↦ norm_nonneg _) j').trans ?_
    have h1 (z : P) : ∑ e with z ∈ S e, ‖f j e‖ ≤ d * v := by
      refine (Finset.sum_le_card_nsmul _ _ v fun e _ ↦ hfv j e).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw.card_terms_le z) hv0.le
    refine (Finset.sum_le_card_nsmul _ _ _ fun z _ ↦ h1 z).trans ?_
    rw [nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw.card_support_le j') (by positivity)
  have hchain := norm_expectation_sub_le_of_chain (M := l.length)
    (H := fun j ↦ twistHamiltonian ε (f j)) (E := E') (Ω := Ω') (Δ := δ) hδ0
    (fun j _ ↦ isHermitian_twistHamiltonian (hfh j)) (fun j _ ↦ hgap' j) (fun j _ ↦ hline' j)
    (fun j _ ↦ hΩ' j) (fun j hj ↦ by
      rw [hstep j hj]
      refine (norm_sub_le _ _).trans ?_
      linarith [hv' l[j], hv l[j]]) A (C₀ := 2 * ‖A‖ * (2 * v) * (N.card * v / (k * d * v)))
    (w := 2 * Real.exp 1 * (k * d * v)) (r := r) (by positivity) (by positivity) (by positivity)
    fun j hj t ↦ by
      have hmem : l[j] ∈ γ := by rw [← hlγ]; exact List.mem_toFinset.2 (List.getElem_mem hj)
      rw [hstep j hj]
      set B := h' l[j] - h l[j] with hB
      have hBv : ‖B‖ ≤ 2 * v := (norm_sub_le _ _).trans (by linarith [hv' l[j], hv l[j]])
      have hNl := hNγ _ hmem
      have h1 := norm_lie_flow_le_of_commute (𝔄 := matrixNet X)
        (D := fun p ↦ diagonal fun x : Config X ↦ (ε p (x p) : ℂ)) (h := f j) (S := S)
        (v := k * d * v) (d := dist l[j]) (Y := S l[j]) (r := r) (N := N) (m := N.card * v)
        (B := B) (X := A)
        (fun p ↦ mem_matrixNet_region.2 (diagonal_site_mem p))
        (fun p ↦ (isHermitian_diagonal_of_self_adjoint _
          (funext fun _ ↦ Complex.conj_ofReal _)).isSelfAdjoint)
        (fun e ↦ mem_matrixNet_region.2 (hfS j e)) (fun e ↦ (hfh j e).isSelfAdjoint) hu0
        (hnear j) (hdist _ hmem) (hdist0 _ hmem) (hN _ hmem)
        ((Finset.sum_le_card_nsmul _ _ v fun e _ ↦ hfv j e).trans_eq (nsmul_eq_mul _ _))
        (mem_matrixNet_region.2 (sub_mem (hhS' _) (hhS _))) (fun s ↦ by
          rw [← diagonal_energy_eq_sum]
          exact ((hAh' _ hNl s).sub_left (hAh _ hNl s)).symm) (fun e he s ↦ by
          rw [← diagonal_energy_eq_sum]
          exact hfA j e he s) t
      rw [← diagonal_energy_eq_sum, Ring.lie_def, norm_sub_rev] at h1
      refine h1.trans ?_
      have h2 : (0 : ℝ) ≤ N.card * v / (k * d * v) := by positivity
      set x := Real.exp (2 * Real.exp 1 * (k * d * v) * |t|) with hx
      have h3 : 0 ≤ x - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
      have h4 : x - 1 ≤ x := by linarith
      calc _ ≤ 2 * ‖A‖ * (2 * v) * (N.card * v / (k * d * v)) * Real.exp (-r) * x := by
            refine mul_le_mul ?_ h4 h3 (by positivity)
            gcongr
        _ = _ := by ring
  -- the first Hamiltonian
  have h0 : f 0 = h := by funext e; simp [hf]
  have hE0 : ⟪Ω' 0, toEuclideanLin A (Ω' 0)⟫_ℂ = ⟪Ω, toEuclideanLin A Ω⟫_ℂ := by
    have h1 := hgap' 0
    have h2 := hline' 0
    rw [h0] at h1 h2
    exact expectation_eq_of_ground hδ0 hgap h1 hline h2 hΩ (hΩ' 0) A
  -- the last Hamiltonian
  have hlast : f l.length = h' := by
    funext e
    simp only [hf, List.take_length]
    split_ifs with he
    · rfl
    · exact (hγ e fun h2 ↦ he (List.mem_toFinset.1 (hlγ ▸ h2))).symm
  have hEM : ⟪Ω' l.length, toEuclideanLin A (Ω' l.length)⟫_ℂ = ⟪Ω₁, toEuclideanLin A Ω₁⟫_ℂ := by
    have h1 := hgap' l.length
    have h2 := hline' l.length
    rw [hlast] at h1 h2
    exact expectation_eq_of_ground hδ0 hgap₁ h1 hline₁ h2 hΩ₁ (hΩ' l.length) A
  rwa [hE0, hEM, hlen] at hchain

/-- **An observable that a distant twist changes by a phase has a small expectation value.** Let
`H = Σ_x ε_x + Σ_e h_e` be a weak perturbation of a product vacuum, with the gap
`δ = Δ - 2 e 2^{k/2} v d` on all states, terms of norm at most `v` on at most `k` sites and at most
`d` at a site, `k, d ≥ 1`, `v > 0`, `2 v ≤ δ/4`. Let the unitary `W` commute with the energies and
with `h_e` for `e ∉ γ`. Let `W† A W = ω A`. For every `e ∈ γ` let `d_e` be a function of the sites
that vanishes on `S e` and changes by at most one within the support of a term, and let there be a
set `N` of terms, each with a site with `d_e ≥ r`, such that the evolution of `A` under the energies
commutes with `h_{e'}` and `W h_{e'} W†` for all `e' ∉ N`, and with those of `e`. Then, with
`u = k d v` and `w = 2 e u`,
`|1 - ω| |⟨Ω, A Ω⟩| ≤ 2 |γ| (4 ‖A‖ e^{-δ r/(4 w)} + 4 ‖A‖ v (|N| v/u) r/(2 w) e^{-r/2})`. -/
theorem norm_one_sub_mul_norm_expectation_le_of_twist
    (hw : IsWeakCoupling o ε S Δ (√2 ^ k * v) k d) (hd : 1 ≤ d) (hv0 : 0 < v)
    {h : ι → Matrix (Config X) (Config X) ℂ} (hhS : ∀ e, h e ∈ supportedOperators X (S e))
    (hh : ∀ e, (h e).IsHermitian) (hv : ∀ e, ‖h e‖ ≤ v) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ = Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) (hvδ : 2 * v ≤ δ / 4)
    {W : Matrix (Config X) (Config X) ℂ} (hW : W ∈ unitaryGroup (Config X) ℂ)
    (hWS : ∀ e, W * h e * Wᴴ ∈ supportedOperators X (S e))
    (hWD : Commute W (diagonal (fun x ↦ (energy ε x : ℂ)))) {γ : Finset ι}
    (hWh : ∀ e ∉ γ, Commute W (h e)) {A : Matrix (Config X) (Config X) ℂ} {ω : ℂ}
    (hA : Wᴴ * A * W = ω • A) {N : Finset ι} {dist : ι → P → ℕ} {r : ℕ}
    (hdist : ∀ e ∈ γ, ∀ e', ∀ x ∈ S e', ∀ y ∈ S e', dist e x ≤ dist e y + 1)
    (hdist0 : ∀ e ∈ γ, ∀ x ∈ S e, dist e x = 0) (hN : ∀ e ∈ γ, ∀ e' ∈ N, ∃ x ∈ S e', r ≤ dist e x)
    (hNγ : ∀ e ∈ γ, e ∉ N)
    (hAh : ∀ e ∉ N, ∀ t, Commute (h e)
      (heisenbergEvolution (diagonal (fun x ↦ (energy ε x : ℂ))) t A))
    (hAW : ∀ e ∉ N, ∀ t, Commute (W * h e * Wᴴ)
      (heisenbergEvolution (diagonal (fun x ↦ (energy ε x : ℂ))) t A))
    {E : ℝ} {Ω : EuclideanSpace ℂ (Config X)} (hΩ : ‖Ω‖ = 1)
    (hline : groundSpace (twistHamiltonian ε h) E = Submodule.span ℂ {Ω})
    (hgap : IsGapped (twistHamiltonian ε h) E δ) :
    ‖1 - ω‖ * ‖⟪Ω, toEuclideanLin A Ω⟫_ℂ‖ ≤
      2 * γ.card * (4 * ‖A‖ * Real.exp (-(δ * r) / (4 * (2 * Real.exp 1 * (k * d * v)))) +
        (2 * ‖A‖ * (2 * v) * (N.card * v / (k * d * v))) *
          (r / (2 * (2 * Real.exp 1 * (k * d * v)))) * Real.exp (-r / 2)) := by
  classical
  have hWW : Wᴴ * W = 1 := mem_unitaryGroup_iff'.1 hW
  have hWW' : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  -- the twisted terms
  set h' : ι → Matrix (Config X) (Config X) ℂ := fun e ↦ W * h e * Wᴴ with hh'
  have hh'h (e) : (h' e).IsHermitian := isHermitian_mul_mul_conjTranspose W (hh e)
  have hh'v (e) : ‖h' e‖ ≤ v := by
    have h1 : ‖h' e‖ = ‖h e‖ := by
      have h2 : Wᴴ ∈ unitary (Matrix (Config X) (Config X) ℂ) := Unitary.star_mem hW
      rw [hh', CStarRing.norm_mul_mem_unitary _ h2, CStarRing.norm_mem_unitary_mul _ hW]
    rw [h1]; exact hv e
  have hlast : twistHamiltonian ε h' = W * twistHamiltonian ε h * Wᴴ := by
    rw [twistHamiltonian, twistHamiltonian, Matrix.mul_add, Matrix.add_mul, hWD.eq,
      Matrix.mul_assoc, hWW', Matrix.mul_one, Finset.mul_sum, Finset.sum_mul]
  obtain ⟨h1, h2, h3, h4⟩ := ground_conj hW hgap hline hΩ hA
  rw [← hlast] at h1 h2
  have h5 := norm_expectation_sub_le_of_change hw hd hv0 hhS hh hv hWS hh'h hh'v hδ0 hδ hvδ
    (fun e he ↦ by
      change W * h e * Wᴴ = h e
      rw [(hWh e he).eq, Matrix.mul_assoc, hWW', Matrix.mul_one])
    hdist hdist0 hN hNγ hAh hAW hΩ h3 hline hgap h2 h1
  rw [h4] at h5
  rw [← norm_mul]
  refine le_trans (le_of_eq ?_) h5
  rw [← norm_neg]
  congr 1
  ring

end ProductVacuum

end LGT

end
