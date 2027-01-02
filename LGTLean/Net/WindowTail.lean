/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimultaneousCutoff

/-!
# Electric cutoff estimates on a whole energy window

If the operator above height `j` has lower bound `Λ j` and only couples through height
`j` with norm at most `χ`, the tail beyond this height on an invariant subspace of
energies at most `e < Λ j` is at most the preceding tail times

  `χ / √((Λ j - e)^2 + χ^2)`.

The shell and the new tail are orthogonal. Keeping both squares yields the extra
`χ^2` in the denominator. The argument works directly on the graph closure,
even if the norm on the subspace is never attained.

The question of a bound uniform on the original spectral window and the recurrence
are from Liang and Qian, arXiv:2611.14188v3, `sections/tail.tex`, lines 47–63,
equation `eq:recursion`. We prove a general estimate under `HasTailEnergy`.
The factor above uses the energy of the compressed tail. It does not use their
separate estimate with the incident plaquettes removed.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

/-- A shell of size `s` and its remaining tail of size `q`, in a family of states
of norms `N`. One step of the shifted Hamiltonian gives the successor `y`. -/
theorem tail_le_of_sq_add_le {F : Type*} {N q s : F → ℝ} {χ θ δ B : ℝ}
    (hχ : 0 ≤ χ) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hN : ∀ x, 0 ≤ N x) (hq : ∀ x, q x ≤ N x)
    (hs : ∀ x, s x ^ 2 + q x ^ 2 ≤ (θ * N x) ^ 2)
    (hnext : ∀ x, ∃ y, N y ≤ B * N x ∧ (B + δ) * q x ≤ q y + χ * s x) (x : F) :
    Real.sqrt (δ ^ 2 + χ ^ 2) * q x ≤ χ * θ * N x := by
  let R := Real.sqrt (δ ^ 2 + χ ^ 2)
  have hR : 0 < R := by unfold R; positivity
  have hR2 : R ^ 2 = δ ^ 2 + χ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs (u : F) : δ * s u + χ * q u ≤ R * (θ * N u) := by
    have := hN u
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow R, hR2]
    calc
      _ ≤ (δ ^ 2 + χ ^ 2) * (s u ^ 2 + q u ^ 2) := by
        nlinarith [sq_nonneg (δ * q u - χ * s u)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs u) (by positivity)
  let K : Set ℝ := {r | 0 ≤ r ∧ ∀ u, q u ≤ r * N u}
  have hK : K.Nonempty := ⟨1, zero_le_one, fun u ↦ by rw [one_mul]; exact hq u⟩
  have hlo : BddBelow K := ⟨0, fun r hr ↦ hr.1⟩
  have hclosed : IsClosed K := by
    have : K = Set.Ici 0 ∩ ⋂ u, {r | q u ≤ r * N u} := by ext; simp [K]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun u ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hr := hclosed.csInf_mem hK hlo
  set r := sInf K
  have hr₀ : 0 ≤ r := hr.1
  have hr' : r ≤ (δ * B * r + χ * R * θ) / (δ * B + R ^ 2) := by
    refine csInf_le hlo ⟨by positivity, fun u ↦ ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < δ * B + R ^ 2), hR2]
    obtain ⟨v, hv, hu⟩ := hnext u
    have h1 := (hr.2 v).trans (mul_le_mul_of_nonneg_left hv hr₀)
    linarith [mul_le_mul_of_nonneg_left
      (hu.trans (add_le_add_left h1 _)) hδ.le, mul_le_mul_of_nonneg_left (hcs u) hχ]
  rw [le_div_iff₀ (by positivity : 0 < δ * B + R ^ 2)] at hr'
  have hbest : R * r ≤ χ * θ := by
    apply le_of_mul_le_mul_left _ hR
    linarith
  change R * q x ≤ _
  exact (mul_le_mul_of_nonneg_left (hr.2 x) hR.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbest (hN x))

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {L : Submodule ℂ M}

/-- Orthogonal decomposition of a tail into its first shell and the next tail. -/
theorem norm_sq_tail_starProjection_eq (f : κ → ℕ) (j : ℕ) (x : ℓ²(κ, ℂ)) :
    ‖x - (cutoffSpace fun k ↦ f k < j).starProjection x‖ ^ 2 =
      ‖(cutoffSpace fun k ↦ f k = j).starProjection x‖ ^ 2 +
        ‖x - (cutoffSpace fun k ↦ f k ≤ j).starProjection x‖ ^ 2 := by
  classical
  let e : Module.Basis κ ℂ (κ →₀ ℂ) := Finsupp.basisSingleOne
  refine (denseRange_toL2 e).induction_on (p := fun u ↦
    ‖u - (cutoffSpace fun k ↦ f k < j).starProjection u‖ ^ 2 =
      ‖(cutoffSpace fun k ↦ f k = j).starProjection u‖ ^ 2 +
        ‖u - (cutoffSpace fun k ↦ f k ≤ j).starProjection u‖ ^ 2) x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
  simpa only [map_sub, toL2_cutoffEnd] using norm_sq_tail_eq (b := e) f j v

/-- An invariant subspace of a possibly unbounded operator on which subtracting
`E₀` gives an operator of norm at most `B`. -/
def IsEnergyWindow {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (T : 𝓗 →ₗ.[ℂ] 𝓗) (W : Submodule ℂ 𝓗) (E₀ B : ℝ) : Prop :=
  ∀ x ∈ W, ∃ y ∈ W, ‖y‖ ≤ B * ‖x‖ ∧ (x, y + (E₀ : ℂ) • x) ∈ T.graph

namespace HasTailEnergy

variable {f : κ → ℕ} {χ : ℝ} {Λ : ℕ → ℝ} (h : HasTailEnergy b H f χ Λ)
  {hH : ∀ x ∈ L, H x ∈ L} {W : Submodule ℂ (L2Closure b L)} {E₀ B : ℝ}

include h

/-- Compressing the eigenvalue equation to the part of the state above height `j`.
The residual `y` can be any vector of the Hilbert space. -/
theorem mul_norm_tail_le_of_mem_graph {x y : L2Closure b L} {E : ℝ}
    (hxy : (x, y + (E : ℂ) • x) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) (j : ℕ) :
    (Λ j - E) * ‖(x : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ j).starProjection x‖ ≤
      ‖(y : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ j).starProjection y‖ +
      χ * ‖(cutoffSpace fun k ↦ f k = j).starProjection (x : ℓ²(κ, ℂ))‖ := by
  let P := (cutoffSpace fun k ↦ f k ≤ j).starProjection
  let Q : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := 1 - P
  let S := (cutoffSpace fun k ↦ f k = j).starProjection
  let A : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) := {p | Λ j * ‖Q p.1‖ ^ 2 ≤
    (⟪Q p.1, p.2⟫_ℂ).re + χ * ‖Q p.1‖ * ‖S p.1‖}
  have hc : IsClosed A := isClosed_le (by fun_prop) (by fun_prop)
  have hc' : ∀ u ∈ L, (toL2 b u, toL2 b (H u)) ∈ A := fun u _ ↦ by
    classical
    have hu := h.mul_norm_sq_tail_le j u
    rw [← inner_toL2, map_sub, toL2_cutoffEnd, toL2_cutoffEnd] at hu
    exact hu
  have h1 : Λ j * ‖Q x‖ ^ 2 ≤ (⟪Q x, (y : ℓ²(κ, ℂ)) + (E : ℂ) • (x : ℓ²(κ, ℂ))⟫_ℂ).re +
      χ * ‖Q x‖ * ‖S x‖ :=
    mem_of_mem_closure_graph (hH := hH) (u := x) (w := y + (E : ℂ) • x) hc hc' hxy
  have h2 : (⟪Q x, (x : ℓ²(κ, ℂ))⟫_ℂ).re = ‖Q x‖ ^ 2 :=
    re_inner_sub_starProjection _ _
  have h3 : ⟪Q x, P y⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1
    (Submodule.sub_starProjection_mem_orthogonal (x : ℓ²(κ, ℂ))) _
    (Submodule.starProjection_apply_mem _ _)
  have h4 : (⟪Q x, (y : ℓ²(κ, ℂ))⟫_ℂ).re ≤ ‖Q x‖ * ‖Q y‖ := by
    have h5 : ⟪Q x, Q y⟫_ℂ = ⟪Q x, (y : ℓ²(κ, ℂ))⟫_ℂ := by
      change ⟪Q x, (y : ℓ²(κ, ℂ)) - P y⟫_ℂ = _
      rw [inner_sub_right, h3, sub_zero]
    rw [← h5]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul, h2] at h1
  change (Λ j - E) * ‖Q x‖ ≤ ‖Q y‖ + χ * ‖S x‖
  rcases (norm_nonneg (Q x)).eq_or_lt with h0 | h0
  · have := h.nonneg
    rw [← h0, mul_zero]
    positivity
  · apply le_of_mul_le_mul_left _ h0
    nlinarith

/-- **A cutoff for a whole energy window of the original operator.** The product
bounds the error for every vector in the subspace. The bound is independent of its
dimension and of gaps between its levels. Compare arXiv:2611.14188v3,
`sections/tail.tex`, lines 47–63. -/
theorem norm_sub_starProjection_le_of_window (hB : 0 ≤ B)
    (hW : IsEnergyWindow (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      W E₀ B) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), E₀ + B < Λ j) {x : L2Closure b L} (hx : x ∈ W) :
    ‖(x : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ n).starProjection x‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), χ / Real.sqrt ((Λ j - (E₀ + B)) ^ 2 + χ ^ 2)) * ‖x‖ := by
  let v (u : W) : ℓ²(κ, ℂ) := u.val.val
  have hproj : ∀ (p : κ → Prop) (u : W), ‖v u - (cutoffSpace p).starProjection (v u)‖ ≤ ‖u‖ :=
    fun p u ↦ by
      have h1 := (cutoffSpace p)ᗮ.norm_starProjection_apply_le (v u)
      rw [Submodule.starProjection_orthogonal_val] at h1
      exact h1
  have key := tail_le_prod (F := W) (N := fun u ↦ ‖u‖)
    (t := fun j u ↦ ‖v u - (cutoffSpace fun k ↦ f k ≤ j).starProjection (v u)‖)
    (s := fun j u ↦ ‖v u - (cutoffSpace fun k ↦ f k < j).starProjection (v u)‖)
    (d := fun j ↦ Real.sqrt ((Λ j - (E₀ + B)) ^ 2 + χ ^ 2)) h.nonneg
    (fun _ ↦ hproj _) (fun _ ↦ hproj _) (fun j u ↦ by simp only [Nat.lt_succ_iff, le_refl])
    (m := m) n (fun j hj ↦ by
      have hδ := sub_pos.2 (hd j hj)
      positivity)
    fun j hj θ hθ hprev u ↦ ?_
  · exact key.2 ⟨x, hx⟩
  apply tail_le_of_sq_add_le (F := W) (N := fun w ↦ ‖w‖)
    (s := fun w ↦ ‖(cutoffSpace fun k ↦ f k = j).starProjection (v w)‖)
    (q := fun w ↦ ‖v w - (cutoffSpace fun k ↦ f k ≤ j).starProjection (v w)‖)
    h.nonneg hθ (sub_pos.2 (hd j hj)) hB norm_nonneg (hproj _)
  · intro w
    rw [← norm_sq_tail_starProjection_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hprev w) _
  · intro w
    obtain ⟨y, hy, hy', hw⟩ := hW _ w.property
    refine ⟨⟨y, hy⟩, hy', ?_⟩
    rw [show B + (Λ j - (E₀ + B)) = Λ j - E₀ by ring]
    exact h.mul_norm_tail_le_of_mem_graph hw j

omit h in
/-- The probability outside a common height cutoff is bounded by the sum of
the bounds for individual sites, throughout the same energy window. -/
theorem norm_sub_starProjection_forall_sq_le_of_window {ι : Type*} [Fintype ι]
    {g : ι → κ → ℕ} (hg : ∀ i, HasTailEnergy b H (g i) χ Λ) (hB : 0 ≤ B)
    (hW : IsEnergyWindow (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      W E₀ B) {m : ℕ} (n : ℕ) (hd : ∀ j ∈ Finset.Ico m (n + 1), E₀ + B < Λ j)
    {x : L2Closure b L} (hx : x ∈ W) :
    ‖(x : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ ∀ i, g i k ≤ n).starProjection x‖ ^ 2 ≤
      Fintype.card ι *
        ((∏ j ∈ Finset.Ico m (n + 1), χ / Real.sqrt ((Λ j - (E₀ + B)) ^ 2 + χ ^ 2)) *
          ‖x‖) ^ 2 := by
  refine (ManyBody.norm_sub_starProjection_forall_sq_le (fun i k ↦ g i k ≤ n) _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((hg i).norm_sub_starProjection_le_of_window hB hW n hd hx) 2

end HasTailEnergy

section EnergySpan

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The algebraic span of eigenvectors with real energies in `I`, for a
possibly unbounded operator. The topological closure allows infinite sums. -/
def energySpan (T : 𝓗 →ₗ.[ℂ] 𝓗) (I : Set ℝ) : Submodule ℂ 𝓗 :=
  ⨆ e : I, T.graph.comap ((LinearMap.id : 𝓗 →ₗ[ℂ] 𝓗).prod
    ((e.val : ℂ) • (LinearMap.id : 𝓗 →ₗ[ℂ] 𝓗)))

theorem mem_energySpan_of_mem_graph {T : 𝓗 →ₗ.[ℂ] 𝓗} {e : ℝ} {I : Set ℝ} (he : e ∈ I)
    {x : 𝓗} (hx : (x, (e : ℂ) • x) ∈ T.graph) : x ∈ energySpan T I := by
  unfold energySpan
  refine Submodule.mem_iSup_of_mem (⟨e, he⟩ : I) ?_
  exact hx

private theorem norm_sq_sum_of_orthogonal {ι : Type*} (s : Finset ι) (x : ι → 𝓗)
    (ho : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ s, x i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦
    Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ by rw [ho j i hj, map_zero]

/-- On the span of eigenvectors with energies in `[E₀,E₀+B]` the shifted
operator preserves the span and has norm at most `B`. -/
theorem isEnergyWindow_energySpan {T : 𝓗 →ₗ.[ℂ] 𝓗}
    (hT : ∀ {x y x' y' : 𝓗}, (x, x') ∈ T.graph → (y, y') ∈ T.graph →
      ⟪x', y⟫_ℂ = ⟪x, y'⟫_ℂ) {E₀ B : ℝ} (hB : 0 ≤ B) :
    IsEnergyWindow T (energySpan T (Set.Icc E₀ (E₀ + B))) E₀ B := by
  intro x hx
  let I := Set.Icc E₀ (E₀ + B)
  unfold energySpan at hx
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx
  obtain ⟨v, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
  let u : I → 𝓗 := fun i ↦ (v i).val
  have hu : ∀ i : I, (u i, (i.val : ℂ) • u i) ∈ T.graph := fun i ↦ (v i).property
  have hx' : ∑ i ∈ s, u i = x := hsum
  have ho : ∀ i j : I, i ≠ j → ⟪u i, u j⟫_ℂ = 0 := by
    intro i j hij
    have h := hT (hu i) (hu j)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero,
      ← sub_mul, mul_eq_zero] at h
    exact h.resolve_left fun he ↦ hij (Subtype.ext
      (Complex.ofReal_injective (sub_eq_zero.1 he)))
  let w : I → 𝓗 := fun i ↦ ((i.val - E₀ : ℝ) : ℂ) • u i
  refine ⟨∑ i ∈ s, w i, Submodule.sum_mem _ (fun i _ ↦
    Submodule.smul_mem _ _ (mem_energySpan_of_mem_graph i.property (hu i))), ?_, ?_⟩
  · rw [← hx']
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, norm_sq_sum_of_orthogonal s u ho, Finset.mul_sum,
      norm_sq_sum_of_orthogonal s w]
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [w]
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 i.property.1)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 i.property.1)
        (by linarith [i.property.2]) _) (sq_nonneg _)
    · intro i j hij
      simp only [w, inner_smul_left, inner_smul_right, ho i j hij, mul_zero]
  · have heq : (∑ i ∈ s, w i) + (E₀ : ℂ) • x = ∑ i ∈ s, (i.val : ℂ) • u i := by
      rw [← hx', Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w]
        rw [← add_smul, Complex.ofReal_sub, sub_add_cancel]
    rw [heq, ← hx']
    convert (T.graph.sum_mem (t := s) (f := fun i ↦ (u i, (i.val : ℂ) • u i))
      fun i _ ↦ hu i) using 1
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum]

end EnergySpan

/-- A continuous intertwiner takes the closed span of the eigenvectors in an interval
into the corresponding subspace of the second operator. -/
theorem mem_closure_energySpan_of_intertwines {𝓗 𝓚 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [NormedAddCommGroup 𝓚] [InnerProductSpace ℂ 𝓚]
    {T : 𝓗 →ₗ.[ℂ] 𝓗} {U : 𝓚 →ₗ.[ℂ] 𝓚} (J : 𝓗 →L[ℂ] 𝓚)
    (hJ : ∀ {x y}, (x, y) ∈ T.graph → (J x, J y) ∈ U.graph)
    {I : Set ℝ} {x : 𝓗} (hx : x ∈ (energySpan T I).topologicalClosure) :
    J x ∈ (energySpan U I).topologicalClosure := by
  have h : energySpan T I ≤ (energySpan U I).comap J.toLinearMap := by
    refine iSup_le fun i u hu ↦ ?_
    have hv : (u, (i.val : ℂ) • u) ∈ T.graph := hu
    have hw := hJ hv
    rw [map_smul] at hw
    exact mem_energySpan_of_mem_graph i.property hw
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  exact closure_minimal (s := (energySpan T I : Set 𝓗)) (t := J ⁻¹' closure (energySpan U I))
    (fun u hu ↦ subset_closure (h hu)) (isClosed_closure.preimage J.continuous) hx

/-- Symmetry of an algebraic Hamiltonian persists on the graph closure of its
restriction to an invariant subspace. -/
theorem IsAdjoint.inner_symm_of_mem_closure_graph (hh : IsAdjoint b H H)
    {hH : ∀ x ∈ L, H x ∈ L} {x y x' y' : L2Closure b L}
    (hx : (x, x') ∈ (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph)
    (hy : (y, y') ∈ (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) :
    ⟪x', y⟫_ℂ = ⟪x, y'⟫_ℂ := by
  let K : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) :=
    {p | ⟪p.2, (y : ℓ²(κ, ℂ))⟫_ℂ = ⟪p.1, (y' : ℓ²(κ, ℂ))⟫_ℂ}
  refine mem_of_mem_closure_graph (hH := hH) (K := K)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ hx
  intro u hu
  let K' : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) :=
    {p | ⟪toL2 b (H u), p.1⟫_ℂ = ⟪toL2 b u, p.2⟫_ℂ}
  refine mem_of_mem_closure_graph (hH := hH) (K := K')
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ hy
  intro v hv
  change ⟪toL2 b (H u), toL2 b v⟫_ℂ = ⟪toL2 b u, toL2 b (H v)⟫_ℂ
  rw [inner_toL2, inner_toL2, hh]

/-- Simultaneous cutoff in the closed span of eigenvectors in `[E₀,E₀+B]`. -/
theorem HasTailEnergy.norm_sub_starProjection_forall_sq_le_of_mem_energySpan
    {ι : Type*} [Fintype ι] {g : ι → κ → ℕ} {χ E₀ B : ℝ} {Λ : ℕ → ℝ}
    {hH : ∀ x ∈ L, H x ∈ L} (hg : ∀ i, HasTailEnergy b H (g i) χ Λ) (hB : 0 ≤ B)
    {m : ℕ} (n : ℕ) (hd : ∀ j ∈ Finset.Ico m (n + 1), E₀ + B < Λ j)
    {x : L2Closure b L} (hx : x ∈ (energySpan
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure
      (Set.Icc E₀ (E₀ + B))).topologicalClosure) :
    ‖(x : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ ∀ i, g i k ≤ n).starProjection x‖ ^ 2 ≤
      Fintype.card ι *
        ((∏ j ∈ Finset.Ico m (n + 1), χ / Real.sqrt ((Λ j - (E₀ + B)) ^ 2 + χ ^ 2)) *
          ‖x‖) ^ 2 := by
  refine (ManyBody.norm_sub_starProjection_forall_sq_le (fun i k ↦ g i k ≤ n) _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  let K : Set (L2Closure b L) := {u |
    ‖(u : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ g i k ≤ n).starProjection u‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), χ / Real.sqrt ((Λ j - (E₀ + B)) ^ 2 + χ ^ 2)) * ‖u‖}
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  refine closure_minimal (t := K) ?_ (isClosed_le (by fun_prop) (by fun_prop)) hx
  intro u hu
  exact (hg i).norm_sub_starProjection_le_of_window hB (isEnergyWindow_energySpan
    ((hg i).symm.inner_symm_of_mem_closure_graph (hH := hH)) hB) n hd hu

end ManyBody
