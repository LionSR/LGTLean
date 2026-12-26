/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ThermalStaggeredTransition
import LGTLean.Examples.TorusReflectedSquares
import LGTLean.Models.YangMills.FermionTranslation
import LGTLean.Models.YangMills.TorusStaggeredSigns

/-!
# Reflection positivity of the numbers of fermions on the torus, and staggered order

The Kogut–Susskind Hamiltonian on the torus `(ℤ/L)^d` with one species of massless fermions with `N`
colours and a compact gauge group `G` of unitary matrices of determinant one,

`H = a Σ_e E_e² + Σ_e (t_e ψ†_x U_e ψ_y + h.c.) + β Σ_p (tr U_p + h.c.)`,

**without a truncation of the links**, on the gauge-invariant states. The conditions are

* `4 ∣ L`;
* `t_e` are the staggered amplitudes `LGT.YangMills.staggeredHopping θ`, `θ ≥ 0`, with
  **antiperiodic boundary conditions in all directions**;
* **`β ≤ 0`**, one real number for all squares.

`LGT.YangMills.IsGaugeGibbs.isTorusReflectionPositive`: at every temperature the distribution of the
numbers `n_x` of fermions in the Gibbs state is reflection positive for all reflections of the torus
through the centres of links, combined with `n ↦ N - n` (`LGT.IsTorusReflectionPositive`).

`LGT.YangMills.exists_staggered_order_of_nonpos`: for `SU(N)`, `N ≥ 3`, in `D ≥ 2` dimensions, at
strong coupling `θ ≤ x₀ a`, `|β| ≤ K θ` and low temperature, the staggered density
`s_x = ± (2 n_x / N - 1)` has long-range order, `⟨s_v s_w⟩ ≥ 1 - δ` for all `v`, `w`, uniformly in
`L`. Reflection positivity is not a hypothesis of this theorem.

`LGT.YangMills.exists_thermal_firstOrderTransition_of_nonpos`: under the same conditions and with a
staggered mass `m ≠ 0`, the average of the staggered density on large tori is at least `1 - ε` in
absolute value, with the sign of `m`, for arbitrarily small `|m|`.

The signs of `t` and `β` matter. In the convention of the library the magnetic term of the usual
Kogut–Susskind Hamiltonian, `-1/(2g²) (tr U_p + h.c.)`, has `β < 0`. A gauge transformation with
values in the centre of `U(N)` changes `t`, but not the products of the signs of `t` around squares
(which are `-1` here) and around the torus. Other values of these products are not covered. The
statement concerns a fixed lattice spacing, and nothing is said on the continuum limit or on
higher temperatures. Reflection positivity is stated for fermions without a mass only.

*Proof.* For a reflection in the direction `i` the vertices are put in an order in which the left
half comes first and the right one is ordered in the same way
(`LGT.YangMills.IsGaugeGibbs.exists_reorder`); this changes the wave functions by signs only. Then
`LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection` applies, with the phases
`LGT.YangMills.reflectionPhase` of the vertices and the division of the squares in
`LGT.YangMills.hasReflectedSquares_torus`. The other theorems
combine this with `LGT.YangMills.exists_staggered_order_of_reflectionPositive` and
`LGT.YangMills.exists_thermal_firstOrderTransition_of_reflectionPositive`.

The section on the distribution of a function of the configurations mentions no gauge theory and
belongs in QICLean.
-/

open ManyBody MeasureTheory Matrix LGT.FluxTail LGT.RepFunctions LGT.FermionFock
open scoped lp InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

/-! ### Complex functions in the distribution of a function of the configurations -/

section Distribution

variable {X Ω η : Type*} [Fintype Ω] {π : X → Ω} {p : η → ℝ} {ψ : η → ℓ²(X, ℂ)}

theorem inner_diagonalL2_comp (F : Ω → ℂ) (φ : ℓ²(X, ℂ)) :
    ⟪φ, diagonalL2 (F ∘ π) φ⟫_ℂ = ∑ ω, F ω * ((‖cut {x | π x = ω} φ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hF : ∀ x, ‖(F ∘ π) x‖ ≤ ∑ ω, ‖F ω‖ := fun x ↦
    Finset.single_le_sum (f := fun ω ↦ ‖F ω‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (π x))
  have h1 := lp.hasSum_inner (𝕜 := ℂ) φ (diagonalL2 (F ∘ π) φ)
  have h2 : HasSum (fun x ↦ ∑ ω, F ω * ((‖cut {x | π x = ω} φ x‖ ^ 2 : ℝ) : ℂ))
      (∑ ω, F ω * ((‖cut {x | π x = ω} φ‖ ^ 2 : ℝ) : ℂ)) :=
    hasSum_sum fun ω _ ↦ ((Complex.hasSum_ofReal.2 (FluxTail.hasSum_norm_sq _)).mul_left _)
  refine h1.unique (h2.congr_fun fun x ↦ ?_)
  rw [Finset.sum_eq_single_of_mem (π x) (Finset.mem_univ _) fun ω _ hω ↦ ?_]
  · rw [cut_apply_of_mem (by simp), diagonalL2_apply hF, RCLike.inner_apply, mul_assoc,
      Complex.mul_conj', Complex.ofReal_pow]
    rfl
  · rw [cut_apply_of_notMem (by simpa using hω.symm)]
    simp

/-- **The mean value of a complex function of `π`** in the state `∑_k p_k |ψ_k⟩⟨ψ_k|`. -/
theorem hasSum_inner_diagonalL2_comp (hp : ∀ k, 0 ≤ p k) (hs : Summable p)
    (hψ : ∀ k, ‖ψ k‖ = 1) (F : Ω → ℂ) :
    HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, diagonalL2 (F ∘ π) (ψ k)⟫_ℂ)
      (∑ ω, (stateDistribution π p ψ ω : ℂ) * F ω) := by
  have h1 : ∀ ω, Summable fun k ↦ p k * ‖cut {x | π x = ω} (ψ k)‖ ^ 2 := fun ω ↦ by
    refine hs.of_nonneg_of_le (fun k ↦ mul_nonneg (hp k) (sq_nonneg _)) fun k ↦ ?_
    refine mul_le_of_le_one_right (hp k) (pow_le_one₀ (norm_nonneg _) ?_)
    exact (norm_cut_apply_le _ _).trans_eq (hψ k)
  have h2 : HasSum (fun k ↦ ∑ ω, ((p k * ‖cut {x | π x = ω} (ψ k)‖ ^ 2 : ℝ) : ℂ) * F ω)
      (∑ ω, (stateDistribution π p ψ ω : ℂ) * F ω) :=
    hasSum_sum fun ω _ ↦ (Complex.hasSum_ofReal.2 (h1 ω).hasSum).mul_right _
  refine h2.congr_fun fun k ↦ ?_
  rw [inner_diagonalL2_comp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by push_cast; ring

omit [Fintype Ω] in
/-- The distribution depends on the absolute values of the wave functions only. -/
theorem stateDistribution_congr {ψ' : η → ℓ²(X, ℂ)} (h : ∀ k x, ‖ψ' k x‖ = ‖ψ k x‖) :
    stateDistribution π p ψ' = stateDistribution π p ψ := by
  funext ω
  refine tsum_congr fun k ↦ congrArg _ ?_
  refine (FluxTail.hasSum_norm_sq _).unique ((FluxTail.hasSum_norm_sq _).congr_fun fun x ↦ ?_)
  by_cases hx : x ∈ {x | π x = ω}
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, h]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]

end Distribution

namespace YangMills

open MatterSites LatticeReflection

/-! ### An adapted order of the vertices -/

section Order

variable {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*} [Fintype V]
  (R : LatticeReflection Λ V C E)

/-- **An order of the vertices adapted to a reflection**: first the left half, and then the right
one in the order of the mirror images. -/
def LatticeReflection.adaptedRank : VT ↪ ℕ where
  toFun x := Sum.elim (fun v ↦ (Fintype.equivFin V v : ℕ))
    (fun v ↦ Fintype.card V + (Fintype.equivFin V v : ℕ)) (R.vert.symm x)
  inj' := by
    refine Function.Injective.comp (g := Sum.elim (fun v ↦ (Fintype.equivFin V v : ℕ))
      fun v ↦ Fintype.card V + (Fintype.equivFin V v : ℕ)) ?_ R.vert.symm.injective
    rintro (v | v) (w | w) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ ((Fintype.equivFin V).injective (Fin.ext h))
    · have := (Fintype.equivFin V v).isLt
      omega
    · have := (Fintype.equivFin V w).isLt
      omega
    · exact congrArg _ ((Fintype.equivFin V).injective (Fin.ext (by omega)))

theorem LatticeReflection.isAdapted_adaptedRank : R.IsAdapted R.adaptedRank where
  left_lt_right v w := by
    have := (Fintype.equivFin V v).isLt
    simp only [adaptedRank, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    omega
  right_lt_right v w := by
    simp only [adaptedRank, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr]
    omega

end Order

/-! ### The Gibbs state in another order of the vertices -/

section Reorder

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {κ V E P η : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  {o : κ} {c₀ : ℝ} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  {a b₀ z : ℝ} {ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)} {lam p : η → ℝ}

omit [μ.IsMulLeftInvariant] in
/-- The link variables are unitary in a link basis. -/
theorem IsLinkBasis.isUnitaryLink (hb : IsLinkBasis μ hD hU T b ev o c₀) :
    IsUnitaryLink b (fun _ ↦ 0) (linkU D) (linkUrev D) where
  isAdjoint i j x y := by
    rw [← hb.haarInner_eq, ← hb.haarInner_eq]
    exact haarInner_linkU μ hD hU i j x y
  mul_inv := linkU_mul_linkUrev D
  inv_mul := linkUrev_mul_linkU D
  raisesBy _ _ _ _ _ := Nat.zero_le _
  raisesBy_inv _ _ _ _ _ := Nat.zero_le _

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [TopologicalSpace G]
  [CompactSpace G] in
/-- A Gibbs state and an isometric involution `W` that multiplies with a function, preserves the
physical states and carries the terms of one Hamiltonian to those of another one. -/
theorem IsGaugeGibbs.map_sign {r r' : V ↪ ℕ} (h : IsGaugeGibbs b ev o Λ plaq β t a r b₀ ψ lam p z)
    {W : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {s : (E ⊕ V → κ × Finset n) → ℂ} (hW : ∀ φ x, W φ x = s x * φ x) (hWW : ∀ φ, W (W φ) = φ)
    (hWi : ∀ φ χ, ⟪W φ, W χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hWn : ∀ φ, ‖W φ‖ = ‖φ‖)
    (hWF : ∀ φ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      o ∅, W φ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    (hWT : ∀ i φ, quarkTerm b Λ plaq β t r' i (W φ) = W (quarkTerm b Λ plaq β t r i φ)) :
    IsGaugeGibbs b ev o Λ plaq β t a r' b₀ (fun k ↦ W (ψ k)) lam p z := by
  obtain ⟨hth, hphys, hcomp⟩ := h
  refine ⟨⟨?_, fun k x ↦ ?_, hth.pos, hth.weight_eq, hth.hasSum⟩, fun k ↦ hWF _ (hphys k),
    fun x hx ↦ ?_⟩
  · exact ⟨fun k ↦ (hWn _).trans (hth.orthonormal.1 k),
      fun k l hkl ↦ (hWi _ _).trans (hth.orthonormal.2 hkl)⟩
  · have h1 : (∑ i, quarkTerm b Λ plaq β t r' i) (W (ψ k)) =
        W ((∑ i, quarkTerm b Λ plaq β t r i) (ψ k)) := by
      rw [_root_.sum_apply, _root_.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hWT i _
    rw [h1, hW, hW]
    linear_combination s x * hth.eigen k x
  · have h1 := hcomp _ (hWF x hx)
    rw [hWn] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [← hWi (ψ k) (W x), hWW]

/-- **The Gibbs states in two orders of the vertices** are related by the sign of the change of the
order. The absolute values of the wave functions are the same. -/
theorem IsGaugeGibbs.exists_reorder [μ.IsOpenPosMeasure] (hb : IsLinkBasis μ hD hU T b ev o c₀)
    {r : V ↪ ℕ} (h : IsGaugeGibbs b ev o Λ plaq β t a r b₀ ψ lam p z) (r' : V ↪ ℕ) :
    ∃ ψ' : η → ConfigL2 (E ⊕ V) (κ × Finset n),
      IsGaugeGibbs b ev o Λ plaq β t a r' b₀ ψ' lam p z ∧ ∀ k x, ‖ψ' k x‖ = ‖ψ k x‖ := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ⟨_, h.map_sign (reorderL2_apply (b := b) (Λ := Λ) hF.string_apply hF.mul_self
      hF.isAdjoint_string r r') (reorderL2_reorderL2 hF.string_apply hF.mul_self
      hF.isAdjoint_string r r') (reorderL2_isometry hF.string_apply hF.mul_self
      hF.isAdjoint_string r r') (MatterLattice.norm_reorderL2 hF r r')
      (fun φ hφ ↦ MatterLattice.reorderL2_mem_physicalSubspace hF
        (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2) r r' hφ)
      fun i φ ↦ ?_, fun k x ↦ MatterLattice.norm_reorderL2_apply hF r r' (ψ k) x⟩
  exact DFunLike.congr_fun (hF.fermionCoupling_reorderL2 hb.isUnitaryLink r r' i) φ

end Reorder

/-! ### The torus -/

section Torus

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ}
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup (Fin N) ℂ} {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {κ η : Type*} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ} {d L : ℕ} [NeZero L]

/-- A function of the numbers of fermions in a half as a function of the occupied modes. -/
theorem reflectedObservable_occupation (i : Fin d) (c : ZMod L) (hL : 2 ∣ L)
    {f : ((Fin d → ZMod L) → Fin (N + 1)) → ℂ}
    (hf : ∀ n n', (∀ x ∈ halfTorus i c, n x = n' x) → f n = f n')
    (x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin N)) :
    reflectedObservable (torusReflection i c hL) (fun s : HalfVertex i c → Finset (Fin N) ↦
        f fun v ↦ if h : v ∈ halfTorus i c then
          ⟨(s ⟨v, h⟩).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩ else 0) x =
      f (occupation x) * star (f (reflectOccupation i c (occupation x))) := by
  rw [reflectedObservable]
  refine congrArg₂ (fun u v ↦ u * star v) (hf _ _ fun v hv ↦ ?_) (hf _ _ fun v hv ↦ ?_)
  · rw [dite_eq_left hv]
    rfl
  · rw [dite_eq_left hv]
    refine Fin.ext ?_
    simp only [reflectOccupation, Fin.val_rev, occupation, Finset.card_compl, Fintype.card_fin]
    have h1 : (torusReflection i c hL).vert (.inr ⟨v, hv⟩) = reflectVertex i c v := rfl
    rw [h1]
    omega

/-- **Reflection positivity of the numbers of fermions in the Gibbs state on the torus.** Let `G` be
a compact group of unitary `N × N` matrices of determinant one, `4 ∣ L`, `a ≥ 0`, `θ ≥ 0`, `β ≤ 0`
and `b₀ > 0`. Let `ψ_k`, `p_k` be the Gibbs state at the inverse temperature `b₀` on the
gauge-invariant states, for one species of massless fermions with the staggered amplitudes
`LGT.YangMills.staggeredHopping θ`, which are antiperiodic in all directions, and the coefficient
`β` for all squares. The links are not truncated.

Then for every direction `i`, every `c` and every function `f` of the numbers of fermions in the
half `c + 1 ≤ x_i ≤ c + L/2`, `⟨f(n) f(ϑ n)‾⟩ ≥ 0`, where `(ϑ n)_x = N - n_{ϑ x}`. -/
theorem IsGaugeGibbs.isTorusReflectionPositive (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hc₀ : 0 ≤ c₀) (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1) (hL4 : 4 ∣ L)
    {a β θ b₀ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hβ : β ≤ 0) (hb₀ : 0 < b₀)
    {r : (Fin d → ZMod L) ↪ ℕ}
    {ψ : η → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N))}
    {lam p : η → ℝ} {z : ℝ}
    (h : IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ (β : ℂ))
      (staggeredHopping θ) a r b₀ ψ lam p z) :
    IsTorusReflectionPositive (stateDistribution occupation p ψ) := by
  classical
  have := isMulRightInvariant_of_compactSpace μ
  intro i c f hf
  have hL : 2 ∣ L := (by norm_num : 2 ∣ 4).trans hL4
  have hL2 : 2 < L := by
    have := NeZero.ne L
    omega
  have : Fact (1 < L) := ⟨by omega⟩
  -- Hermitian generators
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hb' : IsLinkBasis μ hD hU T' b ev o c₀ :=
    { hb with casimir_eq := fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k }
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc₀.trans (hb.le_ev k hk)
  -- an order of the vertices adapted to the reflection
  obtain ⟨ψ', h', hψ'⟩ := h.exists_reorder hb (torusReflection i c hL).adaptedRank
  rw [← stateDistribution_congr hψ']
  have hsum := hasSum_inner_diagonalL2_comp (π := occupation) (ψ := ψ')
    (fun k ↦ (h'.1.weight_pos k).le) h'.1.hasSum.summable h'.1.orthonormal.1
    fun n ↦ f n * star (f (reflectOccupation i c n))
  have h1 := h'.nonneg_of_reflection (torusReflection i c hL) hb' hT' hTh hdet hb.isUnitaryLink
    (torusReflection i c hL).isAdapted_adaptedRank (fun e he ↦ ?_)
    (fun p ↦ (hypercubicSquares_nodup p).1) ha hev0 (ζ := reflectionPhase i c)
    (star_mul_reflectionPhase i c) (staggeredHopping_reflected i c hL θ) (s := -1) (by norm_num)
    (τ := fun _ ↦ θ) (fun _ ↦ hθ) (outAmplitude_staggeredHopping i c hL4 θ) hβ hb₀
    (fun q : CutSquare i c ↦ q.side_flip hL)
    (hasReflectedSquares_torus hL hT' hTh hb'.casimir_eq hL2 _ _)
    (fun s : HalfVertex i c → Finset (Fin N) ↦ f fun v ↦ if h : v ∈ halfTorus i c then
      ⟨(s ⟨v, h⟩).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩ else 0)
    (x := ∑ n, (stateDistribution occupation p ψ' n : ℂ) *
      (f n * star (f (reflectOccupation i c n)))) ?_
  · exact ⟨(Complex.le_def.1 h1).1, (Complex.le_def.1 h1).2.symm⟩
  · have h2 : e.val.1 = torusStep e.val.2 e.val.1 := congrArg Subtype.val he
    have h4 := congrFun h2 e.val.2
    simp only [torusStep, Pi.add_apply, Pi.single_eq_same] at h4
    exact one_ne_zero (left_eq_add.1 h4)
  · convert hsum using 5
    exact congrArg _ (funext fun x ↦ reflectedObservable_occupation i c hL hf x)

end Torus

open Matrix (specialUnitaryGroup) in
/-- **Long-range order of the staggered density at low temperature.** Let `N ≥ 3`. There is an
eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for `D ≥ 2`, `K ≥ 1` and
`δ > 0` there are `x₀ > 0`, `y₀ > 0` and `L₀` with the following property. Let `L ≥ L₀` be a
**multiple of four**, let the hopping amplitudes on the torus `(ℤ/L)^D` be the staggered ones with
**antiperiodic boundary conditions in all directions** (`LGT.YangMills.staggeredHopping θ`),
`0 < θ ≤ x₀ a`, let the coefficient of all plaquettes be one real number **`β ≤ 0`** with
`|β| ≤ K θ`, and let `b₀` be an inverse temperature with `b₀ j ≥ y₀`, `j = θ²/(a C_F)`.

Then the Gibbs state `ψ_k`, `p_k` of the untruncated Hamiltonian on the gauge-invariant states
exists, and for all vertices `v` and `w`

`⟨s_v s_w⟩ = ∑_k p_k ∑_x s_v(x) s_w(x) |ψ_k(x)|² ≥ 1 - δ`,

where `s_v = ± (2 n_v / N - 1)` with the sign `+` on the even vertices. `x₀`, `y₀`, `L₀` depend on
`N`, `D`, `K` and `δ` only. -/
theorem exists_staggered_order_of_nonpos {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 2 ≤ D → ∀ (K δ : ℝ), 1 ≤ K → 0 < δ →
      ∃ (x₀ y₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₀ ≤ L →
        ∀ {a θ β b₀ : ℝ} (r : (Fin D → ZMod L) ↪ ℕ),
        0 < a → 0 < θ → θ ≤ x₀ * a → β ≤ 0 → -β ≤ K * θ →
        y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) →
        (∃ (η : Type) (ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))) (lam p : η → ℝ) (z : ℝ),
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r b₀ ψ lam p z) ∧
        ∀ {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r b₀ ψ lam p z →
          ∀ v w : Fin D → ZMod L,
            1 - δ ≤ ∑' k, p k * ∑' x, staggeredDensity N (evenVertex L D) v (occupation x v) *
              staggeredDensity N (evenVertex L D) w (occupation x w) * ‖ψ k x‖ ^ 2 := by
  obtain ⟨κ, b, ev, o, hb, -, H⟩ := exists_staggered_order_of_reflectionPositive hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K δ hK hδ ↦ ?_⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨x₀, y₀, L₀, hx₀, hy₀, H⟩ := H D hD K δ hK hδ
  refine ⟨x₀, y₀, L₀, hx₀, hy₀, fun L _ hL4 hL a θ β b₀ r ha hθ hθa hβ hβK hb₀ ↦ ?_⟩
  have hj0 : 0 < θ ^ 2 / (a * fundamentalCasimir (Fin N)) := by positivity
  have hb₀0 : 0 < b₀ := pos_of_mul_pos_left (hy₀.trans_le hb₀) hj0.le
  refine ⟨hb.exists_isThermalFamily hT hC hb.isUnitaryLink _ _ _ r ha hb₀0,
    fun {η ψ lam p z} h v w ↦ ?_⟩
  refine H L hL4 hL r ha hθ hθa (star_staggeredHopping θ) (norm_staggeredHopping hθ.le)
    (fun _ ↦ Complex.conj_ofReal β) (fun _ ↦ ?_) hb₀ h
    (h.isTorusReflectionPositive hb hC.le hT (fun g ↦ g.property.2) hL4 ha.le hθ.le hβ hb₀0) v w
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hβ]

open Matrix (specialUnitaryGroup) in
/-- **A first-order transition in the mass at positive temperature.** Let `N ≥ 3`. There is an
eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for `D ≥ 2`, `K ≥ 1` and
`ε > 0` there are `x₀ > 0` and `y₀ > 0` with the following property. Let `0 < θ ≤ x₀ a`, let `β` be
a real number with **`β ≤ 0`** and `|β| ≤ K θ`, let `b₀` be an inverse temperature with
`b₀ j ≥ y₀`, `j = θ²/(a C_F)`, and let `m ≠ 0`. There is `L₁`, such that for all
**multiples `L ≥ L₁` of four**, for the staggered hopping amplitudes with **antiperiodic boundary
conditions in all directions** (`LGT.YangMills.staggeredHopping θ`) and the coefficient `β` of all
plaquettes, the Gibbs state on the gauge-invariant states with the staggered mass `m` exists, and
the average over the torus of the staggered density in it is at least `1 - ε` for `m > 0` and at
most `-(1 - ε)` for `m < 0`.

`x₀` and `y₀` do not depend on `m`, `L₁` does. The links are not truncated. -/
theorem exists_thermal_firstOrderTransition_of_nonpos {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 2 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ∃ x₀ y₀ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧
        ∀ {a θ β b₀ m : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → β ≤ 0 → -β ≤ K * θ →
        y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) → m ≠ 0 →
        ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₁ ≤ L → ∀ (r : (Fin D → ZMod L) ↪ ℕ),
        (∃ (η : Type) (φ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))) (mu q : η → ℝ) (w : ℝ),
          IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r b₀ (evenVertex L D) m φ mu q w) ∧
        ∀ {η : Type} {φ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {mu q : η → ℝ} {w : ℝ},
          IsStaggeredGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) (fun _ ↦ (β : ℂ))
            (staggeredHopping θ) a r b₀ (evenVertex L D) m φ mu q w →
          (0 < m → 1 - ε ≤ (∑ v, configMean q φ (torusStaggeredDensity N v)) / L ^ D) ∧
          (m < 0 → (∑ v, configMean q φ (torusStaggeredDensity N v)) / L ^ D ≤ -(1 - ε)) := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_thermal_firstOrderTransition_of_reflectionPositive hN μ hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε ↦ ?_⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨x₀, y₀, hx₀, hy₀, H⟩ := H D hD K ε hK hε
  refine ⟨x₀, y₀, hx₀, hy₀, fun {a θ β b₀ m} ha hθ hθa hβ hβK hb₀ hm ↦ ?_⟩
  have hj0 : 0 < θ ^ 2 / (a * fundamentalCasimir (Fin N)) := by positivity
  have hb₀0 : 0 < b₀ := pos_of_mul_pos_left (hy₀.trans_le hb₀) hj0.le
  obtain ⟨L₁, H⟩ := H ha hθ hθa hb₀ hm
  refine ⟨L₁, fun L _ hL4 hL r ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H L hL4 hL r (star_staggeredHopping θ) (norm_staggeredHopping hθ.le)
    (β := fun _ ↦ (β : ℂ)) (fun _ ↦ Complex.conj_ofReal β) fun _ ↦ by
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hβ]
  obtain ⟨η, ψ, lam, p, z, h⟩ := hb.exists_isThermalFamily hT hC hb.isUnitaryLink
    (hypercubicSquares L D) (fun _ ↦ (β : ℂ)) (staggeredHopping θ) r ha hb₀0
  exact ⟨h1, h2 h (IsGaugeGibbs.isTorusReflectionPositive hb hC.le hT (fun g ↦ g.property.2) hL4
    ha.le hθ.le hβ hb₀0 h)⟩

end YangMills

end LGT

end
