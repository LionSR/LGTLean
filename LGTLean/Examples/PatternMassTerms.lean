/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternWallsUniform
import LGTLean.Examples.PatternVacua
import LGTLean.Models.YangMills.PatternMassSpace

/-!
# The staggered mass after the steps that remove the flux

The unitary operator `U` that transforms the Hamiltonian of massless staggered quarks at strong
coupling to the energies of the walls and small local terms
(`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`) is quasi-local. The staggered mass
is a sum of functions of the numbers of the fermions at the single vertices, of size `m N` each, so
`U` changes it by small local terms.

`LGT.YangMills.MatterSites.exists_mass_family`: **the terms `W_X` of the massless quarks and the
change of the mass are together a family `V_X` that satisfies the hypotheses on the interaction in
`LGT.PatternGap.exists_vacuum_transform`**: relative to the energies of the walls and of the mass it
has the size `η + σ + 3 σ (J/N) / (m N)`, if `W` has the size `η`, and `σ` is of the order
`r m N / (J/N)`, where `r` is the size of `U`. The mass is `g m` with a weight `g ≥ 1`, as in
`LGT.YangMills.MatterSites.IsSmallClass`; the labels contain the energies with `m`. The part
of `V` that is not invariant under the charge conjugation comes from the mass and is
smaller by the factor `g m N / (J/N)`.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

/-- A factor `M^(2 |X|)` costs `2 log M` of the exponential weight. -/
theorem HasWeight.pow_card_mul {𝔼 : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {c a : ℝ}
    {v : Finset 𝔼 → ℝ} {M : ℕ} (hM : 0 < M) (h : HasWeight c v a) :
    HasWeight (c - 2 * Real.log M) (fun X ↦ ((M : ℝ) ^ X.card) ^ 2 * v X) a := fun e ↦ by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) (h e)
  have h3 : ((M : ℝ) ^ X.card) ^ 2 = Real.exp (2 * Real.log M * X.card) := by
    rw [show 2 * Real.log M * X.card = ((X.card * 2 : ℕ) : ℝ) * Real.log M by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log hM0, pow_mul]
  rw [← mul_assoc, h3, ← Real.exp_add]
  ring_nf

end PatternGap

namespace YangMills

namespace MatterSites

variable {V E κ n : Type*} [Fintype n] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ} {J Ji Je m : ℝ} {c : V → Bool}
  {X : Finset (E ⊕ V)}

/-! ### The labels -/

/-- **The bounds relative to the energies with the mass.** The number of the fermions at each vertex
of `X` is determined by the energies up to at most `N + 1` values. -/
theorem hasEnergyColumn_massEnergy {J₂ v : ℝ} (hJ₂ : 0 ≤ J₂) (hv0 : 0 ≤ v)
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : HasEnergyColumn (patternEnergy Λ o u J Ji) (patternSupport Λ) J₂ X A v) :
    HasEnergyColumn (massEnergy Λ o u J Ji m c) (massSupport Λ) J₂ X A
      ((((Fintype.card n + 1 : ℕ) : ℝ) ^ X.card) ^ 2 * v) := by
  classical
  let ν : (E ⊕ V → κ × Finset n) → (X → Fin (Fintype.card n + 1)) := fun x s ↦
    ⟨(x s).2.card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hinl : ∀ x : E ⊕ V → κ × Finset n,
      energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X x ∘ Sum.inl =
        energyLabel (patternEnergy Λ o u J Ji) (patternSupport Λ) X x := fun x ↦ rfl
  refine (hA.relabel (ℓ := energyLabel (massEnergy Λ o u J Ji m c) (massSupport Λ) X) (ν := ν)
    (w' := fun l ↦ v * max (labelEnergy l) J₂) (fun x y h1 h2 ↦ ?_) (fun x y h1 _ ↦ ?_)
    (fun x ↦ ?_) fun l ↦ mul_nonneg hv0 (hJ₂.trans (le_max_right _ _))).mono fun l ↦ le_of_eq ?_
  · funext b
    rcases b with b | v
    · exact congrFun h1 b
    · rw [massLabel_inr, massLabel_inr]
      split_ifs with hv
      · have h3 : (x (.inr v)).2.card = (y (.inr v)).2.card :=
          congrArg Fin.val (congrFun h2 ⟨.inr v, hv⟩)
        rw [defect, defect, h3]
      · rfl
  · rw [← hinl, ← hinl, h1]
  · refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) hv0
    rw [labelEnergy_sum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have h1 : Fintype.card (X → Fin (Fintype.card n + 1)) = (Fintype.card n + 1) ^ X.card := by
      simp
    rw [h1]
    push_cast
    ring

/-- The bounds relative to the energies of the walls, with a smaller unit, from those relative to
the electric energies. -/
theorem hasEnergyColumn_patternEnergy_of_electric (hnn : ∀ f e k, 0 ≤ u f e k) (hJ : 0 ≤ J)
    (hJi : 0 ≤ Ji) {J₂ v : ℝ} (hJ₂ : 0 < J₂) (hJe : J₂ ≤ Je) (hv0 : 0 ≤ v)
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : HasEnergyColumn (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je X A v) :
    HasEnergyColumn (patternEnergy Λ o u J Ji) (patternSupport Λ) J₂ X A
      ((((Fintype.card n + 1 : ℕ) : ℝ) ^ X.card) ^ 2 * (v * (Je / J₂))) := by
  have hr := isWallRefinement (n := n) (Λ := Λ) (o := o) hnn hJ hJi
  have h1 : 1 ≤ Je / J₂ := (one_le_div hJ₂).2 hJe
  refine (hr.hasColumn hA (w' := fun l ↦ v * (Je / J₂) * max (labelEnergy l) J₂) (fun x ↦ ?_)
    fun l ↦ mul_nonneg (by positivity) (hJ₂.le.trans (le_max_right _ _))).mono
      fun l ↦ le_of_eq (by ring)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hv0
  · refine (hr.labelEnergy_le x).trans ((le_max_left _ J₂).trans ?_)
    exact le_mul_of_one_le_left (hJ₂.le.trans (le_max_right _ _)) h1
  · calc Je = Je / J₂ * J₂ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-! ### The mass -/

/-- The support of a link is in the class of the supports. -/
theorem hopSites_mem_linkSupports (e : E) : hopSites Λ e ∈ linkSupports Λ :=
  ⟨{e}, ⟨Finset.singleton_nonempty e, fun A _ ↦ by simp [em]⟩, by simp⟩

variable {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
  {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
  {q : V → Finset n → ℂ} {r : V ↪ ℕ}

/-- The identity is in the spaces of the supports. -/
theorem one_mem_massSpace (hC : C * star C = 1) (hX : X ∈ linkSupports Λ) :
    1 ∈ massSpace Λ o u J Ji q r 𝒲 C X := by
  let _ := rankOrder r
  refine mem_exchangeSpace_of_commute hC (Commute.one_right C)
    ((mem_symmetricSpace hX).2 ⟨one_mem _, fun b _ x y hxy ↦ ?_, fun U _ ↦ Commute.one_right U⟩)
  by_contra h0
  refine hxy ?_
  change ketL2 y x = 0
  rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (by rw [h1])]

variable [Nonempty n]

/-- **The interaction with the change of the mass** `M = g m`, relative to the energies with `m`. -/
theorem exists_mass_family (hE : IsPatternEnergy n o u J Ji Je)
    (h𝒲 : ∀ U ∈ 𝒲, IsNumberSymmetry o u U) (hC : IsConjugationOp o u C)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (hlink : ∀ v, ∃ e, v = Λ.src e ∨ v = Λ.dst e) (hm : 0 < m) {g M : ℝ} (hg : 1 ≤ g)
    (hM : M = g * m) {d : ℕ}
    (hd : ∀ s : E ⊕ V, (Finset.univ.filter fun e ↦ s ∈ hopSites Λ e).card ≤ d)
    {Sm : Finset (E ⊕ V) → Prop}
    (hS : IsSmallClass Λ o u J Ji c n (1 / (4 * (d + 1))) g m Sm)
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} {κ₀ c₁ ρ η : ℝ}
    (hc₁ : 0 ≤ c₁)
    (hU : IsQuasiLocal (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je
      (massSpace Λ o u J Ji q r 𝒲 C) c₁
        (κ₀ + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ) +
          2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ)) ρ U)
    {W : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {v : Finset (E ⊕ V) → ℝ}
    (hW : IsBoundedFamily (patternEnergy Λ o u J Ji) (patternSupport Λ) (J / Fintype.card n)
      (massSpace Λ o u J Ji q r 𝒲 C) W v) (hWs : ∀ X, IsSelfAdjoint (W X))
    (hWC : ∀ X, conj C (W X) = W X)
    (hWw : HasWeight (κ₀ + 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ)) v η) {σ : ℝ}
    (hσ : σ = ρ * (2 * d * Real.exp (c₁ * 3) * (M * Fintype.card n)) / (J / Fintype.card n))
    {Mop : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hMop : ∀ ψ x, Mop ψ x = ((∑ v, M * defect c v x : ℝ) : ℂ) * ψ x) :
    ∃ (Vt : Finset (E ⊕ V) →
        ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
      (vt : Finset (E ⊕ V) → ℝ),
      IsBoundedFamily (massEnergy Λ o u J Ji m c) (massSupport Λ) (J / Fintype.card n)
        (massSpace Λ o u J Ji q r 𝒲 C) Vt vt ∧ (∀ X, IsSelfAdjoint (Vt X)) ∧ Vt ∅ = 0 ∧
      (∀ X, Sm X → HasEnergyColumn (massEnergy Λ o u J Ji m c) (massSupport Λ)
        (J / Fintype.card n) X (Vt X - conj C (Vt X))
          (M * Fintype.card n / (J / Fintype.card n) * vt X)) ∧
      HasWeight κ₀ vt (η + σ + 3 * (σ * (J / Fintype.card n) / (M * Fintype.card n))) ∧
      U * Mop * star U + ∑ X, W X = Mop + ∑ X, Vt X := by
  classical
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hJ₂ := hE.div_pos
  have hJe : 0 < Je := hJ₂.trans_le hE.div_le_electric
  have hJi : 0 ≤ Ji := hJ₂.le.trans hE.div_le_idle
  have hM0 : 0 < M := by rw [hM]; exact mul_pos (one_pos.trans_le hg) hm
  have hmN : 0 < M * Fintype.card n := mul_pos hM0 hN
  have hnn : ∀ f e k, 0 ≤ u f e k := fun f e k ↦ by
    by_cases hk : k = o
    · rw [hk, hE.vacuum]
    · exact hJe.le.trans (hE.le_electric f e k hk)
  have hCC := Unitary.mem_iff.1 hC.mem_unitary
  have hspace := hE.isVacuumSpace (Λ := Λ) (q := q) (r := r) h𝒲 hC hc hconn hm
  have hdv : ∀ v : V, (Finset.univ.filter fun e ↦ (.inr v : E ⊕ V) ∈ hopSites Λ e).card ≤ d :=
    fun v ↦ hd _
  have hpair := hE.isVacuumPair (Λ := Λ) hc hm hg hdv hS
  have hexch := hC.isExchange (Λ := Λ) (q := q) (r := r) (𝒲 := 𝒲) (Sm := Sm) hE hc hm
    (zero_le_one.trans hg)
  -- the mass as a sum of terms on the links
  choose ℓ hℓ using hlink
  let S : V → Finset (E ⊕ V) := fun v ↦ hopSites Λ (ℓ v)
  have hvS : ∀ v, .inr v ∈ S v := fun v ↦ inr_mem_hopSites.2 (hℓ v)
  let g' : Finset (E ⊕ V) → (E ⊕ V → κ × Finset n) → ℝ := fun X x ↦
    ∑ v with S v = X, M * defect c v x
  have hg : ∀ X x, |g' X x| ≤ ∑ v with S v = X, M * Fintype.card n := fun X x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [abs_of_nonneg (mul_nonneg hM0.le (defect_nonneg v x))]
    exact mul_le_mul_of_nonneg_left (defect_le v x) hM0.le
  let Mt : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n) := fun X ↦ mulOp (g' X) _ (hg X)
  have hMa : ∀ X ψ x, Mt X ψ x = (g' X x : ℂ) * ψ x := fun X ψ x ↦ mulOp_apply _ _ _ _ _
  have hMsum : ∑ X, Mt X = Mop := by
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, hMop]
    simp only [hMa, ← Finset.sum_mul, ← Complex.ofReal_sum]
    rw [Finset.sum_fiberwise Finset.univ S]
  have hMs : ∀ X, IsSelfAdjoint (Mt X) := fun X ↦ isSelfAdjoint_mulOp _ _ _
  have hmem : ∀ X, Mt X ∈ massSpace Λ o u J Ji q r 𝒲 C X := fun X ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · have h1 := hspace.diagonal_mul X 1 (one_mem_massSpace hCC.2 hX) (Mt X)
        (fun l ↦ ((∑ v with S v = X, g * l (.inr v) : ℝ) : ℂ)) fun ψ x ↦ by
          rw [hMa]
          congr 2
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [massLabel_inr, ite_eq_left ((Finset.mem_filter.1 hv).2 ▸ hvS v), hM, mul_assoc]
      rwa [mul_one] at h1
    · have h1 : Mt X = 0 := by
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
        have h2 : g' X x = 0 := Finset.sum_eq_zero fun v hv ↦
          absurd ((Finset.mem_filter.1 hv).2 ▸ hopSites_mem_linkSupports (ℓ v)) hX
        rw [hMa, h2, Complex.ofReal_zero, zero_mul]; rfl
      rw [h1]
      exact Submodule.zero_mem _
  have hMn : ∀ X, ‖Mt X‖ ≤ ∑ v with S v = X, M * Fintype.card n := fun X ↦
    (LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _).trans
      (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hmN.le)).le
  have hMb : IsBoundedFamily (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je
      (massSpace Λ o u J Ji q r 𝒲 C) Mt
        fun X ↦ ∑ v with S v = X, M * Fintype.card n / Je := by
    refine ⟨hmem, fun X ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun X ↦ ?_⟩
    have h1 := hasEnergyColumn_of_const hJe (Finset.sum_nonneg fun _ _ ↦ hmN.le)
      (hasColumn_of_diagonal (X := X) (h₁ := patternEnergy Λ o u 0 Ji) (I := patternSupport Λ)
        (hMa X) (hMn X))
    rwa [Finset.sum_div] at h1
  have hcount : ∀ s, (Finset.univ.filter fun v ↦ s ∈ S v).card ≤ 2 * d := fun s ↦ by
    have h1 : (Finset.univ.filter fun v ↦ s ∈ S v) ⊆
        (Finset.univ.filter fun e ↦ s ∈ hopSites Λ e).biUnion fun e ↦ {Λ.src e, Λ.dst e} :=
      fun v hv ↦ Finset.mem_biUnion.2 ⟨ℓ v, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hv).2⟩, by simpa using hℓ v⟩
    have h2 := (Finset.card_le_card h1).trans
      (Finset.card_biUnion_le_card_mul _ _ 2 fun e _ ↦ Finset.card_le_two)
    have h3 := hd s
    omega
  have hMw := hasWeight_termFamily (s := S) (k := 3) (fun v ↦ Finset.card_le_three) hcount hc₁
    (div_nonneg hmN.le hJe.le)
  set α : ℝ := (2 * d : ℕ) * Real.exp (c₁ * (3 : ℕ)) * (M * Fintype.card n / Je) with hα
  have hα0 : 0 ≤ α := by positivity
  obtain ⟨W', w', hW', hW's, -, hW'w, hUM⟩ := hU ∅ Mt _ α hα0 hMb hMs
    (fun X hX ↦ absurd (Finset.empty_subset X) hX) hMw
  rw [hMsum] at hUM
  -- the bounds relative to the energies with the mass
  have hw'0 := hW'.nonneg
  have hv0 := hW.nonneg
  set P : Finset (E ⊕ V) → ℝ := fun X ↦ (((Fintype.card n + 1 : ℕ) : ℝ) ^ X.card) ^ 2 with hP
  have hP0 : ∀ X, 0 ≤ P X := fun X ↦ sq_nonneg _
  set J₂ := J / Fintype.card n with hJ₂def
  have hq0 : 0 ≤ Je / J₂ := by positivity
  let w₃ : Finset (E ⊕ V) → ℝ := fun X ↦ P X * (P X * (w' X * (Je / J₂)))
  have hw₃0 : ∀ X, 0 ≤ w₃ X := fun X ↦
    mul_nonneg (hP0 X) (mul_nonneg (hP0 X) (mul_nonneg (hw'0 X) hq0))
  have h1 : ∀ X, HasEnergyColumn (massEnergy Λ o u J Ji m c) (massSupport Λ) J₂ X (W X)
      (P X * v X) := fun X ↦ hasEnergyColumn_massEnergy hJ₂.le (hv0 X) (hW.column X)
  have h2 : ∀ X, HasEnergyColumn (massEnergy Λ o u J Ji m c) (massSupport Λ) J₂ X (W' X) (w₃ X) :=
    fun X ↦ hasEnergyColumn_massEnergy hJ₂.le (mul_nonneg (hP0 X) (mul_nonneg (hw'0 X) hq0))
      (hasEnergyColumn_patternEnergy_of_electric hnn hE.pos.le hJi hJ₂ hE.div_le_electric (hw'0 X)
        (hW'.column X))
  have hN1 : 0 < Fintype.card n + 1 := Nat.succ_pos _
  have h3 : HasWeight κ₀ (fun X ↦ P X * v X) η := by
    have h4 := hWw.pow_card_mul hN1
    rwa [add_sub_cancel_right] at h4
  have h4 : HasWeight κ₀ w₃ σ := by
    have h5 := ((hW'w.const_mul (r := Je / J₂) hq0).pow_card_mul hN1).pow_card_mul hN1
    rw [add_sub_cancel_right, add_sub_cancel_right] at h5
    refine fun e ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_)) ((h5 e).trans
      (le_of_eq ?_))
    · simp only [w₃, hP]; ring
    · rw [hσ, hα]; push_cast; field_simp
  have hmemV : ∀ X, W X + W' X ∈ massSpace Λ o u J Ji q r 𝒲 C X := fun X ↦
    Submodule.add_mem _ (hW.mem X) (hW'.mem X)
  have hq1 : 0 ≤ 3 * (J₂ / (M * Fintype.card n)) := by positivity
  refine ⟨fun X ↦ W X + W' X, fun X ↦ P X * v X + w₃ X + 3 * (J₂ / (M * Fintype.card n)) * w₃ X,
    ⟨hmemV, fun X ↦ ?_, fun X ↦ ?_⟩, fun X ↦ (hWs X).add (hW's X), ?_, fun X hX ↦ ?_, fun e ↦ ?_,
    ?_⟩
  · exact add_nonneg (add_nonneg (mul_nonneg (hP0 X) (hv0 X)) (hw₃0 X))
      (mul_nonneg hq1 (hw₃0 X))
  · refine (HasColumn.add (h1 X) (h2 X) fun _ ↦ zero_le_one).mono fun l ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hq1 (hw₃0 X)))
      (hJ₂.le.trans (le_max_right _ _))
  · refine hspace.eq_zero ∅ (fun h0 ↦ ?_) _ (hmemV ∅)
    obtain ⟨v, hv⟩ := supportVertices_nonempty h0
    exact Finset.notMem_empty _ (Finset.mem_filter.1 hv).2
  · have h5 : W X + W' X - conj C (W X + W' X) = W' X + (-1 : ℂ) • conj C (W' X) := by
      rw [conj_add, hWC, neg_one_smul]; abel
    rw [h5]
    have h6 := hexch.hasEnergyColumn hpair hJ₂ hX (hw₃0 X) (h2 X)
    refine (HasColumn.add (h2 X) (HasColumn.smul h6 (-1)) fun _ ↦ zero_le_one).mono fun l ↦ ?_
    rw [norm_neg, norm_one, one_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hJ₂.le.trans (le_max_right _ _))
    have h7 : M * Fintype.card n / J₂ * (3 * (J₂ / (M * Fintype.card n)) * w₃ X) = 3 * w₃ X := by
      field_simp
    have h8 : 0 ≤ M * Fintype.card n / J₂ * (P X * v X + w₃ X) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (hP0 X) (hv0 X)) (hw₃0 X))
    rw [mul_add, h7]
    linarith
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ ↦ ?_))
      ((((h3.add h4).add (h4.const_mul hq1)) e).trans (le_of_eq ?_))
    · ring
    · ring
  · rw [hUM, Finset.sum_add_distrib]
    abel

end MatterSites

end YangMills

end LGT

end
