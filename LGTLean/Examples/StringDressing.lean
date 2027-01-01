/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternWalls
import LGTLean.Examples.StringTerms
import LGTLean.Models.YangMills.StringVector
import LGTLean.Reduction.EnergyObservable
import LGTLean.Reduction.FalseVacuumTerms
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.ReferenceRecursion

/-!
# The dressed string of flux between two static charges

An open chain with staggered quarks of a large mass `M` at strong coupling has static charges at
`x < y`. `LGT.YangMills.MatterSites.exists_dressed_string`: **there is a state in the sector of
the static charges that is close to the bare string of flux between them for local observables, and
an eigenvector of the Hamiltonian up to local terms that are exponentially small in
`M / (a C(A))`.** The constants do not depend on the distance of the charges or on the length of
the chain.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.PatternGap LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {f : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {C ℓ : ι → ℝ} {A : ι}

/-- The states with all idle factors in their idle states. -/
def idleSpace (b : Module.Basis (Σ J, d J × d J) ℂ (Space D)) (L : ℕ) (o : Σ J, d J × d J) :
    Submodule ℂ (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) where
  carrier := {ψ | ∀ s, idleOp b o s ψ = ψ}
  zero_mem' := fun _ ↦ map_zero _
  add_mem' := fun hψ hφ s ↦ by rw [map_add, hψ s, hφ s]
  smul_mem' := fun r ψ hψ s ↦ by rw [map_smul, hψ s]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isClosed_idleSpace {L : ℕ} : IsClosed (idleSpace (n := n) b L o :
    Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n))) := by
  have h1 : (idleSpace (n := n) b L o :
      Set (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n))) =
      ⋂ s, {ψ | idleOp b o s ψ = ψ} := by
    ext ψ
    simp only [Set.mem_iInter]
    rfl
  rw [h1]
  exact isClosed_iInter fun s ↦ isClosed_eq (ContinuousLinearMap.continuous _) continuous_id

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The idle signs act by numbers. -/
theorem idleOp_apply {L : ℕ} (s : Fin L ⊕ Fin (L + 1))
    (ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n))
    (z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) :
    idleOp b o s ψ z = idleValue o ∅ s z * ψ z := by
  classical
  have hstar : star (idleOp (n := n) b o s) = idleOp b o s := ext_ketL2_apply fun x y ↦ by
    rw [star_ketL2_apply, idleOp_ketL2, idleOp_ketL2]
    change star (_ * ketL2 x y) = _ * ketL2 y x
    rw [ketL2_apply, ketL2_apply]
    by_cases h0 : x = y
    · subst h0
      rcases idleValue_cases o ∅ s x with h | h <;> rw [h] <;> simp
    · rw [ite_eq_right h0, ite_eq_right (Ne.symm h0), mul_zero, mul_zero, star_zero]
  rw [← inner_ketL2, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hstar, idleOp_ketL2, inner_smul_left, inner_ketL2]
  congr 1
  rcases idleValue_cases o ∅ s z with h | h <;> rw [h] <;> simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The idle factors of a state in the idle space. -/
theorem idle_of_mem_idleSpace {L : ℕ}
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (hψ : ψ ∈ idleSpace b L o) {z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n}
    (hz : ψ z ≠ 0) : (∀ e, (z (.inl e)).2 = ∅) ∧ ∀ v, (z (.inr v)).1 = o := by
  have h1 : ∀ s, idleValue o (∅ : Finset n) s z = 1 := fun s ↦ by
    have h2 := congrArg (fun φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) ↦
      φ z) (hψ s)
    simp only [idleOp_apply] at h2
    exact (mul_eq_right₀ hz).1 h2
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · by_contra h
    have h2 := h1 (.inl e)
    simp only [idleValue, Sum.elim_inl] at h2
    rw [ite_eq_right h] at h2
    norm_num at h2
  · by_contra h
    have h2 := h1 (.inr v)
    simp only [idleValue, Sum.elim_inr] at h2
    rw [ite_eq_right h] at h2
    norm_num at h2

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem mem_idleSpace {L : ℕ}
    {ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (h : ∀ z, ψ z ≠ 0 → (∀ e, (z (.inl e)).2 = ∅) ∧ ∀ v, (z (.inr v)).1 = o) :
    ψ ∈ idleSpace b L o := fun s ↦ lp.ext (funext fun z ↦ by
  rw [idleOp_apply]
  by_cases hz : ψ z = 0
  · rw [hz, mul_zero]
  · have h1 : idleValue o (∅ : Finset n) s z = 1 := by
      rcases s with e | v
      · exact ite_eq_left ((h z hz).1 e)
      · exact ite_eq_left ((h z hz).2 v)
    rw [h1, one_mul])

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
include hU hl hr in
/-- The gauge transformations commute with the idle signs. -/
theorem commute_gaugeL2_idleOp {L : ℕ} (g : Fin (L + 1) → G) (s : Fin L ⊕ Fin (L + 1)) :
    Commute (gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) g)
      (idleOp b o s) := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  refine ext_ketL2_apply fun z w ↦ ?_
  change gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) g
    (idleOp b o s (ketL2 w)) z = idleOp b o s (gaugeL2 b (FermionFock.basis n) (chain L)
      (fun _ ↦ FermionFock.matter D) g (ketL2 w)) z
  rw [idleOp_ketL2, map_smul, idleOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) g
      (ketL2 w) z = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [idleValue_eq_of_gaugeL2_ne_zero hl hr hM o ∅ g h0 s]

/-! ### The parameters -/

/-- **The parameters of the chain**: `L` links, static charges at `x < y ≤ L`, the electric coupling
`a`, the mass `M`, hopping amplitudes at most `θ`, and the least electric energy `a c` of a link. -/
structure IsStringCoupling (L x y : ℕ) (a M θ c : ℝ) (t : Fin L → ℂ) : Prop where
  lt : x < y
  le : y ≤ L
  coupling_pos : 0 < a
  gap_pos : 0 < c
  le_mass : a * c / 4 ≤ M
  hop : ∀ e, ‖t e‖ ≤ θ

/-- The number of sites of the sets that are small for the string: `⌊2 M / (3 a C(A))⌋`. -/
def stringSize (a M CA : ℝ) : ℕ := ⌊2 * M / (3 * (a * CA))⌋₊

/-- The weight of the electric energy of the string. -/
def stringScale (a M CA c : ℝ) : ℝ :=
  max (max 1 (a * CA / (a * c / 4))) (a * CA * stringSize a M CA / (a * c / 4))

/-- **The energies above the string** with these parameters. -/
abbrev dressingEnergy {L : ℕ} (C ℓ : ι → ℝ) (σ : Fin (L + 1) → Bool) (o : Σ J, d J × d J) (A : ι)
    (x y : ℕ) (a M c : ℝ) :
    StringPart L → (Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) → ℝ :=
  stringEnergy C ℓ (quarkDefect σ) o ∅ A x y a M (a * c / 4) (stringScale a M (C A) c)

variable (R b) in
/-- The local operators on the sector of the string. -/
abbrev dressingSpace {L : ℕ} (C ℓ : ι → ℝ) (σ : Fin (L + 1) → Bool) (o : Σ J, d J × d J) (A : ι)
    (x y : ℕ) (a M c : ℝ) (u u' : d A → ℂ) (r : Fin (L + 1) ↪ ℕ) :
    Finset (Fin L ⊕ Fin (L + 1)) →
      Submodule ℂ (ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
        ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) :=
  sectorSpace (symmetricSpace (dressingEnergy C ℓ σ o A x y a M c) stringSupport
    (vertexParity (E := Fin L) (κ := Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅)
    (rankRel (Fin L) r) (stringSupports L x y) (stringSymmetries b L o))
    (sectorProjection R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) x y u u')

include hU hl hr in
/-- **The conditions of the general theorem hold for the string of staggered quarks.** -/
theorem isReference_dressing [Nonempty n] (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hdet : ∀ g, (D g).det = 1) {c : ℝ} {K : ℕ} (hℓ : IsIrrepLabel b C ℓ o.1 c K) (hAO : A ≠ o.1)
    {L x y : ℕ} {a M θ : ℝ} {t : Fin L → ℂ} (h : IsStringCoupling L x y a M θ c t)
    (σ : Fin (L + 1) → Bool) (r : Fin (L + 1) ↪ ℕ) {u u' : d A → ℂ} (hu : u ≠ 0) (hu' : u' ≠ 0)
    {q : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n}
    (hq : IsStringReference (quarkDefect σ) o ∅ A x y q)
    {Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)} (hΩ : ‖Ω‖ = 1)
    (hΩs : IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y u u' Ω)
    (hΩq : ∀ z, Ω z ≠ 0 → IsStringReference (quarkDefect σ) o ∅ A x y z) :
    IsReference (stringWeight (stringScale a M (C A) c)) (dressingEnergy C ℓ σ o A x y a M c)
      stringSupport (a * c / 4) q
      (fun X ↦ 3 * (a * C A) * X.card ≤ 2 * M ∧
        a * C A * X.card ≤ a * c / 4 * stringScale a M (C A) c)
      (dressingSpace R b C ℓ σ o A x y a M c u u' r)
      (sectorProjection R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) x y u u') Ω := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have hJ : 0 < a * c / 4 := by have := h.coupling_pos; have := h.gap_pos; positivity
  have hdiag : ∀ s, ∀ z w : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n,
      idleOp b o s (ketL2 w) z ≠ 0 → z = w := fun s z w hzw ↦ by
    by_contra h0
    refine hzw ?_
    rw [idleOp_ketL2]
    change _ * ketL2 w z = 0
    rw [ketL2_apply, ite_eq_right h0, mul_zero]
  refine isReference_string (μ := quarkVacuum n σ) hl hr hM hb hO hu hu' h.lt h.le hAO
    (fun v g ↦ charge_quarkVacuum hdet σ v g) hℓ.energy_vacuum hℓ.vacuum hℓ.le_energy
    (fun K hK ↦ ?_) h.coupling_pos hJ h.le_mass ((le_max_left _ _).trans (le_max_left _ _))
    eq_quarkVacuum quarkDefect_nonneg one_le_quarkDefect
    (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) hq (fun _ _ _ ↦ rfl)
    (isOddOrder_rankRel r _ _) hΩ hΩs
    (fun z hz s ↦ (hΩq z hz).stringEnergy_eq hq s) ?_ ?_ ?_
  · have := mul_le_mul_of_nonneg_left (hℓ.le K hK) h.coupling_pos.le
    linarith
  · rintro _ ⟨v, g, rfl⟩
    exact .inl ⟨_, rfl⟩
  · rintro _ (⟨g, rfl⟩ | ⟨s, rfl⟩)
    · have h1 : gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) 1 = 1 := by
        rw [gaugeL2, map_one, Units.val_one, extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
      rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr hM,
        ← gaugeL2_mul hl hr hM, ← gaugeL2_mul hl hr hM, inv_mul_cancel, mul_inv_cancel, h1]
      exact ⟨rfl, rfl⟩
    · exact (isEnergySymmetry_idleOp (u := fun _ _ _ ↦ 0) s).mem_unitary
  · rintro _ (⟨g, rfl⟩ | ⟨s, rfl⟩) s' z w hzw
    · have h2 := sameSector_of_gaugeL2_ne_zero (δ := quarkDefect σ) hl hr hM hb
        (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) g hzw
      exact stringEnergy_congr s' (fun e _ _ ↦ h2.link e) (fun v _ ↦ h2.matter v)
        (fun e _ ↦ h2.idle e) fun v _ ↦ h2.site v
    · rw [hdiag s z w hzw]

/-! ### The change of local observables -/

/-- **The mean of a local observable in a transformed reference state** differs from that in the
reference by its size times that of the transformation. -/
theorem norm_inner_sub_le_of_isQuasiLocal {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B]
    {ω : B → ℝ} {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {q : 𝔼 → κ} {J : ℝ}
    {Sm : Finset 𝔼 → Prop} {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    {Q : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Ω : ConfigL2 𝔼 κ} (hR : IsReference ω h I J q Sm 𝒞 Q Ω)
    (hJ : 0 < J) (hqJ : ∀ X, labelEnergy (energyLabel h I X q) ≤ J * X.card)
    {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hU : star U * U = 1) {c c' ρ : ℝ} (hc' : 1 ≤ c')
    (hρ : 0 ≤ ρ) (hQ : IsQuasiLocal h I J 𝒞 c c' ρ U) {Y : Finset 𝔼} (hY : Y.Nonempty)
    {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hT : T ∈ 𝒞 Y) (hTs : IsSelfAdjoint T) {β : ℝ}
    (hβ : 0 ≤ β) (hTβ : HasColumn (energyLabel h I Y) 1 T fun _ ↦ β) :
    ‖⟪star U Ω, T (star U Ω)⟫_ℂ - ⟪Ω, T Ω⟫_ℂ‖ ≤ 2 * ρ * Real.exp (c * Y.card) * β := by
  classical
  let W : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun X ↦ if X = Y then T else 0
  let w : Finset 𝔼 → ℝ := fun X ↦ if X = Y then β / J else 0
  have hWsum : ∑ X, W X = T := by simp [W]
  have h1 : IsBoundedFamily h I J 𝒞 W w := by
    refine ⟨fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_⟩
    · by_cases hX : X = Y
      · simp only [W, ite_eq_left hX]; exact hX ▸ hT
      · simp only [W, ite_eq_right hX]; exact Submodule.zero_mem _
    · simp only [w]; split_ifs <;> positivity
    · by_cases hX : X = Y
      · simp only [W, w, ite_eq_left hX]
        rw [hX]
        exact hasEnergyColumn_of_const hJ hβ hTβ
      · simp only [W, w, ite_eq_right hX]
        exact HasColumn.zero fun l ↦ by simp
  have h2 : HasWeight c w (Real.exp (c * Y.card) * (β / J)) := fun e ↦ by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun X _ _ ↦ mul_nonneg (Real.exp_pos _).le (h1.nonneg X)).trans (le_of_eq ?_)
    simp [w]
  obtain ⟨W', w', hW', -, hW'0, hw', heq⟩ := hQ Y W w _ (by positivity) h1
    (fun X ↦ by simp only [W]; split_ifs; exacts [hTs, .zero _])
    (fun X hX ↦ ite_eq_right fun h ↦ hX (by rw [h])) h2
  rw [hWsum] at heq
  have h3 : ⟪star U Ω, T (star U Ω)⟫_ℂ = ⟪Ω, (U * T * star U) Ω⟫_ℂ := by
    change _ = ⟪Ω, U (T (star U Ω))⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨e, he⟩ := hY
  have h4 : ∀ X, ‖W' X Ω‖ ≤ if e ∈ X then 2 * J * (Real.exp (c' * X.card) * w' X) else 0 :=
    fun X ↦ by
      by_cases hX : Y ⊆ X
      swap
      · rw [hW'0 X hX]
        change ‖(0 : ConfigL2 𝔼 κ)‖ ≤ _
        rw [norm_zero]
        split_ifs
        exacts [mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hW'.nonneg X)), le_rfl]
      rw [ite_eq_left (hX he)]
      have h5 : W' X Ω = (W' X * vacCut h I q X) Ω := by
        change _ = W' X (vacCut h I q X Ω)
        rw [hR.vacCut_state]
      have h6 := HasColumn.norm_mul_labelCut_le (hW'.column X) (energyLabel h I X q)
      have h7 : max (labelEnergy (energyLabel h I X q)) J ≤ 2 * J * Real.exp (c' * X.card) := by
        have h8 : (1 : ℝ) + X.card ≤ Real.exp (c' * X.card) := by
          have h9 := Real.add_one_le_exp (c' * X.card)
          nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
        have h10 := hqJ X
        have h11 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        refine max_le ?_ ?_ <;> nlinarith [mul_le_mul_of_nonneg_left h8 hJ.le]
      rw [h5]
      calc ‖(W' X * vacCut h I q X) Ω‖ ≤ ‖W' X * vacCut h I q X‖ * ‖Ω‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ w' X * max (labelEnergy (energyLabel h I X q)) J := by
            rw [hR.norm_state, mul_one]; exact h6
        _ ≤ w' X * (2 * J * Real.exp (c' * X.card)) :=
            mul_le_mul_of_nonneg_left h7 (hW'.nonneg X)
        _ = _ := by ring
  have h5 : ⟪star U Ω, T (star U Ω)⟫_ℂ - ⟪Ω, T Ω⟫_ℂ = ⟪Ω, ∑ X, W' X Ω⟫_ℂ := by
    rw [h3, heq, ← inner_sub_right]
    congr 1
    change T Ω + (∑ X, W' X) Ω - T Ω = _
    rw [add_sub_cancel_left, _root_.sum_apply]
  rw [h5]
  calc ‖⟪Ω, ∑ X, W' X Ω⟫_ℂ‖ ≤ ‖Ω‖ * ‖∑ X, W' X Ω‖ := norm_inner_le_norm _ _
    _ ≤ ∑ X, ‖W' X Ω‖ := by rw [hR.norm_state, one_mul]; exact norm_sum_le _ _
    _ ≤ ∑ X, if e ∈ X then 2 * J * (Real.exp (c' * X.card) * w' X) else 0 :=
        Finset.sum_le_sum fun X _ ↦ h4 X
    _ = 2 * J * ∑ X with e ∈ X, Real.exp (c' * X.card) * w' X := by
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ 2 * J * (ρ * (Real.exp (c * Y.card) * (β / J))) :=
        mul_le_mul_of_nonneg_left (hw' e) (by positivity)
    _ = _ := by field_simp

/-! ### The dressed string -/

theorem intervalSites_nonempty_of_mem {L x y : ℕ} {Y : Finset (Fin L ⊕ Fin (L + 1))}
    (hY : Y ∈ stringSupports L x y) : Y.Nonempty := by
  obtain ⟨i, j, hij, hj, -, -, rfl⟩ := hY
  exact ⟨.inl ⟨i, by omega⟩, inl_mem_intervalSites.2 ⟨le_rfl, hij⟩⟩

include hU hl hr in
/-- **The dressed string.** There are constants `x₀ > 0` and `C₁`, which depend only on the number
of colours, with the following property. Let `θ ≤ x₀ a c`, where `a c` is the least electric energy
of a link, and let `Ω` be a unit vector of the sector of the static charges with the representations
of the bare string and without quarks. Then there is a unit vector `Φ` in the sector such that

* `H Φ = E Φ + (D' + W) Φ`, where `W` is as small as one wants, and
  `‖[D', B]‖ ≤ C₁ θ e^{-n₀} |Z| ‖B‖` for every operator `B` that commutes with all local operators
  of the sector on the sets that do not meet `Z`, with `n₀ = ⌊2 M / (3 a C(A))⌋`;
* the means of a self-adjoint local operator `B` of the sector on `Y` in `Φ` and in `Ω` differ by at
  most `C₁ (θ / (a c)) e^{8 |Y|}` times the column bound of `B`.

No bound depends on the distance of the static charges or on the length of the chain. -/
theorem exists_dressed_string [Nonempty n] (hb : IsIrrepBasis R b) (hO : IsTrivialIrrep R o.1)
    (hdet : ∀ g, (D g).det = 1) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) {c : ℝ}
    (hℓ : IsIrrepLabel b C ℓ o.1 c (2 * Fintype.card n ^ 2)) (hAO : A ≠ o.1) :
    ∃ x₀ C₁ : ℝ, 0 < x₀ ∧ 0 ≤ C₁ ∧ ∀ {L x y : ℕ} {a M θ : ℝ} {t : Fin L → ℂ},
      IsStringCoupling L x y a M θ c t → θ ≤ x₀ * (a * c) → ∀ (σ : Fin (L + 1) → Bool)
      (r : Fin (L + 1) ↪ ℕ) {u u' : d A → ℂ}, u ≠ 0 → u' ≠ 0 →
      ∀ {Ω : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}, ‖Ω‖ = 1 →
      IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y u u' Ω →
      (∀ z, Ω z ≠ 0 → IsStringReference (quarkDefect σ) o ∅ A x y z) → ∀ η : ℝ, 0 < η →
      ∃ (Φ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n))
        (D' W : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
          ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)) (E₀ : ℝ),
        ‖Φ‖ = 1 ∧
        IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y u u' Φ ∧
        Φ ∈ idleSpace b L o ∧ IsSelfAdjoint D' ∧ ‖W‖ ≤ η ∧
        (∀ z, MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
          (fun v ν ↦ M * quarkDefect σ v ν) z * Φ z + (∑ e, stringHop b t r e) Φ z =
            E₀ * Φ z + (D' + W) Φ z) ∧
        (∀ Z B, (∀ X, ¬(X ∩ Z).Nonempty →
          ∀ T ∈ dressingSpace R b C ℓ σ o A x y a M c u u' r X, Commute T B) →
            ‖D' * B - B * D'‖ ≤
              C₁ * θ * Real.exp (-(stringSize a M (C A) : ℝ)) * Z.card * ‖B‖) ∧
        ∀ Y ∈ stringSupports L x y, ∀ B ∈ dressingSpace R b C ℓ σ o A x y a M c u u' r Y,
          IsSelfAdjoint B → ∀ β, 0 ≤ β →
          HasColumn (energyLabel (dressingEnergy C ℓ σ o A x y a M c) stringSupport Y) 1 B
            (fun _ ↦ β) →
          ‖⟪Φ, B Φ⟫_ℂ - ⟪Ω, B Ω⟫_ℂ‖ ≤ C₁ * (θ / (a * c)) * Real.exp (8 * Y.card) * β := by
  classical
  obtain ⟨a₀, C₀, ha₀, hC₀, H⟩ := exists_referenceState (κ₀ := 8) (by norm_num)
  set N : ℝ := hopReach (Fintype.card n) * (2 * (Fintype.card n : ℝ) ^ 2) with hN
  have hN0 : 0 ≤ N := by positivity
  set K : ℝ := 7 * Real.exp (8 * 11) * N with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨a₀ / (4 * (K + 1)), (2 * ((1 + C₀ * a₀) * C₀) * K) + 8 * C₀ * K, by positivity,
    by positivity, ?_⟩
  intro L x y a M θ t h hθ σ r u u' hu hu' Ω hΩ hΩs hΩq η hη
  have ha := h.coupling_pos
  have hc := h.gap_pos
  have hac : 0 < a * c := mul_pos ha hc
  set J : ℝ := a * c / 4 with hJdef
  have hJ : 0 < J := by positivity
  have hθ0 : 0 ≤ θ := by
    have := h.lt
    have := h.le
    exact (norm_nonneg _).trans (h.hop ⟨x, by omega⟩)
  -- a configuration of the bare string
  obtain ⟨q, hq0⟩ : ∃ q, Ω q ≠ 0 := by
    by_contra! h0
    have h1 : Ω = 0 := lp.ext (funext h0)
    rw [h1, norm_zero] at hΩ
    exact zero_ne_one hΩ
  have hq := hΩq q hq0
  have hR := isReference_dressing hU hl hr hb hO hdet hℓ hAO h σ r hu hu' hq hΩ hΩs hΩq
  set Q := sectorProjection R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) x y u u'
    with hQdef
  set en := dressingEnergy (n := n) C ℓ σ o A x y a M c with hen
  set 𝒞 := dressingSpace (n := n) R b C ℓ σ o A x y a M c u u' r with h𝒞
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).unitary
  have hCA : 0 < a * C A := mul_pos ha ((by positivity : 0 < c / 4).trans_le
    ((hℓ.le A hAO).trans (hℓ.le_energy A)))
  set S := stringScale a M (C A) c with hS
  have hS1 : 1 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hS0 : 0 < S := one_pos.trans_le hS1
  have hSJ : a * C A ≤ J * S := by
    have h1 : a * C A / J ≤ S := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ hJ] at h1
    linarith
  have hSn : a * C A * stringSize a M (C A) ≤ J * S := by
    have h1 : a * C A * stringSize a M (C A) / J ≤ S := le_max_right _ _
    rw [div_le_iff₀ hJ] at h1
    linarith
  -- the hopping terms
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  have hQn : ‖Q‖ ≤ 1 := Submodule.starProjection_norm_le _
  have hQh : ∀ s z w, Q (ketL2 w) z ≠ 0 → en s z = en s w := fun s z w ↦
    stringEnergy_eq_of_sectorProjection_ne_zero hl hr hM hb
      (fun v g ν ν' hν ↦ quarkDefect_eq_of_charge σ v g ν ν' hν) s
  have hTmem : ∀ e, stringHop b t r e ∈ symmetricSpace en stringSupport
      (vertexParity (E := Fin L) (κ := Σ J, d J × d J) (fockSign (Fin (L + 1)) n) ∅)
      (rankRel (Fin L) r) (stringSupports L x y) (stringSymmetries b L o) (hopSupport L x y e) :=
    fun e ↦ stringHop_mem_symmetricSpace hU hUl r hl hr e
  have hTQ : ∀ e, Commute Q (stringHop b t r e) := fun e ↦
    commute_sectorProjection hl hr hM fun v g ↦
      ((mem_symmetricSpace (hopSupport_mem_stringSupports x y e)).1 (hTmem e)).2.2 _ (.inl ⟨_, rfl⟩)
  have hTs : ∀ e, IsSelfAdjoint (stringHop b t r e) := fun e ↦
    (MatterLattice.isFermionMatter_fock_lattice (V := Fin (L + 1)) hU).isSelfAdjoint hUl r _
  have hQs : IsSelfAdjoint Q := isSelfAdjoint_starProjection _
  let V : Finset (Fin L ⊕ Fin (L + 1)) →
      ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
        ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) :=
    fun X ↦ ∑ e with hopSupport L x y e = X, stringHop b t r e * Q
  have hVsum : ∑ X, V X = (∑ e, stringHop b t r e) * Q := by
    rw [Finset.sum_fiberwise Finset.univ (hopSupport L x y), Finset.sum_mul]
  have hV : IsBoundedFamily en stringSupport J 𝒞 V
      fun X ↦ ∑ e with hopSupport L x y e = X, N * θ / J := by
    refine ⟨fun X ↦ Submodule.sum_mem _ fun e he ↦ ?_,
      fun X ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun X ↦ ?_⟩
    · rw [← (Finset.mem_filter.1 he).2]
      exact mul_mem_sectorSpace (hTmem e)
    · have h1 := HasColumn.sum (ℓ := energyLabel en stringSupport X) (g := 1)
        (V := fun e ↦ stringHop b t r e * Q) (W := fun _ _ ↦ N * θ) (fun _ ↦ zero_le_one)
        (Finset.univ.filter fun e ↦ hopSupport L x y e = X) fun e he ↦ by
          have h2 := (hasColumn_hop (θ := θ) (σ := σ) (A := A) (x := x) (y := y) (a := a) (M := M)
            (J := J) (W := S) hU hUl r hℓ hO.subsingleton hc h.hop ha hCA hS0 e (X := X)
            ((Finset.mem_filter.1 he).2 ▸ hopSites_subset_hopSupport x y e)).2
          refine hasColumn_mul_sector hQn hQh (h2.mono fun _ ↦ le_of_eq ?_)
          rw [hN]; ring
      have h3 := hasEnergyColumn_of_const hJ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1
      rwa [Finset.sum_div] at h3
  have hVs : ∀ X, IsSelfAdjoint (V X) := fun X ↦ by
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [star_mul, hQs.star_eq, (hTs e).star_eq, (hTQ e).eq]
  set α : ℝ := K * (θ / J) with hα
  have hα0 : 0 ≤ α := by positivity
  have hw := hasWeight_termFamily (s := hopSupport L x y) (k := 11) (d := 7)
    (card_hopSupport_le x y) (card_filter_mem_hopSupport_le x y) (c := 8) (v := N * θ / J)
    (by norm_num) (by positivity)
  have hw' : HasWeight 8 (fun X ↦ ∑ e with hopSupport L x y e = X, N * θ / J) α :=
    hw.mono hV.nonneg le_rfl (le_of_eq (by rw [hα, hK]; push_cast; ring))
  have hαa : α ≤ a₀ := by
    have h1 : θ / J ≤ a₀ / (K + 1) := by
      rw [div_le_iff₀ hJ]
      refine hθ.trans (le_of_eq ?_)
      rw [hJdef]; field_simp
    calc α ≤ (K + 1) * (a₀ / (K + 1)) := by
          rw [hα]
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = a₀ := by field_simp
  have hlink : ∀ X : Finset (Fin L ⊕ Fin (L + 1)),
      ((Finset.univ.filter fun e : Fin L ↦ .inl e ∈ X).card : ℝ) ≤ X.card := fun X ↦ by
    exact_mod_cast Finset.card_le_card_of_injOn Sum.inl (fun e he ↦ (Finset.mem_filter.1 he).2)
      Sum.inl_injective.injOn
  have hqJ : ∀ X, labelEnergy (energyLabel en stringSupport X q) ≤ J * X.card := fun X ↦ by
    refine labelEnergy_reference_le hℓ.energy_vacuum hℓ.vacuum hCA.le hS0 hq ?_
    calc a * C A * ((Finset.univ.filter fun e : Fin L ↦ .inl e ∈ X).card : ℝ)
        ≤ J * S * X.card := mul_le_mul hSJ (hlink X) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hsize : (stringSize a M (C A) : ℝ) * (3 * (a * C A)) ≤ 2 * M := by
    have hM0 : 0 ≤ M := hJ.le.trans h.le_mass
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  obtain ⟨U, W, E₀, Gt, hUu, hUF, hGt, hGs, hGw, hW, heq, hQl, hNl⟩ := H (n := stringSize a M (C A))
    hJ (fun s ↦ by
      rcases s with ⟨e, t⟩ | v | s
      exacts [Finset.singleton_nonempty _, Finset.singleton_nonempty _,
        Finset.singleton_nonempty _]) hR hV hVs hw' hα0 hαa hη hqJ (fun X hX ↦ by
      have h1 : (X.card : ℝ) ≤ stringSize a M (C A) := by exact_mod_cast hX.le
      constructor
      · calc 3 * (a * C A) * X.card ≤ 3 * (a * C A) * stringSize a M (C A) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 2 * M := by linarith
      · exact (mul_le_mul_of_nonneg_left h1 hCA.le).trans hSn)
  have hUU := Unitary.mem_iff.1 hUu
  set Φ := star U Ω with hΦ
  -- the sector and the idle factors
  have hQT : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ stringSector R b (FermionFock.basis n)
      (fun _ ↦ FermionFock.matter D) x y u u', T ψ ∈ stringSector R b (FermionFock.basis n)
        (fun _ ↦ FermionFock.matter D) x y u u' := fun X T hT ψ _ ↦ by
    have h1 := DFunLike.congr_fun (hR.unit_mul X T hT) ψ
    exact Submodule.starProjection_eq_self_iff.1 h1
  have hΦs := star_apply_mem_of_forall hR.star_mem hUF isClosed_stringSector hQT Ω hΩs
  have hQidle : ∀ s, Commute (idleOp b o s) Q := fun s ↦
    (commute_sectorProjection hl hr hM fun v g ↦ commute_gaugeL2_idleOp hU hl hr _ s).symm
  have hidleT : ∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ idleSpace b L o, T ψ ∈ idleSpace b L o :=
    fun X T hT ψ hψ s ↦ by
      have h1 : Commute (idleOp b o s) T := by
        refine sectorSpace_induction (S := {T | idleOp b o s * T = T * idleOp b o s})
          (isClosed_eq (by fun_prop) (by fun_prop)) (fun B hB ↦ ?_) hT
        refine Commute.mul_right ?_ (hQidle s)
        by_cases hX : X ∈ stringSupports L x y
        · exact ((mem_symmetricSpace hX).1 hB).2.2 _ (.inr ⟨s, rfl⟩)
        · rw [eq_zero_of_mem_symmetricSpace hX hB]
          exact Commute.zero_right _
      exact (DFunLike.congr_fun h1.eq ψ).trans (congrArg T (hψ s))
  have hΩi : Ω ∈ idleSpace b L o := mem_idleSpace fun z hz ↦ ⟨(hΩq z hz).idle, (hΩq z hz).site⟩
  have hΦi := star_apply_mem_of_forall hR.star_mem hUF isClosed_idleSpace hidleT Ω hΩi
  have hΦ1 : ‖Φ‖ = 1 := by
    have h1 : ⟪star U Ω, star U Ω⟫_ℂ = ⟪Ω, Ω⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint]
      exact congrArg _ (DFunLike.congr_fun hUU.2 Ω)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hΩ] at h1
    have h2 : ‖star U Ω‖ ^ 2 = 1 ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2
  have hQΦ : Q Φ = Φ := Submodule.starProjection_eq_self_iff.2 hΦs
  have hU1 : ‖U‖ ≤ 1 := by
    have h1 := CStarRing.norm_star_mul_self (x := U)
    rw [hUU.1] at h1
    have h2 : ‖(1 : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n) →L[ℂ]
        ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg U]
  have hαJ : α * J = K * θ := by rw [hα]; field_simp
  refine ⟨Φ, star U * (∑ X, Gt X) * U, star U * W * U, E₀, hΦ1, hΦs, hΦi, ?_, ?_, fun z ↦ ?_,
    fun Z B hB ↦ ?_, fun Y hY B hB hBs β hβ hBβ ↦ ?_⟩
  · have h1 : IsSelfAdjoint (∑ X, Gt X) := isSelfAdjoint_sum _ fun X _ ↦ hGs X
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, h1.star_eq, mul_assoc]
  · have h1 : ‖star U‖ ≤ 1 := (norm_star U).trans_le hU1
    calc ‖star U * W * U‖ ≤ ‖star U‖ * ‖W‖ * ‖U‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * η * 1 := by gcongr
      _ = η := by ring
  · -- the eigenvalue equation
    have h1 := heq z
    have h2 : (∑ X, V X) Φ = (∑ e, stringHop b t r e) Φ := by
      rw [hVsum]
      change (∑ e, stringHop b t r e) (Q Φ) = _
      rw [hQΦ]
    have h3 : star U * (∑ X, Gt X + W) * U = star U * (∑ X, Gt X) * U + star U * W * U := by
      rw [mul_add, add_mul]
    rw [h2, h3] at h1
    rw [← h1]
    congr 1
    by_cases hz : Φ z = 0
    · rw [hz, mul_zero, mul_zero]
    · obtain ⟨h4, h5⟩ := idle_of_mem_idleSpace hΦi hz
      rw [hen, sum_stringEnergy hS0.ne' h4 h5]
      rfl
  · -- the commutators
    have h2 : (8 : ℝ) / 8 * stringSize a M (C A) = stringSize a M (C A) := by ring
    rw [show (3 * 8 / 8 : ℝ) = 3 by norm_num, h2] at hGw
    have h1 := (hNl 3 (by norm_num) (by norm_num)).norm_commutator_le (by norm_num) (by norm_num)
      (by positivity) hGt hGs hGw hB
    rw [star_star] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _)) (norm_nonneg _))
    have h3 : C₀ * α ≤ C₀ * a₀ := mul_le_mul_of_nonneg_left hαa hC₀
    have hX := (Real.exp_pos (-(stringSize a M (C A) : ℝ))).le
    calc 2 * ((1 + C₀ * α) * (C₀ * α * J * Real.exp (-(stringSize a M (C A) : ℝ))))
        = 2 * ((1 + C₀ * α) * C₀) * (α * J) * Real.exp (-(stringSize a M (C A) : ℝ)) := by ring
      _ = 2 * ((1 + C₀ * α) * C₀) * (K * θ) * Real.exp (-(stringSize a M (C A) : ℝ)) := by rw [hαJ]
      _ ≤ 2 * ((1 + C₀ * a₀) * C₀) * (K * θ) * Real.exp (-(stringSize a M (C A) : ℝ)) := by gcongr
      _ = 2 * ((1 + C₀ * a₀) * C₀) * K * θ * Real.exp (-(stringSize a M (C A) : ℝ)) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · -- the observables
    have h1 := norm_inner_sub_le_of_isQuasiLocal hR hJ hqJ hUU.1 (by norm_num) (by positivity) hQl
      (intervalSites_nonempty_of_mem hY) hB hBs hβ hBβ
    refine h1.trans ?_
    have h2 : 2 * (C₀ * α) = 8 * C₀ * K * (θ / (a * c)) := by
      rw [hα, hJdef]; field_simp; ring
    rw [h2]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end MatterSites

end YangMills

end LGT

end
