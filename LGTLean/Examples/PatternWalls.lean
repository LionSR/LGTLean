/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternCreators
import LGTLean.Models.YangMills.FermionThermal
import LGTLean.Models.YangMills.FluxReach
import LGTLean.Reduction.FluxWalls

/-!
# Massless quarks at strong coupling: from the flux to the walls

Consider the Hamiltonian `H = Σ_e a_e E_e² + Σ_i t_i` of a compact gauge group with one species of
massless fermions, `N` states of colour, with the hopping terms and the plaquettes `t_i`, on a
finite lattice of any size and without a truncation. The main result
(`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form`) is a unitary operator `U`, the product
of two local Schrieffer–Wolff steps, that transforms `H` to

`Σ_e (a_e E_e² + J w_e) + E' + Σ_X V_X`, `J = N |t_e|²/(a_e C)`,

with the energies `w_e` of the walls (`LGT.wallEnergy`), the energy `C` of one flux quantum, a
number `E'`, and local operators `V_X` in the spaces of the two patterns. The bound of `V` is
explicit and does not depend on the size of the lattice. Relative to the energy `J/N` of a wall it
is

`7 A + 5 r² A Je N/J + O(θ²)`, `A = O(θ)`, `r = O(θ)`,

for couplings `|t_e|, |β_p| ≤ θ` in units of the electric energy `Je`; as `J` is of order `θ²`, this
is of order `θ`.

**What is assumed.** The hypotheses are those of the model and of the lattice; there is no
hypothesis on a gap. The coefficients `|t_e|²/a_e` are the same for all links, the first two moments
of the link variable are those of `SU(N)`, `N ≥ 3`, and the terms commute with a charge conjugation,
which needs real coefficients. The gap above the two patterns is not in this file: it follows from
`LGT.PatternGap.exists_gap`, if the size of `V` is small enough.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct

noncomputable section

namespace LGT

/-! ### Weights of terms -/

namespace PatternGap

/-- **The weight of the terms with sets of at most `k` sites**, at most `d` of which contain a given
site. -/
theorem hasWeight_termFamily {𝔼 ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype ι]
    {s : ι → Finset 𝔼} {k d : ℕ} (hk : ∀ i, (s i).card ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun i ↦ e ∈ s i).card ≤ d) {c v : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) :
    HasWeight c (fun X ↦ ∑ i with s i = X, v) (d * Real.exp (c * k) * v) := fun e ↦ by
  calc ∑ X with e ∈ X, Real.exp (c * X.card) * ∑ i with s i = X, v
      = ∑ X, ∑ i with s i = X, if e ∈ s i then Real.exp (c * (s i).card) * v else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        split_ifs with hX
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.1 hi).2, ite_eq_left hX]
        · refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
          rw [(Finset.mem_filter.1 hi).2, ite_eq_right hX]
    _ = ∑ i with e ∈ s i, Real.exp (c * (s i).card) * v := by
        rw [Finset.sum_fiberwise Finset.univ s, Finset.sum_filter]
    _ ≤ ∑ i with e ∈ s i, Real.exp (c * k) * v := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hk i) hc)) hv
    _ ≤ d * (Real.exp (c * k) * v) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd e) (by positivity)
    _ = _ := by ring

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {J Ji Je : ℝ}

/-! ### The energies with and without the walls -/

omit [LinearOrder n] in
/-- **The energies with the walls refine the electric energies**: the numbers of fermions at the
vertices of `X` determine the difference. -/
theorem isWallRefinement (hnn : ∀ f e k, 0 ≤ u f e k) (hJ : 0 ≤ J) (hJi : 0 ≤ Ji) :
    IsWallRefinement (patternEnergy (n := n) Λ o u 0 Ji) (patternEnergy Λ o u J Ji)
      (patternSupport Λ) (Fintype.card n + 1) where
  nonneg b x := by
    rcases b with ⟨e, _ | _⟩ | s
    · change 0 ≤ u false e _ + 0 * _
      rw [zero_mul, add_zero]
      exact hnn _ _ _
    · exact hnn _ _ _
    · rw [patternEnergy]
      split_ifs
      exacts [le_rfl, hJi]
  le b x := by
    rcases b with ⟨e, _ | _⟩ | s
    · change u false e _ + 0 * _ ≤ u false e _ + J * _
      rw [zero_mul]
      exact add_le_add le_rfl (mul_nonneg hJ
        (wallEnergy_nonneg (Finset.card_le_univ _) (Finset.card_le_univ _)))
    · exact le_rfl
    · exact le_rfl
  exists_label X := by
    let ν : (E ⊕ V → κ × Finset n) → (X → Fin (Fintype.card n + 1)) := fun x s ↦
      ⟨(x s).2.card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    have key : ∀ x y, ν x = ν y → ∀ e, hopSites Λ e ⊆ X →
        wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card (x (.inr (Λ.dst e))).2.card =
          wallEnergy (Fintype.card n) (y (.inr (Λ.src e))).2.card (y (.inr (Λ.dst e))).2.card :=
      fun x y hxy e he ↦ by
        have h1 := congrArg Fin.val (congrFun hxy
          ⟨.inr (Λ.src e), he (inr_mem_hopSites.2 (.inl rfl))⟩)
        have h2 := congrArg Fin.val (congrFun hxy
          ⟨.inr (Λ.dst e), he (inr_mem_hopSites.2 (.inr rfl))⟩)
        change (x _).2.card = (y _).2.card at h1 h2
        rw [h1, h2]
    have key2 : ∀ (J J' : ℝ) x y, energyLabel (patternEnergy Λ o u J Ji) (patternSupport Λ) X x =
        energyLabel (patternEnergy Λ o u J Ji) (patternSupport Λ) X y → ν x = ν y →
          energyLabel (patternEnergy Λ o u J' Ji) (patternSupport Λ) X x =
            energyLabel (patternEnergy Λ o u J' Ji) (patternSupport Λ) X y := by
      intro J J' x y h1 h2
      funext b
      have h3 := congrFun h1 b
      rw [energyLabel, energyLabel] at h3 ⊢
      split_ifs at h3 ⊢ with hb
      · rcases b with ⟨e, _ | _⟩ | s
        · change u false e _ + J * _ = u false e _ + J * _ at h3
          change u false e _ + J' * _ = u false e _ + J' * _
          rw [key x y h2 e hb] at h3 ⊢
          rw [add_right_cancel h3]
        · exact h3
        · exact h3
      · rfl
    let eq := Fintype.equivFin (X → Fin (Fintype.card n + 1))
    refine ⟨Fintype.card (X → Fin (Fintype.card n + 1)), fun x ↦ eq (ν x), ?_,
      fun x y h1 h2 ↦ key2 _ _ x y h1 (eq.injective h2),
      fun x y h1 h2 ↦ key2 _ _ x y h1 (eq.injective h2)⟩
    simp

variable [Fintype V] [Fintype E]

omit [LinearOrder n] [Fintype V] [Fintype E] in
/-- The number of the energies inside a set. -/
theorem card_patternSupport_subset_le (X : Finset (E ⊕ V)) :
    Nat.card {b // patternSupport Λ b ⊆ X} ≤ 3 * X.card := by
  let φ : {b // patternSupport Λ b ⊆ X} → Fin 3 × X := fun b ↦ match b with
    | ⟨.inl (e, false), h⟩ => (0, ⟨.inl e, h (inl_mem_hopSites.2 rfl)⟩)
    | ⟨.inl (e, true), h⟩ => (1, ⟨.inl e, h (inl_mem_hopSites.2 rfl)⟩)
    | ⟨.inr s, h⟩ => (2, ⟨s, h (Finset.mem_singleton_self s)⟩)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨e, _ | _⟩ | s, h⟩ ⟨⟨e', _ | _⟩ | s', h'⟩ hbb <;>
      simp_all [φ]
  calc Nat.card {b // patternSupport Λ b ⊆ X} ≤ Nat.card (Fin 3 × X) :=
        Nat.card_le_card_of_injective φ hφ
    _ = 3 * X.card := by simp

/-! ### The column bounds of the terms -/

section Columns

variable {ev : κ → ℝ} {c : ℝ} {M : ℕ} {u₀ : κ → ℝ} {a : E → ℝ}

/-- **The column bound of a term**: it reaches at most `(M + 1)⁴` values of every energy inside its
support. -/
theorem hasColumn_quarkTerm (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hu : IsFluxLabel b ev o c M u₀) (ha : ∀ e, a e ≠ 0) (hut : ∀ e k, u true e k = a e * u₀ k)
    (hadd : ∀ e k, u false e k + u true e k = a e * ev k)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hM : 1 ≤ M) {B : ℝ} {k : ℕ} (i : P ⊕ E)
    (hB : ‖quarkTerm b Λ plaq β t r i‖ ≤ B) (hk : (quarkSites Λ plaq i).card ≤ k) :
    HasColumn (energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) (quarkSites Λ plaq i)) 1
      (quarkTerm b Λ plaq β t r i) fun _ ↦ (((M + 1) ^ 4 : ℕ) : ℝ) ^ (3 * k) * B := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ k, ev k = φ (u₀ k) := by
    refine ⟨fun r ↦ if h : ∃ k, u₀ k = r then ev h.choose else 0, fun k ↦ ?_⟩
    have h : ∃ k', u₀ k' = u₀ k := ⟨k, rfl⟩
    simp only [dite_eq_left h]
    exact hu.energy_eq _ _ h.choose_spec.symm
  choose S hS hSr using fun w ↦ hF.exists_finset_label (Λ := Λ) (plaq := plaq) (β := β) (t := t)
    hUl r hu hp w
  refine hasColumn_energyLabel_of_reach hB (one_le_pow₀ (by omega))
    ((card_patternSupport_subset_le _).trans (Nat.mul_le_mul_left 3 hk)) fun l ↦ ?_
  let w : E → ℝ := fun e ↦ l (.inl (e, true)) / a e
  refine ⟨Sum.elim (fun e ↦ if e.2 then (S (w e.1)).image (a e.1 * ·) else
      (S (w e.1)).image fun r ↦ a e.1 * (φ r - r)) fun _ ↦ {0, Ji}, fun b' ↦ ?_,
    fun x y hy hxy b' hb' ↦ ?_⟩
  · rcases b' with ⟨e, _ | _⟩ | s
    · exact Finset.card_image_le.trans (hS _)
    · exact Finset.card_image_le.trans (hS _)
    · refine (Finset.card_le_two).trans ?_
      calc 2 ≤ M + 1 := by omega
        _ ≤ (M + 1) ^ 4 := le_self_pow₀ (by omega) (by omega)
  · rcases b' with ⟨e, g⟩ | s
    · have h1 : u₀ (y (.inl e)).1 = w e := by
        have h2 : l (.inl (e, true)) = a e * u₀ (y (.inl e)).1 := by
          rw [← hy, ← hut]
          exact ite_eq_left hb'
        change _ = l (.inl (e, true)) / a e
        rw [h2, mul_div_cancel_left₀ _ (ha e)]
      have h3 := hSr (w e) i x y (.inl e) h1 hxy
      cases g
      · refine Finset.mem_image.2 ⟨_, h3, ?_⟩
        change _ = u false e _ + 0 * _
        have h4 := hadd e (x (.inl e)).1
        rw [hut, hφ] at h4
        linear_combination -h4
      · exact Finset.mem_image.2 ⟨_, h3, (hut _ _).symm⟩
    · change (if idleValue o ∅ s x = 1 then 0 else Ji) ∈ ({0, Ji} : Finset ℝ)
      split_ifs <;> simp

end Columns

/-! ### The transformation -/

section Transformation

variable [Fintype P] [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  [IsProbabilityMeasure μ] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {c C : ℝ} {a : E → ℝ}

variable (Λ plaq β t C a) in
/-- The second order of the terms with the support `X`. -/
def secondOrder (X : Finset (E ⊕ V)) (x : E ⊕ V → κ × Finset n) : ℝ :=
  ∑ i with quarkSites Λ plaq i = X, -(quarkSq (Λ := Λ) β t i x / quarkEnergy Λ plaq C a i)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Nonempty n] [LinearOrder n] in
/-- **The second order is the energy of the walls and a constant.** -/
theorem sum_secondOrder
    (hJ : ∀ e, ‖t e‖ ^ 2 * Fintype.card n / (a e * C) = J) (x : E ⊕ V → κ × Finset n)
    :
    ∑ X, secondOrder Λ plaq β t C a X x =
      ∑ b, patternEnergy Λ o u J Ji b x - ∑ b, patternEnergy Λ o u 0 Ji b x +
        (-∑ _e : E, J - ∑ p, 2 * ‖β p‖ ^ 2 / quarkEnergy Λ plaq C a (.inl p)) := by
  have h1 : ∀ e, quarkEnergy Λ plaq C a (.inr e) = a e * C := fun e ↦ by
    rw [quarkEnergy, Finset.sum_eq_single e]
    · exact fun e' he' hne ↦ absurd (inl_mem_hopSites.1 (Finset.mem_filter.1 he').2) hne
    · exact fun h ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e,
        show (.inl e : E ⊕ V) ∈ hopSites Λ e from inl_mem_hopSites.2 rfl⟩) h
  have h2 : ∀ e, quarkSq (Λ := Λ) β t (.inr e) x / quarkEnergy Λ plaq C a (.inr e) =
      J * (1 - wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card
        (x (.inr (Λ.dst e))).2.card) := fun e ↦ by
    rw [h1, ← hJ e, quarkSq, Sum.elim_inr]
    ring
  have h3 : ∑ b, patternEnergy Λ o u J Ji b x - ∑ b, patternEnergy Λ o u 0 Ji b x =
      ∑ e, J * wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card
        (x (.inr (Λ.dst e))).2.card := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (E ⊕ V))) fun s _ ↦ sub_self _, add_zero]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool]
    change (u true e _ - u true e _) + (u false e _ + J * _ - (u false e _ + 0 * _)) = _
    ring
  simp only [secondOrder]
  rw [Finset.sum_fiberwise Finset.univ (quarkSites Λ plaq), Fintype.sum_sum_type, h3]
  simp only [h2, mul_sub, mul_one, neg_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp only [quarkSq, Sum.elim_inl]
  ring

variable {M k d : ℕ} {u₀ : κ → ℝ} {θ σ₀ δ c₀ : ℝ}
  {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}

/-- **From the flux to the walls for massless quarks.** Let `H = Σ_e a_e E_e² + Σ_i t_i` with the
hopping terms and the plaquettes `t_i`, on a lattice of any size, without a truncation. Let
`|t_e|, |β_p| ≤ θ`, `|t_e|² N/(a_e C) = J` for every link, and let the supports have at most `k`
sites and a site be in at most `d` of them. There is a unitary operator `U` that transforms `H` to

`Σ_e (a_e E_e² + J w_e) + E' + Σ_X V_X`,

with the energies `w_e` of the walls, a number `E'` and local self-adjoint operators `V_X` in the
spaces of the two patterns, whose size relative to the energies with the walls is explicit. All
bounds are independent of the size of the lattice. -/
theorem IsQuarkModel.exists_wall_form (hm : IsQuarkModel n T plaq o ev a u C Je)
    [μ.IsMulLeftInvariant] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)
    (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M) (hut : ∀ e k, u true e k = a e * u₀ k)
    (htr : ∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g))
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (hne : ∀ e, Λ.src e ≠ Λ.dst e)
    (hp : ∀ p, (plaq p).2.steps.length = 4) (hCj : IsConjugationOp o u Cj)
    (hCt : ∀ i, Commute Cj (quarkTerm b Λ plaq β t r i))
    (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ) (hθ : 0 ≤ θ)
    (hJ0 : 0 < J) (hJ : ∀ e, ‖t e‖ ^ 2 * Fintype.card n / (a e * C) = J) (hJi : Je ≤ Ji)
    (hσ0 : 0 ≤ σ₀) (hσ : ∀ i (x : E ⊕ V → κ × Finset n),
      |quarkSq (Λ := Λ) β t i x / quarkEnergy Λ plaq C a i| ≤ σ₀)
    (hk : ∀ i, (quarkSites Λ plaq i).card ≤ k)
    (hd : ∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) {A : ℝ}
    (hA : A = d * Real.exp (c₀ * k) *
      ((((M + 1) ^ 4 : ℕ) : ℝ) ^ (3 * k) * (2 * Fintype.card n * θ) / Je))
    (hδ : 0 < δ) (hAδ : 1100 * A / δ ≤ 1 / 2) (hc₀ : 4 * δ ≤ c₀) :
    letI := rankOrder r
    ∃ (U Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
      (W : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
      (v : Finset (E ⊕ V) → ℝ) (E' : ℝ),
      IsBoundedFamily (patternEnergy Λ o u J Ji) (patternSupport Λ) (J / Fintype.card n)
        (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
          (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
            (energySymmetries b Λ o Cj)) W v ∧
      (∀ X, IsSelfAdjoint (W X)) ∧
      HasWeight (c₀ - 4 * δ - 2 * Real.log ((Fintype.card n + 1 : ℕ) : ℝ)) v
        (7 * A + 5 * ((1100 * A / δ) ^ 2 * A) * Je / (J / Fintype.card n) +
          d * Real.exp (c₀ * k) * σ₀ / Je) ∧
      IsEquivalent (fun x ↦ ∑ b, patternEnergy Λ o u 0 Ji b x) U (∑ i, quarkTerm b Λ plaq β t r i)
        (∑ X, W X + Q) ∧
      (∀ ψ x, Q ψ x = ((∑ b, patternEnergy Λ o u J Ji b x - ∑ b, patternEnergy Λ o u 0 Ji b x +
        E' : ℝ) : ℂ) * ψ x) ∧
      (∀ (F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))),
        IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
        (∀ X, ∀ O ∈ symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
          (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
            (energySymmetries b Λ o Cj) X, ∀ ψ ∈ F, O ψ ∈ F) → ∀ ψ ∈ F, U ψ ∈ F) ∧
      IsQuasiLocalAbove (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je
        (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
          (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
            (energySymmetries b Λ o Cj)) c₀ (c₀ - 4 * δ) (1100 * A / δ) U ∧
      IsNearlyLocal (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
          (energySymmetries b Λ o Cj)) (8 * A) U ∧
      HasConjBound (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
          (energySymmetries b Λ o Cj)) (c₀ - 4 * δ) (4 * A) U ∧
      HasLocalInverse (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
        (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
          (energySymmetries b Λ o Cj))
            (c₀ - 4 * δ) (4 * δ) (1100 * A / δ) U := by
  classical
  let _ := rankOrder r
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have : Nonempty κ := ⟨o⟩
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set 𝒞 := symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
    (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) vertexRel (linkSupports Λ)
      (energySymmetries b Λ o Cj) with h𝒞
  have hsym := isEnergySymmetry_of_mem (Λ := Λ) hl hr hU htr hCj
  have hspace : IsPatternSpace (patternEnergy Λ o u 0 Ji) (patternSupport Λ) 𝒞 0 :=
    isPatternSpace_electric hsym Ji (fockSign V n) r
  have hmem : ∀ i, quarkTerm b Λ plaq β t r i ∈ 𝒞 (quarkSites Λ plaq i) := fun i ↦
    quarkTerm_mem_symmetricSpace hU hUl r hl hr hm.linkList_ne_nil i (hCt i)
  set B := 2 * Fintype.card n * θ with hB
  have hB0 : 0 ≤ B := by positivity
  have hnorm : ∀ i, ‖quarkTerm b Λ plaq β t r i‖ ≤ B := fun i ↦
    hF.norm_fermionCoupling_le' hUl r hβ ht i
  set m : ℝ := (((M + 1) ^ 4 : ℕ) : ℝ) ^ (3 * k) with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hτ0 : 0 ≤ m * B / Je := div_nonneg (mul_nonneg hm0 hB0) hm.pos.le
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  -- the terms are a bounded family
  have hfam : IsBoundedFamily (patternEnergy Λ o u 0 Ji) (patternSupport Λ) Je 𝒞
      (termFamily (quarkSites Λ plaq) (quarkTerm b Λ plaq β t r))
      (fun X ↦ ∑ i with quarkSites Λ plaq i = X, m * B / Je) := by
    refine ⟨fun X ↦ Submodule.sum_mem _ fun i hi ↦ (Finset.mem_filter.1 hi).2 ▸ hmem i,
      fun X ↦ Finset.sum_nonneg fun _ _ ↦ hτ0, fun X ↦ ?_⟩
    have h1 : ∀ s : Finset (P ⊕ E), (∀ i ∈ s, quarkSites Λ plaq i = X) →
        HasColumn (energyLabel (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X) 1
          (∑ i ∈ s, quarkTerm b Λ plaq β t r i) fun _ ↦ ∑ _i ∈ s, m * B := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        intro _ l F
        simp
      | insert i s his ih =>
        intro hs
        rw [Finset.sum_insert his]
        have h2 := hasColumn_quarkTerm (β := β) (t := t) (Ji := Ji) hU hUl r hu
          (fun e ↦ (hm.coupling_pos e).ne') hut hm.add_eq hp hM i (hnorm i) (hk i)
        rw [hs i (Finset.mem_insert_self _ _)] at h2
        refine (h2.add (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
          fun _ ↦ zero_le_one).mono fun _ ↦ ?_
        rw [Finset.sum_insert his]
    have h3 := hasEnergyColumn_of_const hm.pos (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hm0 hB0)
      (h1 (Finset.univ.filter fun i ↦ quarkSites Λ plaq i = X)
        fun i hi ↦ (Finset.mem_filter.1 hi).2)
    rwa [Finset.sum_div] at h3
  have hwt : HasWeight c₀ (fun X ↦ ∑ i with quarkSites Λ plaq i = X, m * B / Je) A := by
    rw [hA]
    exact hasWeight_termFamily hk hd (by linarith) hτ0
  -- the second order
  let g := secondOrder (κ := κ) (n := n) Λ plaq β t C a
  have hgb : ∀ X x, |g X x| ≤ ∑ i with quarkSites Λ plaq i = X, σ₀ := fun X x ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_neg]
      exact hσ i x)
  have hd0 : ∀ X, 0 ≤ ∑ i with quarkSites Λ plaq i = X, σ₀ := fun X ↦
    (abs_nonneg _).trans (hgb X fun _ ↦ (o, ∅))
  let Dop : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n) := fun X ↦ mulOp (g X) _ (hgb X)
  have hDop : ∀ X ψ x, Dop X ψ x = (g X x : ℂ) * ψ x := fun X ψ x ↦ mulOp_apply _ _ _ _ _
  have hDmem : ∀ X, Dop X ∈ 𝒞 X := fun X ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · refine diagonal_mem_symmetricSpace hX (hDop X) (fun x y hxy ↦ ?_) fun W hW x y hxy ↦ ?_
      · refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
        have hi' := (Finset.mem_filter.1 hi).2
        rcases i with p | e
        · rfl
        · have h1 : hopSites Λ e ⊆ X := hi' ▸ fermionSites_subset_quarkSites (.inr e)
          simp only [quarkSq, Sum.elim_inr]
          rw [hxy _ (h1 (inr_mem_hopSites.2 (.inl rfl))),
            hxy _ (h1 (inr_mem_hopSites.2 (.inr rfl)))]
      · refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        rcases i with p | e
        · rfl
        · simp only [quarkSq, Sum.elim_inr]
          rcases (hsym W hW).card_eq_or x y hxy with h | h
          · rw [h, h]
          · have h1 := h (Λ.src e)
            have h2 := h (Λ.dst e)
            have h3 : (x (.inr (Λ.src e))).2.card =
              Fintype.card n - (y (.inr (Λ.src e))).2.card := by omega
            have h4 : (x (.inr (Λ.dst e))).2.card =
              Fintype.card n - (y (.inr (Λ.dst e))).2.card := by omega
            rw [h3, h4, wallEnergy_sub_sub (Finset.card_le_univ _) (Finset.card_le_univ _)]
    · have h1 : Dop X = 0 := by
        refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
        rw [hDop]
        have h2 : g X x = 0 := Finset.sum_eq_zero fun i hi ↦
          absurd ((Finset.mem_filter.1 hi).2 ▸ quarkSites_mem_linkSupports hm.linkList_ne_nil i) hX
        rw [h2, Complex.ofReal_zero, zero_mul]
        rfl
      rw [h1]
      exact zero_mem _
  have hD2 : ∀ X, -∑ i with quarkSites Λ plaq i = X, ((quarkEnergy Λ plaq C a i)⁻¹ : ℂ) •
      (patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X *
        (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i) *
          patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X) =
        Dop X * patternCut (patternEnergy Λ o u 0 Ji) (patternSupport Λ) X := fun X ↦ by
    set Z := patternCut (patternEnergy (n := n) Λ o u 0 Ji) (patternSupport Λ) X with hZ
    have h1 : Dop X * Z = Z * Dop X * Z := by
      rw [← (commute_patternCut_of_diagonal (hDop X)).eq, mul_assoc, ← hZ,
        show Z * Z = Z from patternCut_mul_self]
    have h2 : -∑ i with quarkSites Λ plaq i = X, ((quarkEnergy Λ plaq C a i)⁻¹ : ℂ) •
        (Z * (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i) * Z) =
        Z * (-∑ i with quarkSites Λ plaq i = X, ((quarkEnergy Λ plaq C a i)⁻¹ : ℂ) •
          (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i)) * Z := by
      simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [h1, h2]
    refine patternCut_mul_mul_patternCut_eq fun x y hx hy ↦ ?_
    rw [hDop]
    have h3 : ∀ i ∈ Finset.univ.filter (fun i ↦ quarkSites Λ plaq i = X),
        (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i) (ketL2 y) x =
          (quarkSq (Λ := Λ) β t i x : ℂ) * ketL2 y x := fun i hi ↦ by
      have h4 : ∀ e, (.inl e : E ⊕ V) ∈ fermionSites (Λ := Λ) plaq i → hopSites Λ e ⊆ X :=
        fun e he ↦ (Finset.mem_filter.1 hi).2 ▸ Finset.subset_biUnion_of_mem (hopSites Λ)
          (inl_mem_biUnion.1 (fermionSites_subset_quarkSites i he))
      rw [hm.quarkTerm_sq hb hUl r hQ hne i
        (fun e he ↦ link_eq_vacuum hm.pos hm.le_electric hx (h4 e he))
        fun e he ↦ link_eq_vacuum hm.pos hm.le_electric hy (h4 e he), ketL2_apply]
      by_cases hxy : x = y
      · rw [hxy]
      · rw [ite_eq_right hxy, mul_zero, mul_zero]
    change -((∑ i with quarkSites Λ plaq i = X, ((quarkEnergy Λ plaq C a i)⁻¹ : ℂ) •
      (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i)) (ketL2 y) x) = _
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
    change -∑ i with quarkSites Λ plaq i = X, ((quarkEnergy Λ plaq C a i)⁻¹ : ℂ) *
      (quarkTerm b Λ plaq β t r i * quarkTerm b Λ plaq β t r i) (ketL2 y) x = _
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h3 i hi], ← Finset.sum_neg_distrib]
    change _ = ((∑ i with quarkSites Λ plaq i = X, _ : ℝ) : ℂ) * _
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hJN : 0 < J / Fintype.card n := div_pos hJ0 hN
  have hhe : ∀ b' (x : E ⊕ V → κ × Finset n), patternEnergy Λ o u 0 Ji b' x = 0 ∨
      Je ≤ patternEnergy Λ o u 0 Ji b' x := fun b' x ↦ by
    have h1 : ∀ f e k, u f e k = 0 ∨ Je ≤ u f e k := fun f e k ↦ by
      by_cases hk : k = o
      · exact .inl (by rw [hk, hm.vacuum])
      · exact .inr (hm.le_electric f e k hk)
    rcases b' with ⟨e, _ | _⟩ | s
    · change u false e _ + 0 * _ = 0 ∨ Je ≤ u false e _ + 0 * _
      rw [zero_mul, add_zero]
      exact h1 _ _ _
    · exact h1 _ _ _
    · rw [patternEnergy]
      split_ifs
      exacts [.inl rfl, .inr hJi]
  obtain ⟨U, W, v, hW, hWs, hWw, hU', hinv⟩ := PatternGap.exists_wall_form (D := Dop) (g := g)
    hspace hm.pos hJN hhe (hm.isCreatorFamily hb hUl r) hfam hwt hA0
    (isWallRefinement hm.nonneg hJ0.le (hm.pos.le.trans hJi)) (Nat.succ_pos _) hDop hDmem hD2 hd0
    (fun X ↦ (LinearMap.mkContinuous_norm_le' _ _).trans_eq
      (by rw [abs_of_nonneg (hd0 X), max_eq_left (hd0 X)]))
    (hasWeight_termFamily hk hd (by linarith) hσ0) hδ hAδ hc₀
  refine ⟨U, ∑ X, Dop X, W, v,
    -∑ _e : E, J - ∑ p, 2 * ‖β p‖ ^ 2 / quarkEnergy Λ plaq C a (.inl p), hW, hWs, hWw, hU',
    fun ψ x ↦ ?_, hinv⟩
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [hDop]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_secondOrder (o := o) (u := u) (Ji := Ji) hJ x]

end Transformation

end MatterSites

end YangMills

end LGT

end
