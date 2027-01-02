/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.SecondField
import LGTLean.Reduction.QubitDuality

/-!
# The toric code in two strong fields

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states of the links
of the `L × L` torus (`LGT.Z2.twoFieldHamiltonian`).

* `LGT.Z2.hasUniqueGap_of_lt` — **the trivial phase**: for all real numbers `κ`, `h`, `b`, `J` with
  `96 e (|b| + |J|) < √(κ² + h²)` and for every `L`, there is one ground state, and all other
  energies are higher by at least `√(κ² + h²)`.
* `LGT.Z2.HasUniqueGap.not_hasTwoFieldOrder` — one ground state and a gap that is uniform in `L`
  exclude the four almost degenerate levels of `LGT.Z2.HasTwoFieldOrder`.
* `LGT.Z2.not_hasTwoFieldOrder_of_lt` — so there is no topological order in this region.

The region is connected: in the quarter plane `κ, h ≥ 0` it contains the arc of the circle with any
radius larger than `96 e (|b| + |J|)`, which goes from the electric field `h = 0` to the field
`κ = 0`. In the language of the gauge theory with a charged field, `κ` large is the confinement
region and `h` large the Higgs region; on the arc between them the ground state remains unique and
the gap does not close. That there is no phase boundary between the two regions in lattice gauge
theories with a Higgs field in the fundamental representation is due to E. Fradkin and
S. H. Shenker, Phys. Rev. D 19, 3682 (1979) (abstract); the statement here is one about this
Hamiltonian, with a bound for the gap.

*Proof.* The matrix of `H` is that of qubits at the links in a field in the direction `(κ, h)`
(`LGT.Z2.twoFieldMatrix_eq`), with a product of `Z_e` over the four links of every plaquette and a
product of `X_e` over the four links at every vertex; `LGT.QubitField.exists_gap` applies.

**Not proved here.** The constant `96 e` is not optimal, and nothing is said about the region
between this one and that with topological order (`LGT.Z2.exists_twoFieldPhases`).

## Main definitions

* `LGT.Z2.plaquetteSet`, `LGT.Z2.starSet` — the links of a plaquette and of a vertex.
* `LGT.Z2.HasUniqueGap` — one ground state and a gap on every torus.
* `LGT.Z2.linkEquiv` — states as functions of the signs of the links.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-! ### The links of a plaquette and of a vertex -/

open scoped symmDiff

variable (L) in
/-- The links of the plaquette at `v` that occur an odd number of times on its boundary. -/
def plaquetteSet (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  (({(v, false)} ∆ {((v.1 + 1, v.2), true)}) ∆ {((v.1, v.2 + 1), false)}) ∆ {(v, true)}

variable (L) in
/-- The links with exactly one end at `v`. -/
def starSet (v : ZMod L × ZMod L) : Finset ((ZMod L × ZMod L) × Bool) :=
  (({(v, true)} ∆ {(v, false)}) ∆ {((v.1, v.2 - 1), true)}) ∆ {((v.1 - 1, v.2), false)}

theorem card_symmDiff_le' {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card ≤ s.card + t.card :=
  (card_le_card (symmDiff_le_sup (a := s) (b := t))).trans (card_union_le s t)

theorem card_four_le {α : Type*} [DecidableEq α] (e₁ e₂ e₃ e₄ : α) :
    ((({e₁} ∆ {e₂}) ∆ {e₃}) ∆ {e₄} : Finset α).card ≤ 4 := by
  have h1 := card_symmDiff_le' (({e₁} ∆ {e₂}) ∆ {e₃}) {e₄}
  have h2 := card_symmDiff_le' ({e₁} ∆ {e₂}) {e₃}
  have h3 := card_symmDiff_le' {e₁} {e₂}
  simp only [card_singleton] at h1 h2 h3
  omega

theorem mem_four {α : Type*} [DecidableEq α] {e₁ e₂ e₃ e₄ e : α}
    (h : e ∈ ((({e₁} : Finset α) ∆ {e₂}) ∆ {e₃}) ∆ {e₄}) : e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄ := by
  simp only [mem_symmDiff, mem_singleton] at h
  tauto

theorem prod_symmDiff_units {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℤˣ) :
    ∏ e ∈ s ∆ t, g e = (∏ e ∈ s, g e) * ∏ e ∈ t, g e := by
  have h1 : ∏ e ∈ s ∩ t, g e * g e = 1 := prod_eq_one fun e _ ↦ Int.units_mul_self _
  rw [prod_mul_distrib] at h1
  have h2 := prod_sdiff (f := g) (inter_subset_left : s ∩ t ⊆ s)
  have h3 := prod_sdiff (f := g) (inter_subset_right : s ∩ t ⊆ t)
  rw [sdiff_inter_self_left] at h2
  rw [sdiff_inter_self_right] at h3
  rw [← h2, ← h3, mul_mul_mul_comm, h1, mul_one, symmDiff_def,
    prod_union (disjoint_sdiff_sdiff)]

/-- The product of the signs on the links of `plaquetteSet L v` is the holonomy of the plaquette
at `v`. -/
theorem prod_plaquetteSet (g : 𝒞) (v : ZMod L × ZMod L) :
    ∏ e ∈ plaquetteSet L v, g e = plaquetteSign g v := by
  simp only [plaquetteSet, prod_symmDiff_units, prod_singleton, plaquetteSign]

/-- Every link is in at most two plaquettes. -/
theorem card_plaquetteSet_le (e : ℰ) :
    (univ.filter fun p ↦ e ∈ plaquetteSet L p).card ≤ 2 := by
  obtain ⟨w, d⟩ := e
  refine (card_le_card (t := {w, if d then (w.1 - 1, w.2) else (w.1, w.2 - 1)}) fun p hp ↦ ?_).trans
    card_le_two
  have h := mem_four (mem_filter.1 hp).2
  rw [mem_insert, mem_singleton]
  cases d <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_true, and_false, false_or, or_false] at h <;> rcases h with h | h
  · exact .inl h.symm
  · exact .inr (by rw [h]; simp)
  · exact .inr (by rw [h]; simp)
  · exact .inl h.symm

/-- Every link has at most two ends. -/
theorem card_starSet_le (e : ℰ) : (univ.filter fun v ↦ e ∈ starSet L v).card ≤ 2 := by
  obtain ⟨w, d⟩ := e
  refine (card_le_card (t := {w, if d then (w.1, w.2 + 1) else (w.1 + 1, w.2)}) fun p hp ↦ ?_).trans
    card_le_two
  have h := mem_four (mem_filter.1 hp).2
  rw [mem_insert, mem_singleton]
  cases d <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_true, and_false, false_or, or_false] at h <;> rcases h with h | h
  · exact .inl h.symm
  · exact .inr (by rw [h]; simp)
  · exact .inl h.symm
  · exact .inr (by rw [h]; simp)

/-- **The gauge transformation by `-1` at `v`** flips the links with exactly one end at `v`. -/
theorem gaugeAct_mulSingle (v : ZMod L × ZMod L) (g : 𝒞) (e : ℰ) :
    gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) g e =
      if e ∈ starSet L v then -g e else g e := by
  obtain ⟨w, d⟩ := e
  set k : ZMod L × ZMod L → ℤˣ := Pi.mulSingle v (-1) with hk
  have h1 : ∀ x, k x = if x = v then -1 else 1 := fun x ↦ by rw [hk, Pi.mulSingle_apply]
  have hfin : ∀ (w' : ZMod L × ZMod L) (x : ℤˣ), k w * x * (k w')⁻¹ =
      if ¬(w = v ↔ w' = v) then -x else x := fun w' x ↦ by
    rw [h1, h1]
    by_cases h2 : w = v <;> by_cases h3 : w' = v <;> simp [h2, h3]
  cases d
  · have h2 : (w.1 + 1, w.2) = v ↔ w = (v.1 - 1, v.2) := by
      rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
    refine (hfin (w.1 + 1, w.2) (g (w, false))).trans (if_congr ?_ rfl rfl)
    rw [h2]
    simp only [starSet, mem_symmDiff, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, and_true,
      and_false]
    tauto
  · have h2 : (w.1, w.2 + 1) = v ↔ w = (v.1, v.2 - 1) := by
      rw [Prod.ext_iff, Prod.ext_iff, eq_sub_iff_add_eq]
    refine (hfin (w.1, w.2 + 1) (g (w, true))).trans (if_congr ?_ rfl rfl)
    rw [h2]
    simp only [starSet, mem_symmDiff, mem_singleton, Prod.mk.injEq, Bool.true_eq_false, and_true,
      and_false]
    tauto

/-! ### The matrix of the Hamiltonian -/

/-- The matrix of the product of the operators `Z_e` over `e ∈ S`. -/
theorem tens_signZ {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) (g g' : E → ℤˣ) :
    QubitField.tens (QubitField.onSites S QubitField.signZ) g g' =
      if g' = g then (((∏ e ∈ S, g e : ℤˣ) : ℤ) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    rw [QubitField.tens_apply, ← prod_subset (subset_univ S) fun e _ he ↦ by
      rw [QubitField.onSites, ite_eq_right he, Matrix.one_apply_eq]]
    push_cast
    exact prod_congr rfl fun e he ↦ by
      rw [QubitField.onSites, ite_eq_left he, QubitField.signZ, diagonal_apply_eq]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 (Ne.symm h)
    refine prod_eq_zero (mem_univ e) ?_
    unfold QubitField.onSites
    split_ifs
    · exact diagonal_apply_ne _ he
    · exact Matrix.one_apply_ne he

/-- The matrix of the product of the operators `X_e` over `e ∈ S`. -/
theorem tens_flipX {E : Type*} [Fintype E] [DecidableEq E] (S : Finset E) (g g' : E → ℤˣ) :
    QubitField.tens (QubitField.onSites S QubitField.flipX) g g' =
      if g' = fun e ↦ if e ∈ S then -g e else g e then 1 else (0 : ℝ) := by
  have h1 : ∀ e, QubitField.onSites S QubitField.flipX e (g e) (g' e) =
      if g' e = if e ∈ S then -g e else g e then 1 else 0 := fun e ↦ by
    unfold QubitField.onSites
    split_ifs with h2 h3 h3
    · exact ite_eq_left h3
    · exact ite_eq_right h3
    · rw [h3, Matrix.one_apply_eq]
    · exact Matrix.one_apply_ne (Ne.symm h3)
  simp only [QubitField.tens_apply, h1, prod_ite_zero, prod_const_one, mem_univ, forall_true_left,
    funext_iff]

/-- **The toric code in two fields as qubits in a field** in the direction `(κ, h)`. -/
theorem twoFieldMatrix_eq (κ b J h : ℝ) :
    -(chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e) =
      (κ * Fintype.card ℰ) • (1 : Matrix 𝒞 𝒞 ℝ) +
        QubitField.fieldMatrix (plaquetteSet L) (starSet L) κ h b J := by
  ext g g'
  have h1 : ∀ e, (fun e' ↦ if e' ∈ ({e} : Finset ℰ) then -g e' else g e') =
      g * Pi.mulSingle e (-1) := fun e ↦ funext fun e' ↦ by
    rw [Pi.mul_apply, Pi.mulSingle_apply]
    simp only [mem_singleton]
    split_ifs <;> simp
  have h2 : ∀ v, (fun e ↦ if e ∈ starSet L v then -g e else g e) =
      gaugeAct (Λ := squareTorus L) (Pi.mulSingle v (-1)) g := fun v ↦
    funext fun e ↦ (gaugeAct_mulSingle v g e).symm
  simp only [chargedMatrix, configMatrix, linkZMatrix, QubitField.fieldMatrix, Matrix.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, of_apply, tens_signZ, tens_flipX, h1, h2,
    prod_plaquetteSet, prod_singleton, gaugeMatrix_apply, smul_eq_mul, diagonal_apply, sgnR,
    Matrix.one_apply, eq_comm (a := g)]
  have h3 : ∑ e, (if g' = g * Pi.mulSingle e (-1) then κ else 0) =
      κ * ∑ e, if g' = g * Pi.mulSingle e (-1) then 1 else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [h3]
  split_ifs
  · ring
  · simp only [sum_const_zero]
    ring

variable (L) in
/-- The states as functions of the signs of the links. -/
def linkEquiv : 𝓗 ≃ₗ[ℂ] (𝒞 → ℂ) :=
  .ofBijective
    { toFun := linkFun
      map_add' := fun φ ψ ↦ funext fun g ↦ by simp [linkFun]
      map_smul' := fun z ψ ↦ linkFun_smul z ψ } ⟨linkFun_injective, linkFun_surjective⟩

theorem linkEquiv_apply (φ : 𝓗) : linkEquiv L φ = linkFun φ := rfl

/-- The Hamiltonian in the basis of the signs of the links. -/
theorem linkEquiv_twoFieldHamiltonian (κ b J h : ℝ) (φ : 𝓗) :
    linkEquiv L (twoFieldHamiltonian L κ b J h φ) =
      ((κ * Fintype.card ℰ : ℝ) : ℂ) • linkEquiv L φ +
        (QubitField.fieldMatrix (plaquetteSet L) (starSet L) κ h b J).map ((↑) : ℝ → ℂ) *ᵥ
          linkEquiv L φ := by
  simp only [linkEquiv_apply]
  rw [linkFun_twoFieldHamiltonian, ← Matrix.neg_mulVec]
  have h1 : -(chargedMatrix (L := L) κ b J + h • ∑ e, linkZMatrix e).map ((↑) : ℝ → ℂ) =
      ((κ * Fintype.card ℰ : ℝ) : ℂ) • (1 : Matrix 𝒞 𝒞 ℂ) +
        (QubitField.fieldMatrix (plaquetteSet L) (starSet L) κ h b J).map ((↑) : ℝ → ℂ) := by
    ext g g'
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (congrFun (twoFieldMatrix_eq κ b J h) g) g')
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.one_apply, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
      apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero] at h2 ⊢
    exact h2
  rw [h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-! ### The trivial phase -/

/-- **One ground state, and a gap `g` above it, on every torus.** -/
def HasUniqueGap (κ b J h g : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], ∃ (E₀ : ℝ)
    (Ω : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)), Ω ≠ 0 ∧
      twoFieldHamiltonian L κ b J h Ω = (E₀ : ℂ) • Ω ∧
      ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldHamiltonian L κ b J h φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + g ≤ x)

/-- **The trivial phase of the toric code in two fields.** If
`96 e (|b| + |J|) < √(κ² + h²)`, then on every torus there is one ground state, and all other
energies are higher by at least `√(κ² + h²)`. -/
theorem hasUniqueGap_of_lt {κ b J h : ℝ}
    (hsmall : 96 * Real.exp 1 * (|b| + |J|) < √(κ ^ 2 + h ^ 2)) :
    HasUniqueGap κ b J h (√(κ ^ 2 + h ^ 2)) := by
  intro L _
  obtain ⟨E₀, Ω, hΩ, hE, hgap⟩ := QubitField.exists_gap (P := plaquetteSet L) (Q := starSet L)
    (a := κ) (h := h) (b := b) (J := J) (n := 4) (fun p ↦ card_four_le _ _ _ _)
    (fun v ↦ card_four_le _ _ _ _)
    (fun e ↦ (add_le_add (card_plaquetteSet_le e) (card_starSet_le e)).trans le_rfl)
    (by push_cast; linarith)
  set k : ℝ := κ * Fintype.card ((ZMod L × ZMod L) × Bool) with hk
  refine ⟨k + E₀, (linkEquiv L).symm Ω, fun h0 ↦ hΩ ?_, (linkEquiv L).injective ?_,
    fun φ hφ μ hμ ↦ ?_⟩
  · rw [← (linkEquiv L).apply_symm_apply Ω, h0, map_zero]
  · rw [linkEquiv_twoFieldHamiltonian, LinearEquiv.apply_symm_apply, hE, map_smul,
      LinearEquiv.apply_symm_apply, ← add_smul, Complex.ofReal_add]
  · have h1 := congrArg (linkEquiv L) hμ
    rw [linkEquiv_twoFieldHamiltonian, map_smul, ← eq_sub_iff_add_eq', ← sub_smul] at h1
    obtain ⟨x, hx, h2⟩ := hgap _ (fun h0 ↦ hφ ((linkEquiv L).map_eq_zero_iff.1 h0)) _ h1
    refine ⟨k + x, by push_cast; linear_combination hx, h2.imp (fun h3 ↦ ?_) fun h3 ↦ by linarith⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h3
    refine Submodule.mem_span_singleton.2 ⟨z, (linkEquiv L).injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, hz]

/-- **One ground state and a uniform gap exclude topological order.** -/
theorem HasUniqueGap.not_hasTwoFieldOrder {κ b J h g : ℝ} (hu : HasUniqueGap κ b J h g)
    (hg : 0 < g) : ¬ HasTwoFieldOrder κ b J h := by
  rintro ⟨C, c, g', hc, hg', L₀, hord⟩
  have hlim : Filter.Tendsto (fun L : ℕ ↦ C * Real.exp (-(c * L))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℕ ↦ c * (L : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  obtain ⟨L, hL, hL₀, hL1⟩ := ((hlim.eventually (gt_mem_nhds (lt_min hg' (half_pos hg)))).and
    ((Filter.eventually_ge_atTop L₀).and (Filter.eventually_ge_atTop 1))).exists
  have : NeZero L := ⟨by omega⟩
  obtain ⟨E₀, E, ψ, hli, hψ, hlow⟩ := hord L hL₀
  obtain ⟨E₁, Ω, hΩ, hE, hgap⟩ := hu L
  set ε := C * Real.exp (-(c * L)) with hε
  have hε1 : ε < g' := hL.trans_le (min_le_left _ _)
  have hε2 : ε < g / 2 := hL.trans_le (min_le_right _ _)
  have hval : ∀ {φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}, φ ≠ 0 →
      ∀ {x y : ℂ}, twoFieldHamiltonian L κ b J h φ = x • φ →
      twoFieldHamiltonian L κ b J h φ = y • φ → x = y := fun hφ _ _ h1 h2 ↦
    smul_left_injective ℂ hφ (h1.symm.trans h2)
  -- all energies are at least `E₁`, and those outside of the line of `Ω` at least `E₁ + g`
  have hdich : ∀ i, (ψ i ∈ Submodule.span ℂ {Ω} ∧ E i = E₁) ∨ E₁ + g ≤ E i := fun i ↦ by
    obtain ⟨x, hx, h1⟩ := hgap (ψ i) (hli.ne_zero i) _ (hψ i).1
    have hx' : E i = x := by exact_mod_cast hx
    rcases h1 with h1 | h1
    · refine .inl ⟨h1, ?_⟩
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h1
      have h2 : twoFieldHamiltonian L κ b J h (ψ i) = (E₁ : ℂ) • ψ i := by
        rw [← hz, map_smul, hE, smul_comm]
      exact_mod_cast hval (hli.ne_zero i) (hψ i).1 h2
    · exact .inr (hx' ▸ h1)
  -- two of the four states are not both on the line
  have htwo : ¬ (ψ 0 ∈ Submodule.span ℂ {Ω} ∧ ψ 1 ∈ Submodule.span ℂ {Ω}) := by
    rintro ⟨h0, h1⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 h0
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 h1
    have hw0 : w ≠ 0 := fun h2 ↦ hli.ne_zero 1 (by rw [← hw, h2, zero_smul])
    refine hli.notMem_span_image (s := {1}) (x := 0) (by simp) ?_
    rw [Set.image_singleton, ← hz, ← hw]
    exact Submodule.mem_span_singleton.2 ⟨z * w⁻¹, by
      rw [smul_smul, inv_mul_cancel_right₀ hw0]⟩
  obtain ⟨j, hj⟩ : ∃ j, E₁ + g ≤ E j := by
    by_contra hcon
    push Not at hcon
    exact htwo ⟨((hdich 0).resolve_right (not_le.2 (hcon 0))).1,
      ((hdich 1).resolve_right (not_le.2 (hcon 1))).1⟩
  have hj' := abs_le.1 (hψ j).2
  -- the ground state is a combination of the four states
  obtain ⟨x, hx, h1⟩ := hlow Ω hΩ _ hE
  have hx' : E₁ = x := by exact_mod_cast hx
  rcases h1 with h1 | h1
  · obtain ⟨i, hi⟩ : ∃ i, E i = E₁ := by
      obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
      have h2 : ∑ i, (z i * ((E i : ℂ) - E₁)) • ψ i = 0 := by
        have h3 : twoFieldHamiltonian L κ b J h (∑ i, z i • ψ i) = (E₁ : ℂ) • ∑ i, z i • ψ i := by
          rw [hz, hE]
        rw [map_sum, smul_sum, ← sub_eq_zero, ← sum_sub_distrib] at h3
        rw [← h3]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, (hψ i).1, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      have h3 := Fintype.linearIndependent_iff.1 hli _ h2
      by_contra hcon
      push Not at hcon
      refine hΩ ?_
      rw [← hz]
      refine sum_eq_zero fun i _ ↦ ?_
      have h4 : z i = 0 := (mul_eq_zero.1 (h3 i)).resolve_right
        (sub_ne_zero.2 (by exact_mod_cast hcon i))
      rw [h4, zero_smul]
    have hi' := abs_le.1 (hψ i).2
    linarith
  · linarith

/-- **No topological order in strong fields.** -/
theorem not_hasTwoFieldOrder_of_lt {κ b J h : ℝ}
    (hsmall : 96 * Real.exp 1 * (|b| + |J|) < √(κ ^ 2 + h ^ 2)) : ¬ HasTwoFieldOrder κ b J h :=
  (hasUniqueGap_of_lt hsmall).not_hasTwoFieldOrder (lt_of_le_of_lt (by positivity) hsmall)

end LGT.Z2

end
