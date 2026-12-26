/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DiracSea
import LGTLean.Gauge.StringEnergy
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Models.FiniteGroupFermion.GaussProtection
import LGTLean.Net.LocalSchriefferWolff.Quench

/-!
# A quench from a bare string of electric flux

Let `G` be a finite gauge group with fermions of several colours on any finite lattice, any filling
`σ` of the vertices in the vacuum, and the Hamiltonian
```
H = Σ_e (electric term) + M Σ_v n_v + Σ_□ β_□ Tr U_□ + Σ_e (t_e ψ†_x U_e ψ_y + h.c.),
```
where `n_v` is the number of quarks at `v`, the deviation from the filling
(`LGT.GaugeSystem.excitationNumber`). The initial state is **any** state without quarks, for example
a bare string of electric flux of any length and shape between static charges.
In `LGT.FiniteGroupFermion.exists_dressing_quarkNumber` the initial state is transformed first; here
it is not, and the bounds are for the sum over the vertices.

* `LGT.FiniteGroupFermion.IsQuenchCoupling.sum_excitationNumber_le`: **the density of the quarks is
  at most of the order `(θ / M)²`** for exponentially long times, with the strength `θ` of the
  hopping terms at a vertex.
* `LGT.FiniteGroupFermion.IsQuenchCoupling.norm_gaugeEnergy_sub_le`: **the electric and the magnetic
  energy together are conserved** up to the order `θ² / M` for each vertex, for the same times.

The electric term is bounded by `ε`, which enters the time
scale; a compact group without a cutoff is not covered. The proof is
`LGTLean.Net.LocalSchriefferWolff.Quench`.
-/

open Finset Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator NNReal ComplexOrder

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem Digital FermionFock Colour

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

/-! ### Diagonal matrices and vector states -/

section Matrices

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The functional `X ↦ ⟨ψ, X ψ⟩` of a unit vector is a state. -/
theorem exists_isState_vector {ψ : C → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ ω : Matrix C C ℂ →L[ℂ] ℂ, IsState ω ∧ ∀ X, ω X = star ψ ⬝ᵥ X *ᵥ ψ := by
  let f : Matrix C C ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X ↦ star ψ ⬝ᵥ X *ᵥ ψ
      map_add' := fun X Y ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by rw [smul_mulVec, dotProduct_smul]; rfl }
  refine ⟨LinearMap.toContinuousLinearMap f, ⟨?_, fun X ↦ ?_⟩, fun X ↦ rfl⟩
  · change star ψ ⬝ᵥ (1 : Matrix C C ℂ) *ᵥ ψ = 1
    rw [one_mulVec, hψ]
  · change 0 ≤ star ψ ⬝ᵥ (star X * X) *ᵥ ψ
    rw [← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec]
    exact dotProduct_star_self_nonneg _

/-- A diagonal matrix with nonnegative entries is a square. -/
theorem exists_star_mul_self_diagonal {f : C → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∃ B : Matrix C C ℂ, (diagonal fun x ↦ (f x : ℂ)) = star B * B := by
  refine ⟨diagonal fun x ↦ (√(f x) : ℂ), ?_⟩
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1
  funext x
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hf x)]

end Matrices

/-- The hopping terms among the terms of the Hamiltonian. -/
def hopTerms (V E P : Type*) [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq P] :
    Finset (E ⊕ V ⊕ P ⊕ (E × Bool)) :=
  univ.image fun i ↦ .inr (.inr (.inr i))

/-! ### The strength of the terms -/

section Strength

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n] {Λ : Lattice V E}
  {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e}
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

variable (hS : IsFermionSystem S τ Q) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {g p s : ℕ}
  {ε ν β₀ t₀ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε) (hν : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ ν)
  (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) {κ : ℝ} (hκ : 0 ≤ κ)

include hS hloop hg hp hsz hε hν hβ ht hκ

/-- The strength of all terms at a vertex. -/
theorem IsFermionSystem.sum_fermionicTerm_le (x : V) :
    ∑ i with x ∈ (𝕂).vertexSupport i, Real.exp (κ * #((𝕂).vertexSupport i)) *
      ‖(𝕂).fermionicTerm τ i‖ ≤ couplingStrength g p s 0 0 (Fintype.card n) ε ν β₀ t₀ 0 κ := by
  let Tb := termBounds elec helec mass hmass plaq β t (fun _ : Empty ↦ (∅ : Finset V))
    (fun _ ↦ (0 : Matrix ((E → G) × M) ((E → G) × M) ℂ)) hS hloop hg hp hsz (b := 0) (r := 0)
    (δ := 0) (fun _ ↦ by simp) (fun j ↦ j.elim) hε hν hβ ht (fun j ↦ j.elim)
  have hstr : Tb.strength κ = couplingStrength g p s 0 0 (Fintype.card n) ε ν β₀ t₀ 0 κ :=
    strength_termBounds _ _ _ _ _ _ _ _ _ _ _ _ _
  have h1 := Tb.siteStrength_le hκ x
  rw [hstr, sum_filter, Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, univ_eq_empty, sum_empty, add_zero] at h1
  rwa [sum_filter]

/-- The strength of the hopping terms at a vertex. -/
theorem IsFermionSystem.sum_hopTerms_le [DecidableEq P] (x : V) :
    ∑ i ∈ hopTerms V E P with x ∈ (𝕂).vertexSupport i, Real.exp (κ * #((𝕂).vertexSupport i)) *
      ‖(𝕂).fermionicTerm τ i‖ ≤ 2 * g * Real.exp (2 * κ) * t₀ * Fintype.card n := by
  let Tb := termBounds elec helec mass hmass plaq β t (fun _ : Empty ↦ (∅ : Finset V))
    (fun _ ↦ (0 : Matrix ((E → G) × M) ((E → G) × M) ℂ)) hS hloop hg hp hsz (b := 0) (r := 0)
    (δ := 0) (fun _ ↦ by simp) (fun j ↦ j.elim) hε hν hβ ht (fun j ↦ j.elim)
  have h1 := sum_mem_support_le (T := fun i ↦ ((𝕂).hop i).2.2.vertices)
    (h := fun i ↦ (𝕂).fermionicTerm τ (.inr (.inr (.inr i)))) hκ Tb.hopStrength.coe_nonneg
    (Tb.card_hops x) (fun i _ ↦ Tb.card_hop i) fun i _ ↦ Tb.norm_hop i
  rw [hopTerms, sum_filter, sum_image fun _ _ _ _ h ↦ by simpa using h]
  rw [sum_filter] at h1
  refine h1.trans (le_of_eq ?_)
  have h2 : (Tb.hops : ℝ) = (g : ℝ) * 2 := Nat.cast_mul g 2
  have h3 : (Tb.hopStrength : ℝ) = t₀ * Fintype.card n :=
    NNReal.coe_mul t₀ (Fintype.card n : ℝ≥0)
  have h4 : (Tb.hopSize : ℝ) = 2 := Nat.cast_ofNat
  rw [h2, h3, h4, mul_comm κ 2]
  ring

end Strength

variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n] {Λ : Lattice V E}
  {D : G →* Matrix n n ℂ} (χ : V → G →* ℂˣ) (σ : V → ℤˣ)

/-! ### The number of quarks -/

omit [Fintype V] [LinearOrder V] [LinearOrder n] in
/-- **The number of quarks at a vertex** in a configuration of its fermions, for any filling `σ`:
the number of the fermions at a vertex that is empty in the vacuum, `σ_v = 1`, and the number of
the holes at a vertex that is full. -/
def fillingDefect (v : V) (s : Finset n) : ℕ :=
  if σ v = 1 then #s else Fintype.card n - #s

omit [Fintype V] [LinearOrder V] [LinearOrder n] in
theorem fillingDefect_le (v : V) (s : Finset n) : fillingDefect σ v s ≤ Fintype.card n := by
  rw [fillingDefect]
  split_ifs
  · exact card_le_univ s
  · exact Nat.sub_le _ _

omit [Fintype V] [LinearOrder V] [LinearOrder n] in
/-- Without quarks the number of the fermions is fixed. -/
theorem card_eq_of_fillingDefect_eq_zero {v : V} {s s' : Finset n} (h : fillingDefect σ v s = 0)
    (h' : fillingDefect σ v s' = 0) : #s = #s' := by
  have h1 := card_le_univ s
  have h2 := card_le_univ s'
  rw [fillingDefect] at h h'
  split_ifs at h h' <;> omega

variable (Λ D) in
/-- The gauge system of fermions with several colours on any finite lattice. -/
abbrev latticeColourSystem := GroupElement.matrixSystem Λ fun v ↦ basisMatter D (χ v)

/-- The number of quarks at `v` as an operator, `LGT.GaugeSystem.excitationNumber`. -/
theorem excitationNumber_eq (v : V) :
    (latticeColourSystem Λ D χ).excitationNumber σ (fun _ ↦ numberOp n) (fun _ ↦ Fintype.card n)
      v = diagonal fun q ↦ (fillingDefect σ v (q.2 v) : ℂ) := by
  rw [excitationNumber, ← GroupElement.matrixSystem_matterEmb_diagEnd Λ
    (fun v ↦ basisMatter D (χ v)) v fun s ↦ (fillingDefect σ v s : ℂ)]
  congr 1
  refine Finsupp.lhom_ext fun s c ↦ ?_
  by_cases h : σ v = 1
  · simp [fillingDefect, h]
  · have h1 := card_le_univ s
    simp only [fillingDefect, h, ite_false, LinearMap.sub_apply, diagEnd_single]
    rw [Nat.cast_sub h1, sub_mul, Finsupp.single_sub]
    congr 1
    rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self]
    simp

/-- The square root of the number of quarks at `v`. -/
def defectRoot (v : V) : Matrix ((E → G) × (V → Finset n)) ((E → G) × (V → Finset n)) ℂ :=
  diagonal fun q ↦ (√(fillingDefect σ v (q.2 v)) : ℂ)

omit [Group G] in
theorem defectRoot_mul_self (v : V) : defectRoot (E := E) (G := G) (n := n) σ v * defectRoot σ v =
    diagonal fun q ↦ (fillingDefect σ v (q.2 v) : ℂ) := by
  rw [defectRoot, diagonal_mul_diagonal]
  congr 1
  funext q
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [Group G] in
theorem sum_defectRoot : ∑ v, defectRoot (E := E) (G := G) (n := n) σ v * defectRoot σ v =
    intDiagonal fun q ↦ ∑ v, (fillingDefect σ v (q.2 v) : ℤ) := by
  simp only [defectRoot_mul_self]
  ext x y
  rw [Matrix.sum_apply, intDiagonal, diagonal_apply]
  split_ifs with h
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-! ### The model as a system with heavy particles -/

section Model

variable [Invertible (Fintype.card G : ℂ)] (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  {elec : E → Module.End ℂ (G →₀ ℂ)} {helec : ∀ e, elec e ∈ (GroupElement.gaugeLink D).invariants}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

variable (elec helec plaq β t) in
/-- **The Hamiltonian without the mass** on any finite lattice: the electric term on every link, the
plaquettes with couplings `β`, and the hopping `t_e ψ†_x U ψ_y + h.c.` along every link. -/
def quenchModel : (latticeColourSystem Λ D χ).KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping _ elec helec (fun _ ↦ 0) (fun _ ↦ zero_mem _) plaq β t
    fun e ↦ star (t e)

/-- The projection on the states with a quark at one of the vertices of a set. -/
def defectProj (T : Finset V) :
    Matrix ((E → G) × (V → Finset n)) ((E → G) × (V → Finset n)) ℂ :=
  diagonal fun q ↦ if ∃ v ∈ T, fillingDefect σ v (q.2 v) ≠ 0 then 1 else 0

omit [Group G] [Invertible (Fintype.card G : ℂ)] in
theorem isStarProjection_defectProj (T : Finset V) :
    IsStarProjection (defectProj (E := E) (G := G) (n := n) σ T) where
  isIdempotentElem := by
    rw [IsIdempotentElem, defectProj, diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  isSelfAdjoint := by
    rw [IsSelfAdjoint, defectProj, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp

omit [Group G] in
omit [Invertible (Fintype.card G : ℂ)] in
theorem exists_sum_defectRoot_sub (T : Finset V) :
    ∃ B : Matrix ((E → G) × (V → Finset n)) ((E → G) × (V → Finset n)) ℂ,
      ∑ v ∈ T, defectRoot σ v * defectRoot σ v - defectProj σ T = star B * B := by
  have h1 : ∑ v ∈ T, defectRoot (E := E) (G := G) (n := n) σ v * defectRoot σ v - defectProj σ T =
      diagonal fun q ↦ ((∑ v ∈ T, (fillingDefect σ v (q.2 v) : ℝ) -
        if ∃ v ∈ T, fillingDefect σ v (q.2 v) ≠ 0 then 1 else 0 : ℝ) : ℂ) := by
    simp only [defectRoot_mul_self]
    ext x y
    rw [Matrix.sub_apply, Matrix.sum_apply, defectProj, diagonal_apply, diagonal_apply]
    by_cases h : x = y
    · subst h
      by_cases h' : ∃ v ∈ T, fillingDefect σ v (x.2 v) ≠ 0 <;> simp [h']
    · simp [h]
  rw [h1]
  refine exists_star_mul_self_diagonal fun q ↦ ?_
  split_ifs with h
  · obtain ⟨v, hv, h2⟩ := h
    have h3 : (1 : ℝ) ≤ fillingDefect σ v (q.2 v) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
    have h4 := single_le_sum (f := fun v ↦ (fillingDefect σ v (q.2 v) : ℝ))
      (fun v _ ↦ Nat.cast_nonneg _) hv
    linarith
  · rw [sub_zero]
    positivity

omit [Invertible (Fintype.card G : ℂ)] in
/-- **A hop creates quarks**: it has no matrix elements between states without quarks at its ends,
since it changes the number of the fermions there. -/
theorem compress_fermionHopping {x y : V} (hxy : y ≠ x) (p : Λ.Path x y) {T : Finset V}
    (hT : x ∈ T) :
    (1 - defectProj σ T) * (latticeColourSystem Λ D χ).fermionHopping (fun _ ↦ parityOp n) p *
      (1 - defectProj σ T) = 0 := by
  have h1 := (latticeColourSystem Λ D χ).isLadder_sum_matterEmb_fermionHopping
    (fun _ ↦ parityOp n) (fun _ ↦ numberOp n) (fun _ ↦ commute_number_parity)
    (fun v a ↦ isLadder_number_ψdag D (χ v) a) (fun v a ↦ isLadder_number_ψ D (χ v) a) {x} p
  rw [sum_singleton, ite_eq_left (mem_singleton_self x), ite_eq_right (by simpa using hxy),
    add_zero, IsLadder, one_smul, GroupElement.matrixSystem_matterEmb_diagEnd] at h1
  have h2 : (1 : Matrix ((E → G) × (V → Finset n)) ((E → G) × (V → Finset n)) ℂ) - defectProj σ T =
      diagonal fun q ↦ if ∃ v ∈ T, fillingDefect σ v (q.2 v) ≠ 0 then 0 else 1 := by
    rw [defectProj, ← diagonal_one, diagonal_sub]
    congr 1
    funext q
    split_ifs <;> simp
  rw [h2]
  ext q q'
  rw [mul_diagonal, diagonal_mul, Matrix.zero_apply]
  split_ifs with h h' h' <;> simp only [zero_mul, mul_zero, one_mul, mul_one]
  push Not at h h'
  have h3 := congrFun (congrFun h1 q) q'
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal,
    card_eq_of_fillingDefect_eq_zero σ (h x hT) (h' x hT), mul_comm, sub_self] at h3
  exact h3.symm

variable {ρ : P → P} {g p s : ℕ} {ε β₀ t₀ : ℝ≥0} {κ₀ κ' M J : ℝ}

omit [Invertible (Fintype.card G : ℂ)] in
theorem defectRoot_eq_matterEmb (v : V) : defectRoot (E := E) (G := G) (n := n) σ v =
    (latticeColourSystem Λ D χ).matterEmb v
      (diagEnd fun s ↦ (√(fillingDefect σ v s) : ℂ)) :=
  (GroupElement.matrixSystem_matterEmb_diagEnd Λ (fun v ↦ basisMatter D (χ v)) v
    fun s ↦ (√(fillingDefect σ v s) : ℂ)).symm

omit [Fintype P] in
omit [Invertible (Fintype.card G : ℂ)] in
/-- The electric terms and the plaquettes do not change the number of quarks. -/
theorem commute_fermionicTerm_quenchModel [DecidableEq P] :
    ∀ i ∉ hopTerms V E P,
      Commute ((quenchModel χ elec helec plaq β t).fermionicTerm (fun _ ↦ parityOp n) i)
        (∑ v, defectRoot σ v * defectRoot σ v) := by
  have hcommN : ∀ X, (∀ v a, Commute ((latticeColourSystem Λ D χ).matterEmb v a) X) →
      Commute X (∑ v, defectRoot σ v * defectRoot σ v) := fun X hX ↦
    Commute.sum_right _ _ _ fun v _ ↦ by
      rw [defectRoot_eq_matterEmb χ σ v, ← map_mul]
      exact (hX v _).symm
  rintro (e | v | q | i) hi
  · exact hcommN _ fun v a ↦ ((latticeColourSystem Λ D χ).link_matter_commute e v _ a).symm
  · change Commute ((latticeColourSystem Λ D χ).matterEmb v 0) _
    rw [map_zero]
    exact Commute.zero_left _
  · refine hcommN _ fun v a ↦ Commute.smul_right ?_ _
    exact Commute.sum_right _ _ _ fun i _ ↦
      (latticeColourSystem Λ D χ).commute_matterEmb_wilsonLine v a _ i i
  · exact absurd (mem_image_of_mem _ (mem_univ i)) hi

omit [Group G] [Invertible (Fintype.card G : ℂ)] in
theorem norm_defectRoot_sq_le (v : V) :
    ‖defectRoot (E := E) (G := G) (n := n) σ v‖ ^ 2 ≤ Fintype.card n := by
  rw [defectRoot, l2_opNorm_diagonal]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
    (Real.sqrt_nonneg (Fintype.card n))).2 fun q ↦ ?_) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast fillingDefect_le σ v _)

omit [Fintype G] in
omit [LinearOrder V] [DecidableEq E] [Group G] [Invertible (Fintype.card G : ℂ)] in
theorem isSelfAdjoint_defectRoot (v : V) :
    IsSelfAdjoint (defectRoot (E := E) (G := G) (n := n) σ v) := by
  rw [defectRoot, IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext q
  simp

omit [Fintype P] in
omit [Invertible (Fintype.card G : ℂ)] in
theorem compress_hopTerms [DecidableEq P] (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∀ i ∈ hopTerms V E P,
      (1 - defectProj σ ((quenchModel χ elec helec plaq β t).vertexSupport i)) *
        (quenchModel χ elec helec plaq β t).fermionicTerm (fun _ ↦ parityOp n) i *
          (1 - defectProj σ ((quenchModel χ elec helec plaq β t).vertexSupport i)) = 0 := by
  intro i hi
  obtain ⟨⟨e, b⟩, -, rfl⟩ := mem_image.1 hi
  have h1 : ∀ {x y : V} (_ : y ≠ x) (q : Λ.Path x y) (c : ℂ), (1 - defectProj σ q.vertices) *
      (c • (latticeColourSystem Λ D χ).fermionHopping (fun _ ↦ parityOp n) q) *
        (1 - defectProj σ q.vertices) = 0 := fun h q c ↦ by
    rw [mul_smul_comm, smul_mul_assoc,
      compress_fermionHopping χ σ h q q.fst_mem_vertices, smul_zero]
  cases b
  · exact h1 (hloop e).symm (.forward e (.nil (Λ.dst e))) (t e)
  · exact h1 (hloop e) (.backward e (.nil (Λ.src e))) (star (t e))

omit [Invertible (Fintype.card G : ℂ)] [Group G] [Fintype G] [DecidableEq G] [Fintype n]
  [LinearOrder n] in
theorem sum_compl_hopTerms [DecidableEq P] {B : Type*} [AddCommMonoid B]
    (f : E ⊕ V ⊕ P ⊕ (E × Bool) → B) : ∑ i ∈ (hopTerms V E P)ᶜ, f i =
      ∑ e, f (.inl e) + (∑ v, f (.inr (.inl v)) + ∑ q, f (.inr (.inr (.inl q)))) := by
  have h1 : (hopTerms V E P)ᶜ = univ.filter fun i ↦ ¬∃ j, .inr (.inr (.inr j)) = i := by
    ext i
    simp [hopTerms]
  rw [h1, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

variable (Λ D elec plaq β t) in
/-- **The data of a quench**: a finite lattice without loops of one link, with at most `g` links and
`p` plaquettes at a vertex and at most `s` vertices of a plaquette; self-adjoint electric terms of a
norm at most `ε`, couplings `|β| ≤ β₀` of the plaquettes and hopping amplitudes `|t_e| ≤ t₀`; the
strength `J = g e^{2 κ₀} (ε + 2 t₀ d_U) + p e^{s κ₀} β₀ d_U` of the terms without the mass at a
vertex (`LGT.couplingStrength`), and a mass `M ≥ λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. -/
structure IsQuenchCoupling (ρ : P → P) (g p s : ℕ) (ε β₀ t₀ : ℝ≥0) (κ₀ κ' M J : ℝ) : Prop where
  isSelfAdjoint_electric : ∀ e, IsSelfAdjoint ((latticeColourSystem Λ D χ).linkEmb e (elec e))
  isOrientationReversal : IsOrientationReversal G plaq β ρ
  vertices_reverse : ∀ q, (plaq (ρ q)).2.vertices = (plaq q).2.vertices
  src_ne_dst : ∀ e, Λ.src e ≠ Λ.dst e
  card_links_le : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g
  card_plaquettes_le : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p
  card_plaquette_le : ∀ q, #(plaq q).2.vertices ≤ s
  norm_electric_le : ∀ e, ‖(latticeColourSystem Λ D χ).linkEmb e (elec e)‖ ≤ ε
  norm_plaquette_le : ∀ q, ‖β q‖ ≤ β₀
  norm_hopping_le : ∀ e, ‖t e‖ ≤ t₀
  rate_nonneg : 0 ≤ κ'
  rate_lt : κ' < κ₀
  strength_eq : J = couplingStrength g p s 0 0 (Fintype.card n) ε 0 β₀ t₀ 0 κ₀
  strength_pos : 0 < J
  scale_le : energyScale J κ₀ κ' ≤ M

/-- **The strength of the hopping terms at a vertex**, `θ = 2 g e^{2 κ₀} t₀ d_U`. -/
def hopStrength (n : Type*) [Fintype n] (g : ℕ) (t₀ : ℝ≥0) (κ₀ : ℝ) : ℝ :=
  2 * g * Real.exp (2 * κ₀) * t₀ * Fintype.card n

variable (hQ : IsQuenchCoupling Λ D χ elec plaq β t ρ g p s ε β₀ t₀ κ₀ κ' M J)

namespace IsQuenchCoupling

include hD hQ

variable (helec) in
/-- **The model as a system with heavy particles** (`ManyBody.IsHeavySystem`). -/
theorem isHeavySystem [DecidableEq P] :
    IsHeavySystem (isFermionSystem_basisMatter Λ hD χ).net
      (quenchModel χ elec helec plaq β t).vertexSupport
      ((quenchModel χ elec helec plaq β t).fermionicTerm fun _ ↦ parityOp n) (hopTerms V E P)
      (defectRoot σ) κ₀ κ' M J (hopStrength n g t₀ κ₀) (Fintype.card n) where
  isSelfAdjoint_root := isSelfAdjoint_defectRoot σ
  root_mem v := by
    rw [defectRoot_eq_matterEmb χ σ v]
    refine matterEmb_mem_vertexNet _ (isFermionSystem_basisMatter Λ hD χ).isGaussLaw
      (mem_singleton_self v) ?_
    change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
    rw [diagEnd_mul, diagEnd_mul, mul_comm]
  norm_root_le := norm_defectRoot_sq_le σ
  exp_eq_one := by rw [sum_defectRoot]; exact exp_intDiagonal _
  star_gather := star_gather_linkHopping (isFermionSystem_basisMatter Λ hD χ)
    hQ.isSelfAdjoint_electric
    (fun v ↦ by rw [map_zero]; exact .zero _) hQ.isOrientationReversal
    hQ.vertices_reverse
  mem_region := (quenchModel χ elec helec plaq β t).fermionicTerm_mem_vertexNet
    (isFermionSystem_basisMatter Λ hD χ).isJWString (fun _ ↦ Commute.zero_right _)
    (isFermionSystem_basisMatter Λ hD χ).isGaussLaw
  nonempty := (quenchModel χ elec helec plaq β t).vertexSupport_nonempty
  rate_nonneg := hQ.rate_nonneg
  rate_lt := hQ.rate_lt
  strength_pos := hQ.strength_pos
  strength_le x := ((isFermionSystem_basisMatter Λ hD χ).sum_fermionicTerm_le hQ.src_ne_dst
    hQ.card_links_le hQ.card_plaquettes_le hQ.card_plaquette_le hQ.norm_electric_le (ν := 0)
    (fun v ↦ by rw [map_zero, norm_zero]; exact le_rfl) hQ.norm_plaquette_le hQ.norm_hopping_le
    (hQ.rate_nonneg.trans hQ.rate_lt.le) x).trans_eq
      (by rw [hQ.strength_eq, NNReal.coe_zero])
  creating_nonneg := by rw [hopStrength]; positivity
  commute_number := commute_fermionicTerm_quenchModel χ σ
  creating_le := (isFermionSystem_basisMatter Λ hD χ).sum_hopTerms_le hQ.src_ne_dst
    hQ.card_links_le hQ.card_plaquettes_le hQ.card_plaquette_le hQ.norm_electric_le (ν := 0)
    (fun v ↦ by rw [map_zero, norm_zero]; exact le_rfl) hQ.norm_plaquette_le hQ.norm_hopping_le
    (hQ.rate_nonneg.trans hQ.rate_lt.le)
  scale_le := hQ.scale_le

variable {ψ : (E → G) × (V → Finset n) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
  (h0 : ∀ q, (∃ v, fillingDefect σ v (q.2 v) ≠ 0) → ψ q = 0)

omit [Group G] in
omit [Invertible (Fintype.card G : ℂ)] hQ hD in
include h0 in
private theorem defectRoot_mean (v : V) :
    star ψ ⬝ᵥ (defectRoot σ v * defectRoot σ v) *ᵥ ψ = 0 := by
  have h1 : (defectRoot σ v * defectRoot σ v) *ᵥ ψ = 0 := by
    funext q
    rw [defectRoot_mul_self, mulVec_diagonal, Pi.zero_apply]
    by_cases h : fillingDefect σ v (q.2 v) = 0
    · rw [h, Nat.cast_zero, zero_mul]
    · rw [h0 q ⟨v, h⟩, mul_zero]
  rw [h1, dotProduct_zero]

variable (helec)

variable (M elec plaq β t) in
omit [Invertible (Fintype.card G : ℂ)] hQ hD in
/-- **The Hamiltonian** `M Σ_v n_v + H₀` with the numbers `n_v` of quarks at the vertices. -/
def _root_.LGT.FiniteGroupFermion.quenchHamiltonian :
    Matrix ((E → G) × (V → Finset n)) ((E → G) × (V → Finset n)) ℂ :=
  M • ∑ v, (latticeColourSystem Λ D χ).excitationNumber σ (fun _ ↦ numberOp n)
      (fun _ ↦ Fintype.card n) v +
    (quenchModel χ elec helec plaq β t).fermionicHamiltonian fun _ ↦ parityOp n

omit [Invertible (Fintype.card G : ℂ)] hQ hD in
theorem _root_.LGT.FiniteGroupFermion.quenchHamiltonian_eq :
    quenchHamiltonian χ σ elec helec plaq β t M =
      M • ∑ v, defectRoot σ v * defectRoot σ v +
        ∑ i, (quenchModel χ elec helec plaq β t).fermionicTerm (fun _ ↦ parityOp n) i := by
  simp only [quenchHamiltonian, excitationNumber_eq, defectRoot_mul_self]
  rfl

include hψ h0

/-- **The density of the quarks after a quench from a bare string.** Let `G` be a finite group, on
any finite lattice, and let `ψ` be **any** unit vector without quarks, for example a bare string of
electric flux of any length and shape. Under `M Σ_v n_v + H₀` the number of quarks satisfies

`Σ_v ⟨n_v⟩_t ≤ |V| (96 π² d_U (θ / M)² + 16 (J / M) (1 + 3 J |t|) e^{-(ln 2) M / λ₁})`

for all times `t` (`ManyBody.quenchDensity`). -/
theorem sum_excitationNumber_le (x : ℝ) :
    ∑ v, (star ψ ⬝ᵥ flow (quenchHamiltonian χ σ elec helec plaq β t M) x
        ((latticeColourSystem Λ D χ).excitationNumber σ (fun _ ↦ numberOp n)
          (fun _ ↦ Fintype.card n) v) *ᵥ ψ).re ≤
      Fintype.card V * quenchDensity κ₀ κ' M J (hopStrength n g t₀ κ₀) (Fintype.card n) x := by
  classical
  obtain ⟨ω, hω, hωX⟩ := exists_isState_vector hψ
  have h1 := (hQ.isHeavySystem χ σ hD helec).sum_number_le hω
    (fun v ↦ (hωX _).trans (defectRoot_mean σ h0 v)) x
  simp only [hωX] at h1
  simp only [quenchHamiltonian_eq, excitationNumber_eq, ← defectRoot_mul_self]
  exact h1

/-- **The energy of the gauge field after a quench from a bare string**: the mean of the electric
energy and of the plaquettes differs from its initial value at most by

`|V| ((4 π + 192 π² d_U) θ² / M + 32 J (1 + 3 J |t|) e^{-(ln 2) M / λ₁})`,

if `4 π θ ≤ M`. -/
theorem norm_gaugeEnergy_sub_le (hθ : 4 * Real.pi * hopStrength n g t₀ κ₀ ≤ M) (x : ℝ) :
    ‖star ψ ⬝ᵥ flow (quenchHamiltonian χ σ elec helec plaq β t M) x
          (∑ e, (latticeColourSystem Λ D χ).linkEmb e (elec e) +
            ∑ q, β q • (latticeColourSystem Λ D χ).wilsonLoop (plaq q).2) *ᵥ ψ -
        star ψ ⬝ᵥ (∑ e, (latticeColourSystem Λ D χ).linkEmb e (elec e) +
          ∑ q, β q • (latticeColourSystem Λ D χ).wilsonLoop (plaq q).2) *ᵥ ψ‖ ≤
      Fintype.card V * ((4 * Real.pi + 192 * Real.pi ^ 2 * Fintype.card n) *
          (hopStrength n g t₀ κ₀ ^ 2 / M) +
        32 * J * (1 + 3 * J * |x|) * Real.exp (-(Real.log 2 * (M / energyScale J κ₀ κ')))) := by
  classical
  obtain ⟨ω, hω, hωX⟩ := exists_isState_vector hψ
  have hS := hQ.isHeavySystem χ σ hD helec
  have h1 := hS.norm_sum_commuting_sub_le hω
    (fun v ↦ (hωX _).trans (defectRoot_mean σ h0 v))
    (q := fun i ↦ defectProj σ ((quenchModel χ elec helec plaq β t).vertexSupport i))
    (fun i ↦ isStarProjection_defectProj σ _)
    (compress_hopTerms χ σ hQ.src_ne_dst) (fun i _ ↦ exists_sum_defectRoot_sub σ _) hθ x
  obtain ⟨ρ', -, hρX⟩ := hω.flow hS.isSelfAdjoint_hamiltonian x
  simp only [← hρX] at h1
  rw [quenchHamiltonian_eq, ← hωX, ← hωX, ← hρX]
  refine le_of_eq_of_le (congrArg _ ?_) h1
  rw [sum_sub_distrib, ← map_sum, ← map_sum]
  have h2 : ∑ i ∈ (hopTerms V E P)ᶜ, (quenchModel χ elec helec plaq β t).fermionicTerm
      (fun _ ↦ parityOp n) i = ∑ e, (latticeColourSystem Λ D χ).linkEmb e (elec e) +
        ∑ q, β q • (latticeColourSystem Λ D χ).wilsonLoop (plaq q).2 := by
    rw [sum_compl_hopTerms]
    refine congrArg _ ?_
    have h3 : ∀ v : V, (quenchModel χ elec helec plaq β t).fermionicTerm (fun _ ↦ parityOp n)
        (.inr (.inl v)) = 0 := fun v ↦ map_zero ((latticeColourSystem Λ D χ).matterEmb v)
    rw [sum_eq_zero fun v _ ↦ h3 v, zero_add]
    rfl
  rw [h2]

end IsQuenchCoupling

end Model

end FiniteGroupFermion

end LGT
