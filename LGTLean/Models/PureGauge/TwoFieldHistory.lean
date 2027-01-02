/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldHamiltonian
import LGTLean.Net.HistoryLevels
import LGTLean.Net.LevelCount
import LGTLean.Realization.HaarHolonomy

/-!
# The histories of the gauge theory of a finite group in two fields

Let `G` be a finite group with `q` elements, on any finite lattice with plaquettes, and

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

(`LGT.GroupElement.twoFieldHamiltonian`). With `C = a |E| + b |P| + J |V| + h |E|` the operator
`C - H` is the sum of the following events (`LGT.EventHistory.Rates`):

* each link gets each value with the rate `a/q`;
* at each vertex each gauge transformation acts with the rate `J/q`;
* each plaquette with trivial holonomy has marks with the rate `b`, and each link with the value one
  has marks with the rate `h`.

* `LGT.GroupElement.twoFieldHamiltonian_ofReal`: this identity.
* `LGT.GroupElement.exists_pos_eigenvector`: a positive eigenvector, for `a > 0`.
* `LGT.GroupElement.twoFieldGeometry`: the cells. There is one for each plaquette and one for each
  link. Two cells are near if each has a link at the same vertex.
* `LGT.GroupElement.finrank_le_of_chainBound`: **if the weight of the chains of bad cells is small
  as in `LGT.EventHistory.ChainBound`, then a space of states with energies below `E₀ + g/n` has
  dimension at most `n`**, `E₀` the lowest energy; `n = 2` if cells of both kinds are good, and
  `n = 1` if only one kind is. This holds for any connected lattice; the bound on the weight is a
  hypothesis. On the square torus it is proved for groups of large order in
  `LGTLean/Examples/TwoFieldChains.lean`.
-/

open Finset Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open EventHistory

variable {G : Type*} [Group G] {V E P : Type*} (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-! ### Links, constraints and rates -/

variable (G) in
/-- **The links and the gauge transformations at the vertices.** -/
def gaugeLines : Lines E V G G where
  ends e := {Λ.src e, Λ.dst e}
  move e r x := (r (Λ.src e)).getD 1 * x * ((r (Λ.dst e)).getD 1)⁻¹
  move_congr e r r' h := by
    rw [h _ (.inl rfl), h _ (.inr rfl)]

/-- **The constraints**: trivial holonomy of a plaquette, and the value one of a link. -/
def twoFieldSat : P ⊕ E → (E → G) → Prop :=
  Sum.elim (fun p g ↦ (plaq p).2.holonomy g = 1) fun e g ↦ g e = 1

/-- The links in a constraint. -/
def twoFieldSupp : P ⊕ E → Set E := Sum.elim (fun p ↦ {e | e ∈ (plaq p).2.linkList}) fun e ↦ {e}

variable (G V E P) in
/-- **The rates.** -/
def twoFieldRates [Fintype G] (a b J h : ℝ) : Rates E V (P ⊕ E) G G where
  turn _ _ := J * (Fintype.card G : ℝ)⁻¹
  new _ _ := a * (Fintype.card G : ℝ)⁻¹
  mark := Sum.elim (fun _ ↦ b) fun _ ↦ h

/-- The moves that keep the value one of the links: none, or that by one. -/
def IsNeutral (_ : V) (k : Option G) : Prop := k.getD 1 = 1

theorem gaugeLines_none (e : E) : (gaugeLines G Λ).move e (fun _ ↦ none) = id := by
  funext x
  simp [gaugeLines]

theorem gaugeLines_neutral (e : E) (r : V → Option G)
    (hr : ∀ v ∈ (gaugeLines G Λ).ends e, IsNeutral v (r v)) : (gaugeLines G Λ).move e r 1 = 1 := by
  have h1 : (r (Λ.src e)).getD 1 = 1 := hr _ (.inl rfl)
  have h2 : (r (Λ.dst e)).getD 1 = 1 := hr _ (.inr rfl)
  simp [gaugeLines, h1, h2]

theorem twoFieldSat_congr (c : P ⊕ E) (g g' : E → G) (h : ∀ e ∈ twoFieldSupp Λ plaq c, g e = g' e)
    (hc : twoFieldSat Λ plaq c g) : twoFieldSat Λ plaq c g' := by
  rcases c with p | e
  · exact ((plaq p).2.holonomy_congr h).symm.trans hc
  · exact (h e rfl).symm.trans hc

/-! ### The cells -/

theorem mem_twoFieldSupp_inr (e : E) : e ∈ twoFieldSupp Λ plaq (.inr e) := Set.mem_singleton e

/-- The cells at a vertex: the plaquettes and the links with a link at the vertex. -/
def cellsAt (v : V) : Set (P ⊕ E) :=
  {c | ∃ e ∈ twoFieldSupp Λ plaq c, v = Λ.src e ∨ v = Λ.dst e}

/-- Two cells are near if each has a link at the same vertex. -/
def CellNear (c c' : P ⊕ E) : Prop := ∃ v, c ∈ cellsAt Λ plaq v ∧ c' ∈ cellsAt Λ plaq v

variable (G) in
/-- **The cells**: one for each plaquette and one for each link. A link is in its own cell and in
those of the plaquettes around it. -/
def twoFieldGeometry (hplaq : ∀ p, (plaq p).2.linkList ≠ []) :
    Geometry (CellNear Λ plaq) (gaugeLines G Λ) (twoFieldSupp Λ plaq) where
  link e := {c | e ∈ twoFieldSupp Λ plaq c}
  vertex := cellsAt Λ plaq
  cell := id
  link_nonempty e := ⟨.inr e, rfl⟩
  cell_nonempty := by
    rintro (p | e)
    · exact List.exists_mem_of_ne_nil _ (hplaq p)
    · exact ⟨e, rfl⟩
  near_vertex v _ hc _ hc' := ⟨v, hc, hc'⟩
  near_link e _ hc _ hc' := ⟨Λ.src e, ⟨e, hc, .inl rfl⟩, e, hc', .inl rfl⟩
  link_subset e _ hv _ hc := ⟨e, hc, hv⟩
  cell_mem _ _ he := he

variable {Λ plaq} in
theorem CellNear.symm {c c' : P ⊕ E} (hc : CellNear Λ plaq c c') : CellNear Λ plaq c' c :=
  let ⟨v, h1, h2⟩ := hc
  ⟨v, h2, h1⟩

variable {Λ plaq}

/-- Each cell is at some vertex. -/
theorem exists_mem_cellsAt (hplaq : ∀ p, (plaq p).2.linkList ≠ []) (c : P ⊕ E) :
    ∃ v, c ∈ cellsAt Λ plaq v := by
  rcases c with p | e
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hplaq p)
    exact ⟨Λ.src e, e, he, .inl rfl⟩
  · exact ⟨Λ.src e, e, rfl, .inl rfl⟩

theorem cellNear_refl (hplaq : ∀ p, (plaq p).2.linkList ≠ []) (c : P ⊕ E) : CellNear Λ plaq c c :=
  let ⟨v, hv⟩ := exists_mem_cellsAt hplaq c
  ⟨v, hv, hv⟩

/-- The cells at the two ends of a path are connected. -/
theorem reflTransGen_of_path : ∀ {x y : V}, Λ.Path x y → ∀ {c c' : P ⊕ E},
    c ∈ cellsAt Λ plaq x → c' ∈ cellsAt Λ plaq y → Relation.ReflTransGen (CellNear Λ plaq) c c'
  | x, _, .nil _, _, _, hc, hc' => .single ⟨x, hc, hc'⟩
  | _, _, .forward e p, _, _, hc, hc' =>
    (reflTransGen_of_path p (c := .inr e) ⟨e, mem_twoFieldSupp_inr Λ plaq e, .inr rfl⟩ hc').head
      ⟨_, hc, e, mem_twoFieldSupp_inr Λ plaq e, .inl rfl⟩
  | _, _, .backward e p, _, _, hc, hc' =>
    (reflTransGen_of_path p (c := .inr e) ⟨e, mem_twoFieldSupp_inr Λ plaq e, .inl rfl⟩ hc').head
      ⟨_, hc, e, mem_twoFieldSupp_inr Λ plaq e, .inr rfl⟩

/-- **On a connected lattice the cells are connected.** -/
theorem reflTransGen_cellNear (hplaq : ∀ p, (plaq p).2.linkList ≠ [])
    (hΛ : ∀ x y, Nonempty (Λ.Path x y)) (c c' : P ⊕ E) :
    Relation.ReflTransGen (CellNear Λ plaq) c c' := by
  obtain ⟨v, hv⟩ := exists_mem_cellsAt hplaq c
  obtain ⟨w, hw⟩ := exists_mem_cellsAt hplaq c'
  exact reflTransGen_of_path (hΛ v w).some hv hw

/-! ### The Hamiltonian -/

section Operator

variable [Fintype G] [DecidableEq G] [DecidableEq V] [DecidableEq E] [DecidableEq P]
  [Fintype V] [Fintype E] [Fintype P] {a b J h : ℝ}

variable (Λ plaq a b J h) in
/-- The operator `C - H` on real functions, as a matrix. -/
def eventMatrix : Matrix (E → G) (E → G) ℝ :=
  (twoFieldRates G V E P a b J h).matrix (gaugeLines G Λ) (twoFieldSat Λ plaq)

variable (V E P a b J h) in
/-- The constant `C = a |E| + b |P| + J |V| + h |E|`. -/
def totalCoupling : ℝ :=
  a * Fintype.card E + b * Fintype.card P + (J * Fintype.card V + h * Fintype.card E)

theorem eventMatrix_mulVec (F : (E → G) → ℝ) (g : E → G) :
    (eventMatrix Λ plaq a b J h *ᵥ F) g =
      a * ∑ e, (Fintype.card G : ℝ)⁻¹ * ∑ x, F (Function.update g e x) +
        b * ∑ p, (if (plaq p).2.holonomy g = 1 then F g else 0) +
        (J * ∑ v, (Fintype.card G : ℝ)⁻¹ * ∑ x, F (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g) +
          h * ∑ e, if g e = 1 then F g else 0) := by
  classical
  have h1 : ∀ (v : V) (x : G), (fun e ↦ (gaugeLines G Λ).move e
      (Function.update (fun _ ↦ none) v (some x)) (g e)) =
        gaugeAct (Λ := Λ) (Pi.mulSingle v x) g := fun v x ↦ by
    have h2 : ∀ w, (Function.update (fun _ : V ↦ (none : Option G)) v (some x) w).getD 1 =
        (Pi.mulSingle v x : V → G) w := fun w ↦ by
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
    funext e
    simp only [gaugeLines, gaugeAct, h2]
  rw [eventMatrix, ← Rates.op_eq_mulVec _ (gaugeLines_none Λ), Rates.op]
  have h2 : ∀ (Q : Prop) (i i' : Decidable Q), (@ite ℝ Q i (F g) 0) = @ite ℝ Q i' (F g) 0 :=
    fun Q i i' ↦ by congr!
  have h3 : ∀ p, (@ite ℝ (twoFieldSat Λ plaq (.inl p) g) (Classical.propDecidable _) (F g) 0) =
      if (plaq p).2.holonomy g = 1 then F g else 0 := fun p ↦ h2 _ _ _
  have h4 : ∀ e, (@ite ℝ (twoFieldSat Λ plaq (.inr e) g) (Classical.propDecidable _) (F g) 0) =
      if g e = 1 then F g else 0 := fun e ↦ h2 _ _ _
  simp only [h1, twoFieldRates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h3, h4,
    mul_sum, mul_assoc]
  ring

/-- **The Hamiltonian on real functions** is a constant minus the sum of the events. -/
theorem twoFieldHamiltonian_ofReal (F : (E → G) → ℝ) (g : E → G) :
    twoFieldHamiltonian Λ plaq a b J h (WithLp.toLp 2 fun g ↦ (F g : ℂ)) g =
      ((totalCoupling V E P a b J h * F g - (eventMatrix Λ plaq a b J h *ᵥ F) g : ℝ) : ℂ) := by
  rw [eventMatrix_mulVec, totalCoupling]
  have h1 : ∀ (Q : Prop) [Decidable Q], (if Q then (F g : ℂ) else 0) =
      ((if Q then F g else 0 : ℝ) : ℂ) := fun Q _ ↦ by split_ifs <;> simp
  simp only [twoFieldHamiltonian, waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, linkAverage_apply,
    flatPart_apply, vertexAverage_apply, unitPart_apply]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h1]
  push_cast
  ring

theorem isHermitian_eventMatrix :
    (eventMatrix Λ plaq a b J h : Matrix (E → G) (E → G) ℝ).IsHermitian := by
  have h1 : ∀ x y : E → G, ((eventMatrix Λ plaq a b J h x y : ℝ) : ℂ) =
      ((totalCoupling V E P a b J h * (Pi.single y 1 : (E → G) → ℝ) x : ℝ) : ℂ) -
        ⟪EuclideanSpace.single x (1 : ℂ), twoFieldHamiltonian Λ plaq a b J h
          (EuclideanSpace.single y 1)⟫_ℂ := fun x y ↦ by
    have h2 : (EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ (E → G)) =
        WithLp.toLp 2 fun g ↦ ((Pi.single y 1 : (E → G) → ℝ) g : ℂ) := by
      ext g
      by_cases hg : g = y
      · subst hg; simp
      · simp [hg]
    rw [EuclideanSpace.inner_single_left, h2, twoFieldHamiltonian_ofReal, mulVec_single_one]
    simp
  ext x y
  rw [conjTranspose_apply, star_trivial]
  have h3 := isSymmetric_twoFieldHamiltonian (G := G) Λ plaq a b J h
    (EuclideanSpace.single x 1) (EuclideanSpace.single y 1)
  have h4 : ∀ x y : E → G, ⟪EuclideanSpace.single x (1 : ℂ), twoFieldHamiltonian Λ plaq a b J h
      (EuclideanSpace.single y 1)⟫_ℂ = ((totalCoupling V E P a b J h *
        (Pi.single y 1 : (E → G) → ℝ) x - eventMatrix Λ plaq a b J h x y : ℝ) : ℂ) := fun x y ↦ by
    rw [Complex.ofReal_sub, h1]
    ring
  rw [← inner_conj_symm, h4, h4, Complex.conj_ofReal, Complex.ofReal_inj] at h3
  have h5 : (Pi.single y 1 : (E → G) → ℝ) x = (Pi.single x 1 : (E → G) → ℝ) y := by
    simp [Pi.single_apply, eq_comm]
  rw [h5] at h3
  linarith

/-- The entries are not negative. -/
theorem eventMatrix_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (g g' : E → G) :
    0 ≤ eventMatrix Λ plaq a b J h g g' := by
  have h1 := eventMatrix_mulVec (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J) (h := h)
    (Pi.single g' 1) g
  rw [mulVec_single_one] at h1
  have h2 : ∀ x : E → G, 0 ≤ (Pi.single g' 1 : (E → G) → ℝ) x := fun x ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have h3 : ∀ (Q : Prop) [Decidable Q], 0 ≤ if Q then (Pi.single g' 1 : (E → G) → ℝ) g else 0 :=
    fun Q _ ↦ by split_ifs <;> simp [h2]
  refine le_of_le_of_eq ?_ h1.symm
  refine add_nonneg (add_nonneg (mul_nonneg ha (sum_nonneg fun e _ ↦ ?_))
    (mul_nonneg hb (sum_nonneg fun p _ ↦ h3 _))) (add_nonneg (mul_nonneg hJ
      (sum_nonneg fun v _ ↦ ?_)) (mul_nonneg hh (sum_nonneg fun e _ ↦ h3 _)))
  all_goals exact mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ h2 _)

/-- The entry for a new value of a link is positive. -/
theorem eventMatrix_pos (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (g : E → G) (e : E)
    (x : G) : 0 < eventMatrix Λ plaq a b J h g (Function.update g e x) := by
  have h1 : ∀ a b J h : ℝ, eventMatrix Λ plaq a b J h g (Function.update g e x) =
      (eventMatrix Λ plaq a b J h *ᵥ Pi.single (Function.update g e x) 1) g := fun a b J h ↦ by
    rw [mulVec_single_one]
    rfl
  have h2 : eventMatrix Λ plaq a b J h g (Function.update g e x) =
      a * (∑ e', (Fintype.card G : ℝ)⁻¹ * ∑ y, (Pi.single (Function.update g e x) 1 :
        (E → G) → ℝ) (Function.update g e' y)) +
          eventMatrix Λ plaq 0 b J h g (Function.update g e x) := by
    rw [h1, h1 0, eventMatrix_mulVec, eventMatrix_mulVec]
    ring
  rw [h2]
  have h3 : ∀ y : E → G, 0 ≤ (Pi.single (Function.update g e x) 1 : (E → G) → ℝ) y := fun y ↦ by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  refine add_pos_of_pos_of_nonneg (mul_pos ha (sum_pos' (fun e' _ ↦ mul_nonneg (by positivity)
    (sum_nonneg fun y _ ↦ h3 _)) ⟨e, mem_univ e, mul_pos (by positivity)
      (sum_pos' (fun y _ ↦ h3 _) ⟨x, mem_univ x, ?_⟩)⟩)) (eventMatrix_nonneg le_rfl hb hJ hh _ _)
  simp

/-- **A positive eigenvector.** -/
theorem exists_pos_eigenvector (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    ∃ (l : ℝ) (Ω : (E → G) → ℝ), (∀ x, 0 < Ω x) ∧ eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω := by
  refine PositiveEigenvector.exists_pos isHermitian_eventMatrix
    (fun _ _ _ ↦ eventMatrix_nonneg ha.le hb hJ hh _ _) fun Z ⟨g₀, h0⟩ hcl ↦ ?_
  have hstep : ∀ g ∈ Z, ∀ e x, Function.update g e x ∈ Z := fun g hg e x ↦ by
    by_cases hne : g = Function.update g e x
    · rwa [← hne]
    · exact hcl g hg _ hne (eventMatrix_pos ha hb hJ hh g e x)
  refine Set.eq_univ_of_forall fun g ↦ ?_
  have h2 : ∀ s : Finset E, (fun e ↦ if e ∈ s then g e else g₀ e) ∈ Z := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert e s he ih =>
      convert hstep _ ih e (g e) using 1
      funext e'
      by_cases h3 : e' = e
      · subst h3; simp
      · simp [h3]
  simpa using h2 univ

/-- **The energy** in terms of the real and the imaginary part. -/
theorem re_inner_twoFieldHamiltonian (f : EuclideanSpace ℂ (E → G)) :
    RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ =
      totalCoupling V E P a b J h * ‖f‖ ^ 2 -
        ∑ g, ((f g).re * (eventMatrix Λ plaq a b J h *ᵥ fun g ↦ (f g).re) g +
          (f g).im * (eventMatrix Λ plaq a b J h *ᵥ fun g ↦ (f g).im) g) := by
  have h1 : f = WithLp.toLp 2 (fun g ↦ ((f g).re : ℂ)) +
      Complex.I • WithLp.toLp 2 fun g ↦ ((f g).im : ℂ) := by
    ext g
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have h2 : ∀ g, twoFieldHamiltonian Λ plaq a b J h f g =
      ((totalCoupling V E P a b J h * (f g).re -
        (eventMatrix Λ plaq a b J h *ᵥ fun g ↦ (f g).re) g : ℝ) : ℂ) + Complex.I *
          ((totalCoupling V E P a b J h * (f g).im -
            (eventMatrix Λ plaq a b J h *ᵥ fun g ↦ (f g).im) g : ℝ) : ℂ) := fun g ↦ by
    conv_lhs => rw [h1]
    rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, twoFieldHamiltonian_ofReal,
      twoFieldHamiltonian_ofReal, smul_eq_mul]
  rw [EuclideanSpace.norm_sq_eq, mul_sum, ← sum_sub_distrib, PiLp.inner_apply, map_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [h2, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **The lowest energy** is the constant minus the eigenvalue of the positive eigenvector. -/
theorem lowest_eq_sub (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l E₀ : ℝ}
    {Ω : (E → G) → ℝ} (hΩ : ∀ x, 0 < Ω x) (hl : eventMatrix Λ plaq a b J h *ᵥ Ω = l • Ω)
    {f : EuclideanSpace ℂ (E → G)} (hf : f ≠ 0)
    (hE : twoFieldHamiltonian Λ plaq a b J h f = (E₀ : ℂ) • f)
    (hlow : ∀ f' : EuclideanSpace ℂ (E → G),
      E₀ * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ) :
    l = totalCoupling V E P a b J h - E₀ := by
  set C := totalCoupling V E P a b J h with hC
  have hn : ∀ f : EuclideanSpace ℂ (E → G), ‖f‖ ^ 2 = ∑ g, (f g).re ^ 2 + ∑ g, (f g).im ^ 2 :=
    fun f ↦ by
      rw [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
  refine le_antisymm ?_ ?_
  · have h1 := hlow (WithLp.toLp 2 fun g ↦ (Ω g : ℂ))
    rw [re_inner_twoFieldHamiltonian, hn] at h1
    have h2 : 0 < ∑ g, Ω g ^ 2 := sum_pos (fun g _ ↦ pow_pos (hΩ g) 2) univ_nonempty
    have h3 : ∑ g, Ω g * (l • Ω) g = l * ∑ g, Ω g ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hl, h3, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h1
    nlinarith
  · have h1 := re_inner_twoFieldHamiltonian (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J)
      (h := h) f
    have h2 : RCLike.re ⟪f, (E₀ : ℂ) • f⟫_ℂ = E₀ * ‖f‖ ^ 2 := by
      have h3 : ⟪f, (E₀ : ℂ) • f⟫_ℂ = ((E₀ * ‖f‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [h3]
      exact Complex.ofReal_re _
    rw [hE, h2, ← hC] at h1
    have h3 := fun u : (E → G) → ℝ ↦ LevelCount.sum_mul_mulVec_le
      (isHermitian_eventMatrix (Λ := Λ) (plaq := plaq) (a := a) (b := b) (J := J) (h := h))
        (fun x y _ ↦ eventMatrix_nonneg ha hb hJ hh x y) hΩ hl u
    have h4 : 0 < ‖f‖ ^ 2 := by positivity
    have h5 := add_le_add (h3 fun g ↦ (f g).re) (h3 fun g ↦ (f g).im)
    rw [← mul_add, ← hn, ← sum_add_distrib] at h5
    refine le_of_mul_le_mul_right ?_ h4
    linarith

/-- **At most `n` levels near the lowest energy, if the weight of the families of `n + 1` histories
without a choice is small.** On any lattice. -/
theorem finrank_le_of_stuckBound {ok : Bool → Prop} {n : ℕ} (hn : 0 < n) {k₀ : ℕ → ℕ} (ha : 0 < a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hplaq : ∀ p, (plaq p).2.linkList ≠ []) {E₀ g τ : ℝ}
    {f : EuclideanSpace ℂ (E → G)} (hf : f ≠ 0)
    (hE : twoFieldHamiltonian Λ plaq a b J h f = (E₀ : ℂ) • f)
    (hlow : ∀ f' : EuclideanSpace ℂ (E → G),
      E₀ * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ)
    (hg : 0 < g) (hτ : 0 < τ)
    (hbound : StuckBound (twoFieldGeometry G Λ plaq hplaq) 1 IsNeutral ok n k₀ (twoFieldSat Λ plaq)
      (twoFieldRates G V E P a b J h) τ (totalCoupling V E P a b J h - E₀) g)
    (W : Submodule ℂ (EuclideanSpace ℂ (E → G)))
    (hW : ∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ <
      (E₀ + g / n) * ‖f‖ ^ 2) : Module.finrank ℂ W ≤ n := by
  obtain ⟨l, Ω, hΩ, hl⟩ := exists_pos_eigenvector (Λ := Λ) (plaq := plaq) (G := G) ha hb hJ hh
  have h1 := lowest_eq_sub ha.le hb hJ hh hΩ hl hf hE hlow
  rw [← h1] at hbound
  have hq : 0 ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  have h2 := card_levels_le_of_stuckBound hn (fun _ _ ↦ mul_nonneg hJ hq)
    (fun _ _ ↦ mul_nonneg ha.le hq) (by rintro (_ | _); exacts [hb, hh]) (gaugeLines_none Λ)
      (fun _ _ ↦ CellNear.symm) (gaugeLines_neutral Λ) (twoFieldSat_congr Λ plaq)
        isHermitian_eventMatrix hΩ hl hg hτ hbound
  let e := (WithLp.linearEquiv 2 ℂ ((E → G) → ℂ))
  have h3 := LevelCount.finrank_le_of_card_le _ h2 (W.map (e : _ →ₗ[ℂ] _)) (by
    rintro _ ⟨f, hfW, rfl⟩ hne
    have h4 := hW f hfW fun h0 ↦ hne (by rw [h0, map_zero])
    rw [re_inner_twoFieldHamiltonian, EuclideanSpace.norm_sq_eq] at h4
    change (l - g / n) * ∑ x, ‖f x‖ ^ 2 < _
    rw [h1]
    change _ < ∑ x, ((f x).re * (eventMatrix Λ plaq a b J h *ᵥ fun y ↦ (f y).re) x +
      (f x).im * (eventMatrix Λ plaq a b J h *ᵥ fun y ↦ (f y).im) x)
    linarith)
  rwa [LinearEquiv.finrank_map_eq] at h3

/-- **At most `n` levels near the lowest energy, if the weight of the chains of bad cells is
small** for `n + 1` copies and at most `n` allowed kinds of good cells. On any connected lattice,
with plaquettes that have links. -/
theorem finrank_le_of_chainBound {ok : Bool → Prop} {n : ℕ} (hn : 0 < n) (hok : FewKinds ok n)
    (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    (hplaq : ∀ p, (plaq p).2.linkList ≠ []) (hΛ : ∀ x y, Nonempty (Λ.Path x y)) {E₀ g τ : ℝ}
    {f : EuclideanSpace ℂ (E → G)} (hf : f ≠ 0)
    (hE : twoFieldHamiltonian Λ plaq a b J h f = (E₀ : ℂ) • f)
    (hlow : ∀ f' : EuclideanSpace ℂ (E → G),
      E₀ * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ)
    (hg : 0 < g) (hτ : 0 < τ)
    (hbound : ChainBound (twoFieldGeometry G Λ plaq hplaq) 1 IsNeutral ok n (twoFieldSat Λ plaq)
      (twoFieldRates G V E P a b J h) τ (totalCoupling V E P a b J h - E₀) g)
    (W : Submodule ℂ (EuclideanSpace ℂ (E → G)))
    (hW : ∀ f ∈ W, f ≠ 0 → RCLike.re ⟪f, twoFieldHamiltonian Λ plaq a b J h f⟫_ℂ <
      (E₀ + g / n) * ‖f‖ ^ 2) : Module.finrank ℂ W ≤ n := by
  have hq : 0 ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  exact finrank_le_of_stuckBound hn ha hb hJ hh hplaq hf hE hlow hg hτ
    (hbound.stuckBound hn hok (fun _ _ ↦ mul_nonneg hJ hq) (fun _ _ ↦ mul_nonneg ha.le hq)
      (by rintro (_ | _); exacts [hb, hh]) (cellNear_refl hplaq) (fun _ _ ↦ CellNear.symm)
        (reflTransGen_cellNear hplaq hΛ) hτ) W hW

end Operator

end LGT.GroupElement

end
