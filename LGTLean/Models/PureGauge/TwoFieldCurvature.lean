/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Models.PureGauge.LargeGroupEnergy
import LGTLean.Models.PureGauge.StrongFields
import LGTLean.Net.GapCurvature

/-!
# The energy in two fields has no corner where the gap is uniform, on any lattices

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of
the links of a finite lattice with plaquettes, for a finite group `G` of any order
(`LGT.GroupElement.twoFieldHamiltonian`). Let the plaquettes and the stars of the vertices have at
most `k` links.

* `LGT.GroupElement.curvature_le`: the double commutator of `H` with
  `V = Σ_e (x (1 - P_e) + y (1 - P'_e))` is at most of the order of the size of the lattice.
* `LGT.GroupElement.exists_hasDerivAt_energy_of_lattices`: **let a sequence of lattices have at most
  `ν N_n` links, plaquettes and vertices. If at all couplings `(a + t x, h + t y)` of a segment the
  gap is at least `g > 0` on all of them, and the lowest energies divided by `N_n` converge, then
  the limit is differentiable** in `t` at every inner point of the segment.

The square torus is the case `LGTLean/Examples/GapDifferentiable.lean`. The existence of the limit
is a hypothesis.
-/

open Finset Filter Topology Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

/-! ### Operators of different links commute -/

section Commute

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

omit [Group G] [DecidableEq G] [Fintype E] in
theorem commute_linkAverage {e e' : E} (h : e ≠ e') :
    Commute (linkAverage (G := G) e) (linkAverage e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [update_comm h]

omit [Fintype G] [DecidableEq E] [Fintype E] in
theorem commute_unitPart (e e' : E) : Commute (unitPart (G := G) e) (unitPart e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply]
  split_ifs <;> rfl

omit [Fintype E] in
theorem commute_linkAverage_unitPart {e e' : E} (h : e ≠ e') :
    Commute (linkAverage (G := G) e) (unitPart e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, unitPart_apply, update_of_ne h.symm]
  split_ifs <;> simp

variable (Λ : Lattice V E)

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem commute_linkAverage_flatPart {v : V} (ℓ : Λ.Path v v) {e : E}
    (h : ∀ (g : E → G) x, ℓ.holonomy (update g e x) = ℓ.holonomy g) :
    Commute (linkAverage (G := G) e) (flatPart Λ ℓ) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, flatPart_apply, h]
  split_ifs <;> simp

omit [Fintype G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem commute_unitPart_flatPart {v : V} (ℓ : Λ.Path v v) (e : E) :
    Commute (unitPart (G := G) e) (flatPart Λ ℓ) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply, flatPart_apply]
  split_ifs <;> rfl

omit [Fintype G] [DecidableEq G] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaugeAct_single_apply {v : V} {e : E} (h1 : Λ.src e ≠ v) (h2 : Λ.dst e ≠ v) (x : G)
    (g : E → G) : gaugeAct (Λ := Λ) (Pi.mulSingle v x) g e = g e := by
  simp [gaugeAct, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

omit [DecidableEq E] [Fintype V] [Fintype E] in
theorem commute_unitPart_vertexAverage {v : V} {e : E} (h1 : Λ.src e ≠ v) (h2 : Λ.dst e ≠ v) :
    Commute (unitPart (G := G) e) (vertexAverage Λ v) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply, vertexAverage_apply,
    gaugeAct_single_apply Λ h1 h2]
  split_ifs <;> simp

omit [DecidableEq G] [Fintype V] [Fintype E] in
theorem commute_linkAverage_vertexAverage {v : V} {e : E} (h1 : Λ.src e ≠ v) (h2 : Λ.dst e ≠ v) :
    Commute (linkAverage (G := G) e) (vertexAverage Λ v) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, vertexAverage_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  congr 2
  refine congrArg f (funext fun e' ↦ ?_)
  by_cases h : e' = e
  · subst h
    rw [gaugeAct_single_apply Λ h1 h2, update_self, update_self]
  · simp [gaugeAct, update_of_ne h]

/-- The term `x (1 - P_e) + y (1 - P'_e)` of a link. -/
def fieldTerm (x y : ℝ) (e : E) : Module.End ℂ (EuclideanSpace ℂ (E → G)) :=
  (x : ℂ) • (1 - linkAverage e) + (y : ℂ) • (1 - unitPart e)

omit [Fintype E] in
theorem commute_fieldTerm {A : Module.End ℂ (EuclideanSpace ℂ (E → G))} {e : E} (x y : ℝ)
    (h1 : Commute (linkAverage e) A) (h2 : Commute (unitPart e) A) :
    Commute (fieldTerm x y e) A :=
  (((Commute.one_left _).sub_left h1).smul_left _).add_left
    (((Commute.one_left _).sub_left h2).smul_left _)

omit [Fintype E] in
theorem commute_fieldTerm_fieldTerm {e e' : E} (h : e ≠ e') (x y x' y' : ℝ) :
    Commute (fieldTerm (G := G) x y e) (fieldTerm x' y' e') := by
  refine commute_fieldTerm x y ?_ ?_
  · exact (commute_fieldTerm x' y' (commute_linkAverage h.symm)
      (commute_linkAverage_unitPart h).symm).symm
  · exact (commute_fieldTerm x' y' (commute_linkAverage_unitPart h.symm)
      (commute_unitPart _ _)).symm

theorem isSymmetric_fieldTerm (x y : ℝ) (e : E) : (fieldTerm (G := G) x y e).IsSymmetric :=
  ((LinearMap.IsSymmetric.id.sub (isSymmetric_linkAverage e)).smul (Complex.conj_ofReal x)).add
    ((LinearMap.IsSymmetric.id.sub (isSymmetric_unitPart e)).smul (Complex.conj_ofReal y))

/-- The complement of a symmetric projection does not increase the norm. -/
theorem norm_sub_projection_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (hT2 : ∀ x, T (T x) = T x) (x : H) :
    ‖(LinearMap.id - T : H →ₗ[ℂ] H) x‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (norm_sq_projection_le (T := LinearMap.id - T) (LinearMap.IsSymmetric.id.sub hT)
    (fun x ↦ by simp [hT2]) x) (norm_nonneg _)

theorem norm_fieldTerm_le (x y : ℝ) (e : E) (f : EuclideanSpace ℂ (E → G)) :
    ‖fieldTerm x y e f‖ ≤ (|x| + |y|) * ‖f‖ := by
  have h1 := norm_sub_projection_le (isSymmetric_linkAverage (G := G) e)
    (linkAverage_linkAverage e) f
  have h2 := norm_sub_projection_le (isSymmetric_unitPart (G := G) e) (unitPart_unitPart e) f
  refine (norm_add_le _ _).trans ?_
  simp only [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

end Commute

/-! ### Lowest states and gaps -/

section Lowest

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a b J h : ℝ}

variable (G Λ plaq) in
/-- **One ground state, and a gap of at least `g`** above it. -/
def HasGapTwoField (a b J h g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)), IsLowestTwoField Λ plaq a b J h E₀ f ∧
    ∀ f' : EuclideanSpace ℂ (E → G), ⟪f, f'⟫_ℂ = 0 →
      (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ

theorem HasGapTwoField.mono {g g' : ℝ} (H : HasGapTwoField G Λ plaq a b J h g') (hg : g ≤ g') :
    HasGapTwoField G Λ plaq a b J h g := by
  obtain ⟨E₀, f, hf, h1⟩ := H
  exact ⟨E₀, f, hf, fun f' hort ↦ le_trans (by gcongr) (h1 f' hort)⟩

/-- A gap gives a normalized lowest state. -/
theorem HasGapTwoField.exists_unit {g : ℝ} (H : HasGapTwoField G Λ plaq a b J h g) :
    ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)),
      ‖f‖ = 1 ∧ IsLowestTwoField Λ plaq a b J h E₀ f ∧
        ∀ f' : EuclideanSpace ℂ (E → G), ⟪f, f'⟫_ℂ = 0 →
          (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', twoFieldHamiltonian Λ plaq a b J h f'⟫_ℂ := by
  obtain ⟨E₁, f, hf, hf'⟩ := H
  have hn : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hf.ne_zero)
  refine ⟨E₁, (‖f‖ : ℂ)⁻¹ • f, norm_smul_inv_norm hf.ne_zero, hf.smul (inv_ne_zero hn),
    fun f' h2 ↦ hf' f' ?_⟩
  rw [inner_smul_left] at h2
  exact (mul_eq_zero.1 h2).resolve_left (by simpa using hf.ne_zero)

end Lowest

/-! ### The terms -/

section Terms

open StrongFields (starLinks)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

local notation "𝓗" => EuclideanSpace ℂ (E → G)

/-- The links that a term contains: links, plaquettes and vertices. -/
def waveLinks : E ⊕ (P ⊕ V) → Finset E :=
  Sum.elim (fun e ↦ {e}) (StrongFields.termLinks Λ plaq)

/-- The terms with their couplings. -/
def waveTerm (a b J h : ℝ) : E ⊕ (P ⊕ V) → Module.End ℂ 𝓗
  | .inl e => fieldTerm a h e
  | .inr (.inl p) => (b : ℂ) • (1 - flatPart Λ (plaq p).2)
  | .inr (.inr v) => (J : ℂ) • (1 - vertexAverage Λ v)

theorem twoFieldHamiltonian_eq_sum (a b J h : ℝ) :
    twoFieldHamiltonian (G := G) Λ plaq a b J h = ∑ i, waveTerm Λ plaq a b J h i := by
  simp only [Fintype.sum_sum_type, waveTerm, fieldTerm, sum_add_distrib, ← smul_sum]
  unfold twoFieldHamiltonian waveHamiltonian
  change _ = _ + (_ + _)
  simp only [Module.End.one_eq_id]
  abel

omit [Fintype P] in
theorem isSymmetric_waveTerm (a b J h : ℝ) (i : E ⊕ (P ⊕ V)) :
    (waveTerm (G := G) Λ plaq a b J h i).IsSymmetric := by
  rcases i with e | p | v
  · exact isSymmetric_fieldTerm a h e
  · exact (LinearMap.IsSymmetric.id.sub (isSymmetric_flatPart Λ _)).smul (Complex.conj_ofReal b)
  · exact (LinearMap.IsSymmetric.id.sub (isSymmetric_vertexAverage Λ _)).smul
      (Complex.conj_ofReal J)

omit [Fintype P] in
omit [Fintype V] in
/-- A term commutes with the terms of the links that it does not contain. -/
theorem commute_fieldTerm_waveTerm (x y a b J h : ℝ) {i : E ⊕ (P ⊕ V)} {e : E}
    (he : e ∉ waveLinks Λ plaq i) :
    Commute (fieldTerm (G := G) x y e) (waveTerm Λ plaq a b J h i) := by
  rcases i with e' | p | v
  · exact commute_fieldTerm_fieldTerm (by simpa [waveLinks] using he) _ _ _ _
  · refine ((Commute.one_right _).sub_right (commute_fieldTerm x y ?_ ?_)).smul_right _
    · refine commute_linkAverage_flatPart Λ _ fun g z ↦ (plaq p).2.holonomy_congr fun e' he' ↦ ?_
      refine update_of_ne (fun h ↦ he ?_) _ _
      change e ∈ (plaq p).2.links
      rw [Lattice.Path.links_eq_toFinset_linkList, ← h]
      exact List.mem_toFinset.2 he'
    · exact commute_unitPart_flatPart Λ _ _
  · have h1 : ¬(Λ.src e = v ∨ Λ.dst e = v) := fun h ↦ he (mem_filter.2 ⟨mem_univ e, h⟩)
    rw [not_or] at h1
    exact ((Commute.one_right _).sub_right (commute_fieldTerm x y
      (commute_linkAverage_vertexAverage Λ h1.1 h1.2)
      (commute_unitPart_vertexAverage Λ h1.1 h1.2))).smul_right _

/-- The sum `Σ_e (x (1 - P_e) + y (1 - P'_e))` over a set of links. -/
def fieldSum (x y : ℝ) (S : Finset E) : Module.End ℂ 𝓗 := ∑ e ∈ S, fieldTerm x y e

theorem isSymmetric_fieldSum (x y : ℝ) (S : Finset E) :
    (fieldSum (G := G) x y S).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun _ _ ↦ isSymmetric_fieldTerm x y _

theorem norm_fieldSum_le (x y : ℝ) (S : Finset E) (f : 𝓗) :
    ‖fieldSum x y S f‖ ≤ #S * (|x| + |y|) * ‖f‖ := by
  rw [fieldSum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ ↦ norm_fieldTerm_le x y e f).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- The Hamiltonian at other couplings of the links. -/
theorem twoFieldHamiltonian_add (a b J h x y s : ℝ) (f : 𝓗) :
    twoFieldHamiltonian Λ plaq (a + s * x) b J (h + s * y) f =
      twoFieldHamiltonian Λ plaq a b J h f + (s : ℂ) • fieldSum x y univ f := by
  rw [twoFieldHamiltonian_eq_sum, twoFieldHamiltonian_eq_sum]
  simp only [Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply, waveTerm, fieldSum,
    fieldTerm, LinearMap.smul_apply, smul_sum, smul_add, sum_add_distrib, smul_smul]
  push_cast
  simp only [add_smul, sum_add_distrib]
  abel

omit [Fintype P] in
/-- The norms of the terms. -/
theorem norm_waveTerm_le (a b J h : ℝ) (i : E ⊕ (P ⊕ V)) (f : 𝓗) :
    ‖waveTerm Λ plaq a b J h i f‖ ≤
      Sum.elim (fun _ ↦ |a| + |h|) (Sum.elim (fun _ ↦ |b|) fun _ ↦ |J|) i * ‖f‖ := by
  rcases i with e | p | v
  · exact norm_fieldTerm_le a h e f
  · change ‖(b : ℂ) • (LinearMap.id - flatPart Λ (plaq p).2 : 𝓗 →ₗ[ℂ] 𝓗) f‖ ≤ |b| * ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_projection_le (isSymmetric_flatPart Λ _)
      (flatPart_flatPart Λ _) f) (abs_nonneg _)
  · change ‖(J : ℂ) • (LinearMap.id - vertexAverage Λ v : 𝓗 →ₗ[ℂ] 𝓗) f‖ ≤ |J| * ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_projection_le (isSymmetric_vertexAverage Λ v)
      (vertexAverage_vertexAverage Λ v) f) (abs_nonneg _)

variable {k : ℕ}

/-- **The double commutator is of the order of the volume.** -/
theorem curvature_le (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hstar : ∀ v, (starLinks Λ v).card ≤ k) (a b J h x y : ℝ) {Ω : 𝓗} (hΩ : ‖Ω‖ = 1) {E₀ v : ℝ}
    (hE : twoFieldHamiltonian Λ plaq a b J h Ω = (E₀ : ℂ) • Ω) :
    RCLike.re ⟪fieldSum x y univ Ω - (v : ℂ) • Ω,
        twoFieldHamiltonian Λ plaq a b J h (fieldSum x y univ Ω - (v : ℂ) • Ω)⟫_ℂ -
      E₀ * ‖fieldSum x y univ Ω - (v : ℂ) • Ω‖ ^ 2 ≤
        (2 * Fintype.card E * (|a| + |h|) +
          2 * k ^ 2 * (Fintype.card P * |b| + Fintype.card V * |J|)) * (|x| + |y|) ^ 2 := by
  set m := |x| + |y| with hm
  have hm0 : 0 ≤ m := by positivity
  have hcomm : ∀ {A B : Module.End ℂ 𝓗}, Commute A B → ∀ f, A (B f) = B (A f) := fun h f ↦
    congrArg (fun T : Module.End ℂ 𝓗 ↦ T f) h.eq
  refine (GapCurvature.inner_sub_mean_le (h := waveTerm Λ plaq a b J h)
    (W := fun i ↦ fieldSum x y (waveLinks Λ plaq i))
    (R := fun i ↦ fieldSum x y (waveLinks Λ plaq i)ᶜ)
    (twoFieldHamiltonian_eq_sum Λ plaq a b J h) (isSymmetric_waveTerm Λ plaq a b J h)
    (isSymmetric_fieldSum x y univ)
    (fun i ↦ isSymmetric_fieldSum x y _) (fun i ↦ (sum_add_sum_compl _ _).symm)
    (fun i ↦ hcomm (Commute.sum_left _ _ _ fun e he ↦
      commute_fieldTerm_waveTerm Λ plaq x y a b J h (mem_compl.1 he)))
    (fun i ↦ hcomm (Commute.sum_left _ _ _ fun e he ↦ Commute.sum_right _ _ _ fun e' he' ↦
      commute_fieldTerm_fieldTerm (fun h ↦ mem_compl.1 he (h ▸ he')) _ _ _ _))
    (η := Sum.elim (fun _ ↦ |a| + |h|) (Sum.elim (fun _ ↦ |b|) fun _ ↦ |J|))
    (ω := Sum.elim (fun _ ↦ m) fun _ ↦ k * m) (norm_waveTerm_le Λ plaq a b J h) ?_ ?_ hΩ
      hE).trans ?_
  · intro i f
    refine (norm_fieldSum_le x y _ f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rcases i with e | p | v
    · exact le_of_eq (by simp [waveLinks, hm])
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hplaq p)) hm0
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hstar v)) hm0
  · rintro (e | i)
    exacts [hm0, mul_nonneg (Nat.cast_nonneg k) hm0]
  · refine le_of_eq ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      nsmul_eq_mul]
    ring

/-- The energies on a segment of couplings with a gap, on one lattice. -/
theorem exists_slopes (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hstar : ∀ v, (starLinks Λ v).card ≤ k) (a b J h x y : ℝ) {g N C : ℝ} (hg : 0 < g)
    (hN : 0 < N) {I : Set ℝ}
    (hC : ∀ t ∈ I, 2 * Fintype.card E * (|a + t * x| + |h + t * y|) +
      2 * k ^ 2 * (Fintype.card P * |b| + Fintype.card V * |J|) ≤ N * C)
    (H : ∀ t ∈ I, HasGapTwoField G Λ plaq (a + t * x) b J (h + t * y) g) :
    ∃ (e v : ℝ → ℝ) (s₀ : ℝ), 0 < s₀ ∧
      (∀ t ∈ I, ∃ f, IsLowestTwoField (G := G) Λ plaq (a + t * x) b J (h + t * y) (e t) f) ∧
      (∀ t ∈ I, ∀ u ∈ I, e u / N ≤ e t / N + (u - t) * v t) ∧
      ∀ t ∈ I, ∀ u ∈ I, |u - t| ≤ s₀ → e t / N + (u - t) * v t -
        2 * (C * (|x| + |y|) ^ 2 / g ^ 2) * (u - t) ^ 2 ≤ e u / N := by
  have h1 : ∀ t, ∃ (E₀ : ℝ) (Ω : 𝓗), t ∈ I → ‖Ω‖ = 1 ∧ 
      IsLowestTwoField Λ plaq (a + t * x) b J (h + t * y) E₀ Ω ∧
        ∀ f' : 𝓗, ⟪Ω, f'⟫_ℂ = 0 → (E₀ + g) * ‖f'‖ ^ 2 ≤
          RCLike.re ⟪f', twoFieldHamiltonian Λ plaq (a + t * x) b J (h + t * y) f'⟫_ℂ :=
    fun t ↦ by
      by_cases ht : t ∈ I
      · obtain ⟨E₀, Ω, h2⟩ := (H t ht).exists_unit
        exact ⟨E₀, Ω, fun _ ↦ h2⟩
      · exact ⟨0, 0, fun h ↦ absurd h ht⟩
  choose e Ω hΩ using h1
  set V : Module.End ℂ 𝓗 := fieldSum x y univ with hV
  set m := |x| + |y| with hm
  have hm0 : 0 ≤ m := by positivity
  set B : ℝ := Fintype.card E * m with hB
  have hB0 : 0 ≤ B := by positivity
  have hVs : V.IsSymmetric := isSymmetric_fieldSum x y univ
  have hVn : ∀ f : 𝓗, ‖V f‖ ≤ B * ‖f‖ := fun f ↦ by
    have := norm_fieldSum_le (G := G) x y univ f
    rwa [card_univ] at this
  set v : ℝ → ℝ := fun t ↦ RCLike.re ⟪Ω t, V (Ω t)⟫_ℂ with hv
  have hvB : ∀ f : 𝓗, |RCLike.re ⟪f, V f⟫_ℂ| ≤ B * ‖f‖ ^ 2 := fun f ↦
    calc _ ≤ ‖f‖ * ‖V f‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖f‖ * (B * ‖f‖) := mul_le_mul_of_nonneg_left (hVn f) (norm_nonneg _)
      _ = _ := by ring
  -- the energy of a state at another coupling
  have hmove : ∀ t u (f : 𝓗),
      RCLike.re ⟪f, twoFieldHamiltonian Λ plaq (a + u * x) b J (h + u * y) f⟫_ℂ =
        RCLike.re ⟪f, twoFieldHamiltonian Λ plaq (a + t * x) b J (h + t * y) f⟫_ℂ +
          (u - t) * RCLike.re ⟪f, V f⟫_ℂ := fun t u f ↦ by
    have h2 := twoFieldHamiltonian_add Λ plaq (a + t * x) b J (h + t * y) x y (u - t) f
    rw [show a + t * x + (u - t) * x = a + u * x by ring,
      show h + t * y + (u - t) * y = h + u * y by ring] at h2
    rw [h2, inner_add_right, inner_smul_right, map_add]
    congr 1
    exact Complex.re_ofReal_mul _ _
  have hself : ∀ t ∈ I, RCLike.re
      ⟪Ω t, twoFieldHamiltonian Λ plaq (a + t * x) b J (h + t * y) (Ω t)⟫_ℂ = e t :=
    fun t ht ↦ by
      obtain ⟨h2, h3, -⟩ := hΩ t ht
      rw [h3.energy, inner_smul_right, inner_self_eq_norm_sq_to_K, h2]
      simp
  refine ⟨e, fun t ↦ v t / N, g / (4 * B + 1), by positivity,
    fun t ht ↦ ⟨Ω t, (hΩ t ht).2.1⟩, fun t ht u hu ↦ ?_, fun t ht u hu hut ↦ ?_⟩
  · have h2 := (hΩ u hu).2.1.lowest (Ω t)
    rw [hmove t u, hself t ht, (hΩ t ht).1, one_pow, mul_one] at h2
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h2 hN.le
  · obtain ⟨h2, h3, h4⟩ := hΩ t ht
    have hvt : ⟪Ω t, V (Ω t)⟫_ℂ = (v t : ℂ) := by
      have h5 : starRingEnd ℂ ⟪Ω t, V (Ω t)⟫_ℂ = ⟪Ω t, V (Ω t)⟫_ℂ := by
        rw [inner_conj_symm, hVs]
      exact (Complex.conj_eq_iff_re.1 h5).symm
    have h5 := GapCurvature.le_inner_of_gap (isSymmetric_twoFieldHamiltonian Λ plaq _ _ _ _) hVs h2
      (Δ := g) (s := u - t) (M := 2 * B) hg h3.energy h4 hvt
      (curvature_le Λ plaq hplaq hstar (a + t * x) b J (h + t * y) x y h2 h3.energy) (fun f ↦ by
        have h6 := abs_le.1 (hvB f)
        have h7 := abs_le.1 (hvB (Ω t))
        rw [h2, one_pow, mul_one] at h7
        have h8 := mul_le_mul_of_nonneg_right h7.1 (sq_nonneg ‖f‖)
        have h9 := mul_le_mul_of_nonneg_right h7.2 (sq_nonneg ‖f‖)
        rw [abs_le]
        constructor <;> linarith [h6.1, h6.2]) (by
        rw [le_div_iff₀ (by positivity)] at hut
        linarith [abs_nonneg (u - t)]) (Ω u)
    rw [← hmove t u, hself u hu, (hΩ u hu).1, one_pow, mul_one] at h5
    rw [← mul_div_assoc, ← add_div, sub_le_iff_le_add, div_le_iff₀ hN, add_mul,
      div_mul_cancel₀ _ hN.ne']
    have h6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hC t ht) (sq_nonneg m))
      (sq_nonneg g)
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (u - t))
    have h8 : N * C * m ^ 2 / g ^ 2 * (u - t) ^ 2 = C * m ^ 2 / g ^ 2 * (u - t) ^ 2 * N := by ring
    linarith

end Terms

/-- **The energy has no corner where the gap is uniform.** See the module docstring. -/
theorem exists_hasDerivAt_energy_of_lattices {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {V E P : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (E n)] [∀ n, Fintype (P n)] (Λ : ∀ n, Lattice (V n) (E n))
    (plaq : ∀ n, P n → Σ x : V n, (Λ n).Path x x) {k : ℕ}
    (hplaq : ∀ n p, (plaq n p).2.links.card ≤ k)
    (hstar : ∀ n v, (StrongFields.starLinks (Λ n) v).card ≤ k) {N : ℕ → ℝ} (hN : ∀ n, 0 < N n)
    {ν : ℝ} (hE : ∀ n, Fintype.card (E n) ≤ ν * N n) (hP : ∀ n, Fintype.card (P n) ≤ ν * N n)
    (hV : ∀ n, Fintype.card (V n) ≤ ν * N n) {a b J h x y g r : ℝ} (hg : 0 < g) (hr : 0 < r)
    (H : ∀ t, |t| < r → ∀ n, HasGapTwoField G (Λ n) (plaq n)
      (a + t * x) b J (h + t * y) g) {e : ℝ → ℝ}
    (he : ∀ t, |t| < r → ∀ E₀ : ℕ → ℝ, (∀ n, ∃ f, IsLowestTwoField (G := G)
      (Λ n) (plaq n) (a + t * x) b J (h + t * y) (E₀ n) f) →
        Tendsto (fun n ↦ E₀ n / N n) atTop (𝓝 (e t))) :
    ∃ e', HasDerivAt e e' 0 := by
  set I := Set.Ioo (-r) r with hI
  have hIr : ∀ t ∈ I, |t| < r := fun t ht ↦ abs_lt.2 ht
  set A := |a| + r * |x| + (|h| + r * |y|) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAb : ∀ t ∈ I, |a + t * x| + |h + t * y| ≤ A := fun t ht ↦ by
    have h1 := (hIr t ht).le
    refine add_le_add ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_)
    · rw [abs_mul]
      gcongr
    · rw [abs_mul]
      gcongr
  set C := ν * (2 * A + 2 * k ^ 2 * (|b| + |J|)) with hC
  have hCb : ∀ n, ∀ t ∈ I, 2 * Fintype.card (E n) * (|a + t * x| + |h + t * y|) +
      2 * k ^ 2 * (Fintype.card (P n) * |b| + Fintype.card (V n) * |J|) ≤ N n * C :=
    fun n t ht ↦ by
      calc _ ≤ 2 * (ν * N n) * A + 2 * k ^ 2 * (ν * N n * |b| + ν * N n * |J|) := by
            have h1 := hAb t ht
            have h2 : 0 ≤ ν * N n := (Nat.cast_nonneg _).trans (hE n)
            have h3 := hE n
            have h4 := hP n
            have h5 := hV n
            gcongr
        _ = _ := by rw [hC]; ring
  choose E₀ v s₀ h2 h3 h4 h5 using fun n ↦ exists_slopes (Λ n) (plaq n) (hplaq n) (hstar n) a b J
    h x y hg (hN n) (hCb n) fun t ht ↦ H t (hIr t ht) n
  exact GapCurvature.exists_hasDerivAt (E := fun n t ↦ E₀ n t / N n) (v := v) (s₀ := s₀) (I := I)
    Set.ordConnected_Ioo (κ := 2 * (C * (|x| + |y|) ^ 2 / g ^ 2)) h2 h4 h5
    (fun t ht ↦ he t (hIr t ht) (fun n ↦ E₀ n t) fun n ↦ h3 n t ht)
    (Ioo_mem_nhds (by linarith) hr)

end LGT.GroupElement

end
