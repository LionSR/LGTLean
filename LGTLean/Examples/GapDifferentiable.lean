/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupHiggsLine
import LGTLean.Net.GapCurvature

/-!
# The energy in two fields has no corner where the gap is uniform

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of
the links of the `L × L` torus, for a finite group `G` of any order
(`LGT.GroupElement.torusTwoFieldHamiltonian`).

* `LGT.GroupElement.HasGap`: one ground state, and a gap of at least `g` above it.
* `LGT.GroupElement.curvature_le`: the double commutator of `H` with
  `V = Σ_e (x (1 - P_e) + y (1 - P'_e))` is of the order `L²`.
* `LGT.GroupElement.exists_hasDerivAt_energy`: **if on a segment of couplings
  `(a + t x, h + t y)` the gap is at least `g > 0` on all large tori, then the limit of the lowest
  energy per vertex is differentiable** in `t` at every inner point of the segment. So a corner as
  in `LGTLean/Examples/LargeGroupHiggsLine.lean` excludes a uniform gap near it.
-/

open Finset Filter Topology Function
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupElement

/-! ### Operators of different links commute -/

section Commute

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

theorem commute_linkAverage {e e' : E} (h : e ≠ e') :
    Commute (linkAverage (G := G) e) (linkAverage e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [update_comm h]

theorem commute_unitPart (e e' : E) : Commute (unitPart (G := G) e) (unitPart e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply]
  split_ifs <;> rfl

theorem commute_linkAverage_unitPart {e e' : E} (h : e ≠ e') :
    Commute (linkAverage (G := G) e) (unitPart e') := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, unitPart_apply, update_of_ne h.symm]
  split_ifs <;> simp

variable (Λ : Lattice V E)

theorem commute_linkAverage_flatPart {v : V} (ℓ : Λ.Path v v) {e : E}
    (h : ∀ (g : E → G) x, ℓ.holonomy (update g e x) = ℓ.holonomy g) :
    Commute (linkAverage (G := G) e) (flatPart Λ ℓ) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, linkAverage_apply, flatPart_apply, h]
  split_ifs <;> simp

theorem commute_unitPart_flatPart {v : V} (ℓ : Λ.Path v v) (e : E) :
    Commute (unitPart (G := G) e) (flatPart Λ ℓ) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply, flatPart_apply]
  split_ifs <;> rfl

theorem gaugeAct_single_apply {v : V} {e : E} (h1 : Λ.src e ≠ v) (h2 : Λ.dst e ≠ v) (x : G)
    (g : E → G) : gaugeAct (Λ := Λ) (Pi.mulSingle v x) g e = g e := by
  simp [gaugeAct, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]

theorem commute_unitPart_vertexAverage {v : V} {e : E} (h1 : Λ.src e ≠ v) (h2 : Λ.dst e ≠ v) :
    Commute (unitPart (G := G) e) (vertexAverage Λ v) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun g ↦ ?_
  simp only [mul_apply_eq_comp, unitPart_apply, vertexAverage_apply,
    gaugeAct_single_apply Λ h1 h2]
  split_ifs <;> simp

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

theorem commute_fieldTerm {A : Module.End ℂ (EuclideanSpace ℂ (E → G))} {e : E} (x y : ℝ)
    (h1 : Commute (linkAverage e) A) (h2 : Commute (unitPart e) A) :
    Commute (fieldTerm x y e) A :=
  (((Commute.one_left _).sub_left h1).smul_left _).add_left
    (((Commute.one_left _).sub_left h2).smul_left _)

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

/-! ### The torus -/

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝓗" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)

variable (L) in
/-- The terms of the Hamiltonian: links, plaquettes and vertices. -/
abbrev Term : Type := ((ZMod L × ZMod L) × Bool) ⊕ ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L))

/-- The links that a term contains. -/
def termLinks : Term L → Finset ((ZMod L × ZMod L) × Bool)
  | .inl e => {e}
  | .inr (.inl v) => {(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)}
  | .inr (.inr v) => {(v, false), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true), (v, true)}

/-- The terms with their couplings. -/
def term (a b J h : ℝ) : Term L → Module.End ℂ 𝓗
  | .inl e => fieldTerm a h e
  | .inr (.inl v) => (b : ℂ) • (1 - flatPart (squareTorus L) (squarePlaquette v))
  | .inr (.inr v) => (J : ℂ) • (1 - vertexAverage (squareTorus L) v)

theorem hamiltonian_eq_sum (a b J h : ℝ) :
    torusTwoFieldHamiltonian G L a b J h = ∑ i, term a b J h i := by
  simp only [Fintype.sum_sum_type, term, fieldTerm, sum_add_distrib, ← smul_sum]
  unfold torusTwoFieldHamiltonian twoFieldHamiltonian waveHamiltonian
  change _ = _ + (_ + _)
  simp only [squareTorusPlaquettes, Module.End.one_eq_id]
  abel

theorem isSymmetric_term (a b J h : ℝ) (i : Term L) : (term (G := G) a b J h i).IsSymmetric := by
  rcases i with e | v | v
  · exact isSymmetric_fieldTerm a h e
  · exact (LinearMap.IsSymmetric.id.sub (isSymmetric_flatPart (squareTorus L) _)).smul
      (Complex.conj_ofReal b)
  · exact (LinearMap.IsSymmetric.id.sub (isSymmetric_vertexAverage (squareTorus L) _)).smul
      (Complex.conj_ofReal J)

/-- A term commutes with the terms of the links that it does not contain. -/
theorem commute_fieldTerm_term (x y a b J h : ℝ) {i : Term L} {e : (ZMod L × ZMod L) × Bool}
    (he : e ∉ termLinks i) : Commute (fieldTerm (G := G) x y e) (term a b J h i) := by
  rcases i with e' | v | v
  · exact commute_fieldTerm_fieldTerm (by simpa [termLinks] using he) _ _ _ _
  · simp only [termLinks, mem_insert, mem_singleton, not_or] at he
    refine ((Commute.one_right _).sub_right (commute_fieldTerm x y ?_ ?_)).smul_right _
    · refine commute_linkAverage_flatPart (squareTorus L) _ fun g z ↦ ?_
      rw [holonomy_squarePlaquette, holonomy_squarePlaquette, update_of_ne (Ne.symm he.1),
        update_of_ne (Ne.symm he.2.1), update_of_ne (Ne.symm he.2.2.1),
        update_of_ne (Ne.symm he.2.2.2)]
    · exact commute_unitPart_flatPart (squareTorus L) _ _
  · simp only [termLinks, mem_insert, mem_singleton, not_or] at he
    have h1 : (squareTorus L).src e ≠ v := by
      rintro rfl
      obtain ⟨w, _ | _⟩ := e
      exacts [he.1 rfl, he.2.2.2 rfl]
    have h2 : (squareTorus L).dst e ≠ v := by
      rintro rfl
      obtain ⟨⟨w, w'⟩, _ | _⟩ := e
      · exact he.2.1 (by simp)
      · exact he.2.2.1 (by simp)
    exact ((Commute.one_right _).sub_right (commute_fieldTerm x y
      (commute_linkAverage_vertexAverage (squareTorus L) h1 h2)
      (commute_unitPart_vertexAverage (squareTorus L) h1 h2))).smul_right _

/-- The sum `Σ_e (x (1 - P_e) + y (1 - P'_e))` over a set of links. -/
def fieldSum (x y : ℝ) (S : Finset ((ZMod L × ZMod L) × Bool)) : Module.End ℂ 𝓗 :=
  ∑ e ∈ S, fieldTerm x y e

theorem isSymmetric_fieldSum (x y : ℝ) (S : Finset ((ZMod L × ZMod L) × Bool)) :
    (fieldSum (G := G) x y S).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun _ _ ↦ isSymmetric_fieldTerm x y _

theorem norm_fieldSum_le (x y : ℝ) (S : Finset ((ZMod L × ZMod L) × Bool)) (f : 𝓗) :
    ‖fieldSum x y S f‖ ≤ #S * (|x| + |y|) * ‖f‖ := by
  rw [fieldSum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ ↦ norm_fieldTerm_le x y e f).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- The Hamiltonian at other couplings of the links. -/
theorem hamiltonian_add (a b J h x y s : ℝ) (f : 𝓗) :
    torusTwoFieldHamiltonian G L (a + s * x) b J (h + s * y) f =
      torusTwoFieldHamiltonian G L a b J h f + (s : ℂ) • fieldSum x y univ f := by
  rw [hamiltonian_eq_sum, hamiltonian_eq_sum]
  simp only [Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply, term, fieldSum,
    fieldTerm, LinearMap.smul_apply, smul_sum, smul_add, sum_add_distrib, smul_smul]
  push_cast
  simp only [add_smul, sum_add_distrib]
  abel

theorem card_plaquetteLinks_le (v : ZMod L × ZMod L) :
    (#(termLinks (L := L) (.inr (.inl v))) : ℝ) ≤ 4 :=
  Nat.cast_le_ofNat.2 card_le_four

theorem card_starLinks_le (v : ZMod L × ZMod L) :
    (#(termLinks (L := L) (.inr (.inr v))) : ℝ) ≤ 4 :=
  Nat.cast_le_ofNat.2 card_le_four

/-- The norms of the terms. -/
theorem norm_term_le (a b J h : ℝ) (i : Term L) (f : 𝓗) : ‖term a b J h i f‖ ≤
    Sum.elim (fun _ ↦ |a| + |h|) (Sum.elim (fun _ ↦ |b|) fun _ ↦ |J|) i * ‖f‖ := by
  rcases i with e | v | v
  · exact norm_fieldTerm_le a h e f
  · change ‖(b : ℂ) • (LinearMap.id - flatPart (squareTorus L) (squarePlaquette v) :
      𝓗 →ₗ[ℂ] 𝓗) f‖ ≤ |b| * ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_projection_le
      (isSymmetric_flatPart (squareTorus L) _) (flatPart_flatPart (squareTorus L) _) f)
      (abs_nonneg _)
  · change ‖(J : ℂ) • (LinearMap.id - vertexAverage (squareTorus L) v : 𝓗 →ₗ[ℂ] 𝓗) f‖ ≤
      |J| * ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_projection_le
      (isSymmetric_vertexAverage (squareTorus L) v)
      (vertexAverage_vertexAverage (squareTorus L) v) f) (abs_nonneg _)

/-- **The double commutator is of the order of the volume.** -/
theorem curvature_le (a b J h x y : ℝ) {Ω : 𝓗} (hΩ : ‖Ω‖ = 1) {E v : ℝ}
    (hE : torusTwoFieldHamiltonian G L a b J h Ω = (E : ℂ) • Ω) :
    RCLike.re ⟪fieldSum x y univ Ω - (v : ℂ) • Ω,
        torusTwoFieldHamiltonian G L a b J h (fieldSum x y univ Ω - (v : ℂ) • Ω)⟫_ℂ -
      E * ‖fieldSum x y univ Ω - (v : ℂ) • Ω‖ ^ 2 ≤
        L ^ 2 * ((4 * (|a| + |h|) + 32 * (|b| + |J|)) * (|x| + |y|) ^ 2) := by
  set m := |x| + |y| with hm
  have hm0 : 0 ≤ m := by positivity
  have hcomm : ∀ {A B : Module.End ℂ 𝓗}, Commute A B → ∀ f, A (B f) = B (A f) := fun h f ↦
    congrArg (fun T : Module.End ℂ 𝓗 ↦ T f) h.eq
  refine (GapCurvature.inner_sub_mean_le (H := 𝓗) (ι := Term L)
    (T := torusTwoFieldHamiltonian G L a b J h) (V := fieldSum x y univ)
    (Ω := Ω) (v := v) (E := E) (h := term a b J h)
    (W := fun i ↦ fieldSum x y (termLinks i)) (R := fun i ↦ fieldSum x y (termLinks i)ᶜ)
    (η := Sum.elim (fun _ ↦ |a| + |h|) (Sum.elim (fun _ ↦ |b|) fun _ ↦ |J|))
    (ω := Sum.elim (fun _ ↦ m) (Sum.elim (fun _ ↦ 4 * m) fun _ ↦ 4 * m))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hΩ hE).trans ?_
  · exact hamiltonian_eq_sum a b J h
  · exact isSymmetric_term a b J h
  · exact isSymmetric_fieldSum x y univ
  · exact fun i ↦ isSymmetric_fieldSum x y _
  · exact fun i ↦ (sum_add_sum_compl _ _).symm
  · exact fun i ↦ hcomm (Commute.sum_left _ _ _ fun e he ↦
      commute_fieldTerm_term x y a b J h (mem_compl.1 he))
  · exact fun i ↦ hcomm (Commute.sum_left _ _ _ fun e he ↦ Commute.sum_right _ _ _ fun e' he' ↦
      commute_fieldTerm_fieldTerm (e := e) (e' := e') (fun h ↦ mem_compl.1 he (h ▸ he')) x y x y)
  · exact norm_term_le a b J h
  · intro i f
    refine (norm_fieldSum_le x y _ f).trans ?_
    have h1 : (#(termLinks i) : ℝ) * m ≤
        Sum.elim (fun _ ↦ m) (Sum.elim (fun _ ↦ 4 * m) fun _ ↦ 4 * m) i := by
      rcases i with e | v | v
      · exact le_of_eq (by simp [termLinks])
      · exact mul_le_mul_of_nonneg_right (card_plaquetteLinks_le v) hm0
      · exact mul_le_mul_of_nonneg_right (card_starLinks_le v) hm0
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · rintro (e | v | v)
    exacts [hm0, mul_nonneg zero_le_four hm0, mul_nonneg zero_le_four hm0]
  · refine le_of_eq ?_
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      nsmul_eq_mul, card_squareTorus_links _, card_plaquettes]
    ring

variable (G L) in
/-- **One ground state and a gap of at least `g`** on the `L × L` torus. -/
def HasGap (a b J h g : ℝ) : Prop := ∃ (E₀ : ℝ) (f : 𝓗), IsLowest a b J h E₀ f ∧
  ∀ f' : 𝓗, ⟪f, f'⟫_ℂ = 0 →
    (E₀ + g) * ‖f'‖ ^ 2 ≤ RCLike.re ⟪f', torusTwoFieldHamiltonian G L a b J h f'⟫_ℂ

theorem IsLowest.smul {a b J h E₀ : ℝ} {f : 𝓗} (hf : IsLowest a b J h E₀ f) {c : ℂ}
    (hc : c ≠ 0) : IsLowest a b J h E₀ (c • f) where
  ne_zero := smul_ne_zero hc hf.ne_zero
  energy := by rw [map_smul, hf.energy, smul_comm]
  lowest := hf.lowest

/-- The energies on a segment of couplings with a gap, on one torus. -/
theorem exists_slopes (a b J h x y : ℝ) {g A : ℝ} (hg : 0 < g) {I : Set ℝ}
    (hA : ∀ t ∈ I, |a + t * x| + |h + t * y| ≤ A)
    (H : ∀ t ∈ I, HasGap G L (a + t * x) b J (h + t * y) g) :
    ∃ (E v : ℝ → ℝ) (s₀ : ℝ), 0 < s₀ ∧
      (∀ t ∈ I, ∃ f : 𝓗, IsLowest (a + t * x) b J (h + t * y) (E t) f) ∧
      (∀ t ∈ I, ∀ u ∈ I, E u / L ^ 2 ≤ E t / L ^ 2 + (u - t) * v t) ∧
      ∀ t ∈ I, ∀ u ∈ I, |u - t| ≤ s₀ → E t / L ^ 2 + (u - t) * v t -
        2 * ((4 * A + 32 * (|b| + |J|)) * (|x| + |y|) ^ 2 / g ^ 2) * (u - t) ^ 2 ≤
          E u / L ^ 2 := by
  have hL2 := sq_L_pos (L := L)
  have h1 : ∀ t, ∃ (E : ℝ) (Ω : 𝓗), t ∈ I → ‖Ω‖ = 1 ∧
      IsLowest (a + t * x) b J (h + t * y) E Ω ∧ ∀ f' : 𝓗, ⟪Ω, f'⟫_ℂ = 0 → (E + g) * ‖f'‖ ^ 2 ≤
        RCLike.re ⟪f', torusTwoFieldHamiltonian G L (a + t * x) b J (h + t * y) f'⟫_ℂ :=
    fun t ↦ by
      by_cases ht : t ∈ I
      · obtain ⟨E, f, hf, hf'⟩ := H t ht
        have hn : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hf.ne_zero)
        refine ⟨E, (‖f‖ : ℂ)⁻¹ • f, fun _ ↦ ⟨?_, hf.smul (inv_ne_zero hn), fun f' h2 ↦ ?_⟩⟩
        · exact norm_smul_inv_norm hf.ne_zero
        · refine hf' f' ?_
          rw [inner_smul_left] at h2
          exact (mul_eq_zero.1 h2).resolve_left (by simpa using hf.ne_zero)
      · exact ⟨0, 0, fun h ↦ absurd h ht⟩
  choose E Ω hΩ using h1
  set V : Module.End ℂ 𝓗 := fieldSum x y univ with hV
  set m := |x| + |y| with hm
  have hm0 : 0 ≤ m := by positivity
  set B : ℝ := 2 * L ^ 2 * m with hB
  have hB0 : 0 ≤ B := by positivity
  have hVs : V.IsSymmetric := isSymmetric_fieldSum x y univ
  have hVn : ∀ f : 𝓗, ‖V f‖ ≤ B * ‖f‖ := fun f ↦ by
    have := norm_fieldSum_le (G := G) x y univ f
    rwa [card_univ, card_squareTorus_links _] at this
  set v : ℝ → ℝ := fun t ↦ RCLike.re ⟪Ω t, V (Ω t)⟫_ℂ with hv
  have hvB : ∀ f : 𝓗, |RCLike.re ⟪f, V f⟫_ℂ| ≤ B * ‖f‖ ^ 2 := fun f ↦
    calc _ ≤ ‖f‖ * ‖V f‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖f‖ * (B * ‖f‖) := mul_le_mul_of_nonneg_left (hVn f) (norm_nonneg _)
      _ = _ := by ring
  -- the energy of a state at another coupling
  have hmove : ∀ t u (f : 𝓗),
      RCLike.re ⟪f, torusTwoFieldHamiltonian G L (a + u * x) b J (h + u * y) f⟫_ℂ =
        RCLike.re ⟪f, torusTwoFieldHamiltonian G L (a + t * x) b J (h + t * y) f⟫_ℂ +
          (u - t) * RCLike.re ⟪f, V f⟫_ℂ := fun t u f ↦ by
    have h2 := hamiltonian_add (G := G) (a + t * x) b J (h + t * y) x y (u - t) f
    rw [show a + t * x + (u - t) * x = a + u * x by ring,
      show h + t * y + (u - t) * y = h + u * y by ring] at h2
    rw [h2, inner_add_right, inner_smul_right, map_add]
    congr 1
    exact Complex.re_ofReal_mul _ _
  have hself : ∀ t ∈ I,
      RCLike.re ⟪Ω t, torusTwoFieldHamiltonian G L (a + t * x) b J (h + t * y) (Ω t)⟫_ℂ = E t :=
    fun t ht ↦ by
      obtain ⟨h2, h3, -⟩ := hΩ t ht
      rw [h3.energy, inner_smul_right, inner_self_eq_norm_sq_to_K, h2]
      simp
  refine ⟨E, fun t ↦ v t / L ^ 2, g / (4 * B + 1), by positivity,
    fun t ht ↦ ⟨Ω t, (hΩ t ht).2.1⟩, fun t ht u hu ↦ ?_, fun t ht u hu hut ↦ ?_⟩
  · have h2 := (hΩ u hu).2.1.lowest (Ω t)
    rw [hmove t u, hself t ht, (hΩ t ht).1, one_pow, mul_one] at h2
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right h2 hL2.le
  · obtain ⟨h2, h3, h4⟩ := hΩ t ht
    have hvt : ⟪Ω t, V (Ω t)⟫_ℂ = (v t : ℂ) := by
      have h5 : starRingEnd ℂ ⟪Ω t, V (Ω t)⟫_ℂ = ⟪Ω t, V (Ω t)⟫_ℂ := by
        rw [inner_conj_symm, hVs]
      exact (Complex.conj_eq_iff_re.1 h5).symm
    have h5 := GapCurvature.le_inner_of_gap (isSymmetric_twoFieldHamiltonian _ _ _ _ _ _) hVs h2
      (Δ := g) (s := u - t) (M := 2 * B) hg h3.energy h4 hvt
      (curvature_le (a + t * x) b J (h + t * y) x y h2 h3.energy) (fun f ↦ by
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
    rw [← mul_div_assoc, ← add_div, sub_le_iff_le_add, div_le_iff₀ hL2, add_mul,
      div_mul_cancel₀ _ hL2.ne']
    have h6 : 2 * (L ^ 2 * ((4 * (|a + t * x| + |h + t * y|) + 32 * (|b| + |J|)) * m ^ 2) /
        g ^ 2) * (u - t) ^ 2 ≤
          2 * ((4 * A + 32 * (|b| + |J|)) * m ^ 2 / g ^ 2) * (u - t) ^ 2 * L ^ 2 := by
      calc _ = 2 * ((4 * (|a + t * x| + |h + t * y|) + 32 * (|b| + |J|)) * m ^ 2 / g ^ 2) *
            (u - t) ^ 2 * L ^ 2 := by ring
        _ ≤ _ := by
          have := hA t ht
          gcongr
    linarith

end Torus

/-- **The energy has no corner where the gap is uniform.** Let the gap be at least `g > 0` on all
large tori, at all couplings `(a + t x, b, J, h + t y)` with `|t| < r`, and let `e t` be the limit
of the lowest energies per vertex there. Then `e` is differentiable at `0`. The group is any finite
group. -/
theorem exists_hasDerivAt_energy {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {a b J h x y g r : ℝ} (hg : 0 < g) (hr : 0 < r) {L₀ : ℕ}
    (H : ∀ t, |t| < r → ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      HasGap G L (a + t * x) b J (h + t * y) g) {e : ℝ → ℝ}
    (he : ∀ t, |t| < r → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G),
        IsLowest (a + t * x) b J (h + t * y) (E₀ L) f) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e t))) :
    ∃ e', HasDerivAt e e' 0 := by
  set I := Set.Ioo (-r) r with hI
  have hIr : ∀ t ∈ I, |t| < r := fun t ht ↦ abs_lt.2 ht
  set A := |a| + r * |x| + (|h| + r * |y|) with hA
  have hAb : ∀ t ∈ I, |a + t * x| + |h + t * y| ≤ A := fun t ht ↦ by
    have h1 := (hIr t ht).le
    refine add_le_add ((abs_add_le _ _).trans ?_) ((abs_add_le _ _).trans ?_)
    · rw [abs_mul]
      gcongr
    · rw [abs_mul]
      gcongr
  have h1 : ∀ L : ℕ, ∃ (E v : ℝ → ℝ) (s₀ : ℝ), 0 < s₀ ∧ ∀ [NeZero L], L₀ ≤ L →
      (∀ t ∈ I, ∃ f : EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G),
        IsLowest (a + t * x) b J (h + t * y) (E t) f) ∧
      (∀ t ∈ I, ∀ u ∈ I, E u / L ^ 2 ≤ E t / L ^ 2 + (u - t) * v t) ∧
      ∀ t ∈ I, ∀ u ∈ I, |u - t| ≤ s₀ → E t / L ^ 2 + (u - t) * v t -
        2 * ((4 * A + 32 * (|b| + |J|)) * (|x| + |y|) ^ 2 / g ^ 2) * (u - t) ^ 2 ≤
          E u / L ^ 2 := fun L ↦ by
    by_cases hL : L = 0 ∨ L < L₀
    · refine ⟨0, 0, 1, one_pos, fun {i} h ↦ ?_⟩
      rcases hL with hL | hL
      exacts [absurd hL i.out, absurd h (not_le.2 hL)]
    · rw [not_or, not_lt] at hL
      have : NeZero L := ⟨hL.1⟩
      obtain ⟨E, v, s₀, h2, h3⟩ := exists_slopes (G := G) (L := L) a b J h x y hg hAb
        fun t ht ↦ H t (hIr t ht) L hL.2
      exact ⟨E, v, s₀, h2, fun _ ↦ h3⟩
  choose E v s₀ h2 h3 using h1
  set n₀ := L₀ + 1 with hn₀
  have hne : ∀ n, NeZero (n + n₀) := fun n ↦ ⟨by omega⟩
  refine GapCurvature.exists_hasDerivAt (E := fun n t ↦ E (n + n₀) t / ((n + n₀ : ℕ) : ℝ) ^ 2)
    (v := fun n ↦ v (n + n₀)) (s₀ := fun n ↦ s₀ (n + n₀)) (I := I) Set.ordConnected_Ioo
    (κ := 2 * ((4 * A + 32 * (|b| + |J|)) * (|x| + |y|) ^ 2 / g ^ 2)) (fun n ↦ h2 _)
    (fun n ↦ (h3 (n + n₀) (by omega)).2.1) (fun n ↦ (h3 (n + n₀) (by omega)).2.2)
    (fun t ht ↦ ?_) (Ioo_mem_nhds (by linarith) hr)
  exact (he t (hIr t ht) (fun L ↦ E L t) fun L _ hL ↦ (h3 L hL).1 t ht).comp
    (tendsto_add_atTop_nat n₀)

end LGT.GroupElement

end
