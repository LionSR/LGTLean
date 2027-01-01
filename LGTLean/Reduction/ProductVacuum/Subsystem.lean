/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Locality

/-!
# Comparison of a perturbed product vacuum with the one of a subsystem

Let `σ : F → E` be an injective map from the sites of a small system to the sites of a large one,
with the same states at `f` and `σ f`, and let the terms of the small system be terms of the large
one. A configuration of the small system extends to the large one by the vacuum outside the image of
`σ`. If the couplings of the other terms vanish, the dressing of the large system is the extension
of the dressing of the small one, and the expectation values agree
(`LGT.ProductVacuum.IsSubsystem.vacuumExpectation_eq`).

With the locality of the expectation values (`LGTLean/Reduction/ProductVacuum/Locality.lean`) this
compares two systems of different size and with different boundary conditions: if every term of the
large system that acts on levels less than `n` comes from the small one, the expectation values of
an operator on level zero differ by at most a constant times `ρ^n`, uniformly in the size of both
(`LGT.ProductVacuum.IsWeakPerturbationIn.norm_vacuumExpectation_sub_subsystem_le`). For a box in
a torus the sites of the box, embedded in the torus, are the small system.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.extend` — the extension of a configuration by the vacuum.
* `LGT.ProductVacuum.extendL1` — the extension of functions of the configuration.

## Main results

* `LGT.ProductVacuum.IsSubsystem.vacuumExpectation_eq`
* `LGT.ProductVacuum.IsWeakPerturbationIn.norm_vacuumExpectation_sub_subsystem_le`
-/

open ManyBody Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Intertwining operators -/

section Intertwine

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {J : V →L[ℂ] W}
  {A A' : V →L[ℂ] V} {B B' : W →L[ℂ] W}

/-- An operator that intertwines `A` and `B` intertwines their exponentials. -/
theorem exp_intertwine (h : ∀ f, J (A f) = B (J f)) (f : V) :
    J (NormedSpace.exp A f) = NormedSpace.exp B (J f) := by
  have hpow : ∀ (n : ℕ) (f : V), J ((A ^ n) f) = (B ^ n) (J f) := by
    intro n
    induction n with
    | zero => exact fun f ↦ rfl
    | succ n ih =>
      intro f
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL
    (J.comp (ContinuousLinearMap.apply ℂ V f))
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ W (J f))
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  change J (((n.factorial : ℂ)⁻¹ • A ^ n) f) = ((n.factorial : ℂ)⁻¹ • B ^ n) (J f)
  rw [smul_apply, smul_apply, map_smul, hpow]

theorem conjExp_intertwine (h : ∀ f, J (A f) = B (J f)) (h' : ∀ f, J (A' f) = B' (J f)) (f : V) :
    J (conjExp A A' f) = conjExp B B' (J f) := by
  have hneg : ∀ f, J ((-A) f) = (-B) (J f) := fun f ↦ by
    rw [neg_apply, neg_apply, map_neg, h]
  simp only [conjExp, mul_apply_eq_comp, exp_intertwine hneg, h', exp_intertwine h]

end Intertwine

/-! ### Extension by the vacuum -/

section Extend

variable {E F : Type*} {X : E → Type*} (o : Config X) (σ : F ↪ E)

open Classical in
/-- The extension of a configuration of the small system by the vacuum. -/
def extend (y : Config fun f ↦ X (σ f)) : Config X := fun e ↦
  if h : ∃ f, σ f = e then h.choose_spec ▸ y h.choose else o e

/-- The vacuum of the small system. -/
abbrev restrictVacuum : Config fun f ↦ X (σ f) := fun f ↦ o (σ f)

@[simp]
theorem extend_apply (y : Config fun f ↦ X (σ f)) (f : F) : extend o σ y (σ f) = y f := by
  have key : ∀ (f' : F) (h : σ f' = σ f), (h ▸ y f' : X (σ f)) = y f := by
    intro f' h
    obtain rfl := σ.injective h
    rfl
  have h : ∃ f', σ f' = σ f := ⟨f, rfl⟩
  rw [extend, dite_eq_left h]
  exact key _ h.choose_spec

theorem extend_of_notMem (y : Config fun f ↦ X (σ f)) {e : E} (h : ∀ f, σ f ≠ e) :
    extend o σ y e = o e := by
  rw [extend, dite_eq_right (by simpa using h)]

theorem extend_injective : Function.Injective (extend o σ) := fun y y' h ↦ funext fun f ↦ by
  rw [← extend_apply o σ y, h, extend_apply]

/-- The extensions are the configurations in the vacuum outside the small system. -/
theorem extend_restrict {x : Config X} (hx : ∀ e, (∀ f, σ f ≠ e) → x e = o e) :
    extend o σ (fun f ↦ x (σ f)) = x := by
  funext e
  by_cases h : ∃ f, σ f = e
  · obtain ⟨f, rfl⟩ := h
    exact extend_apply o σ _ f
  · rw [extend_of_notMem o σ _ (by simpa using h), hx e (by simpa using h)]

theorem extend_vacuum : extend o σ (restrictVacuum o σ) = o :=
  extend_restrict o σ fun _ _ ↦ rfl

variable [∀ e, DecidableEq (X e)]

omit [∀ e, DecidableEq (X e)] in
theorem apart_extend_iff {y y' : Config fun f ↦ X (σ f)} :
    Apart o (extend o σ y) (extend o σ y') ↔ Apart (restrictVacuum o σ) y y' := by
  refine ⟨fun h f ↦ by simpa using h (σ f), fun h e ↦ ?_⟩
  by_cases he : ∃ f, σ f = e
  · obtain ⟨f, rfl⟩ := he
    simpa using h f
  · exact Or.inl (extend_of_notMem o σ _ (by simpa using he))

theorem extend_join (y y' : Config fun f ↦ X (σ f)) :
    extend o σ (join (restrictVacuum o σ) y y') = join o (extend o σ y) (extend o σ y') := by
  funext e
  by_cases he : ∃ f, σ f = e
  · obtain ⟨f, rfl⟩ := he
    simp [join]
  · have he' : ∀ f, σ f ≠ e := by simpa using he
    simp [join, extend_of_notMem o σ _ he']

end Extend

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] {X : E → Type*}
  [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] (o : Config X) (σ : F ↪ E)

omit [DecidableEq E] [DecidableEq F] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem energy_extend {ε : ∀ e, X e → ℝ} (hε : ∀ e, ε e (o e) = 0)
    (y : Config fun f ↦ X (σ f)) :
    energy ε (extend o σ y) = energy (fun f ↦ ε (σ f)) y := by
  classical
  rw [energy, energy, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map σ)),
    Finset.sum_map]
  · simp
  · intro e _ he
    rw [extend_of_notMem o σ y (by simpa using he), hε]

/-- **The extension of the functions of the configuration** by zero. -/
def extendL1 : L1 (Config fun f ↦ X (σ f)) →L[ℂ] L1 (Config X) :=
  ∑ y, (PiLp.proj 1 (fun _ : Config fun f ↦ X (σ f) ↦ ℂ) y).smulRight (ket (extend o σ y))

theorem extendL1_apply (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ f = ∑ y, f y • ket (extend o σ y) := by
  simp [extendL1]

@[simp]
theorem extendL1_ket (y : Config fun f ↦ X (σ f)) :
    extendL1 o σ (ket y) = ket (extend o σ y) := by
  simp [extendL1_apply, ket_apply, ite_smul]

@[simp]
theorem extendL1_apply_extend (f : L1 (Config fun f ↦ X (σ f)))
    (y : Config fun f ↦ X (σ f)) : extendL1 o σ f (extend o σ y) = f y := by
  have h : ∀ x, extend o σ y = extend o σ x ↔ y = x := fun x ↦ (extend_injective o σ).eq_iff
  simp [extendL1_apply, ket_apply, h]

theorem extendL1_apply_vacuum (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ f o = f (restrictVacuum o σ) := by
  have h := extendL1_apply_extend o σ f (restrictVacuum o σ)
  rwa [extend_vacuum] at h

theorem extendL1_apply_of_ne (f : L1 (Config fun f ↦ X (σ f))) {x : Config X}
    (hx : ∀ y, extend o σ y ≠ x) : extendL1 o σ f x = 0 := by
  simp only [extendL1_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun y _ ↦ by rw [ite_eq_right (hx y).symm, mul_zero]

/-- Operators that agree on the basis functions are intertwined. -/
theorem intertwine_of_ket {A : L1 (Config fun f ↦ X (σ f)) →L[ℂ] L1 (Config fun f ↦ X (σ f))}
    {B : L1 (Config X) →L[ℂ] L1 (Config X)}
    (h : ∀ y, extendL1 o σ (A (ket y)) = B (ket (extend o σ y)))
    (f : L1 (Config fun f ↦ X (σ f))) : extendL1 o σ (A f) = B (extendL1 o σ f) := by
  rw [apply_eq_sum A f, extendL1_apply o σ f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [map_smul, map_smul, h]

theorem extendL1_diag {w : Config (fun f ↦ X (σ f)) → ℂ} {w' : Config X → ℂ}
    (h : ∀ y, w' (extend o σ y) = w y) (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (diag w f) = diag w' (extendL1 o σ f) :=
  intertwine_of_ket o σ (fun y ↦ by rw [diag_ket, diag_ket, map_smul, extendL1_ket, h]) f

/-- The extension is multiplicative in the algebra of excitations. -/
theorem extendL1_creation (T : L1 (Config fun f ↦ X (σ f)))
    (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (creation (.trivial (restrictVacuum o σ)) (WithLp.ofLp T) f) =
      creation (.trivial o) (WithLp.ofLp (extendL1 o σ T)) (extendL1 o σ f) := by
  refine intertwine_of_ket o σ (fun y ↦ ?_) f
  have h1 : creation (.trivial o) (WithLp.ofLp (extendL1 o σ T)) =
      ∑ x, T x • create (.trivial o) (extend o σ x) := by
    rw [creation, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map
      (⟨extend o σ, extend_injective o σ⟩ : Config (fun f ↦ X (σ f)) ↪ Config X))),
      Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ ↦
        congrArg (· • create (.trivial o) (extend o σ x)) (extendL1_apply_extend o σ T x)
    · intro x _ hx
      have h0 : extendL1 o σ T x = 0 := extendL1_apply_of_ne o σ T (by simpa using hx)
      exact (congrArg (fun a : ℂ ↦ a • create (.trivial o) x) h0).trans
        (zero_smul ℂ (create (.trivial o) x))
  rw [h1, creation_ket, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, smul_apply, create_trivial_ket, create_trivial_ket]
  by_cases hxy : Apart (restrictVacuum o σ) x y
  · rw [ite_eq_left hxy, ite_eq_left ((apart_extend_iff o σ).2 hxy), extendL1_ket, extend_join]
  · rw [ite_eq_right hxy, ite_eq_right fun h ↦ hxy ((apart_extend_iff o σ).1 h), map_zero]

variable {o σ}

/-- An operator on the small system, as the part of a matrix of the large system supported there. -/
theorem extendL1_ofMatrix {B : Matrix (Config X) (Config X) ℂ}
    (hB : B ∈ supportedOperators X (Finset.univ.map σ)) (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (ofMatrix (B.submatrix (extend o σ) (extend o σ)) f) =
      ofMatrix B (extendL1 o σ f) := by
  refine intertwine_of_ket o σ (fun y ↦ ?_) f
  ext x
  rw [ofMatrix_ket_apply]
  by_cases hx : ∃ z, extend o σ z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [extendL1_apply_extend, ofMatrix_ket_apply, Matrix.submatrix_apply]
  · rw [extendL1_apply_of_ne o σ _ (by simpa using hx)]
    by_contra h0
    refine hx ⟨fun f ↦ x (σ f), extend_restrict o σ fun e he ↦ ?_⟩
    by_contra h1
    refine h0 (apply_eq_zero_of_mem_supportedOperators hB (v := e) (by simpa using he) ?_).symm
    rwa [extend_of_notMem o σ y he]

/-! ### The dressing of the subsystem -/

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S : ι → Finset E} {S' : ι' → Finset F}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Φ' : Interaction (fun f ↦ X (σ f)) S'} {Δ v : ℝ}
  {k d k' d' : ℕ} {Δ' v' : ℝ} {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] {τ : ι' ↪ ι}
  {c : ι → ℂ} {c' : ι' → ℂ}

variable (o σ Φ Φ' τ c c') in
/-- **The small system consists of the terms `τ j` of the large one**, with the same couplings, and
the couplings of the other terms vanish. -/
structure IsSubsystem : Prop where
  /-- The terms of the small system act on it. -/
  subset : ∀ j, S (τ j) ⊆ Finset.univ.map σ
  /-- The terms are equal. -/
  term : ∀ j, Φ'.term j = (Φ.term (τ j)).submatrix (extend o σ) (extend o σ)
  /-- The couplings are equal. -/
  coupling : ∀ j, c (τ j) = c' j
  /-- The other couplings vanish. -/
  coupling_eq_zero : ∀ i, (∀ j, τ j ≠ i) → c i = 0

namespace IsSubsystem

variable (hs : IsSubsystem o σ Φ Φ' τ c c')
include hs

theorem extendL1_hamiltonian (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (ofMatrix (coupled Φ' c').hamiltonian f) =
      ofMatrix (coupled Φ c).hamiltonian (extendL1 o σ f) := by
  classical
  simp only [LocalInteraction.hamiltonian, ofMatrix_sum, sum_apply, map_sum, coupled_term, ofMatrix_smul,
    smul_apply, map_smul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map τ)) (fun i _ hi ↦ by
    rw [hs.coupling_eq_zero i (by simpa using hi), zero_smul]), Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hs.term, hs.coupling, extendL1_ofMatrix (supportedOperators_mono (hs.subset j) (Φ.mem _))]

theorem extendL1_conjExp_hamiltonian (T f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (conjExp (creation (.trivial (restrictVacuum o σ)) (WithLp.ofLp T))
        (ofMatrix (coupled Φ' c').hamiltonian) f) =
      conjExp (creation (.trivial o) (WithLp.ofLp (extendL1 o σ T)))
        (ofMatrix (coupled Φ c).hamiltonian) (extendL1 o σ f) :=
  conjExp_intertwine (extendL1_creation o σ T) hs.extendL1_hamiltonian f

/-- The iterates of the cluster equation of the large system are extensions. -/
theorem clusterIterate_eq (hε : ∀ e, ε e (o e) = 0) (n : ℕ) :
    clusterIterate o ε Φ n c = WithLp.ofLp (extendL1 o σ
      (WithLp.toLp 1 (clusterIterate (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' n c'))) := by
  induction n with
  | zero =>
    rw [clusterIterate_zero, clusterIterate_zero, WithLp.toLp_zero, map_zero, WithLp.ofLp_zero]
  | succ n ih =>
    rw [clusterIterate_succ, clusterIterate_succ, ih]
    set T := WithLp.toLp 1 (clusterIterate (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' n c') with hT
    have h1 := hs.extendL1_conjExp_hamiltonian T (ket (restrictVacuum o σ))
    rw [extendL1_ket, extend_vacuum] at h1
    funext x
    rw [clusterStep, ← LocalInteraction.hamiltonian, ← h1]
    by_cases hx : ∃ z, extend o σ z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [extendL1_apply_extend, extendL1_apply_extend, energy_extend o σ hε]
      rfl
    · rw [extendL1_apply_of_ne o σ _ (by simpa using hx),
        extendL1_apply_of_ne o σ _ (by simpa using hx), neg_zero, zero_div]

variable (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
  (h' : IsWeakPerturbationIn (.trivial (restrictVacuum o σ)) p' (fun f ↦ ε (σ f)) S' Φ'.term Δ' v'
    k' d')
  (hc : ‖c‖ < 1) (hc' : ‖c'‖ < 1)
include h h' hc hc'

/-- **The dressing of the large system is the extension of the one of the small system.** -/
theorem dressing_eq : dressing o ε Φ c = WithLp.ofLp (extendL1 o σ
    (WithLp.toLp 1 (dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c'))) := by
  have h1 := h.tendsto_clusterIterate hc
  have h2 : Continuous fun T : Config (fun f ↦ X (σ f)) → ℂ ↦
      WithLp.ofLp (extendL1 o σ (WithLp.toLp 1 T)) :=
    (PiLp.continuous_ofLp 1 _).comp
      ((extendL1 o σ).continuous.comp (PiLp.continuous_toLp 1 _))
  refine tendsto_nhds_unique h1 (((h2.tendsto _).comp (h'.tendsto_clusterIterate hc')).congr
    fun n ↦ (hs.clusterIterate_eq h.energy_vacuum n).symm)

/-- The operator `M` of the large system is the one of the small system on the extensions. -/
theorem extendL1_excitationOp (f : L1 (Config fun f ↦ X (σ f))) :
    extendL1 o σ (excitationOp (restrictVacuum o σ) (fun f ↦ ε (σ f)) (coupled Φ' c')
        (dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c') f) =
      excitationOp o ε (coupled Φ c) (dressing o ε Φ c) (extendL1 o σ f) := by
  rw [hs.dressing_eq h h' hc hc']
  set T := WithLp.toLp 1 (dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c') with hT
  have hdiag := extendL1_diag o σ (w := fun y ↦ (energy (fun f ↦ ε (σ f)) y : ℂ)⁻¹)
    (w' := fun x ↦ (energy ε x : ℂ)⁻¹) (fun y ↦ by rw [energy_extend o σ h.energy_vacuum])
  have hdiag' := extendL1_diag o σ (w := fun y ↦ (energy (fun f ↦ ε (σ f)) y : ℂ))
    (w' := fun x ↦ (energy ε x : ℂ)) (fun y ↦ by rw [energy_extend o σ h.energy_vacuum])
  have hK : ∀ f, extendL1 o σ (undressed (restrictVacuum o σ) (fun f ↦ ε (σ f)) (coupled Φ' c')
      (WithLp.ofLp T) f) =
      undressed o ε (coupled Φ c) (WithLp.ofLp (extendL1 o σ T)) (extendL1 o σ f) := fun f ↦
    conjExp_intertwine (extendL1_creation o σ T) (fun g ↦ by
      rw [add_apply, add_apply, map_add, hdiag', hs.extendL1_hamiltonian]) f
  have hE : dressedEnergy (restrictVacuum o σ) (coupled Φ' c') (WithLp.ofLp T) =
      dressedEnergy o (coupled Φ c) (WithLp.ofLp (extendL1 o σ T)) := by
    have h1 := hs.extendL1_conjExp_hamiltonian T (ket (restrictVacuum o σ))
    rw [extendL1_ket, extend_vacuum] at h1
    rw [dressedEnergy, dressedEnergy, ← h1, extendL1_apply_vacuum]
  have hT' : dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c' = WithLp.ofLp T := rfl
  rw [hT', excitationOp_apply, excitationOp_apply, map_add, map_sub, map_smul, map_smul, hK, hdiag,
    hE, extendL1_ket, extend_vacuum, extendL1_apply_vacuum]

/-- **The expectation values of the large system are those of the small one.** -/
theorem vacuumExpectation_eq {O : Matrix (Config X) (Config X) ℂ}
    (hO : O ∈ supportedOperators X (Finset.univ.map σ)) :
    vacuumExpectation o ε Φ c O = vacuumExpectation (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c'
      (O.submatrix (extend o σ) (extend o σ)) := by
  have hT := h.isClusterSolution_dressing hc
  have hT' := h'.isClusterSolution_dressing hc'
  have key := hT'.eq_smul_vacuumFunctional (h'.withCouplings hc'.le) (L := ⊤)
    (l := (vacuumFunctional o ε (coupled Φ c) (dressing o ε Φ c) : L1 (Config X) →ₗ[ℂ] ℂ) ∘ₗ
      (extendL1 o σ : L1 (Config fun f ↦ X (σ f)) →ₗ[ℂ] L1 (Config X))) (a := 1)
    (fun _ _ ↦ Submodule.mem_top) (fun f _ ↦ ?_)
    (f := conjExp (creation (.trivial (restrictVacuum o σ))
      (dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c'))
      (ofMatrix (O.submatrix (extend o σ) (extend o σ))) (ket (restrictVacuum o σ)))
    Submodule.mem_top
  · rw [one_mul] at key
    rw [vacuumExpectation, vacuumExpectation, expectation, expectation, ← key]
    change _ = vacuumFunctional o ε (coupled Φ c) (dressing o ε Φ c) (extendL1 o σ _)
    have h1 := conjExp_intertwine (extendL1_creation o σ
      (WithLp.toLp 1 (dressing (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c')))
      (extendL1_ofMatrix hO) (ket (restrictVacuum o σ))
    rw [← hs.dressing_eq h h' hc hc', extendL1_ket, extend_vacuum] at h1
    exact congrArg _ h1.symm
  · change vacuumFunctional o ε (coupled Φ c) (dressing o ε Φ c) (extendL1 o σ _) = _
    rw [hs.extendL1_excitationOp h h' hc hc',
      hT.vacuumFunctional_excitationOp (h.withCouplings hc.le), extendL1_apply_vacuum, one_mul]

end IsSubsystem

/-- **Comparison of a system with a part of it.** Let the terms of a system `F` be terms `τ j` of a
system `E`, with the couplings `c'_j = c_{τ j}`, all of absolute value at most `ρ < 1`, and let
every term of `E` that acts on levels less than `n` be a term of `F`. Then the expectation values of
an operator `O` on a set `s` of sites of level zero, which belongs to `F`, differ by at most
`4 w e^{|s|/k} ρ^n`, `w` a bound of the norm of `O` for the block norm of the large system. The
constant does not depend on the number of sites. -/
theorem IsWeakPerturbationIn.norm_vacuumExpectation_sub_subsystem_le {lev : E → ℕ} {n : ℕ}
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    (h' : IsWeakPerturbationIn (.trivial (restrictVacuum o σ)) p' (fun f ↦ ε (σ f)) S' Φ'.term Δ' v'
      k' d')
    (hlev : IsLevel S lev) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hc : ‖c‖ ≤ ρ)
    (hsub : ∀ j, S (τ j) ⊆ Finset.univ.map σ)
    (hterm : ∀ j, Φ'.term j = (Φ.term (τ j)).submatrix (extend o σ) (extend o σ))
    (hcc : ∀ j, c (τ j) = c' j) (hn : ∀ i, (∀ e ∈ S i, lev e < n) → ∃ j, τ j = i)
    {O : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hO : O ∈ supportedOperators X s)
    (hsσ : s ⊆ Finset.univ.map σ) (hs : ∀ e ∈ s, lev e = 0) {w : ℝ}
    (hw : blockOpNorm p o (ofMatrix O) ≤ w) :
    ‖vacuumExpectation o ε Φ c O - vacuumExpectation (restrictVacuum o σ) (fun f ↦ ε (σ f)) Φ' c'
        (O.submatrix (extend o σ) (extend o σ))‖ ≤
      4 * (w * Real.exp (s.card / k)) * ρ ^ n := by
  classical
  set c₀ : ι → ℂ := fun i ↦ if ∃ j, τ j = i then c i else 0 with hc₀
  have hc₀' : ‖c₀‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun i ↦ by
    rw [hc₀]
    dsimp only
    split_ifs
    · exact (norm_le_pi_norm c i).trans hc
    · rw [norm_zero]
      exact hρ0.le
  have hs' : IsSubsystem o σ Φ Φ' τ c₀ c' :=
    { subset := hsub
      term := hterm
      coupling := fun j ↦ by rw [hc₀, ← hcc]; exact ite_eq_left ⟨j, rfl⟩
      coupling_eq_zero := fun i hi ↦ ite_eq_right (by simpa using hi) }
  have hc' : ‖c'‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun j ↦ by
    rw [← hcc]
    exact (norm_le_pi_norm c _).trans hc
  rw [← hs'.vacuumExpectation_eq h h' (hc₀'.trans_lt hρ) (hc'.trans_lt hρ)
    (supportedOperators_mono hsσ hO)]
  exact h.norm_expectation_sub_le hlev hρ0 hρ hc hc₀'
    (fun i hi ↦ (ite_eq_left (hn i hi)).symm) hO hs hw

end ProductVacuum

end LGT

end
