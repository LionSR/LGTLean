/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseCover
import LGTLean.Net.HeatBathSlice

/-!
# Uniform local relaxation on connected phase patches

A local conditional law is a scalar multiple of the same graph model
with a new background. The graph shapes of bounded size form a finite
family. Their possible actions, including arbitrary exterior conditions,
form a compact set once the local coordinates have been indexed by a
standard finite type.

It suffices to give height bounds on canonical finite shapes for
each allowed volume and background, with possibly distinct jump
and angular exponents. For convex lifts we use the exact worst
heights over this family. The cap on the number of edges affects
only the prefactor.
-/

noncomputable section

open Finset Real MeasureTheory

namespace LGT.Lattice

open AngleModel HeatBath HeatBath.Landscape

variable {V E V' E' : Type*} {Λ : Lattice V E} {Γ : Lattice V' E'}
  {i : V' ↪ V} {j : E' ↪ E}

/-- An embedding respecting both endpoint maps, allowing extra links
in the larger graph. -/
structure Subgraph (Λ : Lattice V E) (Γ : Lattice V' E') (i : V' ↪ V) (j : E' ↪ E) :
    Prop where
  src : ∀ e, Λ.src (j e) = i (Γ.src e)
  dst : ∀ e, Λ.dst (j e) = i (Γ.dst e)

section Patch

variable [DecidableEq E]

/-- The patch includes the endpoints of all its links and any two
vertices can be joined inside the patch. -/
structure Patch (Λ : Lattice V E) (S : Finset V) (T : Finset E) : Prop where
  ends : ∀ e ∈ T, Λ.src e ∈ S ∧ Λ.dst e ∈ S
  connected : ∀ u ∈ S, ∀ v ∈ S, ∃ p : Λ.Path u v, p.links ⊆ T

omit [DecidableEq E] in
private theorem image_inside {X : Type*} (s : Finset X) :
    ∃ k : Fin #s ↪ X, ∀ x, x ∈ s ↔ ∃ a, k a = x := by
  let k := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨k, fun x ↦ ⟨fun hx ↦ ⟨s.equivFin ⟨x, hx⟩, ?_⟩, ?_⟩⟩
  · exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨x, hx⟩)
  · rintro ⟨a, rfl⟩
    exact (s.equivFin.symm a).property

private theorem Subgraph.pull_path (h : Λ.Subgraph Γ i j) {x y : V} (p : Λ.Path x y)
    (hp : ∀ e ∈ p.links, ∃ a, j a = e) {x' y' : V'} (hx : x = i x') (hy : y = i y') :
    Nonempty (Γ.Path x' y') := by
  induction p generalizing x' with
  | nil =>
    obtain rfl := i.injective (hx.symm.trans hy)
    exact ⟨.nil _⟩
  | forward e p ih =>
    obtain ⟨a, rfl⟩ := hp e (mem_insert_self _ _)
    obtain rfl := i.injective ((h.src a).symm.trans hx)
    obtain ⟨q⟩ := ih (fun _ he ↦ hp _ (mem_insert_of_mem he)) (h.dst a) hy
    exact ⟨.forward a q⟩
  | backward e p ih =>
    obtain ⟨a, rfl⟩ := hp e (mem_insert_self _ _)
    obtain rfl := i.injective ((h.dst a).symm.trans hx)
    obtain ⟨q⟩ := ih (fun _ he ↦ hp _ (mem_insert_of_mem he)) (h.src a) hy
    exact ⟨.backward a q⟩

variable {S : Finset V} {T : Finset E}

/-- Give the patch standard finite vertex and edge labels. -/
theorem Patch.model (h : Λ.Patch S T) (hs : S.Nonempty) :
    ∃ (Γ : Lattice (Fin #S) (Fin #T)) (i : Fin #S ↪ V) (j : Fin #T ↪ E),
      Λ.Subgraph Γ i j ∧ (∀ x, x ∈ S ↔ ∃ a, i a = x) ∧ univ.image j = T ∧
        ∃ r, Nonempty (∀ v, Γ.Path v r) := by
  obtain ⟨i, hi⟩ := image_inside S
  obtain ⟨j, hj⟩ := image_inside T
  have he (e : Fin #T) := h.ends (j e) ((hj _).mpr ⟨e, rfl⟩)
  choose s hs' using fun e ↦ (hi _).mp (he e).1
  choose t ht' using fun e ↦ (hi _).mp (he e).2
  let Γ : Lattice (Fin #S) (Fin #T) := ⟨s, t⟩
  have hsub : Λ.Subgraph Γ i j := ⟨fun e ↦ (hs' e).symm, fun e ↦ (ht' e).symm⟩
  let r : Fin #S := ⟨0, card_pos.mpr hs⟩
  refine ⟨Γ, i, j, hsub, hi, ?_, r, ⟨fun v ↦ Classical.choice ?_⟩⟩
  · ext e
    simp [hj]
  · obtain ⟨p, hp⟩ := h.connected (i v) ((hi _).mpr ⟨v, rfl⟩)
      (i r) ((hi _).mpr ⟨r, rfl⟩)
    exact hsub.pull_path p (fun e he ↦ (hj e).mp (hp he)) rfl rfl

end Patch

section Slices

variable [DecidableEq V] [DecidableEq V'] [Fintype E] [Fintype E']

omit [Fintype E] [Fintype E'] in
private theorem slice_mul (j : E' ↪ E) (x : E → Circle) (y : E' → Circle) :
    slice j x y = slice j x 1 * slice j (1 : E → Circle) y := by
  funext e
  by_cases he : ∃ a, j a = e
  · obtain ⟨a, rfl⟩ := he
    simp
  · rw [Pi.mul_apply, slice_outside _ _ _ _ he, slice_outside _ _ _ _ he,
      slice_outside _ _ _ _ he, Pi.one_apply, mul_one]

private theorem slice_prod (j : E' ↪ E) (y : E' → Circle) (s : E → V) (v : V) :
    (∏ e, if s e = v then slice j 1 y e else 1) =
      ∏ a, if s (j a) = v then y a else 1 := by
  classical
  rw [← prod_subset (subset_univ (univ.image j)) (by
    intro e _ he
    have hn : ¬∃ a, j a = e := by simpa using he
    simp [slice_outside j (1 : E → Circle) y e hn]), prod_image j.injective.injOn]
  simp

/-- All external links enter the patch only through a background phase. -/
theorem Subgraph.phaseField (h : Λ.Subgraph Γ i j) (Q : V → Circle)
    (x : E → Circle) (y : E' → Circle) (v : V') :
    Λ.phaseField Q (slice j x y) (i v) =
      Γ.phaseField (Λ.phaseField Q (slice j x 1) ∘ i) y v := by
  rw [slice_mul j x y, phaseField_mul]
  simp only [Lattice.phaseField, Function.comp_apply, circleDivergence_eq, slice_prod,
    h.src, h.dst, i.injective.eq_iff]

omit [DecidableEq V'] [Fintype E'] in
theorem Subgraph.phaseField_outside [Finite E'] (h : Λ.Subgraph Γ i j) (Q : V → Circle)
    (x : E → Circle) (y : E' → Circle) (v : V) (hv : ¬∃ a, i a = v) :
    Λ.phaseField Q (slice j x y) v = Λ.phaseField Q (slice j x 1) v := by
  let := Fintype.ofFinite E'
  rw [slice_mul j x y, phaseField_mul, circleDivergence_eq, slice_prod, slice_prod]
  have hn (a : V') : i a ≠ v := fun ha ↦ hv ⟨a, ha⟩
  simp [h.src, h.dst, hn]

variable [Fintype V] [Fintype V'] {a : C(Circle, ℝ)} {w : Circle → ℝ} {β B : ℝ}

/-- The scalar multiplying the pinned density is independent of the
configuration inside the patch. -/
theorem Subgraph.density (h : Λ.Subgraph Γ i j) (Q : V → Circle)
    (hw : PhaseBounds a w β B) (x : E → Circle) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, (hw.density Λ Q).val (slice j x y) =
      c * ∏ v, w (Γ.phaseField (Λ.phaseField Q (slice j x 1) ∘ i) y v) := by
  let S := univ.image i
  let c := ∏ v ∈ univ \ S, w (Λ.phaseField Q (slice j x 1) v)
  refine ⟨c, prod_pos (fun _ _ ↦ hw.pos _), fun y ↦ ?_⟩
  change (∏ v, w (Λ.phaseField Q (slice j x y) v)) = _
  rw [← prod_sdiff (subset_univ S)]
  congr 1
  · refine prod_congr rfl fun v hv ↦ congrArg w (h.phaseField_outside Q x y _ ?_)
    simpa [S] using (mem_sdiff.mp hv).2
  · unfold S
    rw [prod_image i.injective.injOn]
    exact prod_congr rfl fun v _ ↦ congrArg w (h.phaseField Q x y v)

end Slices

section Uniform

variable {f : ℝ → ℝ} {k m N : ℕ} {B ε J D : ℝ} {a : C(Circle, ℝ)}

/-- A purely geometric hypothesis. It suffices to join every state to a
common reference on finite graphs with the prescribed range of sizes.
The reference need not minimize the energy. -/
def PhaseHeights (a : C(Circle, ℝ)) (k N : ℕ) (J D : ℝ) : Prop :=
  ∀ ⦃n m : ℕ⦄, k ≤ n → n ≤ N → ∀ (Γ : Lattice (Fin n) (Fin m)) (r : Fin n),
    (∀ v, Γ.Path v r) → ∀ Q, ∃ z,
      Passes (Γ.phaseEnergy Q a) z J ∧ ContinuousPasses (Γ.phaseEnergy Q a) z D

theorem PhaseHeights.mono {k' : ℕ} {J' D' : ℝ} (h : PhaseHeights a k N J D)
    (hk : k ≤ k') (hj : J ≤ J') (hd : D ≤ D') : PhaseHeights a k' N J' D' := by
  intro n m hn hn' Γ r p Q
  obtain ⟨z, h₁, h₂⟩ := h (hk.trans hn) hn' Γ r p Q
  exact ⟨z, fun x t ht ↦ h₁ x t ((add_le_add le_rfl hj).trans_lt ht),
    fun x t ht ↦ h₂ x t ((add_le_add le_rfl hd).trans_lt ht)⟩

theorem phaseHeights_convex (hf : ConvexPhase f) (N : ℕ) :
    PhaseHeights hf.action 4 N (slipDepth f N 2 π) (slipDepth f N 1 π) := by
  intro n m hn hn' Γ r p Q
  let Φ := (↑(∏ v, Q v) : ℂ).arg
  have hΦ : |Φ| ≤ π := Complex.abs_arg_le_pi _
  have hQ : ∏ v, Q v = Circle.exp Φ := (Circle.exp_arg _).symm
  have h₁ : 4 ≤ Fintype.card (Fin n) := by simpa using hn
  have h₂ : (4 : ℝ) ≤ Fintype.card (Fin n) := by exact_mod_cast h₁
  have ht : (Fintype.card (Fin n) : ℝ) ≤ N := by
    simpa only [Fintype.card_fin] using (Nat.cast_le.mpr hn' : (n : ℝ) ≤ N)
  obtain ⟨z, hz⟩ := exists_uniform_phase p hQ
  have hj := passes_phaseAction p hf h₁ hQ hΦ hz
  have hg := continuousPasses_phaseAction p hf (by omega) hQ hΦ hz
  refine ⟨z, fun x a ha ↦ hj x a ?_, fun x a ha ↦ hg x a ?_⟩
  · exact lt_of_le_of_lt (add_le_add le_rfl
      (hf.slipDepth_le_cap (by norm_num : (0 : ℝ) < 2) (by linarith) hΦ ht)) ha
  · exact lt_of_le_of_lt (add_le_add le_rfl
      (hf.slipDepth_le_cap one_pos (by linarith) hΦ ht)) ha

private abbrev Shape (k N m : ℕ) :=
  {t : Σ n : Fin (N + 1), Lattice (Fin n.val) (Fin m) //
    k ≤ t.1.val ∧ ∃ r, Nonempty (∀ v, t.2.Path v r)}

private def patchActions (a : C(Circle, ℝ)) (k N m : ℕ) : Set C(Fin m → Circle, ℝ) :=
  ⋃ t : Shape k N m, Set.range (fun Q ↦ t.val.2.phaseEnergy Q a)

private theorem compact_patchActions (a : C(Circle, ℝ)) (k N m : ℕ) :
    IsCompact (patchActions a k N m) := by
  let _inst (n : Fin (N + 1)) : Finite (Lattice (Fin n.val) (Fin m)) :=
    Finite.of_injective (fun Γ ↦ (Γ.src, Γ.dst)) (by
      rintro ⟨s, t⟩ ⟨s', t'⟩
      simp)
  refine isCompact_iUnion (fun t ↦ isCompact_range ?_)
  let Γ := t.val.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : (_ → Circle) × (Fin m → Circle) ↦
    ∑ v, a (x.1 v * Γ.circleDivergence v x.2))
  exact continuous_finsetSum _ fun v _ ↦ a.continuous.comp
    (((continuous_apply v).comp continuous_fst).mul
      ((Γ.continuous_circleDivergence v).comp continuous_snd))

private theorem patch_heights (hD : PhaseHeights a k N J D)
    (A : C(Fin m → Circle, ℝ)) (hA : A ∈ patchActions a k N m) :
    ∃ z, Passes A z J ∧ ContinuousPasses A z D := by
  obtain ⟨t, Q, rfl⟩ := Set.mem_iUnion.mp hA
  obtain ⟨hn, r, ⟨p⟩⟩ := t.property
  exact hD hn (Nat.le_of_lt_succ t.val.1.isLt) _ r p Q

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

private theorem uniform_shape (hD : PhaseHeights a k N J D) (m : ℕ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), k ≤ n → n ≤ N →
      ∀ (Γ : Lattice (Fin n) (Fin m)) (r : Fin n), (∀ v, Γ.Path v r) →
      ∀ (Q : Fin n → Circle) {β B : ℝ} {w : Circle → ℝ}, PhaseBounds a w β B →
      ∀ U : Weight (Fin m) Circle, (∃ c : ℝ, 0 < c ∧ ∀ y,
        U.val y = c * ∏ v, w (Γ.phaseField Q y v)) →
      U.Tensorizes (fun _ ↦ ν) univ (B ^ N * C * exp (β * (J + ε))) ∧
      U.AngularLSI ν univ (B ^ N * C * exp (β * (D + ε))) := by
  obtain ⟨C, hC, h⟩ := compact_lower ν (compact_patchActions a k N m)
    (patch_heights hD) he
  refine ⟨C, hC, ?_⟩
  intro n hn hn' Γ r p Q β B w hw U hU
  have hB := hw.one_le
  have hb := zero_lt_one.trans_le hB
  obtain ⟨c, hc, hy⟩ := hU
  let t : Shape k N m := ⟨⟨⟨n, Nat.lt_succ_of_le hn'⟩, Γ⟩, hn, r, ⟨p⟩⟩
  have hm : Γ.phaseEnergy Q a ∈ patchActions a k N m :=
    Set.mem_iUnion.mpr ⟨t, Q, rfl⟩
  have ha (x) : exp (β * -Γ.phaseEnergy Q a x) ≤ ∏ v, w (Γ.phaseField Q x v) ∧
      ∏ v, w (Γ.phaseField Q x v) ≤ B ^ N * exp (β * -Γ.phaseEnergy Q a x) := by
    have hp := hw.prod (Γ.phaseField Q x)
    exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hB hn') (exp_pos _).le)⟩
  have h' := h _ hm hw.coupling (show 0 < c * B ^ N by positivity) (inv_pos.mpr hc) U
    (fun x ↦ by rw [hy, mul_assoc]; exact mul_le_mul_of_nonneg_left (ha x).2 hc.le)
    (fun x ↦ by rw [hy, inv_mul_cancel_left₀ hc.ne']; exact (ha x).1)
  rwa [mul_comm c, mul_assoc (B ^ N) c, mul_inv_cancel₀ hc.ne', mul_one] at h'

/-- Uniform local inverse estimates from paths on canonical finite shapes.
The exterior and the normalization do not enter the exponential cost. -/
theorem PhaseHeights.uniform_patch (hD : PhaseHeights a k N J D)
    (hk : 0 < k) (M : ℕ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {S : Finset V} {T : Finset E},
      Λ.Patch S T → k ≤ #S → #S ≤ N → #T ≤ M →
      ∀ (Q : V → Circle) {β B : ℝ} {w : Circle → ℝ} (hw : PhaseBounds a w β B),
      (hw.density Λ Q).Tensorizes (fun _ ↦ ν) T (B ^ N * C * exp (β * (J + ε))) ∧
      (hw.density Λ Q).AngularLSI ν T (B ^ N * C * exp (β * (D + ε))) := by
  choose c hc h using fun m : Fin (M + 1) ↦ uniform_shape ν hD m.val he
  obtain ⟨u, hu⟩ := Finite.bddAbove_range c
  refine ⟨max 1 u, by positivity, ?_⟩
  intro V E _ _ _ _ Λ S T hp hs hn hm Q β B w hw
  obtain ⟨Γ, i, j, hsub, _, hj, r, ⟨p⟩⟩ := hp.model (card_pos.mp (by omega))
  let m : Fin (M + 1) := ⟨#T, Nat.lt_succ_of_le hm⟩
  have hle (d : ℝ) : B ^ N * c m * exp (β * d) ≤ B ^ N * max 1 u * exp (β * d) := by
    have := hw.one_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((hu (Set.mem_range_self m)).trans (le_max_right _ _)) (by positivity)) (by positivity)
  have hb (x : E → Circle) := h m #S hs hn Γ r p (Λ.phaseField Q (slice j x 1) ∘ i) hw
    ((hw.density Λ Q).precompose (slice j x)) (hsub.density Q hw x)
  rw [← hj]
  exact ⟨Weight.Tensorizes.of_slice j fun x ↦ (hb x).1.mono (hle _),
    Weight.AngularLSI.of_slice j fun x ↦ (hb x).2.mono (hle _)⟩

/-- Local inequalities for connected patches. The prefactor is uniform
over the ambient graph, exterior spins, graph shape, background phases
and the perturbing weight. The exponents are the exact worst depths
over the vertex cap and all phases. -/
theorem uniform_patch_scaled (hf : ConvexPhase f) (N M : ℕ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {S : Finset V} {T : Finset E},
      Λ.Patch S T → 4 ≤ #S → #S ≤ N → #T ≤ M →
      ∀ (Q : V → Circle) {β B : ℝ} {w : Circle → ℝ} (hw : PhaseBounds hf.action w β B),
      (hw.density Λ Q).Tensorizes (fun _ ↦ ν) T (B ^ N * C * exp (β * (slipDepth f N 2 π + ε))) ∧
      (hw.density Λ Q).AngularLSI ν T (B ^ N * C * exp (β * (slipDepth f N 1 π + ε))) :=
  PhaseHeights.uniform_patch ν (phaseHeights_convex hf N) (by decide) M he

/-- Fixed perturbation bound version of `uniform_patch_scaled`. -/
theorem uniform_patch (hf : ConvexPhase f) (N M : ℕ) (hB : 1 ≤ B) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {S : Finset V} {T : Finset E},
      Λ.Patch S T → 4 ≤ #S → #S ≤ N → #T ≤ M →
      ∀ (Q : V → Circle) {β : ℝ} {w : Circle → ℝ} (hw : PhaseBounds hf.action w β B),
      (hw.density Λ Q).Tensorizes (fun _ ↦ ν) T (C * exp (β * (slipDepth f N 2 π + ε))) ∧
      (hw.density Λ Q).AngularLSI ν T (C * exp (β * (slipDepth f N 1 π + ε))) := by
  obtain ⟨C, hC, h⟩ := uniform_patch_scaled ν hf N M he
  refine ⟨B ^ N * C, by positivity, ?_⟩
  intro V E _ _ _ _ Λ S T hp hs hn hm Q β w hw
  exact h hp hs hn hm Q hw

end Uniform

end LGT.Lattice
