/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Gap
import LGTLean.Reduction.ProductVacuum.InteractionPacking
import LGTLean.Reduction.ProductVacuum.ShiftBound

/-!
# The gap of a product vacuum perturbed by shifts of closed configurations

Let `H = Σ_e ε_e + Σ_i A_i` on finitely many sites, with one-site energies that vanish on the vacuum
state of a site and are at least `Δ > 0` on the others. Let every `A_i` change the state of every
site of its support `S_i` (`LGT.ProductVacuum.IsShift`), with column sums at most `c`, and preserve
a charge `q` that is additive over disjoint excitations. Assume that **a neutral configuration other
than the vacuum has at least `m` excited sites**. For the fluxes on the links of the square lattice
the charge is the divergence, a neutral configuration is a closed flux, and `m = 4`.

If every `S_i` has at most `k` sites, every site is in at most `d` of the `S_i`, and for some
`τ > 0`

`d c (q^k + (1 + 2 τ) q^{k - 1} m τ) ≤ Δ m τ`, `q = 1 + τ + τ²`,

then `H` has a dressed vacuum with the gap `Δ - d c (1 + 2 τ) q^{k - 1}` for every excited site
(`LGT.ProductVacuum.IsShiftPerturbation.exists_isDressedVacuum`). So the gap among the neutral
states is `m` times this number.

*Comparison.* `LGT.ProductVacuum.IsWeakPerturbationIn` asks for `2 e v d (k + 1) ≤ Δ`. It uses norms
of exponentials in place of the counting of `LGTLean/Reduction/ProductVacuum/ShiftBound.lean`, and
the bound `m ≥ 1` only.

*Proof.* The cluster equation maps the neutral functions `T` with
`Σ_{x excited at e} |supp x| |T(x)| ≤ m τ` into themselves, since then `Σ |T(x)| ≤ τ` at every site.
For a term with `e ∉ S_i` the excitation at `e` comes from one creation operator `a`, and `a² = 0`,
so that the part of `e^{-T} A_i e^T |o⟩` excited at `e` is that of a commutator with `a`.

This file mentions no gauge theory; it belongs in QICLean, with the files on product vacua.
-/

open ManyBody
open scoped ENNReal

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {Q : Type*} [AddCommGroup Q] {ι : Type*} [Fintype ι]

variable (o) in
/-- **Shifts of closed configurations.** These hypotheses express locality, the
charge selection rule and the gap of a single site. They are common to the
estimates about zero and about the first iterate. -/
structure IsShiftFamily (ε : ∀ e, X e → ℝ) (S : ι → Finset E)
    (A : ι → Matrix (Config X) (Config X) ℂ) (q : Config X → Q) (Δ c : ℝ) (k d m : ℕ) : Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states of a site have energy at least `Δ`. -/
  le_energy : ∀ e a, a ≠ o e → Δ ≤ ε e a
  /-- The gap of a site is positive. -/
  gap_pos : 0 < Δ
  /-- Every term changes all sites of its support. -/
  isShift : ∀ i, IsShift (S i) (A i) c
  /-- The bound on the terms is not negative. -/
  nonneg : 0 ≤ c
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ d
  /-- The charge is additive over disjoint excitations. -/
  charge_join : ∀ x y, Apart o x y → q (join o x y) = q x + q y
  /-- The terms preserve the charge. -/
  charge_eq : ∀ i x y, A i x y ≠ 0 → q x = q y
  /-- A neutral configuration other than the vacuum has at least `m` excited sites. -/
  le_card_excited : ∀ x, q x = 0 → x ≠ o → m ≤ (excited o x).card
  /-- The number `m` is not zero. -/
  one_le_card : 1 ≤ m

variable (o) in
/-- **A perturbation of a product vacuum by shifts of closed configurations**; see the module
docstring. -/
structure IsShiftPerturbation (ε : ∀ e, X e → ℝ) (S : ι → Finset E)
    (A : ι → Matrix (Config X) (Config X) ℂ) (q : Config X → Q) (Δ c τ : ℝ) (k d m : ℕ) : Prop
    extends IsShiftFamily o ε S A q Δ c k d m where
  /-- The size of the solution of the cluster equation at a site. -/
  pos : 0 < τ
  /-- The perturbation is weak. -/
  weak : d * c * ((1 + τ * (1 + τ)) ^ k + (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ)) ≤
    Δ * (m * τ)

namespace IsShiftPerturbation

variable {ε : ∀ e, X e → ℝ} {S : ι → Finset E} {A : ι → Matrix (Config X) (Config X) ℂ}
  {q : Config X → Q} {Δ c τ : ℝ} {k d m : ℕ}

/-- The one-site energies, without a bound on the terms. -/
theorem _root_.LGT.ProductVacuum.IsShiftFamily.isWeakCoupling
    (h : IsShiftFamily o ε S A q Δ c k d m) :
    IsWeakCoupling o ε S Δ 0 k d where
  energy_vacuum := h.energy_vacuum
  le_energy := h.le_energy
  gap_pos := h.gap_pos
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := le_rfl
  weak := by simpa using h.gap_pos.le

/-- The one-site energies, without a bound on the terms. -/
theorem isWeakCoupling (h : IsShiftPerturbation o ε S A q Δ c τ k d m) :
    IsWeakCoupling o ε S Δ 0 k d :=
  h.toIsShiftFamily.isWeakCoupling

/-- The loss of the gap for every excited site is less than `Δ`. -/
theorem loss_lt (h : IsShiftPerturbation o ε S A q Δ c τ k d m) :
    d * c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) < Δ := by
  have hτ := h.pos
  have hm : (0 : ℝ) < m := by exact_mod_cast h.one_le_card
  have hdc : 0 ≤ d * c := mul_nonneg (Nat.cast_nonneg d) h.nonneg
  rcases hdc.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact h.gap_pos
  · have h1 : 0 < d * c * (1 + τ * (1 + τ)) ^ k := by positivity
    have h2 := h.weak
    refine lt_of_mul_lt_mul_right (a := m * τ) ?_ (by positivity)
    linarith

omit [AddCommGroup Q] [Fintype ι] in
/-- A bound of the weight of a neutral function at a site bounds the sum of its values. -/
theorem _root_.LGT.ProductVacuum.excitedSum_le_of_siteNorm {T : Config X → ℂ}
    (hT : ∀ x, T x ≠ 0 → x ≠ o → m ≤ (excited o x).card) (hm : 1 ≤ m) (e : E)
    (h : siteNorm o 1 T e ≤ m * τ) : excitedSum o T e ≤ τ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left (le_trans ?_ h) hm0
  rw [siteNorm, blockNorm_one_eq, excitedSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [weigh]
  by_cases hx : x e = o e
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_left ((mem_excited o).2 hx), norm_mul, Complex.norm_real,
      Real.norm_natCast]
    by_cases hTx : T x = 0
    · simp [hTx]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact_mod_cast hT x hTx fun h0 ↦ hx (congrFun h0 e)

omit [AddCommGroup Q] [Fintype ι] in
/-- **The excitation of a site by a shift elsewhere**: for `e` outside `s`, the part of
`e^{-a†(T)} A e^{a†(T)} |o⟩` excited at `e` is bounded by the part of `T` that is excited at `e` and
in `s`. -/
theorem _root_.LGT.ProductVacuum.IsShift.blockNorm_excited_le {s : Finset E}
    {A : Matrix (Config X) (Config X) ℂ} (hA : IsShift s A c) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    {T : Config X → ℂ} (hT : ∀ e ∈ s, excitedSum o T e ≤ τ) (hs : s.card ≤ k) {e : E}
    (he : e ∉ s) :
    blockNorm 1 o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix A) (ket o)))) ≤
      c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) *
        blockNorm 1 o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T)) := by
  set a : Config X → ℂ := fun x ↦ if x e = o e then 0 else T x with ha
  set b : Config X → ℂ := fun x ↦ if x e = o e then T x else 0 with hb
  have hab : T = a + b := by
    funext x
    simp only [ha, hb, Pi.add_apply]
    split_ifs <;> simp
  have hae : ∀ x, a x ≠ 0 → x e ≠ o e := fun x hx h ↦ hx (ite_eq_left h)
  set a' := creation (.trivial o) a with ha'
  set F := conjExp (creation (.trivial o) b) (ofMatrix A) with hF
  have hbT : ∀ e' ∈ s, excitedSum o b e' ≤ τ := fun e' he' ↦ by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_) (hT e' he')
    simp only [hb]
    split_ifs <;> simp
  -- `F` does not see whether `e` is excited
  have hFP : Commute F (diag fun x ↦ if x e ≠ o e then 1 else 0) := by
    refine commute_conjExp (commute_creation_diag _ fun x hx y _ ↦ ?_) ?_
    · have hxe : x e = o e := by
        by_contra h
        exact hx (ite_eq_right h)
      simp [join, hxe]
    · refine ext_ket fun y ↦ ?_
      ext w
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul, diag_apply,
        PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
      by_cases h : A w y = 0
      · rw [h, mul_zero, mul_zero]
      · have h1 := (isLocal_of_mem_supportedOperators (o := o) hA.mem).excited_iff w y h e he
        simp only [ne_eq, h1]
  have hP1 : ∀ f : L1 (Config X), (∀ x, x e = o e → f x = 0) →
      ∀ x, x e = o e → F f x = 0 := by
    intro f hf x hx
    have h1 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B f x) hFP.eq
    have h2 : diag (fun x ↦ if x e ≠ o e then 1 else 0) f = f := by
      ext y
      by_cases hy : y e = o e
      · simp [hy, hf y hy]
      · simp [hy]
    simp only [mul_apply_eq_comp, h2, diag_apply] at h1
    simpa [hx] using h1
  have hP0 : ∀ x, x e ≠ o e → F (ket o) x = 0 := by
    intro x hx
    have h1 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) hFP.eq
    simpa [mul_apply_eq_comp, hx] using h1.symm
  -- a creation operator of `a` annihilates what is excited at `e`
  have ha0 : ∀ f : L1 (Config X), (∀ x, x e = o e → f x = 0) → a' f = 0 := by
    intro f hf
    rw [apply_eq_sum a' f]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x e = o e
    · rw [hf x hx, zero_smul]
    · rw [ha', creation_ket, Finset.sum_eq_zero, smul_zero]
      intro y _
      by_cases hy : a y = 0
      · rw [hy, zero_smul]
      · rw [create_trivial_ket, ite_eq_right, smul_zero]
        exact fun h ↦ (h e).elim (hae y hy) hx
  have hsplit : conjExp (creation (.trivial o) T) (ofMatrix A) (ket o) =
      F (ket o) + (F * a' - a' * F) (ket o) := by
    have hcomm : Commute a' (creation (.trivial o) b) :=
      commute_creation (ExchangeFactor.isCentralFun_trivial _) _
    have h1 : conjExp (creation (.trivial o) T) (ofMatrix A) = (1 - a') * F * (1 + a') := by
      have h2 : NormedSpace.exp (-a') = 1 - a' := by
        rw [exp_eq_one_add_of_mul_self (by rw [neg_mul_neg, ha',
          creation_mul_creation_eq_zero hae hae]), sub_eq_add_neg]
      rw [hab, creation_add, conjExp, neg_add, exp_add_of_commute hcomm.neg_left.neg_right,
        add_comm (creation (.trivial o) a), exp_add_of_commute hcomm.symm, h2, exp_creation_eq hae,
        hF, conjExp]
      simp only [← ha', mul_assoc]
    have hvac : a' (ket o) = WithLp.toLp 1 a := by
      ext x
      exact creation_vacuum_apply _ a x
    have h3 : a' (F (a' (ket o))) = 0 := by
      refine ha0 _ (hP1 _ fun x hx ↦ ?_)
      rw [hvac]
      exact ite_eq_left hx
    have h4 : (1 - a') * F * (1 + a') = F + (F * a' - a' * F) - a' * F * a' := by noncomm_ring
    rw [h1, h4, sub_apply, add_apply, mul_apply_eq_comp (a' * F), mul_apply_eq_comp a' F, h3,
      sub_zero]
  have hbd := hA.sum_norm_commutator_le (o := o) hc hτ hbT hs a
  rw [blockNorm_one_eq, blockNorm_one_eq]
  calc _ ≤ ∑ x, ‖(F * a' - a' * F) (ket o) x‖ := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [weigh]
        by_cases hx : x e = o e
        · simp [hx]
        · rw [ite_eq_left ((mem_excited o).2 hx), Complex.ofReal_one, one_mul, hsplit,
            PiLp.add_apply, hP0 x hx, zero_add]
    _ ≤ _ := hbd
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [weigh, near_apply, ha, mem_excited]
        by_cases hx : x e = o e <;> simp [hx]

/-- The neutral functions. -/
def _root_.LGT.ProductVacuum.neutralFunctions (q : Config X → Q) :
    Submodule ℂ (Config X → ℂ) where
  carrier := {T | ∀ x, q x ≠ 0 → T x = 0}
  add_mem' h1 h2 x hx := by simp [h1 x hx, h2 x hx]
  zero_mem' _ _ := rfl
  smul_mem' c T h1 x hx := by simp [h1 x hx]

/-- A bound at a site controls the total mass of a neutral function
excited there. -/
theorem _root_.LGT.ProductVacuum.IsShiftFamily.excitedSum_le
    (h : IsShiftFamily o ε S A q Δ c k d m)
    {T : Config X → ℂ} (hT : T ∈ neutralFunctions q) (e : E)
    (he : siteNorm o 1 T e ≤ m * τ) : excitedSum o T e ≤ τ :=
  excitedSum_le_of_siteNorm (fun x hx ↦ h.le_card_excited x (not_not.1 fun h0 ↦ hx (hT x h0)))
    h.one_le_card e he

theorem excitedSum_le (h : IsShiftPerturbation o ε S A q Δ c τ k d m) {T : Config X → ℂ}
    (hTq : T ∈ neutralFunctions q) (hT : ∀ e, siteNorm o 1 T e ≤ m * τ) (e : E) :
    excitedSum o T e ≤ τ :=
  h.toIsShiftFamily.excitedSum_le hTq e (hT e)

/-- **The cluster equation maps a ball of neutral functions into itself.** -/
theorem siteNorm_clusterStep_le (h : IsShiftPerturbation o ε S A q Δ c τ k d m)
    {T : Config X → ℂ} (hTq : T ∈ neutralFunctions q) (hT : ∀ e, siteNorm o 1 T e ≤ m * τ)
    (e : E) : siteNorm o 1 (clusterStep ε (.trivial o) A T) e ≤ m * τ := by
  have hw := h.isWeakCoupling
  have hΔ := h.gap_pos
  have hc := h.nonneg
  have hτ := h.pos.le
  have hex := h.excitedSum_le hTq hT
  set F : ι → Config X → ℂ := fun i ↦
    WithLp.ofLp (conjExp (creation (.trivial o) T) (ofMatrix (A i)) (ket o)) with hF
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hwdef
  set M : ℝ := (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) with hM
  have hM0 : 0 ≤ M := by positivity
  -- the energy compensates the number of excited sites
  have h1 : Δ * siteNorm o 1 (clusterStep ε (.trivial o) A T) e ≤
      ∑ i, blockNorm 1 o (weigh o w (F i)) := by
    rw [← le_inv_mul_iff₀ hΔ]
    exact hw.siteNorm_clusterStep_le_sum T e
  have h2 : ∀ i, blockNorm 1 o (weigh o w (F i)) ≤
      c * (1 + τ * (1 + τ)) ^ k * (if e ∈ S i then 1 else 0) +
        c * M * blockNorm 1 o (weigh o w (near o (S i) T)) := by
    intro i
    have hnn := blockNorm_nonneg 1 o (weigh o w (near o (S i) T))
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ ≤ blockNorm 1 o (F i) := by
            refine blockNorm_mono 1 o fun x ↦ ?_
            simp only [weigh, hwdef]
            split_ifs <;> simp
        _ ≤ c * (1 + τ * (1 + τ)) ^ (S i).card := by
            rw [blockNorm_one_eq]
            exact (h.isShift i).sum_norm_conjExp_vacuum_le hc hτ fun e _ ↦ hex e
        _ ≤ _ := by
            gcongr
            · nlinarith
            · exact h.card_support_le i
    · rw [ite_eq_right he, mul_zero, zero_add]
      exact (h.isShift i).blockNorm_excited_le hc hτ (fun e _ ↦ hex e) (h.card_support_le i) he
  have h3 : ∑ i, blockNorm 1 o (weigh o w (F i)) ≤
      c * (1 + τ * (1 + τ)) ^ k * d + c * M * (d * (m * τ)) := by
    refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    gcongr
    · exact h.card_terms_le e
    · exact (hw.sum_blockNorm_weigh_near_le (p := 1) T e).trans (by gcongr; exact hT e)
  refine le_of_mul_le_mul_left ((h1.trans h3).trans (le_trans (le_of_eq ?_) h.weak)) hΔ
  rw [hM]
  ring

/-- The error on the block with excited set `I` is at most `c M` for each
term meeting `I`. Keeping this count before applying the degree bound gives
the estimate used in `docs/conjectures/compact_qed_gap.md`, §1, “The gap”. -/
theorem _root_.LGT.ProductVacuum.IsShiftFamily.blockNorm_conjExp_sub_le_meeting
    (h : IsShiftFamily o ε S A q Δ c k d m) (hτ : 0 ≤ τ)
    {T : Config X → ℂ} (hex : ∀ e, excitedSum o T e ≤ τ)
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) x)) (f : Config X → ℂ) :
    blockNorm 1 o (WithLp.ofLp (conjExp (creation (.trivial o) T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) o +
          energy ε x) * f x) ≤
      c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) *
        blockNorm 1 o (weigh o (fun I ↦ ((meeting S I).card : ℝ)) f) := by
  have hw := h.isWeakCoupling
  have hc := h.nonneg
  rw [hw.conjExp_sub_eq_sum_commutator (ExchangeFactor.isCentralFun_trivial T) heq f]
  set M : ℝ := (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) with hM
  have hM0 : 0 ≤ M := by positivity
  calc _ ≤ ∑ i, c * M * blockNorm 1 o (near o (S i) f) := by
        refine (blockNorm_sum_le 1 o _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [blockNorm_one_eq, blockNorm_one_eq]
        exact (h.isShift i).sum_norm_commutator_le hc hτ (fun e _ ↦ hex e) (h.card_support_le i) f
    _ = _ := by
        rw [← Finset.mul_sum]
        simp only [near]
        rw [sum_blockNorm_weigh 1 o Finset.univ fun i I ↦ by split_ifs <;> norm_num]
        simp only [Finset.sum_boole, meeting]

/-- **A charge gap from the number of shifts meeting each configuration.**
For a cluster solution, put `M = (1 + 2 τ) (1 + τ (1 + τ))^(k-1)`.
Each excited site contributes `Δ` and each shift meeting the excited set
costs `c M`. A bound on this difference in a charge sector gives the
spectral bound in that sector, as in `docs/conjectures/compact_qed_gap.md`,
§1, “The gap”. -/
theorem _root_.LGT.ProductVacuum.IsShiftFamily.exists_gap_of_meeting
    (h : IsShiftFamily o ε S A q Δ c k d m) (hτ : 0 ≤ τ)
    (hloss : d * c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) < Δ)
    {T : Config X → ℂ} (hTq : T ∈ neutralFunctions q) (hT0 : T o = 0)
    (hex : ∀ e, excitedSum o T e ≤ τ)
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) x))
    {a : Q} {γ : ℝ} (hγ : ∀ x, q x = a → x ≠ o →
      γ ≤ Δ * (excited o x).card -
        c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) * (meeting S (excited o x)).card) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - d * c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1))) q E₀ ψ ∧
      HasGapOfCharge (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) q a E₀ γ := by
  have hw := h.isWeakCoupling
  set M := (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)
  have hc := h.nonneg
  have hM : 0 ≤ c * M := by positivity
  let μ := fun I : Finset E ↦ Δ * I.card - c * M * (meeting S I).card
  have hμ : ∀ I : Finset E, (Δ - d * c * M) * I.card ≤ μ I := by
    intro I
    have hdeg : ((meeting S I).card : ℝ) ≤ d * (I.card : ℝ) := by
      exact_mod_cast hw.card_terms_meeting_le I
    unfold μ
    linarith [mul_le_mul_of_nonneg_left hdeg hM]
  have hd := isDressingWith_of_sub_le (p := 1) (σ := .trivial o) (A := A)
    (E₀ := conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) o)
    hw.energy_eq_zero hT0 (ℓ := fun I ↦ c * M * (meeting S I).card) (m := μ)
    (fun I ↦ by positivity) (by simp [meeting]) (sub_pos.mpr hloss)
    (fun I hI ↦ (le_mul_of_one_le_right (sub_pos.mpr hloss).le
      (by exact_mod_cast hI.card_pos)).trans (hμ I)) (fun x _ ↦ by
      unfold μ
      linarith [hw.mul_card_le_energy x]) (fun f ↦ by
        rw [blockNorm_weigh_mul 1 o hM]
        exact h.blockNorm_conjExp_sub_le_meeting hτ hex heq f)
  exact ⟨_, _, (hd.isDressing (sub_pos.mpr hloss).le hμ).isDressedVacuum_of_charge
    h.charge_join hTq, hd.hasGapOfCharge h.charge_join hTq hγ⟩

/-- **The conjugated Hamiltonian is nearly diagonal**: for a neutral solution `T` of the cluster
equation, `e^{-T} H e^T` differs from `E₀ + ε` by at most `d c (1 + 2 τ) q^{k-1} |supp x|`. -/
theorem blockNorm_conjExp_sub_le (h : IsShiftPerturbation o ε S A q Δ c τ k d m)
    {T : Config X → ℂ} (hex : ∀ e, excitedSum o T e ≤ τ)
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) x)) (f : Config X → ℂ) :
    blockNorm 1 o (WithLp.ofLp (conjExp (creation (.trivial o) T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (conjExp (creation (.trivial o) T) (ofMatrix (∑ i, A i)) (ket o) o +
          energy ε x) * f x) ≤
      d * c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) *
        blockNorm 1 o (weigh o (fun I ↦ (I.card : ℝ)) f) := by
  have hc := h.nonneg
  have hτ := h.pos.le
  set M := (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)
  have hM : 0 ≤ M := by positivity
  refine (h.toIsShiftFamily.blockNorm_conjExp_sub_le_meeting hτ hex heq f).trans ?_
  calc _ ≤ c * M * (d * blockNorm 1 o (weigh o (fun I ↦ (I.card : ℝ)) f)) := by
        rw [← blockNorm_weigh_mul 1 o (Nat.cast_nonneg d)]
        refine mul_le_mul_of_nonneg_left (blockNorm_weigh_mono 1 o
          (fun I ↦ Nat.cast_nonneg _) (fun I ↦ ?_) f) (by positivity)
        exact_mod_cast h.isWeakCoupling.card_terms_meeting_le I
    _ = _ := by ring

/-- **The dressed vacuum of a product vacuum perturbed by shifts of closed configurations.** `H` has
a simple eigenvalue `E₀` with a neutral eigenvector of component one on the vacuum. Every
other eigenvalue has real part at least `Re E₀ + δ n`, with `δ = Δ - d c (1 + 2 τ) q^{k-1} > 0` and
`n` the least number of excited sites of the configurations, other than the vacuum, of the charge of
its eigenvector; for neutral eigenvectors `n = m`. The bounds are uniform in the number of sites, of
states of a site, and of terms. -/
theorem exists_isDressedVacuum (h : IsShiftPerturbation o ε S A q Δ c τ k d m) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - d * c * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1))) q E₀ ψ := by
  have hw := h.isWeakCoupling
  have hc := h.nonneg
  have hτ := h.pos.le
  obtain ⟨T, hTq, hT0, hT, heq⟩ := hw.exists_cluster_solution_of_ball (p := 1) (σ := .trivial o)
    (A := A) (neutralFunctions q)
    (fun T hT ↦ clusterStep_eq_zero_of_charge h.charge_join h.charge_eq hT)
    (r := m * τ) (by positivity) fun T hTq hT ↦ h.siteNorm_clusterStep_le hTq hT
  have hdress := hw.isDressing_of_sub_le (p := 1) hT0 (by positivity) h.loss_lt
    (h.blockNorm_conjExp_sub_le (h.excitedSum_le hTq hT) heq)
  exact ⟨_, _, hdress.isDressedVacuum_of_charge h.charge_join hTq⟩

end IsShiftPerturbation

end ProductVacuum

end LGT

end
