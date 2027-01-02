/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CopyExchange
import LGTLean.Net.PottsTrace
import Mathlib.Algebra.BigOperators.Fin

/-!
# The sum over histories is a power of a one-step operator

For histories of links with moves, renewals and marks (`LGT.EventHistory.History`), with weights
that are the same at each step and no weight for the values at the beginning
(`LGT.EventHistory.StepFactors`), let

`(S F)(g) = Σ_s w(s) F(g_s)`,

the sum over the events `s` of one step, `w(s)` the product of their factors, or zero if a mark is
at a constraint that does not hold, and `g_s` the values after the step
(`LGT.EventHistory.StepFactors.op`).

* `LGT.EventHistory.sum_weight_eq`: **the sum over all histories with `n` steps of
  `W(h) F₀(start of h) F₁(end of h)` is `Σ_g F₀(g) (S^n F₁)(g)`.**
* `LGT.EventHistory.tendsto_sum_weight`: **for steps of the length `δ → 0`, with the factors `δ`
  times a rate for each event, this converges to `Σ_g F₀(g) (e^{tM} F₁)(g)`**, where `M` is the sum
  of the operators of the single events with their rates (`LGT.EventHistory.Rates.matrix`).

For a gauge theory with moves, renewals and marks at the rates of the gauge transformations at the
vertices, of the electric terms and of the magnetic terms, `M` is a constant minus the Hamiltonian.
Nothing is assumed on the lattice.
-/

open Finset Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.EventHistory

variable {E V C G K : Type*} {n : ℕ}

variable (E V C G K) in
/-- **The events of one step.** -/
abbrev Step : Type _ := (V → Option K) × (E → Option G) × (C → Bool)

/-- The values after a step. -/
def Step.next (𝓛 : Lines E V G K) (s : Step E V C G K) (g : E → G) : E → G :=
  fun e ↦ (s.2.1 e).getD (𝓛.move e s.1 (g e))

/-- The marks of a step are at constraints that hold. -/
def Step.Valid (𝓛 : Lines E V G K) (sat : C → (E → G) → Prop) (s : Step E V C G K) (g : E → G) :
    Prop := ∀ c, s.2.2 c = true → sat c (s.next 𝓛 g)

/-- One more step at the end of a history. -/
def snoc (h : History E V C G K n) (s : Step E V C G K) : History E V C G K (n + 1) where
  start := h.start
  turn v := Fin.snoc (h.turn v) (s.1 v)
  new e := Fin.snoc (h.new e) (s.2.1 e)
  mark c := Fin.snoc (h.mark c) (s.2.2 c)

/-- **A history with `n + 1` steps** is one with `n` steps and a last step. -/
def snocEquiv : History E V C G K n × Step E V C G K ≃ History E V C G K (n + 1) where
  toFun p := snoc p.1 p.2
  invFun h := (⟨h.start, fun v T ↦ h.turn v T.castSucc, fun e T ↦ h.new e T.castSucc,
    fun c T ↦ h.mark c T.castSucc⟩, fun v ↦ h.turn v (Fin.last n), fun e ↦ h.new e (Fin.last n),
    fun c ↦ h.mark c (Fin.last n))
  left_inv p := by
    obtain ⟨⟨a, b, c, d⟩, x, y, z⟩ := p
    simp [snoc]
  right_inv h := by
    ext1 <;> funext x <;> try funext T
    · rfl
    all_goals
      refine Fin.lastCases ?_ (fun T ↦ ?_) T <;> simp [snoc]

variable (𝓛 : Lines E V G K)

/-- The last step does not change the values before it. -/
theorem val_snoc_of_le (h : History E V C G K n) (s : Step E V C G K) (e : E) :
    ∀ T ≤ n, val 𝓛 (snoc h s) e T = val 𝓛 h e T := fun T ↦ by
  induction T with
  | zero => exact fun _ ↦ rfl
  | succ T ih =>
    intro hT
    have h1 : T < n := hT
    have h2 := val_succ 𝓛 (snoc h s) e (⟨T, h1⟩ : Fin n).castSucc
    have h3 := val_succ 𝓛 h e ⟨T, h1⟩
    simp only [Fin.val_castSucc] at h2 h3
    rw [h2, h3, ih (by omega)]
    simp only [snoc, Fin.snoc_castSucc]

/-- The values after the last step. -/
theorem val_snoc_last (h : History E V C G K n) (s : Step E V C G K) :
    (fun e ↦ val 𝓛 (snoc h s) e (n + 1)) = s.next 𝓛 fun e ↦ val 𝓛 h e n := funext fun e ↦ by
  have h1 := val_succ 𝓛 (snoc h s) e (Fin.last n)
  rw [Fin.val_last, val_snoc_of_le 𝓛 h s e n le_rfl] at h1
  rw [h1]
  simp [snoc, Step.next]

/-- The validity of a history with one more step. -/
theorem valid_snoc {sat : C → (E → G) → Prop} (h : History E V C G K n) (s : Step E V C G K) :
    Valid 𝓛 sat (snoc h s) ↔ Valid 𝓛 sat h ∧ s.Valid 𝓛 sat fun e ↦ val 𝓛 h e n := by
  constructor
  · refine fun H ↦ ⟨fun c T hc ↦ ?_, fun c hc ↦ ?_⟩
    · have h1 := H c T.castSucc (by simpa [snoc] using hc)
      simpa only [Fin.val_castSucc, val_snoc_of_le 𝓛 h s _ (T + 1) T.isLt] using h1
    · have h1 := H c (Fin.last n) (by simpa [snoc] using hc)
      rwa [Fin.val_last, val_snoc_last] at h1
  · rintro ⟨H1, H2⟩ c T
    refine Fin.lastCases (fun hc ↦ ?_) (fun T hc ↦ ?_) T
    · rw [Fin.val_last, val_snoc_last]
      exact H2 c (by simpa [snoc] using hc)
    · simp only [Fin.val_castSucc, val_snoc_of_le 𝓛 h s _ (T + 1) T.isLt]
      exact H1 c T (by simpa [snoc] using hc)

variable [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [DecidableEq E]
  [DecidableEq V] [DecidableEq C]

variable (E V C G K) in
/-- **The factors of one step**, the same for all steps. -/
structure StepFactors where
  /-- The factor of a move, or of no move. -/
  turn : V → Option K → ℝ
  /-- The factor of a renewal, or of no renewal. -/
  new : E → Option G → ℝ
  /-- The factor of a mark, or of no mark. -/
  mark : C → Bool → ℝ

/-- The factors for `n` steps. The values at the beginning have the factor one. -/
def StepFactors.toFactors (w : StepFactors E V C G K) (n : ℕ) : Factors E V C G K n where
  start _ _ := 1
  turn v _ := w.turn v
  new e _ := w.new e
  mark c _ := w.mark c

/-- The product of the factors of one step. -/
def StepFactors.prod (w : StepFactors E V C G K) (s : Step E V C G K) : ℝ :=
  (∏ v, w.turn v (s.1 v)) * ((∏ e, w.new e (s.2.1 e)) * ∏ c, w.mark c (s.2.2 c))

open scoped Classical in
/-- **The operator of one step.** -/
def StepFactors.op (sat : C → (E → G) → Prop) (w : StepFactors E V C G K)
    (F : (E → G) → ℝ) (g : E → G) : ℝ :=
  ∑ s : Step E V C G K, if s.Valid 𝓛 sat g then w.prod s * F (s.next 𝓛 g) else 0

variable {𝓛} {sat : C → (E → G) → Prop} (w : StepFactors E V C G K)

/-- The weight of a history with one more step. -/
theorem prod_snoc (h : History E V C G K n) (s : Step E V C G K) :
    (w.toFactors (n + 1)).prod (snoc h s) = (w.toFactors n).prod h * w.prod s := by
  simp only [Factors.prod, StepFactors.prod, StepFactors.toFactors, snoc, Fin.prod_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, prod_mul_distrib]
  ring

/-- **The sum over histories** with given functions of the values at the beginning and at the end is
a power of the operator of one step. -/
theorem sum_weight_eq (F₀ : (E → G) → ℝ) : ∀ (n : ℕ) (F₁ : (E → G) → ℝ),
    ∑ h : History E V C G K n, weight 𝓛 sat (w.toFactors n) h *
      (F₀ h.start * F₁ fun e ↦ val 𝓛 h e n) = ∑ g, F₀ g * (w.op 𝓛 sat)^[n] F₁ g := fun n ↦ by
  classical
  induction n with
  | zero =>
    intro F₁
    set e : History E V C G K 0 ≃ (E → G) :=
      { toFun := fun h ↦ h.start
        invFun := fun g ↦ ⟨g, fun _ T ↦ T.elim0, fun _ T ↦ T.elim0, fun _ T ↦ T.elim0⟩
        left_inv := fun h ↦ by
          ext1 <;> funext x <;> try funext T
          · rfl
          all_goals exact T.elim0
        right_inv := fun g ↦ rfl } with he
    refine Fintype.sum_equiv e _ _ fun h ↦ ?_
    have h1 : Valid 𝓛 sat h := fun _ T ↦ T.elim0
    rw [weight, ite_eq_left h1]
    simp only [Factors.prod, StepFactors.toFactors, univ_eq_empty, prod_empty, prod_const_one,
      mul_one, one_mul, Function.iterate_zero, id_eq]
    rfl
  | succ n ih =>
    intro F₁
    rw [Function.iterate_succ_apply, ← ih, ← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ ↦ ?_
    change ∑ s, weight 𝓛 sat (w.toFactors (n + 1)) (snoc h s) *
      (F₀ h.start * F₁ fun e ↦ val 𝓛 (snoc h s) e (n + 1)) = _
    simp only [val_snoc_last, StepFactors.op, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [weight, valid_snoc, prod_snoc]
    by_cases h1 : Valid 𝓛 sat h <;> by_cases h2 : s.Valid 𝓛 sat fun e ↦ val 𝓛 h e n
    · simp only [h1, h2, and_self, ite_true]
      ring
    all_goals simp [h1, h2]

/-! ### Short steps -/

section Family

variable {I : Type*} [Fintype I] [DecidableEq I] {Y : Type*} [Fintype Y]
  (y₀ : Y) [DecidablePred fun y : Y ↦ y = y₀]

/-- **A product of factors, one of which is near one and the others small.** Let the factors
`a_i(δ, y)` be `1` for `y = y₀` and `0` for the other `y` at `δ = 0`, with derivatives `c_i(y)`.
Then the derivative of `Π_i a_i(δ, s_i)`, summed against a function of `s`, comes from the families
`s` in which one member is not `y₀`. -/
theorem sum_deriv_prod (c : I → Y → ℝ) (Φ : (I → Y) → ℝ) :
    ∑ s : I → Y, (∑ i, (∏ j ∈ univ.erase i, if s j = y₀ then (1 : ℝ) else 0) • c i (s i)) * Φ s =
      ∑ i, ∑ y, c i y * Φ (Function.update (fun _ ↦ y₀) i y) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have hinj : Function.Injective fun y ↦ Function.update (fun _ : I ↦ y₀) i y :=
    Function.update_injective (β := fun _ ↦ Y) _ i
  have h1 : ∀ s ∉ univ.map ⟨_, hinj⟩,
      ((∏ j ∈ univ.erase i, if s j = y₀ then (1 : ℝ) else 0) • c i (s i)) * Φ s = 0 :=
    fun s hs ↦ by
      have h2 : ∃ j ≠ i, s j ≠ y₀ := by
        by_contra! h3
        refine hs (mem_map.2 ⟨s i, mem_univ _, funext fun j ↦ ?_⟩)
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, h3 j hj]
      obtain ⟨j, hj, h3⟩ := h2
      rw [prod_eq_zero (mem_erase.2 ⟨hj, mem_univ j⟩) (ite_eq_right h3), zero_smul, zero_mul]
  rw [← sum_subset (subset_univ _) fun s _ hs ↦ h1 s hs, sum_map]
  refine sum_congr rfl fun y _ ↦ ?_
  have h2 : ∏ j ∈ univ.erase i,
      (if Function.update (fun _ : I ↦ y₀) i y j = y₀ then (1 : ℝ) else 0) = 1 :=
    prod_eq_one fun j hj ↦ by simp [Function.update_of_ne (mem_erase.1 hj).1]
  simp only [Function.Embedding.coeFn_mk, h2, Function.update_self, one_smul]

/-- At `δ = 0` only the family of all `y₀` is left. -/
theorem sum_base_prod (Φ : (I → Y) → ℝ) :
    ∑ s : I → Y, (∏ i, if s i = y₀ then (1 : ℝ) else 0) * Φ s = Φ fun _ ↦ y₀ := by
  rw [sum_eq_single (fun _ ↦ y₀)]
  · simp
  · intro s _ hs
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), zero_mul]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- The derivative of the product. -/
theorem hasDerivAt_family {a : I → ℝ → Y → ℝ} {c : I → Y → ℝ}
    (h0 : ∀ i y, a i 0 y = if y = y₀ then 1 else 0)
    (h1 : ∀ i y, HasDerivAt (fun δ ↦ a i δ y) (c i y) 0) (s : I → Y) :
    HasDerivAt (fun δ ↦ ∏ i, a i δ (s i))
      (∑ i, (∏ j ∈ univ.erase i, if s j = y₀ then (1 : ℝ) else 0) • c i (s i)) 0 := by
  have h2 := HasDerivAt.fun_finsetProd (u := univ) fun i _ ↦ h1 i (s i)
  simpa only [h0] using h2

end Family

/-- The derivative of a product of three families, summed against a function. -/
theorem sum_three {S₁ S₂ S₃ : Type*} [Fintype S₁] [Fintype S₂] [Fintype S₃] {t₀ t₁ : S₁ → ℝ}
    {n₀ n₁ : S₂ → ℝ} {m₀ m₁ : S₃ → ℝ} {a : S₁} {b : S₂} {c : S₃}
    (ht : ∀ Φ : S₁ → ℝ, ∑ s, t₀ s * Φ s = Φ a) (hn : ∀ Φ : S₂ → ℝ, ∑ s, n₀ s * Φ s = Φ b)
    (hm : ∀ Φ : S₃ → ℝ, ∑ s, m₀ s * Φ s = Φ c) (Ψ : S₁ × S₂ × S₃ → ℝ) :
    ∑ x, ∑ y, ∑ z, (t₁ x * (n₀ y * m₀ z) + t₀ x * (n₁ y * m₀ z + n₀ y * m₁ z)) * Ψ (x, y, z) =
      ∑ x, t₁ x * Ψ (x, b, c) + (∑ y, n₁ y * Ψ (a, y, c) + ∑ z, m₁ z * Ψ (a, b, z)) := by
  have h1 : ∀ x y z, (t₁ x * (n₀ y * m₀ z) + t₀ x * (n₁ y * m₀ z + n₀ y * m₁ z)) * Ψ (x, y, z) =
      t₁ x * (n₀ y * (m₀ z * Ψ (x, y, z))) + (t₀ x * (n₁ y * (m₀ z * Ψ (x, y, z))) +
        t₀ x * (n₀ y * (m₁ z * Ψ (x, y, z)))) := fun x y z ↦ by ring
  simp only [h1, sum_add_distrib, ← mul_sum, ht, hn, hm]

variable (E V C G K) in
/-- **The rates of the events.** -/
structure Rates where
  /-- The rate of a move at a vertex. -/
  turn : V → K → ℝ
  /-- The rate of a renewal of a link with a new value. -/
  new : E → G → ℝ
  /-- The rate of a mark at a constraint that holds. -/
  mark : C → ℝ

/-- The factors for a step of the length `δ`: the factor one for no event, and `δ` times the rate
for an event. -/
def Rates.factors (ρ : Rates E V C G K) (δ : ℝ) : StepFactors E V C G K where
  turn v o := o.elim 1 fun k ↦ δ * ρ.turn v k
  new e o := o.elim 1 fun y ↦ δ * ρ.new e y
  mark c b := bif b then δ * ρ.mark c else 1

variable [DecidableEq G]

open scoped Classical in
variable (𝓛 sat) in
/-- **The sum of the operators of the single events**, with their rates. -/
def Rates.op (ρ : Rates E V C G K) (F : (E → G) → ℝ) (g : E → G) : ℝ :=
  ∑ v, ∑ k, ρ.turn v k * F (fun e ↦ 𝓛.move e (Function.update (fun _ ↦ none) v (some k)) (g e)) +
    (∑ e, ∑ y, ρ.new e y * F (Function.update g e y) +
      ∑ c, ρ.mark c * if sat c g then F g else 0)

open scoped Classical in
variable (𝓛 sat) in
/-- The value of a function after the step `s`, or zero if the step is not valid. -/
def stepValue (F : (E → G) → ℝ) (g : E → G) (s : Step E V C G K) : ℝ :=
  if s.Valid 𝓛 sat g then F (s.next 𝓛 g) else 0

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [DecidableEq E] [DecidableEq V]
  [DecidableEq C] [DecidableEq G] in
/-- Without an event, or with a move only. -/
theorem stepValue_turn (F : (E → G) → ℝ) (g : E → G) (r : V → Option K) :
    stepValue 𝓛 sat F g (r, fun _ ↦ none, fun _ ↦ false) = F fun e ↦ 𝓛.move e r (g e) :=
  ite_eq_left fun _ h ↦ by simp at h

omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [DecidableEq V] [DecidableEq C]
  [DecidableEq G] in
/-- With one renewal. -/
theorem stepValue_new (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id) (F : (E → G) → ℝ) (g : E → G)
    (e : E) (y : G) : stepValue (C := C) 𝓛 sat F g
      (fun _ ↦ none, Function.update (fun _ ↦ none) e (some y), fun _ ↦ false) =
        F (Function.update g e y) := by
  refine (ite_eq_left fun _ h ↦ by simp at h).trans (congrArg F (funext fun e' ↦ ?_))
  by_cases h : e' = e
  · subst h; simp [Step.next]
  · simp [Step.next, Function.update_of_ne h, hid]

open scoped Classical in
omit [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [DecidableEq E] [DecidableEq V]
  [DecidableEq G] in
/-- With one mark. -/
theorem stepValue_mark (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id) (F : (E → G) → ℝ) (g : E → G)
    (c : C) : stepValue 𝓛 sat F g
      (fun _ ↦ none, fun _ ↦ none, Function.update (fun _ ↦ false) c true) =
        if sat c g then F g else 0 := by
  have h1 : Step.next 𝓛 ((fun _ ↦ none, fun _ ↦ none,
      Function.update (fun _ ↦ false) c true) : Step E V C G K) g = g := funext fun e ↦ by
    simp [Step.next, hid]
  have h2 : Step.Valid 𝓛 sat ((fun _ ↦ none, fun _ ↦ none,
      Function.update (fun _ ↦ false) c true) : Step E V C G K) g ↔ sat c g := by
    unfold Step.Valid
    rw [h1]
    refine ⟨fun h ↦ h c (by simp), fun h c' hc' ↦ ?_⟩
    by_cases h3 : c' = c
    · rwa [h3]
    · simp [Function.update_of_ne h3] at hc'
  simp only [stepValue, h1, h2]

/-- The operator of one step, with the three families of events apart. -/
theorem StepFactors.op_eq_sum (w : StepFactors E V C G K) (F : (E → G) → ℝ) (g : E → G) :
    w.op 𝓛 sat F g = ∑ s₁ : V → Option K, ∑ s₂ : E → Option G, ∑ s₃ : C → Bool,
      w.prod (s₁, s₂, s₃) * stepValue 𝓛 sat F g (s₁, s₂, s₃) := by
  simp only [StepFactors.op, Fintype.sum_prod_type, stepValue, mul_ite, mul_zero]

/-- The factors at the length zero. -/
theorem Rates.factors_zero (ρ : Rates E V C G K) :
    (∀ v o, (ρ.factors 0).turn v o = if o = none then 1 else 0) ∧
      (∀ e o, (ρ.factors 0).new e o = if o = none then 1 else 0) ∧
        ∀ c b, (ρ.factors 0).mark c b = if b = false then 1 else 0 :=
  ⟨fun v o ↦ by cases o <;> simp [Rates.factors], fun e o ↦ by cases o <;> simp [Rates.factors],
    fun c b ↦ by cases b <;> simp [Rates.factors]⟩

/-- The derivatives of the factors at the length zero. -/
theorem Rates.hasDerivAt_factors (ρ : Rates E V C G K) :
    (∀ v o, HasDerivAt (fun δ ↦ (ρ.factors δ).turn v o) (o.elim 0 (ρ.turn v)) 0) ∧
      (∀ e o, HasDerivAt (fun δ ↦ (ρ.factors δ).new e o) (o.elim 0 (ρ.new e)) 0) ∧
        ∀ c b, HasDerivAt (fun δ ↦ (ρ.factors δ).mark c b) (bif b then ρ.mark c else 0) 0 := by
  have hlin : ∀ x : ℝ, HasDerivAt (fun δ : ℝ ↦ δ * x) x 0 := fun x ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  refine ⟨fun v o ↦ ?_, fun e o ↦ ?_, fun c b ↦ ?_⟩
  · cases o
    exacts [hasDerivAt_const _ _, hlin _]
  · cases o
    exacts [hasDerivAt_const _ _, hlin _]
  · cases b
    exacts [hasDerivAt_const _ _, hlin _]

/-- At the length zero the operator of one step is the identity. -/
theorem Rates.op_factors_zero (ρ : Rates E V C G K) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (F : (E → G) → ℝ) (g : E → G) : (ρ.factors 0).op 𝓛 sat F g = F g := by
  obtain ⟨t0, n0, m0⟩ := ρ.factors_zero
  simp only [StepFactors.op_eq_sum, StepFactors.prod, t0, n0, m0, mul_assoc, ← mul_sum,
    sum_base_prod, stepValue_turn]
  exact congrArg F (funext fun e ↦ by rw [hid]; rfl)

/-- The sum of the operators of the single events, from the steps with one event. -/
theorem Rates.op_eq_sum (ρ : Rates E V C G K) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (F : (E → G) → ℝ) (g : E → G) : ρ.op 𝓛 sat F g =
      ∑ v, ∑ o : Option K, o.elim 0 (ρ.turn v) * stepValue 𝓛 sat F g
        (Function.update (fun _ ↦ none) v o, fun _ ↦ none, fun _ ↦ false) +
      (∑ e, ∑ o : Option G, o.elim 0 (ρ.new e) * stepValue 𝓛 sat F g
        (fun _ ↦ none, Function.update (fun _ ↦ none) e o, fun _ ↦ false) +
      ∑ c, ∑ b : Bool, (bif b then ρ.mark c else 0) * stepValue 𝓛 sat F g
        (fun _ ↦ none, fun _ ↦ none, Function.update (fun _ ↦ false) c b)) := by
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add,
    Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_zero, Rates.op, stepValue_turn,
    stepValue_new hid, stepValue_mark hid]

/-- **The derivative of the operator of one step** at the length zero is the sum of the operators of
the single events. -/
theorem Rates.hasDerivAt_op (ρ : Rates E V C G K) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (F : (E → G) → ℝ) (g : E → G) :
    HasDerivAt (fun δ ↦ (ρ.factors δ).op 𝓛 sat F g) (ρ.op 𝓛 sat F g) 0 := by
  obtain ⟨t0, n0, m0⟩ := ρ.factors_zero
  obtain ⟨t1, n1, m1⟩ := ρ.hasDerivAt_factors
  have hd := fun (s₁ : V → Option K) (s₂ : E → Option G) (s₃ : C → Bool) ↦
    (((hasDerivAt_family none t0 t1 s₁).mul ((hasDerivAt_family none n0 n1 s₂).mul
      (hasDerivAt_family false m0 m1 s₃))).mul_const (stepValue 𝓛 sat F g (s₁, s₂, s₃)))
  have hsum := HasDerivAt.fun_sum (u := univ) fun s₁ _ ↦ HasDerivAt.fun_sum (u := univ) fun s₂ _ ↦
    HasDerivAt.fun_sum (u := univ) fun s₃ _ ↦ hd s₁ s₂ s₃
  rw [funext fun δ ↦ StepFactors.op_eq_sum (ρ.factors δ) F g]
  refine hsum.congr_deriv ?_
  simp only [Pi.mul_apply, t0, n0, m0]
  rw [sum_three (sum_base_prod none) (sum_base_prod none) (sum_base_prod false)
    (stepValue 𝓛 sat F g), ρ.op_eq_sum hid,
    sum_deriv_prod none (fun v o ↦ o.elim 0 (ρ.turn v))
      fun x ↦ stepValue 𝓛 sat F g (x, fun _ ↦ none, fun _ ↦ false),
    sum_deriv_prod none (fun e o ↦ o.elim 0 (ρ.new e))
      fun y ↦ stepValue 𝓛 sat F g (fun _ ↦ none, y, fun _ ↦ false),
    sum_deriv_prod false (fun c b ↦ bif b then ρ.mark c else 0)
      fun z ↦ stepValue 𝓛 sat F g (fun _ ↦ none, fun _ ↦ none, z)]

/-! ### The limit of short steps -/

variable (𝓛 sat) in
/-- The matrix of the operator of one step. -/
def StepFactors.matrix (w : StepFactors E V C G K) : Matrix (E → G) (E → G) ℝ :=
  .of fun g g' ↦ w.op 𝓛 sat (Pi.single g' 1) g

variable (𝓛 sat) in
/-- **The matrix of the sum of the operators of the single events.** For a gauge theory it is a
constant minus the Hamiltonian. -/
def Rates.matrix (ρ : Rates E V C G K) : Matrix (E → G) (E → G) ℝ :=
  .of fun g g' ↦ ρ.op 𝓛 sat (Pi.single g' 1) g

theorem StepFactors.op_eq_mulVec (w : StepFactors E V C G K) (F : (E → G) → ℝ) :
    w.op 𝓛 sat F = w.matrix 𝓛 sat *ᵥ F := funext fun g ↦ by
  simp only [mulVec, dotProduct, StepFactors.matrix, of_apply, StepFactors.op, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h : s.Valid 𝓛 sat g
  · simp [h, Pi.single_apply]
  · simp [h]

theorem StepFactors.iterate_op (w : StepFactors E V C G K) (F : (E → G) → ℝ) (n : ℕ) :
    (w.op 𝓛 sat)^[n] F = w.matrix 𝓛 sat ^ n *ᵥ F := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, op_eq_mulVec, mulVec_mulVec, pow_succ']

theorem Rates.op_eq_mulVec (ρ : Rates E V C G K) (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id)
    (F : (E → G) → ℝ) : ρ.op 𝓛 sat F = ρ.matrix 𝓛 sat *ᵥ F := funext fun g ↦ by
  have h1 := ρ.hasDerivAt_op (sat := sat) hid F g
  have h2 : HasDerivAt (fun δ ↦ (ρ.factors δ).op 𝓛 sat F g)
      (∑ g', ρ.op 𝓛 sat (Pi.single g' 1) g * F g') 0 := by
    simp only [StepFactors.op_eq_mulVec]
    exact HasDerivAt.fun_sum fun g' _ ↦ (ρ.hasDerivAt_op hid (Pi.single g' 1) g).mul_const (F g')
  exact h1.unique h2

/-- **Powers of the matrix of a short step converge to the exponential.** -/
theorem Rates.tendsto_matrix_pow [Nonempty G] (ρ : Rates E V C G K)
    (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id) (θ : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (ρ.factors (((m : ℝ) + 1)⁻¹ * θ)).matrix 𝓛 sat ^ (k * (m + 1))) atTop
      (𝓝 (NormedSpace.exp ((k * θ) • ρ.matrix 𝓛 sat))) := by
  have h0 : (ρ.factors (0 * θ)).matrix 𝓛 sat = 1 := by
    ext g g'
    rw [zero_mul, StepFactors.matrix, of_apply, ρ.op_factors_zero hid, Matrix.one_apply,
      Pi.single_apply]
  have h1 : HasDerivAt (fun δ : ℝ ↦ (ρ.factors (δ * θ)).matrix 𝓛 sat) (θ • ρ.matrix 𝓛 sat) 0 := by
    refine hasDerivAt_pi.2 fun g ↦ hasDerivAt_pi.2 fun g' ↦ ?_
    have h2 := ρ.hasDerivAt_op (sat := sat) hid (Pi.single g' 1) g
    have h3 : HasDerivAt (fun δ : ℝ ↦ δ * θ) θ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const θ
    rw [← zero_mul θ] at h2
    exact (h2.scomp 0 h3)
  have h2 := PottsTrace.tendsto_pow_exp h0 h1 k
  rw [smul_smul] at h2
  exact h2

/-- **The sum over the histories converges to the exponential.** There are `k (m + 1)` steps of the
length `θ / (m + 1)`, so the time is `k θ`. -/
theorem tendsto_sum_weight [Nonempty G] (ρ : Rates E V C G K)
    (hid : ∀ e, 𝓛.move e (fun _ ↦ none) = id) (θ : ℝ) (k : ℕ) (F₀ F₁ : (E → G) → ℝ) :
    Tendsto (fun m : ℕ ↦ ∑ h : History E V C G K (k * (m + 1)),
      weight 𝓛 sat ((ρ.factors (((m : ℝ) + 1)⁻¹ * θ)).toFactors (k * (m + 1))) h *
        (F₀ h.start * F₁ fun e ↦ val 𝓛 h e (k * (m + 1)))) atTop
      (𝓝 (F₀ ⬝ᵥ (NormedSpace.exp ((k * θ) • ρ.matrix 𝓛 sat) *ᵥ F₁))) := by
  simp only [sum_weight_eq, StepFactors.iterate_op]
  have h2 := ρ.tendsto_matrix_pow (sat := sat) hid θ k
  have h3 : Continuous fun A : Matrix (E → G) (E → G) ℝ ↦ F₀ ⬝ᵥ (A *ᵥ F₁) := by fun_prop
  exact (h3.tendsto _).comp h2

end LGT.EventHistory

end
