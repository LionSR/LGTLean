/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChainCharge

/-!
# The paths of spins are a basis of the multiplets

The states `LGT.SpinHalfChain.state` of the paths without a negative spin do not vanish
(`LGT.SpinHalfChain.state_ne_zero`), and every vector of the first `n` vertices and of the bosons
without total charge and with the degree `d` is a combination of the states of the paths that end at
the spin `d / 2` (`LGT.SpinHalfChain.mem_span_state`).

The proof removes one vertex after the other. The operators that remove a vertex are the operators
that add it, for particles and holes exchanged (`LGT.SpinHalfChain.Relations.swap`).

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace SpinHalfChain

noncomputable section

/-- The relations of the annihilation operators among themselves. -/
structure Holes {𝒜 : Type*} [Ring 𝒜] {V : Type*} (P Q : V → 𝒜) : Prop where
  P_P : ∀ u v, P u * P v = -(P v * P u)
  Q_Q : ∀ u v, Q u * Q v = -(Q v * Q u)
  Q_P : ∀ u v, Q u * P v = -(P v * Q u)
  P_sq : ∀ v, P v * P v = 0
  Q_sq : ∀ v, Q v * Q v = 0

namespace Relations

variable {𝒜 : Type*} [Ring 𝒜] {V : Type*} {x y dx dy : 𝒜} {p q P Q : V → 𝒜}
  (h : Relations x y dx dy p q P Q) (h' : Holes P Q)
include h h'

/-- **Particles and holes are exchanged.** The new creation operators are `Q` and `-P`. -/
theorem swap : Relations x y dx dy Q (-P) q (-p) where
  x_y := h.x_y
  dx_dy := h.dx_dy
  dx_x := h.dx_x
  dy_y := h.dy_y
  dx_y := h.dx_y
  dy_x := h.dy_x
  p_sq := h'.Q_sq
  q_sq v := by simp [h'.P_sq]
  p_p := h'.Q_Q
  q_q u v := by simp [h'.P_P u v]
  q_p u v := by simp [h'.Q_P v u]
  P_p v := by simp [h.Q_q]
  Q_q v := by simp [h.P_p]
  P_p_ne u v huv := by rw [h.Q_q_ne v u huv.symm, neg_neg]
  Q_q_ne u v huv := by simp [h.P_p_ne v u huv.symm]
  P_q u v := by simp [h.P_q v u]
  Q_p u v := by simp [h.Q_p v u]
  boson v b hb f hf := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Pi.neg_apply] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact h.Q_b hb v
    · rw [neg_mul, mul_neg, h.P_b hb]
    · exact h.q_b hb v
    · rw [neg_mul, mul_neg, h.p_b hb]

omit h h' in
theorem raise_swap (h : Relations x y dx dy p q P Q) (v : V) : raise Q (-p) v = raise p Q v := by
  simp [raise, h.Q_p]

omit h h' in
theorem lower_swap (h : Relations x y dx dy p q P Q) (v : V) : lower (-P) q v = lower q P v := by
  simp [lower, h.P_q]

omit h h' in
theorem weight_swap (h : Relations x y dx dy p q P Q) (v : V) :
    weight Q (-P) q (-p) v = weight p q P Q v := by
  simp only [weight, h.Q_q, Pi.neg_apply, neg_mul_neg, h.P_p]
  abel

end Relations

variable {V M : Type*} [AddCommGroup M] [Module ℂ M] {x y dx dy : Module.End ℂ M}
  {p q P Q : V → Module.End ℂ M} {e : ℕ → V} {Ω : M}

/-- The projection to the states without fermions at the vertex `v`. -/
def emptyAt (p q P Q : V → Module.End ℂ M) (v : V) : Module.End ℂ M :=
  (1 - p v * P v) * (1 - q v * Q v)

/-- The operator that removes a vertex with one fermion that raised the spin. -/
def removeUp (dx dy : Module.End ℂ M) (P Q : V → Module.End ℂ M) (v : V) : Module.End ℂ M :=
  dx * P v + dy * Q v

/-- The operator that removes a vertex with one fermion that lowered the spin. -/
def removeDown (x y : Module.End ℂ M) (P Q : V → Module.End ℂ M) (v : V) : Module.End ℂ M :=
  y * P v - x * Q v

/-- The operator that removes a vertex with two fermions. -/
def removePair (P Q : V → Module.End ℂ M) (v : V) : Module.End ℂ M := Q v * P v

section

variable (h : Relations x y dx dy p q P Q)
include h

omit h in
theorem removeUp_eq (v : V) : removeUp dx dy P Q v = down dx dy Q (-P) v := by
  simp only [removeUp, down, Pi.neg_apply, mul_neg]
  abel

omit h in
theorem removeDown_eq (v : V) : removeDown x y P Q v = -up x y Q (-P) v := by
  simp only [removeDown, up, Pi.neg_apply, mul_neg]
  abel

theorem emptyAt_eq (h' : Holes P Q) (v : V) :
    emptyAt p q P Q v = removePair P Q v * pair p q v := by
  have e1 : Q v * P v * (p v * q v) = Q v * q v - Q v * (p v * P v) * q v := by
    calc _ = Q v * (P v * p v) * q v := by noncomm_ring
      _ = _ := by rw [h.P_p]; noncomm_ring
  have e2 : Q v * (p v * P v) * q v = p v * (Q v * q v) * P v := by
    calc _ = Q v * p v * (P v * q v) := by noncomm_ring
      _ = _ := by rw [h.Q_p, h.P_q]; noncomm_ring
  have e3 : p v * (q v * Q v) * P v = p v * P v * (q v * Q v) := by
    calc _ = p v * q v * (Q v * P v) := by noncomm_ring
      _ = -(p v * (q v * P v) * Q v) := by rw [h'.Q_P]; noncomm_ring
      _ = p v * (P v * q v) * Q v := by rw [h.P_q]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [removePair, pair, e1, e2, h.Q_q, mul_sub, sub_mul, e3, emptyAt]
  noncomm_ring

theorem annihilator_emptyAt (h' : Holes P Q) (v : V) :
    P v * emptyAt p q P Q v = 0 ∧ Q v * emptyAt p q P Q v = 0 := by
  rw [emptyAt_eq h h', removePair]
  constructor
  · rw [← mul_assoc, ← mul_assoc, ← neg_neg (P v * Q v), ← h'.Q_P, neg_mul, mul_assoc (Q v),
      h'.P_sq, mul_zero, neg_zero, zero_mul]
  · rw [← mul_assoc, ← mul_assoc, h'.Q_sq, zero_mul, zero_mul]

/-- Every state is the sum of the states that one obtains by removing the vertex and adding it
again. -/
theorem decomposition (h' : Holes P Q) (v : V) :
    emptyAt p q P Q v * (degree x y dx dy + 1) +
      up x y p q v * (emptyAt p q P Q v * removeUp dx dy P Q v) +
      down dx dy p q v * (emptyAt p q P Q v * removeDown x y P Q v) +
      pair p q v * (emptyAt p q P Q v * removePair P Q v) * (degree x y dx dy + 1) =
    degree x y dx dy + 1 := by
  set a := p v * P v with ha
  set b := q v * Q v with hb
  have hab : b * a = a * b := by
    calc _ = q v * (Q v * p v) * P v := by rw [ha, hb]; noncomm_ring
      _ = p v * (q v * Q v) * P v := by rw [h.Q_p, mul_neg, ← mul_assoc, h.q_p]; noncomm_ring
      _ = p v * q v * (Q v * P v) := by noncomm_ring
      _ = -(p v * (q v * P v) * Q v) := by rw [h'.Q_P]; noncomm_ring
      _ = p v * (P v * q v) * Q v := by rw [h.P_q]; noncomm_ring
      _ = _ := by rw [ha, hb]; noncomm_ring
  have hpa : p v * a = 0 := by rw [ha, ← mul_assoc, h.p_sq, zero_mul]
  have hqb : q v * b = 0 := by rw [hb, ← mul_assoc, h.q_sq, zero_mul]
  have haP : a * P v = 0 := by rw [ha, mul_assoc, h'.P_sq, mul_zero]
  have hbQ : b * Q v = 0 := by rw [hb, mul_assoc, h'.Q_sq, mul_zero]
  have hbp : p v * b = b * p v := (h.occ_q_mul_p v).symm
  have haq : q v * a = a * q v := (h.occ_p_mul_q v).symm
  have hE : emptyAt p q P Q v = 1 - a - b + a * b := by rw [emptyAt, ← ha, ← hb]; noncomm_ring
  have hpE : p v * emptyAt p q P Q v = p v - b * p v := by
    rw [hE, ← hbp]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hpa, zero_mul, sub_zero, add_zero]
  have hqE : q v * emptyAt p q P Q v = q v - a * q v := by
    rw [hE, ← hab, ← haq]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hqb, zero_mul, sub_zero, add_zero]
  have eA : p v * emptyAt p q P Q v * P v = a - b * a := by rw [hpE, sub_mul, mul_assoc]
  have eD : q v * emptyAt p q P Q v * Q v = b - a * b := by rw [hqE, sub_mul, mul_assoc]
  have eB : p v * emptyAt p q P Q v * Q v = p v * Q v := by
    rw [hpE, ← hbp, sub_mul, mul_assoc _ b, hbQ, mul_zero, sub_zero]
  have eC : q v * emptyAt p q P Q v * P v = q v * P v := by
    rw [hqE, ← haq, sub_mul, mul_assoc _ a, haP, mul_zero, sub_zero]
  have eF : pair p q v * (emptyAt p q P Q v * removePair P Q v) = a * b := by
    calc _ = p v * (q v * emptyAt p q P Q v * Q v) * P v := by rw [pair, removePair]; noncomm_ring
      _ = p v * b * P v - p v * a * b * P v := by rw [eD]; noncomm_ring
      _ = b * a := by rw [hpa, zero_mul, zero_mul, sub_zero, hbp, mul_assoc]
      _ = _ := hab
  have hbos : ∀ c ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), ∀ f ∈ ({p v, q v} : Set _),
      f * emptyAt p q P Q v * c = c * (f * emptyAt p q P Q v) := fun c hc f hf ↦ by
    have h1 : a * c = c * a := Relations.mul_b (h.p_b hc v) (h.P_b hc v)
    have h2 : b * c = c * b := Relations.mul_b (h.q_b hc v) (h.Q_b hc v)
    have h3 : f * c = c * f := h.boson v c hc f (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
      tauto)
    refine Relations.mul_b h3 ?_
    rw [hE, add_mul, sub_mul, sub_mul, h1, h2, Relations.mul_b h1 h2]
    noncomm_ring
  have key : ∀ c ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), ∀ f ∈ ({p v, q v} : Set _),
      ∀ c' g, c' * f * (emptyAt p q P Q v * (c * g)) =
        c' * c * (f * emptyAt p q P Q v * g) := fun c hc f hf c' g ↦ by
    calc _ = c' * (f * emptyAt p q P Q v * c) * g := by noncomm_ring
      _ = _ := by rw [hbos c hc f hf]; noncomm_ring
  have eU : up x y p q v * (emptyAt p q P Q v * removeUp dx dy P Q v) =
      x * dx * (a - b * a) + x * dy * (p v * Q v) + (y * dx * (q v * P v) +
        y * dy * (b - a * b)) := by
    rw [up, removeUp, mul_add, mul_add, add_mul, add_mul, key dx (by simp) _ (by simp),
      key dy (by simp) _ (by simp), key dx (by simp) _ (by simp), key dy (by simp) _ (by simp),
      eA, eB, eC, eD]
    abel
  have eV : down dx dy p q v * (emptyAt p q P Q v * removeDown x y P Q v) =
      dy * y * (a - b * a) - dy * x * (p v * Q v) - (dx * y * (q v * P v) -
        dx * x * (b - a * b)) := by
    rw [down, removeDown, mul_sub, mul_sub, sub_mul, sub_mul, key y (by simp) _ (by simp),
      key x (by simp) _ (by simp), key y (by simp) _ (by simp), key x (by simp) _ (by simp),
      eA, eB, eC, eD]
    abel
  have ha' : a * degree x y dx dy = degree x y dx dy * a :=
    Relations.f_mul_degree fun c hc ↦ Relations.mul_b (h.p_b hc v) (h.P_b hc v)
  have hb' : b * degree x y dx dy = degree x y dx dy * b :=
    Relations.f_mul_degree fun c hc ↦ Relations.mul_b (h.q_b hc v) (h.Q_b hc v)
  have hab' : a * b * degree x y dx dy = degree x y dx dy * (a * b) := Relations.mul_b ha' hb'
  have e1 : emptyAt p q P Q v * (degree x y dx dy + 1) =
      (degree x y dx dy + 1) * (1 - a - b + a * b) := by
    rw [hE, mul_add, add_mul, sub_mul, sub_mul, ha', hb', hab']
    noncomm_ring
  have e2 : a * b * (degree x y dx dy + 1) = (degree x y dx dy + 1) * (a * b) := by
    rw [mul_add, hab']
    noncomm_ring
  rw [e1, eF, e2, eU, eV, h.dx_x, h.dy_y, h.dx_y, h.dy_x, hab, degree]
  noncomm_ring

omit h in
/-- An operator that anticommutes with the fermion operators of a vertex and commutes with the
bosons annihilates the states with this vertex added to a state that it annihilates. -/
theorem annihilate {f : Module.End ℂ M} {v : V} {ψ : M} (h0 : f ψ = 0)
    (hp : f * p v = -(p v * f)) (hq : f * q v = -(q v * f))
    (hb : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), f * b = b * f) :
    f (up x y p q v ψ) = 0 ∧ f (down dx dy p q v ψ) = 0 ∧ f (pair p q v ψ) = 0 := by
  have hp' := fun φ ↦ LinearMap.congr_fun hp φ
  have hq' := fun φ ↦ LinearMap.congr_fun hq φ
  have hx := fun φ ↦ LinearMap.congr_fun (hb x (by simp)) φ
  have hy := fun φ ↦ LinearMap.congr_fun (hb y (by simp)) φ
  have hdx := fun φ ↦ LinearMap.congr_fun (hb dx (by simp)) φ
  have hdy := fun φ ↦ LinearMap.congr_fun (hb dy (by simp)) φ
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at hp' hq' hx hy hdx hdy
  refine ⟨?_, ?_, ?_⟩ <;> simp [up, down, pair, h0, hp', hq', hx, hy, hdx, hdy]

/-- **The states of the paths without a negative spin do not vanish.** -/
theorem state_ne_zero (h' : Holes P Q) (hΩ : IsVacuum x y dx dy Ω P Q) (h0 : Ω ≠ 0) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) (s : ℕ → Site) {n : ℕ} (hn : n ≤ N)
    (hs : ∀ k ≤ n, 0 ≤ spin s k) : state x y dx dy p q e Ω s n ≠ 0 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h1 := ih (by omega) fun k hk ↦ hs k (by omega)
    have h2 := annihilator_state h hΩ he s (le_refl n) hn
    have h3 := degree_state h hΩ (e := e) s n
    have h4 := hs (n + 1) le_rfl
    have h5 := hs n (by omega)
    rw [spin_succ] at h4
    rw [state]
    generalize state x y dx dy p q e Ω s n = ψ at h1 h2 h3 ⊢
    have hz : ∀ d : ℤ, (-1 : ℂ) ^ d ≠ 0 := fun d ↦ zpow_ne_zero _ (by simp)
    have hPp := LinearMap.congr_fun (h.P_p (e n))
    have hQq := LinearMap.congr_fun (h.Q_q (e n))
    have hPq := LinearMap.congr_fun (h.P_q (e n) (e n))
    have hQp := LinearMap.congr_fun (h.Q_p (e n) (e n))
    have hP : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), ∀ φ, P (e n) (b φ) = b (P (e n) φ) :=
      fun b hb ↦ LinearMap.congr_fun (h.P_b hb (e n))
    have hQ : ∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), ∀ φ, Q (e n) (b φ) = b (Q (e n) φ) :=
      fun b hb ↦ LinearMap.congr_fun (h.Q_b hb (e n))
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.sub_apply, one_apply_eq_self]
      at hPp hQq hPq hQp
    simp only [degree, LinearMap.add_apply, mul_apply_eq_comp] at h3
    cases h6 : s n <;> simp only [h6, Site.step] at h4
    · exact h1
    · intro h7
      have h8 : removeUp dx dy P Q (e n) (up x y p q (e n) ψ) = ((spin s n : ℂ) + 2) • ψ := by
        have e1 := LinearMap.congr_fun h.dx_x ψ
        have e2 := LinearMap.congr_fun h.dy_y ψ
        simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self] at e1 e2
        simp only [removeUp, up, LinearMap.add_apply, mul_apply_eq_comp, map_add, hP x (by simp),
          hP y (by simp), hQ x (by simp), hQ y (by simp), hPp, hQq, hPq, hQp, h2.1, h2.2, map_zero,
          sub_zero, neg_zero, add_zero, zero_add, e1, e2]
        rw [add_smul, ← h3]
        module
      rw [add] at h7
      rw [h7, map_zero, eq_comm, smul_eq_zero, or_iff_left h1] at h8
      exact absurd h8 (by exact_mod_cast (by omega : spin s n + 2 ≠ 0))
    · intro h7
      have h8 : removeDown x y P Q (e n) (down dx dy p q (e n) ψ) = (spin s n : ℂ) • ψ := by
        simp only [removeDown, down, LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
          hP dx (by simp), hP dy (by simp), hQ dx (by simp), hQ dy (by simp), hPp, hQq, hPq, hQp,
          h2.1, h2.2, map_zero, sub_zero, neg_zero, zero_sub, sub_neg_eq_add]
        rw [← h3]
        abel
      rw [add, LinearMap.smul_apply, smul_eq_zero, or_iff_right (hz _)] at h7
      rw [h7, map_zero, eq_comm, smul_eq_zero, or_iff_left h1] at h8
      exact absurd h8 (by exact_mod_cast (by omega : spin s n ≠ 0))
    · intro h7
      rw [add, LinearMap.smul_apply, smul_eq_zero, or_iff_right (hz _)] at h7
      have h8 := LinearMap.congr_fun (emptyAt_eq h h' (e n)) ψ
      rw [mul_apply_eq_comp, h7, map_zero] at h8
      simp only [emptyAt, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, h2.1, h2.2,
        map_zero, sub_zero] at h8
      exact h1 h8

end

/-! ### Completeness -/

/-- The bosons and fermions have only one state without charge and without fermions, and there are
no states of a negative degree. -/
structure IsComplete (x y dx dy : Module.End ℂ M) (Ω : M) (P Q : V → Module.End ℂ M) : Prop where
  unique : ∀ ψ, (∀ v, P v ψ = 0 ∧ Q v ψ = 0) → y (dx ψ) = 0 → x (dy ψ) = 0 →
    ψ ∈ Submodule.span ℂ {Ω}
  nonneg : ∀ (ψ : M) (d : ℤ), degree x y dx dy ψ = (d : ℂ) • ψ → d < 0 → ψ = 0

/-- The combinations of the states of the paths of `n` vertices that end at twice the spin `d`. -/
def pathSpan (x y dx dy : Module.End ℂ M) (p q : V → Module.End ℂ M) (e : ℕ → V) (Ω : M) (n : ℕ)
    (d : ℤ) : Submodule ℂ M :=
  Submodule.span ℂ ((fun s ↦ state x y dx dy p q e Ω s n) '' {s | spin s n = d})

theorem add_mem_pathSpan {n : ℕ} {d : ℤ} {φ : M} (hφ : φ ∈ pathSpan x y dx dy p q e Ω n d)
    (a : Site) :
    add x y dx dy p q d (e n) a φ ∈ pathSpan x y dx dy p q e Ω (n + 1) (d + a.step) := by
  have h1 : (pathSpan x y dx dy p q e Ω n d).map (add x y dx dy p q d (e n) a) ≤
      pathSpan x y dx dy p q e Ω (n + 1) (d + a.step) := by
    rw [pathSpan, Submodule.map_span_le]
    rintro _ ⟨s, hs, rfl⟩
    refine Submodule.subset_span ⟨fun k ↦ if k = n then a else s k, ?_, ?_⟩
    · have h2 : spin (fun k ↦ if k = n then a else s k) n = spin s n :=
        spin_congr fun v hv ↦ ite_eq_right hv.ne
      simp only [Set.mem_ofPred_eq] at hs ⊢
      rw [spin_succ, h2, ite_eq_left rfl, hs]
    · have h2 : spin (fun k ↦ if k = n then a else s k) n = spin s n :=
        spin_congr fun v hv ↦ ite_eq_right hv.ne
      have h3 : state x y dx dy p q e Ω (fun k ↦ if k = n then a else s k) n =
          state x y dx dy p q e Ω s n := state_congr fun v hv ↦ ite_eq_right hv.ne
      simp only [state, h2, h3, ite_true]
      rw [show spin s n = d from hs]
  exact h1 ⟨φ, hφ, rfl⟩

/-- The degree after a vertex is added. -/
theorem degree_add (h : Relations x y dx dy p q P Q) {d : ℤ} {ψ : M}
    (hd : degree x y dx dy ψ = (d : ℂ) • ψ) (d' : ℤ) (v : V) (a : Site) :
    degree x y dx dy (add x y dx dy p q d' v a ψ) =
      ((d + a.step : ℤ) : ℂ) • add x y dx dy p q d' v a ψ := by
  have h1 := LinearMap.congr_fun (h.degree_mul_up v) ψ
  have h2 := LinearMap.congr_fun (h.degree_mul_down v) ψ
  have h3 := LinearMap.congr_fun (h.pair_mul_degree v) ψ
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hd, map_add, map_smul]
    at h1 h2 h3
  cases a <;> simp only [add, Site.step, LinearMap.smul_apply, map_smul, one_apply_eq_self, h1,
    eq_sub_of_add_eq h2, ← h3, hd] <;> push_cast <;> module

theorem isVacuum_zero (hΩ : IsVacuum x y dx dy Ω P Q) (P' Q' : V → Module.End ℂ M) :
    IsVacuum x y dx dy (0 : M) P' Q' :=
  ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _, map_zero _, hΩ.deriv_eq⟩

/-- A vertex is removed from a state without total charge. -/
theorem partialSum_remove (h : Relations x y dx dy p q P Q) (h' : Holes P Q)
    {r : V → Module.End ℂ M} {β : Module.End ℂ M}
    (hr : IsSymmetry x y dx dy p q P Q Ω r β) (hr' : IsSymmetry x y dx dy Q (-P) q (-p) 0 r β)
    {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) {n : ℕ} (hn : n < N) {ψ : M}
    (hψ : partialSum e r (n + 1) ψ = -β ψ) (a : Site) :
    partialSum e r n (emptyAt p q P Q (e n) (add x y dx dy Q (-P) 0 (e n) a ψ)) =
      -β (emptyAt p q P Q (e n) (add x y dx dy Q (-P) 0 (e n) a ψ)) := by
  have key : ∀ T : Module.End ℂ M, partialSum e r n * T = T * partialSum e r n →
      (r (e n) + β) * T = T * (r (e n) + β) → ∀ φ, partialSum e r (n + 1) φ = -β φ →
      partialSum e r (n + 1) (T φ) = -β (T φ) := fun T h1 h2 φ hφ ↦ by
    have h1 := LinearMap.congr_fun h1 φ
    have h2 := LinearMap.congr_fun h2 φ
    rw [partialSum, Finset.sum_range_succ, ← partialSum] at hφ ⊢
    simp only [mul_apply_eq_comp, LinearMap.add_apply, map_add] at h1 h2 hφ ⊢
    rw [h1, eq_neg_iff_add_eq_zero, add_assoc, h2, ← map_add, ← map_add]
    rw [eq_neg_iff_add_eq_zero, add_assoc] at hφ
    rw [hφ, map_zero]
  have hc := key _ (hr'.partialSum_mul_add he le_rfl hn 0 a) (hr'.self (e n) 0 a) ψ hψ
  have hc := key _ (hr.partialSum_mul_add he le_rfl hn 0 .full) (hr.self (e n) 0 .full) _ hc
  have hc := key _ (hr'.partialSum_mul_add he le_rfl hn 0 .full) (hr'.self (e n) 0 .full) _ hc
  have hE : ∀ φ, emptyAt p q P Q (e n) φ =
      -add x y dx dy Q (-P) 0 (e n) .full (add x y dx dy p q 0 (e n) .full φ) := fun φ ↦ by
    rw [emptyAt_eq h h']
    simp [add, removePair, pair]
  have h1 : ∀ φ, r (e n) (emptyAt p q P Q (e n) φ) = 0 := fun φ ↦
    hr.zero _ _ (LinearMap.congr_fun (annihilator_emptyAt h h' (e n)).1 φ)
      (LinearMap.congr_fun (annihilator_emptyAt h h' (e n)).2 φ)
  have h2 := h1 (add x y dx dy Q (-P) 0 (e n) a ψ)
  rw [partialSum, Finset.sum_range_succ, ← partialSum, LinearMap.add_apply] at hc
  rw [hE] at h2 ⊢
  rw [map_neg, neg_eq_zero] at h2
  rw [h2, add_zero] at hc
  rw [map_neg, map_neg, hc]

/-- **The states of the paths are complete.** -/
theorem mem_pathSpan (h : Relations x y dx dy p q P Q) (h' : Holes P Q)
    (hΩ : IsVacuum x y dx dy Ω P Q) (hc : IsComplete x y dx dy Ω P Q) {N : ℕ}
    (he : Set.InjOn e (Set.Iio N)) {n : ℕ} (hn : n ≤ N) {d : ℤ} {ψ : M}
    (h0 : ∀ v, (∀ k < n, v ≠ e k) → P v ψ = 0 ∧ Q v ψ = 0)
    (hR : partialSum e (raise p Q) n ψ = y (dx ψ)) (hL : partialSum e (lower q P) n ψ = x (dy ψ))
    (hW : partialSum e (weight p q P Q) n ψ = x (dx ψ) - y (dy ψ))
    (hd : degree x y dx dy ψ = (d : ℂ) • ψ) : ψ ∈ pathSpan x y dx dy p q e Ω n d := by
  induction n generalizing ψ d with
  | zero =>
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (hc.unique ψ (fun v ↦ h0 v (by simp)) (by simpa [partialSum] using hR.symm)
        (by simpa [partialSum] using hL.symm))
    rcases eq_or_ne (c • Ω) 0 with h1 | h1
    · rw [h1]
      exact zero_mem _
    rw [map_smul, hΩ.degree_eq, smul_zero, eq_comm, smul_eq_zero, or_iff_left h1] at hd
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ .empty, by
      simpa [spin] using (Int.cast_eq_zero.1 hd).symm, rfl⟩)
  | succ n ih =>
    rcases lt_or_ge d 0 with hd0 | hd0
    · rw [hc.nonneg ψ d hd hd0]
      exact zero_mem _
    have hsw := h.swap h'
    have r1 : raise Q (-p) = raise p Q := funext h.raise_swap
    have r2 : lower (-P) q = lower q P := funext h.lower_swap
    have r3 : weight Q (-P) q (-p) = weight p q P Q := funext h.weight_swap
    have claim : ∀ a, emptyAt p q P Q (e n) (add x y dx dy Q (-P) 0 (e n) a ψ) ∈
        pathSpan x y dx dy p q e Ω n (d + a.step) := fun a ↦ by
      refine ih (by omega) (fun w hw ↦ ?_) ?_ ?_ ?_ ?_
      · rcases eq_or_ne w (e n) with rfl | hwn
        · exact ⟨LinearMap.congr_fun (annihilator_emptyAt h h' (e n)).1 _,
            LinearMap.congr_fun (annihilator_emptyAt h h' (e n)).2 _⟩
        have h1 := h0 w fun k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
          exacts [hw k h2, hwn]
        have key : ∀ f : Module.End ℂ M, f ψ = 0 → f * p (e n) = -(p (e n) * f) →
            f * q (e n) = -(q (e n) * f) → f * Q (e n) = -(Q (e n) * f) →
            f * (-P) (e n) = -((-P) (e n) * f) →
            (∀ b ∈ ({x, y, dx, dy} : Set (Module.End ℂ M)), f * b = b * f) →
            f (emptyAt p q P Q (e n) (add x y dx dy Q (-P) 0 (e n) a ψ)) = 0 :=
          fun f h1 h2 h3 h4 h5 h6 ↦ by
            have h7 := annihilate h1 h4 h5 h6
            have h8 : f (add x y dx dy Q (-P) 0 (e n) a ψ) = 0 := by
              cases a <;> simp [add, h1, h7]
            have h9 := (annihilate (annihilate h8 h2 h3 h6).2.2 h4 h5 h6).2.2
            rw [emptyAt_eq h h', mul_apply_eq_comp]
            simpa [pair, removePair] using h9
        exact ⟨key _ h1.1 (h.P_p_ne _ _ hwn) (h.P_q _ _) (by rw [h'.Q_P, neg_neg])
            (by simp [h'.P_P w (e n)]) fun b hb ↦ h.P_b hb w,
          key _ h1.2 (h.Q_p _ _) (h.Q_q_ne _ _ hwn) (h'.Q_Q _ _)
            (by simp [h'.Q_P w (e n)]) fun b hb ↦ h.Q_b hb w⟩
      · have h1 := partialSum_remove h h' (isSymmetry_raise h hΩ)
          (r1 ▸ isSymmetry_raise hsw (isVacuum_zero hΩ _ _)) he hn (ψ := ψ) (by simpa using hR) a
        simpa using h1
      · have h1 := partialSum_remove h h' (isSymmetry_lower h hΩ)
          (r2 ▸ isSymmetry_lower hsw (isVacuum_zero hΩ _ _)) he hn (ψ := ψ) (by simpa using hL) a
        simpa using h1
      · have h1 := partialSum_remove h h' (isSymmetry_weight h hΩ)
          (r3 ▸ isSymmetry_weight hsw (isVacuum_zero hΩ _ _)) he hn (ψ := ψ) (by simpa using hW) a
        simpa using h1
      · have h1 := degree_add h (degree_add hsw hd 0 (e n) a) 0 (e n) .full
        have h2 := degree_add hsw h1 0 (e n) .full
        rw [emptyAt_eq h h', mul_apply_eq_comp]
        simpa [add, pair, removePair, Site.step] using h2
    have h1 := LinearMap.congr_fun (decomposition h h' (e n)) ψ
    have e0 : (d : ℂ) • ψ + ψ = ((d : ℂ) + 1) • ψ := by module
    simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, hd, e0,
      map_smul] at h1
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
    rw [← Submodule.smul_mem_iff _ hd1, ← h1]
    have c0 := add_mem_pathSpan (claim .empty) .empty
    have c1 := add_mem_pathSpan (claim .down) .up
    have c2 := add_mem_pathSpan (claim .up) .down
    have c3 := add_mem_pathSpan (claim .full) .full
    have hz : ∀ k : ℤ, (-1 : ℂ) ^ k ≠ 0 := fun k ↦ zpow_ne_zero _ (by simp)
    simp only [add, Site.step, add_zero, one_apply_eq_self, neg_add_cancel_right,
      add_neg_cancel_right, LinearMap.smul_apply, map_smul, Submodule.smul_mem_iff _ (hz _)]
      at c0 c1 c2 c3
    have e1 : removeDown x y P Q (e n) ψ = -up x y Q (-P) (e n) ψ := by
      rw [removeDown_eq, LinearMap.neg_apply]
    have e2 : removePair P Q (e n) ψ = -pair Q (-P) (e n) ψ := by simp [removePair, pair]
    rw [removeUp_eq, e1, e2, map_neg, map_neg, map_neg, map_neg]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ c0) c1) (neg_mem c2))
      (Submodule.smul_mem _ _ (neg_mem c3))

end

end SpinHalfChain

end LGT
