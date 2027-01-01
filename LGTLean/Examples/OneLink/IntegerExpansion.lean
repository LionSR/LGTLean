/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Functions with an asymptotic expansion in integer powers with integer coefficients

For `g → 0` along a filter `l`, `LGT.OneLink.intExp hg M` is the ring of the functions equal to an
integer polynomial in `g` up to `O(g ^ M)`. It is closed under the inverse of functions tending to
`1` (`LGT.OneLink.inv_mem_intExp`), and a function in `intExp hg M` for every `M` has one sequence
of integer coefficients (`LGT.OneLink.exists_coeff`).

The module mentions no gauge theory; it moves to QICLean when its interface is settled.
-/

open Filter Asymptotics Polynomial

open scoped Topology

namespace LGT.OneLink

variable {X : Type*}

/-- The functions that agree with an element of `S` up to `O(ε)`, for a ring `S` of bounded
functions and `ε` bounded. -/
def nearSubring (S : Subring (X → ℝ)) (L : Filter X) (ε : X → ℝ)
    (hS : ∀ f ∈ S, f =O[L] (1 : X → ℝ)) (hε : ε =O[L] (1 : X → ℝ)) : Subring (X → ℝ) where
  carrier := {f | ∃ P ∈ S, (f - P) =O[L] ε}
  mul_mem' := by
    rintro f f' ⟨P, hP, h⟩ ⟨P', hP', h'⟩
    refine ⟨P * P', S.mul_mem hP hP', ?_⟩
    have hf : f =O[L] (1 : X → ℝ) := by simpa using (h.trans hε).add (hS P hP)
    have h1 : (f * (f' - P')) =O[L] ε :=
      (hf.mul h').congr (fun _ ↦ rfl) fun x ↦ one_mul (ε x)
    have h2 : ((f - P) * P') =O[L] ε :=
      (h.mul (hS P' hP')).congr (fun _ ↦ rfl) fun x ↦ mul_one (ε x)
    refine (h1.add h2).congr_left fun x ↦ ?_
    simp only [Pi.mul_apply, Pi.sub_apply]; ring
  one_mem' := ⟨1, S.one_mem, (isBigO_zero ε L).congr_left fun _ ↦ (sub_self _).symm⟩
  add_mem' := by
    rintro f f' ⟨P, hP, h⟩ ⟨P', hP', h'⟩
    refine ⟨P + P', S.add_mem hP hP', (h.add h').congr_left fun x ↦ ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  zero_mem' := ⟨0, S.zero_mem, (isBigO_zero ε L).congr_left fun _ ↦ (sub_self _).symm⟩
  neg_mem' := by
    rintro f ⟨P, hP, h⟩
    refine ⟨-P, S.neg_mem hP, h.neg_left.congr_left fun x ↦ ?_⟩
    simp only [Pi.neg_apply, Pi.sub_apply]; ring

section

variable {S : Subring (X → ℝ)} {L : Filter X} {ε : X → ℝ}
  {hS : ∀ f ∈ S, f =O[L] (1 : X → ℝ)} {hε : ε =O[L] (1 : X → ℝ)}

theorem mem_nearSubring {f : X → ℝ} :
    f ∈ nearSubring S L ε hS hε ↔ ∃ P ∈ S, (f - P) =O[L] ε := Iff.rfl

theorem le_nearSubring : S ≤ nearSubring S L ε hS hε := fun f hf ↦
  ⟨f, hf, (isBigO_zero ε L).congr_left fun _ ↦ (sub_self _).symm⟩

theorem mem_nearSubring_of_isBigO {f : X → ℝ} (h : f =O[L] ε) : f ∈ nearSubring S L ε hS hε :=
  ⟨0, S.zero_mem, by simpa using h⟩

theorem isBigO_one_of_mem_nearSubring {f : X → ℝ} (h : f ∈ nearSubring S L ε hS hε) :
    f =O[L] (1 : X → ℝ) := by
  obtain ⟨P, hP, h⟩ := h
  simpa using (h.trans hε).add (hS P hP)

/-- The geometric series: `(1 - y)⁻¹` belongs to a ring of functions as soon as `y` and
`y ^ n (1 - y)⁻¹` do. -/
theorem inv_one_sub_mem {R : Subring (X → ℝ)} {y : X → ℝ} (n : ℕ) (hy : y ∈ R)
    (h1 : ∀ x, 1 - y x ≠ 0) (h : (y ^ n * (1 - y)⁻¹) ∈ R) : (1 - y)⁻¹ ∈ R := by
  have : (1 - y)⁻¹ = (∑ k ∈ Finset.range n, y ^ k) + y ^ n * (1 - y)⁻¹ := by
    funext x
    have h2 := mul_neg_geom_sum (y x) n
    have h3 := h1 x
    simp only [Pi.inv_apply, Pi.sub_apply, Pi.one_apply, Pi.add_apply, Finset.sum_apply,
      Pi.pow_apply, Pi.mul_apply]
    field_simp
    linarith
  rw [this]
  exact R.add_mem (R.sum_mem fun k _ ↦ R.pow_mem hy k) h

end

variable {ι : Type*} {l : Filter ι} {g : ι → ℝ}

theorem aeval_fun_apply (P : ℤ[X]) (t : ι) : aeval g P t = aeval (g t) P :=
  (aeval_algHom_apply (Pi.evalAlgHom ℤ (fun _ : ι ↦ ℝ) t) g P).symm

theorem isBigO_one_of_mem_range (hg : Tendsto g l (𝓝 0)) :
    ∀ f ∈ (aeval g : ℤ[X] →ₐ[ℤ] (ι → ℝ)).toRingHom.range, f =O[l] (1 : ι → ℝ) := by
  rintro _ ⟨P, rfl⟩
  have h : Tendsto (fun t ↦ aeval (g t) P) l (𝓝 (aeval (0 : ℝ) P)) :=
    (P.continuous_aeval.tendsto 0).comp hg
  exact (h.isBigO_one ℝ).congr_left fun t ↦ (aeval_fun_apply P t).symm

/-- The functions of `t` that agree with an integer polynomial in `g t` up to `O(g ^ M)`. -/
noncomputable def intExp (hg : Tendsto g l (𝓝 0)) (M : ℕ) : Subring (ι → ℝ) :=
  nearSubring (aeval g : ℤ[X] →ₐ[ℤ] (ι → ℝ)).toRingHom.range l (g ^ M)
    (isBigO_one_of_mem_range hg)
    (((hg.isBigO_one ℝ).pow M).congr (fun _ ↦ rfl) fun _ ↦ one_pow M)

variable (hg : Tendsto g l (𝓝 0)) {M : ℕ} {f : ι → ℝ}

theorem mem_intExp :
    f ∈ intExp hg M ↔ ∃ P : ℤ[X], (fun t ↦ f t - aeval (g t) P) =O[l] fun t ↦ g t ^ M := by
  constructor
  · rintro ⟨_, ⟨P, rfl⟩, h⟩
    exact ⟨P, h.congr_left fun t ↦ by simp [aeval_fun_apply]⟩
  · rintro ⟨P, h⟩
    exact ⟨_, ⟨P, rfl⟩, h.congr_left fun t ↦ by simp [aeval_fun_apply]⟩

theorem self_mem_intExp : g ∈ intExp hg M :=
  le_nearSubring ⟨Polynomial.X, by simp⟩

theorem mem_intExp_of_isBigO (h : f =O[l] (g ^ M)) : f ∈ intExp hg M :=
  mem_nearSubring_of_isBigO h

theorem mem_intExp_zero (h : f =O[l] (1 : ι → ℝ)) : f ∈ intExp hg 0 :=
  mem_intExp_of_isBigO hg (by simpa using h)

theorem isBigO_one_of_mem_intExp (h : f ∈ intExp hg M) : f =O[l] (1 : ι → ℝ) :=
  isBigO_one_of_mem_nearSubring h

theorem intExp_mono {M' : ℕ} (h : M' ≤ M) (hf : f ∈ intExp hg M) : f ∈ intExp hg M' := by
  obtain ⟨P, hP⟩ := (mem_intExp hg).1 hf
  refine (mem_intExp hg).2 ⟨P, hP.trans ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := (isBigO_refl (fun t ↦ g t ^ M') l).mul ((hg.isBigO_one ℝ).pow k)
  exact (this.congr_left fun t ↦ (pow_add (g t) M' k).symm).trans (by simp [isBigO_refl])

/-- Multiplication by `g` gains one order. -/
theorem mul_mem_intExp (hf : f ∈ intExp hg M) : g * f ∈ intExp hg (M + 1) := by
  obtain ⟨P, hP⟩ := (mem_intExp hg).1 hf
  refine (mem_intExp hg).2 ⟨Polynomial.X * P, ?_⟩
  refine ((isBigO_refl g l).mul hP).congr (fun t ↦ ?_) fun t ↦ (pow_succ' _ _).symm
  simp; ring

theorem isBigO_self_of_tendsto_zero (hf : f ∈ intExp hg (M + 1)) (h0 : Tendsto f l (𝓝 0)) :
    f =O[l] g := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨P, hP⟩ := (mem_intExp hg).1 (intExp_mono hg (Nat.le_add_left 1 M) hf)
  simp only [pow_one] at hP
  have h1 : Tendsto (fun t ↦ f t - aeval (g t) P) l (𝓝 0) := hP.trans_tendsto hg
  have h2 : Tendsto (fun t ↦ aeval (g t) P) l (𝓝 (aeval (0 : ℝ) P)) :=
    (P.continuous_aeval.tendsto 0).comp hg
  have h3 : P.coeff 0 = 0 := by
    have := tendsto_nhds_unique (h0.sub h2) h1
    rw [← coeff_zero_eq_aeval_zero'] at this
    simpa using this
  obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h3
  have h4 : (fun t ↦ aeval (g t) (Polynomial.X * Q)) =O[l] g := by
    have h5 : Tendsto (fun t ↦ aeval (g t) Q) l (𝓝 (aeval (0 : ℝ) Q)) :=
      (Q.continuous_aeval.tendsto 0).comp hg
    simpa using (isBigO_refl g l).mul (h5.isBigO_one ℝ)
  simpa using hP.add h4

/-- **Inverses**: a function with an integer expansion that tends to `1` has an inverse with an
integer expansion. -/
theorem inv_mem_intExp (hf : f ∈ intExp hg M) (h1 : Tendsto f l (𝓝 1)) (h0 : ∀ t, f t ≠ 0) :
    f⁻¹ ∈ intExp hg M := by
  have hi : f⁻¹ =O[l] (1 : ι → ℝ) := (by simpa using h1.inv₀ one_ne_zero :
    Tendsto (fun t ↦ (f t)⁻¹) l (𝓝 1)).isBigO_one ℝ
  have hy : (1 - f) ∈ intExp hg M := (intExp hg M).sub_mem (intExp hg M).one_mem hf
  have hs : f = 1 - (1 - f) := by simp
  rw [hs]
  refine inv_one_sub_mem M hy (fun t ↦ by simpa using h0 t) (mem_intExp_of_isBigO hg ?_)
  rw [← hs]
  cases M with
  | zero => simpa using hi
  | succ M =>
    have h2 : (1 - f) =O[l] g := isBigO_self_of_tendsto_zero hg hy
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h1 |>.congr (fun _ ↦ rfl) |>.trans (by simp))
    exact ((h2.pow (M + 1)).mul hi).congr (fun _ ↦ rfl) fun _ ↦ mul_one _

include hg in
/-- An integer polynomial of order `O(g ^ M)` has no coefficient below `M`. -/
theorem coeff_eq_zero_of_isBigO [l.NeBot] (h0 : ∀ t, g t ≠ 0) (M : ℕ) (P : ℤ[X])
    (h : (fun t ↦ aeval (g t) P) =O[l] fun t ↦ g t ^ M) {n : ℕ} (hn : n < M) :
    P.coeff n = 0 := by
  induction M generalizing P n with
  | zero => omega
  | succ M ih =>
    have h2 : Tendsto (fun t ↦ aeval (g t) P) l (𝓝 (aeval (0 : ℝ) P)) :=
      (P.continuous_aeval.tendsto 0).comp hg
    have h3 : P.coeff 0 = 0 := by
      have := tendsto_nhds_unique h2 (h.trans_tendsto (by simpa using hg.pow (M + 1)))
      rw [← coeff_zero_eq_aeval_zero'] at this
      simpa using this
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h3
    cases n with
    | zero => exact h3
    | succ n =>
      rw [Polynomial.coeff_X_mul]
      refine ih Q ?_ (by omega)
      refine ((isBigO_refl (fun t ↦ (g t)⁻¹) l).mul h).congr (fun t ↦ ?_) fun t ↦ ?_
      · simp [h0 t]
      · rw [pow_succ', inv_mul_cancel_left₀ (h0 t)]

/-- **One sequence of coefficients**: a function that agrees to every order with some integer
polynomial has an asymptotic expansion with integer coefficients. -/
theorem exists_coeff (h0 : ∀ t, g t ≠ 0) (h : ∀ M, f ∈ intExp hg M) :
    ∃ C : ℕ → ℤ, ∀ M, (fun t ↦ f t - ∑ n ∈ Finset.range M, C n * g t ^ n) =O[l]
      fun t ↦ g t ^ M := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨0, fun M ↦ by simp⟩
  choose P hP using fun M ↦ (mem_intExp hg).1 (h M)
  have hle : ∀ {M M'}, M ≤ M' → (fun t ↦ g t ^ M') =O[l] fun t ↦ g t ^ M := by
    intro M M' hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    simpa [pow_add] using (isBigO_refl (fun t ↦ g t ^ M) l).mul ((hg.isBigO_one ℝ).pow k)
  have hc : ∀ M n, n < M → (P M).coeff n = (P (n + 1)).coeff n := by
    intro M n hn
    have h1 := (hP (n + 1)).sub ((hP M).trans (hle hn))
    have := coeff_eq_zero_of_isBigO hg h0 (n + 1) (P M - P (n + 1))
      (h1.congr_left fun t ↦ by simp) (Nat.lt_succ_self n)
    simpa [sub_eq_zero] using this
  refine ⟨fun n ↦ (P (n + 1)).coeff n, fun M ↦ ?_⟩
  have hQ : (fun t ↦ aeval (g t) (P M) - ∑ n ∈ Finset.range M, ((P (n + 1)).coeff n : ℝ) *
      g t ^ n) =O[l] fun t ↦ g t ^ M := by
    have h1 : ∀ t, aeval (g t) (P M) - ∑ n ∈ Finset.range M, ((P (n + 1)).coeff n : ℝ) * g t ^ n
        = ∑ n ∈ Finset.range (P M).natDegree.succ \ Finset.range M,
          ((P M).coeff n : ℝ) * g t ^ n := by
      intro t
      have h2 : ∑ n ∈ Finset.range M, ((P (n + 1)).coeff n : ℝ) * g t ^ n =
          ∑ n ∈ Finset.range M, ((P M).coeff n : ℝ) * g t ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by rw [hc M n (Finset.mem_range.1 hn)]
      rw [aeval_eq_sum_range' (n := max (P M).natDegree.succ M) (by omega), sub_eq_iff_eq_add, h2]
      rw [← Finset.sum_union Finset.sdiff_disjoint]
      refine Finset.sum_congr ?_ fun n _ ↦ by simp
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_sdiff]; omega
    refine (IsBigO.fun_sum fun n hn ↦ ?_).congr_left fun t ↦ (h1 t).symm
    exact (hle (by simp at hn; omega)).const_mul_left _
  exact ((hP M).add hQ).congr_left fun t ↦ by ring

/-- `f` has the asymptotic expansion `∑ C n * g ^ n`. -/
def HasIntExpansion (l : Filter ι) (g f : ι → ℝ) (C : ℕ → ℤ) : Prop :=
  ∀ M, (fun t ↦ f t - ∑ n ∈ Finset.range M, C n * g t ^ n) =O[l] fun t ↦ g t ^ M

/-- The integer polynomial with the first `M` coefficients of a sequence. -/
noncomputable def truncPoly (C : ℕ → ℤ) (M : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.range M, Polynomial.monomial n (C n)

theorem coeff_truncPoly (C : ℕ → ℤ) (M n : ℕ) :
    (truncPoly C M).coeff n = if n < M then C n else 0 := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  simp

theorem aeval_truncPoly (C : ℕ → ℤ) (M : ℕ) (x : ℝ) :
    aeval x (truncPoly C M) = ∑ n ∈ Finset.range M, C n * x ^ n := by
  simp [truncPoly, Polynomial.aeval_monomial]

include hg in
theorem isBigO_aeval_of_coeff {P : ℤ[X]} (h : ∀ n < M, P.coeff n = 0) :
    (fun t ↦ aeval (g t) P) =O[l] fun t ↦ g t ^ M := by
  obtain ⟨Q, rfl⟩ := Polynomial.X_pow_dvd_iff.2 h
  have h5 : Tendsto (fun t ↦ aeval (g t) Q) l (𝓝 (aeval (0 : ℝ) Q)) :=
    (Q.continuous_aeval.tendsto 0).comp hg
  simpa using (isBigO_refl (fun t ↦ g t ^ M) l).mul (h5.isBigO_one ℝ)

include hg in
/-- **Products**: the expansion of a product has the Cauchy product as coefficients. -/
theorem HasIntExpansion.mul {f' : ι → ℝ} {C C' : ℕ → ℤ} (h : HasIntExpansion l g f C)
    (h' : HasIntExpansion l g f' C') : HasIntExpansion l g (f * f')
      fun n ↦ ∑ x ∈ Finset.antidiagonal n, C x.1 * C' x.2 := by
  intro M
  set P := truncPoly C M
  set P' := truncPoly C' M
  have hb : ∀ Q : ℤ[X], (fun t ↦ aeval (g t) Q) =O[l] (1 : ι → ℝ) := fun Q ↦
    (((Q.continuous_aeval.tendsto 0).comp hg).isBigO_one ℝ)
  have h1 : (fun t ↦ f t - aeval (g t) P) =O[l] fun t ↦ g t ^ M := by
    simpa only [P, aeval_truncPoly] using h M
  have h2 : (fun t ↦ f' t - aeval (g t) P') =O[l] fun t ↦ g t ^ M := by
    simpa only [P', aeval_truncPoly] using h' M
  have hf : f =O[l] (1 : ι → ℝ) := (h 0).congr (fun _ ↦ by simp) fun _ ↦ pow_zero _
  have h3 := isBigO_aeval_of_coeff hg (M := M) (P := P * P' -
    truncPoly (fun n ↦ ∑ x ∈ Finset.antidiagonal n, C x.1 * C' x.2) M) fun n hn ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, coeff_truncPoly, ite_eq_left hn, sub_eq_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have := Finset.mem_antidiagonal.1 hx
      rw [coeff_truncPoly, coeff_truncPoly, ite_eq_left (by omega), ite_eq_left (by omega)]
  have h4 := ((hf.mul h2).congr_right fun _ ↦ one_mul _).add
    (((h1.mul (hb P')).congr_right fun _ ↦ mul_one _).add h3)
  refine h4.congr_left fun t ↦ ?_
  simp only [map_sub, map_mul, aeval_truncPoly, Pi.mul_apply]
  ring

theorem HasIntExpansion.sub_const_mul {f' : ι → ℝ} {C C' : ℕ → ℤ} (h : HasIntExpansion l g f C)
    (k : ℤ) (h' : HasIntExpansion l g f' C') :
    HasIntExpansion l g (fun t ↦ f t - k * f' t) fun n ↦ C n - k * C' n := by
  intro M
  refine ((h M).sub ((h' M).const_mul_left (k : ℝ))).congr_left fun t ↦ ?_
  rw [mul_sub, Finset.mul_sum, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

/-- The bound behind `HasIntExpansion`, along a composition of filters. -/
theorem HasIntExpansion.comp_tendsto {κ : Type*} {l' : Filter κ} {u : κ → ι} {C : ℕ → ℤ}
    (h : HasIntExpansion l g f C) (hu : Tendsto u l' l) :
    HasIntExpansion l' (g ∘ u) (f ∘ u) C := fun M ↦ (h M).comp_tendsto hu

end LGT.OneLink
