/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.IntegerExpansion
import LGTLean.Examples.OneLink.SimplicialExistence

/-!
# The `1/d` expansion of the simplicial chiral models at criticality

hep-lat/9609003, after `β_c d = 1`: the combinations `(a_c + b_c)/2` and `a_c b_c` have a `1/d`
expansion, "and the coefficients of the expansion are found numerically to be integer numbers up to
order `d ^ {-8}`." Here the coefficients are proved to be integers to all orders
(`LGT.OneLink.exists_integer_expansion`), for the solutions `LGT.OneLink.IsCriticalDensity` of the
critical equation whose support shrinks as `d → ∞`, which is the regime of the source's expansion.
Such solutions exist for all large `d` (`LGT.OneLink.exists_isCriticalDensity`), so the coefficients
are unique: real coefficients of an expansion of `(a + b)/2` or of `a b` are integers
(`LGT.OneLink.integer_of_expansion`).

## The proof

With `g = 1/d`, `c = (a + b)/2`, `(b - a)² / 64 = q = g p` and the moments `ν k` of
`(z - c)/2`, the critical equation reads

* `ν n = p (2 m n - (1 - 2 g) ⟨u ^ n K⟩)`, where `m n` are the moments of the semicircle law, which
  are Catalan numbers times powers of `q`, and `⟨ ⟩` is the pairing of the semicircle law in `u`
  with the density in `u'`;
* `K = ((c + u + u') √((c + u')² - 4 q))⁻¹` has an expansion in `u`, `u'`, `q`, `c⁻¹` with integer
  coefficients;
* `∫ ρ(z)/z = 1` reads `c⁻¹ = 1 + 2 c⁻¹ ⟨u' / (c + 2 u')⟩`.

Each right-hand side gains one order in `g`, and every division is by a function tending to `1`, so
integer expansions of order `M` give integer expansions of order `M + 1`
(`LGT.OneLink.CriticalFamily.order`).
-/

open Filter Asymptotics Set

open scoped Topology

namespace LGT.OneLink

variable {ι : Type*} {l : Filter ι}

/-- A family of critical densities whose parameter `d` tends to infinity and whose support
shrinks. -/
structure CriticalFamily (l : Filter ι) where
  /-- The parameter of the model. -/
  d : ι → ℝ
  /-- The lower end of the support. -/
  a : ι → ℝ
  /-- The upper end of the support. -/
  b : ι → ℝ
  /-- The density. -/
  ρ : ι → ℝ → ℝ
  pos : ∀ t, 0 < d t
  crit : ∀ t, IsCriticalDensity (d t) (a t) (b t) (ρ t)
  tendsto_d : Tendsto d l atTop
  tendsto_width : Tendsto (fun t ↦ b t - a t) l (𝓝 0)

namespace CriticalFamily

variable (S : CriticalFamily l)

/-- `1/d`. -/
noncomputable def g : ι → ℝ := fun t ↦ (S.d t)⁻¹

/-- The centre `(a + b) / 2`. -/
noncomputable def c : ι → ℝ := fun t ↦ (S.a t + S.b t) / 2

/-- `d (b - a)² / 64`. -/
noncomputable def p : ι → ℝ := fun t ↦ S.d t * ((S.b t - S.a t) ^ 2 / 64)

/-- `(b - a)² / 64`. -/
noncomputable def q : ι → ℝ := fun t ↦ (S.b t - S.a t) ^ 2 / 64

/-- The moments of the density about the centre, in units of `2`. -/
noncomputable def ν (k : ℕ) : ι → ℝ := fun t ↦
  ∫ y in S.a t..S.b t, S.ρ t y * ((y - (S.a t + S.b t) / 2) / 2) ^ k

/-- The moments of the semicircle law about the centre, in units of `2`. -/
noncomputable def m (k : ℕ) : ι → ℝ := fun t ↦
  ∫ y in S.a t..S.b t, semicircle (S.a t) (S.b t) y * ((y - (S.a t + S.b t) / 2) / 2) ^ k

/-- The pairing of a function of `(t, u, u')`. -/
noncomputable def pair (F : ι × ℝ × ℝ → ℝ) : ι → ℝ := fun t ↦
  pairing (S.a t) (S.b t) (S.ρ t) fun u v ↦ F (t, u, v)

/-- The points `(t, u, u')` with `u`, `u'` in the support. -/
def dom : Set (ι × ℝ × ℝ) :=
  {x | x.2.1 ∈ Icc (-((S.b x.1 - S.a x.1) / 4)) ((S.b x.1 - S.a x.1) / 4) ∧
    x.2.2 ∈ Icc (-((S.b x.1 - S.a x.1) / 4)) ((S.b x.1 - S.a x.1) / 4)}

/-- The limit `d → ∞`, uniformly in the support. -/
def filt : Filter (ι × ℝ × ℝ) := comap Prod.fst l ⊓ 𝓟 S.dom

theorem g_pos (t : ι) : 0 < S.g t := inv_pos.2 (S.pos t)

theorem g_ne (t : ι) : S.g t ≠ 0 := (S.g_pos t).ne'

theorem tendsto_g : Tendsto S.g l (𝓝 0) := tendsto_inv_atTop_zero.comp S.tendsto_d

theorem q_eq : S.q = S.g * S.p := by
  funext t
  simp only [q, g, p, Pi.mul_apply]
  rw [inv_mul_cancel_left₀ (S.pos t).ne']

theorem width_pos (t : ι) : 0 < S.b t - S.a t := sub_pos.2 (S.crit t).lt

theorem p_pos (t : ι) : 0 < S.p t := by
  have := S.width_pos t; have := S.pos t; unfold p; positivity

theorem c_pos (t : ι) : 0 < S.c t := by
  have h1 := (S.crit t).pos; have h2 := (S.crit t).lt; unfold c; linarith

theorem tendsto_c : Tendsto S.c l (𝓝 1) := by
  have h : Tendsto (fun t ↦ S.c t - 1) l (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) S.tendsto_width
    rw [Real.norm_eq_abs, abs_le]
    have h1 := (S.crit t).le_one; have h2 := (S.crit t).one_le
    unfold c; constructor <;> linarith
  simpa using h.add_const 1

theorem tendsto_q : Tendsto S.q l (𝓝 0) := by
  have h := (S.tendsto_width.pow 2).div_const 64
  rw [zero_pow two_ne_zero, zero_div] at h
  exact h

/-! ### The filter -/

theorem tendsto_fst : Tendsto Prod.fst S.filt l := tendsto_comap.mono_left inf_le_left

theorem eventually_dom : ∀ᶠ x in S.filt, x ∈ S.dom :=
  (eventually_principal.2 fun _ h ↦ h).filter_mono inf_le_right

theorem abs_le_of_dom {x : ι × ℝ × ℝ} (h : x ∈ S.dom) :
    |x.2.1| ≤ (S.b x.1 - S.a x.1) / 4 ∧ |x.2.2| ≤ (S.b x.1 - S.a x.1) / 4 :=
  ⟨abs_le.2 h.1, abs_le.2 h.2⟩

theorem tendsto_fst_snd : Tendsto (fun x : ι × ℝ × ℝ ↦ x.2.1) S.filt (𝓝 0) := by
  have h : Tendsto (fun x : ι × ℝ × ℝ ↦ (S.b x.1 - S.a x.1) / 4) S.filt (𝓝 0) := by
    simpa using (S.tendsto_width.comp S.tendsto_fst).div_const 4
  exact squeeze_zero_norm' (S.eventually_dom.mono fun x hx ↦ (S.abs_le_of_dom hx).1) h

theorem tendsto_snd_snd : Tendsto (fun x : ι × ℝ × ℝ ↦ x.2.2) S.filt (𝓝 0) := by
  have h : Tendsto (fun x : ι × ℝ × ℝ ↦ (S.b x.1 - S.a x.1) / 4) S.filt (𝓝 0) := by
    simpa using (S.tendsto_width.comp S.tendsto_fst).div_const 4
  exact squeeze_zero_norm' (S.eventually_dom.mono fun x hx ↦ (S.abs_le_of_dom hx).2) h

/-- An estimate uniform on the support gives an estimate of the pairing. -/
theorem isBigO_pair {F : ι × ℝ × ℝ → ℝ} {w : ι → ℝ} (hF : F =O[S.filt] fun x ↦ w x.1) :
    S.pair F =O[l] w := by
  obtain ⟨C, hC⟩ := hF.bound
  refine IsBigO.of_bound C ?_
  have h1 : ∀ᶠ t in l, ∀ x : ι × ℝ × ℝ, x.1 = t → x ∈ S.dom → ‖F x‖ ≤ C * ‖w x.1‖ := by
    rw [filt, eventually_inf_principal, eventually_comap] at hC
    exact hC
  filter_upwards [h1] with t ht
  exact (S.crit t).abs_pairing_le fun u hu v hv ↦ ht (t, u, v) rfl ⟨hu, hv⟩

theorem tendsto_pair {F : ι × ℝ × ℝ → ℝ} (hF : Tendsto F S.filt (𝓝 0)) :
    Tendsto (S.pair F) l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hF ⊢
  intro ε hε
  have h0 := hF (ε / 2) (half_pos hε)
  rw [filt, eventually_inf_principal, eventually_comap] at h0
  filter_upwards [h0] with t ht
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ((S.crit t).abs_pairing_le (C := ε / 2) fun u hu v hv ↦ ?_)
    (half_lt_self hε)
  have := ht (t, u, v) rfl ⟨hu, hv⟩
  rw [Real.dist_eq, sub_zero] at this
  exact this.le

/-- Continuity in `(u, u')` on the support. -/
def Good (F : ι × ℝ × ℝ → ℝ) : Prop := ∀ t, ContinuousOn (fun x : ℝ × ℝ ↦ F (t, x.1, x.2))
  (Icc (-((S.b t - S.a t) / 4)) ((S.b t - S.a t) / 4) ×ˢ
    Icc (-((S.b t - S.a t) / 4)) ((S.b t - S.a t) / 4))

theorem pair_add {F G : ι × ℝ × ℝ → ℝ} (hF : S.Good F) (hG : S.Good G) :
    S.pair (F + G) = S.pair F + S.pair G :=
  funext fun t ↦ (S.crit t).pairing_add (hF t) (hG t)

theorem pair_monomial (e : ι → ℝ) (i j : ℕ) :
    S.pair (fun x ↦ e x.1 * (x.2.1 ^ i * x.2.2 ^ j)) = e * (S.m i * S.ν j) := by
  funext t
  simp only [pair, Pi.mul_apply]
  rw [IsCriticalDensity.pairing_const_mul, IsCriticalDensity.pairing_mul (· ^ i) (· ^ j)]
  rfl

/-! ### Functions with an expansion in `g`, `u`, `u'` -/

/-- The monomials in `u`, `u'` with coefficients in a ring of functions of `t`. -/
def monomials (E : Subring (ι → ℝ)) : Submonoid (ι × ℝ × ℝ → ℝ) where
  carrier := {F | ∃ e ∈ E, ∃ i j : ℕ, F = fun x ↦ e x.1 * (x.2.1 ^ i * x.2.2 ^ j)}
  mul_mem' := by
    rintro _ _ ⟨e, he, i, j, rfl⟩ ⟨e', he', i', j', rfl⟩
    refine ⟨e * e', E.mul_mem he he', i + i', j + j', funext fun x ↦ ?_⟩
    simp only [Pi.mul_apply, pow_add]; ring
  one_mem' := ⟨1, E.one_mem, 0, 0, funext fun x ↦ by simp⟩

/-- The polynomials in `u`, `u'` with coefficients in a ring of functions of `t`. -/
def polys (E : Subring (ι → ℝ)) : Subring (ι × ℝ × ℝ → ℝ) :=
  Subring.closure (monomials E : Set (ι × ℝ × ℝ → ℝ))

theorem polys_induction {E : Subring (ι → ℝ)} {p : (ι × ℝ × ℝ → ℝ) → Prop}
    (hm : ∀ e ∈ E, ∀ i j : ℕ, p fun x ↦ e x.1 * (x.2.1 ^ i * x.2.2 ^ j)) (h0 : p 0)
    (ha : ∀ F G, p F → p G → p (F + G)) (hn : ∀ F, p F → p (-F))
    {F : ι × ℝ × ℝ → ℝ} (hF : F ∈ polys E) : p F := by
  have h := Subring.mem_closure_iff.1 hF
  rw [Submonoid.closure_eq] at h
  clear hF
  induction h using AddSubgroup.closure_induction with
  | mem F hF => obtain ⟨e, he, i, j, rfl⟩ := hF; exact hm e he i j
  | zero => exact h0
  | add F G _ _ h1 h2 => exact ha F G h1 h2
  | neg F _ h1 => exact hn F h1

/-- The ring of the functions with an expansion of order `M` in `1/d`. -/
noncomputable abbrev E (M : ℕ) : Subring (ι → ℝ) := intExp S.tendsto_g M

theorem isBigO_one_of_mem_polys (M : ℕ) :
    ∀ F ∈ polys (S.E M), F =O[S.filt] (1 : ι × ℝ × ℝ → ℝ) := by
  intro F hF
  refine polys_induction (p := fun F ↦ F =O[S.filt] (1 : ι × ℝ × ℝ → ℝ)) ?_ ?_ ?_ ?_ hF
  · intro e he i j
    have h1 := (isBigO_one_of_mem_intExp S.tendsto_g he).comp_tendsto S.tendsto_fst
    have h2 := ((S.tendsto_fst_snd.isBigO_one ℝ).pow i).mul
      ((S.tendsto_snd_snd.isBigO_one ℝ).pow j)
    exact (h1.mul h2).congr (fun _ ↦ rfl) fun _ ↦ by simp
  · exact isBigO_zero _ _
  · exact fun F G h1 h2 ↦ h1.add h2
  · exact fun F h ↦ h.neg_left

theorem isBigO_g_pow (N : ℕ) : (fun x : ι × ℝ × ℝ ↦ S.g x.1 ^ N) =O[S.filt]
    (1 : ι × ℝ × ℝ → ℝ) :=
  (((S.tendsto_g.comp S.tendsto_fst).isBigO_one ℝ).pow N).congr (fun _ ↦ rfl) fun _ ↦ one_pow N

/-- The functions that agree with a polynomial in `u`, `u'` with coefficients in `E M` up to
`O(g ^ N)`. -/
noncomputable def near (M N : ℕ) : Subring (ι × ℝ × ℝ → ℝ) :=
  nearSubring (polys (S.E M)) S.filt (fun x ↦ S.g x.1 ^ N) (S.isBigO_one_of_mem_polys M)
    (S.isBigO_g_pow N)

/-- The functions that agree with a polynomial in `u`, `u'` with coefficients in `E M` up to
every order in `g`. -/
noncomputable def A (M : ℕ) : Subring (ι × ℝ × ℝ → ℝ) := ⨅ N, S.near M N

variable {S} {M : ℕ}

theorem mem_A {F : ι × ℝ × ℝ → ℝ} : F ∈ S.A M ↔ ∀ N, F ∈ S.near M N := by
  simp [A, Subring.mem_iInf]

theorem polys_le_A : polys (S.E M) ≤ S.A M := fun _ hF ↦ mem_A.2 fun _ ↦ le_nearSubring hF

theorem coeff_mem_A {e : ι → ℝ} (he : e ∈ S.E M) : (fun x : ι × ℝ × ℝ ↦ e x.1) ∈ S.A M :=
  polys_le_A (Subring.subset_closure ⟨e, he, 0, 0, by simp⟩)

theorem fst_mem_A : (fun x : ι × ℝ × ℝ ↦ x.2.1) ∈ S.A M :=
  polys_le_A (Subring.subset_closure ⟨1, Subring.one_mem _, 1, 0, by simp⟩)

theorem snd_mem_A : (fun x : ι × ℝ × ℝ ↦ x.2.2) ∈ S.A M :=
  polys_le_A (Subring.subset_closure ⟨1, Subring.one_mem _, 0, 1, by simp⟩)

theorem near_congr {F G : ι × ℝ × ℝ → ℝ} {N : ℕ} (h : F =ᶠ[S.filt] G) (hF : F ∈ S.near M N) :
    G ∈ S.near M N := by
  obtain ⟨P, hP, h1⟩ := hF
  exact ⟨P, hP, h1.congr' (h.mono fun x hx ↦ by simp [hx]) EventuallyEq.rfl⟩

theorem A_congr {F G : ι × ℝ × ℝ → ℝ} (h : F =ᶠ[S.filt] G) (hF : F ∈ S.A M) : G ∈ S.A M :=
  mem_A.2 fun N ↦ near_congr h (mem_A.1 hF N)

theorem tendsto_zero_of_sq {y : ι × ℝ × ℝ → ℝ}
    (h : (fun x ↦ y x ^ 2) =O[S.filt] fun x ↦ S.g x.1) : Tendsto y S.filt (𝓝 0) := by
  have h1 := h.trans_tendsto (S.tendsto_g.comp S.tendsto_fst)
  have h2 := h1.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-- The geometric series. -/
theorem inv_one_sub_mem_A {y : ι × ℝ × ℝ → ℝ} (hy : y ∈ S.A M)
    (h : (fun x ↦ y x ^ 2) =O[S.filt] fun x ↦ S.g x.1) : (fun x ↦ (1 - y x)⁻¹) ∈ S.A M := by
  have h0 := tendsto_zero_of_sq h
  have h1 : Tendsto (fun x ↦ 1 - y x) S.filt (𝓝 1) := by simpa using h0.const_sub 1
  have h2 := (h1.inv₀ one_ne_zero).isBigO_one ℝ
  refine mem_A.2 fun N ↦ ?_
  have h3 : (fun x ↦ y x ^ (2 * N) * (1 - y x)⁻¹) ∈ S.near M N := by
    refine mem_nearSubring_of_isBigO (((h.pow N).mul h2).congr (fun x ↦ ?_) fun x ↦ mul_one _)
    rw [pow_mul]
  refine near_congr ?_ ((S.near M N).add_mem ((S.near M N).sum_mem
    (t := Finset.range (2 * N)) fun k _ ↦ (S.near M N).pow_mem (mem_A.1 hy N) k) h3)
  filter_upwards [h1.eventually_ne one_ne_zero] with x hx
  have h4 := mul_neg_geom_sum (y x) (2 * N)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.pow_apply]
  field_simp
  linarith

theorem isBigO_sq_width : (fun t ↦ (S.b t - S.a t) ^ 2) =O[l] S.q :=
  IsBigO.of_bound 64 (Eventually.of_forall fun t ↦ by
    simp only [q, Real.norm_eq_abs, abs_div]; norm_num; linarith [abs_nonneg ((S.b t - S.a t) ^ 2)])

variable (S) in
/-- What the induction on the order carries: expansions of order `M`. -/
structure Order (M : ℕ) : Prop where
  c : S.c⁻¹ ∈ S.E M
  p : S.p ∈ S.E M
  ν : ∀ k, S.ν k ∈ S.E M

theorem q_mem (h : S.p ∈ S.E M) : S.q ∈ S.E M := by
  rw [q_eq]; exact Subring.mul_mem _ (self_mem_intExp _) h

theorem isBigO_q (h : S.p =O[l] (1 : ι → ℝ)) : S.q =O[l] S.g := by
  rw [q_eq]
  exact ((isBigO_refl S.g l).mul h).congr (fun _ ↦ rfl) fun _ ↦ mul_one _

/-- A linear function of `u`, `u'` has square of order `g`. -/
theorem isBigO_sq_of_le (hp : S.p =O[l] (1 : ι → ℝ)) {v : ι × ℝ × ℝ → ℝ} {C : ℝ}
    (hv : ∀ x ∈ S.dom, |v x| ≤ C * (S.b x.1 - S.a x.1)) :
    (fun x ↦ v x ^ 2) =O[S.filt] fun x ↦ S.g x.1 := by
  have h1 : (fun x ↦ v x ^ 2) =O[S.filt] fun x : ι × ℝ × ℝ ↦ (S.b x.1 - S.a x.1) ^ 2 := by
    refine IsBigO.of_bound (C ^ 2) (S.eventually_dom.mono fun x hx ↦ ?_)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hv x hx) 2
    rw [sq_abs, mul_pow] at h2
    simpa [abs_of_nonneg, sq_nonneg] using h2
  exact h1.trans ((isBigO_sq_width.trans (isBigO_q hp)).comp_tendsto S.tendsto_fst)

theorem inv_add_mem_A (hc : S.c⁻¹ ∈ S.E M) (hp : S.p =O[l] (1 : ι → ℝ)) {v : ι × ℝ × ℝ → ℝ}
    (hvA : v ∈ S.A M) {C : ℝ} (hv : ∀ x ∈ S.dom, |v x| ≤ C * (S.b x.1 - S.a x.1)) :
    (fun x ↦ (S.c x.1 + v x)⁻¹) ∈ S.A M := by
  have h1 : (fun x : ι × ℝ × ℝ ↦ -((S.c x.1)⁻¹ * v x)) ∈ S.A M :=
    (S.A M).neg_mem ((S.A M).mul_mem (coeff_mem_A hc) hvA)
  have h2 : (fun x : ι × ℝ × ℝ ↦ (-((S.c x.1)⁻¹ * v x)) ^ 2) =O[S.filt] fun x ↦ S.g x.1 := by
    have h3 := ((isBigO_one_of_mem_intExp S.tendsto_g hc).comp_tendsto S.tendsto_fst).pow 2
    exact (h3.mul (isBigO_sq_of_le hp hv)).congr (fun x ↦ by simp [mul_pow]) fun x ↦ by simp
  have h4 := (S.A M).mul_mem (coeff_mem_A hc) (inv_one_sub_mem_A h1 h2)
  convert h4 using 1
  funext x
  have := (S.c_pos x.1).ne'
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [← mul_inv]; congr 1; field_simp; ring

/-- The square root in the kernel, through the quadratic equation `T = y + T²` for
`T = (1 - √(1 - 4 y)) / 2`: no binomial coefficient enters. -/
theorem inv_sqrt_mem_A {y : ι × ℝ × ℝ → ℝ} (hy : y ∈ S.A M) (h0 : ∀ x, 0 ≤ y x)
    (h : y =O[S.filt] fun x ↦ S.g x.1) : (fun x ↦ (√(1 - 4 * y x))⁻¹) ∈ S.A M := by
  have hy0 : Tendsto y S.filt (𝓝 0) := h.trans_tendsto (S.tendsto_g.comp S.tendsto_fst)
  have hs : ∀ᶠ x in S.filt, 0 ≤ 1 - 4 * y x := by
    filter_upwards [hy0.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    linarith
  set T : ι × ℝ × ℝ → ℝ := fun x ↦ (1 - √(1 - 4 * y x)) / 2 with hT
  have hquad : ∀ᶠ x in S.filt, y x + T x ^ 2 = T x := by
    filter_upwards [hs] with x hx
    simp only [hT]
    linear_combination (1 / 4 : ℝ) * Real.sq_sqrt hx
  have hTO : T =O[S.filt] fun x ↦ S.g x.1 := by
    refine (IsBigO.of_bound 2 (hs.mono fun x hx ↦ ?_)).trans h
    have h1 : √(1 - 4 * y x) ≤ 1 := Real.sqrt_le_one.2 (by linarith [h0 x])
    have h2 := Real.sq_sqrt hx
    have h3 := Real.sqrt_nonneg (1 - 4 * y x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 x), abs_of_nonneg] <;>
      simp only [hT] <;> nlinarith
  have hT1 : T =O[S.filt] (1 : ι × ℝ × ℝ → ℝ) :=
    hTO.trans ((S.isBigO_g_pow 1).congr_left fun _ ↦ pow_one _)
  have hTn : ∀ N, T ∈ S.near M (N + 1) := by
    intro N
    induction N with
    | zero => exact mem_nearSubring_of_isBigO (hTO.congr_right fun _ ↦ (pow_one _).symm)
    | succ N ih =>
      obtain ⟨P, hP, h1⟩ := ih
      have hg : (fun x : ι × ℝ × ℝ ↦ S.g x.1 ^ (N + 1)) =O[S.filt] fun x ↦ S.g x.1 :=
        ((S.isBigO_g_pow N).mul (isBigO_refl (fun x : ι × ℝ × ℝ ↦ S.g x.1) _)).congr
          (fun _ ↦ (pow_succ _ _).symm) fun _ ↦ one_mul _
      have h2 : (T + P) =O[S.filt] fun x ↦ S.g x.1 :=
        ((hTO.const_mul_left 2).sub (h1.trans hg)).congr_left fun x ↦ by
          simp only [Pi.sub_apply, Pi.add_apply]; ring
      have h3 : (fun x ↦ T x ^ 2) ∈ S.near M (N + 1 + 1) := by
        refine ⟨P ^ 2, Subring.pow_mem _ hP 2, (h1.mul h2).congr (fun x ↦ ?_) fun x ↦ ?_⟩
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; ring
        · exact (pow_succ _ _).symm
      exact near_congr hquad ((S.near M (N + 1 + 1)).add_mem (mem_A.1 hy _) h3)
  have hTA : T ∈ S.A M := by
    refine mem_A.2 fun N ↦ ?_
    cases N with
    | zero => exact mem_nearSubring_of_isBigO (hT1.congr_right fun _ ↦ (pow_zero _).symm)
    | succ N => exact hTn N
  have h4 : (fun x ↦ 2 * T x) ∈ S.A M := by
    convert (S.A M).add_mem hTA hTA using 1
    funext x; simp only [Pi.add_apply]; ring
  have h5 : (fun x ↦ (2 * T x) ^ 2) =O[S.filt] fun x ↦ S.g x.1 :=
    ((hTO.mul hT1).const_mul_left 4).congr (fun x ↦ by ring) fun _ ↦ mul_one _
  convert inv_one_sub_mem_A h4 h5 using 2
  simp only [hT]; congr 1; ring

variable (S) in
/-- The kernel as a function of `(t, u, u')`. -/
noncomputable def K : ι × ℝ × ℝ → ℝ := fun x ↦ critKernel (S.a x.1) (S.b x.1) x.2.1 x.2.2

theorem K_mem_A (hc : S.c⁻¹ ∈ S.E M) (hq : S.q ∈ S.E M) (hp1 : S.p =O[l] (1 : ι → ℝ)) :
    S.K ∈ S.A M := by
  have hw := S.width_pos
  have h1 : (fun x : ι × ℝ × ℝ ↦ (S.c x.1 + (x.2.1 + x.2.2))⁻¹) ∈ S.A M :=
    inv_add_mem_A hc hp1 ((S.A M).add_mem fst_mem_A snd_mem_A) (C := 1 / 2) fun x hx ↦ by
      have h2 := S.abs_le_of_dom hx
      exact (abs_add_le _ _).trans (by linarith [h2.1, h2.2])
  have h2 : (fun x : ι × ℝ × ℝ ↦ (S.c x.1 + x.2.2)⁻¹) ∈ S.A M :=
    inv_add_mem_A hc hp1 snd_mem_A (C := 1 / 4) fun x hx ↦ by
      linarith [(S.abs_le_of_dom hx).2]
  have h3 : (fun x : ι × ℝ × ℝ ↦ S.q x.1 * ((S.c x.1 + x.2.2)⁻¹) ^ 2) ∈ S.A M :=
    (S.A M).mul_mem (coeff_mem_A hq) ((S.A M).pow_mem h2 2)
  have h4 : (fun x : ι × ℝ × ℝ ↦ S.q x.1 * ((S.c x.1 + x.2.2)⁻¹) ^ 2) =O[S.filt]
      fun x ↦ S.g x.1 := by
    have h5 : Tendsto (fun x : ι × ℝ × ℝ ↦ S.c x.1 + x.2.2) S.filt (𝓝 (1 + 0)) :=
      (S.tendsto_c.comp S.tendsto_fst).add S.tendsto_snd_snd
    have h6 := ((h5.inv₀ (by norm_num)).isBigO_one ℝ).pow 2
    exact (((isBigO_q hp1).comp_tendsto S.tendsto_fst).mul h6).congr (fun _ ↦ rfl) fun _ ↦ by simp
  have h5 := inv_sqrt_mem_A h3 (fun x ↦ by
    have : 0 ≤ S.q x.1 := by unfold q; positivity
    positivity) h4
  refine A_congr ?_ ((S.A M).mul_mem h1 ((S.A M).mul_mem h2 h5))
  filter_upwards [S.eventually_dom] with x hx
  have hpos : 0 < S.c x.1 + x.2.2 := by
    have h6 := (S.crit x.1).pos
    have h7 := hw x.1
    have h8 := hx.2.1
    unfold c; linarith
  simp only [Pi.mul_apply, K, critKernel]
  rw [← mul_inv (S.c x.1 + x.2.2), add_assoc]
  congr 2
  rw [← Real.sqrt_sq hpos.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
  congr 1
  simp only [q, c] at hpos ⊢
  generalize (S.a x.1 + S.b x.1) / 2 + x.2.2 = w at hpos ⊢
  have := hpos.ne'
  field_simp

theorem polys_good {E' : Subring (ι → ℝ)} {F : ι × ℝ × ℝ → ℝ} (hF : F ∈ polys E') :
    S.Good F := by
  refine polys_induction (p := S.Good) (fun e _ i j t ↦ ?_) (fun t ↦ continuousOn_const)
    (fun F G h1 h2 t ↦ (h1 t).add (h2 t)) (fun F h t ↦ (h t).neg) hF
  simp only
  fun_prop

/-- **Integration term by term**: if the products of moments have expansions after division by
`w⁻¹`, so has the pairing of `u ^ i₀ u' ^ j₀ F`. -/
theorem pair_mem {F : ι × ℝ × ℝ → ℝ} (hF : F ∈ S.A M) (hG : S.Good F) (i₀ j₀ : ℕ) {w : ι → ℝ}
    (hw : (w * S.g) =O[l] (1 : ι → ℝ))
    (hm : ∀ i j, w * (S.m (i + i₀) * S.ν (j + j₀)) ∈ S.E M) :
    w * S.pair (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * F x) ∈ S.E M := by
  obtain ⟨P, hP, h⟩ := mem_A.1 hF (M + 1)
  have hgW : ∀ {G : ι × ℝ × ℝ → ℝ}, S.Good G →
      S.Good fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * G x := fun hG t ↦ by
    have hc : Continuous fun x : ℝ × ℝ ↦ x.1 ^ i₀ * x.2 ^ j₀ := by fun_prop
    exact hc.continuousOn.mul (hG t)
  have h1 : w * S.pair (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * P x) ∈ S.E M := by
    refine (polys_induction (p := fun P ↦ S.Good P ∧
      w * S.pair (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * P x) ∈ S.E M) ?_ ?_ ?_ ?_ hP).2
    · intro e he i j
      refine ⟨polys_good (Subring.subset_closure ⟨e, he, i, j, rfl⟩), ?_⟩
      have h2 : (fun x : ι × ℝ × ℝ ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * (e x.1 * (x.2.1 ^ i * x.2.2 ^ j)))
          = fun x ↦ e x.1 * (x.2.1 ^ (i + i₀) * x.2.2 ^ (j + j₀)) := by
        funext x; simp only [pow_add]; ring
      rw [h2, pair_monomial, mul_left_comm]
      exact Subring.mul_mem _ he (hm i j)
    · refine ⟨fun t ↦ continuousOn_const, ?_⟩
      convert (S.E M).zero_mem using 1
      funext t
      simp [pair, pairing]
    · rintro F G ⟨h1, h2⟩ ⟨h3, h4⟩
      refine ⟨fun t ↦ (h1 t).add (h3 t), ?_⟩
      have h5 : (fun x : ι × ℝ × ℝ ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * (F + G) x) =
          (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * F x) + fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * G x := by
        funext x; simp only [Pi.add_apply]; ring
      rw [h5, S.pair_add (hgW h1) (hgW h3), mul_add]
      exact Subring.add_mem _ h2 h4
    · rintro F ⟨h1, h2⟩
      refine ⟨fun t ↦ (h1 t).neg, ?_⟩
      convert (S.E M).neg_mem h2 using 1
      funext t
      have := IsCriticalDensity.pairing_const_mul (a := S.a t) (b := S.b t) (ρ := S.ρ t) (-1)
        fun u v ↦ u ^ i₀ * v ^ j₀ * F (t, u, v)
      simp only [Pi.mul_apply, Pi.neg_apply, pair, mul_neg, neg_mul, one_mul] at this ⊢
      rw [this]; ring
  have h2 : (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * (F - P) x) =O[S.filt]
      fun x ↦ S.g x.1 ^ (M + 1) := by
    have h3 := ((S.tendsto_fst_snd.isBigO_one ℝ).pow i₀).mul
      ((S.tendsto_snd_snd.isBigO_one ℝ).pow j₀)
    exact (h3.mul h).congr (fun _ ↦ rfl) fun _ ↦ by simp
  have h3 : w * S.pair (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * (F - P) x) ∈ S.E M := by
    refine mem_intExp_of_isBigO _ ?_
    have h4 := (isBigO_refl w l).mul (S.isBigO_pair h2 (w := fun t ↦ S.g t ^ (M + 1)))
    refine h4.trans ?_
    exact (hw.mul (isBigO_refl (fun t ↦ S.g t ^ M) l)).congr
      (fun t ↦ by simp only [Pi.mul_apply]; ring) fun _ ↦ one_mul _
  have h4 : (fun x : ι × ℝ × ℝ ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * F x) =
      (fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * P x) + fun x ↦ x.2.1 ^ i₀ * x.2.2 ^ j₀ * (F - P) x := by
    funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [h4, S.pair_add (hgW (polys_good hP))
    (hgW fun t ↦ (hG t).sub (polys_good hP t)), mul_add]
  exact Subring.add_mem _ h1 h3

/-! ### The induction on the order -/

theorem m_odd (k : ℕ) : S.m (2 * k + 1) = 0 :=
  funext fun t ↦ integral_semicircle_odd (S.crit t).lt k

theorem m_even (k : ℕ) : S.m (2 * k) = (catalan k : ι → ℝ) * S.q ^ k :=
  funext fun t ↦ by simpa [m, q] using integral_semicircle_even (S.crit t).lt k

theorem m_zero : S.m 0 = 1 := by simpa using m_even (S := S) 0

theorem ν_zero : S.ν 0 = 1 := funext fun t ↦ by simpa [ν] using (S.crit t).norm

theorem m_mem (hq : S.q ∈ S.E M) (n : ℕ) : S.m n ∈ S.E M := by
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · rw [m_even]
    exact Subring.mul_mem _ (natCast_mem _ _) (Subring.pow_mem _ hq k)
  · rw [m_odd]; exact Subring.zero_mem _

/-- The moments of the semicircle law other than the zeroth are multiples of `1/d`. -/
theorem inv_g_mul_m_mem (hp : S.p ∈ S.E M) (n : ℕ) : S.g⁻¹ * S.m (n + 1) ∈ S.E M := by
  obtain ⟨k, hk | hk⟩ := (n + 1).even_or_odd'
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h : S.g⁻¹ * S.m (n + 1) = (catalan (k + 1) : ι → ℝ) * (S.p * S.q ^ k) := by
      rw [hk, m_even, pow_succ' S.q, q_eq]
      funext t
      have := S.g_ne t
      simp only [Pi.mul_apply, Pi.inv_apply]
      field_simp
    rw [h]
    exact Subring.mul_mem _ (natCast_mem _ _)
      (Subring.mul_mem _ hp (Subring.pow_mem _ (q_mem hp) k))
  · rw [hk, m_odd, mul_zero]; exact Subring.zero_mem _

theorem K_good : S.Good S.K := fun t ↦ (S.crit t).continuousOn_critKernel

/-- The critical equation for the moments. -/
theorem ν_eq (n : ℕ) : S.ν n = S.p * (2 * S.m n - (1 - 2 * S.g) *
    S.pair (fun x ↦ x.2.1 ^ n * x.2.2 ^ 0 * S.K x)) := by
  funext t
  have h := (S.crit t).moment_eq (S.pos t) (f := (· ^ n)) (by fun_prop)
  have h1 := IsCriticalDensity.pairing_mul (a := S.a t) (b := S.b t) (ρ := S.ρ t)
    (· ^ n) fun _ ↦ 1
  simp only [mul_one, (S.crit t).norm] at h1
  simp only [ν, h, h1, pow_zero, mul_one]
  rfl

theorem isBigO_inv_g : (S.g⁻¹ * S.g) =O[l] (1 : ι → ℝ) :=
  (isBigO_refl (1 : ι → ℝ) l).congr_left fun t ↦ (inv_mul_cancel₀ (S.g_ne t)).symm

theorem mem_succ_of_inv_g {f : ι → ℝ} (h : S.g⁻¹ * f ∈ S.E M) : f ∈ S.E (M + 1) := by
  convert mul_mem_intExp _ h using 1
  funext t
  exact (mul_inv_cancel_left₀ (S.g_ne t) _).symm

/-- The moments other than the zeroth are multiples of `1/d`. -/
theorem inv_g_mul_ν_mem (h : S.Order M) (n : ℕ) : S.g⁻¹ * S.ν (n + 1) ∈ S.E M := by
  have h1 := pair_mem (K_mem_A h.c (q_mem h.p) (isBigO_one_of_mem_intExp _ h.p)) K_good
    (n + 1) 0 isBigO_inv_g fun i j ↦ by
    rw [← mul_assoc, ← add_assoc]
    exact Subring.mul_mem _ (inv_g_mul_m_mem h.p _) (h.ν _)
  have h2 : S.g⁻¹ * S.ν (n + 1) = S.p * (2 * (S.g⁻¹ * S.m (n + 1)) - (1 - 2 * S.g) *
      (S.g⁻¹ * S.pair (fun x ↦ x.2.1 ^ (n + 1) * x.2.2 ^ 0 * S.K x))) := by
    rw [ν_eq]; ring
  rw [h2]
  have h3 : (2 : ι → ℝ) ∈ S.E M := ofNat_mem _ 2
  exact Subring.mul_mem _ h.p (Subring.sub_mem _ (Subring.mul_mem _ h3 (inv_g_mul_m_mem h.p n))
    (Subring.mul_mem _ (Subring.sub_mem _ (Subring.one_mem _)
      (Subring.mul_mem _ h3 (self_mem_intExp _))) h1))

theorem ν_mem_succ (h : S.Order M) (k : ℕ) : S.ν k ∈ S.E (M + 1) := by
  cases k with
  | zero => rw [ν_zero]; exact Subring.one_mem _
  | succ n => exact mem_succ_of_inv_g (inv_g_mul_ν_mem h n)

variable (S) in
/-- The function `1/z` in the variables of the pairing. -/
noncomputable def J : ι × ℝ × ℝ → ℝ := fun x ↦ (S.c x.1 + 2 * x.2.2)⁻¹

theorem J_good : S.Good S.J := fun t ↦ by
  have hc : Continuous fun x : ℝ × ℝ ↦ S.c t + 2 * x.2 := by fun_prop
  refine hc.continuousOn.inv₀ ?_
  rintro ⟨u, v⟩ ⟨_, hv⟩
  have := (S.crit t).pos
  have := hv.1
  simp only [c] at this ⊢
  linarith

/-- The constraint `∫ ρ(z) / z = 1`. -/
theorem inv_c_eq : S.c⁻¹ = 1 + 2 * S.c⁻¹ * S.pair (fun x ↦ x.2.1 ^ 0 * x.2.2 ^ 1 * S.J x) := by
  funext t
  have hcr := S.crit t
  have ha := hcr.pos
  have hab := hcr.lt.le
  have hc := (S.c_pos t).ne'
  have h1 := IsCriticalDensity.pairing_mul (a := S.a t) (b := S.b t) (ρ := S.ρ t)
    (fun _ ↦ 1) fun v ↦ v * (S.c t + 2 * v)⁻¹
  simp only [mul_one, one_mul, integral_semicircle hcr.lt] at h1
  have h2 : S.pair (fun x ↦ x.2.1 ^ 0 * x.2.2 ^ 1 * S.J x) t =
      ∫ y in S.a t..S.b t, S.ρ t y * (((y - (S.a t + S.b t) / 2) / 2) * y⁻¹) := by
    simp only [pair, J, pow_zero, pow_one, one_mul]
    rw [h1]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [c]
    congr 3; ring
  have hy : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Icc (S.a t) (S.b t)) :=
    continuousOn_id.inv₀ fun y hy ↦ (ha.trans_le hy.1).ne'
  have h3 : ∫ y in S.a t..S.b t, S.ρ t y / y =
      (S.c t)⁻¹ * (∫ y in S.a t..S.b t, S.ρ t y) - 2 * (S.c t)⁻¹ *
        ∫ y in S.a t..S.b t, S.ρ t y * (((y - (S.a t + S.b t) / 2) / 2) * y⁻¹) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hab] at hy
      have hy0 := (ha.trans_le hy.1).ne'
      have e : (S.a t + S.b t) / 2 = S.c t := rfl
      simp only [e]
      field_simp
      ring
    · exact (hcr.continuousOn.const_mul _).intervalIntegrable_of_Icc hab
    · exact (hcr.intervalIntegrable_mul (ContinuousOn.mul (by fun_prop) hy)).const_mul _
  rw [hcr.inv, hcr.norm, ← h2] at h3
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, Pi.ofNat_apply]
  linarith

theorem inv_c_mem_succ (h : S.Order M) : S.c⁻¹ ∈ S.E (M + 1) := by
  have h1 : S.J ∈ S.A M := by
    have h0 := (S.A M).add_mem (snd_mem_A (S := S) (M := M)) snd_mem_A
    convert inv_add_mem_A h.c (isBigO_one_of_mem_intExp _ h.p) h0 (C := 1 / 2) fun x hx ↦ by
      have h2 := (S.abs_le_of_dom hx).2
      exact (abs_add_le _ _).trans (by linarith) using 2
    simp only [J, Pi.add_apply]; ring
  have h2 := pair_mem h1 J_good 0 1 isBigO_inv_g fun i j ↦ by
    rw [mul_left_comm]
    exact Subring.mul_mem _ (m_mem (q_mem h.p) _) (inv_g_mul_ν_mem h _)
  have h3 : S.g⁻¹ * (2 * S.c⁻¹ * S.pair (fun x ↦ x.2.1 ^ 0 * x.2.2 ^ 1 * S.J x)) ∈ S.E M := by
    rw [mul_left_comm]
    exact Subring.mul_mem _ (Subring.mul_mem _ (ofNat_mem _ 2) h.c) h2
  rw [inv_c_eq]
  exact Subring.add_mem _ (Subring.one_mem _) (mem_succ_of_inv_g h3)

variable (S) in
/-- The inverse of `p`. -/
noncomputable def D : ι → ℝ :=
  2 - (1 - 2 * S.g) * S.pair (fun x ↦ x.2.1 ^ 0 * x.2.2 ^ 0 * S.K x)

theorem p_mul_D : S.p * S.D = 1 := by
  have h := ν_eq (S := S) 0
  rw [ν_zero, m_zero, mul_one] at h
  exact h.symm

theorem D_ne (t : ι) : S.D t ≠ 0 := by
  have h := congrFun (p_mul_D (S := S)) t
  exact right_ne_zero_of_mul_eq_one h

theorem p_eq : S.p = S.D⁻¹ := by
  funext t
  exact eq_inv_of_mul_eq_one_left (congrFun (p_mul_D (S := S)) t)

theorem tendsto_D : Tendsto S.D l (𝓝 1) := by
  have h1 : Tendsto S.K S.filt (𝓝 1) := by
    have hc := S.tendsto_c.comp S.tendsto_fst
    have hu := S.tendsto_fst_snd
    have hv := S.tendsto_snd_snd
    have hq := S.tendsto_q.comp S.tendsto_fst
    have h2 := (((hc.add hu).add hv).inv₀ (by norm_num)).mul
      ((((hc.add hv).pow 2).sub (hq.const_mul 4)).sqrt.inv₀ (by norm_num))
    norm_num at h2
    exact h2
  have h2 := S.tendsto_pair (F := S.K - 1)
    ((h1.sub_const 1).trans (by simp))
  have h3 : S.pair S.K = S.pair (S.K - 1) + 1 := by
    have h4 : S.pair (1 : ι × ℝ × ℝ → ℝ) = 1 := by
      have := S.pair_monomial 1 0 0
      rw [m_zero, ν_zero] at this
      convert this using 1
      · congr 1; funext x; simp
      · simp
    rw [← h4, ← S.pair_add (fun t ↦ (K_good t).sub continuousOn_const)
      (fun t ↦ continuousOn_const), sub_add_cancel]
  have h5 : Tendsto (S.pair S.K) l (𝓝 1) := by
    rw [h3]; exact (h2.add_const 1).trans (by simp)
  have h6 := ((S.tendsto_g.const_mul 2).const_sub 1).mul h5 |>.const_sub 2
  norm_num at h6
  convert h6 using 1
  funext t
  simp [D]

theorem p_mem_succ (h : S.Order M) : S.p ∈ S.E (M + 1) := by
  have hc := inv_c_mem_succ h
  have hν := ν_mem_succ h
  have hq : S.q ∈ S.E (M + 1) := by rw [q_eq]; exact mul_mem_intExp _ h.p
  have h1 := pair_mem (K_mem_A hc hq (isBigO_one_of_mem_intExp _ h.p)) K_good 0 0
    (w := 1) (((S.tendsto_g.isBigO_one ℝ)).congr (fun _ ↦ (one_mul _).symm) fun _ ↦ rfl)
    fun i j ↦ by
      rw [one_mul]
      exact Subring.mul_mem _ (m_mem hq _) (hν _)
  rw [one_mul] at h1
  have h2 : (2 : ι → ℝ) ∈ S.E (M + 1) := ofNat_mem _ 2
  have h3 : S.D ∈ S.E (M + 1) := Subring.sub_mem _ h2 (Subring.mul_mem _
    (Subring.sub_mem _ (Subring.one_mem _) (Subring.mul_mem _ h2 (self_mem_intExp _))) h1)
  rw [p_eq]
  exact inv_mem_intExp _ h3 tendsto_D D_ne

variable (S) in
/-- All quantities have integer expansions of every order. -/
theorem order (M : ℕ) : S.Order M := by
  induction M with
  | zero =>
    refine ⟨mem_intExp_zero _ ?_, mem_intExp_zero _ ?_, fun k ↦ mem_intExp_zero _ ?_⟩
    · exact (S.tendsto_c.inv₀ one_ne_zero).isBigO_one ℝ
    · rw [p_eq]
      exact (tendsto_D.inv₀ one_ne_zero).isBigO_one ℝ
    · have h1 := S.pair_monomial 1 0 k
      rw [m_zero, one_mul, one_mul] at h1
      rw [← h1]
      refine S.isBigO_pair (w := 1) (((S.tendsto_snd_snd.isBigO_one ℝ).pow k).congr
        (fun x ↦ ?_) fun _ ↦ one_pow k)
      simp
  | succ M h => exact ⟨inv_c_mem_succ h, p_mem_succ h, ν_mem_succ h⟩

variable (S) in
theorem c_mem (M : ℕ) : S.c ∈ S.E M := by
  have h := inv_mem_intExp _ (S.order M).c
    ((S.tendsto_c.inv₀ one_ne_zero).trans (by simp))
    fun t ↦ inv_ne_zero (S.c_pos t).ne'
  rwa [inv_inv] at h

end CriticalFamily

/-! ### The expansion of the endpoints -/

/-- The critical densities with `d > 0`, as one family. -/
def CritIndex : Type :=
  {x : ℝ × ℝ × ℝ × (ℝ → ℝ) // 0 < x.1 ∧ IsCriticalDensity x.1 x.2.1 x.2.2.1 x.2.2.2}

/-- The limit `d → ∞`, `b - a → 0` in the family of all critical densities. -/
def critFilter : Filter CritIndex :=
  comap (fun x ↦ x.1.1) atTop ⊓ comap (fun x ↦ x.1.2.2.1 - x.1.2.1) (𝓝 0)

/-- The family of all critical densities. -/
def univFamily : CriticalFamily critFilter where
  d x := x.1.1
  a x := x.1.2.1
  b x := x.1.2.2.1
  ρ x := x.1.2.2.2
  pos x := x.2.1
  crit x := x.2.2
  tendsto_d := tendsto_comap.mono_left inf_le_left
  tendsto_width := tendsto_comap.mono_left inf_le_right

/-- **The coefficients of the `1/d` expansion at criticality are integers, to all orders.**
There are integer sequences `C`, `D` such that for every order `M` the critical densities with
`d` large and `b - a` small satisfy `(a + b)/2 = ∑_{n < M} C n / d ^ n + O(d ^ {-M})` and
`a b = ∑_{n < M} D n / d ^ n + O(d ^ {-M})`. Moreover `D n` is congruent modulo `16` to the
coefficient of `((a + b)/2)²`.

hep-lat/9609003, after `β_c d = 1`, and hep-th/9508015, Section "Simplicial models at
criticality", find the coefficients numerically to be integers through order `d ^ {-8}`. -/
theorem exists_integer_expansion : ∃ C D : ℕ → ℤ,
    (∀ n, (16 : ℤ) ∣ D n - ∑ x ∈ Finset.antidiagonal n, C x.1 * C x.2) ∧
    ∀ M, ∃ A δ d₀ : ℝ, 0 < δ ∧ ∀ (d a b : ℝ) (ρ : ℝ → ℝ), IsCriticalDensity d a b ρ → d₀ ≤ d →
      b - a ≤ δ →
      |(a + b) / 2 - ∑ n ∈ Finset.range M, C n / d ^ n| ≤ A / d ^ M ∧
      |a * b - ∑ n ∈ Finset.range M, D n / d ^ n| ≤ A / d ^ M := by
  set S := univFamily
  obtain ⟨C, hC⟩ := exists_coeff S.tendsto_g S.g_ne S.c_mem
  obtain ⟨P, hP⟩ := exists_coeff S.tendsto_g S.g_ne
    fun M ↦ Subring.mul_mem _ (self_mem_intExp _) (S.order M).p
  have hD := (HasIntExpansion.mul S.tendsto_g hC hC).sub_const_mul 16 hP
  refine ⟨C, fun n ↦ (∑ x ∈ Finset.antidiagonal n, C x.1 * C x.2) - 16 * P n,
    fun n ↦ ⟨-P n, by ring⟩, fun M ↦ ?_⟩
  obtain ⟨A₁, h1⟩ := (hC M).bound
  obtain ⟨A₂, h2⟩ := (hD M).bound
  obtain ⟨s, hs, s', hs', h3⟩ := Filter.eventually_inf.1 (h1.and h2)
  rw [Filter.mem_comap] at hs hs'
  obtain ⟨u, hu, hus⟩ := hs
  obtain ⟨v, hv, hvs⟩ := hs'
  obtain ⟨d₀, hd₀⟩ := Filter.mem_atTop_sets.1 hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hv
  refine ⟨max A₁ A₂, δ / 2, max d₀ 1, half_pos hδ, fun d a b ρ hcr hd hab ↦ ?_⟩
  have hd0 : 0 < d := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hd)
  let x : CritIndex := ⟨(d, a, b, ρ), hd0, hcr⟩
  have hx := h3 x ⟨hus (hd₀ _ ((le_max_left _ _).trans hd)), hvs (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hcr.lt)]
    linarith))⟩
  have hg : S.g x = d⁻¹ := rfl
  have hc : S.c x = (a + b) / 2 := rfl
  have hq : d⁻¹ * S.p x = (b - a) ^ 2 / 64 := (congrFun S.q_eq x).symm
  have e : ∀ (k : ℝ) (n : ℕ), k * d⁻¹ ^ n = k / d ^ n := fun k n ↦ by
    rw [inv_pow, div_eq_mul_inv]
  have hp : (0 : ℝ) < d ^ M := pow_pos hd0 M
  simp only [Real.norm_eq_abs, Pi.mul_apply, hg, hc, hq, e, abs_pow, abs_inv,
    abs_of_pos hd0] at hx
  constructor
  · exact hx.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)
  · have hab' : (a + b) / 2 * ((a + b) / 2) - ((16 : ℤ) : ℝ) * ((b - a) ^ 2 / 64) = a * b := by
      push_cast; ring
    rw [hab'] at hx
    exact hx.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hp.le)

/-- A function of `d` has at most one asymptotic expansion in powers of `1/d`. -/
theorem eq_zero_of_expansion {e : ℕ → ℝ}
    (h : ∀ M, ∃ A d₀ : ℝ, ∀ d, d₀ ≤ d → |∑ n ∈ Finset.range M, e n / d ^ n| ≤ A / d ^ M) (n : ℕ) :
    e n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨A, d₀, hA⟩ := h (n + 1)
    have h1 : ∀ᶠ d : ℝ in atTop, |e n| ≤ A / d := by
      filter_upwards [eventually_ge_atTop d₀, eventually_gt_atTop 0] with d hd hd0
      have h2 := hA d hd
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [ih k (Finset.mem_range.1 hk), zero_div], zero_add, abs_div,
        abs_of_pos (pow_pos hd0 n), pow_succ, ← div_div, div_right_comm] at h2
      exact (div_le_div_iff_of_pos_right (pow_pos hd0 n)).1 h2
    have h3 := ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id) h1
    exact abs_nonpos_iff.1 h3

/-- **The source's statement**: if `(a + b)/2` and `a b` have expansions in powers of `1/d` with
real coefficients at criticality, these coefficients are integers. -/
theorem integer_of_expansion {C D : ℕ → ℝ}
    (h : ∀ M, ∃ A δ d₀ : ℝ, 0 < δ ∧ ∀ (d a b : ℝ) (ρ : ℝ → ℝ), IsCriticalDensity d a b ρ →
      d₀ ≤ d → b - a ≤ δ →
      |(a + b) / 2 - ∑ n ∈ Finset.range M, C n / d ^ n| ≤ A / d ^ M ∧
      |a * b - ∑ n ∈ Finset.range M, D n / d ^ n| ≤ A / d ^ M) (n : ℕ) :
    (∃ k : ℤ, C n = k) ∧ ∃ k : ℤ, D n = k := by
  obtain ⟨C', D', -, h'⟩ := exists_integer_expansion
  have key : ∀ M, ∃ A d₀ : ℝ, ∀ d, d₀ ≤ d →
      |∑ n ∈ Finset.range M, (C n - C' n) / d ^ n| ≤ A / d ^ M ∧
      |∑ n ∈ Finset.range M, (D n - D' n) / d ^ n| ≤ A / d ^ M := by
    intro M
    obtain ⟨A, δ, d₀, hδ, h1⟩ := h M
    obtain ⟨A', δ', d₀', hδ', h2⟩ := h' M
    have hm : 0 < min δ δ' := lt_min hδ hδ'
    refine ⟨A' + A, max (max d₀ d₀') (max (400000 ^ 2) ((32 / min δ δ') ^ 2)), fun d hd ↦ ?_⟩
    simp only [max_le_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hd3, hd4⟩ := hd
    obtain ⟨a, b, ρ, hcr, hab⟩ := exists_isCriticalDensity_of_le hd3
    have hs0 : 0 < √d := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) hd3)
    have hw : 32 / √d ≤ min δ δ' := by
      have := Real.le_sqrt_of_sq_le hd4
      rw [div_le_iff₀ hm] at this
      rw [div_le_iff₀ hs0]
      linarith
    have h3 := h1 d a b ρ hcr hd1 (hab.trans (hw.trans (min_le_left _ _)))
    have h4 := h2 d a b ρ hcr hd2 (hab.trans (hw.trans (min_le_right _ _)))
    constructor
    · rw [show ∑ n ∈ Finset.range M, (C n - C' n) / d ^ n =
        ((a + b) / 2 - ∑ n ∈ Finset.range M, C' n / d ^ n) -
          ((a + b) / 2 - ∑ n ∈ Finset.range M, C n / d ^ n) by
        simp only [sub_div, Finset.sum_sub_distrib]; ring, add_div A' A]
      exact (abs_sub _ _).trans (add_le_add h4.1 h3.1)
    · rw [show ∑ n ∈ Finset.range M, (D n - D' n) / d ^ n =
        (a * b - ∑ n ∈ Finset.range M, D' n / d ^ n) -
          (a * b - ∑ n ∈ Finset.range M, D n / d ^ n) by
        simp only [sub_div, Finset.sum_sub_distrib]; ring, add_div A' A]
      exact (abs_sub _ _).trans (add_le_add h4.2 h3.2)
  constructor
  · refine ⟨C' n, sub_eq_zero.1 (eq_zero_of_expansion (e := fun n ↦ C n - C' n) (fun M ↦ ?_) n)⟩
    obtain ⟨A, d₀, hA⟩ := key M
    exact ⟨A, d₀, fun d hd ↦ (hA d hd).1⟩
  · refine ⟨D' n, sub_eq_zero.1 (eq_zero_of_expansion (e := fun n ↦ D n - D' n) (fun M ↦ ?_) n)⟩
    obtain ⟨A, d₀, hA⟩ := key M
    exact ⟨A, d₀, fun d hd ↦ (hA d hd).2⟩

/-- **An error in the source's fit.** hep-th/9508015, Section "Simplicial models at
criticality", gives `1, 2, 2, 0, -6, -20, -48, -92` as the first coefficients of `(a + b)/2` and
`-694` as the coefficient of `d ^ {-7}` of `a b`. By the congruence modulo `16` of
`exists_integer_expansion` these exclude each other. The value from the exact recursion is `-696`
(`scripts/numerics/check_simplicial_expansion.py`). -/
theorem coeff_seven_ne {C D : ℕ → ℤ}
    (h : ∀ n, (16 : ℤ) ∣ D n - ∑ x ∈ Finset.antidiagonal n, C x.1 * C x.2)
    (h0 : C 0 = 1) (h1 : C 1 = 2) (h2 : C 2 = 2) (h3 : C 3 = 0) (h4 : C 4 = -6) (h5 : C 5 = -20)
    (h6 : C 6 = -48) (h7 : C 7 = -92) : D 7 ≠ -694 := by
  intro hD
  have := h 7
  simp [Finset.antidiagonal, h0, h1, h2, h3, h4, h5, h6, h7, hD] at this

end LGT.OneLink
