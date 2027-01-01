/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.BlockNorm
import QICLean.Analysis.FixedPoint.CompactConvexFixedPoint
import QICLean.ManyBody.Dynamics.Interaction

/-!
# The cluster equation of a perturbed product vacuum

Let `H = Σ_e ε_e + Σ_p V_p` on a system of finitely many sites, with one-site energies `ε_e ≥ 0`
that vanish exactly on the vacuum state of the site and are at least `Δ` elsewhere, and terms
`V_p` supported on at most `k` sites, at most `d` of them at any site, of norm at most
`v`. An eigenvector is sought in the form `e^T |o⟩`, with `T` a combination of creation operators
without the vacuum component. Since `Σ_e ε_e` is a derivation of the algebra of excitations, the
eigenvalue equation is the fixed-point equation

`ε(x) T(x) = - ⟨x| e^{-T} (Σ_p V_p) e^T |o⟩` for `x ≠ o`.

In `e^{-T} V_p e^T` only the part of `T` that is excited on the support of `V_p` remains. With the
norm `sup_e Σ_{I ∋ e} |I| ‖P_I T‖_p`, `P_I T` the part of `T` on the configurations whose excited
sites are exactly `I`, this shows that the right side maps a ball into itself when
`2 e v d (k + 1) ≤ Δ`, whatever the number of sites and the number of states of a site, and
Brouwer's theorem gives a solution. Here `v` is a bound for the terms in the block norm
`Σ_I ‖P_I f‖_p` (`LGTLean/Reduction/ProductVacuum/BlockNorm.lean`). The argument is the same for
all `p`: for `p = 1` the bound follows from column sums, for `p = 2` from operator norms
(`LGTLean/Reduction/ProductVacuum/OperatorNorm.lean`). It uses only the properties
`LGT.ProductVacuum.IsExcitationNorm` of the norm of the blocks
(`LGT.ProductVacuum.IsWeakCoupling.excSiteNorm_clusterStep_le`), which hold for the trace norm
across a cut as well.

**Fermions.** The terms may be local for an exchange factor `σ` instead of supported on their sites
(`LGT.ProductVacuum.IsLocal`), as the even operators of fermions, with their Jordan–Wigner strings.
Then `T` is sought among the functions on central configurations, for fermions those of even total
parity, whose creation operators commute with all others. The estimates see absolute values only and
do not change.

If the terms preserve a charge `q`, additive over disjoint excitations, the solution can be taken
neutral: `T(x) = 0` unless `q(x) = 0`.

The method is the one of the theory of weak perturbations of product ground states, D. Yarotsky,
arXiv:math-ph/0412040 and J. Stat. Phys. 118 (2005) 119; the argument here is a variant for a
finite system, not a transcription. This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.energy` — the sum of the one-site energies.
* `LGT.ProductVacuum.IsWeakPerturbationIn` — the hypotheses on the energies and on the terms, with
  a bound of the terms in a block norm; `LGT.ProductVacuum.IsWeakPerturbation` — the case of a
  bound of the column sums.
* `LGT.ProductVacuum.clusterStep` — the map whose fixed points solve the equation.
* `LGT.ProductVacuum.siteNorm` — the weight of `T` at a site.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.exists_cluster_solution_mem` — the cluster equation has a
  solution of small norm in every subspace that it preserves, uniformly in the number of sites and
  of states.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X)

/-! ### Weights of a function of the configuration -/

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The sum of one-site energies. -/
def energy (ε : ∀ e, X e → ℝ) (x : Config X) : ℝ :=
  ∑ e, ε e (x e)

omit [∀ e, Fintype (X e)] in
/-- The part of `T` on the configurations excited somewhere in `s`. -/
def near (s : Finset E) (T : Config X → ℂ) : Config X → ℂ :=
  weigh o (fun I ↦ if ∃ e ∈ s, e ∈ I then 1 else 0) T

omit [∀ e, Fintype (X e)] in
theorem near_apply (s : Finset E) (T : Config X → ℂ) (x : Config X) :
    near o s T x = if ∃ e ∈ s, x e ≠ o e then T x else 0 := by
  simp only [near, weigh, mem_excited]
  split_ifs <;> simp

variable {o} {σ : ExchangeFactor o}

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem _root_.LGT.ProductVacuum.ExchangeFactor.IsCentralFun.weigh {T : Config X → ℂ}
    (hT : σ.IsCentralFun T) (w : Finset E → ℝ) : σ.IsCentralFun (weigh o w T) :=
  hT.mono fun _ hx ↦ right_ne_zero_of_mul hx

/-- Exponentiating a creation operator with no vacuum term preserves the
coefficient of the vacuum. -/
theorem exp_creation_apply_vacuum {T : Config X → ℂ} (hT0 : T o = 0) (f : L1 (Config X)) :
    NormedSpace.exp (creation σ T) f o = f o := by
  have h1 : diag (fun x ↦ if x = o then 1 else 0) * creation σ T = 0 := by
    refine ext_ket fun y ↦ ?_
    rw [mul_apply_eq_comp, creation_ket, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = o
    · rw [hx, hT0, zero_smul, map_zero]
    · rw [map_smul, create_ket]
      split_ifs with hxy
      · rw [map_smul, diag_ket, ite_eq_right, zero_smul, smul_zero, smul_zero]
        intro hj
        refine hx (funext fun e ↦ ?_)
        by_contra he
        have := congrFun hj e
        rw [join, ite_eq_right he] at this
        exact he this
      · rw [map_zero, smul_zero]
  have h2 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B f o)
    (mul_exp_of_mul_eq_zero h1)
  simpa [mul_apply_eq_comp] using h2

/-- **Only the part of `T` near the support contributes** to `e^{-T} A e^T`. -/
theorem conjExp_creation_eq {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : IsLocal σ s A) {T : Config X → ℂ} (hTc : σ.IsCentralFun T) :
    conjExp (creation σ T) (ofMatrix A) = conjExp (creation σ (near o s T)) (ofMatrix A) := by
  have hT : T = near o s T + fun x ↦ if ∃ e ∈ s, x e ≠ o e then 0 else T x := by
    funext x
    simp only [near_apply, Pi.add_apply]
    split_ifs <;> simp
  conv_lhs => rw [hT, creation_add]
  refine conjExp_add_of_commute (commute_creation (hTc.weigh _) _) (hA.commute_creation ?_)
  intro x hx e he
  by_contra h
  exact hx (ite_eq_left ⟨e, he, h⟩)

/-- The trivial exchange factor: only the part of `T` near the support of `A` contributes to
`e^{-T} A e^T`. -/
theorem conjExp_creation_trivial_eq {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : A ∈ supportedOperators X s) (T : Config X → ℂ) :
    conjExp (creation (.trivial o) T) (ofMatrix A) =
      conjExp (creation (.trivial o) (near o s T)) (ofMatrix A) :=
  conjExp_creation_eq (isLocal_of_mem_supportedOperators hA)
    (ExchangeFactor.isCentralFun_trivial T)

section ExcNorm

variable (ν : Seminorm ℂ (L1 (Config X))) (o)

/-- The weight of `T` at the site `e` for a seminorm `ν`: `Σ_{I ∋ e} |I| ν(P_I T)`. -/
def excSiteNorm (T : Config X → ℂ) (e : E) : ℝ :=
  excNorm ν o (weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) T)

variable {ν} in
/-- The coefficient at a configuration excited at `e` is bounded by the weight at `e`. -/
theorem norm_le_excSiteNorm {o : Config X} {σ : ExchangeFactor o} (h : IsExcitationNorm σ ν)
    (T : Config X → ℂ) {e : E} {x : Config X} (hx : x e ≠ o e) : ‖T x‖ ≤ excSiteNorm o ν T e := by
  have h1 : (1 : ℝ) ≤ (excited o x).card := by
    exact_mod_cast one_le_card_excited o fun h ↦ hx (congrFun h e)
  refine le_trans ?_ (h.norm_apply_le _ x)
  rw [weigh, ite_eq_left ((mem_excited o).mpr hx), norm_mul, Complex.norm_real, Real.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- The part of `T` excited in `s` has norm at most the sum of the weights at the sites of `s`. -/
theorem excNorm_near_le (s : Finset E) (T : Config X → ℂ) :
    excNorm ν o (near o s T) ≤ ∑ e ∈ s, excSiteNorm o ν T e := by
  simp only [excSiteNorm]
  have hnn : ∀ (e : E) (I : Finset E), (0 : ℝ) ≤ if e ∈ I then (I.card : ℝ) else 0 :=
    fun e I ↦ by split_ifs <;> positivity
  rw [sum_excNorm_weigh ν o s hnn]
  refine excNorm_weigh_mono ν o (fun I ↦ by split_ifs <;> norm_num) (fun I ↦ ?_) T
  split_ifs with h
  · obtain ⟨e, he, heI⟩ := h
    have h1 : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.mpr ⟨e, heI⟩
    have h2 := Finset.single_le_sum (f := fun e ↦ if e ∈ I then (I.card : ℝ) else 0)
      (fun e _ ↦ hnn e I) he
    rw [ite_eq_left heI] at h2
    exact h1.trans h2
  · exact Finset.sum_nonneg fun e _ ↦ hnn e I

variable {ν o}

/-- The norm of `e^{-T} A e^T |o⟩` for `A` supported on `s`, when the part of `T` near `s` has norm
at most `1/2`. -/
theorem IsExcitationNorm.excNorm_conjExp_creation_vacuum_le (h : IsExcitationNorm σ ν)
    {A : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hA : IsLocal σ s A) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ f, excSeminorm ν o (ofMatrix A f) ≤ v * excSeminorm ν o f)
    {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (hT : excNorm ν o (near o s T) ≤ 1 / 2) :
    excNorm ν o (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (ket o))) ≤ v * Real.exp 1 := by
  rw [conjExp_creation_eq hA hTc]
  refine (excNorm_conjExp_le ν o (excNorm_nonneg ν o _) hv0
    (h.excNorm_creation_le (T := near o s T) (hTc.weigh _)) hv (ket o)).trans ?_
  refine (mul_le_of_le_one_right (by positivity) h.excNorm_ket_le).trans ?_
  gcongr
  linarith

/-- **The excitation of a site by a term elsewhere, for any vector**: for `A` supported on `s`, a
site
`e` outside `s` and a function `f` that vanishes on the configurations excited at `e`, the weight of
`e^{-T} A e^T f` on the configurations excited at `e` is at most `2 e v ‖f‖` times the weight of the
part of `T` that is excited both at `e` and in `s`. -/
theorem IsExcitationNorm.excNorm_conjExp_creation_apply_le (h : IsExcitationNorm σ ν)
    {A : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hA : IsLocal σ s A) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ f, excSeminorm ν o (ofMatrix A f) ≤ v * excSeminorm ν o f)
    {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (hT : excNorm ν o (near o s T) ≤ 1 / 2)
    {e : E} (he : e ∉ s) {f : L1 (Config X)} (hf : ∀ x, x e ≠ o e → f x = 0) :
    excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) f))) ≤
      2 * v * Real.exp 1 *
        excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T)) *
          excNorm ν o (WithLp.ofLp f) := by
  set a : Config X → ℂ := weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T) with ha
  set b : Config X → ℂ := weigh o (fun I ↦ if e ∈ I then 0 else 1) (near o s T) with hb
  have hw : ∀ I : Finset E, ((if e ∈ I then 1 else 0 : ℝ) + if e ∈ I then 0 else 1) = 1 :=
    fun I ↦ by split_ifs <;> norm_num
  have hab : near o s T = a + b := by
    funext x
    simp only [ha, hb, weigh, Pi.add_apply]
    split_ifs <;> simp
  have hsum : excNorm ν o a + excNorm ν o b = excNorm ν o (near o s T) := by
    rw [ha, hb, excNorm_weigh_add ν o (fun I ↦ by split_ifs <;> norm_num)
      fun I ↦ by split_ifs <;> norm_num]
    simp only [hw]
    congr 1
    funext x
    simp [weigh]
  -- The conjugation by the part not excited at `e` leaves the site `e` in the vacuum.
  set P := diag (Ω := Config X) fun x ↦ if x e ≠ o e then 1 else 0 with hP
  have hcomm : Commute (conjExp (creation σ b) (ofMatrix A)) P := by
    refine commute_conjExp (commute_creation_diag σ fun x hx y _ ↦ ?_) ?_
    · have hxe : x e = o e := by
        by_contra h
        exact hx (by rw [hb, weigh, ite_eq_left ((mem_excited o).mpr h), Complex.ofReal_zero,
          zero_mul])
      simp [join, hxe]
    · refine ext_ket fun y ↦ ?_
      ext w
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hP, diag_ket, map_smul, diag_apply,
        PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
      by_cases h : A w y = 0
      · rw [h, mul_zero, mul_zero]
      · have h1 := hA.excited_iff w y h e he
        simp only [ne_eq, h1]
  have hzero : ∀ x : Config X, x e ≠ o e →
      conjExp (creation σ b) (ofMatrix A) f x = 0 := by
    intro x hx
    have h := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B f x) hcomm.eq
    have h2 : P f = 0 := by
      ext y
      rw [hP, diag_apply, PiLp.zero_apply]
      split_ifs with hy
      · rw [hf y hy, mul_zero]
      · exact zero_mul _
    simp only [mul_apply_eq_comp, h2, map_zero, PiLp.zero_apply] at h
    simpa [hP, hx] using h.symm
  have hac : σ.IsCentralFun a := (hTc.weigh _).weigh _
  have ha0 := excNorm_nonneg ν o a
  have hbd := excNorm_conjExp_sub_le ν o (commute_creation hac b) ha0 (excNorm_nonneg ν o b) hv0
    (h.excNorm_creation_le hac) (h.excNorm_creation_le (T := b) ((hTc.weigh _).weigh _)) hv f
  rw [conjExp_creation_eq hA hTc, hab, creation_add]
  have h1 : weigh o (fun I ↦ if e ∈ I then 1 else 0) (WithLp.ofLp
      (conjExp (creation σ a + creation σ b) (ofMatrix A) f)) =
      weigh o (fun I ↦ if e ∈ I then 1 else 0) (WithLp.ofLp
        ((conjExp (creation σ a + creation σ b) (ofMatrix A) -
          conjExp (creation σ b) (ofMatrix A)) f)) := by
    funext x
    rw [weigh, weigh]
    by_cases hx : e ∈ excited o x
    · rw [sub_apply, PiLp.sub_apply, hzero x ((mem_excited o).mp hx), sub_zero]
    · simp [hx]
  rw [h1]
  calc _ ≤ excNorm ν o (WithLp.ofLp ((conjExp (creation σ a + creation σ b) (ofMatrix A) -
          conjExp (creation σ b) (ofMatrix A)) f)) :=
        excNorm_weigh_le ν o (fun I ↦ by split_ifs <;> norm_num)
          (fun I ↦ by split_ifs <;> norm_num) _
    _ ≤ _ := hbd
    _ ≤ 2 * excNorm ν o a * v * Real.exp 1 * excNorm ν o (WithLp.ofLp f) := by
        have h2 := excNorm_nonneg ν o (WithLp.ofLp f)
        rw [excSeminorm_apply]
        gcongr
        linarith
    _ = _ := by ring

/-- **The excitation of a site by a term elsewhere**: for `A` supported on `s` and a site `e`
outside `s`, the weight of `e^{-T} A e^T |o⟩` on the configurations excited at `e` is at most
`2 e v` times the weight of the part of `T` that is excited both at `e` and in `s`. -/
theorem IsExcitationNorm.excNorm_conjExp_creation_le (h : IsExcitationNorm σ ν)
    {A : Matrix (Config X) (Config X) ℂ} {s : Finset E} (hA : IsLocal σ s A) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ f, excSeminorm ν o (ofMatrix A f) ≤ v * excSeminorm ν o f)
    {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (hT : excNorm ν o (near o s T) ≤ 1 / 2)
    {e : E} (he : e ∉ s) :
    excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (ket o)))) ≤
      2 * v * Real.exp 1 *
        excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T)) := by
  refine (h.excNorm_conjExp_creation_apply_le hA hv0 hv hTc hT he (f := ket o) fun x hx ↦ ?_).trans
    (mul_le_of_le_one_right ?_ h.excNorm_ket_le)
  · rw [ket_apply, ite_eq_right fun h ↦ hx (congrFun h e)]
  · have := excNorm_nonneg ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T))
    positivity

end ExcNorm

section Norm

variable (o) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The weight of `T` at the site `e`: the block norm of `|supp x| T(x)` on the configurations `x`
excited at `e`, that is `Σ_{I ∋ e} |I| ‖P_I T‖_p`. -/
def siteNorm (T : Config X → ℂ) (e : E) : ℝ :=
  blockNorm p o (weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) T)

/-- The coefficient at a configuration excited at `e` is bounded by the weight at `e`. -/
theorem norm_le_siteNorm (T : Config X → ℂ) {e : E} {x : Config X} (hx : x e ≠ o e) :
    ‖T x‖ ≤ siteNorm o p T e :=
  norm_le_excSiteNorm (isExcitationNorm_lpSeminorm p (.trivial o)) T hx

/-- The part of `T` excited in `s` has norm at most the sum of the weights at the sites of `s`. -/
theorem blockNorm_near_le (s : Finset E) (T : Config X → ℂ) :
    blockNorm p o (near o s T) ≤ ∑ e ∈ s, siteNorm o p T e :=
  excNorm_near_le o _ s T

/-- The norm of `e^{-T} A e^T` for `A` supported on `s`, when the part of `T` near `s` has norm at
most `1/2`. -/
theorem norm_conjExp_creation_le {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : IsLocal σ s A) {v : ℝ} (hv : blockOpNorm p o (ofMatrix A) ≤ v)
    {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (hT : blockNorm p o (near o s T) ≤ 1 / 2) :
    blockOpNorm p o (conjExp (creation σ T) (ofMatrix A)) ≤ v * Real.exp 1 := by
  rw [conjExp_creation_eq hA hTc]
  refine (blockOpNorm_conjExp_le p o _ _).trans ?_
  have h := (blockOpNorm_creation_le p σ (near o s T)).trans hT
  have h0 : 0 ≤ v := (blockOpNorm_nonneg p o _).trans hv
  gcongr
  linarith

/-- **The excitation of a site by a term elsewhere**: for `A` supported on `s` and a site `e`
outside `s`, the weight of `e^{-T} A e^T |o⟩` on the configurations excited at `e` is at most
`2 e v` times the weight of the part of `T` that is excited both at `e` and in `s`. -/
theorem blockNorm_conjExp_creation_le {A : Matrix (Config X) (Config X) ℂ} {s : Finset E}
    (hA : IsLocal σ s A) {v : ℝ} (hv : blockOpNorm p o (ofMatrix A) ≤ v)
    {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (hT : blockNorm p o (near o s T) ≤ 1 / 2)
    {e : E} (he : e ∉ s) :
    blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (ket o)))) ≤
      2 * v * Real.exp 1 *
        blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o s T)) :=
  (isExcitationNorm_lpSeminorm p σ).excNorm_conjExp_creation_le hA
    ((blockOpNorm_nonneg p o _).trans hv) (fun f ↦ (blockNorm_apply_le p o _ f).trans
      (mul_le_mul_of_nonneg_right hv (blockNorm_nonneg p o _))) hTc hT he

end Norm

/-! ### Charges -/

section Charge

variable (o) {Q : Type*} [AddCommGroup Q] {q : Config X → Q}

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
/-- An additive charge vanishes on the vacuum. -/
theorem charge_vacuum (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y) : q o = 0 := by
  have h := hq o o fun _ ↦ Or.inl rfl
  rwa [join_vacuum, left_eq_add] at h

variable {o} (σ) in
/-- The creation of neutral excitations commutes with every function of the charge. -/
theorem commute_creation_charge (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    {T : Config X → ℂ} (hT : ∀ x, q x ≠ 0 → T x = 0) (f : Q → ℂ) :
    Commute (creation σ T) (diag fun x ↦ f (q x)) :=
  commute_creation_diag σ fun x hx y hxy ↦ by
    rw [hq x y hxy, not_not.mp fun h ↦ hx (hT x h), zero_add]

omit o [AddCommGroup Q] in
/-- A matrix that preserves the charge commutes with every function of the charge. -/
theorem commute_ofMatrix_charge {A : Matrix (Config X) (Config X) ℂ}
    (hA : ∀ x y, A x y ≠ 0 → q x = q y) (f : Q → ℂ) :
    Commute (ofMatrix A) (diag fun x ↦ f (q x)) := by
  refine ext_ket fun y ↦ ?_
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul, diag_apply, PiLp.smul_apply,
    ofMatrix_ket_apply, smul_eq_mul]
  by_cases h : A x y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hA x y h]

end Charge

/-! ### Weak perturbations -/

variable (o) {ι : Type*} [Fintype ι] {S : ι → Finset E}

/-- **One-site energies with a gap and a weak coupling**: energies that vanish on the vacuum state
of the site and are at least `Δ > 0` on the others, and supports of at most `k` sites, at most `d`
of them at any site, with a bound `v` for the terms such that `2 e v d (k + 1) ≤ Δ`. The condition
does not involve the number of sites, the number of states of a site, or the number of terms. The
norm in which `v` bounds the terms is specified in `LGT.ProductVacuum.IsWeakPerturbationIn` and the
structures that imply it. -/
structure IsWeakCoupling (ε : ∀ e, X e → ℝ) (S : ι → Finset E) (Δ v : ℝ) (k d : ℕ) : Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states of a site have energy at least `Δ`. -/
  le_energy : ∀ e a, a ≠ o e → Δ ≤ ε e a
  /-- The gap of a site is positive. -/
  gap_pos : 0 < Δ
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ p, (S p).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d
  /-- The bound on the terms is not negative. -/
  nonneg : 0 ≤ v
  /-- The perturbation is weak. -/
  weak : 2 * Real.exp 1 * v * d * (k + 1) ≤ Δ

variable {o} in
/-- **A weak perturbation of a product vacuum in a block norm**: the perturbation is the sum of
matrices `A i` that are local on the sets `S i` for the exchange factor `σ`
(`LGT.ProductVacuum.IsLocal`) and have norm at most `v` as operators on the functions of the
configuration with the norm `Σ_I ‖P_I f‖_p`, and `2 e v d (k + 1) ≤ Δ`. The proof of the gap uses
these properties of the terms only. The bound of the norms holds for
`p = 1` and column sums at most `v` (`LGT.ProductVacuum.IsWeakPerturbation`), and for `p = 2` and
operator norms at most `2^{-k/2} v` (`LGT.ProductVacuum.IsWeakPerturbationL2`). -/
structure IsWeakPerturbationIn (σ : ExchangeFactor o) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ∀ e, X e → ℝ)
    (S : ι → Finset E) (A : ι → Matrix (Config X) (Config X) ℂ) (Δ v : ℝ) (k d : ℕ) : Prop
    extends IsWeakCoupling o ε S Δ v k d where
  /-- The terms are local. -/
  isLocal : ∀ i, IsLocal σ (S i) (A i)
  /-- The terms have norm at most `v`. -/
  term_le : ∀ i (f : Config X → ℂ), blockNorm p o (A i *ᵥ f) ≤ v * blockNorm p o f

/-- **A weak perturbation of a product vacuum**: one-site energies that vanish on the vacuum
state of the site and are at least `Δ > 0` on the others, and an interaction whose terms are
supported on at most `k` sites, at most `d` of them at any site, with column sums at most `v`,
such that `2 e v d (k + 1) ≤ Δ`. The condition does not involve the number of sites, the number of
states of a site, or the number of terms. -/
structure IsWeakPerturbation (ε : ∀ e, X e → ℝ) (Φ : Interaction X S) (Δ v : ℝ) (k d : ℕ) : Prop
    extends IsWeakCoupling o ε S Δ v k d where
  /-- The column sums of a term are at most `v`. -/
  column_sum_le : ∀ p y, ∑ x, ‖Φ.term p x y‖ ≤ v

variable {o} {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}
  {σ : ExchangeFactor o} {A : ι → Matrix (Config X) (Config X) ℂ}

/-- Column sums bound the terms in the `ℓ¹` norm. -/
theorem IsWeakPerturbation.isWeakPerturbationIn (h : IsWeakPerturbation o ε Φ Δ v k d) :
    IsWeakPerturbationIn (.trivial o) 1 ε S Φ.term Δ v k d where
  toIsWeakCoupling := h.toIsWeakCoupling
  isLocal i := isLocal_of_mem_supportedOperators (Φ.mem i)
  term_le i f := by
    rw [blockNorm_one_eq, blockNorm_one_eq, Finset.mul_sum]
    calc _ ≤ ∑ x, ∑ y, ‖Φ.term i x y‖ * ‖f y‖ := by
          refine Finset.sum_le_sum fun x _ ↦ norm_sum_le_of_le _ fun y _ ↦ ?_
          exact norm_mul_le _ _
      _ = ∑ y, (∑ x, ‖Φ.term i x y‖) * ‖f y‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ _ := by
          gcongr with y
          exact h.column_sum_le i y

variable (ε σ A) in
/-- The right side of the cluster equation, divided by the energy: the map whose fixed points
are the solutions. -/
def clusterStep (T : Config X → ℂ) (x : Config X) : ℂ :=
  -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x) / (energy ε x : ℂ)

namespace IsWeakCoupling

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem energy_eq_zero (h : IsWeakCoupling o ε S Δ v k d) : energy ε o = 0 :=
  Finset.sum_eq_zero fun e _ ↦ h.energy_vacuum e

omit [∀ e, Fintype (X e)] in
/-- The energy of a configuration is at least `Δ` for every excited site. -/
theorem mul_card_le_energy (h : IsWeakCoupling o ε S Δ v k d) (x : Config X) :
    Δ * (excited o x).card ≤ energy ε x :=
  mul_card_excited_le h.energy_vacuum h.le_energy x

omit [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
theorem energy_pos (h : IsWeakCoupling o ε S Δ v k d) {x : Config X} (hx : x ≠ o) :
    0 < energy ε x := by
  classical
  refine lt_of_lt_of_le ?_ (h.mul_card_le_energy x)
  have := one_le_card_excited o hx
  have := h.gap_pos
  positivity

omit [∀ e, Fintype (X e)] in
/-- The energy is additive over disjoint excitations. -/
theorem energy_join (h : IsWeakCoupling o ε S Δ v k d) {x y : Config X} (hxy : Apart o x y) :
    energy ε (join o x y) = energy ε x + energy ε y := by
  rw [energy, energy, energy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hx : x e = o e
  · simp [join, hx, h.energy_vacuum]
  · simp [join, hx, (hxy e).resolve_left hx, h.energy_vacuum]

omit [Fintype E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The number of terms acting on one of the sites `I` is at most `d |I|`. -/
theorem card_terms_meeting_le (h : IsWeakCoupling o ε S Δ v k d) (I : Finset E) :
    (Finset.univ.filter fun p ↦ ∃ e ∈ S p, e ∈ I).card ≤ d * I.card := by
  classical
  calc _ ≤ (I.biUnion fun e ↦ Finset.univ.filter fun p ↦ e ∈ S p).card :=
        Finset.card_le_card fun p hp ↦ by
          obtain ⟨e, he, heI⟩ := (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨e, heI, he⟩
    _ ≤ I.card * d := Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ h.card_terms_le e
    _ = _ := mul_comm _ _

variable {ν : Seminorm ℂ (L1 (Config X))}

/-- A function of weight at most `1/(2k)` at every site has norm at most `1/2` near the support of
every term. -/
theorem excNorm_near_le_half (h : IsWeakCoupling o ε S Δ v k d) {T : Config X → ℂ}
    (hT : ∀ e, excSiteNorm o ν T e ≤ 1 / (2 * k)) (i : ι) :
    excNorm ν o (near o (S i) T) ≤ 1 / 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  calc _ ≤ ∑ e ∈ S i, excSiteNorm o ν T e := excNorm_near_le o ν _ _
    _ ≤ (S i).card • (1 / (2 * k) : ℝ) := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT e
    _ ≤ k * (1 / (2 * k) : ℝ) := by
        rw [nsmul_eq_mul]
        gcongr
        exact h.card_support_le i
    _ = 1 / 2 := by field_simp

/-- **The parts of a function near the supports of the terms** have total norm at most `d` times the
norm of `|supp x| f(x)`. -/
theorem sum_excNorm_near_le (h : IsWeakCoupling o ε S Δ v k d) (f : Config X → ℂ) :
    ∑ i, excNorm ν o (near o (S i) f) ≤
      d * excNorm ν o (weigh o (fun I ↦ (I.card : ℝ)) f) := by
  simp only [near]
  rw [sum_excNorm_weigh ν o Finset.univ fun i I ↦ by split_ifs <;> norm_num,
    ← excNorm_weigh_mul ν o (Nat.cast_nonneg d)]
  refine excNorm_weigh_mono ν o (fun I ↦ Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> norm_num) (fun I ↦ ?_) f
  rw [Finset.sum_boole]
  exact_mod_cast h.card_terms_meeting_le I

/-- The parts of `T` excited at `e` and near the supports of the terms have total weight at most
`d` times the weight of `T` at `e`. -/
theorem sum_excNorm_weigh_near_le (h : IsWeakCoupling o ε S Δ v k d) (T : Config X → ℂ) (e : E) :
    ∑ i, excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) T)) ≤
      d * excSiteNorm o ν T e := by
  have h1 : ∀ i, weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) T) =
      near o (S i) (weigh o (fun I ↦ if e ∈ I then 1 else 0) T) := fun i ↦ by
    simp only [near, weigh_weigh, mul_comm]
  simp only [h1]
  refine (h.sum_excNorm_near_le _).trans (le_of_eq ?_)
  rw [excSiteNorm, weigh_weigh]
  simp only [mul_ite, mul_one, mul_zero]

/-- Division by the energy compensates the weight `|supp x|` at each excited site.
The numerators may also be differences of two terms in the cluster equation. -/
theorem excSiteNorm_div_le_sum (h : IsWeakCoupling o ε S Δ v k d)
    (hν : IsExcitationNorm σ ν) (F : ι → Config X → ℂ) (e : E) :
    excSiteNorm o ν (fun x ↦ -(∑ i, F i) x / (energy ε x : ℂ)) e ≤
      Δ⁻¹ * ∑ i, excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (F i)) := by
  have hΔ := h.gap_pos
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have h2 : excSiteNorm o ν (fun x ↦ -(∑ i, F i) x / (energy ε x : ℂ)) e ≤
      Δ⁻¹ * excNorm ν o (weigh o w (∑ i, F i)) := by
    rw [excSiteNorm, excNorm_weigh ν o fun I ↦ by split_ifs <;> positivity,
      excNorm_weigh ν o fun I ↦ by simp only [hw]; split_ifs <;> norm_num, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    by_cases hI : e ∈ I
    · have hc : (0 : ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr ⟨e, hI⟩
      have h4 : part o I (fun x ↦ -(∑ i, F i) x / (energy ε x : ℂ)) = fun x ↦
          part o I ((-1 : ℂ) • ∑ i, F i) x / ((∑ e, ε e (x e) : ℝ) : ℂ) := by
        funext x
        simp only [part, energy]
        split_ifs <;> simp
      have h5 := hν.energy_le ε Δ hΔ h.energy_vacuum h.le_energy I
        (part o I ((-1 : ℂ) • ∑ i, F i)) ⟨e, hI⟩ fun x hx ↦ (ite_ne_right_iff.mp hx).1
      rw [part_smul, WithLp.toLp_smul, map_smul_eq_mul, norm_neg, norm_one, one_mul, ← part_smul,
        ← h4] at h5
      simp only [hw, ite_eq_left hI, one_mul]
      refine (mul_le_mul_of_nonneg_left h5 hc.le).trans (le_of_eq ?_)
      rw [mul_inv, ← mul_assoc, mul_left_comm, mul_inv_cancel₀ hc.ne', mul_one]
    · simp [hw, hI]
  refine h2.trans ?_
  gcongr
  have h3 : weigh o w (∑ i, F i) = ∑ i, weigh o w (F i) := by
    funext x
    simp only [weigh, Finset.sum_apply, Finset.mul_sum]
  rw [h3]
  exact excNorm_sum_le ν o _ _

/-- **The new function in the cluster equation at a site** is bounded by the excitations at this
site of the separate terms: `ε(x) ≥ Δ |supp x|` cancels the weight `|supp x|`. -/
theorem excSiteNorm_clusterStep_le_sum (h : IsWeakCoupling o ε S Δ v k d)
    (hν : IsExcitationNorm σ ν) (T : Config X → ℂ) (e : E) :
    excSiteNorm o ν (clusterStep ε σ A T) e ≤
      Δ⁻¹ * ∑ i, excNorm ν o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)))) := by
  set F : ι → Config X → ℂ := fun i ↦
    WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)) with hF
  have hsum : WithLp.ofLp (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o)) =
      ∑ i, F i := by
    rw [ofMatrix_sum, conjExp_sum]
    simp only [sum_apply, WithLp.ofLp_sum, hF]
  unfold clusterStep
  rw [hsum]
  exact h.excSiteNorm_div_le_sum hν F e

/-- **The new function in the cluster equation has weight at most `1/(2k)` at every site**, if `T`
has, for every norm with the properties `LGT.ProductVacuum.IsExcitationNorm` in which the terms are
bounded by `v`. -/
theorem excSiteNorm_clusterStep_le (h : IsWeakCoupling o ε S Δ v k d) (hν : IsExcitationNorm σ ν)
    (hloc : ∀ i, IsLocal σ (S i) (A i))
    (hA : ∀ i f, excSeminorm ν o (ofMatrix (A i) f) ≤ v * excSeminorm ν o f) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT : ∀ e, excSiteNorm o ν T e ≤ 1 / (2 * k)) (e : E) :
    excSiteNorm o ν (clusterStep ε σ A T) e ≤ 1 / (2 * k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hv := h.nonneg
  have hΔ := h.gap_pos
  set F : ι → Config X → ℂ := fun i ↦
    WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)) with hF
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have h1 : excSiteNorm o ν (clusterStep ε σ A T) e ≤ Δ⁻¹ * ∑ i, excNorm ν o (weigh o w (F i)) :=
    h.excSiteNorm_clusterStep_le_sum hν T e
  have h2 : ∀ i, excNorm ν o (weigh o w (F i)) ≤
      v * Real.exp 1 * (if e ∈ S i then 1 else 0) +
        2 * v * Real.exp 1 * excNorm ν o (weigh o w (near o (S i) T)) := by
    intro i
    have hnn := excNorm_nonneg ν o (weigh o w (near o (S i) T))
    have hhalf := h.excNorm_near_le_half hT i
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (excNorm_weigh_le ν o hw0 (fun I ↦ by simp only [hw]; split_ifs <;> norm_num) _).trans
        (hν.excNorm_conjExp_creation_vacuum_le (hloc i) hv (hA i) hTc hhalf)
    · rw [ite_eq_right he, mul_zero, zero_add]
      exact hν.excNorm_conjExp_creation_le (hloc i) hv (hA i) hTc hhalf he
  have h3 : ∑ i, excNorm ν o (weigh o w (F i)) ≤
      v * Real.exp 1 * d + 2 * v * Real.exp 1 * (d * (1 / (2 * k))) := by
    refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole]
    gcongr
    · exact h.card_terms_le e
    · exact (h.sum_excNorm_weigh_near_le T e).trans (by gcongr; exact hT e)
  refine h1.trans ((mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hΔ.le)).trans ?_)
  rw [inv_mul_le_iff₀ hΔ]
  calc _ = 2 * Real.exp 1 * v * d * (k + 1) * (1 / (2 * k)) := by field_simp
    _ ≤ _ := by gcongr; exact h.weak

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function of weight at most `1/(2k)` at every site has norm at most `1/2` near the support of
every term. -/
theorem blockNorm_near_le_half (h : IsWeakCoupling o ε S Δ v k d) {T : Config X → ℂ}
    (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k)) (i : ι) :
    blockNorm p o (near o (S i) T) ≤ 1 / 2 := h.excNorm_near_le_half hT i

/-- **The parts of a function near the supports of the terms** have total norm at most `d` times the
norm of `|supp x| f(x)`. -/
theorem sum_blockNorm_near_le (h : IsWeakCoupling o ε S Δ v k d) (f : Config X → ℂ) :
    ∑ i, blockNorm p o (near o (S i) f) ≤
      d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f) := h.sum_excNorm_near_le f

/-- The parts of `T` excited at `e` and near the supports of the terms have total weight at most
`d` times the weight of `T` at `e`. -/
theorem sum_blockNorm_weigh_near_le (h : IsWeakCoupling o ε S Δ v k d) (T : Config X → ℂ) (e : E) :
    ∑ i, blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0) (near o (S i) T)) ≤
      d * siteNorm o p T e := h.sum_excNorm_weigh_near_le T e

/-- **The new function in the cluster equation at a site** is bounded by the excitations at this
site of the separate terms: `ε(x) ≥ Δ |supp x|` cancels the weight `|supp x|`. -/
theorem siteNorm_clusterStep_le_sum {Δ v : ℝ} {k d : ℕ}
    (h : IsWeakCoupling o ε S Δ v k d) (T : Config X → ℂ) (e : E) :
    siteNorm o p (clusterStep ε σ A T) e ≤
      Δ⁻¹ * ∑ i, blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)))) :=
  h.excSiteNorm_clusterStep_le_sum (isExcitationNorm_lpSeminorm p σ) T e

end IsWeakCoupling

namespace IsWeakPerturbationIn

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem blockOpNorm_term_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d) (i : ι) :
    blockOpNorm p o (ofMatrix (A i)) ≤ v :=
  blockOpNorm_le p o h.nonneg fun f ↦ by
    have h1 : WithLp.ofLp (ofMatrix (A i) f) = A i *ᵥ WithLp.ofLp f :=
      funext fun x ↦ ofMatrix_apply _ f x
    rw [h1]
    exact h.term_le i _

/-- **The cluster equation maps a ball into itself**, uniformly in the size of the system. -/
theorem siteNorm_clusterStep_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k)) (e : E) :
    siteNorm o p (clusterStep ε σ A T) e ≤ 1 / (2 * k) := by
  exact h.excSiteNorm_clusterStep_le (isExcitationNorm_lpSeminorm p σ) h.isLocal
    (fun i f ↦ (blockNorm_apply_le p o _ f).trans
      (mul_le_mul_of_nonneg_right (h.blockOpNorm_term_le i) (blockNorm_nonneg p o _))) hTc hT e

variable (ε σ A) in
omit [Fact (1 ≤ p)] in
theorem _root_.LGT.ProductVacuum.continuous_clusterStep : Continuous (clusterStep ε σ A) := by
  refine continuous_pi fun x ↦ ?_
  have h1 : Continuous fun T ↦ conjExp (creation σ T) (ofMatrix (∑ i, A i)) :=
    (continuous_conjExp _).comp (continuous_creation σ)
  have h2 : Continuous fun T ↦ conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x :=
    (PiLp.continuous_apply 1 _ x).comp (h1.clm_apply continuous_const)
  exact h2.neg.div_const _

/-- **An invariant ball about an approximate solution.** If the cluster equation
preserves the weighted ball about `C` in `L`, it has a solution in that ball.
The first iterate is a useful centre for the estimate in
`docs/conjectures/compact_qed_gap.md`, §1, equation (2). -/
theorem _root_.LGT.ProductVacuum.IsWeakCoupling.exists_cluster_solution_of_weight_sub
    (h : IsWeakCoupling o ε S Δ v k d) (L : Submodule ℂ (Config X → ℂ))
    (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) {C : Config X → ℂ} (hC : C ∈ L)
    (hC0 : C o = 0) {w : E → Finset E → ℝ} {c : ℝ}
    (hc : 0 < c) (hw0 : ∀ e I, 0 ≤ w e I) (hw1 : ∀ e I, e ∈ I → c ≤ w e I) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ T ∈ L, (∀ e, blockNorm p o (weigh o (w e) (T - C)) ≤ r) →
      ∀ e, blockNorm p o (weigh o (w e) (clusterStep ε σ A T - C)) ≤ r) :
    ∃ T ∈ L, T o = 0 ∧ (∀ e, blockNorm p o (weigh o (w e) (T - C)) ≤ r) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x) := by
  set K : Set (Config X → ℂ) := {T | T o = 0 ∧ T ∈ L ∧
    ∀ e, blockNorm p o (weigh o (w e) T) ≤ r} with hK
  have hcont : ∀ e, Continuous fun T ↦ blockNorm p o (weigh o (w e) T) := fun e ↦ by
    refine (continuous_blockNorm p o).comp (continuous_pi fun x ↦ ?_)
    exact continuous_const.mul (continuous_apply x)
  have hclosed : IsClosed K := by
    have h1 : IsClosed {T : Config X → ℂ | T o = 0} :=
      isClosed_eq (continuous_apply o) continuous_const
    have h3 : IsClosed {T : Config X → ℂ | ∀ e, blockNorm p o (weigh o (w e) T) ≤ r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e ↦ isClosed_le (hcont e) continuous_const
    exact h1.inter (L.isClosed_of_finiteDimensional.inter h3)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : Config X → ℂ)) (r := r / c)).subset ?_
    rintro T ⟨h1, -, h3⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (div_nonneg hr hc.le)]
    intro x
    by_cases hx : x = o
    · rw [hx, h1, norm_zero]
      exact div_nonneg hr hc.le
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hx
      rw [le_div_iff₀ hc, mul_comm]
      refine le_trans ?_ ((norm_apply_le_blockNorm p o _ x).trans (h3 e))
      rw [weigh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 e _)]
      exact mul_le_mul_of_nonneg_right (hw1 e _ ((mem_excited o).2 he)) (norm_nonneg _)
  have hconv : Convex ℝ K := by
    rintro T ⟨h1, h2, h3⟩ T' ⟨h1', h2', h3'⟩ a b ha hb hab
    refine ⟨by simp [h1, h1'], ?_, fun e ↦ ?_⟩
    · have h4 := L.add_mem (L.smul_mem (a : ℂ) h2) (L.smul_mem (b : ℂ) h2')
      simpa only [Complex.coe_smul] using h4
    calc _ ≤ a * blockNorm p o (weigh o (w e) T) + b * blockNorm p o (weigh o (w e) T') := by
          have h4 : a • T + b • T' = (a : ℂ) • T + (b : ℂ) • T' := by
            simp only [Complex.coe_smul]
          rw [h4, weigh_add, weigh_smul, weigh_smul]
          refine (blockNorm_add_le p o _ _).trans (le_of_eq ?_)
          rw [blockNorm_smul, blockNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := by
          gcongr
          · exact h3 e
          · exact h3' e
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hne : K.Nonempty :=
    ⟨0, rfl, L.zero_mem, fun e ↦ by
      have h1 : weigh o (w e) (0 : Config X → ℂ) = 0 := funext fun x ↦ mul_zero _
      rwa [h1, blockNorm_zero]⟩
  let G := fun T ↦ clusterStep ε σ A (T + C) - C
  have hmaps : Set.MapsTo G K K := by
    rintro T ⟨-, h2, h3⟩
    have hT := L.add_mem h2 hC
    refine ⟨by simp [G, clusterStep, h.energy_eq_zero, hC0], L.sub_mem (hL _ hT) hC, ?_⟩
    exact hball _ hT (by simpa only [add_sub_cancel_right] using h3)
  have hcG : Continuous G :=
    ((continuous_clusterStep ε σ A).comp (continuous_id.add continuous_const)).sub continuous_const
  obtain ⟨T, ⟨h1, h2, h3⟩, hfix⟩ := brouwer_fixedPoint_compactConvex_of_finiteDimensional hne
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd) hconv hcG.continuousOn hmaps
  have hstep : clusterStep ε σ A (T + C) = T + C := sub_eq_iff_eq_add.mp hfix
  refine ⟨T + C, L.add_mem h2 hC, by simp [h1, hC0], ?_, ?_⟩
  · rwa [add_sub_cancel_right]
  intro x hx
  have h5 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
  conv_lhs => rw [← hstep, clusterStep]
  field_simp

/-- **A solution of the cluster equation from an invariant ball, for any weights.** For every site
`e` let `w e` be a weight of the sets of excited sites that is at least `c > 0` on those that
contain `e`. Let `L` be a subspace of functions that the cluster equation preserves, and let it map
the functions in `L` with `‖w_e T‖ ≤ r` for all `e` to such functions. Then it has a solution `T` in
`L`, without vacuum component, with `‖w_e T‖ ≤ r`. This uses the one-site energies only. -/
theorem _root_.LGT.ProductVacuum.IsWeakCoupling.exists_cluster_solution_of_weight
    (h : IsWeakCoupling o ε S Δ v k d) (L : Submodule ℂ (Config X → ℂ))
    (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) {w : E → Finset E → ℝ} {c : ℝ}
    (hc : 0 < c) (hw0 : ∀ e I, 0 ≤ w e I) (hw1 : ∀ e I, e ∈ I → c ≤ w e I) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ T ∈ L, (∀ e, blockNorm p o (weigh o (w e) T) ≤ r) →
      ∀ e, blockNorm p o (weigh o (w e) (clusterStep ε σ A T)) ≤ r) :
    ∃ T ∈ L, T o = 0 ∧ (∀ e, blockNorm p o (weigh o (w e) T) ≤ r) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x) := by
  simpa only [sub_zero] using h.exists_cluster_solution_of_weight_sub (p := p) L hL
    L.zero_mem rfl hc hw0 hw1 hr (by simpa only [sub_zero] using hball)

/-- **A solution of the cluster equation from an invariant ball.** Let `L` be a subspace of
functions that the cluster equation preserves, and let it map the functions in `L` of weight at most
`r` at every site to functions of weight at most `r`. Then it has a solution `T` in `L`, without
vacuum component and of weight at most `r` at every site. This uses the one-site energies only. -/
theorem _root_.LGT.ProductVacuum.IsWeakCoupling.exists_cluster_solution_of_ball
    (h : IsWeakCoupling o ε S Δ v k d) (L : Submodule ℂ (Config X → ℂ))
    (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ T ∈ L, (∀ e, siteNorm o p T e ≤ r) →
      ∀ e, siteNorm o p (clusterStep ε σ A T) e ≤ r) :
    ∃ T ∈ L, T o = 0 ∧ (∀ e, siteNorm o p T e ≤ r) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x) :=
  h.exists_cluster_solution_of_weight L hL (w := fun e I ↦ if e ∈ I then (I.card : ℝ) else 0)
    one_pos (fun e I ↦ by split_ifs <;> positivity) (fun e I he ↦ by
      rw [ite_eq_left he]
      exact_mod_cast Finset.card_pos.2 ⟨e, he⟩) hr hball

/-- **The cluster equation has a small solution in every subspace that it preserves**, uniformly in
the size of the system. There is `T` in the subspace `L`, which consists of central functions,
without vacuum component and of weight at most `1/(2k)` at every site, with
`ε(x) T(x) = - ⟨x| e^{-T} (Σ_p V_p) e^T |o⟩` for `x ≠ o`. -/
theorem exists_cluster_solution_mem (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (L : Submodule ℂ (Config X → ℂ)) (hLc : ∀ T ∈ L, σ.IsCentralFun T)
    (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) :
    ∃ T ∈ L, T o = 0 ∧ (∀ e, siteNorm o p T e ≤ 1 / (2 * k)) ∧
      ∀ x ≠ o, (energy ε x : ℂ) * T x =
        -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x) :=
  h.exists_cluster_solution_of_ball L hL (by positivity) fun T hT h1 ↦
    h.siteNorm_clusterStep_le (hLc T hT) h1

end IsWeakPerturbationIn

/-- **The cluster equation preserves neutral functions**: those supported on the configurations
without charge, for a charge `q` additive over disjoint excitations and preserved by the terms. -/
theorem clusterStep_eq_zero_of_charge {Q : Type*}
    [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hA : ∀ i x y, A i x y ≠ 0 → q x = q y) {T : Config X → ℂ}
    (hT : ∀ x, q x ≠ 0 → T x = 0) (x : Config X) (hx : q x ≠ 0) : clusterStep ε σ A T x = 0 := by
  classical
  have hcomm : Commute (conjExp (creation σ T) (ofMatrix (∑ i, A i)))
      (diag fun x ↦ if q x = 0 then 1 else 0) := by
    refine commute_conjExp (commute_creation_charge σ hq hT fun c ↦ if c = 0 then 1 else 0) ?_
    rw [ofMatrix_sum]
    exact Commute.sum_left _ _ _ fun p _ ↦
      commute_ofMatrix_charge (hA p) fun c ↦ if c = 0 then 1 else 0
  have h4 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) hcomm.eq
  simp only [mul_apply_eq_comp, diag_ket, charge_vacuum o hq, ite_true, one_smul, diag_apply,
    hx, ite_false, zero_mul] at h4
  rw [clusterStep, h4, neg_zero, zero_div]

end ProductVacuum

end LGT

end
