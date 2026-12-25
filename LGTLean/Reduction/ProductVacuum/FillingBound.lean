/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Gap

/-!
# Terms that fill the vacuum sites of their support

Let `A` be a local matrix on a set `s` of sites that leaves no site of `s` in the vacuum: a site of
`s` that is in the vacuum before `A` is excited after it. The term of a plaquette in a gauge theory
is of this kind. This file bounds `e^{-T} A e^T` for such a term in a block norm `Σ_I ‖P_I f‖_p`,
`P_I f` the part of `f` with excited set `I`, much better than by `‖A‖ e^{2 ‖T‖}`. The reason is
that `e^{-T}` acts only on sites of `s` that `A` has returned to the vacuum, and such a site was
filled by `e^T` before.

The bounds use weights that are multiplicative in the sites of `s`. For numbers `θ ≥ 1` and `u ≥ 0`
suppose that

`Σ_K (1 + u)^{|s \ K|} ‖P_K A ψ‖ ≤ c Σ_J θ^{|J ∩ s|} ‖P_J ψ‖`,

and that the part of `T` excited at any site of `s` has norm at most `u`. With `θ^j ≤ X j` for
`1 ≤ j ≤ |s|`, `q = 1 + u X`:

* `‖e^{-T} A e^T |o⟩‖ ≤ c q^{|s|}` (`LGT.ProductVacuum.IsFilling.blockNorm_conjExp_ket_le`);
* `‖[e^{-T} A e^T, a†(f)] |o⟩‖ ≤ c (θ^j q^{|s| - j} + u Q / (1 + u)) ‖f‖` for `f` with one excited
  set `I`, `j = |I ∩ s| ≥ 1`, and `Q` a bound for `θ^i q^{|s| - i}`, `1 ≤ i ≤ |s|`
  (`LGT.ProductVacuum.IsFilling.blockNorm_commutator_le_of_block`).

Both rest on a bound of the exponential of a creation operator
(`LGT.ProductVacuum.blockNorm_weigh_exp_creation_le`).

This file mentions no gauge theory; it belongs in QICLean, with the other files of this directory.
-/

open ManyBody
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)]

/-! ### Blocks -/

section Block

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (o : Config X)

/-- The part of a function with the excited set `I`. -/
def block (I : Finset E) (f : Config X → ℂ) : Config X → ℂ :=
  weigh o (fun K ↦ if K = I then 1 else 0) f

omit [∀ e, Fintype (X e)] in
theorem block_apply (I : Finset E) (f : Config X → ℂ) (x : Config X) :
    block o I f x = if excited o x = I then f x else 0 := by
  simp only [block, weigh]
  split_ifs <;> simp

omit [∀ e, Fintype (X e)] in
theorem excited_eq_of_block_ne_zero {I : Finset E} {f : Config X → ℂ} {x : Config X}
    (h : block o I f x ≠ 0) : excited o x = I := by
  rw [block_apply] at h
  exact (ite_ne_right_iff.1 h).1

omit [∀ e, Fintype (X e)] in
theorem sum_block (f : Config X → ℂ) : ∑ I, block o I f = f := by
  funext x
  simp [block_apply]

/-- The weighted block norm is the weighted sum of the norms of the blocks. -/
theorem blockNorm_weigh_eq_sum {w : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (f : Config X → ℂ) :
    blockNorm p o (weigh o w f) = ∑ I, w I * blockNorm p o (block o I f) := by
  rw [blockNorm_weigh p o hw]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [blockNorm_eq_norm p o fun x hx ↦ excited_eq_of_block_ne_zero o hx]
  congr 3
  funext x
  rw [block_apply]

/-- The weighted norm of a function with one excited set. -/
theorem blockNorm_weigh_of_block {w : Finset E → ℝ} {I : Finset E} (hw : 0 ≤ w I)
    {f : Config X → ℂ} (hf : ∀ x, f x ≠ 0 → excited o x = I) :
    blockNorm p o (weigh o w f) = w I * blockNorm p o f := by
  have h : weigh o w f = (w I : ℂ) • f := by
    funext x
    by_cases hx : f x = 0
    · simp [weigh, hx]
    · rw [weigh, hf x hx, Pi.smul_apply, smul_eq_mul]
  rw [h, blockNorm_smul, Complex.norm_real, Real.norm_of_nonneg hw]

/-- **An additive map is bounded in weighted block norms if it is on the blocks.** -/
theorem blockNorm_weigh_le_of_block {w' : Finset E → ℝ} (hw' : ∀ I, 0 ≤ w' I)
    (N : (Config X → ℂ) → ℝ) (hN0 : N 0 = 0) (hN : ∀ f g, N (f + g) ≤ N f + N g)
    (h : ∀ I f, (∀ x, f x ≠ 0 → excited o x = I) → N f ≤ w' I * blockNorm p o f)
    (f : Config X → ℂ) : N f ≤ blockNorm p o (weigh o w' f) := by
  have hsum : ∀ (t : Finset (Finset E)) (g : Finset E → Config X → ℂ),
      N (∑ I ∈ t, g I) ≤ ∑ I ∈ t, N (g I) := fun t g ↦
    Finset.le_sum_of_subadditive N hN0.le hN t g
  conv_lhs => rw [← sum_block o f]
  rw [blockNorm_weigh_eq_sum p o hw']
  exact (hsum _ _).trans (Finset.sum_le_sum fun I _ ↦
    h I _ fun x hx ↦ excited_eq_of_block_ne_zero o hx)

variable {o} (σ : ExchangeFactor o)

theorem creation_zero : creation σ (0 : Config X → ℂ) = 0 := by
  have h := creation_add σ (0 : Config X → ℂ) 0
  rwa [add_zero, left_eq_add] at h

theorem creation_neg (T : Config X → ℂ) : creation σ (-T) = -creation σ T := by
  have h := creation_add σ T (-T)
  rw [add_neg_cancel, creation_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- **A creation operator in weighted norms**: for `f` with the excited set `J`, only the parts of
`T` with an excited set disjoint from `J` contribute. -/
theorem blockNorm_weigh_creation_le {w : Finset E → ℝ} (hw : ∀ I, 0 ≤ w I) (T : Config X → ℂ)
    {f : Config X → ℂ} {J : Finset E} (hf : ∀ x, f x ≠ 0 → excited o x = J) :
    blockNorm p o (weigh o w (WithLp.ofLp (creation σ T (WithLp.toLp 1 f)))) ≤
      blockNorm p o (weigh o (fun I ↦ if Disjoint I J then w (I ∪ J) else 0) T) *
        blockNorm p o f := by
  have hw1 : ∀ I, 0 ≤ if Disjoint I J then w (I ∪ J) else 0 := fun I ↦ by
    split_ifs
    exacts [hw _, le_rfl]
  -- One block of `T`.
  have key : ∀ (I : Finset E) (S : Config X → ℂ), (∀ x, S x ≠ 0 → excited o x = I) →
      blockNorm p o (weigh o w (WithLp.ofLp (creation σ S (WithLp.toLp 1 f)))) ≤
        (if Disjoint I J then w (I ∪ J) else 0) * blockNorm p o f * blockNorm p o S := by
    intro I S hS
    have hne : ∀ z, creation σ S (WithLp.toLp 1 f) z ≠ 0 → Disjoint I J ∧ excited o z = I ∪ J := by
      intro z hz
      rw [creation_apply] at hz
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.1 hy
      have h4 := hS x (left_ne_zero_of_mul (left_ne_zero_of_mul h3))
      have h5 := hf y (right_ne_zero_of_mul (left_ne_zero_of_mul h3))
      subst h4 h5 h2
      refine ⟨Finset.disjoint_left.2 fun e he he' ↦ ?_, Finset.ext fun e ↦ ?_⟩
      · rw [mem_excited] at he he'
        exact (h1 e).elim he he'
      · rw [Finset.mem_union, mem_excited, mem_excited, mem_excited, join]
        have := h1 e
        split_ifs with h <;> simp [h]
    by_cases hd : Disjoint I J
    · rw [ite_eq_left hd, blockNorm_weigh_of_block p o (hw (I ∪ J)) fun z hz ↦ (hne z hz).2,
        mul_assoc, mul_comm (blockNorm p o f)]
      exact mul_le_mul_of_nonneg_left (blockNorm_creation_le p σ S _) (hw _)
    · have h0 : weigh o w (WithLp.ofLp (creation σ S (WithLp.toLp 1 f))) = 0 := by
        funext z
        rw [weigh, not_not.1 fun h ↦ hd (hne z h).1, mul_zero, Pi.zero_apply]
      rw [h0, blockNorm_zero, ite_eq_right hd, zero_mul, zero_mul]
  have h1 := blockNorm_weigh_le_of_block p o
    (w' := fun I ↦ (if Disjoint I J then w (I ∪ J) else 0) * blockNorm p o f)
    (fun I ↦ mul_nonneg (hw1 I) (blockNorm_nonneg p o f))
    (fun S ↦ blockNorm p o (weigh o w (WithLp.ofLp (creation σ S (WithLp.toLp 1 f)))))
    (by
      have h0 : weigh o w (WithLp.ofLp (creation σ 0 (WithLp.toLp 1 f))) = 0 := by
        funext x
        simp [creation, weigh]
      rw [h0, blockNorm_zero])
    (fun S S' ↦ by
      rw [creation_add, add_apply, WithLp.ofLp_add, weigh_add]
      exact blockNorm_add_le p o _ _)
    key T
  refine h1.trans (le_of_eq ?_)
  rw [mul_comm, ← blockNorm_weigh_mul p o (blockNorm_nonneg p o f)]
  simp only [mul_comm]

end Block

/-! ### Exponentials of creation operators -/

section Exp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {o : Config X} (σ : ExchangeFactor o) {s : Finset E}

omit [Fintype E] in
private theorem card_sdiff_union_le {I J : Finset E} (hIJ : Disjoint I J) {e : E} (he : e ∈ s)
    (heI : e ∈ I) : (s \ (I ∪ J)).card ≤ (s \ J).card - 1 := by
  have h1 : e ∈ s \ J := Finset.mem_sdiff.2 ⟨he, Finset.disjoint_left.1 hIJ heI⟩
  rw [← Finset.card_erase_of_mem h1]
  refine Finset.card_le_card fun a ha ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_erase] at ha ⊢
  exact ⟨fun h ↦ ha.2.1 (h ▸ heI), ha.1, ha.2.2⟩

/-- One factor `a†(T)` of the exponential, for the part of `T` near `s`. -/
private theorem blockNorm_weigh_creation_near_le {θ x : ℝ} (hθ : 1 ≤ θ) {T : Config X → ℂ}
    (hT : ∀ e ∈ s, blockNorm p o (weigh o (fun I ↦ if e ∈ I then
      θ ^ (I ∩ s).card / (I ∩ s).card else 0) T) ≤ x) {g : ℕ → ℝ} (hg : Monotone g)
    (hg0 : ∀ n, 0 ≤ g n) (hx : 0 ≤ x) (f : Config X → ℂ) :
    blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card * g (s \ I).card)
        (WithLp.ofLp (creation σ (near o s T) (WithLp.toLp 1 f)))) ≤
      blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card *
        ((s \ J).card * g ((s \ J).card - 1) * x)) f) := by
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  have hnn : ∀ (e : E) (I : Finset E),
      0 ≤ if e ∈ I then θ ^ (I ∩ s).card / ((I ∩ s).card : ℝ) else 0 := fun e I ↦ by
    split_ifs <;> positivity
  refine blockNorm_weigh_le_of_block p o (fun J ↦ ?_)
    (fun f ↦ blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card * g (s \ I).card)
      (WithLp.ofLp (creation σ (near o s T) (WithLp.toLp 1 f))))) ?_ (fun f f' ↦ ?_)
    (fun J f hf ↦ ?_) f
  · have := hg0 ((s \ J).card - 1)
    positivity
  · have h0 : weigh o (fun I ↦ θ ^ (I ∩ s).card * g (s \ I).card)
        (WithLp.ofLp (creation σ (near o s T) (WithLp.toLp 1 0))) = 0 := by
      rw [WithLp.toLp_zero, map_zero]
      funext x
      simp [weigh]
    rw [h0, blockNorm_zero]
  · rw [WithLp.toLp_add, map_add, WithLp.ofLp_add, weigh_add]
    exact blockNorm_add_le p o _ _
  refine (blockNorm_weigh_creation_le p σ (fun I ↦ mul_nonneg (by positivity) (hg0 _)) _ hf).trans
    (mul_le_mul_of_nonneg_right ?_ (blockNorm_nonneg p o f))
  have hG := hg0 ((s \ J).card - 1)
  rw [near, weigh_weigh]
  calc _ ≤ blockNorm p o (weigh o (fun I ↦ (θ ^ (J ∩ s).card * g ((s \ J).card - 1)) *
        ∑ e ∈ s \ J, if e ∈ I then θ ^ (I ∩ s).card / ((I ∩ s).card : ℝ) else 0) T) := by
        refine blockNorm_weigh_mono p o (fun I ↦ ?_) (fun I ↦ ?_) T
        · refine mul_nonneg ?_ (by split_ifs <;> norm_num)
          split_ifs
          exacts [mul_nonneg (by positivity) (hg0 _), le_rfl]
        · have hr : 0 ≤ (θ ^ (J ∩ s).card * g ((s \ J).card - 1)) *
              ∑ e ∈ s \ J, if e ∈ I then θ ^ (I ∩ s).card / ((I ∩ s).card : ℝ) else 0 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ hnn e I)
          by_cases hIJ : Disjoint I J
          · by_cases he : ∃ e ∈ s, e ∈ I
            · rw [ite_eq_left hIJ, ite_eq_left he, mul_one]
              obtain ⟨e, he, heI⟩ := he
              have h1 : ∑ e ∈ s \ J, (if e ∈ I then θ ^ (I ∩ s).card / ((I ∩ s).card : ℝ) else 0) =
                  θ ^ (I ∩ s).card := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have h2 : (s \ J).filter (· ∈ I) = I ∩ s := by
                  ext a
                  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
                  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦
                    ⟨⟨h.2, Finset.disjoint_left.1 hIJ h.1⟩, h.1⟩⟩
                have h3 : ((I ∩ s).card : ℝ) ≠ 0 := by
                  exact_mod_cast (Finset.card_pos.2 ⟨e, Finset.mem_inter.2 ⟨heI, he⟩⟩).ne'
                rw [h2, mul_div_cancel₀ _ h3]
              have h4 : ((I ∪ J) ∩ s).card = (I ∩ s).card + (J ∩ s).card := by
                rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
                  (hIJ.mono Finset.inter_subset_left Finset.inter_subset_left)]
              rw [h1, h4, pow_add]
              have h5 := hg (card_sdiff_union_le hIJ he heI)
              calc _ ≤ θ ^ (I ∩ s).card * θ ^ (J ∩ s).card * g ((s \ J).card - 1) := by gcongr
                _ = _ := by ring
            · rw [ite_eq_right he, mul_zero]
              exact hr
          · rw [ite_eq_right hIJ, zero_mul]
            exact hr
    _ = (θ ^ (J ∩ s).card * g ((s \ J).card - 1)) * ∑ e ∈ s \ J, blockNorm p o
          (weigh o (fun I ↦ if e ∈ I then θ ^ (I ∩ s).card / ((I ∩ s).card : ℝ) else 0) T) := by
        rw [blockNorm_weigh_mul p o (by positivity), sum_blockNorm_weigh p o _ hnn]
    _ ≤ (θ ^ (J ∩ s).card * g ((s \ J).card - 1)) * ((s \ J).card • x) := by
        gcongr
        exact Finset.sum_le_card_nsmul _ _ _ fun e he ↦ hT e (Finset.mem_sdiff.1 he).1
    _ = _ := by rw [nsmul_eq_mul]; ring

/-- The powers of a creation operator. -/
private theorem blockNorm_weigh_creation_pow_le {θ x : ℝ} (hθ : 1 ≤ θ) (hx : 0 ≤ x)
    {T : Config X → ℂ} (hT : ∀ e ∈ s, blockNorm p o (weigh o (fun I ↦ if e ∈ I then
      θ ^ (I ∩ s).card / (I ∩ s).card else 0) T) ≤ x) (m : ℕ) (f : L1 (Config X)) :
    blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card)
        (WithLp.ofLp ((creation σ (near o s T) ^ m) f))) ≤
      blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card *
        ((s \ J).card.descFactorial m * x ^ m)) (WithLp.ofLp f)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp]
    refine (ih _).trans ?_
    refine (blockNorm_weigh_creation_near_le p σ hθ hT (g := fun n ↦ n.descFactorial m * x ^ m)
      (fun a b hab ↦ ?_) (fun n ↦ by positivity) hx (WithLp.ofLp f)).trans (le_of_eq ?_)
    · have : a.descFactorial m ≤ b.descFactorial m := Nat.descFactorial_le m hab
      dsimp only
      gcongr
    · congr 2
      funext J
      congr 1
      rcases Nat.eq_zero_or_pos (s \ J).card with h0 | h0
      · simp [h0]
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hn, Nat.succ_eq_add_one, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
        push_cast
        ring

omit [Fintype E] in
private theorem sum_choose_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (n M : ℕ) :
    ∑ m ∈ Finset.range M, (n.choose m : ℝ) * x ^ m ≤ (1 + x) ^ n := by
  have h1 : (1 + x) ^ n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * x ^ m := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [h1]
  have h2 : ∑ m ∈ Finset.range (max M (n + 1)), (n.choose m : ℝ) * x ^ m =
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * x ^ m := by
    refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hm ↦ ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simpa using hm), Nat.cast_zero, zero_mul]
  rw [← h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    fun _ _ _ ↦ by positivity

/-- **The exponential of a creation operator near `s`.** Let `θ ≥ 1`, and let `x` bound
`Σ_{I ∋ e} θ^{|I ∩ s|} / |I ∩ s| ‖P_I T‖` for the sites `e` of `s`. Then `e^{a†(T)}`, `T` restricted
to the configurations excited in `s`, maps the norm with the weights
`θ^{|J ∩ s|} (1 + x)^{|s \ J|}` to that with the weights `θ^{|I ∩ s|}`. So a site of `s` in the
vacuum costs a factor `1 + x`, and an excited one a factor `θ`. -/
theorem blockNorm_weigh_exp_creation_le {θ x : ℝ} (hθ : 1 ≤ θ) (hx : 0 ≤ x) {T : Config X → ℂ}
    (hT : ∀ e ∈ s, blockNorm p o (weigh o (fun I ↦ if e ∈ I then
      θ ^ (I ∩ s).card / (I ∩ s).card else 0) T) ≤ x) (f : L1 (Config X)) :
    blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card)
        (WithLp.ofLp (NormedSpace.exp (creation σ (near o s T)) f))) ≤
      blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card * (1 + x) ^ (s \ J).card)
        (WithLp.ofLp f)) := by
  have hθ0 : 0 ≤ θ := zero_le_one.trans hθ
  set C := creation σ (near o s T) with hC
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) C).tendsto_sum_nat
  have hcont : Continuous fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦
      blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card) (WithLp.ofLp (B f))) := by
    refine (continuous_blockNorm p o).comp (continuous_pi fun x ↦ ?_)
    exact continuous_const.mul ((PiLp.continuous_apply 1 _ x).comp
      (continuous_id.clm_apply continuous_const))
  refine le_of_tendsto ((hcont.tendsto _).comp hsum) (Filter.Eventually.of_forall fun M ↦ ?_)
  have h1 : weigh o (fun I ↦ θ ^ (I ∩ s).card)
      (WithLp.ofLp ((∑ m ∈ Finset.range M, ((m.factorial : ℂ)⁻¹ • C ^ m)) f)) =
      ∑ m ∈ Finset.range M, (m.factorial : ℂ)⁻¹ •
        weigh o (fun I ↦ θ ^ (I ∩ s).card) (WithLp.ofLp ((C ^ m) f)) := by
    funext y
    simp only [sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, weigh, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Function.comp_apply, h1]
  have hnn : ∀ (m : ℕ) (J : Finset E), 0 ≤ (m.factorial : ℝ)⁻¹ * (θ ^ (J ∩ s).card *
      ((s \ J).card.descFactorial m * x ^ m)) := fun m J ↦ by positivity
  calc _ ≤ ∑ m ∈ Finset.range M, blockNorm p o (weigh o (fun J ↦ (m.factorial : ℝ)⁻¹ *
        (θ ^ (J ∩ s).card * ((s \ J).card.descFactorial m * x ^ m))) (WithLp.ofLp f)) := by
        refine (blockNorm_sum_le p o _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [blockNorm_smul, blockNorm_weigh_mul p o (by positivity), norm_inv,
          Complex.norm_natCast]
        gcongr
        exact blockNorm_weigh_creation_pow_le p σ hθ hx hT m f
    _ = _ := sum_blockNorm_weigh p o _ hnn _
    _ ≤ _ := by
        refine blockNorm_weigh_mono p o (fun J ↦ Finset.sum_nonneg fun m _ ↦ hnn m J)
          (fun J ↦ ?_) _
        have h2 : ∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ * (θ ^ (J ∩ s).card *
            ((s \ J).card.descFactorial m * x ^ m)) =
            θ ^ (J ∩ s).card * ∑ m ∈ Finset.range M, ((s \ J).card.choose m : ℝ) * x ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have h3 : ((s \ J).card.descFactorial m : ℝ) =
              m.factorial * ((s \ J).card.choose m : ℝ) := by
            exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
          have h4 : (m.factorial : ℝ) ≠ 0 := by positivity
          rw [h3]
          field_simp
        rw [h2]
        gcongr
        exact sum_choose_mul_pow_le hx _ _

end Exp

/-! ### Filling terms -/

section Filling

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {o : Config X} (σ : ExchangeFactor o)

/-- **A filling term** on the set `s`: a matrix that is local on `s`, that leaves no site of `s` in
the vacuum both before and after, and that is bounded by `c` from the norm with a weight `θ` for
every excited site of `s` to the norm with a weight `1 + u` for every site of `s` in the vacuum. -/
structure IsFilling (s : Finset E) (A : Matrix (Config X) (Config X) ℂ) (θ u c : ℝ) : Prop where
  /-- The matrix is local. -/
  isLocal : IsLocal σ s A
  /-- A site of `s` in the vacuum is excited by the matrix. -/
  fill : ∀ x y, A x y ≠ 0 → ∀ e ∈ s, y e = o e → x e ≠ o e
  /-- The weight of an excited site is at least one. -/
  one_le : 1 ≤ θ
  /-- The weight `1 + u` is at least one. -/
  nonneg : 0 ≤ u
  /-- The bound is not negative. -/
  bound_nonneg : 0 ≤ c
  /-- The bound in the weighted norms. -/
  bound : ∀ ψ : Config X → ℂ, blockNorm p o (weigh o (fun K ↦ (1 + u) ^ (s \ K).card) (A *ᵥ ψ)) ≤
    c * blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card) ψ)

/-- **A small function at the sites of `s`**: a central function whose part excited at any site of
`s` has norm at most `u`. -/
structure IsSmallAt (s : Finset E) (T : Config X → ℂ) (u : ℝ) : Prop where
  /-- The function is central. -/
  central : σ.IsCentralFun T
  /-- The part excited at a site of `s` is small. -/
  le : ∀ e ∈ s, blockNorm p o (weigh o (fun I ↦ if e ∈ I then 1 else 0) T) ≤ u

variable {p σ} {s : Finset E} {A : Matrix (Config X) (Config X) ℂ} {θ u c Y : ℝ}
  {T : Config X → ℂ}

theorem IsSmallAt.neg (hT : IsSmallAt p σ s T u) : IsSmallAt p σ s (-T) u := by
  refine ⟨hT.central.mono fun x hx ↦ by simpa using hx, fun e he ↦ ?_⟩
  refine le_trans (le_of_eq ?_) (hT.le e he)
  rw [← neg_one_smul ℂ T, weigh_smul, blockNorm_smul, norm_neg, norm_one, one_mul]

/-- The weighted sum in the bound of the exponential. -/
theorem IsSmallAt.weight_le (hT : IsSmallAt p σ s T u) (hY : 0 ≤ Y) (hθ : 0 ≤ θ)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) (e : E) (he : e ∈ s) :
    blockNorm p o (weigh o (fun I ↦ if e ∈ I then θ ^ (I ∩ s).card / (I ∩ s).card else 0) T) ≤
      u * Y := by
  calc _ ≤ blockNorm p o (weigh o (fun I ↦ Y * if e ∈ I then 1 else 0) T) := by
        refine blockNorm_weigh_mono p o (fun I ↦ by split_ifs <;> positivity) (fun I ↦ ?_) T
        split_ifs with h
        · have h1 : 1 ≤ (I ∩ s).card := Finset.card_pos.2 ⟨e, Finset.mem_inter.2 ⟨h, he⟩⟩
          have h2 : (0 : ℝ) < (I ∩ s).card := by exact_mod_cast h1
          rw [mul_one, div_le_iff₀ h2]
          exact hθY _ h1 (Finset.card_le_card Finset.inter_subset_right)
        · rw [mul_zero]
    _ ≤ Y * u := by
        rw [blockNorm_weigh_mul p o hY]
        exact mul_le_mul_of_nonneg_left (hT.le e he) hY
    _ = _ := mul_comm _ _

/-- The exponential `e^{a†(T)}` with the weight `θ` for an excited site of `s`. -/
theorem IsSmallAt.exp_le (hT : IsSmallAt p σ s T u) (hu : 0 ≤ u) (hY : 0 ≤ Y) (hθ : 1 ≤ θ)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) (f : L1 (Config X)) :
    blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card)
        (WithLp.ofLp (NormedSpace.exp (creation σ (near o s T)) f))) ≤
      blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card * (1 + u * Y) ^ (s \ J).card)
        (WithLp.ofLp f)) :=
  blockNorm_weigh_exp_creation_le p σ hθ (mul_nonneg hu hY)
    (hT.weight_le hY (zero_le_one.trans hθ) hθY) f

omit [DecidableEq E] [∀ e, Fintype (X e)] in
theorem weigh_one (f : Config X → ℂ) : weigh o (fun _ ↦ 1) f = f := by
  funext x
  simp [weigh]

/-- The exponential `e^{-a†(T)}` costs a factor `1 + u` for every site of `s` in the vacuum. -/
theorem IsSmallAt.exp_neg_le (hT : IsSmallAt p σ s T u) (hu : 0 ≤ u) (f : L1 (Config X)) :
    blockNorm p o (WithLp.ofLp (NormedSpace.exp (-creation σ (near o s T)) f)) ≤
      blockNorm p o (weigh o (fun J ↦ (1 + u) ^ (s \ J).card) (WithLp.ofLp f)) := by
  have h := hT.neg.exp_le hu zero_le_one le_rfl (θ := 1)
    (fun j hj _ ↦ by rw [one_pow, one_mul]; exact_mod_cast hj) f
  have h1 : creation σ (near o s (-T)) = -creation σ (near o s T) := by
    have h2 : near o s (-T) = -near o s T := by
      funext x
      simp only [near_apply, Pi.neg_apply]
      split_ifs <;> simp
    rw [h2, creation_neg]
  simpa only [h1, one_pow, one_mul, mul_one, weigh_one] using h

/-- The state `e^{a†(T)} |o⟩` in the weighted norm. -/
theorem IsSmallAt.exp_ket_le (hT : IsSmallAt p σ s T u) (hu : 0 ≤ u) (hY : 0 ≤ Y) (hθ : 1 ≤ θ)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) :
    blockNorm p o (weigh o (fun I ↦ θ ^ (I ∩ s).card)
        (WithLp.ofLp (NormedSpace.exp (creation σ (near o s T)) (ket o)))) ≤
      (1 + u * Y) ^ s.card := by
  refine (hT.exp_le hu hY hθ hθY (ket o)).trans (le_of_eq ?_)
  rw [blockNorm_weigh_of_block p o (I := ∅) (by positivity) fun x hx ↦ by
    rw [ket_apply] at hx
    exact (excited_eq_empty_iff o).2 (ite_ne_right_iff.1 hx).1, blockNorm_vacuum]
  simp

/-- `e^{-T} A e^T` with the part of `T` near `s`, applied to a vector. -/
private theorem conjExp_apply (hA : IsLocal σ s A) (hT : σ.IsCentralFun T) (g : L1 (Config X)) :
    conjExp (creation σ T) (ofMatrix A) g =
      NormedSpace.exp (-creation σ (near o s T))
        (WithLp.toLp 1 (A *ᵥ WithLp.ofLp (NormedSpace.exp (creation σ (near o s T)) g))) := by
  rw [conjExp_creation_eq hA hT, conjExp, mul_apply_eq_comp, mul_apply_eq_comp]
  congr 1
  ext x
  exact ofMatrix_apply _ _ x

/-- **The bound (A)**: `‖e^{-T} A e^T |o⟩‖ ≤ c q^{|s|}`, `q = 1 + u Y`. -/
theorem IsFilling.blockNorm_conjExp_ket_le (hA : IsFilling p σ s A θ u c)
    (hT : IsSmallAt p σ s T u) (hY : 0 ≤ Y)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) :
    blockNorm p o (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (ket o))) ≤
      c * (1 + u * Y) ^ s.card := by
  rw [conjExp_apply hA.isLocal hT.central]
  refine (hT.exp_neg_le hA.nonneg _).trans ((hA.bound _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hT.exp_ket_le hA.nonneg hY hA.one_le hθY) hA.bound_nonneg

/-- The creation operator of a function that is nonzero on configurations excited at `e` only, as
the commutator with the number of excitations at `e`. -/
theorem diag_mul_creation_excited (σ : ExchangeFactor o) (e : E) (T : Config X → ℂ) :
    diag (fun x : Config X ↦ if x e ≠ o e then 1 else 0) * creation σ T =
      creation σ T * diag (fun x : Config X ↦ if x e ≠ o e then 1 else 0) +
        creation σ (weigh o (fun I ↦ if e ∈ I then 1 else 0) T) := by
  have h := diag_mul_creation σ (ε := fun x : Config X ↦ if x e ≠ o e then 1 else 0)
    (fun x y hxy ↦ by
      have := hxy e
      by_cases hx : x e = o e
      · simp [join, hx]
      · simp [join, hx, this.resolve_left hx]) T
  rw [h]
  congr 2
  funext x
  simp only [weigh, mem_excited]
  split_ifs <;> simp

/-- The part of `e^{a†(T)} |o⟩` excited at `e` is `e^{a†(T)}` applied to that part of `T`. -/
theorem weigh_exp_creation_ket (hT : σ.IsCentralFun T) (e : E) :
    weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))) =
      WithLp.ofLp (NormedSpace.exp (creation σ T)
        (WithLp.toLp 1 (weigh o (fun I ↦ if e ∈ I then 1 else 0) T))) := by
  set N := diag (fun x : Config X ↦ if x e ≠ o e then (1 : ℂ) else 0) with hN
  set T' := weigh o (fun I ↦ if e ∈ I then 1 else 0) T
  have h1 : conjExp (creation σ T) N = N + creation σ T' :=
    conjExp_of_mul_eq (diag_mul_creation_excited σ e T) (commute_creation hT _).symm
  have h2 : N * NormedSpace.exp (creation σ T) =
      NormedSpace.exp (creation σ T) * (N + creation σ T') := by
    rw [← h1, conjExp, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]
  have h3 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) h2
  simp only [mul_apply_eq_comp, add_apply] at h3
  have h4 : N (ket o) = 0 := by rw [hN, diag_ket]; simp
  have h5 : creation σ T' (ket o) = WithLp.toLp 1 T' := by
    ext x
    exact creation_vacuum_apply σ T' x
  rw [h4, zero_add, h5] at h3
  rw [← h3]
  funext x
  rw [hN, diag_apply]
  simp only [weigh, mem_excited]
  split_ifs <;> simp

/-- **The bound (B) for one excited set**: for `f` with excited set `I`, `j = |I ∩ s| ≥ 1`,
`‖[e^{-T} A e^T, a†(f)] |o⟩‖ ≤ c (θ^j q^{|s| - j} + u Q / (1 + u)) ‖f‖`, where `q = 1 + u Y` and `Q`
bounds `θ^i q^{|s| - i}` for `1 ≤ i ≤ |s|`. -/
theorem IsFilling.blockNorm_commutator_le_of_block (hA : IsFilling p σ s A θ u c)
    (hT : IsSmallAt p σ s T u) (hY : 0 ≤ Y)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) {Q : ℝ}
    (hQ : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j * (1 + u * Y) ^ (s.card - j) ≤ Q)
    {f : Config X → ℂ} {I : Finset E} (hf : ∀ x, f x ≠ 0 → excited o x = I)
    (hI : (I ∩ s).Nonempty) :
    blockNorm p o (WithLp.ofLp ((conjExp (creation σ T) (ofMatrix A) * creation σ f -
        creation σ f * conjExp (creation σ T) (ofMatrix A)) (ket o))) ≤
      c * (θ ^ (I ∩ s).card * (1 + u * Y) ^ (s.card - (I ∩ s).card) + u * Q / (1 + u)) *
        blockNorm p o f := by
  have hc := hA.bound_nonneg
  have hu := hA.nonneg
  have hθ0 : 0 ≤ θ := zero_le_one.trans hA.one_le
  have hf0 := blockNorm_nonneg p o f
  have hcard : ∀ J : Finset E, (s \ J).card = s.card - (J ∩ s).card := fun J ↦ Finset.card_sdiff
  set C := creation σ (near o s T) with hC
  have hTn : σ.IsCentralFun (near o s T) := hT.central.weigh _
  have hvac : creation σ f (ket o) = WithLp.toLp 1 f := by
    ext x
    exact creation_vacuum_apply σ f x
  -- The first half: `f` is present before `A`.
  have h1 : blockNorm p o (WithLp.ofLp
      (conjExp (creation σ T) (ofMatrix A) (creation σ f (ket o)))) ≤
      c * (θ ^ (I ∩ s).card * (1 + u * Y) ^ (s.card - (I ∩ s).card)) * blockNorm p o f := by
    rw [conjExp_apply hA.isLocal hT.central, hvac, mul_assoc c]
    refine (hT.exp_neg_le hu _).trans ((hA.bound _).trans (mul_le_mul_of_nonneg_left ?_ hc))
    refine (hT.exp_le hu hY hA.one_le hθY _).trans (le_of_eq ?_)
    rw [blockNorm_weigh_of_block p o (by positivity) hf, hcard]
  -- The second half: `f` is created after `A`.
  obtain ⟨e₀, he₀⟩ := hI
  obtain ⟨heI, hes⟩ := Finset.mem_inter.1 he₀
  set g := WithLp.ofLp (NormedSpace.exp C (ket o)) with hg
  set g₀ := weigh o (fun J ↦ if e₀ ∈ J then 1 else 0) g with hg₀
  have h2 : blockNorm p o (weigh o (fun J ↦ θ ^ (J ∩ s).card) g₀) ≤ u * Q := by
    set T₀ := weigh o (fun J ↦ if e₀ ∈ J then 1 else 0) T with hT₀
    have h3 : weigh o (fun J ↦ if e₀ ∈ J then 1 else 0) (near o s T) = T₀ := by
      rw [near, weigh_weigh, hT₀]
      congr 1
      funext J
      by_cases h : e₀ ∈ J
      · rw [ite_eq_left h, ite_eq_left ⟨e₀, hes, h⟩, one_mul]
      · rw [ite_eq_right h, zero_mul]
    rw [hg₀, hg, hC, weigh_exp_creation_ket hTn e₀, h3]
    refine (hT.exp_le hu hY hA.one_le hθY _).trans ?_
    rw [WithLp.ofLp_toLp, hT₀, weigh_weigh]
    have hQ0 : 0 ≤ Q := by
      have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨e₀, hes⟩
      exact le_trans (by positivity) (hQ 1 le_rfl h1)
    calc _ ≤ blockNorm p o (weigh o (fun J ↦ Q * if e₀ ∈ J then 1 else 0) T) := by
          refine blockNorm_weigh_mono p o (fun J ↦ by split_ifs <;> positivity) (fun J ↦ ?_) T
          split_ifs with h
          · rw [mul_one, mul_one, hcard]
            exact hQ _ (Finset.card_pos.2 ⟨e₀, Finset.mem_inter.2 ⟨h, hes⟩⟩)
              (Finset.card_le_card Finset.inter_subset_right)
          · simp
      _ ≤ Q * u := by
          rw [blockNorm_weigh_mul p o hQ0]
          exact mul_le_mul_of_nonneg_left (hT.le e₀ hes) hQ0
      _ = _ := mul_comm _ _
  have h3 : blockNorm p o (WithLp.ofLp
      (creation σ f (conjExp (creation σ T) (ofMatrix A) (ket o)))) ≤
      c * (u * Q / (1 + u)) * blockNorm p o f := by
    have hcomm : Commute (creation σ f) (NormedSpace.exp (-C)) :=
      (commute_creation hTn f).symm.neg_right.exp_right
    rw [conjExp_apply hA.isLocal hT.central, ← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp]
    refine (hT.exp_neg_le hu _).trans ?_
    have hw : ∀ J : Finset E, 0 ≤ (1 + u) ^ (s \ J).card := fun J ↦ by positivity
    -- Only the part of `A g` in the vacuum on `I ∩ s` contributes.
    have h4 : blockNorm p o (weigh o (fun J ↦ (1 + u) ^ (s \ J).card)
        (WithLp.ofLp (creation σ f (WithLp.toLp 1 (A *ᵥ g))))) ≤
        blockNorm p o (weigh o (fun K ↦ (if Disjoint I K then (1 + u) ^ (s \ (I ∪ K)).card else 0) *
          blockNorm p o f) (A *ᵥ g)) := by
      refine blockNorm_weigh_le_of_block p o (fun K ↦ ?_)
        (fun h ↦ blockNorm p o (weigh o (fun J ↦ (1 + u) ^ (s \ J).card)
          (WithLp.ofLp (creation σ f (WithLp.toLp 1 h))))) ?_ (fun h h' ↦ ?_) (fun K h hh ↦ ?_) _
      · split_ifs <;> positivity
      · have h0 : weigh o (fun J ↦ (1 + u) ^ (s \ J).card)
            (WithLp.ofLp (creation σ f (WithLp.toLp 1 0))) = 0 := by
          rw [WithLp.toLp_zero, map_zero]
          funext x
          simp [weigh]
        rw [h0, blockNorm_zero]
      · rw [WithLp.toLp_add, map_add, WithLp.ofLp_add, weigh_add]
        exact blockNorm_add_le p o _ _
      · refine (blockNorm_weigh_creation_le p σ hw f hh).trans (le_of_eq ?_)
        rw [blockNorm_weigh_of_block p o (I := I) (by split_ifs <;> positivity) hf]
    refine h4.trans ?_
    calc _ ≤ blockNorm p o (weigh o (fun K ↦ (blockNorm p o f / (1 + u)) * (1 + u) ^ (s \ K).card)
          (A *ᵥ g₀)) := by
          refine blockNorm_mono p o fun x ↦ ?_
          simp only [weigh, norm_mul, Complex.norm_real]
          by_cases hd : Disjoint I (excited o x)
          · have hx : x e₀ = o e₀ := by
              by_contra h
              exact Finset.disjoint_left.1 hd heI ((mem_excited o).2 h)
            have h5 : (A *ᵥ g) x = (A *ᵥ g₀) x := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              change A x y * g y = A x y * g₀ y
              by_cases hxy : A x y = 0
              · rw [hxy, zero_mul, zero_mul]
              · have hy : y e₀ ≠ o e₀ := fun h ↦ hA.fill x y hxy e₀ hes h hx
                rw [hg₀, weigh, ite_eq_left ((mem_excited o).2 hy), Complex.ofReal_one, one_mul]
            rw [h5, ite_eq_left hd]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (blockNorm p o f),
              mul_right_comm, ← pow_succ]
            refine mul_le_mul_of_nonneg_right ?_ hf0
            have h6 : e₀ ∈ s \ excited o x := Finset.mem_sdiff.2
              ⟨hes, Finset.disjoint_left.1 hd heI⟩
            have h7 := card_sdiff_union_le hd hes heI
            have h8 : 1 ≤ (s \ excited o x).card := Finset.card_pos.2 ⟨e₀, h6⟩
            exact pow_le_pow_right₀ (by linarith) (by omega)
          · rw [ite_eq_right hd]
            simp only [norm_zero, zero_mul]
            positivity
      _ = blockNorm p o f / (1 + u) *
          blockNorm p o (weigh o (fun K ↦ (1 + u) ^ (s \ K).card) (A *ᵥ g₀)) :=
          blockNorm_weigh_mul p o (by positivity) _
      _ ≤ blockNorm p o f / (1 + u) * (c * (u * Q)) := by
          refine mul_le_mul_of_nonneg_left ((hA.bound g₀).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 hc
      _ = _ := by ring
  have h5 : WithLp.ofLp ((conjExp (creation σ T) (ofMatrix A) * creation σ f -
      creation σ f * conjExp (creation σ T) (ofMatrix A)) (ket o)) =
      WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (creation σ f (ket o))) +
        (-1 : ℂ) • WithLp.ofLp (creation σ f (conjExp (creation σ T) (ofMatrix A) (ket o))) := by
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, WithLp.ofLp_sub, neg_one_smul,
      sub_eq_add_neg]
  rw [h5]
  refine (blockNorm_add_le p o _ _).trans ?_
  rw [blockNorm_smul, norm_neg, norm_one, one_mul]
  refine (add_le_add h1 h3).trans (le_of_eq ?_)
  ring

/-- **The bound (B)**: if `θ^j q^{|s| - j} + u Q / (1 + u) ≤ μ j` for `1 ≤ j ≤ |s|`, then
`‖[e^{-T} A e^T, a†(f)] |o⟩‖ ≤ c μ ‖ |supp x ∩ s| f ‖` for every function `f`. -/
theorem IsFilling.blockNorm_commutator_le (hA : IsFilling p σ s A θ u c)
    (hT : IsSmallAt p σ s T u) (hY : 0 ≤ Y)
    (hθY : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j ≤ Y * j) {Q μ : ℝ} (hμ : 0 ≤ μ)
    (hQ : ∀ j : ℕ, 1 ≤ j → j ≤ s.card → θ ^ j * (1 + u * Y) ^ (s.card - j) ≤ Q)
    (hQμ : ∀ j : ℕ, 1 ≤ j → j ≤ s.card →
      θ ^ j * (1 + u * Y) ^ (s.card - j) + u * Q / (1 + u) ≤ μ * j) (f : Config X → ℂ) :
    blockNorm p o (WithLp.ofLp ((conjExp (creation σ T) (ofMatrix A) * creation σ f -
        creation σ f * conjExp (creation σ T) (ofMatrix A)) (ket o))) ≤
      c * μ * blockNorm p o (weigh o (fun I ↦ ((I ∩ s).card : ℝ)) f) := by
  have hc := hA.bound_nonneg
  set F := conjExp (creation σ T) (ofMatrix A)
  rw [← blockNorm_weigh_mul p o (by positivity)]
  refine blockNorm_weigh_le_of_block p o (fun I ↦ by positivity)
    (fun f ↦ blockNorm p o (WithLp.ofLp ((F * creation σ f - creation σ f * F) (ket o))))
    ?_ (fun f f' ↦ ?_) (fun I f hf ↦ ?_) f
  · have h0 : creation σ (0 : Config X → ℂ) = 0 := creation_zero σ
    rw [h0, mul_zero, zero_mul, sub_zero, zero_apply, WithLp.ofLp_zero, blockNorm_zero]
  · have h1 : F * creation σ (f + f') - creation σ (f + f') * F =
        (F * creation σ f - creation σ f * F) + (F * creation σ f' - creation σ f' * F) := by
      rw [creation_add, mul_add, add_mul]
      abel
    rw [h1, add_apply, WithLp.ofLp_add]
    exact blockNorm_add_le p o _ _
  · by_cases hI : (I ∩ s).Nonempty
    · refine (hA.blockNorm_commutator_le_of_block hT hY hθY hQ hf hI).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (blockNorm_nonneg p o f)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hQμ _ (Finset.card_pos.2 hI)
        (Finset.card_le_card Finset.inter_subset_right)) hc
    · have h1 : Commute F (creation σ f) := by
        refine commute_conjExp (commute_creation hT.central _)
          (hA.isLocal.commute_creation fun x hx e he ↦ ?_).symm
        by_contra h
        exact hI ⟨e, Finset.mem_inter.2 ⟨hf x hx ▸ (mem_excited o).2 h, he⟩⟩
      rw [h1.eq, sub_self, zero_apply, WithLp.ofLp_zero, blockNorm_zero]
      have := blockNorm_nonneg p o f
      positivity

/-- **The excitation of a site by a term elsewhere** is a commutator: for `A` local on `s` and
`e ∉ s`, the part of `e^{-T} A e^T |o⟩` excited at `e` is `[e^{-T} A e^T, a†(T')] |o⟩`, `T'` the
part of `T` excited at `e`. -/
theorem weigh_conjExp_creation_ket (hA : IsLocal σ s A) (hT : σ.IsCentralFun T) {e : E}
    (he : e ∉ s) :
    weigh o (fun I ↦ if e ∈ I then 1 else 0)
        (WithLp.ofLp (conjExp (creation σ T) (ofMatrix A) (ket o))) =
      WithLp.ofLp ((conjExp (creation σ T) (ofMatrix A) *
          creation σ (weigh o (fun I ↦ if e ∈ I then 1 else 0) T) -
        creation σ (weigh o (fun I ↦ if e ∈ I then 1 else 0) T) *
          conjExp (creation σ T) (ofMatrix A)) (ket o)) := by
  set N := diag (fun x : Config X ↦ if x e ≠ o e then (1 : ℂ) else 0) with hN
  set T' := weigh o (fun I ↦ if e ∈ I then 1 else 0) T
  set C := creation σ T
  set F := conjExp C (ofMatrix A) with hF
  have h1 : conjExp C N = N + creation σ T' :=
    conjExp_of_mul_eq (diag_mul_creation_excited σ e T) (commute_creation hT _).symm
  have h2 : N * ofMatrix A = ofMatrix A * N := by
    refine ext_ket fun y ↦ ?_
    ext w
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hN, diag_ket, map_smul, diag_apply,
      PiLp.smul_apply, ofMatrix_ket_apply, smul_eq_mul]
    by_cases h : A w y = 0
    · rw [h, mul_zero, mul_zero]
    · simp only [ne_eq, hA.excited_iff w y h e he]
  have hmul : ∀ B B' : L1 (Config X) →L[ℂ] L1 (Config X),
      conjExp C (B * B') = conjExp C B * conjExp C B' := fun B B' ↦ by
    simp only [conjExp]
    calc _ = NormedSpace.exp (-C) * B * 1 * B' * NormedSpace.exp C := by
          rw [mul_one]
          simp only [mul_assoc]
      _ = _ := by rw [← exp_mul_exp_neg C]; simp only [mul_assoc]
  have h3 : (N + creation σ T') * F = F * (N + creation σ T') := by
    rw [← h1, hF, ← hmul, ← hmul, h2]
  have h4 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) h3
  have h5 : N (ket o) = 0 := by rw [hN, diag_ket]; simp
  simp only [mul_apply_eq_comp, add_apply, h5, zero_add] at h4
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ← h4, add_sub_cancel_right]
  funext x
  rw [hN, diag_apply]
  simp only [weigh, mem_excited]
  split_ifs <;> simp

end Filling

end ProductVacuum

end LGT

end
