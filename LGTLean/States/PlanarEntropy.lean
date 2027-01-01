/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BoxEntropy
import LGTLean.States.PlanarCutoff

/-!
# The entropy near a point of the ground state of a planar Hamiltonian, from a cutoff

Let `Ω` be a normalized invariant ground state, with a gap `Δ` on the functions that are invariant
under a local symmetry (`LGT.LocalCutoff.IsPlanarGroundState`), of a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`) with links in any finite region of the plane, and let `Φ` be
the ground state of the Hamiltonian with the heights cut off at `⌈log (n + d(e, c))⌉`
(`LGT.LocalCutoff.posHeight`). For a set `B` of links at distance at most `n` from the point `c`,
**the entropies on `B` of `Φ` and of the normalized restriction of `Ω` to any larger box differ by
at most `n^{-s}`**, for `n ≥ n₀`, and so do the mutual informations `I(B : J)` with every set `J` of
links disjoint from `B` (`LGT.LocalCutoff.exists_isInvariantGroundState_entropy`). The number `n₀`
depends on the bounds of the Hamiltonian and of the tails, on `Δ` and on `s` only. The case of a gap
on all functions is `LGT.LocalCutoff.exists_abs_regionEntropy_posHeight_sub_le`.

*Proof.* `LGT.BoxEntropy.abs_regionEntropy_boxState_sub_le`. The logarithm of the number of states
of a link with height at most `M` is at most `log Z + β c (1 + M)^a`, so the logarithm of the
dimension of `B` is at most a power of `n`, and the distance of `Ω` and `Φ` is a smaller power.

**The gap is a hypothesis.** The statements mention no gauge theory.
-/

open LGT.FluxTail LGT.BoxEntropy Matrix ManyBody Filter
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-- The number of sites of a region within distance `m` of a point. -/
theorem card_le_of_supDist_le {Λ : Finset (ℤ × ℤ)} {S : Finset ↥Λ} {c : ℤ × ℤ} {m : ℕ}
    (hS : ∀ x ∈ S, supDist x.val c ≤ m) : S.card ≤ (2 * m + 1) ^ 2 := by
  have h1 : S.card ≤ (Finset.Icc (c.1 - m) (c.1 + m) ×ˢ Finset.Icc (c.2 - m) (c.2 + m)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ ?_) Subtype.val_injective.injOn
    have := hS x hx
    simp only [supDist] at this
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

/-- The constant in the bound of the logarithm of the number of states of a link. -/
def PlanarBounds.logStates (D : PlanarBounds) : ℝ := |Real.log D.Z| + D.β * D.c

theorem PlanarBounds.logStates_nonneg (D : PlanarBounds) : 0 ≤ D.logStates :=
  add_nonneg (abs_nonneg _) (mul_nonneg D.β_nonneg D.c_nonneg)

/-- **The power of the tails of the heights** that the proof of the area law uses. -/
def PlanarBounds.tailPower (D : PlanarBounds) : ℕ := 8 * D.a + 422

section Links

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P] {D : PlanarBounds}
  {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ}

/-- The logarithm of the number of states with height at most `M`, as a power of `1 + M`. -/
theorem IsPlanarHamiltonian.log_card_le_pow (h : IsPlanarHamiltonian D pos T S f u o) (e : 𝔼)
    {M : ℕ} {s : Finset κ} (hs : ∀ l ∈ s, f l ≤ M) :
    Real.log s.card ≤ D.logStates * (1 + M) ^ D.a := by
  have h1 : (1 : ℝ) ≤ (1 + M) ^ D.a :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg D.logStates_nonneg (by linarith)
  · have : Nonempty 𝔼 := ⟨e⟩
    have h2 := h.log_card_le hs hne
    have h3 := le_abs_self (Real.log D.Z)
    have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.log D.Z))
    rw [PlanarBounds.logStates, add_mul]
    linarith

omit [DecidableEq 𝔼] in
/-- At most `9 b n²` links have a position within distance `n` of a point. -/
theorem card_le_of_supDist_pos_le {b : ℕ}
    (hb : ∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ b) {n : ℕ} (hn : 1 ≤ n) {c : ℤ × ℤ}
    {B : Finset 𝔼} (hB : ∀ e ∈ B, supDist (pos e).val c ≤ n) : B.card ≤ 9 * b * n ^ 2 := by
  classical
  have h1 : (B.image pos).card ≤ (2 * n + 1) ^ 2 := card_le_of_supDist_le (c := c) fun x hx ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact hB e he
  calc B.card ≤ b * (B.image pos).card := Finset.card_le_mul_card_image _ _ fun v _ ↦
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans (hb v)
    _ ≤ b * (9 * n ^ 2) := Nat.mul_le_mul_left _ (h1.trans (by nlinarith))
    _ = _ := by ring

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem posHeight_le_two_mul {n : ℕ} (hn : 1 ≤ n) {c : ℤ × ℤ} {e : 𝔼}
    (he : supDist (pos e).val c ≤ n) : (posHeight pos n c e : ℝ) ≤ 2 * n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (supDist (pos e).val c : ℝ) ≤ n := by exact_mod_cast he
  have h3 : (0 : ℝ) ≤ supDist (pos e).val c := Nat.cast_nonneg _
  have h4 := Nat.ceil_lt_add_one (Real.log_nonneg (by linarith :
    (1 : ℝ) ≤ n + (supDist (pos e).val c : ℝ)))
  have h5 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + (supDist (pos e).val c : ℝ))
  rw [posHeight]
  linarith

end Links

/-- **The entropy near a point, with constants that do not depend on the region.** For all bounds
`D`, every gap `Δ > 0`, every power `s` and all numbers `p ≥ 4 (s + a) + 18` and `m` there is `n₀`
with the following property. Let `Ω` be a ground state of a planar Hamiltonian with the bounds `D`,
on links in any finite region, that is invariant under a local symmetry, with the gap `Δ` on the
invariant functions and the tails `e^{-p M}`, `M ≥ m` (`LGT.LocalCutoff.IsPlanarGroundState`). Let
`c` be a point and `n ≥ n₀`. The Hamiltonian with the heights cut off at `⌈log (n + d(e, c))⌉` has
an invariant ground state `Φ`, with a gap of at least `Δ / 2` on the invariant functions, and
`‖Ω - Φ‖ ≤ n^{-s}`. For every set `B` of links with positions at distance at most `n` from `c`, and
every box `s'` that contains the cutoff, the entropy on `B` of the normalized restriction of `Ω` to
`s'` differs from the entropy on `B` of `Φ` by at most `n^{-s}`. The same holds for the mutual
information `I(B : J)`, `J` any set of links disjoint from `B`, of any size and at any distance.

**The gap `Δ` is a hypothesis.** -/
theorem exists_isInvariantGroundState_entropy (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) {s p : ℕ}
    (hp : 4 * (s + D.a) + 18 ≤ p) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {𝔼 κ P W : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ]
      [Fintype P] [Fintype W] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
      {o : κ} {𝒰 : W → Set (𝔼 → Matrix κ κ ℂ)} {Sg : W → Finset 𝔼} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → IsPlanarHamiltonian D pos T S f u o →
      ∀ (hΩ : IsPlanarGroundState D pos T f u 𝒰 Sg p m Ω E₀ Δ) (c : ℤ × ℤ),
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (Config fun e ↦ ↥(states f (posHeight pos n c e)))),
        IsInvariantGroundState (hΩ.symmetry.boxSymmetry (posHeight pos n c))
          (boxMatrix (boxConfig fun e ↦ states f (posHeight pos n c e))
            (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) Φ E₁ (Δ / 2) ∧
        ‖Ω - boxIncl (boxConfig fun e ↦ states f (posHeight pos n c e)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
        ∀ B : Finset 𝔼, (∀ e ∈ B, supDist (pos e).val c ≤ n) →
          ∀ s' : 𝔼 → Finset κ, (∀ e, states f (posHeight pos n c e) ⊆ s' e) →
            |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ ∧
            ∀ J : Finset 𝔼, Disjoint B J →
              |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
                ((n : ℝ) ^ s)⁻¹ := by
  -- the distance `n^{-2 (s + a + 3)}`
  set σ : ℕ := 2 * (s + D.a + 3) with hσ
  obtain ⟨n₁, H⟩ := exists_isInvariantGroundState_posHeight D hΔ (s := σ) (p := p) (by omega) m
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Real.exp m)
  set K : ℝ := 9 * D.b * (D.logStates * 3 ^ D.a) with hK
  have hK0 : 0 ≤ K := by have := D.logStates_nonneg; positivity
  have hC2 := two_le_transferConst D.a
  have hC0 : 0 ≤ transferConst D.a := by linarith
  obtain ⟨n₃, hn₃⟩ := exists_nat_ge (max (18 * (D.b : ℝ)) (transferConst D.a * 8 * (1 + K)))
  refine ⟨max (max n₁ n₂) (max n₃ 2), 
    fun n hn {𝔼 κ P W} _ _ _ _ _ {Λ pos T S f u o 𝒰 Sg Ω E₀} hne h hΩ c ↦ ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  obtain ⟨E, Φ, hΦg, hd⟩ := H n hn1 hne h hΩ c
  have hΦ := hΦg.norm_eq_one
  have hΩ1 := hΩ.ground.norm_eq_one
  have hnm : Real.exp m ≤ n := hn₂.trans (by exact_mod_cast hn2)
  have hN2 : (2 : ℝ) ≤ n := by exact_mod_cast hn4
  have hN1 : (1 : ℝ) ≤ n := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have hn₃' : max (18 * (D.b : ℝ)) (transferConst D.a * 8 * (1 + K)) ≤ n :=
    hn₃.trans (by exact_mod_cast hn3)
  refine ⟨E, Φ, hΦg, hd.trans ?_, fun B hB s' hs' ↦ ?_⟩
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by omega))
  set δ : ℝ := ((n : ℝ) ^ σ)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [hδ, one_div]
    refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ n ^ 1 := by rw [pow_one]; exact hN2
      _ ≤ n ^ σ := pow_le_pow_right₀ hN1 (by omega)
  have hcard : (B.card : ℝ) ≤ 9 * D.b * n ^ 2 := by
    exact_mod_cast card_le_of_supDist_pos_le h.card_pos_le (by omega) hB
  -- the tails of the links of `B`
  have hlink (e : 𝔼) (j : ℕ) : ‖cut {k : 𝔼 → κ | posHeight pos n c e + j < f (k e)} Ω‖ ≤
      ((n : ℝ) ^ (σ + 3))⁻¹ * Real.exp (-(j / 4 : ℝ)) := by
    refine (hΩ.norm_cut_posHeight_le (s := σ + 3) (by omega) hnm c e j).trans ?_
    have h2 : Real.exp (-(((σ + 3 : ℕ) : ℝ) * Real.log n)) = ((n : ℝ) ^ (σ + 3))⁻¹ := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hN0]
    rw [← h2, ← Real.exp_add, Real.exp_le_exp]
    have h3 : (1 : ℝ) ≤ ((σ + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ σ + 3)
    have h4 : Real.log n ≤ posHeight pos n c e :=
      (Real.log_le_log hN0 (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
        (log_le_posHeight n c e)
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h3)
    have h6 : (j : ℝ) / 4 ≤ ((σ + 3 : ℕ) : ℝ) * j := by
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast at h5 h6 ⊢
    linarith
  have htailB (j : ℕ) : ‖cut {k : 𝔼 → κ | ∃ e ∈ B, posHeight pos n c e + j < f (k e)} Ω‖ ≤
      δ / 2 * Real.exp (-(j / 4 : ℝ)) := by
    refine (norm_cut_le_sum B (S := fun e ↦ {k : 𝔼 → κ | posHeight pos n c e + j < f (k e)})
      (fun l hl ↦ hl) Ω).trans ?_
    refine (Finset.sum_le_card_nsmul B _ _ fun e _ ↦ hlink e j).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc (B.card : ℝ) * ((n : ℝ) ^ (σ + 3))⁻¹ ≤ 9 * D.b * n ^ 2 * ((n : ℝ) ^ (σ + 3))⁻¹ := by gcongr
      _ = 18 * D.b / n * (δ / 2) := by
        rw [hδ, pow_add]
        field_simp
        ring
      _ ≤ 1 * (δ / 2) := by
        gcongr
        rw [div_le_one hN0]
        exact (le_max_left _ _).trans hn₃'
      _ = _ := one_mul _
  -- the logarithm of the dimension of `B`
  have hdim (j : ℕ) : ∑ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ posHeight pos n c e + j).card ≤
      K * (n : ℝ) ^ (D.a + 2) * (1 + j) ^ D.a := by
    have h1 : ∀ e ∈ B, Real.log ((s' e).filter fun l ↦ f l ≤ posHeight pos n c e + j).card ≤
        D.logStates * 3 ^ D.a * (n : ℝ) ^ D.a * (1 + j) ^ D.a := fun e he ↦ by
      refine (h.log_card_le_pow e fun l hl ↦ (Finset.mem_filter.1 hl).2).trans ?_
      have h2 := posHeight_le_two_mul (by omega : 1 ≤ n) (hB e he)
      have h3 : (0 : ℝ) ≤ posHeight pos n c e := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h5 : 1 + ((posHeight pos n c e + j : ℕ) : ℝ) ≤ 3 * n * (1 + j) := by
        push_cast
        nlinarith
      have h6 := D.logStates_nonneg
      calc _ ≤ D.logStates * (3 * n * (1 + j)) ^ D.a := by gcongr
        _ = _ := by rw [mul_pow, mul_pow]; ring
    refine (Finset.sum_le_card_nsmul B _ _ h1).trans ?_
    have h6 := D.logStates_nonneg
    rw [nsmul_eq_mul]
    calc _ ≤ 9 * D.b * (n : ℝ) ^ 2 * (D.logStates * 3 ^ D.a * (n : ℝ) ^ D.a * (1 + j) ^ D.a) := by
          gcongr
      _ = _ := by rw [hK, pow_add]; ring
  have hsqrt : √δ = ((n : ℝ) ^ (s + D.a + 3))⁻¹ := by
    rw [hδ, Real.sqrt_inv, hσ, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  have hhalf := ((norm_cut_compl_le_norm_sub Ω Φ).trans hd).trans hδhalf
  have hD0 : 0 ≤ K * (n : ℝ) ^ (D.a + 2) := by positivity
  have hfin {C : ℝ} (hC0' : 0 ≤ C) (hC : C ≤ 8) :
      transferConst D.a * C * √δ * (1 + K * (n : ℝ) ^ (D.a + 2)) ≤ ((n : ℝ) ^ s)⁻¹ := by
    have h1 : 1 + K * (n : ℝ) ^ (D.a + 2) ≤ (1 + K) * (n : ℝ) ^ (D.a + 2) := by
      have := one_le_pow₀ (n := D.a + 2) hN1
      linarith
    rw [hsqrt]
    calc _ ≤ transferConst D.a * 8 * ((n : ℝ) ^ (s + D.a + 3))⁻¹ *
          ((1 + K) * (n : ℝ) ^ (D.a + 2)) := by gcongr
      _ = transferConst D.a * 8 * (1 + K) / n * ((n : ℝ) ^ s)⁻¹ := by
        rw [show s + D.a + 3 = s + (D.a + 2) + 1 by ring, pow_succ, pow_add _ s]
        field_simp
      _ ≤ 1 * ((n : ℝ) ^ s)⁻¹ := by
        gcongr
        rw [div_le_one hN0]
        exact (le_max_right _ _).trans hn₃'
      _ = _ := one_mul _
  have hM : ∀ e ∈ B, ∀ l ∈ states f (posHeight pos n c e), f l ≤ posHeight pos n c e :=
    fun e _ l hl ↦ h.mem_states.1 hl
  exact ⟨(abs_regionEntropy_boxState_sub_le hΩ1 hΦ hd hhalf B hM htailB hD0 hs'
      hdim).trans (hfin (by norm_num) (by norm_num)),
    fun J hBJ ↦ (abs_regionMutualInformation_boxState_sub_le hΩ1 hΦ hd hhalf hBJ hM
      htailB hD0 hs' hdim).trans (hfin (by norm_num) le_rfl)⟩

/-- **The entropy near a point, from a gap on all functions**: the case of the symmetry without
members of `LGT.LocalCutoff.exists_isInvariantGroundState_entropy`. The Hamiltonian with the heights
cut off at `⌈log (n + d(e, c))⌉` has a unique ground state `Φ`, with a gap of at least `Δ / 2`.

**The gap `Δ` is a hypothesis.** -/
theorem exists_abs_regionEntropy_posHeight_sub_le (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ]
      [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → IsPlanarHamiltonian D pos T S f u o →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ c : ℤ × ℤ,
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (Config fun e ↦ states f (posHeight pos n c e))),
        ‖Φ‖ = 1 ∧
        IsGapped (boxMatrix (boxConfig fun e ↦ states f (posHeight pos n c e))
          (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ (Δ / 2) ∧
        groundSpace (boxMatrix (boxConfig fun e ↦ states f (posHeight pos n c e))
          (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ = Submodule.span ℂ {Φ} ∧
        ‖Ω - boxIncl (boxConfig fun e ↦ states f (posHeight pos n c e)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ ∧
        ∀ B : Finset 𝔼, (∀ e ∈ B, supDist (pos e).val c ≤ n) →
          ∀ s' : 𝔼 → Finset κ, (∀ e, states f (posHeight pos n c e) ⊆ s' e) →
            |regionEntropy (boxState Ω s') B - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ ∧
            ∀ J : Finset 𝔼, Disjoint B J →
              |regionMutualInformation (boxState Ω s') B J - regionMutualInformation Φ B J| ≤
                ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨m, Hm⟩ := exists_isPlanarGroundState D (4 * (s + D.a) + 18)
  obtain ⟨n₀, H⟩ := exists_isInvariantGroundState_entropy D hΔ (s := s) le_rfl m
  refine ⟨n₀, fun n hn {𝔼 κ P} _ _ _ _ {Λ pos T S f u o Ω E₀} hne h hΩ c ↦ ?_⟩
  obtain ⟨E₁, Φ, hΦ, hd, H'⟩ := H n hn hne h (Hm h hΔ.le hΩ) c
  have hT : IsSelfAdjoint (∑ p, T p) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun p _ ↦ h.isSelfAdjoint p
  obtain ⟨hgap, hspan⟩ := hΦ.isGapped (isHermitian_boxMatrix hT) (half_pos hΔ) fun v a ha ↦ by
    obtain ⟨w, -⟩ := Set.mem_iUnion.1 ha
    exact w.elim
  exact ⟨E₁, Φ, hΦ.norm_eq_one, hgap, hspan, hd, H'⟩

end LocalCutoff

end LGT

end
