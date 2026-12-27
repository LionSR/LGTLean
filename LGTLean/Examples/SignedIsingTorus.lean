/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SignedIsingGauge

/-!
# The quantum Ising model with signs on two tori

`H_J = a Σ_e (1 - J_e σ_e σ_e') + b Σ_p (1 - F_p)` on the torus `(ℤ/L)²` with arbitrary signs `J`,
for parameters at which the finite criterion for the ferromagnet holds. `S` and `Q` are finite sets
of vertices and links of `ℤ²` in the square `|x_μ| ≤ r`, and `F_S B_Q` the operators of
`LGTLean/Examples/SignedIsingGauge.lean`.

* `LGT.Ising.exists_torus_box_le`: the mean of `F_S B_Q` on the torus differs from that in the box
  `|x_μ| ≤ m`, with free ends and the same signs, by at most `C_r e^{-κ m}`, for all `L ≥ L₀`,
  `L ≥ 2m + 2`, and all signs.
* `LGT.Ising.exists_two_tori_le`: **for two tori and two sets of signs with the same product around
  every plaquette in the box, the means of `F_S B_Q`, with the signs of the links in `Q`, differ
  by at most `C_r e^{-κ m}`.**

*Proof.* The couplings outside of the box are switched off (`LGT.Ising.exists_change_le`,
`LGT.Ising.groundMean_extendMatrix`). In the box the signs with given products around the plaquettes
are unique up to a change of the signs of the spins (`LGT.Ising.exists_boxPotential`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### Boxes -/

/-- The vertices of the box `|x_μ| ≤ m` in `ℤ²`. -/
abbrev BoxVertex (m : ℕ) : Type := {p : Fin 2 → ℤ // p ∈ Fintype.piFinset fun _ ↦ Icc (-(m : ℤ)) m}

theorem mem_boxVertex {m : ℕ} {p : Fin 2 → ℤ} :
    p ∈ (Fintype.piFinset fun _ ↦ Icc (-(m : ℤ)) m) ↔ ∀ μ, (p μ).natAbs ≤ m := by
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun μ ↦ ?_
  rw [mem_Icc]
  omega

/-- The links of the box: both ends are in the box. -/
abbrev BoxLink (m : ℕ) : Type :=
  {e : BoxVertex m × Fin 2 // e.1.1 + Pi.single e.2 1 ∈ Fintype.piFinset fun _ ↦ Icc (-(m : ℤ)) m}

/-- The start of a link of the box. -/
def boxSrc {m : ℕ} (e : BoxLink m) : BoxVertex m := e.1.1

/-- The end of a link of the box. -/
def boxDst {m : ℕ} (e : BoxLink m) : BoxVertex m := ⟨e.1.1.1 + Pi.single e.1.2 1, e.2⟩

/-- The start of a link of the torus. -/
abbrev torusSrc {L : ℕ} (e : (Fin 2 → ZMod L) × Fin 2) : Fin 2 → ZMod L := e.1

/-- The end of a link of the torus. -/
abbrev torusDst {L : ℕ} (e : (Fin 2 → ZMod L) × Fin 2) : Fin 2 → ZMod L := e.1 + Pi.single e.2 1

/-- The box on the torus. -/
def boxPoint (L : ℕ) {m : ℕ} (p : BoxVertex m) : Fin 2 → ZMod L := fun μ ↦ (p.1 μ : ZMod L)

/-- The links of the box on the torus. -/
def boxLinkPoint (L : ℕ) {m : ℕ} (e : BoxLink m) : (Fin 2 → ZMod L) × Fin 2 :=
  (boxPoint L e.1.1, e.1.2)

section Torus

variable {L : ℕ} [NeZero L] {m : ℕ}

theorem boxPoint_injective (hL : 2 * m + 2 ≤ L) :
    Function.Injective (boxPoint L : BoxVertex m → Fin 2 → ZMod L) := fun p q h ↦ by
  refine Subtype.ext (funext fun μ ↦ ?_)
  have h1 := mem_boxVertex.1 p.2 μ
  have h2 := mem_boxVertex.1 q.2 μ
  have h3 : ((p.1 μ : ℤ) : ZMod L) = (q.1 μ : ℤ) := congrFun h μ
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
  have h4 : q.1 μ - p.1 μ = 0 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
  omega

theorem boxLinkPoint_injective (hL : 2 * m + 2 ≤ L) :
    Function.Injective (boxLinkPoint L : BoxLink m → (Fin 2 → ZMod L) × Fin 2) := fun e e' h ↦ by
  have h1 := boxPoint_injective hL (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext h1 h2)

theorem torusDst_boxLinkPoint (e : BoxLink m) :
    torusDst (boxLinkPoint L e) = boxPoint L (boxDst e) := funext fun μ ↦ by
  change ((e.1.1.1 μ : ℤ) : ZMod L) + (Pi.single e.1.2 1 : Fin 2 → ZMod L) μ =
    ((e.1.1.1 μ + (Pi.single e.1.2 1 : Fin 2 → ℤ) μ : ℤ) : ZMod L)
  by_cases h : μ = e.1.2
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    push_cast
    rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    push_cast
    rfl

/-- The distance on the torus. -/
def planeDistance (u v : Fin 2 → ZMod L) : ℕ := ∑ μ, torusDist (u μ) (v μ)

theorem planeDistance_add_single (u v : Fin 2 → ZMod L) (μ : Fin 2) :
    planeDistance u v ≤ planeDistance u (v + Pi.single μ 1) + 1 ∧
      planeDistance u (v + Pi.single μ 1) ≤ planeDistance u v + 1 := by
  have h1 : ∀ ν, ν ≠ μ → (v + Pi.single μ 1 : Fin 2 → ZMod L) ν = v ν := fun ν h ↦ by
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have h2 : (v + Pi.single μ 1 : Fin 2 → ZMod L) μ = v μ + 1 := by
    rw [Pi.add_apply, Pi.single_eq_same]
  have h3 := torusDist_add_one_le (u μ) (v μ)
  have h4 := torusDist_le_add_one (u μ) (v μ)
  rw [planeDistance, planeDistance, Fin.sum_univ_two, Fin.sum_univ_two]
  have h5 : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  obtain rfl | rfl := h5 μ
  · rw [h2, h1 1 (by decide)]
    omega
  · rw [h2, h1 0 (by decide)]
    omega

/-- The distance of a vertex from a link. -/
def linkPlaneDistance (e : (Fin 2 → ZMod L) × Fin 2) (v : Fin 2 → ZMod L) : ℕ :=
  min (planeDistance (torusSrc e) v) (planeDistance (torusDst e) v)

/-- A link outside of the box is far from the vertices close to the origin. -/
theorem le_linkPlaneDistance (hL : 2 * m + 2 ≤ L) {e : (Fin 2 → ZMod L) × Fin 2}
    (he : e ∉ Set.range (boxLinkPoint L : BoxLink m → _)) {r : ℕ} {z : Fin 2 → ZMod L}
    (hz : ∀ μ, torusDist 0 (z μ) ≤ r) : m - r ≤ linkPlaneDistance e z := by
  -- one end is outside of the box
  have hbox : ∀ u : Fin 2 → ZMod L, (∀ μ, torusDist 0 (u μ) ≤ m) → ∃ p : BoxVertex m,
      boxPoint L p = u ∧ ∀ μ, p.1 μ = (u μ).valMinAbs := fun u hu ↦ by
    refine ⟨⟨fun μ ↦ (u μ).valMinAbs, mem_boxVertex.2 fun μ ↦ ?_⟩, funext fun μ ↦
      ZMod.coe_valMinAbs _, fun _ ↦ rfl⟩
    have := hu μ
    rwa [torusDist, sub_zero] at this
  have h1 : ∃ μ, m < torusDist 0 (torusSrc e μ) ∨ m < torusDist 0 (torusDst e μ) := by
    by_contra! h
    obtain ⟨p, hp, hp'⟩ := hbox (torusSrc e) fun μ ↦ (h μ).1
    obtain ⟨q, hq, hq'⟩ := hbox (torusDst e) fun μ ↦ (h μ).2
    have h2 : p.1 + Pi.single e.2 1 = q.1 := funext fun μ ↦ by
      have h3 : ((p.1 μ + (Pi.single e.2 1 : Fin 2 → ℤ) μ : ℤ) : ZMod L) = (q.1 μ : ℤ) := by
        have h4 := congrFun hq μ
        change ((q.1 μ : ℤ) : ZMod L) = e.1 μ + (Pi.single e.2 1 : Fin 2 → ZMod L) μ at h4
        have h5 : ((p.1 μ : ℤ) : ZMod L) = e.1 μ := congrFun hp μ
        rw [h4, ← h5]
        by_cases h6 : μ = e.2
        · rw [h6, Pi.single_eq_same, Pi.single_eq_same]; push_cast; rfl
        · rw [Pi.single_eq_of_ne h6, Pi.single_eq_of_ne h6]; push_cast; rfl
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h3
      have h6 := mem_boxVertex.1 p.2 μ
      have h7 := mem_boxVertex.1 q.2 μ
      have h8 : (Pi.single e.2 1 : Fin 2 → ℤ) μ = 0 ∨ (Pi.single e.2 1 : Fin 2 → ℤ) μ = 1 := by
        by_cases h6 : μ = e.2
        · rw [h6, Pi.single_eq_same]; exact .inr rfl
        · rw [Pi.single_eq_of_ne h6]; exact .inl rfl
      have h9 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; omega)
      rw [Pi.add_apply]
      omega
    exact he ⟨⟨(p, e.2), h2 ▸ q.2⟩, Prod.ext hp rfl⟩
  obtain ⟨μ, hμ⟩ := h1
  have h3 : torusDist 0 (torusSrc e μ) ≤ torusDist 0 (torusDst e μ) + 1 ∧
      torusDist 0 (torusDst e μ) ≤ torusDist 0 (torusSrc e μ) + 1 := by
    by_cases h6 : μ = e.2
    · have h7 : torusDst e μ = torusSrc e μ + 1 := by
        rw [h6]; change e.1 e.2 + (Pi.single e.2 1 : Fin 2 → ZMod L) e.2 = _
        rw [Pi.single_eq_same]
      rw [h7]
      exact ⟨torusDist_le_add_one _ _, torusDist_add_one_le _ _⟩
    · have h7 : torusDst e μ = torusSrc e μ := by
        change e.1 μ + (Pi.single e.2 1 : Fin 2 → ZMod L) μ = _
        rw [Pi.single_eq_of_ne h6, add_zero]
      rw [h7]
      omega
  have key : ∀ u : Fin 2 → ZMod L, m ≤ torusDist 0 (u μ) → m - r ≤ planeDistance u z :=
      fun u hu ↦ by
    have h4 := torusDist_triangle (0 : ZMod L) (z μ) (u μ)
    rw [torusDist_comm (z μ)] at h4
    have h5 : torusDist (u μ) (z μ) ≤ planeDistance u z :=
      single_le_sum (f := fun μ ↦ torusDist (u μ) (z μ)) (fun _ _ ↦ Nat.zero_le _) (mem_univ μ)
    have h6 := hz μ
    omega
  exact le_min (key _ (by omega)) (key _ (by omega))

/-- The sum over the links of a torus is bounded, uniformly in the size. -/
theorem sum_pow_linkPlaneDistance_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (z : Fin 2 → ZMod L) :
    ∑ e, ρ ^ linkPlaneDistance e z ≤ 4 * (2 / (1 - ρ)) ^ 2 := by
  have h1 : ∑ v : Fin 2 → ZMod L, ρ ^ planeDistance v z ≤ (2 / (1 - ρ)) ^ 2 := by
    have h2 : ∀ v : Fin 2 → ZMod L, ρ ^ planeDistance v z = ∏ μ, ρ ^ torusDist (z μ) (v μ) :=
      fun v ↦ by
        rw [planeDistance, ← prod_pow_eq_pow_sum]
        exact prod_congr rfl fun μ _ ↦ by rw [torusDist_comm]
    simp only [h2]
    rw [show ∑ v : Fin 2 → ZMod L, ∏ μ, ρ ^ torusDist (z μ) (v μ) =
      ∏ μ, ∑ x, ρ ^ torusDist (z μ) x by rw [prod_univ_sum, Fintype.piFinset_univ]]
    rw [Fin.prod_univ_two, sq]
    exact mul_le_mul (sum_pow_torusDist_le (z 0) hρ hρ1) (sum_pow_torusDist_le (z 1) hρ hρ1)
      (sum_nonneg fun _ _ ↦ pow_nonneg hρ _) (div_nonneg zero_le_two (sub_pos.2 hρ1).le)
  have h2 : ∀ e : (Fin 2 → ZMod L) × Fin 2, ρ ^ linkPlaneDistance e z ≤
      ρ ^ planeDistance e.1 z + ρ ^ planeDistance (e.1 + Pi.single e.2 1) z := fun e ↦ by
    rcases min_choice (planeDistance (torusSrc e) z) (planeDistance (torusDst e) z) with h | h <;>
      rw [linkPlaneDistance, h]
    · exact le_add_of_nonneg_right (pow_nonneg hρ _)
    · exact le_add_of_nonneg_left (pow_nonneg hρ _)
  refine (sum_le_sum fun e _ ↦ h2 e).trans ?_
  rw [sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  have h3 : ∀ μ : Fin 2, ∑ v : Fin 2 → ZMod L, ρ ^ planeDistance (v + Pi.single μ 1) z =
      ∑ v, ρ ^ planeDistance v z := fun μ ↦
    Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : Fin 2 → ZMod L)) fun v ↦ ρ ^ planeDistance v z
  simp only [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- At most eight links meet a given one. -/
theorem card_near_torus_le (j : (Fin 2 → ZMod L) × Fin 2) :
    #(near (fun e : (Fin 2 → ZMod L) × Fin 2 ↦ ({torusSrc e, torusDst e} : Finset _)) j) ≤ 8 := by
  let F : Fin 2 × Fin 2 × Bool → (Fin 2 → ZMod L) × Fin 2 := fun q ↦
    ((if q.2.1 = 0 then torusSrc j else torusDst j) - if q.2.2 then Pi.single q.1 1 else 0, q.1)
  refine (card_le_card (t := univ.image F) fun e he ↦ ?_).trans (card_image_le.trans (by simp))
  rw [mem_near, not_disjoint_iff] at he
  obtain ⟨u, h1, h2⟩ := he
  have h3 : ∃ i : Fin 2, (if i = 0 then torusSrc j else torusDst j) = u := by
    rcases mem_insert.1 h1 with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, (mem_singleton.1 h).symm⟩
  obtain ⟨i, hi⟩ := h3
  refine mem_image.2 ?_
  rcases mem_insert.1 h2 with h | h
  · refine ⟨(e.2, i, false), mem_univ _, Prod.ext ?_ rfl⟩
    change (if i = 0 then torusSrc j else torusDst j) - 0 = e.1
    rw [hi, sub_zero, h]
  · refine ⟨(e.2, i, true), mem_univ _, Prod.ext ?_ rfl⟩
    change (if i = 0 then torusSrc j else torusDst j) - Pi.single e.2 1 = e.1
    rw [hi, mem_singleton.1 h]
    exact add_sub_cancel_right _ _

end Torus

/-! ### A torus and a box -/

/-- The ferromagnet on the torus has a gap, from the form of `LGT.Ising.exists_low_spectrum`. -/
theorem hasFerroGap_torus {L : ℕ} [NeZero L] {a β g : ℝ} {δ : ℝ → ℝ} (hg : 0 < g)
    (H : ∀ Λ : ℝ, IsGreatest (Set.range
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))).eigenvalues) Λ →
      ∀ s : Fin 2 → ℤˣ, ∃ i₀,
        (∀ i, (isHermitian_twistedMatrix (l := L) (torusSign s) a (-(2 * β))).eigenvalues i ≤ Λ) ∧
        δ Λ ≤ (isHermitian_twistedMatrix (l := L) (torusSign s) a (-(2 * β))).eigenvalues i₀ ∧
        ∀ i, i ≠ i₀ →
          (isHermitian_twistedMatrix (l := L) (torusSign s) a (-(2 * β))).eigenvalues i ≤ Λ - g) :
    HasFerroGap (torusSrc (L := L)) torusDst (fun _ ↦ a) (-(2 * β)) g := by
  obtain ⟨j, hj⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))).eigenvalues
  obtain ⟨i₁, h1, -, h3⟩ := H _ ⟨⟨j, rfl⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ hj i⟩ 1
  simp only [torusSign_one, twistedMatrix_eq_graphMatrix] at h1 h3 hj
  have hij : j = i₁ := by
    by_contra hne
    linarith [h3 j hne]
  subst hij
  exact ⟨j, h3⟩

/-- The mean if the couplings outside of the box vanish. -/
theorem groundMean_box {L : ℕ} [NeZero L] {m : ℕ} {K x : (Fin 2 → ZMod L) × Fin 2 → ℝ} {b g : ℝ}
    (hb : 0 < b) (hg : 0 < g) (h : HasFerroGap (torusSrc (L := L)) torusDst K b g)
    (hx : ∀ e, |x e| ≤ K e) (hι : Function.Injective (boxPoint L : BoxVertex m → _))
    (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _))
    (h0 : ∀ e, e ∉ Set.range (boxLinkPoint L : BoxLink m → _) → x e = 0)
    (S : Finset (BoxVertex m)) (Q : Finset (BoxLink m)) :
    groundMean torusSrc torusDst x b
      (loopMatrix (torusSrc (L := L)) torusDst (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩)) =
        groundMean boxSrc boxDst (x ∘ boxLinkPoint L) b (loopMatrix boxSrc boxDst S Q) := by
  rw [← groundMean_extendMatrix hb hg h hx hι hφ (src' := boxSrc) (dst' := boxDst)
    (fun e ↦ rfl) (fun e ↦ torusDst_boxLinkPoint e) h0 (loopMatrix boxSrc boxDst S Q),
    extendMatrix_loopMatrix (src := torusSrc) (dst := torusDst) (src' := boxSrc)
      (dst' := boxDst) hι hφ (fun e ↦ rfl) fun e ↦ torusDst_boxLinkPoint e]

/-- The sum over links outside of the box, for vertices `Z` close to the origin. -/
theorem sum_outside_le {L : ℕ} [NeZero L] {m r : ℕ} {κ : ℝ} (hκ : 0 < κ) (hmL : 2 * m + 2 ≤ L)
    {Z : Finset (Fin 2 → ZMod L)} (hZ0 : Z.Nonempty) (hZr : ∀ z ∈ Z, ∀ μ, torusDist 0 (z μ) ≤ r)
    {F : Finset ((Fin 2 → ZMod L) × Fin 2)}
    (hF : ∀ e ∈ F, e ∉ Set.range (boxLinkPoint L : BoxLink m → _)) :
    ∑ e ∈ F, Real.exp (-(κ * (Z.inf' hZ0 (linkPlaneDistance e) : ℕ))) ≤
      Z.card * (Real.exp (-(κ / 2 * ((m - r : ℕ) : ℝ))) *
        (4 * (2 / (1 - Real.exp (-(κ / 2)))) ^ 2)) := by
  set ρ := Real.exp (-(κ / 2)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 : ∀ e ∈ F, Real.exp (-(κ * (Z.inf' hZ0 (linkPlaneDistance e) : ℕ))) ≤
      ∑ z ∈ Z, Real.exp (-(κ / 2 * ((m - r : ℕ) : ℝ))) * ρ ^ linkPlaneDistance e z := fun e he ↦ by
    obtain ⟨z, hz, h3⟩ := exists_mem_eq_inf' hZ0 (linkPlaneDistance e)
    rw [h3]
    refine le_trans ?_ (single_le_sum (f := fun z ↦ Real.exp (-(κ / 2 * ((m - r : ℕ) : ℝ))) *
      ρ ^ linkPlaneDistance e z) (fun z _ ↦ by positivity) hz)
    have h4 : ((m - r : ℕ) : ℝ) ≤ linkPlaneDistance e z :=
      Nat.cast_le.2 (le_linkPlaneDistance hmL (hF e he) (hZr z hz))
    rw [hρ, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  refine (sum_le_sum h2).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun z _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (sum_le_univ_sum_of_nonneg fun e ↦ pow_nonneg hρ0 _).trans
    (sum_pow_linkPlaneDistance_le hρ0 hρ1 z)

theorem norm_prod_sgnR {E : Type*} (J : E → ℤˣ) (Q : Finset E) :
    ‖((∏ e ∈ Q, sgnR (J e) : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_prod]
  refine prod_eq_one fun e _ ↦ ?_
  rcases sgnR_eq (J e) with h | h <;> rw [h] <;> norm_num

/-- The vertices of the torus with coordinates of at most `r`. -/
def originSquare (L r : ℕ) : Finset (Fin 2 → ZMod L) :=
  (Fintype.piFinset fun _ : Fin 2 ↦ Icc (-(r : ℤ)) r).image fun p μ ↦ (p μ : ZMod L)

theorem card_originSquare_le (L r : ℕ) : ((originSquare L r).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have h1 : (originSquare L r).card ≤ (2 * r + 1) ^ 2 := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  exact_mod_cast h1

theorem originSquare_nonempty (L r : ℕ) : (originSquare L r).Nonempty :=
  ⟨_, mem_image_of_mem _ ((mem_boxVertex (p := fun _ ↦ 0)).2 fun _ ↦ Nat.zero_le _)⟩

theorem torusDist_of_mem_originSquare {L r : ℕ} [NeZero L] {z : Fin 2 → ZMod L}
    (hz : z ∈ originSquare L r) (μ : Fin 2) : torusDist 0 (z μ) ≤ r := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
  have h1 := natAbs_valMinAbs_intCast_le (L := L) (p μ)
  rw [torusDist, sub_zero]
  exact h1.trans (mem_boxVertex.1 hp μ)

theorem loopMatrix_mem_originSquare {L : ℕ} [NeZero L] {m r : ℕ} {S : Finset (BoxVertex m)}
    {Q : Finset (BoxLink m)} (hS : ∀ p ∈ S, ∀ μ, (p.1 μ).natAbs ≤ r)
    (hQ : ∀ e ∈ Q, ∀ μ, ((boxSrc e).1 μ).natAbs ≤ r ∧ ((boxDst e).1 μ).natAbs ≤ r)
    (hι : Function.Injective (boxPoint L : BoxVertex m → _))
    (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _)) :
    loopMatrix (torusSrc (L := L)) torusDst (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩) ∈
      supportedOperators (fun _ : Fin 2 → ZMod L ↦ ℤ₂) (originSquare L r) := by
  have hmemZ : ∀ p : BoxVertex m, (∀ μ, (p.1 μ).natAbs ≤ r) → boxPoint L p ∈ originSquare L r :=
    fun p hp ↦ mem_image.2 ⟨p.1, mem_boxVertex.2 hp, rfl⟩
  refine loopMatrix_mem _ _ (fun v hv ↦ ?_) fun e he ↦ ?_
  · obtain ⟨p, hp, rfl⟩ := mem_map.1 hv
    exact hmemZ p (hS p hp)
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 he
    refine ⟨hmemZ _ fun μ ↦ (hQ q hq μ).1, ?_⟩
    change torusDst (boxLinkPoint L q) ∈ originSquare L r
    rw [torusDst_boxLinkPoint]
    exact hmemZ _ fun μ ↦ (hQ q hq μ).2

/-- Changes of the couplings on the torus. -/
theorem exists_change_torus_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C κ g : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < κ ∧ 0 < g ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      HasFerroGap (torusSrc (L := L)) torusDst (fun _ ↦ a) (-(2 * β)) g ∧
      ∀ {x x' : (Fin 2 → ZMod L) × Fin 2 → ℝ}, (∀ e, |x e| ≤ a) → (∀ e, |x' e| ≤ a) →
      ∀ (r : ℕ) {A : Matrix (Config fun _ : Fin 2 → ZMod L ↦ ℤ₂) (Config fun _ ↦ ℤ₂) ℂ},
        A ∈ supportedOperators (fun _ : Fin 2 → ZMod L ↦ ℤ₂) (originSquare L r) →
        ‖groundMean torusSrc torusDst x' (-(2 * β)) A -
          groundMean torusSrc torusDst x (-(2 * β)) A‖ ≤
            C * ((originSquare L r).card + 1) * ‖A‖ * ∑ e with x e ≠ x' e,
              Real.exp (-(κ * ((originSquare L r).inf' (originSquare_nonempty L r)
                (linkPlaneDistance e) : ℕ))) := by
  obtain ⟨_, _, g, _, hg, L₀, H⟩ := exists_low_spectrum ha hβ h
  obtain ⟨C, κ, hC, hκ, hchange⟩ := exists_change_le hg (v := 8 * a + 1) (by positivity) ha
  refine ⟨C, κ, g, L₀, hC, hκ, hg, fun L _ hL ↦ ?_⟩
  have hferro := hasFerroGap_torus hg (H L hL)
  refine ⟨hferro, fun {x x'} hx hx' r A hA ↦ ?_⟩
  exact hchange (src := torusSrc (L := L)) (dst := torusDst) (by linarith) hferro (fun _ ↦ le_rfl)
    (fun j ↦ by
      rw [sum_const, nsmul_eq_mul]
      have h2 : ((#(near (fun e : (Fin 2 → ZMod L) × Fin 2 ↦
        ({torusSrc e, torusDst e} : Finset _)) j) : ℕ) : ℝ) ≤ 8 := by
          exact_mod_cast card_near_torus_le j
      nlinarith) hx hx' (d := linkPlaneDistance)
    (fun e₀ e ↦ by
      obtain ⟨h2, h3⟩ := planeDistance_add_single (torusSrc e₀) e.1 e.2
      obtain ⟨h4, h5⟩ := planeDistance_add_single (torusDst e₀) e.1 e.2
      exact ⟨(min_le_min h2 h4).trans_eq (min_add_add_right _ _ _),
        (min_le_min h3 h5).trans_eq (min_add_add_right _ _ _)⟩)
    (fun e₀ ↦ by simp [linkPlaneDistance, planeDistance, torusDist_self])
    (fun e₀ ↦ by simp [linkPlaneDistance, planeDistance, torusDist_self])
    (r := fun e ↦ (originSquare L r).inf' (originSquare_nonempty L r) (linkPlaneDistance e))
    (fun e z hz ↦ inf'_le _ hz) hA

/-- The couplings with those outside of the box switched off. -/
def boxCoupling {L : ℕ} (m : ℕ) (x : (Fin 2 → ZMod L) × Fin 2 → ℝ) (e : (Fin 2 → ZMod L) × Fin 2) :
    ℝ :=
  open scoped Classical in
  if e ∈ Set.range (boxLinkPoint L : BoxLink m → _) then x e else 0

theorem abs_boxCoupling_le {L : ℕ} (m : ℕ) {x : (Fin 2 → ZMod L) × Fin 2 → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hx : ∀ e, |x e| ≤ a) (e : (Fin 2 → ZMod L) × Fin 2) :
    |boxCoupling m x e| ≤ a := by
  rw [boxCoupling]
  split_ifs
  · exact hx e
  · rwa [abs_zero]

theorem boxCoupling_of_notMem {L : ℕ} {m : ℕ} (x : (Fin 2 → ZMod L) × Fin 2 → ℝ)
    {e : (Fin 2 → ZMod L) × Fin 2} (h : e ∉ Set.range (boxLinkPoint L : BoxLink m → _)) :
    boxCoupling m x e = 0 := by
  rw [boxCoupling, ite_eq_right h]

theorem boxCoupling_boxLinkPoint {L : ℕ} {m : ℕ} (x : (Fin 2 → ZMod L) × Fin 2 → ℝ)
    (e : BoxLink m) : boxCoupling m x (boxLinkPoint L e) = x (boxLinkPoint L e) := by
  rw [boxCoupling, ite_eq_left (Set.mem_range_self e)]

/-- The mean in the box as a mean on the torus. -/
theorem signedLoopMean_box {L : ℕ} [NeZero L] {m : ℕ} {a b g : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hg : 0 < g) (h : HasFerroGap (torusSrc (L := L)) torusDst (fun _ ↦ a) b g)
    (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (hx : ∀ e, |a * sgnR (J e)| ≤ a)
    (hι : Function.Injective (boxPoint L : BoxVertex m → _))
    (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _))
    (S : Finset (BoxVertex m)) (Q : Finset (BoxLink m)) :
    signedLoopMean boxSrc boxDst (J ∘ boxLinkPoint L) a b S Q =
      ((∏ e ∈ Q.map ⟨_, hφ⟩, sgnR (J e) : ℝ) : ℂ) *
        groundMean torusSrc torusDst (boxCoupling m fun e ↦ a * sgnR (J e)) b
          (loopMatrix (torusSrc (L := L)) torusDst (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩)) := by
  have hbx : (boxCoupling m fun e ↦ a * sgnR (J e)) ∘ boxLinkPoint L =
      fun e : BoxLink m ↦ a * sgnR ((J ∘ boxLinkPoint L) e) := by
    funext e
    rw [Function.comp_apply, boxCoupling_boxLinkPoint (fun e ↦ a * sgnR (J e)) e,
      Function.comp_apply]
  have h1 : ∀ e, |boxCoupling m (fun e ↦ a * sgnR (J e)) e| ≤ a := abs_boxCoupling_le m ha hx
  have h0 : ∀ e, e ∉ Set.range (boxLinkPoint L : BoxLink m → _) →
      boxCoupling m (fun e ↦ a * sgnR (J e)) e = 0 := fun e he ↦ boxCoupling_of_notMem _ he
  have hm := groundMean_box (x := boxCoupling m fun e ↦ a * sgnR (J e)) hb hg h h1 hι hφ h0 S Q
  have hp : ∏ e ∈ Q.map ⟨_, hφ⟩, sgnR (J e) = ∏ e ∈ Q, sgnR ((J ∘ boxLinkPoint L) e) :=
    prod_map _ _ _
  rw [hm, hbx, hp, signedLoopMean]

/-- **The mean on a torus is close to that in a box**, uniformly in the torus and in the signs. -/
theorem exists_torus_box_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C κ : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < κ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ (m r : ℕ),
      2 * m + 2 ≤ L → ∀ (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (S : Finset (BoxVertex m))
      (Q : Finset (BoxLink m)), (∀ p ∈ S, ∀ μ, (p.1 μ).natAbs ≤ r) →
      (∀ e ∈ Q, ∀ μ, ((boxSrc e).1 μ).natAbs ≤ r ∧ ((boxDst e).1 μ).natAbs ≤ r) →
      ∀ (hι : Function.Injective (boxPoint L : BoxVertex m → _))
        (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _)),
        ‖signedLoopMean torusSrc torusDst J a (-(2 * β)) (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩) -
          signedLoopMean boxSrc boxDst (J ∘ boxLinkPoint L) a (-(2 * β)) S Q‖ ≤
            C * (2 * r + 1) ^ 4 * Real.exp (-(κ * ((m - r : ℕ) : ℝ))) := by
  obtain ⟨C, κ, g, L₀, hC, hκ, hg, H⟩ := exists_change_torus_le ha hβ h
  set ρ := Real.exp (-(κ / 2)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hρ' : 0 < 1 - ρ := sub_pos.2 hρ1
  refine ⟨C * 2 * (4 * (2 / (1 - ρ)) ^ 2), κ / 2, L₀, by positivity, by positivity, ?_⟩
  intro L _ hL m r hmL J S Q hS hQ hι hφ
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨hferro, hchange⟩ := H L hL
  have hxa : ∀ e, |a * sgnR (J e)| ≤ a := fun e ↦ by
    rw [abs_mul, abs_of_nonneg ha]
    rcases sgnR_eq (J e) with h | h <;> rw [h] <;> simp
  have hxa' := abs_boxCoupling_le m ha hxa
  -- the vertices that occur
  set Z := originSquare L r with hZ
  have hZcard := card_originSquare_le L r
  have hZ0 := originSquare_nonempty L r
  have hZr := fun z hz ↦ torusDist_of_mem_originSquare (L := L) (r := r) (z := z) hz
  set A := loopMatrix (torusSrc (L := L)) torusDst (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩) with hA
  have hAZ : A ∈ supportedOperators (fun _ : Fin 2 → ZMod L ↦ ℤ₂) Z :=
    loopMatrix_mem_originSquare hS hQ hι hφ
  -- switch off the couplings outside of the box
  have h1 := hchange hxa' hxa r hAZ
  -- the sum over the links outside of the box
  have hsum := sum_outside_le hκ hmL hZ0 hZr
    (F := {e | boxCoupling m (fun e ↦ a * sgnR (J e)) e ≠ a * sgnR (J e)}) fun e he h4 ↦
      (mem_filter.1 he).2 (ite_eq_left h4)
  rw [signedLoopMean_box ha hb hg hferro J hxa hι hφ, signedLoopMean, ← mul_sub, norm_mul,
    norm_prod_sgnR, one_mul]
  refine h1.trans ?_
  have hA1 : ‖A‖ ≤ 1 := norm_loopMatrix_le _ _
  set q := Real.exp (-(κ / 2 * ((m - r : ℕ) : ℝ))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set B := 4 * (2 / (1 - ρ)) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hs0 : (1 : ℝ) ≤ (2 * r + 1) ^ 2 := one_le_pow₀ (by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith)
  calc _ ≤ C * ((2 * r + 1) ^ 2 + (2 * r + 1) ^ 2) * 1 * ((2 * r + 1) ^ 2 * (q * B)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hZcard (by positivity))
    _ = _ := by ring

/-! ### Signs with given products around the plaquettes -/

/-- Signs on the links of a square with the product one around every plaquette are products of signs
at the vertices. -/
theorem exists_potential {m : ℤ} (h v : ℤ → ℤ → ℤˣ)
    (hflat : ∀ x y, -m ≤ x → x + 1 ≤ m → -m ≤ y → y + 1 ≤ m →
      h x y * v (x + 1) y * h x (y + 1) * v x y = 1) :
    ∃ k : ℤ → ℤ → ℤˣ, (∀ x y, -m ≤ y → v x y = k x y * k x (y + 1)) ∧
      ∀ x y, -m ≤ x → x + 1 ≤ m → -m ≤ y → y ≤ m → h x y = k x y * k (x + 1) y := by
  set A : ℤ → ℤˣ := fun x ↦ ∏ i ∈ range (x + m).toNat, h (-m + i) (-m) with hA
  set k : ℤ → ℤ → ℤˣ := fun x y ↦ A x * ∏ i ∈ range (y + m).toNat, v x (-m + i) with hk
  have hsucc : ∀ z : ℤ, -m ≤ z → (z + 1 + m).toNat = (z + m).toNat + 1 := fun z hz ↦ by omega
  have hz : ∀ z : ℤ, -m ≤ z → -m + (((z + m).toNat : ℕ) : ℤ) = z := fun z hz ↦ by omega
  have hsq : ∀ a b : ℤˣ, a * (a * b) = b := by decide
  have hA1 : ∀ x, -m ≤ x → A (x + 1) = A x * h x (-m) := fun x hx ↦ by
    rw [hA]
    dsimp only
    rw [hsucc x hx, prod_range_succ, hz x hx]
  have hk1 : ∀ x y, -m ≤ y → k x (y + 1) = k x y * v x y := fun x y hy ↦ by
    rw [hk]
    dsimp only
    rw [hsucc y hy, prod_range_succ, hz y hy, mul_assoc]
  refine ⟨k, fun x y hy ↦ by rw [hk1 x y hy, hsq], fun x y hx hx1 hy hy1 ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y = -m + n := ⟨(y + m).toNat, (hz y hy).symm⟩
  induction n generalizing y with
  | zero =>
    have h1 : y = -m := by omega
    have h2 : ∀ x, k x (-m) = A x := fun x ↦ by simp [hk]
    rw [h1, h2, h2, hA1 x hx, hsq]
  | succ n ih =>
    have h1 : y = (-m + n) + 1 := by omega
    have h2 := ih (-m + n) (by omega) (by omega) rfl
    have h3 := hflat x (-m + n) hx hx1 (by omega) (by omega)
    rw [h1, hk1 x _ (by omega), hk1 (x + 1) _ (by omega)]
    revert h2 h3
    generalize h x (-m + n) = a₁
    generalize h x (-m + n + 1) = a₂
    generalize v x (-m + n) = a₃
    generalize v (x + 1) (-m + n) = a₄
    generalize k x (-m + n) = a₅
    generalize k (x + 1) (-m + n) = a₆
    revert a₁ a₂ a₃ a₄ a₅ a₆
    decide

/-- The product of the signs around a plaquette of the torus. -/
def plaquetteProduct {L : ℕ} (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (x y : ZMod L) : ℤˣ :=
  J (![x, y], 0) * J (![x + 1, y], 1) * J (![x, y + 1], 0) * J (![x, y], 1)

/-- **Two sets of signs with the same products around the plaquettes of a box** differ in the box by
a change of the signs of the spins. -/
theorem exists_boxPotential {L L' m : ℕ} (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ)
    (J' : (Fin 2 → ZMod L') × Fin 2 → ℤˣ)
    (h : ∀ x y : ℤ, -(m : ℤ) ≤ x → x + 1 ≤ m → -(m : ℤ) ≤ y → y + 1 ≤ m →
      plaquetteProduct J x y = plaquetteProduct J' x y) :
    ∃ k : BoxVertex m → ℤˣ, ∀ e : BoxLink m, (J' ∘ boxLinkPoint L') e =
      k (boxSrc e) * (J ∘ boxLinkPoint L) e * k (boxDst e) := by
  obtain ⟨k, hk1, hk2⟩ := exists_potential (m := m)
    (fun x y ↦ J (![(x : ZMod L), y], 0) * J' (![(x : ZMod L'), y], 0))
    (fun x y ↦ J (![(x : ZMod L), y], 1) * J' (![(x : ZMod L'), y], 1))
    fun x y hx hx1 hy hy1 ↦ by
      have h1 := h x y hx hx1 hy hy1
      rw [plaquetteProduct, plaquetteProduct] at h1
      push_cast
      revert h1
      generalize J (![(x : ZMod L), y], 0) = a₁
      generalize J (![(x : ZMod L) + 1, y], 1) = a₂
      generalize J (![(x : ZMod L), (y : ZMod L) + 1], 0) = a₃
      generalize J (![(x : ZMod L), y], 1) = a₄
      generalize J' (![(x : ZMod L'), y], 0) = b₁
      generalize J' (![(x : ZMod L') + 1, y], 1) = b₂
      generalize J' (![(x : ZMod L'), (y : ZMod L') + 1], 0) = b₃
      generalize J' (![(x : ZMod L'), y], 1) = b₄
      revert a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
      decide
  refine ⟨fun p ↦ k (p.1 0) (p.1 1), fun e ↦ ?_⟩
  obtain ⟨⟨⟨p, hp⟩, μ⟩, he⟩ := e
  have h1 := mem_boxVertex.1 hp
  have h2 := mem_boxVertex.1 he
  have hcast : ∀ M : ℕ, boxPoint M (⟨p, hp⟩ : BoxVertex m) = ![(p 0 : ZMod M), (p 1 : ZMod M)] :=
    fun M ↦ funext fun ν ↦ by fin_cases ν <;> rfl
  have hfin : ∀ a b c d : ℤˣ, a * b = c * d → b = c * a * d := by decide
  have hμ : ∀ μ : Fin 2, μ = 0 ∨ μ = 1 := by decide
  refine hfin _ _ _ _ ?_
  change J (boxPoint L ⟨p, hp⟩, μ) * J' (boxPoint L' ⟨p, hp⟩, μ) =
    k (p 0) (p 1) * k ((p + Pi.single μ 1 : Fin 2 → ℤ) 0) ((p + Pi.single μ 1 : Fin 2 → ℤ) 1)
  rw [hcast, hcast]
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h2 0
  have h6 := h2 1
  obtain rfl | rfl := hμ μ
  · have e0 : (p + Pi.single 0 1 : Fin 2 → ℤ) 0 = p 0 + 1 := by simp
    have e1 : (p + Pi.single 0 1 : Fin 2 → ℤ) 1 = p 1 := by simp
    rw [e0] at h5 ⊢
    rw [e1]
    exact hk2 (p 0) (p 1) (by omega) (by omega) (by omega) (by omega)
  · have e0 : (p + Pi.single 1 1 : Fin 2 → ℤ) 0 = p 0 := by simp
    have e1 : (p + Pi.single 1 1 : Fin 2 → ℤ) 1 = p 1 + 1 := by simp
    rw [e0, e1]
    exact hk1 (p 0) (p 1) (by omega)

/-- **Two tori.** Only the products of the signs around the plaquettes in a box matter for the means
in the middle of the box, up to an exponentially small error. -/
theorem exists_two_tori_le {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C κ : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < κ ∧ ∀ (L L' : ℕ) [NeZero L] [NeZero L'], L₀ ≤ L → L₀ ≤ L' →
      ∀ (m r : ℕ), 2 * m + 2 ≤ L → 2 * m + 2 ≤ L' →
      ∀ (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (J' : (Fin 2 → ZMod L') × Fin 2 → ℤˣ),
      (∀ x y : ℤ, -(m : ℤ) ≤ x → x + 1 ≤ m → -(m : ℤ) ≤ y → y + 1 ≤ m →
        plaquetteProduct J x y = plaquetteProduct J' x y) →
      ∀ (S : Finset (BoxVertex m)) (Q : Finset (BoxLink m)),
      (∀ p ∈ S, ∀ μ, (p.1 μ).natAbs ≤ r) →
      (∀ e ∈ Q, ∀ μ, ((boxSrc e).1 μ).natAbs ≤ r ∧ ((boxDst e).1 μ).natAbs ≤ r) →
      ∀ (hι : Function.Injective (boxPoint L : BoxVertex m → _))
        (hφ : Function.Injective (boxLinkPoint L : BoxLink m → _))
        (hι' : Function.Injective (boxPoint L' : BoxVertex m → _))
        (hφ' : Function.Injective (boxLinkPoint L' : BoxLink m → _)),
        ‖signedLoopMean torusSrc torusDst J a (-(2 * β)) (S.map ⟨_, hι⟩) (Q.map ⟨_, hφ⟩) -
          signedLoopMean torusSrc torusDst J' a (-(2 * β)) (S.map ⟨_, hι'⟩) (Q.map ⟨_, hφ'⟩)‖ ≤
            C * (2 * r + 1) ^ 4 * Real.exp (-(κ * ((m - r : ℕ) : ℝ))) := by
  obtain ⟨C, κ, L₀, hC, hκ, H⟩ := exists_torus_box_le ha hβ h
  refine ⟨2 * C, κ, L₀, by positivity, hκ, ?_⟩
  intro L L' _ _ hL hL' m r hm hm' J J' hJ S Q hS hQ hι hφ hι' hφ'
  obtain ⟨k, hk⟩ := exists_boxPotential J J' hJ
  have h1 := H L hL m r hm J S Q hS hQ hι hφ
  have h2 := H L' hL' m r hm' J' S Q hS hQ hι' hφ'
  rw [signedLoopMean_gauge k hk a (by linarith) S Q] at h2
  rw [← norm_neg, neg_sub] at h2
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [sub_add_sub_cancel] at h3
  linarith

end LGT.Ising
