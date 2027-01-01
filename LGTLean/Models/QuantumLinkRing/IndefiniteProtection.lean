/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkRing.FourSites
import LGTLean.Models.QuantumLinkRing.SourceState
import LGTLean.Net.Leakage.SeparatedSector

/-!
# The initial state of the source is protected for all times on four sites, if the mass is not zero

Consider the faulty quantum link model `H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` of
arXiv:2104.07040v1 with link spin `1/2` on the ring with four sites, and the initial state of the
source, without particles and with alternating links. If `J ≠ 0` and `μ ≠ 0`, then the gauge
violation is at most `C / V²` for **all** times
(`LGT.QuantumLinkRing.exists_forall_gaugeViolation_le`). This is what the source finds numerically
for the noncompliant sequence.

The reason is not a protection of the gauge symmetry in general. The reflections of the ring split
the initial state into an even and an odd part. For the even part `H₀` has, in units with
`H₀ = κ T + μ n` (`LGT.QuantumLinkRing.hamiltonian_four`), on the configurations with Gauss's law
the characteristic polynomial `x³ - 6 μ x² + (8 μ² - 6 κ²) x + 8 μ κ²`, and on the rest with the
same value of the protection the eigenvalues `2 μ` and `μ ± √(μ² + 2 κ²)`. The resultant is, up to a
constant, `μ² κ¹⁰`. For the odd part the eigenvalue on the rest is `2 μ`, and the resultant is a
multiple of `κ⁶`. So for `κ μ ≠ 0` there is no resonance in any order, and
`ManyBody.exists_forall_norm_mulVec_exp_le` applies. At `μ = 0` this fails, and on ten sites the
violation does reach a constant (`LGT.QuantumLinkRing.exists_le_gaugeViolation_sourceConfig`).

**Scope restriction (link spin 1/2):** the source has an arbitrary link spin `S`. See
`docs/paper-gaps/vlhh21_noncompliant_sequence.tex`.

## Main results

* `LGT.QuantumLinkRing.exists_forall_gaugeViolation_le`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace QuantumLinkRing

open ManyBody.GaussianSum (intVec)

/-! ### The rest -/

/-- The two kinds of configurations of the rest. -/
def IsRestCase (c : Config 4) : Prop :=
  (neighbours c = [] ∧ occupation c = 2) ∨
    (((occupation c = 0 ∧ ∃ j, reflect j c = c) ∨ occupation c = 2) ∧
      (∀ b ∈ neighbours c, IsRest b ∧ neighbours b ≠ [] ∧ occupation c + occupation b = 2) ∧
        neighbours c ≠ [] ∧ ∃ j, ((neighbours c).flatMap neighbours).Perm [c, reflect j c])

instance (c : Config 4) : Decidable (IsRestCase c) := by
  unfold IsRestCase
  infer_instance

/-- **The configurations of the rest.** Either nothing hops and two sites are occupied; or there are
no particles and a reflection fixes the configuration, or there are two particles, and in both cases
the hops lead to the other kind, and two hops lead back or to the image under a reflection. -/
theorem isRest_cases : ∀ c, IsRest c → IsRestCase c := by decide +kernel

private theorem isRest_or : ∀ c, IsRest c ∨
    ((neighbours c).all fun b ↦ !decide (IsRest b)) = true := by
  decide +kernel

theorem not_isRest_neighbour (c : Config 4) (h : ¬IsRest c) : ∀ b ∈ neighbours c, ¬IsRest b :=
  fun b hb ↦ by simpa using List.all_eq_true.mp ((isRest_or c).resolve_left h) b hb

private theorem sum_map_flatMap (l : List (Config 4)) (f : Config 4 → List (Config 4))
    (v : Config 4 → ℂ) : ((l.flatMap f).map v).sum = (l.map fun b ↦ ((f b).map v).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

/-! ### The hopping on the rest -/

section Rest

variable {w : Config 4 → ℂ} {k : ℂ}

/-- The values of a vector under a reflection. -/
theorem apply_reflect (j : Fin 4) (v : Config 4 → ℂ) (c : Config 4) :
    (reflectMatrix j *ᵥ v) c = v (reflect j c) := by
  rw [reflectMatrix, mulVec, dotProduct, sum_eq_single (reflect j c)]
  · rw [moveMatrix, of_apply, reflect_reflect, ite_eq_left rfl, one_mul]
  · intro b _ hb
    rw [moveMatrix, of_apply, ite_eq_right, zero_mul]
    intro h
    exact hb (by rw [← Option.some.inj h, reflect_reflect])
  · exact fun h ↦ absurd (mem_univ _) h

theorem occupationMatrix_mulVec (v : Config 4 → ℂ) (c : Config 4) :
    (occupationMatrix *ᵥ v) c = occupation c * v c := by
  rw [occupationMatrix, mulVec_diagonal]

variable (hw : ∀ c, ¬IsRest c → w c = 0)
include hw

theorem hop_eq_zero_of_not {c : Config 4} (h : ¬IsRest c) : (hopTotal *ᵥ w) c = 0 := by
  rw [hopTotal_mulVec]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  exact hw b (not_isRest_neighbour c h b hb)

/-- `T n w + n T w = 2 T w`. -/
theorem hop_occupation (c : Config 4) : (hopTotal *ᵥ (occupationMatrix *ᵥ w)) c =
    (2 - occupation c) * (hopTotal *ᵥ w) c := by
  by_cases h : IsRest c
  · rcases isRest_cases c h with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · simp [hopTotal_mulVec, h1]
    · rw [hopTotal_mulVec, hopTotal_mulVec, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
      have h2 : ((occupation c + occupation b : ℤ) : ℂ) = 2 := by rw [(h1 b hb).2.2]; norm_num
      push_cast at h2
      rw [occupationMatrix_mulVec]
      linear_combination w b * h2
  · have hw' : ∀ c, ¬IsRest c → (occupationMatrix *ᵥ w) c = 0 := fun c h ↦ by
      rw [occupationMatrix_mulVec, hw c h, mul_zero]
    rw [hop_eq_zero_of_not hw' h, hop_eq_zero_of_not hw h, mul_zero]

/-- `n (n - 2) w = 0`. -/
theorem occupation_mul (c : Config 4) : (occupation c : ℂ) * (occupation c * w c) =
    2 * (occupation c * w c) := by
  by_cases h : IsRest c
  · have h1 : occupation c = 0 ∨ occupation c = 2 := by
      rcases isRest_cases c h with ⟨-, h1⟩ | ⟨h1 | h1, -⟩
      exacts [.inr h1, .inl h1.1, .inr h1]
    rcases h1 with h1 | h1 <;> simp [h1]
  · rw [hw c h]
    simp

variable (hk : ∀ j c, w (reflect j c) = k * w c)
include hk

/-- `T² w = (1 + k) w` where something hops, and `T w = 0` where nothing does. -/
theorem hop_hop (c : Config 4) : (hopTotal *ᵥ (hopTotal *ᵥ w)) c =
    if neighbours c = [] then 0 else (1 + k) * w c := by
  by_cases h : IsRest c
  · rcases isRest_cases c h with ⟨h1, -⟩ | ⟨-, -, h1, j, h2⟩
    · simp [hopTotal_mulVec, h1]
    · rw [ite_eq_right h1, hopTotal_mulVec]
      have h3 : ((neighbours c).map (hopTotal *ᵥ w)).sum =
          (((neighbours c).flatMap neighbours).map w).sum := by
        rw [sum_map_flatMap]
        exact congrArg List.sum (List.map_congr_left fun b _ ↦ hopTotal_mulVec w b)
      rw [h3, (h2.map w).sum_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hk]
      ring
  · have hw' : ∀ c, ¬IsRest c → (hopTotal *ᵥ w) c = 0 := fun c h ↦ hop_eq_zero_of_not hw h
    rw [hop_eq_zero_of_not hw' h, hw c h, mul_zero, ite_self]

omit hw in
/-- The hopping commutes with the reflections. -/
theorem hop_reflect (j : Fin 4) (c : Config 4) :
    (hopTotal *ᵥ w) (reflect j c) = k * (hopTotal *ᵥ w) c := by
  have h1 : reflectMatrix j *ᵥ w = k • w := funext fun c ↦ by
    rw [apply_reflect, hk, Pi.smul_apply, smul_eq_mul]
  rw [← apply_reflect j (hopTotal *ᵥ w) c, mulVec_mulVec, (commute_reflect_hopTotal j).eq,
    ← mulVec_mulVec, h1, mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- **The odd part of the rest**: `T w = 0` and `n w = 2 w`. -/
theorem odd_rest (hk1 : k = -1) (c : Config 4) :
    (hopTotal *ᵥ w) c = 0 ∧ (occupation c : ℂ) * w c = 2 * w c := by
  subst hk1
  have h0 : ∀ {f : Config 4 → ℂ} {c : Config 4}, (∀ j c, f (reflect j c) = -1 * f c) →
      (∃ j, reflect j c = c) → f c = 0 := fun {f c} hf ⟨j, hj⟩ ↦ by
    have h1 := hf j c
    rw [hj] at h1
    linear_combination (1 / 2) * h1
  have hocc : ∀ c, IsRest c → occupation c ≠ 2 → w c = 0 := fun c h h2 ↦ by
    rcases isRest_cases c h with ⟨-, h1⟩ | ⟨h1 | h1, -⟩
    exacts [absurd h1 h2, h0 hk h1.2, absurd h1 h2]
  by_cases h : IsRest c
  · constructor
    · rcases isRest_cases c h with ⟨h1, -⟩ | ⟨h1 | h1, h2, -⟩
      · simp [hopTotal_mulVec, h1]
      · exact h0 (hop_reflect hk) h1.2
      · rw [hopTotal_mulVec]
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        obtain ⟨h3, -, h4⟩ := h2 b hb
        exact hocc b h3 (by lia)
    · by_cases h1 : occupation c = 2
      · rw [h1]
        norm_num
      · rw [hocc c h h1, mul_zero, mul_zero]
  · rw [hop_eq_zero_of_not hw h, hw c h]
    simp

end Rest

/-! ### The operator `κ T + μ n` -/

/-- `κ T + μ n`. -/
def reduced (κ μ : ℝ) : Matrix (Config 4) (Config 4) ℂ :=
  (κ : ℂ) • hopTotal + (μ : ℂ) • occupationMatrix

theorem reduced_mulVec (κ μ : ℝ) (v : Config 4 → ℂ) :
    reduced κ μ *ᵥ v = (κ : ℂ) • (hopTotal *ᵥ v) + (μ : ℂ) • (occupationMatrix *ᵥ v) := by
  rw [reduced, add_mulVec, smul_mulVec, smul_mulVec]

/-- `(X² - 2 μ X - 2 κ²) v`. -/
def quadratic (κ μ : ℝ) (v : Config 4 → ℂ) : Config 4 → ℂ :=
  reduced κ μ *ᵥ (reduced κ μ *ᵥ v) - (2 * μ : ℂ) • (reduced κ μ *ᵥ v) - (2 * κ ^ 2 : ℂ) • v

/-- **The even part of the rest** has the energies `2 μ` and `μ ± √(μ² + 2 κ²)`. -/
theorem even_rest {κ μ : ℝ} {w : Config 4 → ℂ} (hw : ∀ c, ¬IsRest c → w c = 0)
    (hk : ∀ j c, w (reflect j c) = 1 * w c) :
    reduced κ μ *ᵥ quadratic κ μ w = (2 * μ : ℂ) • quadratic κ μ w := by
  set u : Config 4 → ℂ := fun c ↦ if neighbours c = [] then w c else 0 with hu
  have h1 : quadratic κ μ w = (-2 * κ ^ 2 : ℂ) • u := by
    ext c
    have e1 := hop_occupation hw c
    have e2 := occupation_mul hw c
    have e3 := hop_hop hw hk c
    simp only [quadratic, reduced_mulVec, mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, occupationMatrix_mulVec] at e1 e2 e3 ⊢
    rw [e1, e3, hu]
    dsimp only
    split_ifs
    · linear_combination (μ : ℂ) ^ 2 * e2
    · linear_combination (μ : ℂ) ^ 2 * e2
  have h2 : ∀ c, (hopTotal *ᵥ u) c = 0 := fun c ↦ by
    rw [hopTotal_mulVec]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    rw [hu]
    dsimp only
    split_ifs with h
    · by_cases hc : IsRest c
      · rcases isRest_cases c hc with ⟨h3, -⟩ | ⟨-, h3, -⟩
        · rw [h3] at hb
          simp at hb
        · exact absurd h (h3 b hb).2.1
      · exact hw b (not_isRest_neighbour c hc b hb)
    · rfl
  have h3 : ∀ c, (occupation c : ℂ) * u c = 2 * u c := fun c ↦ by
    rw [hu]
    dsimp only
    split_ifs with h
    · by_cases hc : IsRest c
      · rcases isRest_cases c hc with ⟨-, h4⟩ | ⟨-, -, h4, -⟩
        · rw [h4]
          norm_num
        · exact absurd h h4
      · rw [hw c hc]
        simp
    · simp
  rw [h1, mulVec_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  ext c
  rw [reduced_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h2, occupationMatrix_mulVec, h3,
    Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

/-! ### The initial state -/

/-- The configuration of the links that satisfies Gauss's law. -/
def linkConfig (m : Fin 4 → Bool) : Config 4 := (m, matterOf m)

/-- The initial state plus `k` times its translate. -/
def startInt (k : ℤ) (c : Config 4) : ℤ :=
  (if c = linkConfig ![false, true, false, true] then 1 else 0) +
    k * if c = linkConfig ![true, false, true, false] then 1 else 0

/-- One link up. -/
def singleInt (k : ℤ) (c : Config 4) : ℤ :=
  (if c = linkConfig ![false, true, false, false] then 1 else 0) +
    (if c = linkConfig ![false, false, false, true] then 1 else 0) +
      k * ((if c = linkConfig ![true, false, false, false] then 1 else 0) +
        if c = linkConfig ![false, false, true, false] then 1 else 0)

/-- No link up. -/
def fullInt (c : Config 4) : ℤ :=
  if c = linkConfig ![false, false, false, false] then 1 else 0

private theorem start_check : ∀ (b : Bool) (c : Config 4), let k : ℤ := if b then 1 else -1
    ((neighbours c).map (startInt k)).sum = singleInt k c ∧
    ((neighbours c).map (singleInt k)).sum = 2 * startInt k c + (2 + 2 * k) * fullInt c ∧
    ((neighbours c).map fullInt).sum = singleInt 1 c ∧
    occupation c * startInt k c = 0 ∧ occupation c * singleInt k c = 2 * singleInt k c ∧
    occupation c * fullInt c = 4 * fullInt c ∧
    totalCharge c * startInt k c = 0 ∧ totalCharge c * singleInt k c = 0 ∧
    totalCharge c * fullInt c = 0 := by
  decide +kernel

private theorem start_reflect : ∀ (b : Bool) (j : Fin 4) (c : Config 4),
    let k : ℤ := if b then 1 else -1
    startInt k (reflect j c) = k * startInt k c ∧ singleInt k (reflect j c) = k * singleInt k c ∧
      fullInt (reflect j c) = fullInt c := by
  decide +kernel

theorem hopTotal_mulVec_intVec (v : Config 4 → ℤ) :
    hopTotal *ᵥ intVec v = intVec fun c ↦ ((neighbours c).map v).sum := by
  ext c
  rw [hopTotal_mulVec, intVec]
  induction neighbours c with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    push_cast
    rfl

/-! ### The two symmetry sectors -/

section Sector

variable {J a μ g lam : ℝ}

/-- The coupling `κ` of the hopping. -/
def hopCoupling (J a : ℝ) : ℝ := -J / (2 * a * spinNorm)

/-- The constant in `H₀`. -/
def energyShift (a μ g : ℝ) : ℝ := -2 * μ + g ^ 2 * a / 2

theorem hamiltonian_sub_mulVec (J a μ g x : ℝ) (v : Config 4 → ℂ) :
    (hamiltonian 4 J a μ g - ((energyShift a μ g + x : ℝ) : ℂ) • 1) *ᵥ v =
      reduced (hopCoupling J a) μ *ᵥ v - (x : ℂ) • v := by
  rw [hamiltonian_four, reduced, sub_mulVec, add_mulVec _ (_ • 1), smul_mulVec, smul_mulVec,
    one_mulVec, hopCoupling, energyShift]
  push_cast
  module

set_option maxRecDepth 4096 in
/-- **The protection of one symmetry sector.** Let `Π_l (H₀ - c_l)` vanish on the part of the
symmetry sector `k` that violates Gauss's law. If `ψ = Π_l (H₀ - c_l) χ` with `χ` in the sector `k`
and in the kernel of the protection, then the evolution of `ψ` violates Gauss's law by `C / V` at
most, for all times. -/
private theorem exists_sector_bound {k : ℂ} {l : List ℝ}
    (hrest : ∀ w : Config 4 → ℂ, (∀ c, ¬IsRest c → w c = 0) → (∀ j c, w (reflect j c) = k * w c) →
      rootProd (hamiltonian 4 J a μ g) l *ᵥ w = 0)
    {χ : Config 4 → ℂ} (hχ : ∀ j c, χ (reflect j c) = k * χ c)
    (hχN : ∀ c, (totalCharge c : ℂ) * χ c = 0) (i : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V → ∀ t : ℝ,
      ‖toLp 2 (gaussOp i *ᵥ (exp ((-t) • (Complex.I • faultyHamiltonian 4 J a μ g lam V)) *ᵥ
        (rootProd (hamiltonian 4 J a μ g) l *ᵥ χ)))‖ ≤ C * V⁻¹ := by
  have hcomm := commute_protection_hamiltonian (L := 4) J a μ g
  rw [protection_eq] at hcomm
  have hE : ((lam : ℂ) • errorTerm 4).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_errorTerm 4).eq, Complex.star_def,
      Complex.conj_ofReal]
  have hSH : ∀ j, Commute (reflectMatrix j) (hamiltonian 4 J a μ g) := fun j ↦ by
    rw [hamiltonian_four]
    exact (((commute_reflect_hopTotal j).smul_right _).add_right
      ((commute_reflect_occupation j).smul_right _)).add_right ((Commute.one_right _).smul_right _)
  have hroot : Commute (gaussOp i) (rootProd (hamiltonian 4 J a μ g) l) := by
    have h1 := (commute_hamiltonian_gaussOp J a μ g i).symm
    have h2 : ∀ l, Commute (gaussOp i) (rootProd (hamiltonian 4 J a μ g) l) := fun l ↦ by
      induction l with
      | nil => exact Commute.one_right _
      | cons c l ih => exact (h1.sub_right ((Commute.one_right _).smul_right _)).mul_right ih
    exact h2 l
  have hS : ∀ {v : Config 4 → ℂ}, (∀ j c, v (reflect j c) = k * v c) →
      ∀ j, reflectMatrix j *ᵥ v = k • v := fun h j ↦ funext fun c ↦ by
    rw [apply_reflect, h, Pi.smul_apply, smul_eq_mul]
  obtain ⟨C, hC, h⟩ := exists_forall_norm_mulVec_exp_le (S := reflectMatrix) (k := fun _ ↦ k)
    (l := l) (M := gaussOp i) (χ := χ) (isHermitian_hamiltonian J a μ g) hcomm hE
    (by rw [levelPart_smul, levelPart_errorTerm, smul_zero]) hSH
    (fun j ↦ (commute_reflect_errorTerm j).smul_right _) commute_reflect_protection
    (fun v hv hvN ↦ by
      have hv' : ∀ j c, v (reflect j c) = k * v c := fun j c ↦ by
        rw [← apply_reflect j v c, hv, Pi.smul_apply, smul_eq_mul]
      have hvN' : ∀ c, totalCharge c ≠ 0 → v c = 0 := fun c hc ↦ by
        have h1 := congrFun hvN c
        rw [diagonalReal, mulVec_diagonal, Pi.zero_apply] at h1
        refine (mul_eq_zero.mp h1).resolve_left ?_
        simpa using hc
      set w : Config 4 → ℂ := fun c ↦ if IsRest c then v c else 0 with hw
      have hIs : ∀ j c, IsRest (reflect j c) ↔ IsRest c := fun j c ↦ by
        rw [IsRest, IsRest, totalCharge_reflect, gauss_reflect]
      have h2 : rootProd (hamiltonian 4 J a μ g) l *ᵥ w = 0 :=
        hrest w (fun c hc ↦ ite_eq_right hc) fun j c ↦ by
          simp only [hw, hIs, hv', mul_ite, mul_zero]
      have h3 : gaussOp i *ᵥ (v - w) = 0 := by
        ext c
        rw [gaussOp_eq, mulVec_diagonal, Pi.sub_apply, Pi.zero_apply]
        by_cases h4 : totalCharge c = 0
        · by_cases h5 : ∀ i, charge i c = 0
          · rw [h5 i]
            simp
          · rw [hw]
            simp [show IsRest c from ⟨h4, h5⟩]
        · rw [hw]
          simp [hvN' c h4]
      have h4 : v = (v - w) + w := by abel
      rw [h4, mulVec_add, h2, add_zero, mulVec_mulVec, hroot.eq, ← mulVec_mulVec, h3, mulVec_zero])
    (hS hχ) (by
      ext c
      rw [diagonalReal, mulVec_diagonal, Pi.zero_apply]
      push_cast
      rw [neg_mul, hχN, neg_zero])
  refine ⟨C, hC, fun V hV t ↦ ?_⟩
  have h1 := h V hV t
  rwa [← protection_eq] at h1

end Sector

/-! ### The preimages of the initial state -/

/-- The vectors that span the orbit of the two parts of the initial state. -/
def comb (k : ℤ) (α β γ : ℂ) : Config 4 → ℂ :=
  α • intVec (startInt k) + β • intVec (singleInt k) + γ • intVec fullInt

private theorem reduced_comb (b : Bool) (κ μ : ℝ) (α β γ : ℂ) (h : b = true ∨ γ = 0) :
    reduced κ μ *ᵥ comb (if b then 1 else -1) α β γ = comb (if b then 1 else -1) (2 * κ * β)
      (κ * α + 2 * μ * β + κ * γ) (κ * (2 + 2 * (if b then 1 else -1 : ℤ)) * β + 4 * μ * γ) := by
  ext c
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := start_check b c
  have e1 := congrArg (Int.cast : ℤ → ℂ) h1
  have e2 := congrArg (Int.cast : ℤ → ℂ) h2
  have e3 := congrArg (Int.cast : ℤ → ℂ) h3
  have e4 := congrArg (Int.cast : ℤ → ℂ) h4
  have e5 := congrArg (Int.cast : ℤ → ℂ) h5
  have e6 := congrArg (Int.cast : ℤ → ℂ) h6
  simp only [reduced_mulVec, comb, mulVec_add, mulVec_smul, hopTotal_mulVec_intVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, occupationMatrix_mulVec, intVec]
  rw [e1, e2, e3]
  push_cast at e4 e5 e6 ⊢
  rcases h with rfl | rfl
  · simp only [ite_true] at e4 e5 e6 ⊢
    linear_combination (μ : ℂ) * α * e4 + (μ : ℂ) * β * e5 + (μ : ℂ) * γ * e6
  · linear_combination (μ : ℂ) * α * e4 + (μ : ℂ) * β * e5

private theorem comb_reflect (b : Bool) (α β γ : ℂ) (h : b = true ∨ γ = 0) (j : Fin 4)
    (c : Config 4) : comb (if b then 1 else -1) α β γ (reflect j c) =
      ((if b then 1 else -1 : ℤ) : ℂ) * comb (if b then 1 else -1) α β γ c := by
  obtain ⟨h1, h2, h3⟩ := start_reflect b j c
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  rw [h1, h2, h3]
  push_cast
  rcases h with rfl | rfl
  · simp
  · ring

private theorem totalCharge_comb (b : Bool) (α β γ : ℂ) (c : Config 4) :
    (totalCharge c : ℂ) * comb (if b then 1 else -1) α β γ c = 0 := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := start_check b c
  have e1 := congrArg (Int.cast : ℤ → ℂ) h1
  have e2 := congrArg (Int.cast : ℤ → ℂ) h2
  have e3 := congrArg (Int.cast : ℤ → ℂ) h3
  push_cast at e1 e2 e3
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  linear_combination α * e1 + β * e2 + γ * e3

section Main

variable {J a μ g : ℝ}

private theorem exists_odd_bound (hκ : hopCoupling J a ≠ 0) (lam : ℝ) (i : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V → ∀ t : ℝ,
      ‖toLp 2 (gaussOp i *ᵥ (exp ((-t) • (Complex.I • faultyHamiltonian 4 J a μ g lam V)) *ᵥ
        intVec (startInt (-1))))‖ ≤ C * V⁻¹ := by
  set κ := hopCoupling J a with hκd
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have h := exists_sector_bound (J := J) (a := a) (μ := μ) (g := g) (lam := lam) (k := -1)
    (l := [energyShift a μ g + 2 * μ]) (χ := comb (-1) 0 (1 / (2 * κ)) 0)
    (fun w hw hk ↦ by
      rw [rootProd, rootProd, mul_one, hamiltonian_sub_mulVec]
      ext c
      obtain ⟨h1, h2⟩ := odd_rest hw hk rfl c
      rw [reduced_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        h1, occupationMatrix_mulVec, h2, Pi.zero_apply]
      simp only [smul_eq_mul]
      push_cast
      ring)
    (fun j c ↦ by simpa using comb_reflect false 0 (1 / (2 * κ)) 0 (.inr rfl) j c)
    (fun c ↦ by simpa using totalCharge_comb false 0 (1 / (2 * κ)) 0 c) i
  have h1 : rootProd (hamiltonian 4 J a μ g) [energyShift a μ g + 2 * μ] *ᵥ
      comb (-1) 0 (1 / (2 * κ)) 0 = intVec (startInt (-1)) := by
    have h2 := reduced_comb false κ μ 0 (1 / (2 * κ)) 0 (.inr rfl)
    simp only [Bool.false_eq_true, ite_false] at h2
    rw [rootProd, rootProd, mul_one, hamiltonian_sub_mulVec, ← hκd, h2]
    have e1 : (2 * κ * (1 / (2 * κ)) : ℂ) = 1 := by field_simp
    rw [e1]
    simp only [comb]
    push_cast
    module
  rwa [h1] at h

private theorem exists_even_bound (hκ : hopCoupling J a ≠ 0) (hμ : μ ≠ 0) (lam : ℝ) (i : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V → ∀ t : ℝ,
      ‖toLp 2 (gaussOp i *ᵥ (exp ((-t) • (Complex.I • faultyHamiltonian 4 J a μ g lam V)) *ᵥ
        intVec (startInt 1)))‖ ≤ C * V⁻¹ := by
  set κ := hopCoupling J a with hκd
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  set r := √(μ ^ 2 + 2 * κ ^ 2) with hr
  have hr2 : (r : ℂ) ^ 2 = μ ^ 2 + 2 * κ ^ 2 := by
    have h : r ^ 2 = μ ^ 2 + 2 * κ ^ 2 := Real.sq_sqrt (by positivity)
    exact_mod_cast h
  set l := [energyShift a μ g + 2 * μ, energyShift a μ g + (μ + r), energyShift a μ g + (μ - r)]
    with hl
  have hprod : ∀ v : Config 4 → ℂ, rootProd (hamiltonian 4 J a μ g) l *ᵥ v =
      reduced κ μ *ᵥ quadratic κ μ v - (2 * μ : ℂ) • quadratic κ μ v := fun v ↦ by
    have h1 : quadratic κ μ v = reduced κ μ *ᵥ (reduced κ μ *ᵥ v - ((μ - r : ℝ) : ℂ) • v) -
        ((μ + r : ℝ) : ℂ) • (reduced κ μ *ᵥ v - ((μ - r : ℝ) : ℂ) • v) := by
      rw [quadratic, mulVec_sub, mulVec_smul]
      have e1 : (2 * κ ^ 2 : ℂ) = -((μ + r) * (μ - r)) := by linear_combination -hr2
      rw [e1]
      push_cast
      module
    rw [hl, rootProd, rootProd, rootProd, rootProd, mul_one, ← mulVec_mulVec, ← mulVec_mulVec,
      hamiltonian_sub_mulVec, hamiltonian_sub_mulVec, hamiltonian_sub_mulVec, ← hκd, ← h1]
    push_cast
    rfl
  set α : ℂ := 1 / (2 * μ * κ ^ 2) - μ / (2 * κ ^ 4) with hα
  set β : ℂ := 3 / (8 * κ ^ 3) with hβ
  set γ : ℂ := -1 / (2 * μ * κ ^ 2) with hγ
  have h := exists_sector_bound (J := J) (a := a) (μ := μ) (g := g) (lam := lam) (k := 1)
    (l := l) (χ := comb 1 α β γ)
    (fun w hw hk ↦ by rw [hprod, even_rest hw hk, sub_self])
    (fun j c ↦ by simpa using comb_reflect true α β γ (.inl rfl) j c)
    (fun c ↦ by simpa using totalCharge_comb true α β γ c) i
  have h1 : rootProd (hamiltonian 4 J a μ g) l *ᵥ comb 1 α β γ = intVec (startInt 1) := by
    have h2 : ∀ α β γ : ℂ, reduced κ μ *ᵥ comb 1 α β γ =
        comb 1 (2 * κ * β) (κ * α + 2 * μ * β + κ * γ) (4 * κ * β + 4 * μ * γ) := fun α β γ ↦ by
      have h3 := reduced_comb true κ μ α β γ (.inl rfl)
      simp only [ite_true] at h3
      rw [h3]
      refine congrArg (comb 1 _ _) ?_
      push_cast
      ring
    have h3 : ∀ x α β γ α' β' γ' : ℂ, comb 1 α β γ - x • comb 1 α' β' γ' =
        comb 1 (α - x * α') (β - x * β') (γ - x * γ') := fun x α β γ α' β' γ' ↦ by
      simp only [comb]
      module
    have h4 : quadratic κ μ (comb 1 α β γ) = comb 1 (-1 / μ) (-1 / (2 * κ)) (1 / μ) := by
      rw [quadratic, h2, h2, h3, h3, hα, hβ, hγ]
      have hc : ∀ {α β γ α' β' γ' : ℂ}, α = α' → β = β' → γ = γ' →
          comb 1 α β γ = comb 1 α' β' γ' := by
        rintro _ _ _ _ _ _ rfl rfl rfl
        rfl
      refine hc ?_ ?_ ?_ <;> field_simp <;> ring
    rw [hprod, h4, h2, h3]
    have e1 : 2 * (κ : ℂ) * (-1 / (2 * κ)) - 2 * μ * (-1 / μ) = 1 := by field_simp; ring
    have e2 : (κ : ℂ) * (-1 / μ) + 2 * μ * (-1 / (2 * κ)) + κ * (1 / μ) - 2 * μ * (-1 / (2 * κ)) =
        0 := by field_simp; ring
    have e3 : 4 * (κ : ℂ) * (-1 / (2 * κ)) + 4 * μ * (1 / μ) - 2 * μ * (1 / μ) = 0 := by
      field_simp
      ring
    rw [e1, e2, e3, comb, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  rwa [h1] at h

/-- **On four sites the initial state of the source is protected for all times, if `μ ≠ 0`.** Let
`H = H₀ + λ H₁ + V Σ_j (-1)^{j+1} G_j` be the faulty gauge theory of arXiv:2104.07040v1 with link
spin `1/2` on the ring with four sites, and let the initial state be that of the source, without
particles and with alternating links. For all `J, a, μ ≠ 0` and all `g`, `λ` there is a constant `C`
such that the gauge violation is at most `C / V²` for all `V ≥ 1` and **all** times `t`. -/
theorem exists_forall_gaugeViolation_le (hJ : J ≠ 0) (ha : a ≠ 0) (hμ : μ ≠ 0) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V → ∀ t : ℝ,
      gaugeViolation (faultyHamiltonian 4 J a μ g lam V) (ket (some (sourceConfig 4))) t ≤
        C / V ^ 2 := by
  have hκ : hopCoupling J a ≠ 0 := by
    have hsn : spinNorm ≠ 0 := by
      rw [spinNorm]
      positivity
    exact div_ne_zero (neg_ne_zero.mpr hJ) (by positivity)
  choose C₁ hC₁ h1 using exists_odd_bound (μ := μ) (g := g) hκ lam
  choose C₂ hC₂ h2 using exists_even_bound (g := g) hκ hμ lam
  refine ⟨∑ i, (C₁ i + C₂ i) ^ 2, by positivity, fun V hV t ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le hV
  have hψ : (ket (some (sourceConfig 4)) : Config 4 → ℂ) =
      (1 / 2 : ℂ) • intVec (startInt (-1)) + (1 / 2 : ℂ) • intVec (startInt 1) := by
    have hs : sourceConfig 4 = linkConfig ![false, true, false, true] := by decide +kernel
    ext c
    rw [ket_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, intVec, intVec, startInt, startInt,
      hs]
    by_cases h : c = linkConfig ![false, true, false, true]
    · have hne : linkConfig ![false, true, false, true] ≠
          linkConfig ![true, false, true, false] := by
        decide +kernel
      simp only [h, hne, ite_true, ite_false, smul_eq_mul]
      push_cast
      ring
    · have h' : some (linkConfig ![false, true, false, true]) ≠ some c :=
        fun e ↦ h (Option.some.inj e).symm
      rw [ite_eq_right h', ite_eq_right h]
      push_cast
      simp only [smul_eq_mul]
      ring
  have h3 : ∀ i, ‖toLp 2 (gaussOp i *ᵥ (exp ((-t) • (Complex.I •
      faultyHamiltonian 4 J a μ g lam V)) *ᵥ ket (some (sourceConfig 4))))‖ ≤
        (C₁ i + C₂ i) * V⁻¹ := fun i ↦ by
    rw [hψ, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, toLp_add,
      toLp_smul, toLp_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h4 := h1 i V hV t
    have h5 := h2 i V hV t
    have h6 : 0 ≤ (C₁ i + C₂ i) * V⁻¹ := mul_nonneg (add_nonneg (hC₁ i) (hC₂ i)) (by positivity)
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  rw [gaugeViolation_eq (isHermitian_faultyHamiltonian J a μ g lam V), sum_div]
  have h4 : ∀ i, ‖toLp 2 (gaussOp i *ᵥ (exp ((-t) • (Complex.I •
      faultyHamiltonian 4 J a μ g lam V)) *ᵥ ket (some (sourceConfig 4))))‖ ^ 2 ≤
        (C₁ i + C₂ i) ^ 2 / V ^ 2 := fun i ↦ by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2).trans_eq ?_
    rw [mul_pow, inv_pow, div_eq_mul_inv]
  have h5 : 0 ≤ ∑ i, (C₁ i + C₂ i) ^ 2 / V ^ 2 := by positivity
  have h6 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) ↦ h4 i
  push_cast
  linarith

end Main

end QuantumLinkRing

end LGT

end
