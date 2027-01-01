/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StringTensionUpper
import LGTLean.Models.AbelianHiggs.Defs

/-!
# String breaking in the abelian Higgs model at every coupling

Let `E(q)` be the infimum of the spectrum of the abelian Higgs Hamiltonian of arXiv:1702.05492,

`H = (1/2R²) Σ_v Q_v² - (R²/2) Σ_e (φ†(src e) U_e φ(dst e) + h.c.) + (g²/2) Σ_e E_e²
  - (1/2g²) Σ_p (U_p + h.c.)`,

on the configurations of static charges `div E - Q = q`. On every finite lattice, for all couplings
and all `q`,

`E(q) ≤ E(0) + (1/2R²) Σ_v q_v²`.

In particular a charge `q` at `x` and a charge `-q` at `y` cost at most `q²/R²`, whatever the
distance: the static potential is bounded, and the string between the charges breaks. More generally
part of the static charge can be carried by a flux `w`
(`LGT.HiggsStringBreaking.minMaxValue_add_divergence_le`),

`E(a + div w) ≤ E(0) + (1/2R²) Σ_v a_v² + (g²/2) Σ_e w_e²`,

so the potential is also at most that of the unbroken string, `(g²/2) q² n` for a path of `n` links
(`LGT.HiggsStringBreaking.minMaxValue_pairCharge_le_min`). In the theory without matter the
potential grows linearly at strong coupling
(`LGT.StrongCoupling.linear_confinement_hamiltonianKS`).

*Proof.* Lowering the charge of the matter by `q_v` at every vertex commutes with the hopping terms,
the magnetic terms and the electric energy, and takes a state without static charges to one with the
static charges `q`. On a unit vector it changes the energy by
`(1/2R²) (Σ_v q_v² - 2 Σ_v q_v ⟨Q_v⟩)`. The charge conjugation `|Q, l⟩ ↦ |-Q, -l⟩` commutes with `H`
and changes the sign of the linear term, which is therefore at most zero for the vector or for its
conjugate. This is `LGT.Compression.minMaxValue_le_add_of_shift`.

*Matter of charge `k`.* When the matter field has the charge `k`, the Gauss law is
`div E - k Q = q`, the hopping term of a link moves its flux by `k`, and the same proof applies to
the static charges divisible by `k` (`LGT.HiggsStringBreaking.minMaxValue_charge_mul_le`). The proof
says nothing about other static charges.

As in `LGTLean/Examples/StringTensionUpper.lean`, the energies are min–max values over finitely
supported wave functions (`LGT.Compression.minMaxValue`), and the lattice is finite.

Source: the model is that of González-Cuadra, Zohar and Cirac, arXiv:1702.05492v3,
`eq:my_Hamiltonian`, with the static charges of `eq:gauss_law` and `eq:eigen_G`. The source
describes the breaking of the string in words (the passage before Fig. `fig:string_breaking`) and
states no bound: the theorems of this file are not statements of the source.

## Main definitions

* `LGT.HiggsStringBreaking.chargeSector` — the configurations with given static charges.

## Main results

* `LGT.HiggsStringBreaking.minMaxValue_chargeSector_le` — **the bound for arbitrary static
  charges**.
* `LGT.HiggsStringBreaking.minMaxValue_pairCharge_le` — **string breaking**: two opposite charges.
* `LGT.HiggsStringBreaking.minMaxValue_charge_mul_le` — matter of charge `k`.
* `LGT.HiggsStringBreaking.neg_le_of_mem_minMaxBounds_hamiltonianU1` — the Hamiltonian is bounded
  below, so that the energies are infima of bounded sets.
-/

open LGT.Compression LGT.AbelianFlux LGT.AbelianHiggs

noncomputable section

namespace LGT

namespace HiggsStringBreaking

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

/-- The parallelogram identity for integer configurations. -/
theorem sum_sq_add_add_sum_sq_neg_add {κ : Type*} [Fintype κ] (x y : κ → ℤ) :
    ∑ i, (((x + y) i : ℤ) : ℝ) ^ 2 + ∑ i, (((-x + y) i : ℤ) : ℝ) ^ 2 =
      2 * ∑ i, (x i : ℝ) ^ 2 + 2 * ∑ i, (y i : ℝ) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply]
  push_cast
  ring

omit [DecidableEq E] in
/-- **Static charges in a theory with matter of charge `k`**: let `T` be a diagonal operator
`A Σ_v Q_v² + B Σ_e l_e²` with `A, B ≥ 0` plus shifts of the configurations in opposite pairs, and
let the static charges be `div l - k Q`. Then the static charges `k a + div w` cost at most
`A Σ_v a_v² + B Σ_e w_e²`. For the Higgs model with matter of charge `k` the shifts are those of the
plaquettes, `(0, flow p)`, and of the hopping terms, `(δ_{src e} - δ_{dst e}, k δ_e)`. -/
theorem minMaxValue_charge_mul_le {ι : Type*} [Fintype ι] {u : ι → (V → ℤ) × (E → ℤ)} {c : ι → ℂ}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {T : Module.End ℂ (((V → ℤ) × (E → ℤ)) →₀ ℂ)}
    (hT : T = diagEnd (fun p ↦ ((A * ∑ v, (p.1 v : ℝ) ^ 2 + B * ∑ e, (p.2 e : ℝ) ^ 2 : ℝ) : ℂ)) +
      ∑ i, c i • (raise (u i) + lower (u i))) (k : ℤ) (a : V → ℤ) (w : E → ℤ) :
    minMaxValue T {p | Λ.divergence p.2 - k • p.1 = k • a + Λ.divergence w} 0 ≤
      minMaxValue T {p | Λ.divergence p.2 - k • p.1 = 0} 0 +
        (A * ∑ v, (a v : ℝ) ^ 2 + B * ∑ e, (w e : ℝ) ^ 2) := by
  have hdiv : ∀ l : E → ℤ, Λ.divergence (l + w) = Λ.divergence l + Λ.divergence w := fun l ↦
    funext (Lattice.divergence_add l w)
  have hdivn : ∀ l : E → ℤ, Λ.divergence (-l) = -Λ.divergence l := fun l ↦
    funext (Lattice.divergence_neg l)
  refine minMaxValue_le_add_of_shift (w := (-a, w)) hT ⟨0, ?_⟩ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun p _ ↦ ?_) ⟨_, fun e he ↦ neg_le_of_mem_minMaxBounds_of_shift hT (fun p ↦ by positivity) he⟩
  · funext v
    simp [Lattice.divergence_zero]
  · have hp' : Λ.divergence p.2 = k • p.1 := sub_eq_zero.mp hp
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, hdiv, hp', smul_add, smul_neg]
    abel
  · have hp' : Λ.divergence p.2 = k • p.1 := sub_eq_zero.mp hp
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, hdiv,
      hdivn, hp', smul_add, smul_neg]
    abel
  · have h1 := congrArg (A * ·) (sum_sq_add_add_sum_sq_neg_add p.1 (-a))
    have h2 := congrArg (B * ·) (sum_sq_add_add_sum_sq_neg_add p.2 w)
    have h3 : ∑ i, (((-a) i : ℤ) : ℝ) ^ 2 = ∑ i, (a i : ℝ) ^ 2 := by simp
    simp only [h3] at h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    linarith

variable {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- **The configurations with the static charges `q`**: `div l - Q = q`. Source:
arXiv:1702.05492v3, `eq:sectors` and `eq:eigen_G`. -/
def chargeSector (q : V → ℤ) : Set ((V → ℤ) × (E → ℤ)) :=
  {p | staticCharge Λ p = q}

/-- The abelian Higgs Hamiltonian as a diagonal operator plus shifts in opposite pairs, those of
the plaquettes and those of the hopping terms. -/
theorem hamiltonianU1_eq_sum (R g : ℝ) :
    hamiltonianU1 Λ plaq R g =
      diagEnd (fun p ↦ (((R ^ 2)⁻¹ / 2 * ∑ v, (p.1 v : ℝ) ^ 2 +
          g ^ 2 / 2 * ∑ e, (p.2 e : ℝ) ^ 2 : ℝ) : ℂ)) +
        ∑ i : P ⊕ E, Sum.elim (fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ))
            (fun _ ↦ ((-(R ^ 2 / 2) : ℝ) : ℂ)) i •
          (raise (Sum.elim (fun p ↦ (0, (plaq p).2.flow)) (hopShift 1 Λ) i) +
            lower (Sum.elim (fun p ↦ (0, (plaq p).2.flow)) (hopShift 1 Λ) i)) := by
  rw [hamiltonianU1_eq, Fintype.sum_sum_type]
  rfl

/-- **The abelian Higgs Hamiltonian is bounded below** by `-|P| / g² - R² |E|`, and so are its
Rayleigh bounds. -/
theorem neg_le_of_mem_minMaxBounds_hamiltonianU1 {R g : ℝ} {S : Set ((V → ℤ) × (E → ℤ))} {k : ℕ}
    {e : ℝ} (he : e ∈ minMaxBounds (hamiltonianU1 Λ plaq R g) S k) :
    -(Fintype.card P * (g ^ 2)⁻¹ + Fintype.card E * R ^ 2) ≤ e := by
  have h := neg_le_of_mem_minMaxBounds_of_shift (hamiltonianU1_eq_sum Λ plaq R g)
    (fun p ↦ by positivity) he
  refine le_trans (le_of_eq ?_) h
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (g ^ 2)⁻¹ / 2 by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ R ^ 2 / 2 by positivity)]
  ring

/-- **Static charges carried in part by the matter and in part by a flux**: for all integer charges
`a` and every integer flux `w`, the static charges `a + div w` cost at most
`(1/2R²) Σ_v a_v² + (g²/2) Σ_e w_e²`, on every finite lattice and at all couplings. -/
theorem minMaxValue_add_divergence_le (R g : ℝ) (a : V → ℤ) (w : E → ℤ) :
    minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ (a + Λ.divergence w)) 0 ≤
      minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ 0) 0 +
        ((R ^ 2)⁻¹ / 2 * ∑ v, (a v : ℝ) ^ 2 + g ^ 2 / 2 * ∑ e, (w e : ℝ) ^ 2) := by
  have h := minMaxValue_charge_mul_le Λ (by positivity) (by positivity)
    (hamiltonianU1_eq_sum Λ plaq R g) 1 a w
  simp only [one_smul] at h
  exact h

/-- **The energy of static charges in the abelian Higgs model is bounded by their own charge
energy**: `E(q) ≤ E(0) + (1/2R²) Σ_v q_v²`, on every finite lattice, for all couplings and all
integer static charges, whatever their positions. -/
theorem minMaxValue_chargeSector_le (R g : ℝ) (q : V → ℤ) :
    minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ q) 0 ≤
      minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ 0) 0 +
        (R ^ 2)⁻¹ / 2 * ∑ v, (q v : ℝ) ^ 2 := by
  have h := minMaxValue_add_divergence_le Λ plaq R g q 0
  have h0 : Λ.divergence (0 : E → ℤ) = 0 := funext Lattice.divergence_zero
  simpa [h0] using h

omit [Fintype E] [DecidableEq E] in
/-- The squares of two opposite charges sum to at most `2 q²`, with equality at distinct
vertices. -/
theorem sum_sq_pairCharge_le (x y : V) (q : ℤ) :
    ∑ v, ((Lattice.pairCharge x y q v : ℤ) : ℝ) ^ 2 ≤ 2 * (q : ℝ) ^ 2 := by
  have h : ∀ v, ((Lattice.pairCharge x y q v : ℤ) : ℝ) ^ 2 ≤
      (if v = x then (q : ℝ) ^ 2 else 0) + if v = y then (q : ℝ) ^ 2 else 0 := fun v ↦ by
    simp only [Lattice.pairCharge, Pi.sub_apply, Pi.single_apply]
    split_ifs
    · simpa using sq_nonneg (q : ℝ)
    all_goals simp
  refine (Finset.sum_le_sum fun v _ ↦ h v).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- **String breaking at every coupling**: in the abelian Higgs model, a static charge `q` at `x`
and `-q` at `y` cost at most `q²/R²`, on every finite lattice, for all `R` and `g`, independently of
the distance of `x` and `y`. Not a statement of arXiv:1702.05492, which describes the breaking of
the string. -/
theorem minMaxValue_pairCharge_le (R g : ℝ) (q : ℤ) (x y : V) :
    minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ (Lattice.pairCharge x y q)) 0 ≤
      minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ 0) 0 + (q : ℝ) ^ 2 / R ^ 2 := by
  refine (minMaxValue_chargeSector_le Λ plaq R g _).trans (add_le_add_right ?_ _)
  refine (mul_le_mul_of_nonneg_left (sum_sq_pairCharge_le x y q)
    (show 0 ≤ (R ^ 2)⁻¹ / 2 by positivity)).trans_eq ?_
  ring

/-- **The static potential of the abelian Higgs model is at most that of the string and at most the
energy of the screening charges**: if a path of `n` links, none followed twice, joins `x` to `y`,
the charges `q` at `x` and `-q` at `y` cost at most `min ((g²/2) q² n) (q²/R²)`. -/
theorem minMaxValue_pairCharge_le_min (R g : ℝ) (q : ℤ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) :
    minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ (Lattice.pairCharge x y q)) 0 ≤
      minMaxValue (hamiltonianU1 Λ plaq R g) (chargeSector Λ 0) 0 +
        min (g ^ 2 / 2 * (q : ℝ) ^ 2 * p.length) ((q : ℝ) ^ 2 / R ^ 2) := by
  rw [← min_add_add_left]
  refine le_min ?_ (minMaxValue_pairCharge_le Λ plaq R g q x y)
  have h := minMaxValue_add_divergence_le Λ plaq R g 0 fun e ↦ p.flow e • q
  rw [StrongCoupling.divergence_flow_smul, zero_add,
    Lattice.Path.sum_flow_smul_eq_length_mul (h := fun a : ℤ ↦ (a : ℝ) ^ 2) (by simp) (by simp)
      q p hp] at h
  refine h.trans_eq ?_
  simp only [Pi.zero_apply, Int.cast_zero]
  simp
  ring

end HiggsStringBreaking

end LGT

end
