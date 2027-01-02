/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballHoppingThree
import LGTLean.Models.YangMills.GlueballParityThree
import LGTLean.Reduction.BlochLimit

/-!
# The `SU(3)` band matrix at a momentum of the torus through second order

Let `H = a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`, `β` real, be the Hamiltonian of pure `SU(3)` gauge
theory on the torus `(ℤ/L)^D`, `L ≥ 5`, with vacuum energy `E 0`. Its first band has a translation
invariant matrix `t` in a basis indexed by the plaquettes with an orientation
(`IsLinkBasis.IsCovariantBand`), and the matrix at momentum `k` is
`t(k) = ∑_z e^{-i k · z} t_{(z, ·), (0, ·)}` (`blochMatrix`). The explicit matrix through second
order is `blochThree a β k` (`LGTLean/Models/YangMills/FourierThree.lean`).

The entries of `t` are known up to `K (θ³ / a²) e^{-dist / 4}`. Summation over the lattice gives
for every entry

    |t(k) - E 0 - blochThree a β k| ≤ K S θ³ / a²,

with `S = cubeMass D (1 / 4)`, uniformly in `k` and `L`.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.norm_blochMatrix_sub_three`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ
local notation "D₃" => specialUnitaryHom (Fin 3)

variable {L D : ℕ} {p q r w : PlaquetteIndex L D} {s t : Bool}

variable [NeZero L] {μ : Measure G₃} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D₃} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₃)} {ev : κ → ℝ} {o : κ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem
    T b ev o (fundamentalCasimir (Fin 3))}

variable {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 (TorusEdge L D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : OrientedIndex L D → ConfigL2 (TorusEdge L D) κ}
  {t : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable {β : ℝ}

/-- Let `L ≥ 5`, `a > 0` and `k` a momentum of the torus. Every entry of the band matrix at `k`,
minus the vacuum energy, differs from that of the second-order matrix `blochThree a β k` by at most
`K (θ³ / a²) cubeMass D (1 / 4)`. -/
theorem IsLinkBasis.IsCovariantBand.norm_blochMatrix_sub_three
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (β : ℂ)) a θ K g Ψ E Φ t lam)
    (hT : IsColourBasis T) (hL : 5 ≤ L) (ha : 0 < a) {k : Fin D → ℝ}
    (hk : IsTorusMomentum L fun μ ↦ (k μ : ℂ)) (q q' : Plane D × Bool) :
    ‖(blochMatrix t (fun μ ↦ (k μ : ℂ)) - (E 0 : ℂ) • 1 -
      blochThree a β fun μ ↦ k μ) q q'‖ ≤ K * (θ ^ 3 / a ^ 2) * cubeMass D (1 / 4) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨χ, hχ⟩ := hk
  let t₀ : Matrix (OrientedIndex L D) (OrientedIndex L D) ℂ := .of fun i j ↦
    (if i = j then ((16 / 3 * a : ℝ) : ℂ) else 0) +
      glueballMatrixThree a (fun _ ↦ (β : ℂ)) ((i.1, i.2.1), i.2.2) ((j.1, j.2.1), j.2.2)
  have h1 := norm_blochMatrix_sub_le_cubeMass (t := t - t₀) (M := K * (θ ^ 3 / a ^ 2))
    (c := 1 / 4) (b := 1 / 4) (e := (E 0 : ℂ)) (by norm_num) (fun i j ↦ by
      rw [one_div_mul_eq_div (4 : ℝ)]
      refine (le_of_eq (congrArg norm ?_)).trans (h.hopping_three_real hT hL ha i j)
      simp only [Matrix.sub_apply, t₀, Matrix.of_apply]
      by_cases hij : i = j <;> simp [hij]
      ring)
    (k := fun μ ↦ (k μ : ℂ)) (by simp) q q'
  have h2 : ∑ z, χ (-z) * t₀ (z, q) (0, q') = blochThree a β (fun μ ↦ k μ) q q' := by
    obtain ⟨q, s⟩ := q
    obtain ⟨q', s'⟩ := q'
    simpa only [t₀, Matrix.of_apply, Prod.mk.injEq, and_assoc] using
      fourier_glueballMatrixThree (by omega : 3 ≤ L) a β hχ q q' s s'
  refine (le_of_eq (congrArg norm ?_)).trans h1
  rw [blochMatrix_eq_of_addChar _ hχ]
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← blochMatrix_eq_of_addChar t hχ, h2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

end LGT.YangMills

end
