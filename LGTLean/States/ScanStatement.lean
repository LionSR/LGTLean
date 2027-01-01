/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Hamiltonian.Constraint.LatticeConstraints
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughSelection
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceSelectedSharpEnergy

/-!
# The scan of a collar for a state and a family of local terms

The proof of the area law for spins uses the Hamiltonian between the initial bound and the collar
bound in the scan of a collar: a random sequence of partitions of the sites near a region, along
which a sum of local terms is compared for many replicas of the state. In TNLean the outcome is
stated twice, for the bootstrap and for the collar bound, for the ground state of a Hamiltonian with
`q` states at every site, and with the number of replicas as a parameter.

This file contains **one statement for both uses** (`LGT.AreaLawInterface.ScanStatement`), for a
unit vector and a finite family of local terms, with a number of states that depends on the site.

**It is a definition**; the statement is proved in `LGTLean/States/ScanProof.lean`. It is
the statement (Scan*) of `docs/conjectures/area_law_scan.md`.

## How the statement is related to TNLean

The theorems are `sourceTarget_selected_actualCharge_rough_comparison_explicit` and
`sourceTarget_selected_actualCharge_sharp_energy_explicit`.

* *The terms.* `Ψ` is an eigenvector of `∑ t_i + ∑ t'_j`, with a gap `g`. The terms `t_i` have an
  anchor within distance `r₀` of the compact set `S₀` and act on the ball of radius `r₀` about it;
  the terms `t'_j` act outside `S₀`. In TNLean they are the truncated constraints of the
  Hamiltonian, `g` is half of the gap of the constraints, and the scan runs over all terms. Here it
  runs over the `t_i` only.
* *Data near `S₀`.* At most `μ₀` anchors at a site, and `log q_v ≤ λ₀` within distance `2 r₀` of
  `S₀`. There is no condition on the other terms or dimensions.
* *The tree and the entropies* are those of TNLean: `S_ent` is the entropy of the state after the
  projection to the selected eigenvectors (`selectedEntropy`), `G_pre` and `G_post` are means over
  the bands and over the terminal partitions, `g_max` is the largest of the numbers `g_pre` and `0`.
  In TNLean the tree is that of the selected stage. Here it is an arbitrary tree on the terminal
  partitions, because the later steps hold for every tree.
* *Constants.* TNLean has explicit coefficients that are polynomials in `log q`, the number of terms
  and the radius, times powers of `log n`. Here `μ₀`, `λ₀`, `r₀ ≤ B₀ (log n)^b`, and every such
  coefficient is `C (log n)^k`.
* *The number of replicas* is eliminated: the remainders, which tend to zero with the number of
  replicas, are replaced by one number `η > 0`, which is chosen before `δ` and the tree.

## Main definitions

* `LGT.AreaLawInterface.LocalTerms` — the terms.
* `LGT.AreaLawInterface.scanOf` — the scan of a region with given exponents.
* `LGT.AreaLawInterface.selectedEntropy`, `LGT.AreaLawInterface.preGap`,
  `LGT.AreaLawInterface.postGap`, `LGT.AreaLawInterface.maxGap` — the entropies.
* `LGT.AreaLawInterface.ScanInputs`, `LGT.AreaLawInterface.ScanConclusion`,
  `LGT.AreaLawInterface.ScanStatement` — **the statement**.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Section 9, as
  formalized in TNLean. The manuscript was not consulted for this file; the number is that recorded
  in TNLean.
-/

open Matrix ManyBody TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open TNLean.PEPS.AreaLaw.Scan.CollarScan TNLean.PEPS.AreaLaw.Scan.CollarScan.ActualTerminals
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

/-! ### The terms -/

/-- **Local terms with the eigenvector `Ψ`** on the sites of a region of the plane: the terms `near`
act on balls of radius `r₀` about anchors within distance `r₀` of `S₀`, the terms `far` act outside
`S₀`; `e` is the eigenvalue of the sum and `g` its gap. -/
structure LocalTerms {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v)))
    (S₀ : Finset ↥Λ) (r₀ : ℕ) (κ κ' : Type) [Fintype κ] [Fintype κ'] (e g : ℝ) where
  /-- The site at which a term is anchored. -/
  anchor : κ → ↥Λ
  /-- The terms near `S₀`. -/
  near : κ → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ
  /-- The other terms. -/
  far : κ' → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ
  exists_edist_le : ∀ i, ∃ y ∈ S₀, (planeDomainGraph Λ).edist (anchor i) y ≤ r₀
  near_mem : ∀ i, near i ∈ supportedOperators (fun v ↦ Fin (q v))
    (graphBall (planeDomainGraph Λ) (anchor i) r₀)
  far_mem : ∀ j, far j ∈ supportedOperators (fun v ↦ Fin (q v)) S₀ᶜ
  near_nonneg : ∀ i, 0 ≤ near i
  near_le_one : ∀ i, near i ≤ 1
  far_nonneg : ∀ j, 0 ≤ far j
  far_le_one : ∀ j, far j ≤ 1
  eigen_nonneg : 0 ≤ e
  mulVec_eq : (∑ i, near i + ∑ j, far j) *ᵥ WithLp.ofLp Ψ = (e : ℂ) • WithLp.ofLp Ψ
  gap : ((∑ i, near i + ∑ j, far j) - (e : ℂ) • 1 -
    (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef

/-! ### The scan and its entropies -/

section Entropies

variable {V : Type} [Fintype V] [DecidableEq V] {β : V → Type} [∀ v, Fintype (β v)]
  [∀ v, DecidableEq (β v)]

/-- **The entropy after the projection to the selected eigenvectors** `E` of the state on `X`, for
the normalized projected vector. -/
def selectedEntropy (Ψ : EuclideanSpace ℂ (∀ v, β v)) (X : Finset V)
    (E : Finset (RegionConfig β X)) : ℝ :=
  let ΨX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv β X) Ψ
  let ψ : ComplConfig β X × Fin E.card → ℂ := fun x ↦
    compressedTypicalPureState ΨX E ((Finset.equivFin E).symm x.2, x.1)
  vonNeumannEntropy (partialTraceLeft (vecMulVec ψ (star ψ)))
    (posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian

variable {κ : Type} [Fintype κ] [LinearOrder κ]

/-- `S(near) + S(far) - S(middle)` for a terminal partition of a band. -/
def preGap (Ψ : EuclideanSpace ℂ (∀ v, β v)) (S : CollarScan V κ) (H : ℕ)
    (j : terminalFamily S.K S.m S.M H) (band : Fin S.K) : ℝ :=
  let σ := terminalPartition S H j band
  regionEntropy Ψ (receiving σ false) + regionEntropy Ψ (receiving σ false ∪ middle σ)ᶜ -
    regionEntropy Ψ (middle σ)

/-- The same without the target: `S(near ∖ target) + S((near ∪ middle) ∖ target) - S(middle)`. -/
def postGap (Ψ : EuclideanSpace ℂ (∀ v, β v)) (S : CollarScan V κ) (H : ℕ)
    (j : terminalFamily S.K S.m S.M H) (band : Fin S.K) : ℝ :=
  let σ := terminalPartition S H j band
  regionEntropy Ψ (positiveNear S.depth σ) + regionEntropy Ψ (positiveNearMiddle S.depth σ) -
    regionEntropy Ψ (middle σ)

open Classical in
/-- The largest of the numbers `preGap` and `0`. -/
def maxGap (Ψ : EuclideanSpace ℂ (∀ v, β v)) (S : CollarScan V κ) (H : ℕ) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ : Finset (terminalFamily S.K S.m S.M H × Fin S.K)).image
    fun j ↦ preGap Ψ S H j.1 j.2)).max' (Finset.insert_nonempty _ _)

open Classical in
/-- The mean over the tree and the bands. -/
def treeMean (S : CollarScan V κ) (H : ℕ) (tree : MeanTree (terminalFamily S.K S.m S.M H))
    (f : terminalFamily S.K S.m S.M H → Fin S.K → ℝ) : ℝ :=
  (∑ band, ∑ j, tree.weight j * f j band) / (S.K : ℝ)

end Entropies

/-- **The scan** of the collar of `T` in `A` at the scale `n`, with the exponents `F`, the radius
`r₀` and at most `μ₀` anchors at a site. -/
def scanOf {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty) (A : Finset ↥Λ) {κ : Type}
    (anchor : κ → ↥Λ) (F : ScannerExponents) (n r₀ μ₀ : ℕ) : CollarScan ↥Λ κ where
  graph := planeDomainGraph Λ
  A := A
  depth := fun x ↦ ambientDepth T hT x.val
  anchor := anchor
  n := n
  m := F.m n
  K := F.K n
  D := F.D n
  r₀ := r₀
  C₁ := 3 * μ₀

/-! ### The statement -/

open Classical in
/-- **The hypotheses of the scan** on the region `T`, the set `A`, the terms and the vector at the
scale `n`. `b_sh` bounds the entropies of the shells in the collar; `E` is a set of eigenvectors of
the state on the target with positive weight. -/
structure ScanInputs {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v)))
    (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (n L r₀ μ₀ : ℕ) {κ κ' : Type} [Fintype κ] [Fintype κ']
    {e g : ℝ} (t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T L) r₀ κ κ' e g)
    (C_T lam₀ b_sh : ℝ) (E : Finset (RegionConfig (fun v ↦ Fin (q v))
      (A.filter fun x ↦ x.val ∈ T))) : Prop where
  norm_eq_one : ‖Ψ‖ = 1
  card_le : (T.card : ℝ) ≤ C_T * (n : ℝ) ^ 2
  layer_card_le : ∀ r, 1 ≤ r → r ≤ L →
    (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ n
  clear : ∀ x ∈ T, ∀ z ∈ boundaryEndpoints Λ A, 2 * L + 10 * r₀ < supDist x z
  one_le_radius : 1 ≤ r₀
  one_le_count : 1 ≤ μ₀
  count_le : ∀ x, (Finset.univ.filter fun i ↦ t.anchor i = x).card ≤ μ₀
  log_dim_le : ∀ v, (∃ y ∈ A.filter fun x ↦ x.val ∈ ambientDilation T L,
    (planeDomainGraph Λ).edist v y ≤ (2 * r₀ : ℕ)) → Real.log (q v) ≤ lam₀
  entropy_shell_le : ∀ j ≤ L, regionEntropy (X := fun v ↦ Fin (q v)) Ψ
    (A.filter fun x ↦ x.val ∈ ambientDilation T j \ T) ≤ b_sh
  mass_pos : 0 < (regionState_isHermitian (X := fun v ↦ Fin (q v))
    (A.filter fun x ↦ x.val ∈ T) Ψ).spectralRestrictionMass E

/-- **The conclusion of the scan** `S` for the weight `W`, the interval `[p₀, p₁]` and the error
`η`, with coefficients `C (log n)^k`: a number `δ ≥ 0` and a tree on the terminal partitions with

* (a) the bound of the energy `g δ`;
* (b) the comparison with weight `4`, for `W = 4`;
* (c) the comparison with the entropies of the terminal partitions, for a small weight per band. -/
def ScanConclusion {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v)))
    {κ : Type} [Fintype κ] [LinearOrder κ] (S : CollarScan ↥Λ κ) (X : Finset ↥Λ)
    (E : Finset (RegionConfig (fun v ↦ Fin (q v)) X)) (ell P C : ℝ) (k : ℕ)
    (e g lam₀ b_sh W p₀ p₁ η : ℝ) : Prop :=
  let n : ℝ := S.n
  let D : ℝ := S.D
  let a := W / (S.K : ℝ)
  let logd := Real.log E.card
  let z := (regionState_isHermitian (X := fun v ↦ Fin (q v)) X Ψ).spectralRestrictionMass E
  let logz := Real.log z
  let budget := b_sh / z + (1 + 3 * n * D * lam₀)
  let c := C * Real.log n ^ k
  let Q := 2 * (S.C₁ + 1) / (W * (n * S.m) * (p₁ - p₀)) *
    (2 * logd - logz + W * budget + 2 * n * S.m * (c * W * a ^ (1 / 4 : ℝ)))
  let Sent := selectedEntropy Ψ X E
  ∃ (δ : ℝ) (tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))), 0 ≤ δ ∧
    g * δ ≤ e + c * W ^ 2 * n ^ ell * D ^ 2 * (Q ^ (1 / 8 : ℝ) + n ^ (-P) + p₁) + η ∧
    (W = 4 → 8 ≤ S.K → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      4 * Sent - 6 * (τ * logd + Real.binEntropy τ / a) - 6 * (δ / τ) * Sent ≤
        2 * logd - logz + 4 * budget + η) ∧
    (10 * a ≤ min 1 (1 / (32 * √((1 + 1 / g) * (c * n * D)))) → ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      2 * Sent + treeMean S _ tree (preGap Ψ S _) - treeMean S _ tree (postGap Ψ S _) ≤
        2 * (2 * logd - logz) / W + τ * treeMean S _ tree (preGap Ψ S _) + 2 * τ * logd +
          (3 + 1 / a) * Real.binEntropy τ + 37 * (512 * Real.exp 1 / g * (c * n * D)) * a -
          logz / a + δ / τ * max 0 (2 * Sent + maxGap Ψ S (S.n * S.m)) + η)

/-- **The statement (Scan*)**: for all exponents `F`, powers `P`, gaps `g`, constants `C_T` and all
bounds `B₀ (log n)^b` of the data near the region, there are constants `c_t > 0`, `C > 0`, `k` and a
threshold `N` such that the conclusion holds at every scale `n ≥ N`, for all regions, vectors,
families of terms and dimensions, all weights `W ≥ 1` with `(W / K) (1 + (2 r₀ + 1)² λ₀) ≤ c_t`, all
intervals `[p₀, p₁]` and all errors `η > 0`. `C` is asked to be positive because the condition of
the comparison (c) divides by its square root. The statement is proved in
`LGT.AreaLawInterface.scanStatement`. -/
def ScanStatement : Prop :=
  ∀ (F : ScannerExponents) (P g C_T B₀ : ℝ) (b : ℕ), 0 < g → 0 ≤ C_T → 0 ≤ B₀ →
  ∃ (ct C : ℝ) (k N : ℕ), 0 < ct ∧ 0 < C ∧ ∀ n : ℕ, N ≤ n →
  ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ)
    (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) (r₀ μ₀ : ℕ) (κ κ' : Type) [Fintype κ] [LinearOrder κ]
    [Fintype κ'] (e : ℝ)
    (t : LocalTerms Ψ (A.filter fun x ↦ x.val ∈ ambientDilation T (F.L n)) r₀ κ κ' e g)
    (lam₀ b_sh : ℝ) (E : Finset (RegionConfig (fun v ↦ Fin (q v)) (A.filter fun x ↦ x.val ∈ T))),
    ScanInputs Ψ A T n (F.L n) r₀ μ₀ t C_T lam₀ b_sh E →
    (r₀ : ℝ) ≤ B₀ * Real.log n ^ b → (μ₀ : ℝ) ≤ B₀ * Real.log n ^ b → 0 ≤ lam₀ →
    lam₀ ≤ B₀ * Real.log n ^ b →
    ∀ W p₀ p₁ η : ℝ, 1 ≤ W → W / (F.K n : ℝ) * (1 + (2 * r₀ + 1) ^ 2 * lam₀) ≤ ct →
      0 < p₀ → p₀ < p₁ → p₁ < 1 → 0 < η →
      ScanConclusion Ψ (scanOf hT A t.anchor F n r₀ μ₀) (A.filter fun x ↦ x.val ∈ T) E F.ell P C k
        e g lam₀ b_sh W p₀ p₁ η

end AreaLawInterface

end LGT
