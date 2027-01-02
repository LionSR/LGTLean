/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldBulk
import LGTLean.Examples.IsingBoundary.FieldThermal

/-!
# The external zero-temperature magnetization theorem

We isolate the literature input from the finite-size estimates. Periodic
squares of odd width are used here, including in the positive-field
thermodynamic limit. At fixed positive transverse field the needed
input is the existence of the stated iterated limits and vanishing
at the infimum of couplings with positive residual magnetization.

The source is Björnberg, arXiv:1405.6946v2, equations (1)–(3) and
Theorem 1.1 at inverse temperature infinity in dimension two. For the
positive-field limit on periodic squares see also Björnberg and
Grimmett, arXiv:0901.0328v2, §6, equation (6.1). The notation in the
first source is λ = a, δ = b, γ = u. The spin basis interchanges the
diagonal and transverse Pauli matrices. The additive scalar in the
Hamiltonian cancels in the ratio of traces.

The literature statement below is a hypothesis, with no Lean proof
asserted. Its equivalence to a statement about repeated finite-size
lower bounds, conditional on existence of the limits, is proved here.
-/

open Filter Topology Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

/-- The order of limits is low temperature, large volume, then
vanishing positive longitudinal field. All variables have an explicit
finite-volume interpretation. -/
def IsResidualMagnetization (a b M : ℝ) : Prop :=
  ∃ m : ℝ → ℝ, Tendsto m (𝓝[>] 0) (𝓝 M) ∧ ∀ u > 0, ∃ d : ℕ → ℝ,
    Tendsto d atTop (𝓝 (m u)) ∧ ∀ n : ℕ,
      Tendsto (siteThermal (2 * n + 1) a b u) atTop (𝓝 (d n))

/-- The external result on the residual magnetization. This is the
input from arXiv:1405.6946v2, Theorem 1.1 with (3), and
arXiv:0901.0328v2, equation (6.1). -/
def VanishingAtOnset (b : ℝ) : Prop :=
  ∃ M : ℝ → ℝ, (∀ a ≥ 0, IsResidualMagnetization a b (M a)) ∧
    M (sInf {a | 0 ≤ a ∧ 0 < M a}) = 0

variable {a b M : ℝ}

theorem IsResidualMagnetization.order_iff (h : IsResidualMagnetization a b M)
    (hb : 0 < b) : ResidualOrder a b ↔ 0 < M := by
  obtain ⟨m, hm, hl⟩ := h
  constructor
  · rintro ⟨ε, hε, he⟩
    refine hε.trans_le (ge_of_tendsto hm ?_)
    filter_upwards [he, self_mem_nhdsWithin] with u hu hu'
    obtain ⟨d, hd, hd'⟩ := hl u hu'
    refine ge_of_tendsto_of_frequently hd (hu.mono ?_)
    rintro n ⟨j, hj, hj'⟩
    exact hj'.trans_eq (tendsto_nhds_unique (tendsto_siteThermal hb hj) (hd' n))
  intro hp
  refine ⟨M / 2, by positivity, ?_⟩
  filter_upwards [hm.eventually_const_lt (show M / 2 < M by linarith), self_mem_nhdsWithin]
    with u hu hu'
  obtain ⟨d, hd, hd'⟩ := hl u hu'
  refine (hd.eventually_const_lt hu).frequently.mono fun n hn ↦ ?_
  let A := isHermitian_addField
    (isHermitian_twistedMatrix (l := 2 * n + 1) (fun _ ↦ 1) a b) spinTotal u
  obtain ⟨j, hj⟩ := Finite.exists_max A.eigenvalues
  exact ⟨j, hj, hn.le.trans_eq (tendsto_nhds_unique (hd' n) (tendsto_siteThermal hb hj))⟩

/-- One-sided use of critical continuity. If a positive residual
magnetization is seen, it is already seen at some smaller coupling.
No estimate on the size of that decrease is used. -/
theorem VanishingAtOnset.smaller (h : VanishingAtOnset b) (hb : 0 < b)
    (ha : 0 ≤ a) (ho : ResidualOrder a b) : ∃ c, 0 ≤ c ∧ c < a ∧ ResidualOrder c b := by
  obtain ⟨M, hM, hcrit⟩ := h
  let S := {c | 0 ≤ c ∧ 0 < M c}
  have hm := ((hM a ha).order_iff hb).mp ho
  have haS : a ∈ S := ⟨ha, hm⟩
  by_contra! hno
  have he : sInf S = a := by
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ haS)
      (le_csInf ⟨a, haS⟩ (fun c hc ↦ ?_))
    exact le_of_not_gt fun hlt ↦ hno c hc.1 hlt (((hM c hc.1).order_iff hb).mpr hc.2)
  change M (sInf S) = 0 at hcrit
  rw [he] at hcrit
  exact hm.ne' hcrit

end LGT.Ising.Boundary
