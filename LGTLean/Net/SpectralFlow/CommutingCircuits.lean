/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingLayers
import LGTLean.Net.SpectralFlow.Causality

/-!
# Circuits whose layers consist of commuting gates

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Let the cells
of a circuit geometry `Γ` have diameter at most `s` (`CellDiameterLE g Γ s`). A commuting layer
(`CommutingLayer Γ X l`) is a list of pairwise commuting unitaries, each supported in a cell. The
cells may overlap.

Conjugation by one such layer enlarges the support of an operator by at most the distance `s`: the
gates that do not meet the support commute with the operator and can be moved to one side, where
they cancel. Hence a product of `t` commuting layers has the causal radius `t s`
(`HasCausalRadius`). `ClustersAt g x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all
contractions `A`, `B` supported in regions at distance more than `d`. If a unit vector is obtained
from a product vector by `t` commuting layers, then it satisfies `ClustersAt g z (2 t s) 0`.

## Main definitions

* `ManyBody.SpectralFlow.PreparedByCommutingLayers`: vectors obtained from a product vector by a
  given number of commuting layers.

## Main results

* `ManyBody.SpectralFlow.causalRadius_layer`, `ManyBody.SpectralFlow.causalRadius_layers`: the
  causal radius.
* `ManyBody.SpectralFlow.PreparedByCommutingLayers.clustersAt`: exact clustering.
-/

open Matrix Finset QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {m r s : ℕ} {D : ℝ}
  {g : Geometry V D m} {Γ : QuantumCircuit.Geometry V}

local notation "𝓜" => Matrix (Config X) (Config X) ℂ

/-- The identity has the causal radius zero. -/
theorem HasCausalRadius.one (X : V → Type) [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (g : Geometry V D m) : HasCausalRadius X g 0 1 := by
  intro S A hA
  rw [star_one, one_mul, mul_one]
  refine supportedOperators_mono (fun v hv ↦ mem_biUnion.mpr ⟨v, hv, g.mem_ball.mpr ?_⟩) hA
  exact (g.refl v).le

/-- The causal radius of a product is at most the sum of the causal radii of the factors. -/
theorem HasCausalRadius.mul {U W : 𝓜} (hU : HasCausalRadius X g r U)
    (hW : HasCausalRadius X g s W) : HasCausalRadius X g (r + s) (U * W) := by
  intro S A hA
  have he : star (U * W) * A * (U * W) = star W * (star U * A * U) * W := by
    simp only [star_mul, mul_assoc]
  rw [he]
  refine supportedOperators_mono ?_ (hW _ _ (hU S A hA))
  intro i hi
  obtain ⟨j, hj, hji⟩ := mem_biUnion.mp hi
  obtain ⟨k, hk, hkj⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨k, hk, g.mem_ball.mpr ((g.triangle k j i).trans
    (Nat.add_le_add (g.mem_ball.mp hkj) (g.mem_ball.mp hji)))⟩

/-- If the cells have diameter at most `s`, the product of a layer of commuting gates has the causal
radius `s`. -/
theorem causalRadius_layer (hd : CellDiameterLE g Γ s)
    {l : List 𝓜} (hl : CommutingLayer Γ X l) : HasCausalRadius X g s l.prod := by
  intro S A hA
  induction l with
  | nil =>
    rw [List.prod_nil, star_one, one_mul, mul_one]
    refine supportedOperators_mono (fun v hv ↦ mem_biUnion.mpr ⟨v, hv, g.mem_ball.mpr ?_⟩) hA
    rw [g.refl]
    exact Nat.zero_le _
  | cons U l ih =>
    obtain ⟨hc, ht⟩ := List.pairwise_cons.mp hl.1
    have hh := ih ⟨ht, fun W hW ↦ hl.2 W (List.mem_cons_of_mem _ hW)⟩
    obtain ⟨hu, b, hb⟩ := hl.2 U (List.mem_cons_self ..)
    rw [List.prod_cons]
    by_cases h : Disjoint S (Γ.cell b)
    · have he := commute_of_mem_supportedOperators_of_disjoint hA hb h
      rw [star_mul, mul_assoc _ A, mul_assoc, ← mul_assoc A, he.eq, mul_assoc U,
        ← mul_assoc (star U) U, Unitary.star_mul_self_of_mem hu, one_mul, ← mul_assoc]
      exact hh
    · obtain ⟨u, huS, hub⟩ := not_disjoint_iff.mp h
      have hm : U ∈ supportedOperators X (S.biUnion fun v ↦ g.ball v s) :=
        supportedOperators_mono (fun v hv ↦ mem_biUnion.mpr ⟨u, huS,
          g.mem_ball.mpr (hd b u hub v hv)⟩) hb
      rw [(Commute.list_prod_right l U hc).eq, star_mul]
      simpa only [mul_assoc] using mul_mem (mul_mem (star_mem hm) hh) hm

/-- If the cells have diameter at most `s`, the product of `t` commuting layers is unitary with the
causal radius `t s`. -/
theorem causalRadius_layers (hd : CellDiameterLE g Γ s)
    {ls : List (List 𝓜)} (hl : ∀ l ∈ ls, CommutingLayer Γ X l) :
    (ls.map List.prod).prod ∈ unitary _ ∧
      HasCausalRadius X g (ls.length * s) (ls.map List.prod).prod := by
  induction ls with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, List.length_nil, zero_mul] using
      And.intro (one_mem (unitary 𝓜)) (HasCausalRadius.one X g)
  | cons l ls ih =>
    have h := hl l (List.mem_cons_self ..)
    obtain ⟨hu, hc⟩ := ih (fun l' hl' ↦ hl l' (List.mem_cons_of_mem _ hl'))
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨mul_mem (List.prod_induction (fun U ↦ U ∈ unitary 𝓜)
      (fun _ _ h1 h2 ↦ mul_mem h1 h2) (one_mem _) fun U hU ↦ (h.2 U hU).1) hu,
      (causalRadius_layer hd h).mul hc⟩

/-- The vector `z` is obtained from a product vector of norm one by the product of `t` commuting
layers. The rightmost factor of the product acts first. -/
def PreparedByCommutingLayers (Γ : QuantumCircuit.Geometry V) (t : ℕ)
    (z : EuclideanSpace ℂ (Config X)) : Prop :=
  ∃ (ls : List (List 𝓜)) (x : EuclideanSpace ℂ (Config X)) (v : (i : V) → X i → ℂ),
    ls.length = t ∧ (∀ l ∈ ls, CommutingLayer Γ X l) ∧ ‖x‖ = 1 ∧
    x.ofLp = QuantumCircuit.productVector v ∧ z = toEuclideanLin (ls.map List.prod).prod x

/-- Let the cells have diameter at most `s`, and let `z` be obtained from a unit product vector by
`r` commuting layers. Then `‖z‖ = 1`, and the connected correlations of `z` beyond distance `2 r s`
vanish. -/
theorem PreparedByCommutingLayers.clustersAt {z : EuclideanSpace ℂ (Config X)}
    (hp : PreparedByCommutingLayers (X := X) Γ r z) (hd : CellDiameterLE g Γ s) :
    ‖z‖ = 1 ∧ ClustersAt (X := X) g z (2 * (r * s)) 0 := by
  obtain ⟨ls, x, v, rfl, hl, hx, hv, rfl⟩ := hp
  obtain ⟨hu, hc⟩ := causalRadius_layers hd hl
  exact ⟨(norm_toEuclideanLin_of_unitary hu x).trans hx, hc.clustersAt hu hx v hv⟩

end ManyBody.SpectralFlow

end
