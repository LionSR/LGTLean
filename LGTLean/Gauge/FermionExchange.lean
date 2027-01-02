/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Net.FlavourExchange

/-!
# The exchange of the components of the fermions of a gauge theory

The global fermions `ψ_{v,a}` of the Jordan–Wigner construction on a lattice are fermionic modes
(`LGT.GaugeSystem.isFermionModes_jw`), so that the algebra of `LGTLean/Net/FlavourExchange.lean`
applies: `N_v = Σ_a ψ†_{v,a} ψ_{v,a}` is the number of fermions at a vertex and
`Π_{xy} = Σ_{ab} ψ†_{x,a} ψ_{x,b} ψ†_{y,b} ψ_{y,a}` exchanges the components of two fermions. The
first is an operator of the vertex, without strings (`LGT.GaugeSystem.fermionNumber_eq`).

A hop along a link and its return, `ψ†_x K ψ_y · ψ†_y K' ψ_x` with operators `K`, `K'` of the link,
is `(N_x - Π_{xy}) K K'` (`LGT.GaugeSystem.hop_mul_hop`). The statements are not taken from a
source.

## Main definitions

* `LGT.GaugeSystem.fermionNumber`, `LGT.GaugeSystem.fermionExchange`.

## Main results

* `LGT.GaugeSystem.isFermionModes_jw`, `LGT.GaugeSystem.hop_mul_hop`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [Ring 𝒜]
  [Algebra ℂ 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) [LinearOrder V] [Fintype V]

/-- The number of fermions `N_v = Σ_a ψ†_{v,a} ψ_{v,a}` at the vertex `v`. -/
def fermionNumber (v : V) : 𝒜 :=
  siteNumber (fun i : V × n ↦ S.jwCreation τ i.1 i.2) (fun i ↦ S.jwAnnihilation τ i.1 i.2) v

/-- **The exchange of the components of the fermions at two vertices**,
`Π_{xy} = Σ_{ab} ψ†_{x,a} ψ_{x,b} ψ†_{y,b} ψ_{y,a}`. -/
def fermionExchange (x y : V) : 𝒜 :=
  flavourExchange (fun i : V × n ↦ S.jwCreation τ i.1 i.2) (fun i ↦ S.jwAnnihilation τ i.1 i.2) x y

variable {S τ}

/-- The number of fermions is an operator of the vertex, without strings. -/
theorem fermionNumber_eq (hτ : ∀ v, τ v * τ v = 1) (v : V) : S.fermionNumber τ v =
    S.matterEmb v (∑ a, (S.matter v).ψdag a * (S.matter v).ψ a) := by
  rw [map_sum]
  exact sum_congr rfl fun a _ ↦ S.jw_same τ hτ v _ _

variable (hτ : ∀ v, (S.matter v).IsJWString (τ v)) (hc : ∀ v, (S.matter v).IsCAR)
include hτ hc

/-- **The global fermions of a lattice are fermionic modes**, labelled by the vertices and the
components. -/
theorem isFermionModes_jw : IsFermionModes (Algebra.ofId ℂ 𝒜)
    (fun i : V × n ↦ S.jwCreation τ i.1 i.2) (fun i ↦ S.jwAnnihilation τ i.1 i.2) :=
  .of_complex
    (fun i j ↦ by simp only [S.jwAnnihilation_jwCreation hτ hc, Prod.ext_iff])
    (fun _ _ ↦ S.jwCreation_anticomm hτ hc _ _ _ _)
    fun _ _ ↦ S.jwAnnihilation_anticomm hτ hc _ _ _ _

/-- **A hop from `y` to `x ≠ y` and back**: `ψ†_x K ψ_y · ψ†_y K' ψ_x = (N_x - Π_{xy}) K K'` for
operators `K`, `K'` of a link, with the products of `ψ†` and `ψ` summed over the components. -/
theorem hop_mul_hop {x y : V} (hxy : x ≠ y) (e : E) (K K' : AL e) :
    (∑ a, S.jwCreation τ x a * (S.linkEmb e K * S.jwAnnihilation τ y a)) *
        ∑ a, S.jwCreation τ y a * (S.linkEmb e K' * S.jwAnnihilation τ x a) =
      (S.fermionNumber τ x - S.fermionExchange τ x y) * S.linkEmb e (K * K') := by
  have h1 (v w : V) (L : AL e) :
      ∑ a, S.jwCreation τ v a * (S.linkEmb e L * S.jwAnnihilation τ w a) =
        (∑ a, S.jwCreation τ v a * S.jwAnnihilation τ w a) * S.linkEmb e L := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ ↦ by
      rw [(S.commute_linkEmb_jwAnnihilation e L w a).eq, mul_assoc]
  have h2 : Commute (S.linkEmb e K) (∑ a, S.jwCreation τ y a * S.jwAnnihilation τ x a) :=
    .sum_right _ _ _ fun a _ ↦
      (S.commute_linkEmb_jwCreation e K y a).mul_right (S.commute_linkEmb_jwAnnihilation e K x a)
  rw [h1, h1, mul_assoc, ← mul_assoc (S.linkEmb e K), h2.eq, mul_assoc, ← mul_assoc, ← map_mul]
  exact congrArg (· * _) ((isFermionModes_jw hτ hc).hop_mul_hop hxy)

theorem fermionExchange_comm {x y : V} (hxy : x ≠ y) :
    S.fermionExchange τ x y = S.fermionExchange τ y x :=
  (isFermionModes_jw hτ hc).flavourExchange_comm hxy

end GaugeSystem

end LGT
