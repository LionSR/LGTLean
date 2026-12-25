/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PhysicalDimension.CliffordFixedSpace
import LGTLean.Models.PhysicalDimension.PowerOfTwo

/-!
# The physical space of a `ℤ_N` gauge theory is not fixed by Clifford stabilizers

In the binary encoding of the `ℤ_N` theory with `N = 2^η` and staggered fermions, a link carries
`η` qubits, the binary digits of its flux, and a site carries one qubit, its occupation number.
Turco, Spagnoli and Roggero describe the physical space in one dimension by Clifford stabilizers
for every `η`. In higher dimensions their stabilizers contain Toffoli gates for `η > 2`, and they
write: "It still remains to be formally shown that non-Clifford operations are actually required
for `d ≥ 2` and `η > 2`, we conjecture that it is."

This file proves the conjecture on the periodic hypercubic lattice of even size: **for `d ≥ 2` and
`η ≥ 3` no set of Clifford operators has the physical space as its common fixed space**
(`LGT.binaryPhysical_ne_clifford_fixed`).

**Proof.** The basis states fixed by a Clifford operator are cut out by quadratic polynomials in
the qubit labels, see `LGTLean.Models.PhysicalDimension.CliffordFixedSpace`. It is enough to find
fifteen configurations that satisfy the Gauss laws and a sixteenth that does not, such that
quadratic polynomials do not separate the sixteenth from the others. Take two neighbouring sites
`v` (even) and `w` (odd) and four paths with disjoint links: two from `w` to `v` with the fluxes
`A` and `B`, and two from `v` to `w` with the fluxes `C` and `D`. The Gauss laws reduce to
```
C + D - A - B = n   mod 2^η,
```
where `n` is the occupation number at `v`, and `1 - n` that at `w`. For `η = 3` the sixteen
configurations `(A, B, C, D, n)` are sums over `ℤ/2`, digit by digit, of
```
(0, 0, 1, 0, 1), (1, 0, 1, 0, 0), (0, 1, 1, 0, 0), (3, 0, 4, 0, 1), (1, 0, 0, 1, 0),
```
and the sixteenth is `(2, 0, 5, 1, 0)`, which violates the law by `4`. For `η ≥ 4` the matter stays
in its vacuum, and `n` becomes the digit of `A` and `B` below the three digits in use.

Source: arXiv:2607.14861, conclusions; the encoding is that of Section
`subsec:binary-stabilizer-1d`.

## Main definitions

* `LGT.binaryConfig` — the configuration encoded by the labels of the qubits.
* `LGT.binaryPhysical` — the physical space in the binary encoding.

## Main results

* `LGT.binaryConfig_bijective` — the encoding is one to one.
* `LGT.binaryPhysical_ne_clifford_fixed_of_label` — the statement on a lattice with four paths as
  above.
* `LGT.binaryPhysical_ne_clifford_fixed` — the conjecture on the hypercubic torus.
-/

open Finset Matrix

namespace LGT

/-! ### The binary encoding -/

/-- The number with the binary digits `b`. -/
def bitValue {η : ℕ} (b : Fin η → ZMod 2) : ℕ := ∑ k, (b k).val * 2 ^ (k : ℕ)

lemma bitValue_bijective (η : ℕ) :
    Function.Bijective fun b : Fin η → ZMod 2 ↦ (bitValue b : ZMod (2 ^ η)) := by
  have hlt (b : Fin η → ZMod 2) : bitValue b < 2 ^ η := by
    have h : bitValue b = (finFunctionFinEquiv (m := 2) (n := η) b : ℕ) :=
      (finFunctionFinEquiv_apply (m := 2) (n := η) b).symm
    rw [h]
    exact Fin.is_lt _
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b c h ↦ ?_, by simp [ZMod.card]⟩
  have h1 : bitValue b = bitValue c := by
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
    exact Nat.ModEq.eq_of_lt_of_lt h2 (hlt b) (hlt c)
  refine (finFunctionFinEquiv (m := 2) (n := η)).injective (Fin.ext ?_)
  exact (finFunctionFinEquiv_apply (m := 2) (n := η) b).trans
    (h1.trans (finFunctionFinEquiv_apply (m := 2) (n := η) c).symm)

variable {V E : Type*} [Fintype V] {η : ℕ}

/-- **The binary encoding**: the qubit of a site is its occupation number, and the `η` qubits of a
link are the binary digits of its flux. Source: arXiv:2607.14861, Section
`subsec:binary-stabilizer-1d`. -/
def binaryConfig (x : V ⊕ E × Fin η → ZMod 2) : Finset V × (E → ZMod (2 ^ η)) :=
  (univ.filter fun v ↦ x (.inl v) = 1, fun e ↦ bitValue fun k ↦ x (.inr (e, k)))

@[simp] lemma mem_binaryConfig {x : V ⊕ E × Fin η → ZMod 2} {v : V} :
    v ∈ (binaryConfig x).1 ↔ x (.inl v) = 1 := by
  simp [binaryConfig]

/-- The binary encoding is one to one. -/
theorem binaryConfig_bijective :
    Function.Bijective (binaryConfig : (V ⊕ E × Fin η → ZMod 2) → _) := by
  classical
  constructor
  · intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext i
    rcases i with v | ⟨e, k⟩
    · have h3 : x (.inl v) = 1 ↔ y (.inl v) = 1 := by
        simpa [binaryConfig] using Finset.ext_iff.1 h1 v
      generalize x (.inl v) = a at h3
      generalize y (.inl v) = b at h3
      revert a b
      decide
    · exact congrFun ((bitValue_bijective η).1 (congrFun h2 e)) k
  · rintro ⟨s, l⟩
    choose b hb using fun e ↦ (bitValue_bijective η).2 (l e)
    refine ⟨Sum.elim (fun v ↦ if v ∈ s then 1 else 0) fun p ↦ b p.1 p.2, Prod.ext ?_ ?_⟩
    · ext v
      simp [binaryConfig]
    · funext e
      exact hb e

variable [DecidableEq V] [Fintype E]

/-- **The physical space in the binary encoding.** -/
def binaryPhysical (Λ : Lattice V E) (η : ℕ) (odd : Finset V) :
    Submodule ℂ ((V ⊕ E × Fin η → ZMod 2) → ℂ) :=
  (staggeredPhysical Λ (2 ^ η) odd).map (LinearMap.funLeft ℂ ℂ binaryConfig)

variable {Λ : Lattice V E} {odd : Finset V}

/-- A basis state is physical when its configuration satisfies the Gauss laws. -/
lemma basisState_mem_binaryPhysical {x : V ⊕ E × Fin η → ZMod 2} :
    basisState x ∈ binaryPhysical Λ η odd ↔ SatisfiesGauss Λ (2 ^ η) odd (binaryConfig x) := by
  classical
  constructor
  · rintro ⟨ψ, hψ, h⟩
    by_contra hx
    have h1 := congrFun h x
    rw [LinearMap.funLeft_apply, mem_staggeredPhysical.1 hψ _ hx] at h1
    simp [basisState] at h1
  · intro hx
    refine ⟨Pi.single (binaryConfig x) 1, mem_staggeredPhysical.2 fun y hy ↦ ?_, ?_⟩
    · exact Pi.single_eq_of_ne (fun h ↦ hy (by rw [h]; exact hx)) _
    · funext y
      simp [basisState, LinearMap.funLeft_apply, Pi.single_apply, binaryConfig_bijective.1.eq_iff]

/-! ### Four paths between two sites -/

section Label

variable (v w : V) (label : E → Option (Fin 4)) (odd) (η)

/-- The change of the qubit labels for the binary digits `q.1` of the fluxes along four paths and
the change `q.2` of the occupation numbers at the two ends. -/
private def pathBits : (Fin 4 → Fin η → ZMod 2) × ZMod 2 →+ (V ⊕ E × Fin η → ZMod 2) where
  toFun q := Sum.elim (fun u ↦ if u = v ∨ u = w then q.2 else 0)
    fun p ↦ (label p.1).elim 0 fun j ↦ q.1 j p.2
  map_zero' := by
    funext i
    rcases i with u | ⟨e, k⟩
    · simp
    · rcases h : label e <;> simp [h]
  map_add' q q' := by
    funext i
    rcases i with u | ⟨e, k⟩
    · by_cases h : u = v ∨ u = w <;> simp [h]
    · rcases h : label e <;> simp [h]

/-- The qubit labels of the vacuum: the odd sites are occupied and there is no flux. -/
private def vacuumBits : V ⊕ E × Fin η → ZMod 2 := Sum.elim (fun u ↦ if u ∈ odd then 1 else 0) 0

/-- The Gauss law at the site `v`, in the integers. -/
private def pathFlux (q : (Fin 4 → Fin η → ZMod 2) × ZMod 2) : ℤ :=
  bitValue (q.1 2) + bitValue (q.1 3) - bitValue (q.1 0) - bitValue (q.1 1) - q.2.val

variable {v w label odd η}

private lemma satisfiesGauss_pathBits (hvw : v ≠ w) (hv : v ∉ odd) (hw : w ∈ odd)
    (hlabel : ∀ (a : Fin 4 → ZMod (2 ^ η)) u, Λ.divergence (fun e ↦ (label e).elim 0 a) u =
      if u = v then a 2 + a 3 - a 0 - a 1 else if u = w then -(a 2 + a 3 - a 0 - a 1) else 0)
    (q : (Fin 4 → Fin η → ZMod 2) × ZMod 2) :
    SatisfiesGauss Λ (2 ^ η) odd (binaryConfig (vacuumBits η odd + pathBits η v w label q)) ↔
      ((2 ^ η : ℕ) : ℤ) ∣ pathFlux η q := by
  have hflux : (binaryConfig (vacuumBits η odd + pathBits η v w label q)).2 =
      fun e ↦ (label e).elim 0 fun j ↦ (bitValue (q.1 j) : ZMod (2 ^ η)) := by
    funext e
    rcases h : label e <;> simp [binaryConfig, vacuumBits, pathBits, h, bitValue]
  have hcharge (u : V) :
      staggeredCharge odd (binaryConfig (vacuumBits η odd + pathBits η v w label q)).1 u =
        if u = v then (q.2.val : ℤ) else if u = w then -(q.2.val : ℤ) else 0 := by
    have h2 : ∀ n : ZMod 2, ((if n = 1 then 1 else 0 : ℤ) = n.val) ∧
        ((if 1 + n = 1 then 1 else 0 : ℤ) - 1 = -n.val) := by decide
    simp only [staggeredCharge, mem_binaryConfig, vacuumBits, pathBits, Pi.add_apply, Sum.elim_inl,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases huv : u = v
    · subst huv
      simpa [hv] using (h2 q.2).1
    · by_cases huw : u = w
      · subst huw
        simpa [hw, huv] using (h2 q.2).2
      · by_cases hu : u ∈ odd <;> simp [hu, huv, huw]
  have hint : ((pathFlux η q : ℤ) : ZMod (2 ^ η)) =
      bitValue (q.1 2) + bitValue (q.1 3) - bitValue (q.1 0) - bitValue (q.1 1) -
        (q.2.val : ℕ) := by
    simp [pathFlux]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hint]
  constructor
  · intro h
    have h1 := h v
    rw [hflux, hlabel, hcharge] at h1
    simp only [ite_true, Int.cast_natCast] at h1
    rw [h1, sub_self]
  · intro h u
    rw [hflux, hlabel, hcharge]
    rw [sub_eq_zero] at h
    split_ifs
    · rw [h, Int.cast_natCast]
    · rw [h, Int.cast_neg, Int.cast_natCast]
    · rw [Int.cast_zero]

/-! ### Sixteen local configurations -/

private lemma bitValue_append {m n : ℕ} (b : Fin n → ZMod 2) :
    bitValue (Fin.append (0 : Fin m → ZMod 2) b) = 2 ^ m * bitValue b := by
  have h0 (i : Fin m) : (Fin.append (0 : Fin m → ZMod 2) b (Fin.castAdd n i)).val = 0 := by simp
  simp only [bitValue, Fin.sum_univ_add, mul_sum, h0, zero_mul, sum_const_zero, zero_add,
    Fin.append_right, Fin.val_natAdd]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma bitValue_cons {n : ℕ} (c : ZMod 2) (b : Fin n → ZMod 2) :
    bitValue (Fin.cons c b : Fin (n + 1) → ZMod 2) = c.val + 2 * bitValue b := by
  simp only [bitValue, Fin.sum_univ_succ, mul_sum, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, mul_one]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)

/-- The configurations for `η = 3` are contained in those for every larger `η`. -/
private lemma exists_localMap (hη : 3 ≤ η) :
    ∃ β : (Fin 4 → Fin 3 → ZMod 2) × ZMod 2 →+ (Fin 4 → Fin η → ZMod 2) × ZMod 2,
      ∀ p, ((2 ^ η : ℕ) : ℤ) ∣ pathFlux η (β p) ↔ 8 ∣ pathFlux 3 p := by
  obtain rfl | ⟨m, rfl⟩ : η = 3 ∨ ∃ m, η = m + 4 := by
    rcases hη.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr ⟨η - 4, by omega⟩
  · exact ⟨AddMonoidHom.id _, fun p ↦ Iff.rfl⟩
  · refine ⟨{ toFun := fun p ↦ (fun j ↦ Fin.append (0 : Fin m → ZMod 2)
                (Fin.cons (if j = 0 ∨ j = 1 then p.2 else 0) (p.1 j) : Fin 4 → ZMod 2), 0)
              map_zero' := ?_
              map_add' := ?_ }, fun p ↦ ?_⟩
    · refine Prod.ext (funext fun j ↦ funext fun k ↦ ?_) rfl
      refine Fin.addCases (fun i ↦ by simp) (fun i ↦ ?_) k
      refine Fin.cases (by simp) (fun i ↦ by simp) i
    · intro p p'
      refine Prod.ext (funext fun j ↦ funext fun k ↦ ?_) (by simp)
      refine Fin.addCases (fun i ↦ by simp) (fun i ↦ ?_) k
      refine Fin.cases ?_ (fun i ↦ by simp) i
      by_cases h : j = 0 ∨ j = 1 <;> simp [h]
    · have h : pathFlux (m + 4) ((fun j ↦ Fin.append (0 : Fin m → ZMod 2)
          (Fin.cons (if j = 0 ∨ j = 1 then p.2 else 0) (p.1 j) : Fin 4 → ZMod 2)), 0) =
          2 ^ m * 2 * pathFlux 3 p := by
        simp only [pathFlux, bitValue_append, bitValue_cons]
        simp
        ring
      change _ ∣ pathFlux (m + 4) (_, 0) ↔ _
      rw [h, show ((2 ^ (m + 4) : ℕ) : ℤ) = 2 ^ m * 2 * 8 by push_cast; ring]
      exact mul_dvd_mul_iff_left (by positivity)

/-- The five local configurations `(A, B, C, D, n)` with the values `(0, 0, 1, 0, 1)`,
`(1, 0, 1, 0, 0)`, `(0, 1, 1, 0, 0)`, `(3, 0, 4, 0, 1)` and `(1, 0, 0, 1, 0)`, in binary digits with
the lowest digit first. -/
private def localConfig : Fin 5 → (Fin 4 → Fin 3 → ZMod 2) × ZMod 2 :=
  ![(![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], 1),
    (![![1, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], 0),
    (![![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 0]], 0),
    (![![1, 1, 0], ![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], 1),
    (![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], 0)]

private lemma localConfig_physical :
    (∀ i, 8 ∣ pathFlux 3 (localConfig i)) ∧
      (∀ I ∈ fifteenSets, 8 ∣ pathFlux 3 (∑ i ∈ I, localConfig i)) ∧
        ¬ 8 ∣ pathFlux 3 (∑ i ∈ {0, 3, 4}, localConfig i) := by
  decide

/-- **On a lattice with four paths between an even and an odd site no set of Clifford operators has
the physical space as its common fixed space**, for `N = 2^η` with `η ≥ 3`. The paths are given by
`label`, the number of the path through a link; the fluxes `a 0`, `a 1` run from `w` to `v` and the
fluxes `a 2`, `a 3` from `v` to `w`. -/
theorem binaryPhysical_ne_clifford_fixed_of_label [DecidableEq E] (hη : 3 ≤ η) (hvw : v ≠ w)
    (hv : v ∉ odd) (hw : w ∈ odd)
    (hlabel : ∀ (a : Fin 4 → ZMod (2 ^ η)) u, Λ.divergence (fun e ↦ (label e).elim 0 a) u =
      if u = v then a 2 + a 3 - a 0 - a 1 else if u = w then -(a 2 + a 3 - a 0 - a 1) else 0)
    {𝒞 : Set (Matrix (V ⊕ E × Fin η → ZMod 2) (V ⊕ E × Fin η → ZMod 2) ℂ)}
    (h𝒞 : ∀ U ∈ 𝒞, IsClifford U) :
    (binaryPhysical Λ η odd : Set ((V ⊕ E × Fin η → ZMod 2) → ℂ)) ≠
      {ψ | ∀ U ∈ 𝒞, U *ᵥ ψ = ψ} := by
  intro h
  obtain ⟨β, hβ⟩ := exists_localMap hη
  let f := (pathBits η v w label).comp β
  have hphys (p : (Fin 4 → Fin 3 → ZMod 2) × ZMod 2) :
      (∀ U ∈ 𝒞, U *ᵥ basisState (vacuumBits η odd + f p) = basisState (vacuumBits η odd + f p)) ↔
        8 ∣ pathFlux 3 p := by
    rw [← hβ, ← satisfiesGauss_pathBits hvw hv hw hlabel, ← basisState_mem_binaryPhysical]
    exact (Set.ext_iff.1 h _).symm
  obtain ⟨h1, h2, h3⟩ := localConfig_physical
  refine h3 ((hphys _).1 fun U hU ↦ ?_)
  rw [map_sum]
  refine (h𝒞 U hU).mulVec_basisState_of_fifteen ?_ (fun i ↦ (hphys _).2 (h1 i) U hU) fun I hI ↦ ?_
  · simpa using (hphys 0).2 (by decide) U hU
  · rw [← map_sum]
    exact (hphys _).2 (h2 I hI) U hU

end Label

/-! ### The hypercubic torus -/

section Torus

variable {L d : ℕ} [NeZero L] {X : Type*} [AddCommGroup X]

/-- The flux `a` along the closed line through `p` in the direction `μ`. -/
private def lineFlux (μ : Fin d) (p : Fin d → ZMod L) (a : X) :
    (Fin d → ZMod L) × Fin d → X :=
  fun e ↦ if e.2 = μ ∧ ∀ ν, ν ≠ μ → e.1 ν = p ν then a else 0

private lemma divergence_lineFlux (μ : Fin d) (p : Fin d → ZMod L) (a : X) (u : Fin d → ZMod L) :
    (hypercubicTorus L d).divergence (lineFlux μ p a) u = 0 := by
  rw [Lattice.divergence, sum_eq_single (u, μ), sum_eq_single (u - Pi.single μ 1, μ)]
  · have h : (∀ ν, ν ≠ μ → (u - Pi.single μ 1 : Fin d → ZMod L) ν = p ν) ↔
        ∀ ν, ν ≠ μ → u ν = p ν :=
      forall₂_congr fun ν hν ↦ by rw [Pi.sub_apply, Pi.single_eq_of_ne hν, sub_zero]
    simp only [lineFlux, h, sub_add_cancel, ite_true, true_and, sub_self]
  · rintro ⟨x, ν⟩ - hne
    refine ite_eq_right_iff.2 fun hx ↦ ite_eq_right_iff.2 fun h ↦ (hne ?_).elim
    obtain rfl : ν = μ := h.1
    exact Prod.ext (eq_sub_of_add_eq hx) rfl
  · simp
  · rintro ⟨x, ν⟩ - hne
    refine ite_eq_right_iff.2 fun hx ↦ ite_eq_right_iff.2 fun h ↦ (hne ?_).elim
    exact Prod.ext hx h.1
  · simp

private lemma divergence_single' {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    {Λ : Lattice V E} (e : E) (a : X) (u : V) :
    Λ.divergence (Pi.single e a) u =
      (if u = Λ.src e then a else 0) - if u = Λ.dst e then a else 0 := by
  rw [Lattice.divergence, sum_eq_single e (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp),
    sum_eq_single e (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp [eq_comm]

/-- The paths between `0` and `0 + μ̂` in the plane of two directions `μ` and `ν`. The paths `0` and
`2` make up the line through `0` in the direction `μ`. The paths `1` and `3` make up the line
through `ν̂` in the direction `μ` and the lines through `0` and `μ̂` in the direction `ν`. -/
private def torusLabel (μ ν : Fin d) (e : (Fin d → ZMod L) × Fin d) : Option (Fin 4) :=
  if e.2 = μ then
    if e.1 = 0 then some 2
    else if e.1 = Pi.single ν 1 then some 3
    else if ∀ κ, κ ≠ μ → e.1 κ = 0 then some 0
    else if ∀ κ, κ ≠ μ → e.1 κ = (Pi.single ν 1 : Fin d → ZMod L) κ then some 1
    else none
  else if e.2 = ν then
    if e.1 = 0 then some 3
    else if e.1 = Pi.single μ 1 then some 1
    else if ∀ κ, κ ≠ ν → e.1 κ = 0 then some 1
    else if ∀ κ, κ ≠ ν → e.1 κ = (Pi.single μ 1 : Fin d → ZMod L) κ then some 3
    else none
  else none

omit [NeZero L] in
private lemma torusLabel_elim [Fact (1 < L)] {μ ν : Fin d} (hμν : μ ≠ ν) (a : Fin 4 → X) :
    (fun e : (Fin d → ZMod L) × Fin d ↦ (torusLabel μ ν e).elim 0 a) =
      lineFlux μ 0 (a 0) + Pi.single (0, μ) (a 2 - a 0) +
        (lineFlux μ (Pi.single ν 1) (a 1) + Pi.single (Pi.single ν 1, μ) (a 3 - a 1)) +
        (lineFlux ν 0 (a 1) + Pi.single (0, ν) (a 3 - a 1)) +
        (lineFlux ν (Pi.single μ 1) (a 3) + Pi.single (Pi.single μ 1, ν) (a 1 - a 3)) := by
  have h01 (κ : Fin d) : (Pi.single κ 1 : Fin d → ZMod L) ≠ 0 := by simp
  have hline {κ κ' : Fin d} (h : κ ≠ κ') (x : Fin d → ZMod L) :
      ¬ ((∀ ρ, ρ ≠ κ → x ρ = 0) ∧ ∀ ρ, ρ ≠ κ → x ρ = (Pi.single κ' 1 : Fin d → ZMod L) ρ) := by
    rintro ⟨h1, h2⟩
    have h3 := (h1 κ' h.symm).symm.trans (h2 κ' h.symm)
    simp at h3
  -- the value on a link in one of the two directions
  have key {κ κ' : Fin d} (h : κ ≠ κ') (x : Fin d → ZMod L) (b c f g : X) :
      (if x = 0 then c else if x = Pi.single κ' 1 then g
        else if ∀ ρ, ρ ≠ κ → x ρ = 0 then b
        else if ∀ ρ, ρ ≠ κ → x ρ = (Pi.single κ' 1 : Fin d → ZMod L) ρ then f else 0) =
      (if ∀ ρ, ρ ≠ κ → x ρ = 0 then b else 0) + (if x = 0 then c - b else 0) +
        ((if ∀ ρ, ρ ≠ κ → x ρ = (Pi.single κ' 1 : Fin d → ZMod L) ρ then f else 0) +
          if x = Pi.single κ' 1 then g - f else 0) := by
    have h2 := hline h x
    have h3 : x = 0 → ∀ ρ, ρ ≠ κ → x ρ = 0 := fun h ρ _ ↦ congrFun h ρ
    have h4 : x = Pi.single κ' 1 → ∀ ρ, ρ ≠ κ → x ρ = (Pi.single κ' 1 : Fin d → ZMod L) ρ :=
      fun h ρ _ ↦ congrFun h ρ
    split_ifs
    all_goals first | exact absurd (h3 ‹_›) ‹_› | exact absurd (h4 ‹_›) ‹_› |
      exact absurd ⟨‹_›, ‹_›⟩ h2 | abel
  have hsingle (x y : Fin d → ZMod L) (κ κ' : Fin d) (b : X) :
      (Pi.single (y, κ') b : (Fin d → ZMod L) × Fin d → X) (x, κ) =
        if x = y ∧ κ = κ' then b else 0 := by
    simp [Pi.single_apply]
  funext ⟨x, κ⟩
  simp only [torusLabel, lineFlux, Pi.add_apply, hsingle, Pi.zero_apply]
  by_cases h1 : κ = μ
  · subst h1
    simp only [hμν, ite_true, true_and, false_and, and_true, and_false, ite_false, add_zero]
    rw [← key hμν]
    split_ifs <;> rfl
  · by_cases h2 : κ = ν
    · subst h2
      simp only [h1, ite_true, true_and, false_and, and_true, and_false, ite_false, zero_add]
      rw [← key h1]
      split_ifs <;> rfl
    · simp [h1, h2]

/-- **The conjecture of Turco, Spagnoli and Roggero on non-Clifford stabilizers**: on the periodic
hypercubic lattice of even size in `d ≥ 2` dimensions, for `N = 2^η` with `η ≥ 3`, no set of
Clifford operators has the physical space, in the binary encoding, as its common fixed space.
Source: arXiv:2607.14861, conclusions. -/
theorem binaryPhysical_ne_clifford_fixed (hL : 2 ∣ L) (hd : 2 ≤ d) (hη : 3 ≤ η)
    {𝒞 : Set (Matrix ((Fin d → ZMod L) ⊕ ((Fin d → ZMod L) × Fin d) × Fin η → ZMod 2)
      ((Fin d → ZMod L) ⊕ ((Fin d → ZMod L) × Fin d) × Fin η → ZMod 2) ℂ)}
    (h𝒞 : ∀ U ∈ 𝒞, IsClifford U) :
    (binaryPhysical (hypercubicTorus L d) η {x | hypercubicParity hL x = 1} :
      Set (((Fin d → ZMod L) ⊕ ((Fin d → ZMod L) × Fin d) × Fin η → ZMod 2) → ℂ)) ≠
      {ψ | ∀ U ∈ 𝒞, U *ᵥ ψ = ψ} := by
  have hL1 : Fact (1 < L) := ⟨(Nat.le_of_dvd (NeZero.pos L) hL)⟩
  let μ : Fin d := ⟨0, by omega⟩
  let ν : Fin d := ⟨1, by omega⟩
  have hμν : μ ≠ ν := by simp [μ, ν]
  refine binaryPhysical_ne_clifford_fixed_of_label (v := 0) (w := Pi.single μ 1)
    (label := torusLabel μ ν) hη (by simp [eq_comm]) ?_ ?_ (fun a u ↦ ?_) h𝒞
  · simp only [mem_filter, mem_univ, true_and]
    simp [hypercubicParity]
  · simp only [mem_filter, mem_univ, true_and, hypercubicParity_single]
  · rw [torusLabel_elim hμν]
    simp only [Lattice.divergence_add, divergence_lineFlux, divergence_single', zero_add]
    have h0 : (0 : Fin d → ZMod L) ≠ Pi.single μ 1 := by simp [eq_comm]
    have hcomm : (Pi.single μ 1 + Pi.single ν 1 : Fin d → ZMod L) =
        Pi.single ν 1 + Pi.single μ 1 := add_comm _ _
    simp only [hcomm]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [h0, ite_true, ite_false]
      split_ifs <;> abel
    · simp only [hu0, ite_false]
      split_ifs <;> abel

end Torus

end LGT
