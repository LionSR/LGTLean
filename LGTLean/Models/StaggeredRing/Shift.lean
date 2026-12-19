/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DiracSea
import LGTLean.Gauge.JordanWigner
import LGTLean.Models.PureGauge.Ring

/-!
# The shift symmetry of staggered fermions on a ring

Staggered fermions on a periodic chain of even length have a discrete chiral symmetry: the
translation by one site exchanges the even and the odd sites, so it maps the staggered mass
`m Σ_n (-1)^n ψ†_n ψ_n` to its negative and keeps the hopping and electric terms. At `m = 0` it
is a symmetry of the Kogut–Susskind Hamiltonian, the lattice remnant of the chiral symmetry of
the continuum; for `m ≠ 0` it maps the theory of mass `m` to that of mass `-m`.

## The boundary sign

The fermions of the library are global through Jordan–Wigner strings for the order
`0 < 1 < ⋯ < N` of the sites of the ring: `ψ_x = (Π_{l < x} τ_l) ψ^{loc}_x`. On a ring, a
translation `α` of the site algebras, `α(A_v) = A_{v+1}` for the operators of every site and
every link, moves the strings as well, and does not send `ψ_x` to `ψ_{x+1}`:

* in the bulk, `α(ψ_x) = τ_0 ψ_{x+1}` for `x < N` (`LGT.StaggeredRing.translation_jw_of_ne_last`);
* at the boundary, `α(ψ_N) = P' ψ_0` (`LGT.StaggeredRing.translation_jw_last`), with
  `P' = Π_{l ≠ 0} τ_l` the parity of all sites but `0`, which is `τ_0 P` for the total parity
  `P`.

The extra `τ_0` cancels in the bulk hopping terms, but the boundary hopping term
`ψ†_N U_N ψ_0` is carried to `ψ†_0 U_0 ψ_1` only up to the factor `-P`: the translation of the
sites maps the periodic fermionic Hamiltonian to the one with the boundary term multiplied by
the parity, periodic on the sector `P = -1` and antiperiodic on `P = 1`. This is the familiar
parity dependence of the boundary condition of a Jordan–Wigner chain.

The fermionic translation corrects for it by the twist
`Q = ½(1 + τ_0) + ½(1 - τ_0) P'`, an involution commuting with every link operator and with
every even matter operator, that is `(-1)^{n_0 N'}` for the fermion numbers `n_0` of the site
`0` and `N'` of the others. The shift `β = Q α(·) Q` (`LGT.StaggeredRing.fermionShift`) is an
algebra homomorphism with

* `β(ψ_x) = ψ_{x+1}` and `β(ψ†_x) = ψ†_{x+1}` for every site, `x = N` included
  (`LGT.StaggeredRing.fermionShift_jwAnnihilation`, `LGT.StaggeredRing.fermionShift_jwCreation`),
  the translation on the algebra of canonical anticommutation relations of `ℤ_{N+1}`;
* `β(A_e) = A_{e+1}` on the links and `β(B_v) = B_{v+1}` for even matter operators;
* `β(ψ†_x W(p) ψ_y) = ψ†_{x+1} W(p + 1) ψ_{y+1}` for every path, and in particular every
  hopping term, the boundary one included, goes to the next one.

For `N + 1` even, `β` maps the staggered mass with sign `(-1)^n` to its negative and keeps the
electric and hopping terms (`LGT.StaggeredRing.fermionShift_hamiltonian`).

The statements of this file take the translation `α` as an argument,
`LGT.StaggeredRing.IsTranslation`: an algebra homomorphism moving the operators of every site
and every link to the next, for a gauge system with the same matter multiplets and link variables
everywhere. The gauge transformations may differ from site to site, as they do for the staggered
background charges. For the tensor product realization, `α` is the conjugation by the cyclic
permutation of the tensor factors, `LGT.StaggeredRing.tensorTranslation`, which satisfies the
hypothesis (`LGT.StaggeredRing.isTranslation_tensorTranslation`). The scalars must have `2`
invertible, for the projections `½(1 ± τ_0)`, as `ℂ` does. See
`docs/paper-gaps/ks75_staggered_shift.tex`.

Sources: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 530–549 (on a staggered
lattice with periodic boundary conditions the translation by one site exchanges the fermionic
and antifermionic character of the sites; it is a symmetry only with periodic boundary
conditions) and `eq:Hferm`, lines 243–248 (the staggered mass `m Σ_n (-1)^n φ†_n φ_n`, the
Jordan–Wigner transformation `φ_n = Π_{k<n} (iσ^z_k) σ^-_n`, line 269); Zohar, Cirac and
Reznik, arXiv:1503.02312v2, lines 769–792 (staggered fermions, even vertices particles and odd
vertices holes). The statement that the translation is the remnant of chiral symmetry is from
Kogut and Susskind, Phys. Rev. D 11, 395 (1975), which is not among the local sources.

## Main definitions

* `LGT.StaggeredRing.shiftPath` — the translation of a path of the ring.
* `LGT.StaggeredRing.IsTranslation` — a translation of a gauge system on the ring.
* `LGT.StaggeredRing.twist` — the boundary twist `Q`.
* `LGT.StaggeredRing.fermionShift` — the fermionic translation `β = Q α(·) Q`.
* `LGT.StaggeredRing.staggering` — the sign `(-1)^n`.
* `LGT.StaggeredRing.hamiltonian` — the Kogut–Susskind Hamiltonian of staggered fermions on the
  ring, with forward and backward hopping terms `LGT.StaggeredRing.forwardHop`,
  `LGT.StaggeredRing.backwardHop`.

## Main results

* `LGT.StaggeredRing.translation_jw_of_ne_last`, `LGT.StaggeredRing.translation_jw_last` — the
  translation of the sites on the fermions, and the boundary sign.
* `LGT.StaggeredRing.fermionShift_jwAnnihilation`, `LGT.StaggeredRing.fermionShift_jwCreation` —
  **the fermionic translation** `ψ_x ↦ ψ_{x+1}` on the whole ring.
* `LGT.StaggeredRing.fermionShift_fermionHopping` — hopping terms are translated.
* `LGT.StaggeredRing.fermionShift_staggeredMass` — the staggered mass changes sign.
* `LGT.StaggeredRing.fermionShift_hamiltonian` — **the shift symmetry**: `H(m) ↦ H(-m)`;
  `LGT.StaggeredRing.fermionShift_hamiltonian_zero` — invariance at `m = 0`.
-/

open Matrix Finset

namespace LGT

namespace StaggeredRing

/-! ### The boundary twist in an algebra -/

section Twist

variable {𝕜 : Type*} [CommRing 𝕜] [Invertible (2 : 𝕜)] {R : Type*} [Ring R] [Algebra 𝕜 R]

variable (𝕜) in
/-- The projection `½(1 + T)` onto the eigenvalue `1` of an involution `T`. -/
def plusProj (T : R) : R :=
  (⅟2 : 𝕜) • (1 + T)

variable (𝕜) in
/-- The projection `½(1 - T)` onto the eigenvalue `-1` of an involution `T`. -/
def minusProj (T : R) : R :=
  (⅟2 : 𝕜) • (1 - T)

variable (𝕜) in
/-- The twist `½(1 + T) + ½(1 - T) P`: the identity where the involution `T` is `1` and `P`
where it is `-1`. -/
def boundaryTwist (T P : R) : R :=
  plusProj 𝕜 T + minusProj 𝕜 T * P

theorem half_smul_add_self (x : R) : (⅟2 : 𝕜) • (x + x) = x := by
  rw [← two_smul 𝕜 x, smul_smul, invOf_mul_self, one_smul]

variable {T P a : R}

theorem plusProj_add_minusProj : plusProj 𝕜 T + minusProj 𝕜 T = 1 := by
  rw [plusProj, minusProj, ← smul_add, show (1 + T) + (1 - T) = (1 : R) + 1 by abel,
    half_smul_add_self]

theorem plusProj_sub_minusProj : plusProj 𝕜 T - minusProj 𝕜 T = T := by
  rw [plusProj, minusProj, ← smul_sub, show (1 + T) - (1 - T) = T + T by abel,
    half_smul_add_self]

theorem commute_plusProj (h : Commute a T) : Commute a (plusProj 𝕜 T) :=
  ((Commute.one_right a).add_right h).smul_right _

theorem commute_minusProj (h : Commute a T) : Commute a (minusProj 𝕜 T) :=
  ((Commute.one_right a).sub_right h).smul_right _

theorem mul_plusProj_of_anticomm (h : a * T = -(T * a)) :
    a * plusProj 𝕜 T = minusProj 𝕜 T * a := by
  rw [plusProj, minusProj, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, h, sub_mul, one_mul,
    sub_eq_add_neg]

theorem mul_minusProj_of_anticomm (h : a * T = -(T * a)) :
    a * minusProj 𝕜 T = plusProj 𝕜 T * a := by
  rw [plusProj, minusProj, mul_smul_comm, smul_mul_assoc, mul_sub, mul_one, h, sub_neg_eq_add,
    add_mul, one_mul]

variable (hT : T * T = 1)
include hT

theorem mul_plusProj : T * plusProj 𝕜 T = plusProj 𝕜 T := by
  rw [plusProj, mul_smul_comm, mul_add, mul_one, hT, add_comm]

theorem mul_minusProj : T * minusProj 𝕜 T = -minusProj 𝕜 T := by
  rw [minusProj, mul_smul_comm, mul_sub, mul_one, hT, ← smul_neg, neg_sub]

theorem plusProj_mul_self : plusProj 𝕜 T * plusProj 𝕜 T = plusProj 𝕜 T := by
  calc plusProj 𝕜 T * plusProj 𝕜 T = (⅟2 : 𝕜) • ((1 + T) * plusProj 𝕜 T) :=
        smul_mul_assoc _ _ _
    _ = (⅟2 : 𝕜) • (plusProj 𝕜 T + T * plusProj 𝕜 T) := by rw [add_mul, one_mul]
    _ = plusProj 𝕜 T := by rw [mul_plusProj hT, half_smul_add_self]

theorem minusProj_mul_self : minusProj 𝕜 T * minusProj 𝕜 T = minusProj 𝕜 T := by
  calc minusProj 𝕜 T * minusProj 𝕜 T = (⅟2 : 𝕜) • ((1 - T) * minusProj 𝕜 T) :=
        smul_mul_assoc _ _ _
    _ = (⅟2 : 𝕜) • (minusProj 𝕜 T - T * minusProj 𝕜 T) := by rw [sub_mul, one_mul]
    _ = minusProj 𝕜 T := by rw [mul_minusProj hT, sub_neg_eq_add, half_smul_add_self]

theorem plusProj_mul_minusProj : plusProj 𝕜 T * minusProj 𝕜 T = 0 := by
  calc plusProj 𝕜 T * minusProj 𝕜 T = (⅟2 : 𝕜) • ((1 + T) * minusProj 𝕜 T) :=
        smul_mul_assoc _ _ _
    _ = (⅟2 : 𝕜) • (minusProj 𝕜 T + T * minusProj 𝕜 T) := by rw [add_mul, one_mul]
    _ = 0 := by rw [mul_minusProj hT, add_neg_cancel, smul_zero]

theorem minusProj_mul_plusProj : minusProj 𝕜 T * plusProj 𝕜 T = 0 := by
  calc minusProj 𝕜 T * plusProj 𝕜 T = (⅟2 : 𝕜) • ((1 - T) * plusProj 𝕜 T) :=
        smul_mul_assoc _ _ _
    _ = (⅟2 : 𝕜) • (plusProj 𝕜 T - T * plusProj 𝕜 T) := by rw [sub_mul, one_mul]
    _ = 0 := by rw [mul_plusProj hT, sub_self, smul_zero]

variable (hP : P * P = 1) (hTP : Commute T P)
include hP hTP

/-- The twist is an involution. -/
theorem boundaryTwist_mul_self : boundaryTwist 𝕜 T P * boundaryTwist 𝕜 T P = 1 := by
  have hpP : Commute (plusProj 𝕜 T) P := (commute_plusProj hTP.symm).symm
  have hmP : Commute (minusProj 𝕜 T) P := (commute_minusProj hTP.symm).symm
  set p := plusProj 𝕜 T
  set m := minusProj 𝕜 T
  calc boundaryTwist 𝕜 T P * boundaryTwist 𝕜 T P
      = p * p + p * m * P + m * (P * p) + m * (P * m) * P := by
        rw [boundaryTwist]; noncomm_ring
    _ = p + m := by
        rw [← hpP.eq, ← hmP.eq, plusProj_mul_self hT, plusProj_mul_minusProj hT, ← mul_assoc m p,
          minusProj_mul_plusProj hT, ← mul_assoc m m, minusProj_mul_self hT, mul_assoc m P,
          hP]
        noncomm_ring
    _ = 1 := plusProj_add_minusProj

/-- An operator commuting with `T` and anticommuting with `P` is multiplied by `T` under the
twist. -/
theorem boundaryTwist_conj_of_commute (ha : Commute a T) (haP : a * P = -(P * a)) :
    boundaryTwist 𝕜 T P * a * boundaryTwist 𝕜 T P = a * T := by
  have hpP : Commute (plusProj 𝕜 T) P := (commute_plusProj hTP.symm).symm
  have hmP : Commute (minusProj 𝕜 T) P := (commute_minusProj hTP.symm).symm
  have hap := commute_plusProj (𝕜 := 𝕜) ha
  have ham := commute_minusProj (𝕜 := 𝕜) ha
  have hPa : P * a = -(a * P) := by rw [haP, neg_neg]
  set p := plusProj 𝕜 T
  set m := minusProj 𝕜 T
  have h1 : boundaryTwist 𝕜 T P * a = a * (p - m * P) := by
    rw [boundaryTwist, add_mul, mul_assoc, hPa, ← hap.eq, mul_neg, ← mul_assoc m, ← ham.eq]
    noncomm_ring
  have h2 : (p - m * P) * boundaryTwist 𝕜 T P = p - m := by
    calc (p - m * P) * boundaryTwist 𝕜 T P
        = p * p + p * m * P - m * (P * p) - m * (P * m) * P := by
          rw [boundaryTwist]; noncomm_ring
      _ = p - m := by
          rw [← hpP.eq, ← hmP.eq, plusProj_mul_self hT, plusProj_mul_minusProj hT,
            ← mul_assoc m p, minusProj_mul_plusProj hT, ← mul_assoc m m, minusProj_mul_self hT,
            mul_assoc m P, hP]
          noncomm_ring
  rw [h1, mul_assoc, h2, plusProj_sub_minusProj]

omit hP in
/-- An operator anticommuting with `T` and commuting with `P` is multiplied by `P` under the
twist. -/
theorem boundaryTwist_conj_of_anticomm (ha : a * T = -(T * a)) (haP : Commute a P) :
    boundaryTwist 𝕜 T P * a * boundaryTwist 𝕜 T P = a * P := by
  have hpP : Commute (plusProj 𝕜 T) P := (commute_plusProj hTP.symm).symm
  have hmP : Commute (minusProj 𝕜 T) P := (commute_minusProj hTP.symm).symm
  have hap := mul_plusProj_of_anticomm (𝕜 := 𝕜) ha
  have ham := mul_minusProj_of_anticomm (𝕜 := 𝕜) ha
  set p := plusProj 𝕜 T
  set m := minusProj 𝕜 T
  have h1 : boundaryTwist 𝕜 T P * a = a * (m + p * P) := by
    rw [boundaryTwist, add_mul, mul_assoc, ← haP.eq, ← ham, ← mul_assoc m, ← hap]
    noncomm_ring
  have h2 : (m + p * P) * boundaryTwist 𝕜 T P = P := by
    calc (m + p * P) * boundaryTwist 𝕜 T P
        = m * p + m * m * P + p * (P * p) + p * (P * m) * P := by
          rw [boundaryTwist]; noncomm_ring
      _ = (p + m) * P := by
          rw [← hpP.eq, ← hmP.eq, minusProj_mul_plusProj hT, minusProj_mul_self hT,
            ← mul_assoc p p, plusProj_mul_self hT, ← mul_assoc p m, plusProj_mul_minusProj hT]
          noncomm_ring
      _ = P := by rw [plusProj_add_minusProj, one_mul]
  rw [h1, mul_assoc, h2]

omit hT hP hTP in
/-- The twist commutes with what commutes with `T` and with `P`. -/
theorem commute_boundaryTwist (haT : Commute a T) (haP : Commute a P) :
    Commute a (boundaryTwist 𝕜 T P) :=
  (commute_plusProj haT).add_right ((commute_minusProj haT).mul_right haP)

end Twist

/-! ### Translations of a gauge system on the ring -/

section Staggering

variable (N : ℕ)

/-- **The staggering** `(-1)^n` of the sites of the ring, `+1` on the even sites (particles) and
`-1` on the odd ones (holes): arXiv:1305.3765v2, `eq:Hferm`, lines 243–248. -/
def staggering (v : Fin (N + 1)) : ℤˣ :=
  (-1) ^ (v : ℕ)

variable {N} in
/-- On a ring of even length the translation by one site flips the staggering, also across the
boundary link `N → 0`, which joins two sites of different parity exactly when `N + 1` is
even. -/
theorem staggering_add_one (hN : Even (N + 1)) (v : Fin (N + 1)) :
    staggering N (v + 1) = -staggering N v := by
  by_cases hv : v = Fin.last N
  · subst hv
    have hodd : ¬Even N := fun h ↦ (Nat.not_even_iff_odd.mpr (h.add_one)) hN
    rw [Fin.last_add_one, staggering, staggering, Fin.val_zero, Fin.val_last, pow_zero,
      (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_neg]
  · rw [staggering, staggering, Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last v) hv),
      pow_succ, mul_neg_one]

variable {N} in
/-- Reindexing a sum over the sites of the ring by the translation `v ↦ v + 1`. -/
theorem sum_add_one {M : Type*} [AddCommMonoid M] (f : Fin (N + 1) → M) :
    ∑ v, f (v + 1) = ∑ v, f v :=
  Equiv.sum_comp (Equiv.addRight 1) f

end Staggering

section Translation

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B]
  [Algebra 𝕜 B] {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜] {N : ℕ}

/-- The translation of a path of the ring by one site: every link `e` becomes `e + 1`. -/
def shiftPath : ∀ {x y : Fin (N + 1)}, (Ring.ring N).Path x y →
    (Ring.ring N).Path (x + 1) (y + 1)
  | _, _, .nil v => .nil (v + 1)
  | _, _, .forward e p => .forward (e + 1) (shiftPath p)
  | _, _, .backward e p => .backward (e + 1) (shiftPath p)

theorem image_filter_lt_of_ne_last {x : Fin (N + 1)} (hx : x ≠ Fin.last N) :
    ({l | l < x} : Finset (Fin (N + 1))).image (· + 1) = ({l | l < x + 1} : Finset _).erase 0 := by
  have hx' : x < Fin.last N := lt_of_le_of_ne (Fin.le_last x) hx
  ext l
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < Fin.last N := lt_of_lt_of_le hk (Fin.le_last x)
    have hkx := Fin.lt_def.mp hk
    refine ⟨fun h ↦ ?_, ?_⟩
    · have := Fin.val_add_one_of_lt hk'
      rw [h, Fin.val_zero] at this
      omega
    · rw [Fin.lt_def, Fin.val_add_one_of_lt hk', Fin.val_add_one_of_lt hx']
      omega
  · rintro ⟨hl0, hl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hl0
    refine ⟨k.castSucc, ?_, Fin.coeSucc_eq_succ⟩
    rw [Fin.lt_def, Fin.val_add_one_of_lt hx', Fin.val_succ] at hl
    rw [Fin.lt_def, Fin.val_castSucc]
    omega

theorem image_filter_lt_last :
    ({l | l < Fin.last N} : Finset (Fin (N + 1))).image (· + 1) = univ.erase 0 := by
  ext l
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, and_true]
  constructor
  · rintro ⟨k, hk, rfl⟩ h
    have := Fin.val_add_one_of_lt hk
    rw [h, Fin.val_zero] at this
    omega
  · intro hl0
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hl0
    exact ⟨k.castSucc, Fin.castSucc_lt_last k, Fin.coeSucc_eq_succ⟩

theorem add_one_ne_zero_of_ne_last {x : Fin (N + 1)} (hx : x ≠ Fin.last N) : x + 1 ≠ 0 :=
  fun h ↦ by
    have := Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last x) hx)
    rw [h, Fin.val_zero] at this
    omega

variable (S : GaugeSystem (Ring.ring N) D (fun _ ↦ B) (fun _ ↦ A) 𝒜) (t : A)

/-- **A translation of a gauge system on the ring**: the algebra homomorphism `α` moves the
operators of every site and every link to the next, and the matter multiplets and the link
variables are the same at every site and on every link.

The gauge transformations of the matter and of the links need not be translation invariant: the
background charges of staggered fermions, `½(1 - (-1)^n)` in the Gauss law of arXiv:1305.3765v2,
`eq:Gaussferm`, lines 257–260, alternate between the sites, and the translation maps them to the
other alternation. -/
structure IsTranslation (α : 𝒜 →ₐ[𝕜] 𝒜) : Prop where
  matterEmb : ∀ v (a : A), α (S.matterEmb v a) = S.matterEmb (v + 1) a
  linkEmb : ∀ e (b : B), α (S.linkEmb e b) = S.linkEmb (e + 1) b
  ψ_succ : ∀ v, (S.matter (v + 1)).ψ = (S.matter v).ψ
  ψdag_succ : ∀ v, (S.matter (v + 1)).ψdag = (S.matter v).ψdag
  U_succ : ∀ e, (S.link (e + 1)).U = (S.link e).U
  Urev_succ : ∀ e, (S.link (e + 1)).Urev = (S.link e).Urev

/-- The parity `P' = Π_{l ≠ 0} τ_l` of all the sites but `0`. -/
def restParity : 𝒜 :=
  S.jwStringOn (fun _ ↦ t) (univ.erase 0)

/-- **The boundary twist** `Q = ½(1 + τ_0) + ½(1 - τ_0) P'`, which is `(-1)^{n_0 N'}` for the
fermion numbers `n_0` of the site `0` and `N'` of the other sites. -/
def twist [Invertible (2 : 𝕜)] : 𝒜 :=
  boundaryTwist 𝕜 (S.matterEmb 0 t) (restParity S t)

variable {S t}

theorem commute_jwStringOn_matterEmb_of_commute {c : A} (hc : Commute t c)
    (s : Finset (Fin (N + 1))) (v : Fin (N + 1)) :
    Commute (S.jwStringOn (fun _ ↦ t) s) (S.matterEmb v c) :=
  (Finset.noncommProd_commute _ _ _ _ fun l _ ↦ by
    by_cases h : l = v
    · subst h
      exact (hc.map (S.matterEmb l)).symm
    · exact S.matter_commute (Ne.symm h) _ _).symm

theorem commute_jwStringOn_jwStringOn (s s' : Finset (Fin (N + 1))) :
    Commute (S.jwStringOn (fun _ ↦ t) s) (S.jwStringOn (fun _ ↦ t) s') :=
  Finset.noncommProd_commute s' (fun l ↦ S.matterEmb l t)
    (fun _ _ _ _ h ↦ S.matter_commute h _ _) _ fun l _ ↦
      commute_jwStringOn_matterEmb_of_commute (Commute.refl t) s l

theorem commute_jwStringOn_linkEmb (s : Finset (Fin (N + 1))) (e : Fin (N + 1)) (b : B) :
    Commute (S.jwStringOn (fun _ ↦ t) s) (S.linkEmb e b) :=
  (Finset.noncommProd_commute _ _ _ _ fun l _ ↦ S.link_matter_commute e l b t).symm

/-- A string through the site `y` anticommutes with an odd operator of `y`. -/
theorem jwStringOn_mul_matterEmb_of_mem {c : A}
    (hc : t * c = -(c * t)) {s : Finset (Fin (N + 1))} {y : Fin (N + 1)} (hy : y ∈ s) :
    S.jwStringOn (fun _ ↦ t) s * S.matterEmb y c =
      -(S.matterEmb y c * S.jwStringOn (fun _ ↦ t) s) := by
  have hs : s = {y} ∪ s.erase y := by rw [← insert_eq, insert_erase hy]
  have hR := S.commute_jwStringOn_matterEmb (fun _ ↦ t) (notMem_erase y s) c
  have hTc : S.matterEmb y t * S.matterEmb y c = -(S.matterEmb y c * S.matterEmb y t) := by
    rw [← map_mul, hc, map_neg, map_mul]
  rw [hs, S.jwStringOn_union _ (disjoint_singleton_left.mpr (notMem_erase y s)),
    GaugeSystem.jwStringOn_singleton]
  calc S.matterEmb y t * S.jwStringOn (fun _ ↦ t) (s.erase y) * S.matterEmb y c
      = S.matterEmb y t * S.matterEmb y c * S.jwStringOn (fun _ ↦ t) (s.erase y) := by
        rw [mul_assoc, hR.eq, ← mul_assoc]
    _ = _ := by rw [hTc]; noncomm_ring

theorem jwString_zero : S.jwString (fun _ ↦ t) 0 = 1 := by
  have h : ({l | l < 0} : Finset (Fin (N + 1))) = ∅ := by
    ext l
    simp
  rw [GaugeSystem.jwString, h, GaugeSystem.jwStringOn_empty]

/-- The string of a site `y ≠ 0` passes through the site `0`. -/
theorem jwString_of_ne_zero {y : Fin (N + 1)} (hy : y ≠ 0) :
    S.jwString (fun _ ↦ t) y =
      S.matterEmb 0 t * S.jwStringOn (fun _ ↦ t) (({l | l < y} : Finset _).erase 0) := by
  have h0 : (0 : Fin (N + 1)) ∈ ({l | l < y} : Finset _) := by
    simpa [Fin.pos_iff_ne_zero] using hy
  have hs : ({l | l < y} : Finset (Fin (N + 1))) = {0} ∪ ({l | l < y} : Finset _).erase 0 := by
    rw [← insert_eq, insert_erase h0]
  rw [GaugeSystem.jwString, hs, S.jwStringOn_union _ (disjoint_singleton_left.mpr
    (notMem_erase 0 _)), GaugeSystem.jwStringOn_singleton, ← hs]

variable {α : 𝒜 →ₐ[𝕜] 𝒜} (hα : IsTranslation S α)
include hα

/-- The translation of a string. -/
theorem translation_jwStringOn (s : Finset (Fin (N + 1))) :
    α (S.jwStringOn (fun _ ↦ t) s) = S.jwStringOn (fun _ ↦ t) (s.image (· + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GaugeSystem.jwStringOn_empty]
  | insert a s ha ih =>
    have ha' : a + 1 ∉ s.image (· + 1) := by
      simpa only [mem_image, add_left_inj, exists_eq_right] using ha
    rw [insert_eq, S.jwStringOn_union _ (disjoint_singleton_left.mpr ha), map_mul, ih,
      GaugeSystem.jwStringOn_singleton, hα.matterEmb, image_union, image_singleton,
      S.jwStringOn_union _ (disjoint_singleton_left.mpr ha'), GaugeSystem.jwStringOn_singleton]

/-- **The translation of the sites in the bulk**: for `x ≠ N`, `α` maps the dressed operator
`(Π_{l<x} τ_l) c_x` to `τ_0 (Π_{l<x+1} τ_l) c_{x+1}`: the string of `x + 1` starts at `0`, that
of the image at `1`. -/
theorem translation_jw_of_ne_last (ht : ∀ v, (S.matter v).IsJWString t) (c : A)
    {x : Fin (N + 1)} (hx : x ≠ Fin.last N) :
    α (S.jwString (fun _ ↦ t) x * S.matterEmb x c) =
      S.matterEmb 0 t * (S.jwString (fun _ ↦ t) (x + 1) * S.matterEmb (x + 1) c) := by
  have hx1 : x + 1 ≠ 0 := fun h ↦ by
    have := Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last x) hx)
    rw [h, Fin.val_zero] at this
    omega
  have hT : S.matterEmb 0 t * S.matterEmb 0 t = 1 := by
    rw [← map_mul, (ht 0).mul_self, map_one]
  rw [map_mul, GaugeSystem.jwString, translation_jwStringOn hα, image_filter_lt_of_ne_last hx,
    hα.matterEmb, jwString_of_ne_zero hx1, ← mul_assoc, ← mul_assoc, hT, one_mul]

/-- **The boundary sign of the translation**: `α` maps `(Π_{l<N} τ_l) c_N` to `P' c_0`, with
`P' = Π_{l ≠ 0} τ_l` the parity of all sites but `0`. -/
theorem translation_jw_last (c : A) :
    α (S.jwString (fun _ ↦ t) (Fin.last N) * S.matterEmb (Fin.last N) c) =
      restParity S t * (S.jwString (fun _ ↦ t) 0 * S.matterEmb 0 c) := by
  rw [map_mul, GaugeSystem.jwString, translation_jwStringOn hα, image_filter_lt_last,
    hα.matterEmb, Fin.last_add_one, jwString_zero, one_mul, restParity]

section Shift

variable (ht : ∀ v, (S.matter v).IsJWString t)

omit hα

include ht in
theorem matterEmb_zero_mul_self : S.matterEmb 0 t * S.matterEmb 0 t = 1 := by
  rw [← map_mul, (ht 0).mul_self, map_one]

include ht in
theorem restParity_mul_self : restParity S t * restParity S t = 1 :=
  S.jwStringOn_mul_self _ (fun v ↦ (ht v).mul_self) _

theorem commute_matterEmb_zero_restParity : Commute (S.matterEmb 0 t) (restParity S t) :=
  (S.commute_jwStringOn_matterEmb (fun _ ↦ t) (notMem_erase 0 univ) t).symm

variable [Invertible (2 : 𝕜)]

include ht in
/-- The twist is an involution. -/
theorem twist_mul_self : twist S t * twist S t = 1 :=
  boundaryTwist_mul_self (matterEmb_zero_mul_self ht) (restParity_mul_self ht)
    commute_matterEmb_zero_restParity

/-- The twist as a unit. -/
def twistUnit : 𝒜ˣ :=
  ⟨twist S t, twist S t, twist_mul_self ht, twist_mul_self ht⟩

/-- **The fermionic translation** `β(a) = Q α(a) Q`: the translation `α` of the sites corrected
by the boundary twist. -/
def fermionShift (α : 𝒜 →ₐ[𝕜] 𝒜) : 𝒜 →ₐ[𝕜] 𝒜 :=
  (conjAlgEquiv 𝕜 (twistUnit ht) : 𝒜 ≃ₐ[𝕜] 𝒜).toAlgHom.comp α

theorem fermionShift_apply (α : 𝒜 →ₐ[𝕜] 𝒜) (a : 𝒜) :
    fermionShift ht α a = twist S t * α a * twist S t :=
  rfl

theorem commute_twist_matterEmb {c : A} (hc : Commute t c) (v : Fin (N + 1)) :
    Commute (S.matterEmb v c) (twist S t) := by
  refine commute_boundaryTwist ?_ (commute_jwStringOn_matterEmb_of_commute hc _ v).symm
  by_cases hv : v = 0
  · subst hv
    exact (hc.map (S.matterEmb 0)).symm
  · exact S.matter_commute hv _ _

theorem commute_twist_jwStringOn (s : Finset (Fin (N + 1))) :
    Commute (S.jwStringOn (fun _ ↦ t) s) (twist S t) :=
  commute_boundaryTwist (commute_jwStringOn_matterEmb_of_commute (Commute.refl t) s 0)
    (commute_jwStringOn_jwStringOn s _)

theorem commute_twist_linkEmb (e : Fin (N + 1)) (b : B) :
    Commute (S.linkEmb e b) (twist S t) :=
  commute_boundaryTwist (S.link_matter_commute e 0 b t) (commute_jwStringOn_linkEmb _ e b).symm

include hα

/-- The fermionic translation moves the link operators. -/
theorem fermionShift_linkEmb (e : Fin (N + 1)) (b : B) :
    fermionShift ht α (S.linkEmb e b) = S.linkEmb (e + 1) b := by
  rw [fermionShift_apply, hα.linkEmb, ← (commute_twist_linkEmb (e + 1) b).eq, mul_assoc,
    twist_mul_self ht, mul_one]

/-- The fermionic translation moves the even matter operators, those commuting with `τ`, such as
the number operators. -/
theorem fermionShift_matterEmb {c : A} (hc : Commute t c) (v : Fin (N + 1)) :
    fermionShift ht α (S.matterEmb v c) = S.matterEmb (v + 1) c := by
  rw [fermionShift_apply, hα.matterEmb, ← (commute_twist_matterEmb hc (v + 1)).eq, mul_assoc,
    twist_mul_self ht, mul_one]

/-- **The fermionic translation of a dressed odd operator**: `β` maps `(Π_{l<x} τ_l) c_x` to
`(Π_{l<x+1} τ_l) c_{x+1}` for every site `x`, the last one included. -/
theorem fermionShift_jw {c : A} (hc : t * c = -(c * t)) (x : Fin (N + 1)) :
    fermionShift ht α (S.jwString (fun _ ↦ t) x * S.matterEmb x c) =
      S.jwString (fun _ ↦ t) (x + 1) * S.matterEmb (x + 1) c := by
  have hT := matterEmb_zero_mul_self ht
  have hTP := commute_matterEmb_zero_restParity (S := S) (t := t)
  by_cases hx : x = Fin.last N
  · subst hx
    rw [fermionShift_apply, translation_jw_last hα, Fin.last_add_one, jwString_zero, one_mul]
    have hPQ : Commute (restParity S t) (twist S t) := commute_twist_jwStringOn _
    have hcP : Commute (S.matterEmb 0 c) (restParity S t) :=
      (S.commute_jwStringOn_matterEmb (fun _ ↦ t) (notMem_erase 0 univ) c).symm
    have hcT : S.matterEmb 0 c * S.matterEmb 0 t = -(S.matterEmb 0 t * S.matterEmb 0 c) := by
      rw [← map_mul, ← map_mul, ← map_neg, hc, neg_neg]
    have hconj := boundaryTwist_conj_of_anticomm (𝕜 := 𝕜) hT hTP hcT hcP
    calc twist S t * (restParity S t * S.matterEmb 0 c) * twist S t
        = restParity S t * (twist S t * S.matterEmb 0 c * twist S t) := by
          rw [← mul_assoc, ← hPQ.eq, mul_assoc (restParity S t), mul_assoc (restParity S t)]
      _ = S.matterEmb 0 c := by
          rw [twist, hconj, hcP.eq, ← mul_assoc, restParity_mul_self ht, one_mul]
  · have hx1 := add_one_ne_zero_of_ne_last hx
    rw [fermionShift_apply, translation_jw_of_ne_last hα ht c hx]
    set J := S.jwString (fun _ ↦ t) (x + 1)
    set c' := S.matterEmb (x + 1) c
    set T := S.matterEmb 0 t
    have hQT : Commute T (twist S t) := commute_twist_matterEmb (Commute.refl t) 0
    have hQJ : Commute J (twist S t) := commute_twist_jwStringOn _
    have hTJ : Commute T J :=
      (commute_jwStringOn_matterEmb_of_commute (Commute.refl t) _ 0).symm
    have hTc : Commute T c' := S.matter_commute (Ne.symm hx1) _ _
    have hcP : c' * restParity S t = -(restParity S t * c') := by
      rw [restParity, jwStringOn_mul_matterEmb_of_mem hc (mem_erase.mpr ⟨hx1, mem_univ _⟩),
        neg_neg]
    have hconj : twist S t * c' * twist S t = c' * T :=
      boundaryTwist_conj_of_commute (𝕜 := 𝕜) hT (restParity_mul_self ht) hTP hTc.symm hcP
    calc twist S t * (T * (J * c')) * twist S t = T * J * (twist S t * c' * twist S t) := by
          rw [← mul_assoc (twist S t) T, ← hQT.eq, mul_assoc T (twist S t),
            ← mul_assoc (twist S t) J, ← hQJ.eq]
          simp only [mul_assoc]
      _ = J * c' := by
          rw [hconj, ← mul_assoc, mul_assoc T J c', (hTJ.mul_right hTc).eq,
            mul_assoc (J * c') T T, hT, mul_one]

/-- **The fermionic translation of the annihilation operators**: `β(ψ_{x,a}) = ψ_{x+1,a}` for
every site, `x = N` included: the translation of the algebra of canonical anticommutation
relations of `ℤ_{N+1}`. -/
theorem fermionShift_jwAnnihilation (x : Fin (N + 1)) (a : n) :
    fermionShift ht α (S.jwAnnihilation (fun _ ↦ t) x a) =
      S.jwAnnihilation (fun _ ↦ t) (x + 1) a := by
  have h := fermionShift_jw hα ht ((ht x).anticomm_ψ a) x
  simp only [GaugeSystem.jwAnnihilation, GaugeSystem.annihilation, Function.comp_apply,
    hα.ψ_succ]
  exact h

/-- **The fermionic translation of the creation operators**: `β(ψ†_{x,a}) = ψ†_{x+1,a}`. -/
theorem fermionShift_jwCreation (x : Fin (N + 1)) (a : n) :
    fermionShift ht α (S.jwCreation (fun _ ↦ t) x a) = S.jwCreation (fun _ ↦ t) (x + 1) a := by
  have h := fermionShift_jw hα ht ((ht x).anticomm_ψdag a) x
  simp only [GaugeSystem.jwCreation, GaugeSystem.creation, Function.comp_apply, hα.ψdag_succ]
  exact h

theorem mapMatrix_fermionShift_U (e : Fin (N + 1)) :
    (fermionShift ht α).mapMatrix (S.U e) = S.U (e + 1) := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, GaugeSystem.U, fermionShift_linkEmb hα ht,
    hα.U_succ]

theorem mapMatrix_fermionShift_Urev (e : Fin (N + 1)) :
    (fermionShift ht α).mapMatrix (S.Urev e) = S.Urev (e + 1) := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, GaugeSystem.Urev,
    fermionShift_linkEmb hα ht, hα.Urev_succ]

/-- **The fermionic translation of a Wilson line** is the Wilson line of the translated path. -/
theorem mapMatrix_fermionShift_wilsonLine : ∀ {x y : Fin (N + 1)} (p : (Ring.ring N).Path x y),
    (fermionShift ht α).mapMatrix (S.wilsonLine p) = S.wilsonLine (shiftPath p)
  | _, _, .nil v => by simp [shiftPath]
  | _, _, .forward e p => by
    rw [GaugeSystem.wilsonLine_forward, map_mul, mapMatrix_fermionShift_U hα ht,
      mapMatrix_fermionShift_wilsonLine p]
    rfl
  | _, _, .backward e p => by
    rw [GaugeSystem.wilsonLine_backward, map_mul, mapMatrix_fermionShift_Urev hα ht,
      mapMatrix_fermionShift_wilsonLine p]
    rfl

/-- **The fermionic translation of a hopping term**: `β(ψ†_x W(p) ψ_y) = ψ†_{x+1} W(p + 1)
ψ_{y+1}` for every path, in particular for the hopping term across the boundary link `N`. -/
theorem fermionShift_fermionHopping {x y : Fin (N + 1)} (p : (Ring.ring N).Path x y) :
    fermionShift ht α (S.fermionHopping (fun _ ↦ t) p) =
      S.fermionHopping (fun _ ↦ t) (shiftPath p) := by
  have h : ∀ (u v : n → 𝒜) (W : Matrix n n 𝒜), fermionShift ht α (u ⬝ᵥ (W *ᵥ v)) =
      (fermionShift ht α ∘ u) ⬝ᵥ ((fermionShift ht α).mapMatrix W *ᵥ (fermionShift ht α ∘ v)) :=
    fun u v W ↦ by
      simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Function.comp_apply,
        AlgHom.mapMatrix_apply, Matrix.map_apply]
  have hc : fermionShift ht α ∘ S.jwCreation (fun _ ↦ t) x = S.jwCreation (fun _ ↦ t) (x + 1) :=
    funext fun a ↦ fermionShift_jwCreation hα ht x a
  have ha : fermionShift ht α ∘ S.jwAnnihilation (fun _ ↦ t) y =
      S.jwAnnihilation (fun _ ↦ t) (y + 1) :=
    funext fun a ↦ fermionShift_jwAnnihilation hα ht y a
  rw [GaugeSystem.fermionHopping, h, hc, ha, mapMatrix_fermionShift_wilsonLine hα ht]
  rfl

end Shift

/-! ### The staggered Hamiltonian on the ring -/

omit hα

variable (S t) in
/-- The forward hopping term `ψ†_e U_e ψ_{e+1}` across the link `e` of the ring. -/
def forwardHop (e : Fin (N + 1)) : 𝒜 :=
  S.fermionHopping (fun _ ↦ t) (.forward e (.nil ((Ring.ring N).dst e)))

variable (S t) in
/-- The backward hopping term `ψ†_{e+1} U^{rev}_e ψ_e` across the link `e` of the ring, the
adjoint of the forward one when `U^{rev}_e = U_e†`. -/
def backwardHop (e : Fin (N + 1)) : 𝒜 :=
  S.fermionHopping (fun _ ↦ t) (.backward e (.nil ((Ring.ring N).src e)))

variable (S t) in
/-- **The Kogut–Susskind Hamiltonian of staggered fermions on the ring**:
`H(m) = Σ_e E_e + m Σ_v (-1)^v N_v + ε Σ_e ψ†_e U_e ψ_{e+1} + ε' Σ_e ψ†_{e+1} U^{rev}_e ψ_e`,
with the electric term `E` of a link (the factor `g²/2` included) and the number operator `N` of a
site given: arXiv:1305.3765v2, `eq:Hferm`, lines 243–248, on a periodic chain, where the forward
and backward amplitudes are `ε = -i/(2a)` and `ε' = i/(2a)`. -/
def hamiltonian (E : B) (Nloc : A) (ε ε' m : 𝕜) : 𝒜 :=
  ∑ e, S.linkEmb e E + S.staggeredMass (staggering N) (fun _ ↦ Nloc) m +
    (ε • ∑ e, forwardHop S t e + ε' • ∑ e, backwardHop S t e)

section Shift

variable [Invertible (2 : 𝕜)] (ht : ∀ v, (S.matter v).IsJWString t)
include hα

/-- The fermionic translation moves the forward hopping term to the next link, the boundary one
`ψ†_N U_N ψ_0` included. -/
theorem fermionShift_forwardHop (e : Fin (N + 1)) :
    fermionShift ht α (forwardHop S t e) = forwardHop S t (e + 1) :=
  fermionShift_fermionHopping hα ht _

/-- The fermionic translation moves the backward hopping term to the next link. -/
theorem fermionShift_backwardHop (e : Fin (N + 1)) :
    fermionShift ht α (backwardHop S t e) = backwardHop S t (e + 1) :=
  fermionShift_fermionHopping hα ht _

/-- **The staggered mass changes sign** under the fermionic translation of a ring of even length,
for a number operator `N` commuting with the local parity `τ`. -/
theorem fermionShift_staggeredMass {Nloc : A} (hNloc : Commute t Nloc) (hN : Even (N + 1))
    (m : 𝕜) :
    fermionShift ht α (S.staggeredMass (staggering N) (fun _ ↦ Nloc) m) =
      S.staggeredMass (staggering N) (fun _ ↦ Nloc) (-m) := by
  simp only [GaugeSystem.staggeredMass, map_sum, map_smul, fermionShift_matterEmb hα ht hNloc]
  conv_rhs => rw [← sum_add_one]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [staggering_add_one hN, Units.val_neg, Int.cast_neg, neg_mul_neg]

/-- **The shift symmetry**: on a ring of even length the fermionic translation maps the
Kogut–Susskind Hamiltonian of mass `m` to that of mass `-m`, keeping the electric and the
hopping terms. -/
theorem fermionShift_hamiltonian {Nloc : A} (hNloc : Commute t Nloc) (hN : Even (N + 1))
    (E : B) (ε ε' m : 𝕜) :
    fermionShift ht α (hamiltonian S t E Nloc ε ε' m) = hamiltonian S t E Nloc ε ε' (-m) := by
  simp only [hamiltonian, map_add, map_sum, map_smul, fermionShift_linkEmb hα ht,
    fermionShift_staggeredMass hα ht hNloc hN, fermionShift_forwardHop hα ht,
    fermionShift_backwardHop hα ht]
  rw [sum_add_one fun e ↦ S.linkEmb e E, sum_add_one fun e ↦ forwardHop S t e,
    sum_add_one fun e ↦ backwardHop S t e]

/-- **The shift symmetry of massless staggered fermions**: at `m = 0` the fermionic translation
of a ring of even length leaves the Kogut–Susskind Hamiltonian invariant. -/
theorem fermionShift_hamiltonian_zero {Nloc : A} (hNloc : Commute t Nloc) (hN : Even (N + 1))
    (E : B) (ε ε' : 𝕜) :
    fermionShift ht α (hamiltonian S t E Nloc ε ε' 0) = hamiltonian S t E Nloc ε ε' 0 := by
  rw [fermionShift_hamiltonian hα ht hNloc hN, neg_zero]

end Shift

end Translation

end StaggeredRing

end LGT
