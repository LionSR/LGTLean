/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDCoulombCorrection
import LGTLean.Examples.CompactQEDPairing
import LGTLean.Examples.TorusPlaquetteComponents
import LGTLean.Gauge.Lattices.RectangularTorusCharge

/-!
# The cost of forcing pairs of levels on a torus

Consider compact QED with no electric cutoff on the `M` by `N` torus.
If the Laplacian of an integer potential is twice the prescribed charge
and its gradient has odd winding through a seam, all levels come in
pairs. The charge must cost at least `g² MN/8`. Moreover the excess
over the Coulomb energy lies between `g² MN/8 - MN/g²` and `g² MN/8`.

In particular, on an even by odd torus, charges of magnitude one,
alternating in sign by columns, enforce this pairing at every nonzero
coupling. These charges cost between `g² MN/8` and `g² MN/4`, with the
lower bound improved to `g² MN/4 - MN/g²` at strong coupling.

More generally any torus with at least one even period supports
such a sector with charges of magnitude at most two.

These results concern the static sectors of the Hamiltonian of
arXiv:1503.02312v2, line 726, with the Gauss law of lines 749–752.
They do not require a hypothesis on the neutral sector. They give a
sufficient condition for even multiplicities and a cost for that
mechanism. There is no assertion that all degeneracies arise this way.
-/

open Finset

noncomputable section

namespace LGT.CompactQED

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype P] {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ} {q φ : V → ℤ}

/-- At any half-integral Coulomb field the correction is the number
of odd drops times `g²/8`, up to `1/g²` per plaquette. -/
theorem correction_of_double (hg : g ≠ 0)
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v) :
    coulombCorrection Λ pl g q ∈ Set.Icc
      (max 0 (g ^ 2 / 8 * (Λ.parityCut φ).card - Fintype.card P / g ^ 2))
      (g ^ 2 / 8 * (Λ.parityCut φ).card) := by
  obtain ⟨z, hz, h⟩ := Λ.exists_nearest_of_double hd
  have he := coulombCorrection_half (pl := pl) hg h fun v ↦ by rw [hz, hd]
  rw [hz] at he
  exact ⟨max_le (coulombCorrection_nonneg hg ⟨z, hz⟩) he.1, he.2⟩

omit [Fintype V] in
/-- Among all charges in a half-integral class, the charge obtained by
reducing the potential modulo two minimizes the exact static potential
for every coupling. -/
theorem staticPotential_min_half [Finite V]
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v) (p : V → ℤ) :
    staticPotential Λ pl g (q - Λ.divergence (Λ.intGradient (fun v ↦ φ v / 2))) ≤
      staticPotential Λ pl g (q + Λ.divergence (Λ.intGradient p)) := by
  let := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := Λ.exists_flux_of_double hd
  have he (t : V → ℤ) : coulombCorrection Λ pl g (q + Λ.divergence (Λ.intGradient t)) =
      coulombCorrection Λ pl g q := by
    have hh : q + Λ.divergence (Λ.intGradient t) = Λ.divergence (u + Λ.intGradient t) :=
      funext fun v ↦ by rw [Pi.add_apply, Lattice.divergence_add, hu]
    rw [hh, ← funext hu, coulombCorrection_add_gradient]
  have hs : q - Λ.divergence (Λ.intGradient (fun v ↦ φ v / 2)) =
      q + Λ.divergence (Λ.intGradient (fun v ↦ -(φ v / 2))) := by
    have hn : Λ.intGradient (fun v ↦ -(φ v / 2)) =
        -Λ.intGradient (fun v ↦ φ v / 2) := by
      funext e
      simp only [Lattice.intGradient, Pi.neg_apply]
      ring
    funext v
    rw [Pi.add_apply, Pi.sub_apply, hn, Lattice.divergence_neg, sub_eq_add_neg]
  have ha := he (fun v ↦ -(φ v / 2))
  rw [← hs] at ha
  have hb := he p
  have hm := (Λ.half_representative hd).2.2 p
  rw [coulombCorrection, coulombCorrection] at ha hb
  linarith only [ha, hb, mul_le_mul_of_nonneg_left hm (sq_nonneg g)]

open AbelianDuality RectangularTorus

variable {M N : ℕ} [NeZero M] [NeZero N]
  {Q Φ : ZMod M × ZMod N → ℤ}

/-- A winding obstruction on a torus pairs every level. Enforcing
it costs an extensive amount even when the prescribed charges are
allowed to be arbitrarily large or uneven. -/
theorem paired_torus (hg : g ≠ 0)
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient Φ) v = 2 * Q v)
    (ho : ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient Φ) ≠ a + a) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    HasPairedSpectrum T P g Q ∧
      (M : ℝ) * N / 4 ≤ T.coulombCost Q ∧
      coulombCorrection T P g Q ∈
        Set.Icc (max 0 (g ^ 2 / 8 * (M * N) - (M * N) / g ^ 2)) (g ^ 2 / 8 * (M * N)) := by
  intro T P
  have he : (T.parityCut Φ).card = M * N :=
    card_parityCut Φ (fun v ↦ ⟨Q v, by rw [hd, two_mul]⟩) ho
  refine ⟨hasPairedSpectrum_of_no_fixed hg hd ?_, ?_, ?_⟩
  · intro l hl he
    obtain ⟨a, ha⟩ := (fixed_iff_even hd).mp ⟨l, hl, he⟩
    exact ho a ha
  · rw [T.coulombCost_half hd, ← Nat.cast_mul, ← he]
    exact div_le_div_of_nonneg_right (T.card_parityCut_le_sum_sq Φ) (by norm_num)
  · have h := correction_of_double (pl := P) hg hd
    rw [he, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul] at h
    exact h

/-- For a binary potential, the Coulomb part of the preceding bound
is exact. At every coupling the total static cost is then known to
within the smaller of `g² MN/8` and `MN/g²`. -/
theorem paired_torus_binary (hg : g ≠ 0)
    (hb : ∀ v, Φ v = 0 ∨ Φ v = 1)
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient Φ) v = 2 * Q v)
    (ho : ∀ a : ℤ × ℤ, windings ((rectangularTorus M N).intGradient Φ) ≠ a + a) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    HasPairedSpectrum T P g Q ∧
      staticPotential T P g Q ∈
        Set.Icc (max (g ^ 2 / 8 * (M * N)) (g ^ 2 / 4 * (M * N) - (M * N) / g ^ 2))
          (g ^ 2 / 4 * (M * N)) := by
  intro T P
  obtain ⟨hp, _, hl, hu⟩ := paired_torus hg hd ho
  have he : T.coulombCost Q = (M : ℝ) * N / 4 := by
    rw [T.coulombCost_half hd, T.sum_sq_eq_card_parityCut hb,
      card_parityCut Φ (fun v ↦ ⟨Q v, by rw [hd, two_mul]⟩) ho, Nat.cast_mul]
  change max (0 : ℝ) _ ≤ staticPotential T P g Q - g ^ 2 / 2 * T.coulombCost Q at hl
  change staticPotential T P g Q - g ^ 2 / 2 * T.coulombCost Q ≤ _ at hu
  rw [max_le_iff, he] at hl
  rw [he] at hu
  refine ⟨hp, max_le ?_ ?_, ?_⟩
  · linarith only [hl.1]
  · linarith only [hl.2]
  · linarith only [hu]

/-- Every even-by-odd torus has a sector of alternating unit charges
in which the whole spectrum is paired. -/
theorem alternating_columns (hg : g ≠ 0) (hM : 2 ∣ M) (hN : Odd N) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    let Q := fun v : ZMod M × ZMod N ↦ 2 * stripe hM v - 1
    (∀ v, |Q v| = 1) ∧ HasPairedSpectrum T P g Q ∧
      staticPotential T P g Q ∈
        Set.Icc (max (g ^ 2 / 8 * (M * N)) (g ^ 2 / 4 * (M * N) - (M * N) / g ^ 2))
          (g ^ 2 / 4 * (M * N)) := by
  intro T P Q
  refine ⟨fun v ↦ ?_, paired_torus_binary hg (stripe_binary hM) (stripe_divergence hM) ?_⟩
  · rcases stripe_binary hM v with h | h <;> norm_num [Q, h]
  · intro a ha
    rw [stripe_windings] at ha
    have hh : (N : ℤ) = a.1 + a.1 := congrArg Prod.fst ha
    obtain ⟨n, hn⟩ := hN
    omega

/-- In a class of order dividing two, reflection has no fixed
plaquette component precisely when its based harmonic potential
has nonzero seam flux. This holds for every representative of the
class. -/
theorem no_fixed_iff_seam
    (hd : ∀ v, (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient Φ) v = 2 * Q v)
    {f : Based M N} {p : ZMod M × ZMod N → ℤ}
    (hp : Q = charge f + (rectangularTorus M N).divergence
      ((rectangularTorus M N).intGradient p)) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    (∀ l, T.divergence l = Q →
      Lattice.plaquetteClass P (T.intGradient Φ - l) ≠ Lattice.plaquetteClass P l) ↔
      seam M N f.val.val ≠ 0 := by
  intro T P
  rw [seam_of_charge hd hp, seam_ne_zero_iff, ← not_exists, ← fixed_iff_even hd]
  simp only [T, P, not_exists, not_and, ne_eq]

/-- Count the classes that force pairing, and bound the potential
of their canonical charges. By `existsUnique_charge` each based
harmonic function indexes one class modulo integer Laplacians. -/
theorem paired_charge_classes (h : Even M ∨ Even N) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    Nat.card {f : Based M N // seam M N f.val.val ≠ 0} = 2 ^ (2 * M.gcd N - 2) ∧
    ∀ f : Based M N, seam M N f.val.val ≠ 0 →
      (∀ v, |charge f v| ≤ 2) ∧
      ∀ g : ℝ, g ≠ 0 → HasPairedSpectrum T P g (charge f) ∧
        staticPotential T P g (charge f) ∈
          Set.Icc (max (g ^ 2 / 8 * (M * N)) (g ^ 2 / 4 * (M * N) - (M * N) / g ^ 2))
            (g ^ 2 / 4 * (M * N)) := by
  intro T P
  refine ⟨card_seam_ne_zero h, fun f hf ↦ ⟨abs_charge_le f, fun g hg ↦ ?_⟩⟩
  apply paired_torus_binary hg (lift_binary f.val.val) (twice_charge f)
  rw [← seam_ne_zero_iff]
  simpa only [lift_cast] using hf

/-- On every torus with an even period, including every even square,
one can pair all levels by putting charges of magnitude at most two
on the sites. The same charge works at every coupling. -/
theorem exists_paired_torus (h : Even M ∨ Even N) :
    let T := rectangularTorus M N
    let P := torusPlaquettes M N
    ∃ Q : ZMod M × ZMod N → ℤ, (∀ v, |Q v| ≤ 2) ∧
      ∀ g : ℝ, g ≠ 0 → HasPairedSpectrum T P g Q ∧
        staticPotential T P g Q ∈
          Set.Icc (max (g ^ 2 / 8 * (M * N)) (g ^ 2 / 4 * (M * N) - (M * N) / g ^ 2))
            (g ^ 2 / 4 * (M * N)) := by
  obtain ⟨f, hf⟩ := (exists_seam_ne_zero_iff M N).mpr h
  exact ⟨charge f, (paired_charge_classes h).2 f hf⟩

end LGT.CompactQED
