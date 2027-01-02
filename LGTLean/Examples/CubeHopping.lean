/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonFlatBand
import LGTLean.Examples.QuarkFrameSequence
import LGTLean.Examples.TorusTranslation

/-!
# The hops in a cube near the origin

A torus that contains a cube has, with the amplitudes of the hops of the cube, near the origin the
amplitudes and the common vertices of two links of `ℤ^d`.

* `LGT.YangMills.hopAmplitude_castLink`, `LGT.YangMills.commonEnds_castLink`: the amplitudes and the
  numbers of the common vertices.
* `LGT.YangMills.norm_cubeHops_eq`: the links with a common vertex are in the cube.
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites IsQuarkSector

variable {d k L : ℕ}

/-- The ends of a link of a cube in the two sublattices, on the torus or on `ℤ^d`. -/
theorem ends_centredLink (hL : 2 ∣ L) (c : ZMod 2) (h : CubeFits k L)
    (e : HypercubicOpenLink (2 * k + 1) d) :
    fullEnd (hypercubicTorus L d) (staggering hL c) (centredLink h e) = centredVertex h
      (fullEnd (hypercubicOpen (2 * k + 1) d)
        (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)) e) ∧
    freeEnd (hypercubicTorus L d) (staggering hL c) (centredLink h e) = centredVertex h
      (freeEnd (hypercubicOpen (2 * k + 1) d)
        (fun x ↦ staggering (dvd_zero 2) c (centredVertex cubeFits_zero x)) e) := by
  have h1 := (isSublattice_cube (d := d) h).src e
  have h2 := (isSublattice_cube (d := d) h).dst e
  constructor
  · rw [fullEnd, fullEnd, h1, h2, staggering_centredVertex hL c h]
    split_ifs <;> rfl
  · rw [freeEnd, freeEnd, h1, h2, staggering_centredVertex hL c h]
    split_ifs <;> rfl

theorem commonEnds_centredLink (hL : 2 ∣ L) (c : ZMod 2) (h : CubeFits k L)
    (e e' : HypercubicOpenLink (2 * k + 1) d) :
    commonEnds (hypercubicTorus L d) (staggering hL c) (centredLink h e) (centredLink h e') =
      commonEnds (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) (centredLink cubeFits_zero e)
        (centredLink cubeFits_zero e') := by
  rw [commonEnds, commonEnds, (ends_centredLink hL c h e).1, (ends_centredLink hL c h e').1,
    (ends_centredLink hL c h e).2, (ends_centredLink hL c h e').2,
    (ends_centredLink (dvd_zero 2) c cubeFits_zero e).1,
    (ends_centredLink (dvd_zero 2) c cubeFits_zero e').1,
    (ends_centredLink (dvd_zero 2) c cubeFits_zero e).2,
    (ends_centredLink (dvd_zero 2) c cubeFits_zero e').2]
  simp only [(centredVertex h).injective.eq_iff, (centredVertex cubeFits_zero).injective.eq_iff]

/-- **The common vertices of two links near the origin.** -/
theorem commonEnds_castLink (hL : 2 ∣ L) (c : ZMod 2) (h : CubeFits k L)
    {l l' : (Fin d → ZMod 0) × Fin d} (hl : cubeNorm l.1 + 1 ≤ k) (hl' : cubeNorm l'.1 + 1 ≤ k) :
    commonEnds (hypercubicTorus L d) (staggering hL c) (castLink L l) (castLink L l') =
      commonEnds (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) l l' := by
  obtain ⟨e, rfl⟩ := exists_openLink hl
  obtain ⟨e', rfl⟩ := exists_openLink hl'
  rw [castLink_centredLink h, castLink_centredLink h, commonEnds_centredLink]

/-- The amplitudes of the hops in the cube. -/
theorem cubeHops_centredLink (t : (Fin d → ZMod 0) × Fin d → ℂ)
    (e : HypercubicOpenLink (2 * k + 1) d) :
    cubeHops k t (centredLink (cubeFits_two_mul_add k) e) = t (centredLink cubeFits_zero e) := by
  have hmem : (.inr (centredLink (cubeFits_two_mul_add k) e) : TorusTerm (2 * k + 4) d) ∈
      Finset.univ.map (cubeTerm (cubeFits_two_mul_add k)) :=
    Finset.mem_map.2 ⟨.inr e, Finset.mem_univ _, rfl⟩
  rw [cubeHops, ite_eq_left hmem]
  exact congrArg t (cubeLiftLink_centredLink _ e)

/-- **The amplitude of a hop near the origin.** -/
theorem hopAmplitude_castLink (c : ZMod 2) (t : (Fin d → ZMod 0) × Fin d → ℂ)
    {l : (Fin d → ZMod 0) × Fin d} (hl : cubeNorm l.1 + 1 ≤ k) :
    hopAmplitude (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c)
      (cubeHops k t) (castLink (2 * k + 4) l) =
        hopAmplitude (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) t l := by
  obtain ⟨e, rfl⟩ := exists_openLink hl
  have h := cubeFits_two_mul_add k
  rw [castLink_centredLink h, hopAmplitude, hopAmplitude, cubeHops_centredLink,
    (isSublattice_cube (d := d) h).src e, (isSublattice_cube (d := d) cubeFits_zero).src e,
    staggering_centredVertex _ c h]

/-- **The links with a common vertex with a link near the origin are in the cube.** -/
theorem norm_cubeHops_eq (c : ZMod 2) {t : (Fin d → ZMod 0) × Fin d → ℂ} {θ : ℝ}
    (ht : ∀ l, ‖t l‖ = θ) {l : (Fin d → ZMod 0) × Fin d} (hl : cubeNorm l.1 + 3 ≤ k)
    {g : (Fin d → ZMod (2 * k + 4)) × Fin d}
    (hg : commonEnds (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c)
      (castLink (2 * k + 4) l) g ≠ 0) : ‖cubeHops k t g‖ = θ := by
  have h := cubeFits_two_mul_add k
  have h1 : ∀ μ : Fin d, cubeNorm (Pi.single μ 1 : Fin d → ZMod (2 * k + 4)) ≤ 1 := fun μ ↦
    cubeNorm_le_iff.2 fun i ↦ by
      by_cases hi : i = μ
      · subst hi
        rw [Pi.single_eq_same]
        exact natAbs_valMinAbs_one_le
      · rw [Pi.single_eq_of_ne hi, ZMod.valMinAbs_zero]
        exact Nat.zero_le _
  set l' := castLink (2 * k + 4) l
  have h2 : cubeNorm l'.1 = cubeNorm l.1 := cubeNorm_castLink h (by omega)
  have hvert : ∀ v : Fin d → ZMod (2 * k + 4), v = l'.1 ∨ v = l'.1 + Pi.single l'.2 1 →
      cubeNorm v ≤ cubeNorm l.1 + 1 := by
    rintro v (rfl | rfl)
    · omega
    · exact (cubeNorm_add_le _ _).trans (by have := h1 l'.2; omega)
  have hbase : ∀ v : Fin d → ZMod (2 * k + 4), (v = l'.1 ∨ v = l'.1 + Pi.single l'.2 1) →
      (v = g.1 ∨ v = g.1 + Pi.single g.2 1) → cubeNorm g.1 ≤ cubeNorm l.1 + 2 := fun v hv hv' ↦ by
    have h3 := hvert v hv
    rcases hv' with rfl | rfl
    · omega
    · have h4 := cubeNorm_add_le (g.1 + Pi.single g.2 1) (-Pi.single g.2 1)
      rw [add_neg_cancel_right, cubeNorm_neg] at h4
      have := h1 g.2
      omega
  have hends : ∀ (e : (Fin d → ZMod (2 * k + 4)) × Fin d) (s : (Fin d → ZMod (2 * k + 4)) → Bool),
      (fullEnd (hypercubicTorus (2 * k + 4) d) s e = e.1 ∨
        fullEnd (hypercubicTorus (2 * k + 4) d) s e = e.1 + Pi.single e.2 1) ∧
      (freeEnd (hypercubicTorus (2 * k + 4) d) s e = e.1 ∨
        freeEnd (hypercubicTorus (2 * k + 4) d) s e = e.1 + Pi.single e.2 1) := fun e s ↦ by
    rw [fullEnd, freeEnd]
    split_ifs
    · exact ⟨.inl rfl, .inr rfl⟩
    · exact ⟨.inr rfl, .inl rfl⟩
  have hnorm : cubeNorm g.1 + 1 ≤ k := by
    rw [commonEnds] at hg
    by_cases h3 : fullEnd (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c)
        l' = fullEnd (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c) g
    · have := hbase _ (hends l' _).1 (h3 ▸ (hends g _).1)
      omega
    · by_cases h4 : freeEnd (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c)
          l' = freeEnd (hypercubicTorus (2 * k + 4) d) (staggering (two_dvd_two_mul_add k) c) g
      · have := hbase _ (hends l' _).2 (h4 ▸ (hends g _).2)
        omega
      · rw [ite_eq_right h3, ite_eq_right h4, add_zero] at hg
        exact (hg rfl).elim
  have h5 := natAbs_le_cubeNorm g.1 g.2
  obtain ⟨e, he⟩ := exists_centredLink h (v := g.1) (μ := g.2) (by omega) (by omega)
  have he' : centredLink h e = g := he
  rw [← he', cubeHops_centredLink, ht]

end YangMills

end LGT

end
