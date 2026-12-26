/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballBand
import LGTLean.Models.YangMills.GlueballDispersion
import LGTLean.Reduction.BlochMatrix

/-!
# The glueballs of `SU(N)` at a given momentum

`LGT.YangMills.exists_glueball_dispersion` is the translation-invariant form of
`LGT.YangMills.exists_glueball_particle`: for couplings that depend only on the directions of the
plaquettes the band of one glueball has an orthonormal basis of states localized at the plaquettes,
which the translations permute up to a phase, and in the plane waves of these states the Hamiltonian
is an analytic Hermitian matrix `ε(k)` of the momentum `k`, of the size `n_c D (D - 1) / 2` with
`n_c = 1` for `N = 2` and `n_c = 2` for `N ≥ 3`. The strip on which it is bounded, and the bound, do
not depend on the volume. For `N = 2` and `D = 2` it is one function, the dispersion relation of the
glueball.

What is not shown: that `ε` has a limit for `L → ∞`, that the phase `λ_v` by which the translations
act on the ground state is `1`, and that `ε` depends on `k`.

The basis is found from the states that `tr U_p` creates from the ground state, by projection to the
band and by orthonormalization. The two orientations give orthogonal states for `N ≥ 3`, by a
transformation of the centre of `SU(N)` on one link (`inner_loopOperator_specialUnitary`).
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The orientation with the number `s`: the first one is that of the plaquette. -/
def orientationOf {m : ℕ} (s : Fin m) : Bool := decide ((s : ℕ) ≠ 0)

section States

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin N))}
  {κ' : Type*} {b : Module.Basis κ' ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ' → ℝ} {o : κ'}
  {c : ℝ} (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
    ev o c) {L D : ℕ}

include hb

omit [DecidableEq κ] in
/-- The states `tr U_p 1` of `SU(N)` are normalized. -/
theorem norm_loopOperator_specialUnitary [NeZero N] [Fact (1 < L)] [NeZero L]
    (p : PlaquetteIndex L D) (r : Bool) :
    ‖hb.loopOperator (orientedSteps p r) (ketL2 fun _ ↦ o)‖ = 1 := by
  classical
  have h1 : (p.1, p.2.val.1) ∈ (orientedSteps p r).map Prod.fst := by
    rw [mem_map_fst_orientedSteps]
    change _ ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links
    rw [links_hypercubicPlaquette]
    exact Finset.mem_insert_self _ _
  rw [hb.norm_loopOperator_of_vacuum (fun _ ↦ mem_range_scalar_of_commute_specialUnitary)
    (nodup_orientedSteps p r) h1 fun y hy ↦ ?_, LocalCutoff.norm_ketL2_eq_one]
  rw [ketL2_apply] at hy
  split_ifs at hy with h
  · rw [h]
  · exact absurd rfl hy

/-- For `N ≥ 3` the states of the two orientations of a plaquette are orthogonal. -/
theorem inner_loopOperator_specialUnitary (hN : 3 ≤ N) (hc : 0 < c) (hT : IsColourBasis T)
    [Fact (1 < L)] [NeZero L] (p : PlaquetteIndex L D) :
    ⟪hb.loopOperator (orientedSteps p false) (ketL2 fun _ ↦ o),
      hb.loopOperator (orientedSteps p true) (ketL2 fun _ ↦ o)⟫_ℂ = 0 := by
  classical
  have : NeZero N := ⟨by omega⟩
  obtain ⟨z₀, hz₀, -⟩ := exists_centre_rootN (N := N)
  have hω := isPrimitiveRoot_rootN (N := N)
  have hω0 : rootN N ≠ 0 := rootN_ne_zero
  let ω : ℂˣ := Units.mk0 (rootN N) hω0
  set e₀ : (Fin D → ZMod L) × Fin D := (p.1, p.2.val.1) with he₀
  let γ : (Fin D → ZMod L) × Fin D → specialUnitaryGroup (Fin N) ℂ :=
    fun e ↦ if e = e₀ then z₀ else 1
  let θ : (Fin D → ZMod L) × Fin D → ℂˣ := fun e ↦ if e = e₀ then ω else 1
  have hθ : ∀ e, specialUnitaryHom (Fin N) (γ e) = (θ e : ℂ) • 1 := fun e ↦ by
    by_cases h : e = e₀
    · simp only [γ, θ, ite_eq_left h]
      exact hz₀
    · simp only [γ, θ, ite_eq_right h]
      rw [map_one, Units.val_one, one_smul]
  refine hb.inner_loopOperator_reverse_eq_zero hc hT (x := p.1)
    (p := (hypercubicSquares L D p).2) hθ ?_
  -- the first link occurs once
  have hne := p.2.property.ne
  have hs : (hypercubicSquares L D p).2.steps = [((p.1, p.2.val.1), false),
      ((p.1 + Pi.single p.2.val.1 1, p.2.val.2), false),
      ((p.1 + Pi.single p.2.val.2 1, p.2.val.1), true), ((p.1, p.2.val.2), true)] := by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps]
  have h1 : θ (p.1, p.2.val.1) = ω := ite_eq_left rfl
  have h2 : ∀ x, θ (x, p.2.val.2) = 1 := fun x ↦ ite_eq_right fun h ↦
    hne (congrArg Prod.snd h).symm
  have h3 : θ (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = 1 := ite_eq_right fun h ↦ by
    have h4 := congrArg Prod.fst h
    exact single_one_ne_zero (L := L) p.2.val.2 (by simp [he₀] at h4)
  have h4 : linePhase θ (hypercubicSquares L D p).2.steps = ω⁻¹ := by
    rw [hs]
    simp [linePhase, stepPhase, h1, h2, h3]
  intro h5
  have h5' : ((linePhase θ (hypercubicSquares L D p).2.steps : ℂˣ) : ℂ) ^ 2 = 1 := h5
  rw [h4, Units.val_inv_eq_inv_val, inv_pow] at h5'
  have h6 : rootN N ^ 2 = 1 := inv_eq_one.1 h5'
  have h7 := Nat.le_of_dvd two_pos (hω.dvd_of_pow_eq_one 2 h6)
  omega

end States

/-- The internal indices of the glueballs of `SU(N)` in `D` dimensions: the directions of the
plaquette, and one orientation for `N = 2`, two orientations otherwise. -/
abbrev GlueballIndex (N D : ℕ) : Type :=
  {μν : Fin D × Fin D // μν.1 < μν.2} × Fin (if N = 2 then 1 else 2)

open Classical in
/-- **The glueballs of `SU(N)` at a given momentum.** There is an orthonormal basis `b` of the
functions of a link, the matrix elements of the irreducible representations `J` with the electric
energies `C(J)`, and there are `x₀, g, K > 0` and `K'` that depend on `N` and `D` only, with the
following property.
On the hypercubic torus of period `L ≥ 5` and dimension `D` let the coupling `β_{μν}` of a
plaquette depend on its directions only, let `0 < a`, `0 < θ ≤ x₀ a`, `|β_{μν}| ≤ θ`, let `n_c = 1`
for `N = 2` and `n_c = 2` otherwise, and let `m` be the number of the plaquettes times `n_c`. Then
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` has orthonormal gauge-invariant eigenvectors
`Ψ_0, …, Ψ_m` with eigenvalues `E_0, …, E_m` as in `LGT.YangMills.exists_glueball_particle`, and
there are an orthonormal basis `Φ_{p, s}`, `1 ≤ s ≤ n_c`, of the span of `Ψ_1, …, Ψ_m` and a
Hermitian matrix `t` such that

* `H Φ_j = Σ_i t_{ij} Φ_i` and `|t_{ij} - (E_0 + 4 a C_F) δ_{ij}| ≤ K θ e^{-dist(i, j) / 4}`;
* the translation by `v` maps `Ψ_0` to `λ_v Ψ_0` and `Φ_{p, s}` to `λ_v Φ_{p + v, s}`, `|λ_v| = 1`,
  and `t_{(p + v, s), (q + v, s')} = t_{(p, s), (q, s')}`;
* there is a matrix-valued entire function `ε(k)`, `k ∈ ℂ^D`, of the size `n_c D (D - 1) / 2` that
  is Hermitian for real `k` and satisfies `|ε(k)_{q q'} - (E_0 + 4 a C_F) δ_{q q'}| ≤ K' θ` on the
  strip `∑_μ |Im k_μ| ≤ 1 / 8`, such that at the momenta of the torus the plane waves
  `W_q = ∑_x χ(x) Φ_{(x, μν), s}`, `q = (μν, s)`, `χ(e_μ) = e^{i k_μ}`, satisfy
  `H W_{q'} = ∑_q ε(k)_{q q'} W_q`.

The plane waves are orthogonal (`LGT.inner_planeWave`), so the energies `E_1, …, E_m` are the
eigenvalues of the matrices `ε(k)` at the momenta of the torus. The strip and the bound do not
depend on `L`. -/
theorem exists_glueball_dispersion {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ q, ‖β q‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D) * (if N = 2 then 1 else 2) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Fin (if N = 2 then 1 else 2) →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Fin (if N = 2 then 1 else 2))
            (PlaquetteIndex L D × Fin (if N = 2 then 1 else 2)) ℂ)
          (lam : (Fin D → ZMod L) → ℂ),
          (∀ k, Ψ k ∈ invariantLinks b (hypercubicTorus L D)) ∧ Orthonormal ℂ Ψ ∧
          (∀ k x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ k x +
            (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Ψ k) x =
                E k * Ψ k x) ∧
          (∀ k, k ≠ 0 → |E k - E 0 - 4 * a * fundamentalCasimir (Fin N)| ≤
            K * (θ / a) * (4 * a * fundamentalCasimir (Fin N))) ∧
          (∀ w ∈ invariantLinks b (hypercubicTorus L D),
            ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
            (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
              (∑ p : PlaquetteIndex L D,
                hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) w x) →
            (∀ k, ⟪Ψ k, w⟫_ℂ = 0) →
              (E 0 + (1 - K * (θ / a)) * (a * (4 * fundamentalCasimir (Fin N) + g))) * ‖w‖ ^ 2 ≤
                (⟪w, z⟫_ℂ).re) ∧
          Orthonormal ℂ Φ ∧
          Submodule.span ℂ (Set.range Φ) =
            Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) ∧
          (∀ j x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Φ j x +
            (∑ p : PlaquetteIndex L D,
              hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps) (Φ j) x =
                ∑ i, t i j * Φ i x) ∧ t.IsHermitian ∧
          (∀ i j, ‖t i j -
              if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0‖ ≤
            K * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4))) ∧
          (∀ v, ‖lam v‖ = 1) ∧ (∀ v, relabelL2 (torusLinkShift v) (Ψ 0) = lam v • Ψ 0) ∧
          (∀ v p s, relabelL2 (torusLinkShift v) (Φ (p, s)) =
            lam v • Φ (plaquetteShift v p, s)) ∧
          (∀ v p s q s', t (plaquetteShift v p, s) (plaquetteShift v q, s') = t (p, s) (q, s')) ∧
          ∃ ε : (Fin D → ℂ) → Matrix (GlueballIndex N D) (GlueballIndex N D) ℂ,
            (∀ q q', Differentiable ℂ fun k ↦ ε k q q') ∧
            (∀ k, (∀ μ, (k μ).im = 0) → (ε k).IsHermitian) ∧
            (∀ k, ∑ μ, |(k μ).im| ≤ 1 / 8 → ∀ q q', ‖ε k q q' -
              if q = q' then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0‖ ≤
                K' * θ) ∧
            ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (k : Fin D → ℂ),
              (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
              ∀ (q' : GlueballIndex N D) x,
                ((∑ e, a * C (x e).1 : ℝ) : ℂ) * (∑ y, χ y • Φ ((y, q'.1), q'.2)) x +
                  (∑ p : PlaquetteIndex L D,
                    hb.magneticOperator (β p.2) (hypercubicSquares L D p).2.steps)
                      (∑ y, χ y • Φ ((y, q'.1), q'.2)) x =
                  ∑ q, ε k q q' * (∑ y, χ y • Φ ((y, q.1), q.2)) x := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgapT := hasLinkGap_specialUnitary hT
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT hgapT
  obtain ⟨A, A', g, hconj, hCA, hCA', hg0, hgc, hgap, hcard⟩ :=
    exists_fundamental_pair hN μ hT hb hR
  obtain ⟨x₀, K, hx₀, hK, H⟩ := exists_covariant_glueball_basis hgapT.pos hR hb hl
    (isTrivialIrrep_of_eq_algebraMap hR hb.vacuum) hb.finite hconj hg0 hgc hgap hCA hCA'
    hT.sum_mul_self_eq_fundamentalCasimir D (S := Fin (if N = 2 then 1 else 2))
    (r := orientationOf) (by rw [Fintype.card_fin]; convert hcard.symm)
    (fun L _ hL p s ↦ by
      have : Fact (1 < L) := ⟨by omega⟩
      exact norm_loopOperator_specialUnitary hb p _)
    (fun L _ hL p s s' hss ↦ by
      have : Fact (1 < L) := ⟨by omega⟩
      have hN2 : N ≠ 2 := fun h ↦ hss (Fin.ext (by
        have h1 := s.isLt.trans_eq (ite_eq_left h)
        have h2 := s'.isLt.trans_eq (ite_eq_left h)
        omega))
      have key := inner_loopOperator_specialUnitary (by omega) hgapT.pos hT
        (hb := hb) p
      have h1 := s.isLt.trans_eq (ite_eq_right hN2)
      have h2 := s'.isLt.trans_eq (ite_eq_right hN2)
      have h3 : s.val ≠ s'.val := fun h ↦ hss (Fin.ext h)
      rcases Nat.eq_zero_or_pos s.val with h0 | h0
      · have e1 : orientationOf s = false := by simp [orientationOf, h0]
        have e2 : orientationOf s' = true := decide_eq_true (by omega : (s' : ℕ) ≠ 0)
        rw [e1, e2, key]
      · have h0' : s'.val = 0 := by omega
        have e1 : orientationOf s = true := decide_eq_true (by omega : (s : ℕ) ≠ 0)
        have e2 : orientationOf s' = false := by simp [orientationOf, h0']
        rw [e1, e2, ← inner_conj_symm, key, map_zero])
  refine ⟨b, C, o, hb, hR, x₀, K, K * distanceSum D (1 / 4 / 2), g, hx₀, hK, hg0, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨Ψ, E, Φ, t, lam, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ :=
    H hL ha hθ hθx hβ (m := m) (by rw [hm]; congr 1; convert hcard.symm)
  have h10' : ∀ i j, ‖t i j -
      if i = j then ((E 0 + 4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ) else 0‖ ≤
      K * θ * Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 4)) := fun i j ↦ by
    convert h10 i j
  let f : (Fin D → ZMod L) × GlueballIndex N D ≃
      PlaquetteIndex L D × Fin (if N = 2 then 1 else 2) := (Equiv.prodAssoc _ _ _).symm
  have hinv : ∀ v x q y q', t.submatrix f f (x + v, q) (y + v, q') =
      t.submatrix f f (x, q) (y, q') :=
    fun v x q y q' ↦ h14 v (x, q.1) q.2 (y, q'.1) q'.2
  refine ⟨Ψ, E, Φ, t, lam, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10', h11,
    h12, h13, h14, blochMatrix (t.submatrix f f), differentiable_blochMatrix _,
    fun k hk ↦ isHermitian_blochMatrix (h9.submatrix f) hinv hk, fun k hk q q' ↦ ?_,
    fun χ k hk q' x ↦ ?_⟩
  · have h := norm_blochMatrix_sub_le (t := t.submatrix f f) (M := K * θ) (c := 1 / 4)
      (by norm_num) (fun i j ↦ by
        have h := h10' (f i) (f j)
        simp only [f.injective.eq_iff] at h
        rw [one_div_mul_eq_div (4 : ℝ)]
        convert h <;> rfl) (hk.trans (by norm_num)) q q'
    have h' := h.trans_eq (mul_right_comm K θ _)
    convert h'
  · simp_rw [blochMatrix_eq_of_addChar _ hk]
    exact energy_planeWave (d := fun x : (Fin D → ZMod L) × Fin D → Σ J, d J × d J ↦
        ∑ e, a * C (x e).1) (Φ := Φ ∘ f) (t := t.submatrix f f)
      (fun j x ↦ (h8 (f j) x).trans (f.sum_comp fun i ↦ t i (f j) * Φ i x).symm) hinv χ q' x

end YangMills

end LGT

end
