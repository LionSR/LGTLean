/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalPatterns
import LGTLean.Reduction.LowStatesSubspace
import LGTLean.Reduction.PatternBasis
import LGTLean.Reduction.PatternVacua
import LGTLean.Reduction.SymmetricStage

/-!
# Two patterns that are different locally

Let `p₀`, `p₁` be the two configurations without energy, and let `W` be a symmetry of the energies
that exchanges them and moves the sites, such as the translation by one step for the two
alternating fillings of a ring. An invariant family of local operators, `W T_X W^* = T_{π X}`, has
on a small set `X` two values `c_X(p₀)`, `c_X(p₁)` on the patterns, which are different in general,
so `LGT.PatternGap.IsPatternSpace.scalar` does not hold. This file moves the difference to other
sets (`LGT.PatternGap.IsBalancedPair.hasSplitting`).

Let `d_i`, `i ∈ 𝔸`, be functions of the configuration in small cells, with `d_i = s_i` on `p₀` and
`d_i = -s_i` on `p₁`, `s_i = ± 1`, and let the symmetry permute the `d_i` transitively and change
the signs `s_i`. Let the sum `∑_i d_i` be a sum of functions `g_z` on small sets, the stars, that
vanish where there is no energy (`LGT.PatternGap.IsBalancedPair`). This is a special case of two
patterns on every small set (`LGT.PatternGap.IsBalancedPair.isLocallyBalanced`), so the splitting of
`LGTLean/Reduction/LocalPatterns.lean` applies.

With the recursion for invariant families this gives the stability of the two ground states and of
the gap above them (`LGT.PatternGap.exists_isGappedGroundSpaceOn_of_balancedPair`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.LocalCutoff LGT.UniformTrotter Filter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ} {X : Finset 𝔼}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T : OpFamily 𝔼 κ} {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B}
  {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

variable {𝔸 Z : Type*} [Fintype 𝔸] [Fintype Z]

/-- **Two patterns that a symmetry exchanges and local functions distinguish**, as in the module
docstring. Every site is in at most `m` stars, and a star has at most `s₀` sites. -/
structure IsBalancedPair (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ)
    (π : Equiv.Perm 𝔼) (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (p₀ p₁ : 𝔼 → κ)
    (𝔇 : BalanceData 𝔼 κ 𝔸 Z) (ρ : Equiv.Perm 𝔸) (ζ : Equiv.Perm Z) (m s₀ : ℕ) : Prop where
  /-- The patterns have no energy. -/
  energy_zero : ∀ b, h b p₀ = 0
  energy_one : ∀ b, h b p₁ = 0
  /-- A configuration without energy in a small set is one of the patterns there. -/
  eq_or_eq : ∀ X, X.card < n₀ → 𝒞 X ≠ ⊥ → ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₀ e) ∨ ∀ e ∈ X, x e = p₁ e
  /-- The operators of a small set are diagonal between the patterns, with the value of the
  pattern. -/
  apply_zero : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₀ e) → patternCut h I X (A (ketL2 x)) = A (ketL2 p₀) p₀ • ketL2 x
  apply_one : ∀ X, X.card < n₀ → ∀ A ∈ 𝒞 X, ∀ x, (∀ b, I b ⊆ X → h b x = 0) →
    (∀ e ∈ X, x e = p₁ e) → patternCut h I X (A (ketL2 x)) = A (ketL2 p₁) p₁ • ketL2 x
  /-- The patterns agree on the sets without cells. -/
  eq_of_no_cell : ∀ X, 𝒞 X ≠ ⊥ → (∀ i, ¬𝔇.cell i ⊆ X) → ∀ e ∈ X, p₀ e = p₁ e
  /-- The symmetry exchanges the patterns. -/
  map_zero : ∃ z : ℂ, ‖z‖ = 1 ∧ W (ketL2 p₀) = z • ketL2 p₁
  map_one : ∃ z : ℂ, ‖z‖ = 1 ∧ W (ketL2 p₁) = z • ketL2 p₀
  /-- The local spaces contain the constants and the functions of the cells. -/
  one_mem : ∀ X, 𝒞 X ≠ ⊥ → 1 ∈ 𝒞 X
  cell_mem : ∀ X, 𝒞 X ≠ ⊥ → ∀ i, 𝔇.cell i ⊆ X → unitDiagonal (𝔇.d i) ∈ 𝒞 X
  cell_nonempty : ∀ i, (𝔇.cell i).Nonempty
  abs_d_le : ∀ i x, |𝔇.d i x| ≤ 1
  d_local : ∀ i x y, (∀ e ∈ 𝔇.cell i, x e = y e) → 𝔇.d i x = 𝔇.d i y
  d_zero : ∀ i, 𝔇.d i p₀ = 𝔇.sign i
  d_one : ∀ i, 𝔇.d i p₁ = -𝔇.sign i
  sign_mul_self : ∀ i, 𝔇.sign i * 𝔇.sign i = 1
  /-- The symmetry permutes the cells and changes the signs. -/
  cell_map : ∀ i, 𝔇.cell (ρ i) = (𝔇.cell i).map π.toEmbedding
  d_map : ∀ i x y, W (ketL2 y) x ≠ 0 → 𝔇.d (ρ i) x = 𝔇.d i y
  sign_map : ∀ i, 𝔇.sign (ρ i) = -𝔇.sign i
  transitive : ∀ i j, ∃ n : ℕ, ρ^[n] i = j
  /-- The sum of the functions of the cells is that of the functions of the stars. -/
  sum_eq : ∀ x, ∑ i, 𝔇.d i x = ∑ z, 𝔇.g z x
  abs_g_le : ∀ z x, |𝔇.g z x| ≤ 1
  star_mem : ∀ z, unitDiagonal (𝔇.g z) ∈ 𝒞 (𝔇.star z)
  g_eq_zero : ∀ z x, (∀ b, I b ⊆ 𝔇.star z → h b x = 0) → 𝔇.g z x = 0
  star_map : ∀ z, 𝔇.star (ζ z) = (𝔇.star z).map π.toEmbedding
  g_map : ∀ z x y, W (ketL2 y) x ≠ 0 → 𝔇.g (ζ z) x = 𝔇.g z y
  star_card : ∀ z, (𝔇.star z).card ≤ s₀
  star_count : ∀ e, Finset.card {z | e ∈ 𝔇.star z} ≤ m

variable {p₀ p₁ : 𝔼 → κ} {𝔇 : BalanceData 𝔼 κ 𝔸 Z} {ρ : Equiv.Perm 𝔸} {ζ : Equiv.Perm Z}
  {m s₀ : ℕ}

omit [Fintype 𝔼] [Fintype B] in
/-- **Two global patterns** are two patterns on every small set. -/
theorem IsBalancedPair.isLocallyBalanced (hp : IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀) :
    IsLocallyBalanced h I 𝒞 n₀ π W (fun _ a ↦ if a = true then p₁ else p₀) 𝔇 ρ ζ m s₀ where
  energy_zero X _ _ a b _ := by cases a; exacts [hp.energy_zero b, hp.energy_one b]
  eq_or_eq X hX h0 x hx := (hp.eq_or_eq X hX h0 x hx).elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, h⟩
  apply_eq X hX A hA a x hx ha := by
    cases a
    exacts [hp.apply_zero X hX A hA x hx ha, hp.apply_one X hX A hA x hx ha]
  eq_of_no_cell X _ h0 hcell := hp.eq_of_no_cell X h0 hcell
  d_mul_self X _ _ i _ := by
    change 𝔇.d i p₀ * 𝔇.d i p₀ = 1
    rw [hp.d_zero, hp.sign_mul_self]
  d_true X _ _ i _ := by
    change 𝔇.d i p₁ = -𝔇.d i p₀
    rw [hp.d_zero, hp.d_one]
  map_pattern X a := by
    cases a
    · obtain ⟨z, hz, h1⟩ := hp.map_zero
      exact ⟨p₁, z, hz, h1⟩
    · obtain ⟨z, hz, h1⟩ := hp.map_one
      exact ⟨p₀, z, hz, h1⟩
  one_mem := hp.one_mem
  cell_mem := hp.cell_mem
  cell_nonempty := hp.cell_nonempty
  abs_d_le := hp.abs_d_le
  d_local := hp.d_local
  cell_map := hp.cell_map
  d_map := hp.d_map
  transitive := hp.transitive
  sum_eq := hp.sum_eq
  abs_g_le := hp.abs_g_le
  star_mem := hp.star_mem
  g_eq_zero := hp.g_eq_zero
  star_map := hp.star_map
  g_map := hp.g_map
  star_card := hp.star_card
  star_count := hp.star_count

/-- **The splitting for two patterns that are different locally**, with the constant
`C_s = 3 + m e^{κ₀ s₀}`. -/
theorem IsBalancedPair.hasSplitting (hp : IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀)
    (hW : IsEnergySymmetry h I π σ W) (h𝒞 : IsPatternSpace h I 𝒞 0) (hJ : 0 < J)
    (hn₀ : 0 < n₀) (κ₀ : ℝ) :
    HasSplitting h I J 𝒞 n₀ (3 + m * Real.exp (κ₀ * s₀)) κ₀ fun T ↦ conjFamily π W T = T :=
  hp.isLocallyBalanced.hasSplitting hW h𝒞 hJ hn₀ κ₀

/-- **The low states above two patterns that are different locally.** For all `κ₀ > 0`, `m`, `s₀`
there are `a₀ > 0` and `C ≥ 0` with `C a₀ ≤ 1 / 4` and the following property. Let the energies
`h_b` with values in `{0} ∪ [J, ∞)` vanish on the two configurations `p₀`, `p₁` only, let `W` be a
symmetry of the energies that moves the sites and exchanges the patterns, and let the conditions of
`LGT.PatternGap.IsBalancedPair` hold for the sets with fewer than `n₀` sites, with at most `m` stars
at a site and at most `s₀` sites in a star. Let `V_X ∈ 𝒞_X` be self-adjoint and invariant, `W V_X
W^* = V_{π X}`, of the size `a ≤ a₀`. The space `F` and the lower bound `Δ₀` of `H₀ = ∑_b h_b` are
as in `LGT.PatternGap.exists_isGappedGroundSpaceOn`, and `η = 3 J |𝔼| e^{-κ₀ n₀ / 2}`. Then `H₀ +
∑_X V_X` has on `F` two orthonormal eigenvectors with eigenvalues in `[E₀, E₀ + 2 η]` and is at
least `E₀ + (1 - C a) Δ₀` on the vectors that are orthogonal to both; the energy inside `X₀` of a
vector `w` in their span is at most `e^{κ₀ |X₀|} (C a J + 6 η) ‖w‖²`. Both lie in every closed
subspace that contains the functions of the two patterns and is invariant under all `𝒞_X` and the
phases of `H₀`, for example a sector of a symmetry. Their span has an orthonormal basis `φ_i` with
`‖φ_i - U* 1_{p_i}‖ ≤ 4 η / ((1 - C a) Δ₀)`, where `U` is unitary and nearly local with the size
`C a` (`LGT.PatternGap.IsNearlyLocal`). -/
theorem exists_isGappedGroundSpaceOn_of_balancedPair {κ₀ : ℝ} (hκ : 0 < κ₀) (m s₀ : ℕ) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 / 4 ∧ ∀ {𝔼 κ B 𝔸 Z : Type*} [Fintype 𝔼]
      [DecidableEq 𝔼] [Fintype B] [Fintype 𝔸] [Fintype Z] {h : B → (𝔼 → κ) → ℝ}
      {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
      {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
      {π : Equiv.Perm 𝔼} {σ : Equiv.Perm B} {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {p₀ p₁ : 𝔼 → κ} {𝔇 : BalanceData 𝔼 κ 𝔸 Z} {ρ : Equiv.Perm 𝔸} {ζ : Equiv.Perm Z}
      {V : OpFamily 𝔼 κ} {v : Finset 𝔼 → ℝ} {a : ℝ},
      0 < J → 0 < n₀ → (∀ b x, h b x = 0 ∨ J ≤ h b x) → (∀ b, (I b).Nonempty) →
      IsPatternSpace h I 𝒞 0 → IsEnergySymmetry h I π σ W →
      IsBalancedPair h I 𝒞 n₀ π W p₀ p₁ 𝔇 ρ ζ m s₀ →
      IsBoundedFamily h I J 𝒞 V v → (∀ X, IsSelfAdjoint (V X)) → conjFamily π W V = V →
      HasWeight κ₀ v a → 0 ≤ a → a ≤ a₀ →
      ∀ {F : Submodule ℂ (ConfigL2 𝔼 κ)} {d' : (𝔼 → κ) → ℝ} {S : Set (𝔼 → κ)}
        {D : ℕ → Set (𝔼 → κ)} {Δ₀ η : ℝ},
      p₀ ≠ p₁ → (∀ x, (∀ b, h b x = 0) → x = p₀ ∨ x = p₁) →
      IsClosed (F : Set (ConfigL2 𝔼 κ)) → ketL2 p₀ ∈ F → ketL2 p₁ ∈ F →
      (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F, T ψ ∈ F) →
      (∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F) →
      Tendsto d' cofinite atTop → (∀ x ∈ S, d' x = ∑ b, h b x) → (∀ ψ ∈ F, ∀ x ∉ S, ψ x = 0) →
      (∀ M, (D M).Finite) → Monotone D → (∀ x, ∃ M, x ∈ D M) → 0 ≤ Δ₀ →
      (∀ χ ∈ F, χ p₀ = 0 → χ p₁ = 0 → Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
        Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2) →
      η = 3 * J * Fintype.card 𝔼 * Real.exp (-(κ₀ / 2 * n₀)) → 2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : Fin 2 → ConfigL2 𝔼 κ) (E : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn F (fun x ↦ ∑ b, h b x) (∑ X, V X) Ψ E E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        (∀ w ∈ Submodule.span ℂ (Set.range Ψ), ∀ X₀ : Finset 𝔼, X₀.Nonempty → 1 ∈ 𝒞 X₀ →
          Summable (fun x ↦ (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2) ∧
          ∑' x, (∑ b, if I b ⊆ X₀ then h b x else 0) * ‖w x‖ ^ 2 ≤
            Real.exp (κ₀ * X₀.card) * (C * a * J + 6 * η) * ‖w‖ ^ 2) ∧
        ((∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → ∀ F' : Submodule ℂ (ConfigL2 𝔼 κ),
          IsClosed (F' : Set (ConfigL2 𝔼 κ)) → ketL2 p₀ ∈ F' → ketL2 p₁ ∈ F' →
          (∀ X, ∀ T ∈ 𝒞 X, ∀ ψ ∈ F', T ψ ∈ F') →
          (∀ s, ∀ ψ ∈ F', phase (fun x ↦ ∑ b, h b x) s ψ ∈ F') → ∀ i, Ψ i ∈ F') ∧
        ((∀ M, ∀ ψ ∈ F, cut (D M) ψ ∈ F) → ∃ (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
          (φ : Fin 2 → ConfigL2 𝔼 κ), U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
            IsNearlyLocal 𝒞 (C * a) U ∧ Orthonormal ℂ φ ∧
            (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
            ∀ i, ‖φ i - star U (ketL2 (![p₀, p₁] i))‖ ≤ 4 * η / ((1 - C * a) * Δ₀)) := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_transform_of_splitting hκ
    (Cs := 3 + m * Real.exp (κ₀ * s₀)) (by
      have h1 : 0 ≤ (m : ℝ) * Real.exp (κ₀ * s₀) := by positivity
      linarith)
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro 𝔼 κ B 𝔸 Z _ _ _ _ _ h I J n₀ 𝒞 π σ W p₀ p₁ 𝔇 ρ ζ V v a hJ hn₀ hh hI h𝒞 hW hp hV hVs hVi hw
    ha0 ha F d' S D Δ₀ η hne hpat hFc hF₀ hF₁ hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀ hgap hη hηΔ
  obtain ⟨U, E, hT⟩ := H hJ hn₀ hh hI h𝒞 hW (hp.hasSplitting hW h𝒞 hJ hn₀ κ₀) hV hVs hVi hw ha0 ha
  rw [← hη] at hT
  have hr1 : C * a ≤ 1 / 4 := (mul_le_mul_of_nonneg_left ha hC).trans hCa
  have hinj : Function.Injective ![p₀, p₁] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    exacts [rfl, (hne hij).elim, (hne hij.symm).elim, rfl]
  have hpat' : ∀ x, (∀ b, h b x = 0) ↔ ∃ i, ![p₀, p₁] i = x := fun x ↦
    ⟨fun hx ↦ (hpat x hx).elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h1 ↦ ⟨1, h1.symm⟩, by
      rintro ⟨i, rfl⟩ b
      fin_cases i
      exacts [hp.energy_zero b, hp.energy_one b]⟩
  obtain ⟨Ψ, E', h1, h2, heF, hlow⟩ := hT.exists_isGappedGroundSpaceOn_window hκ hJ hh
    (mul_nonneg hC ha0) hr1 h𝒞 hV.mem hVs hinj hpat' hFc
    (fun i ↦ by fin_cases i; exacts [hF₀, hF₁]) hF𝒞 hphase hd' hdd hFS hD hDmono hDex hΔ₀
    (fun χ hχ hχp ↦ hgap χ hχ (hχp 0) (hχp 1)) hηΔ
  refine ⟨Ψ, E', _, h1, h2, fun hcut F' hFc' hF₀' hF₁' hF𝒞' hphase' ↦ ?_, fun hcut ↦ ?_⟩
  swap
  · obtain ⟨φ, h3, h4, h5⟩ := h1.exists_orthonormal_near hD hDmono hDex hcut
      (by rw [hη]; positivity) hηΔ (orthonormal_star_ketL2 hT.mem_unitary hinj) heF hlow
    exact ⟨U, φ, hT.mem_unitary, hT.isNearlyLocal, h3, h4, h5⟩
  -- the low states of the smaller subspace
  obtain ⟨Ψ₂, E₂, h3, -⟩ := hT.exists_isGappedGroundSpaceOn_window (F := F ⊓ F') hκ hJ hh
    (mul_nonneg hC ha0) hr1 h𝒞 hV.mem hVs hinj hpat' (hFc.inter hFc')
    (fun i ↦ by fin_cases i; exacts [⟨hF₀, hF₀'⟩, ⟨hF₁, hF₁'⟩])
    (fun X T hT' ψ hψ ↦ ⟨hF𝒞 X T hT' ψ hψ.1, hF𝒞' X T hT' ψ hψ.2⟩)
    (fun s ψ hψ ↦ ⟨hphase s ψ hψ.1, hphase' s ψ hψ.2⟩) hd' hdd (fun ψ hψ ↦ hFS ψ hψ.1) hD hDmono
    hDex hΔ₀ (fun χ hχ hχp ↦ hgap χ hχ.1 (hχp 0) (hχp 1)) hηΔ
  exact fun i ↦ (h1.mem_of_le hD hDmono hDex hcut hηΔ h3 inf_le_left i).2

end PatternGap

end LGT

end
