/-
Copyright (c) 2026 LGTLean contributors and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy

/-!
# The charge energy coefficient with variable transport constants

For unequal local dimensions the scan uses an estimate on a finite family of transport
problems. Its two energy constants are arguments of the bound. Taking the constants from
TNLean gives its coefficient for equal local dimensions.
-/

open TensorPower.ReplicaTransport

namespace TNLean.PEPS.AreaLaw.Scan

/-- The factor `32 C_d` for transport energy at most `C a² ℓ^e`. Adapted from
`GenericChargeEnergy.lean` in TNLean. Source: OpenAI, *A two-dimensional area law from a
global spectral gap*, `08-scanner.tex`, lines 492–520 and 693–755. -/
noncomputable def chargeEnergyCoefficientAt (q : ℕ) (Cr : ℝ) (multiplicity : ℕ)
    (C e : ℝ) : ℝ :=
  32 * transportLogCoefficient q Cr (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |C|) e
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |C|) (e + 1 / 8)

theorem chargeEnergyCoefficientAt_explicit (q : ℕ) (Cr : ℝ) (multiplicity : ℕ) :
    chargeEnergyCoefficientAt q Cr multiplicity transportEnergyConst transportEnergyExponent =
      actualChargeEnergyCoefficient q Cr multiplicity := rfl

end TNLean.PEPS.AreaLaw.Scan
