/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactInputs

/-!
# Kernel comparisons on all three chambers

One active and one passive comparison on each chamber. The latter
combines both local inequalities. Checking each separately failed
to give a tail bound uniform in the determinant multiplicity.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Shooting

open ManyBody.PolynomialCertificate

-- A large check at a time. Both factors use the same weights.
set_option Elab.async false
set_option maxRecDepth 4000

theorem both_false : Checked .both false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem both_true : Checked .both true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem last_false : Checked .last false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem last_true : Checked .last true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem first_false : Checked .first false :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem first_true : Checked .first true :=
  ⟨ready_lower _ _, ready_upper _ _, by decide +kernel⟩

theorem checked (c : Chamber) (s : Bool) : Checked c s := by
  cases c <;> cases s
  · exact both_false
  · exact both_true
  · exact last_false
  · exact last_true
  · exact first_false
  · exact first_true

end LGT.SU3Vertex.LoopChart.Shooting

end
