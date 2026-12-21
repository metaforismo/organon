/-
  OrganonKernel
  Root module for the zero-dependency Trusted Computing Base of Organon.
  Invariants enforced by CI:
    - Zero external dependencies (Lean 4 Init only)
    - Pure Lean 4 Init only, verified clean by CI TCB guard
    - Build time < 3 seconds
-/

import OrganonKernel.Data.NatBST
import OrganonKernel.ExactRat
import OrganonKernel.Dimensions
import OrganonKernel.Regime
import OrganonKernel.Approx
import OrganonKernel.LinearCert
import OrganonKernel.Bio.SparseCRNT
import OrganonKernel.Bio.Thomas
import OrganonKernel.Poly.SOS
import OrganonKernel.Dynamics.Picard
import OrganonKernel.Dynamics.PicardNonlinear
import OrganonKernel.Prob.Concentration
