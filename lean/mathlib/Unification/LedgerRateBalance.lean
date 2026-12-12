import Unification.Foundations
import Unification.K41FromLedger

/-!
# Agreement of the ledger and rate-balance cutoffs

The transfer and reset rates agree at the ledger's resolving wavenumber.
Uniqueness of the positive rate-balance cutoff identifies it with that wavenumber.
-/

namespace Unification.Foundations

noncomputable section

/-- The rate balance between transfer `ε^(1/3) k^(2/3)` and viscous reset `ν k²`. -/
def ledgerRateBalance (CL : K41FromLedger.CascadeCutoffLedger) : RateBalance :=
  ⟨CL.eps ^ ((1 : ℝ) / 3), CL.nu, 2 / 3, 2,
    Real.rpow_pos_of_pos CL.eps_pos _, CL.hnu, by norm_num⟩

/-- The ledger's resolving wavenumber equals the cutoff of its transfer and reset rate balance. -/
theorem ledger_k_d_eq_rateBalance_cutoff (CL : K41FromLedger.CascadeCutoffLedger) :
    CL.k_d = (ledgerRateBalance CL).cutoff := by
  apply (rateBalance_cutoff_iff (ledgerRateBalance CL) CL.hk_d).mp
  simpa only [ledgerRateBalance, Real.rpow_two, K41FromLedger.resetRate,
    K41FromLedger.derivedTransferRate_eq CL.eps_pos CL.hk_d] using
    CL.cutoff_reset_eq_derivedTransferRate.symm

end

end Unification.Foundations

#print axioms Unification.Foundations.ledger_k_d_eq_rateBalance_cutoff
