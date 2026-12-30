import SignLogS11Outer2752
import SignLogRetainedIssue2752

/-! Issuance on the installed signer. See S11Outer2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem installedStatement : Statement :=
  statementOfReturned (fun ret pair => signingOfReturned ret pair)

#print axioms installedStatement
end Alias29.U2752.SignerLog.CapIssue
