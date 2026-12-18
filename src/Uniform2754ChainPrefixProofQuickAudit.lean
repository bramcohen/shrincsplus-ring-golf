import Uniform2754ChainFootprintRollFastTrial6
import Uniform2754ChainPrefixProofIndexRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
noncomputable section
variable (u n N : ℕ) (b : Fin 11) (A : ℕ → Deck) (C : Switches)
def quickTicket (F : Cache) (P : PartialPage) (v j : ℕ) :=
  decide (Accepted (F j) (pad (Roll.shared u j n N (A j) C (raisePage (Roll.remember P))) v))
theorem quickTicket_eq : quickTicket = ticket := by
  funext u n N A C F P v j
  rw [quickTicket, Roll.shared_eq, Roll.remember_eq, ticket]
def quickAudit (F : Cache) (P : PartialPage) (v : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => quickAudit F P v d &&
      quickTicket u n N A C F (if d=0 then P else loadStep F (b.val-d)) v (b.val-(d+1))
theorem quickAudit_eq : quickAudit = audit := by
  funext u n N b A C F P v d
  induction d with
  | zero => rfl
  | succ d ih => rw [quickAudit,audit,ih,quickTicket_eq]
#print axioms quickAudit_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
