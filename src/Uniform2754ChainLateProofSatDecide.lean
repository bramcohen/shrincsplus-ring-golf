import Uniform2754ChainLateProofSatJobs
import Uniform2754ChainLateProofSatRecords

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

instance (B : Bank) (V : Page) : Decidable (B.Correct V) := by
  unfold Bank.Correct
  infer_instance

instance (B : Bank) (t : Table) (k d : ℕ) (ix : ℕ → ℕ) :
    Decidable (B.Matches t k d ix) := by
  unfold Bank.Matches
  infer_instance

instance (B : Bank) (t : Table) (n b age : ℕ) (w : Window)
    (addr : ℕ → ℕ → ℕ) (pick : ℕ → ℕ) (top early late : ℕ) :
    Decidable (B.Ready t n b age w addr pick top early late) := by
  unfold Bank.Ready
  infer_instance

instance (c : Common) (p : BatchPlan) (u b n j : ℕ) (r : RowKey) :
    Decidable (c.One p u b n j r) := by
  unfold Common.One
  infer_instance

instance (c : Common) (p : BatchPlan) (t : Table) (B : Bank)
    (addr : ℕ → ℕ → ℕ) (u b n G : ℕ) :
    Decidable (c.All p t B addr u b n G) := by
  unfold Common.All
  infer_instance

instance (J : Jobs) (S : Store) (u b n g : ℕ) : Decidable (J.Group S u b n g) := by
  unfold Jobs.Group
  infer_instance

instance (n : ℕ) (S : Store) (I : Page) : Decidable (S.Last n I) := by
  unfold Store.Last
  infer_instance

instance (u b n : ℕ) (S : Store) (I : Page) (tail : Tail) (cost : ℕ → ℕ → ℕ) :
    Decidable (S.Tests u b n I tail cost) := by
  unfold Store.Tests
  infer_instance

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
