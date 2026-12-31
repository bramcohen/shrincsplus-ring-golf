import Uniform2752GiveUpJob
import Uniform2752RunCovers
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg
section
variable {Out : Type} (s : MachineState) (m : Message) (D : Finset Query)
 (mark : Digest.Mark)
 (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
structure RunJob where
 locked : History Digest.Place → Set D
 keep : History Digest.Place → BitVec 256 → Set D
 ready : ℕ → ℕ → History Digest.Place → RetryPrefix.Env D (2^25) → Prop
 seed_locked : ∀ fs, Refresh.Kept (locked fs) (seed s)
 safe : ∀ fs a, locked fs ⊆ keep fs a
 grow : ∀ fs p st, locked fs ⊆ locked ((p, st) :: fs)
 ready_next : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
  RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
   ready n j g x
 ready_length : ∀ n k fs x, ready (n+1) (k+1) fs x → fs.length < 26
 move_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ j g,
  RetryPrefix.Next k (RetryPrefix.attempt (job mark visit) m s D (2^25) n k fs x) j g →
   Refresh.RunCovers (job mark visit) s n fs x (locked g) (RetryPrefix.table s x)
 fresh_covers : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ o : Refresh.Fresh D,
  Refresh.RunCovers (job mark visit) s n fs (Refresh.refresh (fun _ => locked fs) n x o)
   (locked fs ∪ (keep fs o.1)ᶜ)
   (Refresh.prefixHash s n (Refresh.refresh (fun _ => locked fs) n x o))
 fresh_visit : ∀ n k fs x, ready (n+1) (k+1) fs x → ∀ a p,
  Digest.select mark fs a = some p → ¬ Digest.used fs p →
   ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
     retried (Refresh.frame (job mark visit) s n fs (locked fs) x (a, w)) = 1 → v.fails w
variable {s m D mark visit}
end
end
end Uniform2752.GiveUp
