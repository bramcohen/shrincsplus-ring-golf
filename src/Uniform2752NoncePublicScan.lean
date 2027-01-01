import Uniform2752NoncePublicWalk
import SignLogA5LiveScan2752

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open Stores.Owner.Heap (Active)
open Uniform2752.Digest (Place)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (count equal missed)
variable {p : Option ℕ} {c : ℕ → ℕ}

theorem publicPair (q : Hash) (d : Place) {len : ℕ} (hi : j < 128)
    (l : Steps image s len len u) (r : Steps image t len len v)
    (x : Outcome h s u j n k p) (y : Outcome h t v j n k p) (g : Hash := q) :
    PublicWalk q g d s t u v len := by
  refine PublicWalk.ordinary q g d (x.stable hi) (y.stable hi) l r le_rfl le_rfl ?_
    (y.dest.trans x.dest.symm)
  rw [x.dest]
  split <;> cases h <;> decide

theorem freshPublic (q : Hash) (d : Place) (l : Ready h s j n) (r : Ready h t j n)
    (deep : 1 < j) (same : Agree s t j n 0) (g : Hash := q) :
    ∃ u v p, PublicWalk q g d s t u v (19+price n 0 p) ∧ Plan s j n 0 p ∧
      Outcome h s u j n 0 p ∧ Outcome h t v j n 0 p := by
  obtain ⟨p,plan⟩ := choose s j n 0
  obtain ⟨u,a,x⟩ := fresh l.row deep l.pc l.child l.link plan
  obtain ⟨v,b,y⟩ := fresh r.row deep r.pc r.child r.link (plan.move same)
  exact ⟨u,v,p,publicPair q d (by have := l.row.high; omega) a b x y g,plan,x,y⟩

theorem pendingPublic (q : Hash) (d : Place) (l : Pending h s j n k) (r : Pending h t j n k)
    (deep : 1 < j) (same : Agree s t j n k) (g : Hash := q) :
    ∃ u v p, PublicWalk q g d s t u v (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+price n k p) ∧ Plan s j n k p ∧
      Outcome h s u j n k p ∧ Outcome h t v j n k p := by
  obtain ⟨p,plan⟩ := choose s j n k
  obtain ⟨u,a,x⟩ := suspended l.row deep l.pc l.ptr l.room l.saved plan
  obtain ⟨v,b,y⟩ := suspended r.row deep r.pc r.ptr r.room r.saved (plan.move same)
  exact ⟨u,v,p,publicPair q d (by have := l.row.high; omega) a b x y g,plan,x,y⟩

#print axioms publicPair
#print axioms freshPublic
#print axioms pendingPublic
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s t u v : MachineState} {A c d : ℕ → ℕ} {j i k m n b e : ℕ}
  {L M : Finset (Slot h)} {x : Word}

open Uniform2752.Digest (Place)
variable {p : Option ℕ}

theorem Book.publicFresh (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Ready h s j n) (r : Deep.Ready h t j n) (g : Hash := q) :
    ∃ u v p, PublicWalk q g dest s t u v (19+Deep.price n 0 p) ∧ Book A c L u v ∧
      Deep.Plan s j n 0 p ∧ Deep.Outcome h s u j n 0 p ∧ Deep.Outcome h t v j n 0 p := by
  obtain ⟨u,v,p,walk,plan,x,y⟩ := Deep.freshPublic q dest l r lo (a.agree (Nat.le_of_lt lo) hi draw 0) g
  exact ⟨u,v,p,walk,a.scan (Nat.le_of_lt lo) hi x y,plan,x,y⟩

theorem Book.publicSuspended (a : Book A c L s t) (q : Hash) (dest : Place)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (l : Deep.Pending h s j n k) (r : Deep.Pending h t j n k) (g : Hash := q) :
    ∃ u v p, PublicWalk q g dest s t u v (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+22+Deep.price n k p) ∧ Book A c L u v ∧
      Deep.Plan s j n k p ∧ Deep.Outcome h s u j n k p ∧ Deep.Outcome h t v j n k p := by
  obtain ⟨u,v,p,walk,plan,x,y⟩ := Deep.pendingPublic q dest l r lo (a.agree (Nat.le_of_lt lo) hi draw k) g
  exact ⟨u,v,p,walk,a.scan (Nat.le_of_lt lo) hi x y,plan,x,y⟩

#print axioms Book.publicFresh
#print axioms Book.publicSuspended
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
