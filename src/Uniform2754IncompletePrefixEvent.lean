import Uniform2754IncompletePrefixShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Forest
variable {c b : ℕ} {z : Bucket q × Ticket}

def group (q t L c b : ℕ) :=
  shapes L (Secondary.height t L) (gapLimit q (t+11+Secondary.height t L)) c b

def occurs (j : Fin 44) (k : Fin 3) (L c b : ℕ) (z : Bucket q × Ticket) :=
  ∃ w, runAt j k L w z ∧ ∃ s ∈ group q (j.val+1) L c b,
    licensed w (Event.tapes k z.1) (j.val+1+11) L s

theorem occursOfSize (pos : 0 < L) (lim : L ≤ 8) (e : bySize j k L c z) :
    ∃ b, 1 ≤ b ∧ b ≤ Secondary.height (j.val+1) L ∧ occurs j k L c b z := by
  obtain ⟨w,run,xs,tr,_,low,len⟩ := e
  obtain ⟨b,lo,hi,s,mem,lic⟩ := shape (by omega : (0:ℤ) < L)
    (Secondary.width (by omega : L ≤ 36)) tr len (by omega)
  exact ⟨b,lo,hi,w,run,s,mem,lic⟩

theorem groupSub {s : Finset Spot} (mem : s ∈ group q t L c b) :
    s ⊆ slotsHere L (Secondary.height t L) :=
  mem_powerset.mp (mem_filter.mp mem).1

#print axioms occursOfSize
#print axioms groupSub
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
