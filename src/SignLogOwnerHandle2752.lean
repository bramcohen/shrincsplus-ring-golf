import SignLogCapOwnerHeap2752

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.Shortage (Ans)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Digest (Place)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (status)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {ι : Type} {h : Hash} {p : Place} {sa : Salt} {a : BitVec 256}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
    {I : MachineState → ℕ → List ι → Prop} {start s : MachineState} {n b : ℕ}

def AtOffer (h : Hash) (p : Place) (a : BitVec 256) (sa : Salt) (u : MachineState) :=
  Context p a sa u ∧ (status u (h (query u)) = 1 → Selection p a u)

theorem handle (h : Hash) (p : Place) (a : BitVec 256) (sa : Salt) :
    Handle h (caller p) (AtOffer h p a sa) := by
  intro u extra pair t done hit
  obtain ⟨ctx,select⟩ := extra
  obtain ⟨links,menu,bound,data⟩ := select (done.selected_iff.mp hit).1
  exact ctx.prepared.typed pair.valid links menu bound ctx.ring data done hit

theorem Heap.isolated (walk : Heap h (caller p) c f I (AtOffer h p a sa))
    (init : I s b xs) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (size : xs.length ≤ slots s)
    (work : n+b ≤ 700000000) (credit : xs.length ≤ 1150000) :
    Prepared h c f xs start :=
  walk.prepare (handle h p a sa) init pre zero size work credit

theorem Walks.isolated (walk : Walks h p a c f I)
    (init : I s b xs) (ctx : Context p a sa s) (pre : Prefix image h ownerStop start s n)
    (zero : pad s = 0) (size : xs.length ≤ slots s)
    (work : n+b ≤ 700000000) (credit : xs.length ≤ 1150000) :
    Prepared h c f xs start :=
  ⟨caller p,_,s,n,b,walk.ordered sa,⟨init,ctx⟩,pre,zero,size,first_pass_room work credit⟩

#print axioms handle
#print axioms Heap.isolated
#print axioms Walks.isolated
end Alias29.U2752.LogCap.OwnerPass
