import SignLogCapChildBankArrival2752
import SignLogCapChildCounted2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Root cut and continuation".
See also docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.OwnerPath (top)
open Signer.Scan.PathWire (profile)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open OwnerMatched (request)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
open LogCap.OwnerPass (Context)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {H i r j d n m reserve : Nat} {count : Nat → Nat} {L : Layout H}
    {start entry s : MachineState} {l : Tree} {p : Place} {b : Bool}
    {xs ys : List RowLabel} {y : RowLabel} {h : Hash} {c : Fin (newCT 0)}
    {a : BitVec 256} {sa : Salt} {X : OwnerData}
    {ps qs : Fin 128 → List Word} {ends peer : Fin 128 → Word}

theorem Layout.arrival
    (pc : s.pc = TopSeek.loc l.seek 90) (pair : TopHash.PairReady s)
    (table : HT3.Matched.Table s j 128) (root : RootPair l p c b j s)
    (ready : ChildReady s) (cache : CacheOK h entry s) (fr : Frozen entry s)
    (choices : Signer.OwnerMenu.Choices entry)
    (hi : 2 ≤ i) (ci : L.cap i = 12250) (hr : 2 ≤ r) (cr : L.cap r = 12250)
    (base : (TopHash.start s).toNat = L.base i) (occ : j = count i)
    (height : top (Signer.Scan.PathWire.owner (profile p)) = d+1)
    (left : Held (L.used count) s d (s.getReg .x17))
    (right : Held (L.used count) s d (s.getReg .x18))
    (value : decoded (h (request s)) = y)
    (fresh : NewEntry (rowTag 0) xs j y) (bound : j < 12250)
    (bank : Planted L.occupiedSpace l p s b (xs.take j) (L.limit i) ps ends)
    (other : Planted L.occupiedSpace l p s (!b) ys (L.limit r) qs peer)
    (apart : ∀ k u, ends k ≠ peer u)
    (ours : ∀ k, ∀ w ∈ ps k, Allocated (L.used count) s (d+1) w)
    (theirs : ∀ k, ∀ w ∈ qs k, Allocated (L.used count) s (d+1) w)
    (path : Prefix SignerLog.image h ownerStop start s n) (budget : n+12374+reserve ≤ m)
    (keep : ControlMemory start s) (ctx : Context p a sa start)
    (next : ∀ t, PairMemory s t → CacheOK h entry t → Frozen entry t →
      Held L.occupiedSpace t (d+1) (TopHash.slot s) → t.getReg .x8 = TopHash.slot s →
      Insertion L.occupiedSpace l p c b j y t → ChildReady t →
      ∀ u, Inserted (.owner l) t u (ends (rowTag 0 y)) →
      ∀ w, Boundary (.owner l) (raised ((Site.owner l).returned u)) w →
      Fixed (raised ((Site.owner l).returned u)) w → ChildReady w →
      ChildInsert.MenuSame (raised ((Site.owner l).returned u)) w →
      TwoBanks L.occupiedSpace l p w b (xs.take (j+1)) ys → X (ordinal b j+1) w reserve) :
    ReadyArrival h l p c a sa X (ordinal b j) b y (group (rowTag 0) (rowTag 0 y) ys) start m := by
  have room : count i < L.cap i := by omega
  have pos : (TopHash.slot s).toNat = L.slot i (count i) := by
    rw [← table.count,base,occ,Layout.slot]
  have slot : L.occupiedSpace (TopHash.slot s) := ⟨i,count i,hi,room,pos⟩
  obtain ⟨t,cut,_,call,rt,ct,ft,_,_,tree,addr,zero,same⟩ :=
    rootExtension pc pair table root ready cache fr choices (L.used_pool count)
      (L.margins hi room pos) (L.pool.entry _ slot) slot L.used_sub height left right
  rw [value] at call
  rw [← height] at ours theirs
  exact call.bankArrival same addr hi ci hr cr L.used_sub (L.unused hi room pos)
    fresh bound bank other apart ours theirs zero path cut budget keep ctx rt
    (next t same ct ft tree addr call rt)

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
