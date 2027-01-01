import SignLogCapNewTag2752

/-! See docs/reduction/SignLogCapOwnerAppend2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {s : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt : Word} {ps qs : Fin 128 → List Word}
    {ends other : Fin 128 → Word} {j : Nat} {k : Fin 128} {y : RowLabel}

theorem Planted.append (a : Planted P l p s b (xs.take j) base ps ends)
    (opp : Planted P l p s (!b) ys alt qs other) (pool : Pool P) (h : Hash)
    (fresh : NewEntry (rowTag 0) xs j y) (key : k = rowTag 0 y)
    (pc : s.pc = (Site.owner l).insertPC) (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (near : Append.parent s = s.getReg .x6) (lazy : s.getReg .x7 = 0)
    (index : s.getReg .x16 = BitVec.ofNat 64 k.val)
    (reg : Encodes y (s.getReg .x13) (s.getReg .x15))
    (pend : Append.Pending s (ends k) (s.getReg .x8))
    (data : Record s (s.getReg .x8) y)
    (tag : Append.pointer s (s.getReg .x8+24) = BitVec.ofNat 64 k.val)
    (tree : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8))
    (area : Allocated P s (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8))
    (space : ∀ i, ends i ≠ s.getReg .x8+28) (distinct : ∀ i, ends k ≠ other i) :
    ∃ t n, Prefix image h ownerStop s ((Site.owner l).returned t) n ∧ n ≤ 2571 ∧
      Inserted (.owner l) s t (ends k) ∧
      let u := raised ((Site.owner l).returned t)
      Planted P l p u b (xs.take (j+1)) base (added ps k (s.getReg .x8))
        (moved ends k (s.getReg .x8)) ∧
      Planted P l p u (!b) ys alt qs other ∧
      EntryTree u (top (Signer.Scan.PathWire.owner (profile p))) (s.getReg .x8) ∧
      Record u (s.getReg .x8) y ∧
      Append.pointer u (s.getReg .x8+24) = BitVec.ofNat 64 k.val := by
  have ptr : Append.bucket s = head base k := by
    rw [Append.bucket,node,a.ptr,index]
    rfl
  have low : (alignToDword (s.getReg .x4+4)).toNat < (Site.owner l).floorAddr := by
    rw [node]
    cases l <;> cases b <;> decide
  have e := pool.entry _ area.root
  have room : Room (Site.owner l).floorAddr (s.getReg .x8) :=
    ⟨e.1,e.2.1.trans (by decide)⟩
  have cell := a.cells k
  have apart : ∀ i, ∀ w ∈ ps i ++ [s.getReg .x8], Separate (ends k) w := by
    intro i w hw
    apply pool.disjoint cell
    rcases List.mem_append.mp hw with old|last
    · exact (a.trees i w old).2.root
    · rw [List.mem_singleton.mp last]
      exact area.root
  obtain ⟨t,n,path,bound,ins,left,right⟩ := a.bank.dual opp.bank h pc
    (by rw [node]; exact child_span _ _) near lazy low ptr key fresh.fresh
    (by rw [key]; exact fresh.cap) reg pend data room space apart distinct
    (fun i w hw => pool.disjoint cell (opp.trees i w hw).2.root)
  obtain ⟨bank,peer⟩ := a.replant opp pool node ins tree area left right
  obtain ⟨record,label⟩ := ins.newTag pool cell area.root pend.apart node data
  rw [← fresh.append] at bank
  exact ⟨t,n,path,bound,ins,bank,peer,((ins.treeFrame pool cell node).move tree area).1,
    record,label.trans tag⟩

end Alias29.U2752.LogHeads.Bucket.Site
