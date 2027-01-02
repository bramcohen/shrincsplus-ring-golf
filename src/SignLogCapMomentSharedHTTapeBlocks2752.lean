import SignLogCapMomentBuilderQueryCut2752
import SignLogCapMomentTapeCharge2752
import SignLogHeapSearchOffer2752

/-! Exact block charge of the classified lower-row tape.
See docs/reduction/SharedHTTapeBlocks2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Signer.Scan.Attached (Layer treePC resultPC)
open SignerLog.Scan.TargetStages.Retry.A5 (Paid Entry Builder LowerPacketSplit)
open Alias29.U2752.LogHeap.Logical.Traverse (HeapRows sum_ones)
open Uniform2752.Reuse.Mask (Addr)
open Alias29.U2752.MaskClasses (row2752 kindRow htOfKind offerAddr2752 placeOf)
open Alias29.U2752.PacketClassifier (classifyQuery)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Uniform2752.Asked (calls)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- The installed classifier assigns a row label only to a one-block packet. -/
theorem row_packet_one_block {q : Query} {a : Addr} (row : row2752 q = some a) : q.blocks = 1 := by
  have zero : q.1 = 0 := by
    by_contra nonzero
    by_cases framed : (frame q).isSome = true
    · simp [row2752,kindRow,classifyQuery,htOfKind,offerAddr2752,OfferClass.offerOf,framed,placeOf] at row
    · simp [row2752,kindRow,classifyQuery,htOfKind,offerAddr2752,OfferClass.offerOf,framed,nonzero,placeOf] at row
  simp only [Query.blocks,zero,Nat.zero_add]

private theorem builder_packets_one_block {h : Hash} {l : Layer} {s t : MachineState}
    {qs : List Query} (b : Builder h l s t qs)
    (pc : s.pc = treePC l) (sp : s.getReg .x2 = 0x18d0) (link : s.getReg .x1 = resultPC l) :
    ∀ q ∈ qs, q.blocks = 1 := by
  obtain ⟨u,entryRun,entry⟩ := LowerFrames.entry pc
  rw [link] at entry
  have inside : Direct.inside SignerLog.Scan.PathWindow.entries s.pc := by rw [pc]; cases l <;> decide
  obtain ⟨_,empty⟩ := SignerLog.Scan.PathWindow.ordinary_entry h l inside entryRun
  have leafPC : u.pc = LowerLeaf.base l := by rw [entry.pc]; cases l <;> rfl
  have stack := (entry.kept .x2 (by decide)).trans sp
  obtain ⟨_,rs,_,_,_,leafPath,trace,len,_,_,_,_⟩ := SignerLog.Leaf.build_prefix h leafPC stack
  obtain ⟨_,_,builderPath,_⟩ := b.path
  have eq := LowerLeaf.traceLength builderPath (empty.trans leafPath) (b.length.trans len.symm)
  rw [eq]
  exact trace.one

/-- Charge the builder and search lists supplied by the same report witness. -/
theorem lower_packet_blocks {paid : Paid} {d w u s t : MachineState} {l : Layer} {y : ℕ}
    {h : Hash} {pre search : List Query} (entry : Entry paid d w l y u s)
    (builder : Builder h l s t pre) (rows : HeapRows paid.p l search) :
    listBlocks (pre ++ search) = LowerLeaf.All.blocks l + search.length := by
  have first : ∀ q ∈ pre, q.blocks = 1 := builder_packets_one_block builder entry.req.pc entry.req.base entry.req.link
  have rest : ∀ q ∈ search, q.blocks = 1 := fun q mem => row_packet_one_block (rows q mem).2
  rw [listBlocks_append]
  change (pre.map Query.blocks).sum + (search.map Query.blocks).sum = _
  rw [sum_ones first,sum_ones rest,builder.length]

/-- The full classified tape charges the fixed builder count and every search request. -/
theorem lower_packet_split_charge {paid : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    {h : Hash} {qs : List Query} (entry : Entry paid d w l y u s)
    (split : LowerPacketSplit paid l s h qs) :
    ∃ pre search : List Query, qs = pre ++ search ∧ pre.length = LowerLeaf.All.blocks l ∧
      listBlocks qs = LowerLeaf.All.blocks l + search.length := by
  obtain ⟨t,pre,search,eq,builder,_,rows⟩ := split
  refine ⟨pre,search,eq,builder.length,?_⟩
  rw [eq]
  exact lower_packet_blocks entry builder rows

/-- A classified native stop gives a block bound at the first scheduled stop. -/
theorem first_after_lower_packet_charge {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {X St : Type} (run : X → ℕ → St) (stop : ℕ → St → Prop) (g : X) {a k : ℕ}
    {paid : Paid} {d w u : MachineState} {l : Layer} {y : ℕ} {qs : List Query}
    (live : runOpen sub sk x a) (entry : Entry paid d w l y u (runState sub sk x a))
    (requests : calls (hashOf x) (execute image k (runState sub sk x a)) = qs)
    (split : LowerPacketSplit paid l (runState sub sk x a) (hashOf x) qs)
    (ends : stop (a+k) (run g (a+k))) :
    ∃ pre search : List Query, qs = pre ++ search ∧ pre.length = LowerLeaf.All.blocks l ∧
      runBlocks sub sk x (Chain.firstAfter run stop a g) - runBlocks sub sk x a ≤
        LowerLeaf.All.blocks l + search.length := by
  obtain ⟨pre,search,eq,len,charge⟩ := lower_packet_split_charge entry split
  have bound := first_after_tape_charge_le sk x run stop g live requests ends
  rw [charge] at bound
  exact ⟨pre,search,eq,len,bound⟩

#print axioms row_packet_one_block
#print axioms lower_packet_blocks
#print axioms lower_packet_split_charge
#print axioms first_after_lower_packet_charge

end
end Alias29.U2752.LogCap.Price
