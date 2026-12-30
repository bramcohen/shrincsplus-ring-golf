import SignLogUpperStartup2752

/-! See SignLogUpperCarry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower resultPC)
open Attached.Route (Request cursor depth row Fields shift)
open Attached.Route.LowerCall (parent Preserved Safe)
open Alias29.U2752.LogHeap.Logical (Inputs Heap H₀ links_zero shape_zero)
open Alias29.U2752.LogHeap.Logical.Traverse (treeNumber judgeIndex OffersAt together FinishAt Won)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.LogRows (upperDigits digit upper_bound digit_bound)
open Uniform2752.CountScreen (newCT)
open Issue (Prefix)
open Retry.A5 (CallSide chosenAt)
open LowerLeaf (seedWords)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
variable {l : Layer} {p : Place} {v s t d r b c : MachineState} {h g : Hash} {y : ℕ}

open Alias29.Contest (extend)
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Alias29.Shortage (Ans)
open Uniform2752.GiveUp
open LogRows (Header drawSplit Reached)
open LogRows.Orders (Root pack)
open LogRows.Orders.UpperModel (Atom number)
open Alias29.U2752.LogHeap.Logical (Source)
open Alias29.U2752.LogHeap.Logical.Upper (Catalog line load model_lists fixed_inputs raw_agree request_order)
open InstalledRows (raw HTReady UpperAt upper_read)
variable {sk : SecretKey} {m : Message} {sa : Salt} {a : BitVec 256}
    {pair : Node × Node} {D : Finset Query} {i : Fin 4} {u : D → Ans}

theorem ready_of_order (paths : LaunchSupply sk m)
    (top : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (eq : i = rowIndex l) (same : evalWithAnswerFn g (launch sk m) =
      evalWithAnswerFn h (launch sk m)) (c : Fin (newCT i.val))
    (word : ∀ t, RowEntry (basePlace p l) l (evalWithAnswerFn h (launch sk m))
      (rowTarget sk m sa a h p l) t → (t.getMem 0x18f0).toNat = c.val)
    (I : Inputs) (src : ∀ o v z : MachineState,
      seedWords o = seedWords (evalWithAnswerFn h (launch sk m)) →
      o.getReg .x11 = BitVec.ofNat 64 (treeNumber (basePlace p l) l) →
      LowerFrames.Leaf l (resultPC l) o v → Leaf.Built l (rowHash p l g) v z → Source l I z)
    (r : Root) (lists : ∃ M, Catalog l I (rowHash p l g) M ∧
      r.order i <+: (line l M 1).allPairs.map pack) :
    HTReady i p sk m sa a g h c (r.order i) := by
  subst i
  obtain ⟨M,cat,order⟩ := lists
  refine ⟨l,rfl,?_⟩
  rw [same]
  obtain ⟨tree,ready⟩ := paths h pair top
  apply row_prepared_of_ready (p := p) ready
  intro t entry
  have req : Req (evalWithAnswerFn h (launch sk m)) (basePlace p l) l t := entry.1
  apply request_order (p := p) req (word t entry) (fits_credit r l)
  intro v z lead built
  exact ⟨I,M,src t v z (seed_eq req) (index_eq req) lead built,cat,order⟩

theorem row_index (l : Layer) : LogRows.Orders.UpperModel.index (layerNumber l) = rowIndex l := by
  cases l <;> rfl

theorem read_projection (l : Layer) (p : Place) (g : Hash) :
    rowHash p l g = Uniform2752.Asked.projected
      (permitted (LogRows.addr (LogRows.Orders.UpperModel.index (layerNumber l)).val p)) g := by
  cases l <;> rfl

#print axioms ready_of_order
#print axioms row_index
#print axioms read_projection
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
