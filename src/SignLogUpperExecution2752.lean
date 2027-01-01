import SignLogUpperReady2752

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
open LogRows.Orders.UpperModel (index model)

theorem upper_layer (paths : LaunchSupply sk m)
    (top : evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (l : Layer)
    (hdr : Header D (index (layerNumber l)) p (digit p (index (layerNumber l)))
      (upperDigits p (index (layerNumber l))))
    (reach : Uniform2752.GiveUp.LogRows.Reached (index (layerNumber l)) p (S sk m sa a) (extend D ∅ u)) :
    UpperAt (k := layerNumber l) hdr one sk m sa a u := by
  let k := layerNumber l
  let ref := extend D ∅ u
  let startState := evalWithAnswerFn ref (launch sk m)
  obtain ⟨tree,ready⟩ := paths ref pair top
  rw [row_index] at reach
  have small := previous_bound (l := l) ready reach
  obtain ⟨c,word⟩ := fixed_carry startState p l (rowTarget sk m sa a ref p l) small
  obtain ⟨I,loaded,source⟩ := fixed_inputs l p (rowHash p l ref) startState _ (input_word p l)
  let carry : Fin (newCT (index k).val) :=
    ⟨c.val,by unfold k; rw [row_index]; exact c.isLt⟩
  let e := Atom.cell hdr one (load I)
  let T := Uniform2752.GiveUp.LogRows.Orders.UpperModel.model k ((number k).trans e)
  refine ⟨load I,fun _ => carry,?_⟩
  intro _T v z g good clear
  have read : ∀ x, z (e x) = rowHash p l g (x.query (load I) k p) := by
    intro x
    rw [read_projection]
    exact (upper_read hdr one (load I) u v x).symm
  have lists := model_lists (h := rowHash p l g) (z := z) loaded e read good clear
  have pos : 0 < (index k).val := Nat.zero_lt_succ _
  exact ready_of_order paths top (row_index l) (launch_eq sk m u v) carry word I
    (source (rowHash p l g) (raw_agree (l := l) pos u v)) (T.rootOf z) lists

theorem upper_execution (paths : LaunchSupply sk m)
    (top : evalWithAnswerFn (extend D ∅ u) (Top.root Top.scanFull sk) = some pair)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D) (k : Fin 3)
    (hdr : Header D (index k) p (digit p (index k)) (upperDigits p (index k)))
    (reach : Uniform2752.GiveUp.LogRows.Reached (index k) p (S sk m sa a) (extend D ∅ u)) :
    UpperAt (k := k) hdr one sk m sa a u := by
  fin_cases k
  · exact upper_layer paths top one .ht0 hdr reach
  · exact upper_layer paths top one .ht1 hdr reach
  · exact upper_layer paths top one .ht2 hdr reach

#print axioms upper_layer
#print axioms upper_execution
end Alias29.U2752.SignerLog.Scan.TargetStages.Carry
