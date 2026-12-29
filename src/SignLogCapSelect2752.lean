import SignLogCapRead2752

/-! See docs/reduction/SignLogCapSelect2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.OwnerOffer (Entry Pair regs Tree query)
open Stores.OwnerOffer.Callback (status)
open PathWire (profile ownerRow observed owner)
open OwnerCodec (tip)
open LogCap.OwnerPass (Context Selection)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Contest.SaltWire (Salt)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {p : Place} {a : BitVec 256}

theorem Fixed.selection (fixed : Fixed s t) (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) (pair : Pair (regs t))
    (sourceData : Selection p a s) : Selection p a t := by
  let k := profile p
  let r := ownerRow a k
  have initial : Pair (regs s) := by
    change Entry (s.getReg .x17) ∧ Entry (s.getReg .x18)
    rw [← left,← right]
    exact pair
  obtain ⟨links,menu,siblings,data⟩ := sourceData
  have cells := fixed.cells left right links initial
  have kept : Fixed (tip r (observed k r s) s) (tip r (observed k r t) t) :=
    fun q hq => fixed q hq
  have root : (tip r (observed k r t) t).getReg .x17 =
      (tip r (observed k r s) s).getReg .x17 := by
    change OwnerPath.chosen r 0 (observed k r t) = OwnerPath.chosen r 0 (observed k r s)
    rw [cells.pairs]
  have e : Entry ((tip r (observed k r s) s).getReg .x17) :=
    (links.both initial (j := 0) (Nat.zero_le _)).1
  obtain ⟨same,opens⟩ := kept.opening root e menu data
  refine ⟨cells.linked links,same,?_,opens⟩
  intro q hq
  rw [cells.nodes q hq]
  exact siblings q hq

def pairState (s : MachineState) (w : Word × Word) :=
  (s.setReg .x17 w.1).setReg .x18 w.2

variable {h : Hash} {b : Bool} {y : RowLabel} {d : Word} {l : Tree}
    {ps : List Word} {xs : List RowLabel} {c : Fin (newCT 0)} {sa : Salt}

theorem selects_of_partners (ptr : s.getReg .x20 = source s) (ctx : Context p a sa s)
    (all : ∀ q ∈ ps, Selection p a (pairState s (ordered b q (s.getReg .x20)))) :
    Selects h l p c b y d s ps xs (fun u => Context p a sa u ∧
      (status u (h (query u)) = 1 → Selection p a u)) := by
  intro w qs x ys seen scan frame u go kept
  have rem := seen.remaining ptr
  have step := go.fixed frame.node
  have fixed : Fixed s u := fun q hq => (step q hq).trans (rem.fixed q hq)
  refine ⟨ctx.move fixed.inputs,?_⟩
  intro _
  obtain ⟨q,tail,eq,_,pair,_⟩ := go.rest
  rw [rem.current] at pair
  have member := rem.subset q (by rw [eq]; exact List.mem_cons_self ..)
  have transfer : Fixed (pairState s (ordered b q (s.getReg .x20))) u :=
    fun addr ok => fixed addr ok
  exact transfer.selection (congrArg Prod.fst pair) (congrArg Prod.snd pair)
    kept.ready.valid (all q member)

end Alias29.U2752.LogHeads.Bucket.Site
