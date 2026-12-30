import SignLogCapChildPrefix2752
import SignLogCapChildAfter2752

/-! See docs/reduction/SignLogCapChildSuccessorBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree Entry)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {s t u w entry : MachineState} {P Q : Word → Prop} {l : Tree} {p : Place}
  {c : Fin (newCT 0)} {b : Bool} {j i n H : Nat} {x d : Word} {y : RowLabel}
  {L : Layout H} {count depth modulus : Nat → Nat} {value : Nat → Nat → RowLabel}

open Layout (bump)

theorem wideInsertion (call : Insertion (L.used count) l p c b j y s) :
    Insertion L.occupiedSpace l p c b j y s :=
  ⟨call.pc,call.node,call.near,call.root,call.mode,call.left,call.index,call.clear,
    call.ctrl,call.address,call.key,call.reg,call.data,call.tag,call.tree,call.area.weaken L.used_sub⟩

theorem rootSlot (call : Insertion P l p c b j y s) (pool : Pool P)
    (addr : s.getReg .x8 = x) (held : Held P s n x) : SlotData P s n 128 x y := by
  have data := call.data
  have tag := call.tag
  rw [addr] at data tag
  refine ⟨held,data,?_⟩
  have e := pool.entry x held.2.1.root
  have align : x.toNat % 8 = 0 := by unfold Entry at e; omega
  rw [TopSeek.label,TopSeek.word_eq_getWord32 align]
  change (Append.pointer s (x+24)).toNat = _
  rw [tag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (rowTag 0 y).isLt; omega)]
  change y.val % 2^120 % 128 = _
  exact Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2^120)

theorem bumpData (filled : L.Filled count depth modulus value s)
    (lo : 2 ≤ i) (room : count i < L.cap i)
    (pos : (TopHash.slot s).toNat = L.slot i (count i))
    (small : (s.getReg .x4).toNat < 0x104000)
    (same : PairMemory s t) (frame : OccupiedFrame (L.used count) s t)
    {g : Hash} (ok : CacheOK g entry t) (choices : Signer.OwnerMenu.Choices entry)
    (fr : Frozen entry t) (call : Insertion (L.used (bump count i)) l p c b j y t)
    (addr : t.getReg .x8 = TopHash.slot s)
    (held : Held (L.used (bump count i)) t n (TopHash.slot s))
    (label : value i (count i) = y) (height : n = depth i) (cap : modulus i = 128) :
    L.Filled (bump count i) depth modulus value t := by
  have writes : ExtensionMemory s t (TopHash.slot s) :=
    fun z high _ away => same.mem z (.inr (by omega)) away
  apply filled.extend lo room pos writes small frame ok choices fr
  rw [label,← height,cap]
  exact rootSlot call (L.used_pool _) addr held

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
