import SignLogCapChildOpening2752
import SignLogCapMenuComplete2752
import SignLogCapCarried2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Scan Scan.Stores OwnerTip
open LogHeads.Bucket.Site
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded limbs payload_bound)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {s u t entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

def Choices (s : MachineState) :=
  ∀ j d, (OwnerCodec.bytes (Reveal.lowerValue s (OwnerFinish.bank j d))).toNat < 2^121 * 131

theorem Choices.move (c : Choices entry) (fr : Frozen entry t) : Choices t := by
  intro j d
  have span : 0x800000 ≤ (OwnerFinish.bank j d).toNat ∧
      (OwnerFinish.bank j d).toNat + 16 < 2^64 := by
    rw [OwnerFinish.bank,Reveal.atN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have same : Reveal.lowerValue t (OwnerFinish.bank j d) =
      Reveal.lowerValue entry (OwnerFinish.bank j d) := by
    unfold Reveal.lowerValue
    rw [fr _ (.inr (.inr span.1)),fr _ (.inr (.inr ?_)),fr _ (.inr (.inr ?_))]
    all_goals
      have h8 : (8 : Word).toNat = 8 := rfl
      have h16 : (16 : Word).toNat = 16 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)]
      omega
  rw [same]
  exact c j d

theorem Result.frozen (r : Result q s u t p f a n) (e : Entry s p f a n)
    (fr : Frozen entry s) : Frozen entry t := by
  intro z hz
  have lo := e.frame_lo
  have hi := e.room
  have sep := e.apart
  have start := e.list_lo
  have stop := e.list_hi
  have own := e.owner
  refine (r.frame z ?_ (by omega) (by omega) ?_).trans (fr z hz)
  · unfold Outside MenuMiss.Safe MenuMiss.menu
    omega
  · intro i eq
    have range := search_found eq
    omega

theorem Result.leaf (r : Result q s u t p f a n) (e : Entry s p f a n)
    (fr : Frozen entry s) (c : Choices entry) (act : (args s f a n).owner.toNat < 2^(entry.getMem 4376).toNat)
    (cache : CacheOK q entry t)
    (flags : ∀ i, i < 2 → t.getMem (Cached.ptr (args s f a n) s i+56) ≠ 0) :
    EntryTree t 0 (args s f a n).dest := by
  let g := args s f a n
  have valid := e.valid
  have stored : LogHeads.Bucket.Record t g.dest (decoded (reply q s u f a n)) := by
    unfold LogHeads.Bucket.Record
    rw [show g = args s f a n from rfl,r.root.first,r.root.second]
    exact limbs _
  let v := t.setReg .x17 g.dest
  have ok : CacheOK q entry v := cache
  have x : v.getReg .x17 = g.dest := by simp [v,MachineState.setReg,MachineState.getReg]
  obtain ⟨links,data⟩ := ok.opening valid (Menu.Table.bounds e.table valid e.degree)
    act x r.left r.right flags (c.move (r.frozen e fr))
  exact .leaf ⟨valid.lo,valid.hi,valid.aligned⟩ (bounded_payload stored (payload_bound _)) links data

end Alias29.U2752.Signer.OwnerMenu
