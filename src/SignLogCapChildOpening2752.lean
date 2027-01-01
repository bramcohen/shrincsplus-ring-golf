import SignLogCapChildMark2752
import SignMenuSelectedHalf
import SignHeadSources

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan
open Signer.Scan.Stores.Cached (Args Valid)
open Signer.Scan.Stores.Menu (Bounds)
open Signer.MenuMiss (nonce quarter_cell)
open Reveal.Opening (Row half quarter record)
open Attached.Route.HeadTrail (Opening)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {q : Hash} {entry s t : MachineState} {g : Args}

theorem CacheOK.nonceBound (ok : CacheOK q entry t) {o : Fin 64} {i j : Fin 2} {n : Fin 5}
    (act : o.val < 2^(entry.getMem 4376).toNat) (live : (Key.quarterKey o i j n).live t) :
    (t.getWord32 (Signer.MenuMiss.quarter o i j n + 48)).toNat < 5 := by
  have eq := quarter_word32 (quarter_cell o.isLt i.isLt j.isLt n.isLt) t false
  rw [if_neg (by decide : ¬ false = true),add_zero] at eq
  have low : t.getWord32 (Signer.MenuMiss.quarter o i j n + 48) =
      (Signer.MenuMiss.w n).truncate 32 := eq.trans (ok (.quarterKey o i j n) act live).2
  rw [low,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,Signer.MenuMiss.w,BitVec.toNat_ofNat]
  omega

theorem CacheOK.opening (ok : CacheOK q entry t) (v : Signer.Scan.Stores.Cached.Valid g) (bounds : Bounds g s) (act : g.owner.toNat < 2^(entry.getMem 4376).toNat)
    (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Stores.Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Stores.Cached.ptr g s 1).truncate 32)
    (flags : ∀ i, i < 2 → t.getMem (Stores.Cached.ptr g s i+56) ≠ 0)
    (choices : ∀ j d, (OwnerCodec.bytes (Reveal.lowerValue t (OwnerFinish.bank j d))).toNat <
      2^121 * 131) :
    PathWire.MenuLinks t ∧ Opening t := by
  let o : Fin 64 := ⟨_,v.owner⟩
  let index (i : Fin 2) : Fin 25 := ⟨_,bounds.half_index i i.isLt⟩
  have ready (i : Fin 2) : (Key.halfKey o i (index i)).live t := by
    have h := flags i i.isLt
    rw [Stores.Menu.ptr_half v i.isLt] at h
    exact h
  let i : Fin 2 := ⟨if Row.half.side t then 1 else 0,by split <;> decide⟩
  have selected : half t = Signer.MenuMiss.half o i (index i) :=
    Stores.Menu.half_selected v bounds hx hl hr
  have links := (ok (.halfKey o i (index i)) act (ready i)).2
  simp only [Key.linked] at links
  have nn (j : Nat) (hj : j < 2) : nonce entry (index i) j < 5 :=
    (links.2 ⟨j,hj⟩).1
  refine ⟨PathWire.MenuLinks.of_links v bounds hx hl hr o.isLt i.isLt
    (index i).isLt nn links.1 selected,?_,?_,?_,choices⟩
  · rw [Row.sibling,Stores.Menu.half_child_links v bounds hx hl hr]
    let b : Fin 2 := ⟨if !Row.half.side t then 1 else 0,by split <;> decide⟩
    rw [Stores.Menu.ptr_half v b.isLt]
    have mark := ok.mark (key := .halfKey o b (index b)) act (ready b)
    rw [Key.addr] at mark
    exact mark
  · rw [Row.sibling,selected,quarter_child_points o.isLt i.isLt (index i).isLt nn links.1]
    let j : Fin 2 := ⟨if !Row.quarter.side t then 1 else 0,by split <;> decide⟩
    have mark := ok.mark (key := .quarterKey o i j ⟨_,(links.2 j).1⟩) act (links.2 j).2
    rw [Key.addr] at mark
    exact mark
  · rw [quarter,Row.chosen,selected,quarter_child_points o.isLt i.isLt (index i).isLt nn links.1]
    let j : Fin 2 := ⟨if Row.quarter.side t then 1 else 0,by split <;> decide⟩
    exact ok.nonceBound (o := o) (i := i) (j := j) (n := ⟨_,(links.2 j).1⟩) act (links.2 j).2

#print axioms CacheOK.opening
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
