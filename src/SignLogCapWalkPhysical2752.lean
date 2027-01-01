import SignLogCapMenuKey2752
import SignMenuSelectedHalf
import SignPathSelected

/-! Project only the two levels of links from the cache, following
SignLogCapChildOpening2752. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan
open Signer.Scan.Stores.Cached (Args Valid)
open Signer.Scan.Stores.Menu (Bounds)
open Signer.MenuMiss (nonce quarter_cell)
open Reveal.Opening (Row half quarter record)

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {q : Hash} {entry s t : MachineState} {g : Args}

theorem CacheOK.physicalLinks (ok : CacheOK q entry t) (v : Valid g) (bounds : Bounds g s)
    (act : g.owner.toNat < 2^(entry.getMem 4376).toNat)
    (hx : t.getReg .x17 = g.dest)
    (hl : t.getWord32 (g.link 0) = (Stores.Cached.ptr g s 0).truncate 32)
    (hr : t.getWord32 (g.link 1) = (Stores.Cached.ptr g s 1).truncate 32)
    (flags : ∀ i, i < 2 → t.getMem (Stores.Cached.ptr g s i+56) ≠ 0) :
    PathWire.MenuLinks t := by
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
  exact PathWire.MenuLinks.of_links v bounds hx hl hr o.isLt i.isLt
    (index i).isLt nn links.1 selected

#print axioms CacheOK.physicalLinks
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
