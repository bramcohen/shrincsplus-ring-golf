import Uniform2752NoncePublicChild
import SignLogA5IndexedSave2752
import SignLogA5HeadWrite2752

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Lazy (record)
open Stores.Owner.Heap (headPtr PairedInventory Inventory endAt limitAt)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Append (Accept loaded)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {s t : MachineState} {d : Height} {c : Nat → Nat} {j : Nat}
  {k : Fin 128} {items : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem publicWrite (h : Hash) (p : Place) (heads : HeadRoom s) (frames : PairedInventory d c s t) (child : j = 2 ∨ j = 3)
    (l : AtAppend d c s j k) (r : AtAppend d c t j k)
    (low : t.getReg .x13 = s.getReg .x13) (high : t.getReg .x15 = s.getReg .x15)
    (same : headPtr t j = headPtr s j) (room : endAt s j < limitAt s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (used : ∀ i, ∀ x ∈ items i, ∃ m, m < c j ∧ x = record s j m) (other : Hash := h) :
    ∃ u v, PublicWalk h other p s t u v 2568 ∧ HeapOnly s u ∧ HeapOnly t v ∧
      Appended (Alias29.U2752.LogHeads.Append.loaded (appending d s)) (Alias29.U2752.LogHeads.Append.loaded (appending d t)) u v (ends k) (items k) ∧
      (Accept s (items k) 256 → u.pc = d.seek+576 ∧
        Buckets u v (cells (headPtr s j))
          (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
          (fun i => if i = k then s.getReg .x8+28 else ends i)) ∧
      (¬ Accept s (items k) 256 → u.pc = d.miss ∧ Buckets u v (cells (headPtr s j)) items ends) := by
  have a := at_candidates frames child l r low high (used k)
  have right := table.right k
  rw [← same] at right
  obtain ⟨u,v,i,m,left,right,li,mr,out,yes,no⟩ := both_appends l.pc r.pc
    (l.indexed frames.left child (table.left k)) (r.indexed frames.right child right) a
  let x := Alias29.U2752.LogHeads.Append.loaded (appending d s)
  let y := Alias29.U2752.LogHeads.Append.loaded (appending d t)
  have b : Buckets x y (cells (headPtr x j)) items ends :=
    ⟨fun i => (table.left i).keep (t := x) rfl,
      fun i => (table.right i).keep (t := y) rfl,table.apart⟩
  have next : Candidates x y (items k) := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  have inv : Inventory d x c := frames.left.kept rfl
  have size : 1 < d.count := by cases d <;> decide
  have occupied : ∀ z ∈ items k, PathWire.Occupied d c s z := by
    intro z hz
    obtain ⟨r,lt,eq⟩ := used k z hz
    exact ⟨j,r,by omega,by omega,lt,eq⟩
  have addr := heads.link frames.left child (table.left k) occupied
  have stores : HeapOnly s u ∧ HeapOnly t v := by
    by_cases ok : Accept s (items k) 256
    · obtain ⟨w,lu,rv⟩ := out.saved ok
      exact ⟨HeapOnly.store (w := w) addr lu,HeapOnly.store (w := w) addr rv⟩
    · obtain ⟨lu,rv⟩ := out.miss ok
      exact ⟨fun q _ => congrFun lu q,fun q _ => congrFun rv q⟩
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    by_cases ok : Accept s (items k) 256
    · rw [yes ok]; cases d <;> decide
    · rw [no ok]; cases d <;> decide
  have walk := PublicWalk.ordinary h other p stores.1.stable stores.2.stable
    left right li mr outside out.pc
  refine ⟨u,v,walk,stores.1,stores.2,out,?_,?_⟩
  · intro ok
    exact ⟨yes ok,b.accepted (inv.cells j (by omega) (by omega)) room used l.addr l.zero r.zero
      next out ok⟩
  · intro bad
    exact ⟨no bad,b.miss out bad⟩

#print axioms publicWrite
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (committed appending Tagged)
open Stores.Owner.Heap (Active)
open Alias29.U2752.LogHeads.Append (loaded Outcome clobber)
variable {a : BitVec 256} {z : BitVec 32} {b : MachineState}

open Stores.Owner.LogRows (Appended)
open Alias29.U2752.LogHeads.Append (Accept)
variable {d e g : MachineState} {L : Finset (Slot h)} {r : ℕ}

theorem StagedFor.publicAccepted {D : MenuRelation} [MenuMoves D] (st : StagedFor D h A c L p j b d s t a) (oracle : Hash)
    (l : MatchedRow h A c e b j n k r) (m : MatchedRow h A c g d j n k r)
    (draw : Drawn c j n) (heads : HeadRoom s) (dir : Directory A c s t)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x) (keys : Keyed s items) (one : HeapOnly s u) (two : HeapOnly t v)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending h s)) (Alias29.U2752.LogHeads.Append.loaded (appending h t)) u v
      (ends (childTag a)) (items (childTag a))) (ok : Accept s (items (childTag a)) 256)
    (pc : u.pc = h.seek+576)
    (changed : Buckets u v (cells (headPtr s j))
      (fun i => if i = childTag a then items (childTag a) ++ [s.getReg .x8] else items i)
      (fun i => if i = childTag a then s.getReg .x8+28 else ends i)) (other : Hash := oracle) :
    PublicWalk oracle other p u v (committed h u) (committed h v) 3 ∧
    (∃ q val, Terminal h A c s j q ∧ Linked h s (committed h u) j q val) ∧
    IndexedPairFor D h A c L p b d (committed h u) (committed h v) j n (k+r+1) := by
  have child := st.left.child
  have size : 3 < h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have bound : j < 128 := by omega
  have left := saveAfter st.first bound out.left one
    (st.left.active (l.active hi)).pass st.left.roomAfter pc
  have right := saveAfter st.second bound out.right two
    (st.right.active (m.active hi)).pass st.right.roomAfter (out.pc.trans pc)
  have space := l.space.update st.left.unchanged
  have lay := st.sound.book.left
  have term := terminal lay space child st.left.roomAfter (table.left (childTag a))
    (fun x hx => (live _ x hx).index lay child)
  obtain ⟨val,lu,rv⟩ := out.saved ok
  have f := st.left.finish (z := val) one left out.left lu
  have g' := st.right.finish (z := val) two right out.right rv
  obtain ⟨sound,ctx⟩ := st.commit term f.link g'.link
  have fresh : Stores.Owner.LogRows.rootTag (s.getMem (s.getReg .x8)) = childTag a := by
    have addr : s.getReg .x8 = TopHash.slot b := st.left.fresh.record
    rw [addr,st.left.fields.1.lo]
    all_goals rfl
  have preserve (k : ℕ) (other : k = 2 ∨ k = 3) (x : Word)
      (atX : At A (bump c j 1) k x) : u.getMem x = s.getMem x := by
    obtain ⟨i,lt,rfl⟩ := atX
    obtain ⟨_,min,_,max⟩ := sound.book.left.span (j := k) (by omega) (by omega) lt
    rw [← saveAway left bound (w (A k+32*i)) (by rw [small (by omega)]; exact min)]
    exact f.link.written.full min max (term.clear (k := k) (by omega) (by omega) lt) 0 (.inl rfl)
  have tables := dir.insert space lay child st.first table live keys fresh preserve one out changed
  refine ⟨PublicWalk.ordinary oracle other p (commitStable left bound) (commitStable right bound)
    (commitSteps left bound) (commitSteps right bound) le_rfl le_rfl ?_ rfl,
    ⟨_,_,term,f.link⟩,f.resume term l draw sound.book.left.inv,g'.resume term m draw sound.book.right.inv,
    sound,ctx,tables.afterSave child (one.inventory lay.inv) left right sound.book.left,
    headUpdate heads f.link.update,?_⟩
  · change ¬ Direct.inside Issue.OwnerExit.windows (h.seek+72)
    cases h <;> decide
  · exact (g'.regs _ (by decide)).trans (st.twins.trans (f.regs _ (by decide)).symm)

#print axioms StagedFor.publicAccepted
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
