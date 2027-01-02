import SignLogA5Restart2752

/-! The next paired scan on the unvisited suffix. See SignLogA5BucketLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.Heap.Seek (HeapKept)
open Stores.Owner.LogRows (scanning OffCursor)
open Stores.OwnerOffer (Tree regs count)
open Stores.OwnerOffer.Callback (Done Resume)
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (selected)
open PathWire (Occupied)
open TopSeek (field side)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

structure Lane (d : Height) (s : MachineState) : Prop where
  caller : ScanCaller d s
  row : RowData s
  step : s.getReg .x13 = field s 24
  bit : s.getReg .x14 = side (field s 24)

structure BucketState (d : Height) (c : ℕ → ℕ) (s t : MachineState)
    (xs : List Word) (q : Word) : Prop where
  inv : PairedInventory d c s t
  left : Lane d s
  right : Lane d t
  first : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q
  second : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q
  drawn : Occupied d c s (s.getReg .x20)
  live : ∀ p ∈ xs, Occupied d c s p
  source : t.getReg .x20 = s.getReg .x20
  step : field t 24 = field s 24
  twins : t.getReg .x26 = s.getReg .x26
  more : count s ≠ 0

variable {s t u v i j : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word}
  {p q : Word} {h : Hash} {place : Place} {a b : BitVec 256}

theorem Restart.lane (z : Restart d s i p xs q) (l : Lane d s)
    (e : Stores.OwnerOffer.Entry (s.getReg .x20)) :
    Lane d (reload d i) ∧ Chain (reload d i) (Alias29.U2752.LogHeads.Scan.selected (reload d i)) xs q := by
  obtain ⟨caller,chain⟩ := z.next e
  have high : 0x101080 ≤ (TopSeek.draw i).toNat := by rw [z.drawEq]; exact l.row.high
  exact ⟨⟨caller,⟨z.active.paid,z.active.supplier,z.active.opposite,high,rfl⟩,rfl,rfl⟩,chain⟩

theorem resumedPositive {l : Tree} (done : Done l s i a) (go : Resume l s i) : count i ≠ 0 := by
  have ne : i.pc ≠ l.link := by
    rw [go.pc]; split <;> cases l <;> decide
  cases done.exit with
  | stop _ back => exact False.elim (ne back.1)
  | last _ _ back => exact False.elim (ne back.1)
  | veto _ _ back => exact False.elim (ne back.1)
  | select _ _ back _ => exact False.elim (ne back.1)
  | resume _ more _ => rw [done.debit]; exact more

theorem BucketState.nextWithStepDry (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    field (reload d i) 24 = field s 24 ∧
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    Dry h i (reload d i) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  have root := st.left.caller.scan.root
  have off : OffCursor s u ∧ OffCursor t v := scan.out.off root
  obtain ⟨_,_,lu,rv⟩ := scan.out.next p xs rfl
  have lmem : u.mem = (s.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at lu
    exact lu
  have rmem : v.mem = (t.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning d s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at rv
    exact rv
  obtain ⟨lp,rp,lc,rc⟩ := scan.tail p xs rfl
  have entry := (st.live p (by simp)).entry st.inv.left
  have used : ∀ y ∈ xs, Stores.OwnerOffer.Entry y :=
    fun y hy => (st.live y (by simp [hy])).entry st.inv.left
  have first := restart st.left.caller st.left.row scan.out.left off.1 lmem entry used lc lp dl gl
  have second := restart st.right.caller st.right.row scan.out.right off.2 rmem entry used rc rp dr gr
  have supplier := st.drawn.entry st.inv.left
  obtain ⟨l,chain⟩ := first.lane st.left supplier
  obtain ⟨r,other⟩ := second.lane st.right (by rw [st.source]; exact supplier)
  have left : HeapKept u (reload d i) := callbackHeap dl
  have right : HeapKept v (reload d j) := callbackHeap dr
  have src : (reload d i).getReg .x20 = s.getReg .x20 := first.source
  have src' : (reload d j).getReg .x20 = t.getReg .x20 := second.source
  refine ⟨first.step,walk h place first.active second.active,first.active.dry h,src,keepInventory left right scan.frames,l,r,chain,other,
    ?_,?_,src'.trans (st.source.trans src.symm),second.step.trans (st.step.trans first.step.symm),
    second.twins.trans (st.twins.trans first.twins.symm),resumedPositive dl gl⟩
  · rw [src]
    exact (keepOccupied left).mpr (cursorLive off.1 st.drawn)
  · exact fun x hx => (keepOccupied left).mpr (scan.live x (by simp [hx]))

theorem BucketState.nextWithStep (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    field (reload d i) 24 = field s 24 ∧
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  obtain ⟨field,walk,_,rest⟩ := st.nextWithStepDry scan dl dr gl gr
  exact ⟨field,walk,rest⟩

theorem BucketState.nextWithSource (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    (reload d i).getReg .x20 = s.getReg .x20 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  exact (st.nextWithStep scan dl dr gl gr).2

theorem BucketState.next (st : BucketState d c s t (p::xs) q)
    (scan : RootScan h place d c s t u v (p::xs) q)
    (dl : Done (rootTree d) (atOffer d u) i a) (dr : Done (rootTree d) (atOffer d v) j b)
    (gl : Resume (rootTree d) (atOffer d u) i) (gr : Resume (rootTree d) (atOffer d v) j) :
    OwnerWalk h place i j (reload d i) (reload d j) 19 ∧
    BucketState d c (reload d i) (reload d j) xs q := by
  obtain ⟨walk,_,state⟩ := st.nextWithSource scan dl dr gl gr
  exact ⟨walk,state⟩

#print axioms BucketState.nextWithStep
#print axioms BucketState.nextWithSource
#print axioms Restart.lane
#print axioms resumedPositive
#print axioms BucketState.next
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Reload
