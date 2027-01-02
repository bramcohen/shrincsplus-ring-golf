import SignLogA5PairSide2752

/-! Both callback entries from a common live suffix.
See SignLogA5ScanOffer2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.LogRows
open Stores.Owner.Heap (PairedInventory headPtr)
open Alias29.U2752.LogHeads (cells)
open Alias29.U2752.LogHeads.Scan (scratch)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word}
  {p q : Word} {h : Hash} {place : Place}

theorem scanFirst (h : Hash) (place : Place) {j : ℕ} {items : Fin 128 → List Word}
    {ends : Fin 128 → Word} (frames : PairedInventory d c s t)
    (l : Supply d s j p) (r : Supply d t j p) (hj : j < 128)
    (used : Occupied d c s p) (same : headPtr t j = headPtr s j)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, Occupied d c s x) :
    ∃ u v, RootScan h place d c s t u v (items (rootTag (s.getMem p))) (ends (rootTag (s.getMem p))) := by
  have e := used.entry frames.left
  obtain ⟨x,y⟩ := common_tag frames.live used l.tag r.tag l.source r.source
  let k := rootTag (s.getMem p)
  have right := table.right k
  rw [← same] at right
  exact rootScan h place frames (l.ready hj e) (r.ready hj e)
    (scan_at hj l.child l.start x (table.left k)) (scan_at hj r.child r.start y right) (live k)

structure ScanCaller (d : Height) (s : MachineState) : Prop where
  scan : AtScan d s
  parent : s.getReg .x6 = 0x101040
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = (rootTree d).link
  stack : s.getReg .x2 = 0x18d0

theorem ScanCaller.post (a : ScanCaller d s)
    (result : LogHeads.Scan.Result (scanning d s) u) (off : OffCursor s u) :
    u.getReg .x4 = u.getReg .x6 ∧ Station (rootTree d) (atOffer d u) := by
  have first : u.getReg .x4 = s.getReg .x4 := result.regs .x4 (by unfold scratch; decide)
  have second : u.getReg .x6 = s.getReg .x6 := result.regs .x6 (by unfold scratch; decide)
  exact ⟨first.trans (a.scan.root.trans (second.trans a.parent).symm),rfl,
    (result.regs .x3 (by unfold scratch; decide)).trans a.ctrl,
    (off _ (by decide)).trans a.link,(result.regs .x2 (by unfold scratch; decide)).trans a.stack⟩

theorem RootScan.offerDry (f : RootScan h place d c s t u v (p::xs) q)
    (l : ScanCaller d s) (r : ScanCaller d t) (used : Occupied d c s (s.getReg .x20))
    (pass : t.getReg .x7 = s.getReg .x7) (side : t.getReg .x14 = s.getReg .x14)
    (src : t.getReg .x20 = s.getReg .x20) (twins : t.getReg .x26 = s.getReg .x26) :
    OwnerWalk h place u v (atOffer d u) (atOffer d v) 5 ∧
    Dry h u (atOffer d u) 5 ∧ Roots d c (atOffer d u) (atOffer d v) ∧
    Station (rootTree d) (atOffer d u) ∧ Station (rootTree d) (atOffer d v) := by
  have off : OffCursor s u ∧ OffCursor t v := f.out.off l.scan.root
  obtain ⟨lu,station⟩ := l.post f.out.left off.1
  obtain ⟨rv,station'⟩ := r.post f.out.right off.2
  have pc : u.pc = d.seek+176 := f.pc.trans (if_neg (by simp))
  have unchanged (x : MachineState) : HeapOnly x (atOffer d x) := fun _ _ => rfl
  have first := offerSteps pc lu
  have outside : ¬ Direct.inside Issue.OwnerExit.windows (atOffer d u).pc := by
    change ¬ Direct.inside Issue.OwnerExit.windows (rootTree d).base
    cases d <;> decide
  have dry := drySteps (Issue.OwnerExit.stopped h first outside) first
  have walk := OwnerWalk.ordinary h place (unchanged u).stable (unchanged v).stable
    first (offerSteps (f.out.pc.trans pc) rv) le_rfl le_rfl outside rfl
  have eq : CommonWrite u v (atOffer d u) (atOffer d v) := fun _ a => a
  have inv := eq.frames (unchanged u) (unchanged v) f.frames
  have draw : u.getReg .x20 = s.getReg .x20 := f.out.left.regs .x20 (by unfold scratch; decide)
  have seen : Occupied d c (atOffer d u) (u.getReg .x20) := by
    rw [draw]; exact cursorLive off.1 used
  have found : Occupied d c (atOffer d u) p := f.live p (by simp)
  obtain ⟨first,second,_,_⟩ := f.out.next p xs rfl
  have common (i : Reg) (a : i ≠ .x1) (b : i ∉ scratch) (e : t.getReg i = s.getReg i) :
      v.getReg i = u.getReg i := by
    rw [f.out.right.regs i b,f.out.left.regs i b]
    cases i <;> first | exact e | exact absurd rfl a
  have bit := common .x14 (by decide) (by unfold scratch; decide) side
  have source := common .x20 (by decide) (by unfold scratch; decide) src
  refine ⟨walk,dry,⟨inv,?_,?_,?_,?_,common .x7 (by decide) (by unfold scratch; decide) pass,
    common .x26 (by decide) (by unfold scratch; decide) twins⟩,station,station'⟩
  · change Occupied d c (atOffer d u) (orderedLeft u)
    rw [orderedLeft,first,BitVec.add_sub_cancel]
    split <;> assumption
  · change Occupied d c (atOffer d u) (orderedRight u)
    rw [orderedRight,first,BitVec.add_sub_cancel]
    split <;> assumption
  · change orderedLeft v = orderedLeft u
    rw [orderedLeft,orderedLeft,bit,source,first,second]
  · change orderedRight v = orderedRight u
    rw [orderedRight,orderedRight,bit,source,first,second]

theorem RootScan.offer (f : RootScan h place d c s t u v (p::xs) q)
    (l : ScanCaller d s) (r : ScanCaller d t) (used : Occupied d c s (s.getReg .x20))
    (pass : t.getReg .x7 = s.getReg .x7) (side : t.getReg .x14 = s.getReg .x14)
    (src : t.getReg .x20 = s.getReg .x20) (twins : t.getReg .x26 = s.getReg .x26) :
    OwnerWalk h place u v (atOffer d u) (atOffer d v) 5 ∧
    Roots d c (atOffer d u) (atOffer d v) ∧
    Station (rootTree d) (atOffer d u) ∧ Station (rootTree d) (atOffer d v) := by
  obtain ⟨walk,_,rest⟩ := f.offerDry l r used pass side src twins
  exact ⟨walk,rest⟩

#print axioms scanFirst
#print axioms ScanCaller.post
#print axioms RootScan.offer
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
