import SignLogA5OwnerWalk2752
import SignLogOwnerResumeScan2752

/-! Trace and occupied suffix of an owner scan. See SignLogA5RootScan2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (PairedInventory)
open Stores.Owner.LogRows
open Alias29.U2752.LogHeads.Append (Chain)
open Alias29.U2752.LogHeads.Scan (cur selected)
open PathWire (Occupied)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {d : Height} {c : ℕ → ℕ} {xs : List Word} {q : Word}

theorem cursorStable (f : OffCursor s u) : StableWords s u := by
  refine ⟨?_,f _ (by decide),f _ (by decide),f _ (by decide)⟩
  intro x hx
  apply f
  rintro rfl
  exact absurd hx (by unfold LogCap.OwnerPass.ownerRegion; decide)

theorem cursorLive (f : OffCursor s u) {x : Word} (live : Occupied d c s x) :
    Occupied d c u x := by
  obtain ⟨j,i,lo,hi,lt,rfl⟩ := live
  have width := Stores.Owner.Heap.width d
  refine ⟨j,i,lo,hi,lt,?_⟩
  rw [Stores.Owner.Lazy.record,Stores.Owner.Lazy.record,f.start j (by omega)]

structure RootScan (h : Hash) (p : Place) (d : Height) (c : ℕ → ℕ)
    (s t u v : MachineState) (xs : List Word) (q : Word) : Prop where
  walk : OwnerWalk h p s t u v 14
  across : ∀ g, OwnerWalkFor h g p s t u v 14
  dryLeft : ∃ i, Dry h s u i ∧ i ≤ 14
  dryRight : ∃ j, Dry h t v j ∧ j ≤ 14
  out : Scanned (scanning d s) (scanning d t) u v xs
  pc : u.pc = (if xs = [] then d.seek+204 else d.seek+176)
  frames : PairedInventory d c u v
  live : ∀ x ∈ xs, Occupied d c u x
  tail : ∀ x ys, xs = x::ys → Alias29.U2752.LogHeads.Scan.selected u = x+28 ∧ Alias29.U2752.LogHeads.Scan.selected v = x+28 ∧
    Chain u (Alias29.U2752.LogHeads.Scan.selected u) ys q ∧ Chain v (Alias29.U2752.LogHeads.Scan.selected v) ys q

theorem rootScan (h : Hash) (p : Place) (frames : PairedInventory d c s t)
    (l : AtScan d s) (r : AtScan d t)
    (a : Chain s (Alias29.U2752.LogHeads.Scan.selected s) xs q) (b : Chain t (Alias29.U2752.LogHeads.Scan.selected t) xs q)
    (live : ∀ x ∈ xs, Occupied d c s x) :
    ∃ u v, RootScan h p d c s t u v xs q := by
  obtain ⟨u,v,i,j,left,right,li,rj,out,pc⟩ :=
    both_scans l.pc r.pc l.ready r.ready (r.root.trans l.root.symm) a b
  have outside : ¬ Direct.inside Issue.OwnerExit.windows u.pc := by
    rw [pc]
    split <;> cases d <;> decide
  have off : OffCursor s u ∧ OffCursor t v := out.off l.root
  have walk := OwnerWalk.ordinary h p (cursorStable off.1) (cursorStable off.2)
    left right li rj outside out.pc
  have first := drySteps (Issue.OwnerExit.stopped h left outside) left
  have second := drySteps (Issue.OwnerExit.stopped h right (by rw [out.pc]; exact outside)) right
  have mixed (g : Hash) := OwnerWalkFor.ordinary h g p walk.left walk.right left right li rj outside out.pc
  refine ⟨u,v,walk,mixed,⟨i,first,li⟩,⟨j,second,rj⟩,out,pc,off_frames off.1 off.2 frames,
    fun x hx => cursorLive off.1 (live x hx),?_⟩
  rintro x ys rfl
  have used : ∀ z ∈ x::ys, Stores.OwnerOffer.Entry z := fun z hz => (live z hz).entry frames.left
  have ls : (cur s).toNat < 0x104000 := by rw [cur,l.root]; decide
  have rs : (cur t).toNat < 0x104000 := by rw [cur,r.root]; decide
  obtain ⟨ul,ua⟩ := scan_suffix l.ready out.left (a.keep (t := scanning d s) rfl) used ls
  obtain ⟨vr,vb⟩ := scan_suffix r.ready out.right (b.keep (t := scanning d t) rfl) used rs
  exact ⟨ul,vr,ua,vb⟩

#print axioms cursorStable
#print axioms cursorLive
#print axioms rootScan
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
