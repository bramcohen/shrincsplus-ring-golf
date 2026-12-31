import SignLogCapChildRowHeld2752
import SignLogCapPairReload2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (reloadParent)
open TopSeek (current first loc Span word)
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {l : Tree} {s t entry : MachineState} {i n : Nat} {P : Word → Prop} {h : Hash}

def returnedDraw (s : MachineState) :=
  first s (s.getReg .x4) + ((word s (TopSeek.field s 20) 24 >>> (1 : Nat)) <<< (5 : Nat))

def returnedPeer (s : MachineState) (n : Nat) :=
  first s (s.getReg .x4 ^^^ 64) + BitVec.ofNat 64 (32*n)

theorem reloadHeld (pc : s.pc = loc l.seek 18)
    (child : Span (s.getReg .x4) 64) (par : Span (TopSeek.field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) (deep : TopSeek.field s 20 ≠ s.getReg .x6)
    (pool : Pool P) (ready : ChildReady s) (mode : s.getReg .x7 = 0)
    (fr : Frozen entry s) (cache : CacheOK h entry s)
    (draw : Held P s i (returnedDraw s)) (peer : Held P s i (returnedPeer s n)) :
    ∃ t, Prefix SignerLog.image h ownerStop s t 6 ∧ RowStart l t ∧
      TopSeek.Kept s t ∧ ChildReady t ∧ Frozen entry t ∧ CacheOK h entry t ∧
      t.getReg .x4 = TopSeek.field s 20 ∧ t.getReg .x14 = TopSeek.side (word s (TopSeek.field s 20) 24) ∧
      Held P t i (current t) ∧ Held P t i (TopSeek.slot t n) := by
  obtain ⟨t,path,next,keep,node,x9,x8,x13,x14,x16⟩ := reloadParent pc child par sibling
  have same (z : Word) : t.getMem z = s.getMem z := congrFun keep.mem z
  have fixed : Fixed s t := fun z _ => same z
  have trees := fixed.framePool pool
  have addr : current t = returnedDraw s := by
    rw [current,TopSeek.startAt,x9,TopSeek.displacement,x13,first,same]
    rfl
  have mate : TopSeek.slot t n = returnedPeer s n := by rw [TopSeek.slot,x16]; rfl
  have valid := draw.1.basic.1
  refine ⟨t,(path.sound h).1,⟨next,?_,?_,?_,?_,?_,?_⟩,keep,?_,?_,
    (frameSilent trees).cache cache,node,x14,?_,?_⟩
  · exact (keep.regs .x7 (by decide)).trans mode
  · rw [node,keep.regs .x6 (by decide)]; exact deep
  · rw [x8]; exact sibling
  · rw [x9]; exact child
  · rw [addr]
    exact ⟨valid.2.2,le_trans valid.2.1 (by decide)⟩
  · rw [node]; exact par
  · apply readyStep ready _ (fun z _ => same z)
    intro r hr
    exact keep.regs r (fun bad => hr (List.mem_cons_of_mem _ bad))
  · exact fun z hz => (same z).trans (fr z hz)
  · rw [addr]; exact frameHeld trees draw
  · rw [mate]; exact frameHeld trees peer

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
