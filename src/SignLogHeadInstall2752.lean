import SignLogHeadLayout2752

/-! Compose the frame loop, call to clear and continuation into the first seek. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (addr length start pc atSave seekPC clobber)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {s t u v : MachineState} {l : Layer} {im : Image} {cut : MachineState → Prop}

def written : List Reg := .x1 :: clobber

structure Exit (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = seekPC l
  root : t.getReg .x4 = 0x92040
  start : t.getReg .x6 = 0x92040
  batch : t.getReg .x7 = 0
  saved : t.getReg .x26 = 0
  radix : t.getReg .x27 = 131
  last : t.getReg .x28 = addr (length l)
  kept : RegsPreserved written s t
  heap : Indexed l s t

private def before (l : Layer) : Result :=
  (symRun {} (part l (atSave l+5) 3) (pc l (atSave l+5)) 3).get (by cases l <;> decide +kernel)

private def afterCall (l : Layer) : Result :=
  (symRun {} (part l (atSave l+8) 3) (pc l (atSave l+8)) 3).get (by cases l <;> decide +kernel)

private theorem call (h : Primed l s t) :
    Steps (block l) t 3 3 ((before l).toState t) := by
  have ex : symRun {} (part l (atSave l+5) 3) (pc l (atSave l+5)) 3 = some (before l) :=
    (Option.some_get _).symm
  have a := symRun_sound ex (here l _ _ (by cases l <;> decide)) t h.atPC (by cases l <;> trivial)
  cases l <;> exact a

private theorem back (hp : u.pc = pc l (atSave l+8)) :
    Steps (block l) u 3 3 ((afterCall l).toState u) := by
  have ex : symRun {} (part l (atSave l+8) 3) (pc l (atSave l+8)) 3 = some (afterCall l) :=
    (Option.some_get _).symm
  have a := symRun_sound ex (here l _ _ (by cases l <;> decide)) u hp (by cases l <;> trivial)
  cases l <;> exact a

private theorem completed (h : Primed l s t)
    (zero : LogHeads.Cleared (heads l 2) (heads l 3) 64 ((before l).toState t) u)
    (keep : RegsPreserved LogHeads.changed ((before l).toState t) u) (flag : u.getReg .x26 = 0) :
    Exit l s ((afterCall l).toState u) := by
  let a := (before l).toState t
  have root : a.getReg .x4 = 0x92040 := by
    exact (show a.getReg .x4 = t.getReg .x6 from by cases l <;> rfl).trans h.root
  have root' : a.getReg .x6 = 0x92040 := by cases l <;> exact h.root
  have batch : a.getReg .x7 = 0 := by cases l <;> rfl
  have old : Heap l (length l) s a := h.heap.congr (by cases l <;> rfl)
  have idx : Indexed l s u := ⟨a,old,zero⟩
  refine ⟨by cases l <;> rfl,?_,?_,?_,by cases l <;> exact flag,by cases l <;> rfl,
    by cases l <;> rfl,?_,idx.congr (by cases l <;> rfl)⟩
  · have out := (keep .x4 (by decide)).trans root
    cases l <;> exact out
  · have out := (keep .x6 (by decide)).trans root'
    cases l <;> exact out
  · have out := (keep .x7 (by decide)).trans batch
    cases l <;> exact out
  · have a₁ : RegsPreserved written t a :=
      SymState.regsPreserved (st := (before l).st) (by cases l <;> rfl) t _
    have a₂ : RegsPreserved written u ((afterCall l).toState u) :=
      SymState.regsPreserved (st := (afterCall l).st) (by cases l <;> rfl) u _
    intro r hr
    have oldReg : r ∉ clobber := fun m => hr (List.mem_cons_of_mem _ m)
    have spare : r ∉ LogHeads.changed := by
      intro m
      apply hr
      cases r <;> first | decide | exact absurd m (by decide)
    exact (a₂ r hr).trans ((keep r spare).trans ((a₁ r hr).trans (h.keep r oldReg)))

private theorem join {n m : Nat} (x : Quiet im cut s t n) (y : Quiet im cut t u m) :
    Quiet im cut s u (n+m) := by
  induction x with
  | refl => rw [Nat.zero_add]; exact y
  | step go op step _ ih =>
    rw [Nat.succ_add]
    exact .step go op step (ih y)

theorem install (code : CodeAt im (start l) (words l)) (shared : CodeAt im 0x3be8 LogHeads.code)
    (hp : s.pc = start l)
    (clear : ∀ u : MachineState, (start l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (start l).toNat + 4 * (words l).length → ¬ cut u)
    (free : ∀ u : MachineState, 0x3be8 ≤ u.pc.toNat → u.pc.toNat < 0x3c18 → ¬ cut u) :
    ∃ t k c, Steps im s k c t ∧ Quiet im cut s t k ∧ k ≤ c ∧
      c ≤ 403 + 74 * length l ∧ Exit l s t := by
  obtain ⟨t,k,c,steps,hk,hc,h⟩ := run hp
  obtain ⟨first,q₁⟩ := slice_run code clear (steps.trans (call h))
  let a := (before l).toState t
  have old : Heap l (length l) s a := h.heap.congr (by cases l <;> rfl)
  have root : a.getReg .x6 = 0x92040 := by cases l <;> exact h.root
  have localSite : CodeAt (slice 0x3be8 LogHeads.code) 0x3be8 LogHeads.code :=
    slice_at (by decide) (by decide) (by decide)
  obtain ⟨u,body,zero,keep,flag,ret,_⟩ :=
    LogHeads.clear (s := a) localSite (by cases l <;> rfl) (layout old root)
  obtain ⟨middle,q₂⟩ := slice_run shared free body
  have link : a.getReg .x1 = pc l (atSave l+8) := by cases l <;> rfl
  have pc' : u.pc = pc l (atSave l+8) := ret.trans (by rw [link]; cases l <;> decide)
  obtain ⟨last,q₃⟩ := slice_run code clear (back pc')
  exact ⟨_,_,_,(first.trans middle).trans last,join (join q₁ q₂) q₃,by omega,by omega,
    completed h zero keep flag⟩

#print axioms install
end Alias29.U2752.LogHeap
