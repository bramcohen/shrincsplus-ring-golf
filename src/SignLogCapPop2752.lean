import SignLogCapBucket2752
import SignLogCapMeeting2752
import SignLogPackPrefix2752
import SignLogHeadCalls2752
import SignLogSlice2752

/-! See docs/reduction/SignLogCapPop2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open SignerLog (image)
open SignerLog.Scan.PathWindow (slice slice_at slice_run)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open SignerLog.Scan.Offers (boundary)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def Clear (cut : MachineState → Prop) : Prop :=
  ∀ s : MachineState, (0x3c18 : Word).toNat ≤ s.pc.toNat →
    s.pc.toNat < (0x3c18 : Word).toNat + 4 * Scan.scanWords.length → ¬ cut s

theorem clear_owner : Clear ownerStop := by
  intro s lo hi
  rintro (eq|eq) <;> rw [eq] at lo hi <;>
    first | exact absurd lo (by decide) | exact absurd hi (by decide)

theorem clear_lower (l : Layer) : Clear (boundary l) := by
  intro s lo hi
  rintro (eq|eq) <;> rw [eq] at hi <;> cases l <;> exact absurd hi (by decide)

structure Layout (s : MachineState) (ps : List Word) : Prop where
  ready : Scan.Ready s
  apart : ∀ w ∈ ps, Separate (Scan.cur s) w
  off : ∀ w ∈ ps, Scan.cur s ≠ w+28
  fits : ∀ w ∈ ps, ((w+28).truncate 32).zeroExtend 64 = w+28
  nz : ∀ w ∈ ps, w+28 ≠ 0

variable {s t : MachineState} {ps : List Word} {d : Word} {xs : List RowLabel}
    {cut : MachineState → Prop} {x : RowLabel}

structure Popped (s t : MachineState) (ps : List Word) (d : Word) (x : RowLabel)
    (xs : List RowLabel) : Prop where
  out : Scan.Result s t
  pc : t.pc = (s.getReg .x1 + 20) &&& ~~~1#64
  partner : ∃ p qs, ps = p::qs ∧ t.getReg .x16 = p+32 ∧ Record t p x ∧
    Scan.selected t = p+28 ∧ Contents t (Scan.selected t) qs d xs

theorem pop (clear : Clear cut) (h : Hash) (layout : Layout s ps)
    (data : Contents s (Scan.selected s) ps d (x::xs)) :
    ∃ t k, Prefix image h cut s t k ∧ k ≤ 13 ∧ Popped s t ps d x xs := by
  have site : Scan.Placed (slice 0x3c18 Scan.scanWords) :=
    slice_at (by decide) (by decide) (by decide)
  obtain ⟨t,k,run,lim,out⟩ := Scan.scan site layout.ready data.chain
  have pre := ((slice_run Scan.scanSite clear run).2.sound h).1
  obtain ⟨chain,labels⟩ := data
  cases ps with
  | nil => cases labels
  | cons p qs =>
    cases labels with
    | cons head rest =>
      obtain ⟨pc,partner,mem,_⟩ := Scan.found chain out
      obtain ⟨_,sel,preserved⟩ := Scan.tail layout.ready chain out layout.off
        (layout.fits p (List.mem_cons_self ..)) (layout.nz p (List.mem_cons_self ..))
      exact ⟨t,k,pre,lim,out,pc,p,qs,rfl,partner,
        Record.keep head (layout.apart p (List.mem_cons_self ..)) mem,sel,preserved,
        transport rest (fun w hw => layout.apart _ (List.mem_cons_of_mem _ hw)) mem⟩

theorem drained (clear : Clear cut) (h : Hash) (layout : Layout s ps)
    (data : Contents s (Scan.selected s) ps d []) :
    ∃ t k, Prefix image h cut s t k ∧ k ≤ 13 ∧ Scan.Result s t ∧
      t.pc = (s.getReg .x1 + 48) &&& ~~~1#64 ∧ t.mem = s.mem := by
  have site : Scan.Placed (slice 0x3c18 Scan.scanWords) :=
    slice_at (by decide) (by decide) (by decide)
  obtain ⟨t,k,run,lim,out⟩ := Scan.scan site layout.ready data.chain
  have pre := ((slice_run Scan.scanSite clear run).2.sound h).1
  obtain ⟨chain,labels⟩ := data
  cases labels
  exact ⟨t,k,pre,lim,out,Scan.exhausted chain out⟩

theorem layout_of_bounds (ready : Scan.Ready s)
    (bound : ∀ p ∈ ps, (Scan.cur s).toNat < p.toNat ∧ p.toNat + 32 ≤ 2^32) :
    Layout s ps := by
  have eight : (8 : Word).toNat = 8 := rfl
  have next : (28 : Word).toNat = 28 := rfl
  have pos (p : Word) (hp : p ∈ ps) :
      (Scan.cur s).toNat < (p+28).toNat ∧ (p+28).toNat < 2^32 := by
    have := bound p hp
    rw [BitVec.toNat_add_of_lt (by omega)]
    constructor <;> omega
  refine ⟨ready,?_,?_,?_,?_⟩
  · intro p hp
    have := bound p hp
    have high : (alignToDword (Scan.cur s)).toNat < p.toNat := by
      rw [alignToDword_toNat]
      omega
    constructor
    · exact fun eq => (ne_of_lt high) (congrArg BitVec.toNat eq.symm)
    · intro eq
      have e := congrArg BitVec.toNat eq
      rw [BitVec.toNat_add_of_lt (by omega)] at e
      omega
  · intro p hp e
    exact (ne_of_lt (pos p hp).1) (congrArg BitVec.toNat e)
  · intro p hp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (pos p hp).2]
  · intro p hp e
    have lt := (pos p hp).1
    rw [e,show (0 : Word).toNat = 0 from rfl] at lt
    omega

end Alias29.U2752.LogHeads.Bucket
