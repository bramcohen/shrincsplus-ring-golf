import SignLogHT3SelectedRoots2752
import SignLogBootLaunch2752

/-! Physical caller memory, per SignLogBootCaller2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (walkCapacity)
open HT3Clear (BootCaller BootSafe)
open Signer.Scan.Attached.Route.LowerCall.Batch (InMemory mem_of_halves steps_outside)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {r s t u v : MachineState} {j n : Nat} {b : Word}

theorem Pool.putCaller (pool : Pool s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (e : Store s t u v n b) :
    BootCaller s v := by
  have base := (readStart s hi).symm.trans (pool j lo hi).1
  obtain ⟨low,high⟩ := allocation hi
  rw [← base,← walkCapacity lo] at high
  rw [← base] at low
  have slotN : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count] <;> rfl
  have startN : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32] <;> rfl
  have keep := store_mem_at (r := s) ptr hi room e slotN startN (by omega) (by omega)
  have fj := frame_nat (j := j) (by omega)
  intro q safe
  unfold BootSafe at safe
  apply keep
  · rintro rfl; omega
  · unfold portArea; omega
  · unfold listArea; omega

theorem WalkWrites.caller (path : WalkWrites r s) (init : Pool r) : BootCaller r s := by
  intro q safe
  unfold BootSafe at safe
  induction path with
  | start => rfl
  | read _ eq ih => simpa only [MachineState.getMem,eq] using ih
  | write _ ptr hi save ih =>
    refine (save.keep q ?_).trans ih
    rw [stateAddr_frame ptr]
    rintro rfl
    rw [frame_add_nat hi 24 (by decide)] at safe
    omega
  | put prev ptr lo hi room count e ih =>
    exact ((prev.preserve init).1.putCaller ptr lo hi room count e q safe).trans ih
  | tip prev lo hi input done ih =>
    obtain ⟨first,out,_⟩ := (prev.preserve init).1 _ lo hi
    rw [input.first] at first
    rw [input.out] at out
    obtain ⟨left,right⟩ := allocation hi
    have room := input.room
    exact (done.mem q (by unfold node; omega) (by omega)).trans ih
  | batch prev lo hi site input done ih =>
    obtain ⟨first,_,stop⟩ := (prev.preserve init).1 _ lo hi
    rw [← site,input.start] at first
    rw [← site,input.stop] at stop
    obtain ⟨left,right⟩ := allocation hi
    exact (done.memory input.toBounds q (by omega) (by rw [site]; unfold node; omega)
      (by omega)).trans ih
  | short prev lo hi input run done ih =>
    have out := ((prev.preserve init).1 _ lo hi).2.1
    rw [input.out] at out
    obtain ⟨left,right⟩ := allocation hi
    by_cases valid : InMemory q
    · obtain ⟨align,bound⟩ := valid
      refine Eq.trans ?_ ih
      refine mem_of_halves ⟨align,bound⟩ ?_ ?_
      all_goals
        exact done.words _ ⟨by omega,by omega⟩ (by unfold node; omega)
          (by unfold node; omega) (by omega)
    · exact (steps_outside run valid).trans ih

#print axioms Pool.putCaller
#print axioms WalkWrites.caller
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open SignerLog.Log (LOG)
open SignerLog.HT3Walk (WalkReturn)
open SignerLog.HT3Clear (BootCaller BootSafe)
open Signer.Scan.HT3.Opening (Roots)
open SignerLog.Scan.CapBootRange (either)
open SignerLog.Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem returnCaller {sk : SecretKey} {m : Message} {h : Hash} {r t : MachineState}
    (a : FirstSeek sk m h r) (b : WalkReturn h r t) : BootCaller (tailEntry sk m) t := by
  have pool := (HT3.Launch.Layout.walkHeap a.loaded).pool a.loaded
  exact fun q hq => (b.1.writes.caller pool q hq).trans (a.caller q hq)

def HitRecords : Prop :=
  ∀ sk m h r t n, FirstSeek sk m h r → WalkReturn h r t → n ≤ 4118992405 →
    Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) t n → t.getReg .x10 ≠ 0 →
    t.getReg .x2 = 0x18d0 ∧ ∃ c, Roots t c

theorem hitOfRecords (records : HitRecords) : HitData := by
  intro sk m h r t n first walk le pre flag
  obtain ⟨stack,c,roots⟩ := records sk m h r t n first walk le pre flag
  have frame := returnCaller first walk
  refine ⟨⟨stack,roots.selected.valid,rfl,?_⟩,?_,?_,?_,c,roots⟩
  · intro q hq
    apply frame
    unfold BootSafe
    rcases hq with (listed|bitmap|high)|count
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · unfold Signer.Scan.Bitmap.Region at bitmap
      omega
    · omega
    · omega
  · have base : dataBase (sub.image .sign) = 0xff6000 := SignerLog.base_eq
    have len : (sub.image .sign).data.length = 40960 := Signer.data_length
    exact (frame LOG (by unfold BootSafe LOG; decide)).trans
      (initialState_sign_getMem_zero sub (sk,m) LOG rfl rfl (by decide)
        (by rw [base]; decide) (by rw [base,len]; decide))
  · intro q hq
    apply frame
    rcases hq with rfl|rfl <;> unfold BootSafe <;> decide
  · intro q lo hi
    exact frame q (.inr (.inl (by omega)))

def HitCells : Prop :=
  ∀ sk m h r t n, FirstSeek sk m h r → WalkReturn h r t → n ≤ 4118992405 →
    Prefix image h either (Signer.Entry.treeState (tailEntry sk m)) t n → t.getReg .x10 ≠ 0 →
    Signer.Scan.HT3.Opening.SelectedCells t

theorem physicalOfCells (cells : HitCells) : PhysicalTop := by
  apply physicalOfHit
  apply hitOfRecords
  intro sk m h r t n first walk le pre flag
  exact ⟨walk.2.2.1.trans first.loaded.stack,
    Signer.Scan.HT3.Opening.roots_of_cells (cells sk m h r t n first walk le pre flag)⟩

#print axioms physicalOfCells
#print axioms returnCaller
#print axioms hitOfRecords
end Alias29.U2752.LogCap.BootProof
