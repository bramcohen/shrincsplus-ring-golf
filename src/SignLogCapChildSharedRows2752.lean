import SignLogCapChildSharedRow2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

open LogCharge (allowance)

structure Descent (h : Hash) (d k : Nat) (s t : MachineState) : Prop where
  run : SharedRun h s t (blocks s d k) (allowance k (blocks s d k))
  done : t.pc = pc 218
  site : Start d 1 t
  frame : Frame s t
  keep : Preserved s t
  sibling : ∀ j, 2 ≤ j → j ≤ k+1 → Stored t (j+1)
  guard : k = 44 → Stored t 0

theorem descend (h : Hash) (hdr : Tagged s) (k : Nat) (hk : k ≤ 44) (r : Start d (k+1) s)
    (hp : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (ok : InRange d s) (rad : k+1 ≠ 45 → s.getReg .x3 = 131) :
    ∃ t, Descent h d k s t := by
  induction k generalizing s with
  | zero =>
    rw [if_neg (by decide)] at hp
    have idRun := SharedRun.refl h s
    exact ⟨s,idRun,hp,r,fun _ _ => rfl,fun _ _ old => old,
      fun _ lo hi => False.elim (by omega),fun e => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨u,a,pu,ru,f,radix,keep,path,last⟩ :=
      row h hdr (hp.trans (if_pos (by omega))) (by omega) (by omega) r ok rad
    obtain ⟨t,out⟩ := ih (hdr.move f) (by omega) ru pu (ok.move f) (fun _ => radix)
    have b := out.run
    rw [f.blocks_eq k (by omega)] at b
    refine ⟨t,?_,out.done,out.site,f.trans out.frame,keep.trans out.keep,?_,?_⟩
    · rw [blocks]
      refine (a.trans b).weaken ?_
      unfold allowance
      rw [show k + 1 + 1 = k + 2 from rfl]
      omega
    · intro j lo hi
      by_cases eq : j = k+2
      · subst j
        exact out.keep _ (by omega) path
      exact out.sibling j lo (by omega)
    · intro e
      exact out.keep _ (by decide) (last (by omega))

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
