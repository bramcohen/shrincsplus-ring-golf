import SignLogCapChildSharedColumn2752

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

structure Finished (h : Hash) (d j i n k : Nat) (s t : MachineState) : Prop where
  run : SharedRun h s t (k*(1+n)) (k*(70+37*n))
  done : t.pc = pc 209
  site : Site d j (width d j) n t
  frame : Frame s t
  keep : Preserved s t
  rad : (0 < k ∨ s.getReg .x3 = 131) → t.getReg .x3 = 131
  sibling : ∀ c, i ≤ c → c < width d j → ∀ a, a ≤ n →
    w (Base c j+256*a) = s.getReg .x29 → Stored t (j+1)
  guard : ∀ c, i ≤ c → c < width d j → ∀ a, a ≤ n →
    w (Base c j+256*a) = s.getReg .x31 → Stored t 0

theorem columns (h : Hash) (hdr : Tagged s) (low : 2 ≤ j) (hj : j ≤ 45) (r : Site d j i n s) (ok : StartOK s j)
    (hp : s.pc = if i < width d j then pc 91 else pc 209) (k : Nat)
    (endAt : i+k = width d j) : ∃ t, Finished h d j i n k s t := by
  induction k generalizing i s with
  | zero =>
    rw [Nat.add_zero] at endAt
    subst i
    rw [if_neg (by omega)] at hp
    have idRun := SharedRun.refl h s
    exact ⟨_,by simpa only [Nat.zero_mul] using idRun,hp,r,fun _ _ => rfl,
      fun _ _ old => old,fun a => a.resolve_left (by decide),
      fun _ lo hi => False.elim (by omega),fun _ lo hi => False.elim (by omega)⟩
  | succ k ih =>
    have lt : i < width d j := by omega
    obtain ⟨u,a⟩ := column h hdr low r (hp.trans (if_pos lt)) ok lt hj
    have ready : StartOK u j := by
      refine ⟨fun _ => a.rad,?_⟩
      rw [a.tag,a.want]
      exact ok.miss
    obtain ⟨t,b⟩ := ih (hdr.move a.frame) a.site ready a.done (by omega)
    refine ⟨t,?_,b.done,b.site,a.frame.trans b.frame,a.keep.trans b.keep,
      fun _ => b.rad (.inr a.rad),?_,?_⟩
    · rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (k*(1+n)),Nat.add_comm (k*(70+37*n))]
      exact a.run.trans b.run
    · intro c lo hi z hz eq
      by_cases e : c = i
      · subst c
        exact b.keep _ (by omega) (a.sibling z hz eq)
      exact b.sibling c (by omega) hi z hz (eq.trans a.want.symm)
    · intro c lo hi z hz eq
      by_cases e : c = i
      · subst c
        exact b.keep _ (by decide) (a.guard z hz eq)
      exact b.guard c (by omega) hi z hz (eq.trans a.tag.symm)

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
