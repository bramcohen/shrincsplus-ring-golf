import SignLogA5ReachChain2752

/-! Meter the quarter probe and the cold nonce store. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {s t u : MachineState} {o i k j n : ℕ} {hdr : Word}

theorem payQuiet {m c : ℕ} (p : Place) (q : Hash)
    (run : Steps Signer.image s m c t) (check : Walk.ownerCheck blocks m s.pc)
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) : Meter q p s t m 0 (c-m) :=
  Meter.steps q p (Walk.ownerSteps oldCode newCode check run le_rfl) out

theorem payTurn (q : Hash) (p : Place) (r : Live o i k hdr s)
    (hp : s.pc = pc (9+26*j)) (hj : j < 2) (key : nonce s k j = n) (hn : n < 5) :
    ∃ t, Meter q p s t 11 0 3 ∧ Test o i k j n hdr s t := by
  obtain ⟨a,ea,pa,key',ha,ma⟩ := Signer.MenuMiss.load hp r hj
  rw [key] at key'
  obtain ⟨eb,pb,pos,dst,key'',hb,mb⟩ := index pa (r.keep ha) hj key'
  have g := ha.trans hb
  have qtr : Quarter o i k j n hdr ((update j).toState a) :=
    ⟨r.keep g,pos,dst,key'',hj,hn⟩
  obtain ⟨t,ec,pt,rt,ht,mt⟩ := probe qtr pb
  have off (z : Word) (ne : z ≠ links o i k) :
      ((update j).toState a).getMem z = s.getMem z :=
    (indexFrame (r.keep ha) hj z ne).trans (congrFun ma z)
  have apart : quarter o i j n + 56 ≠ links o i k := by
    have sep : (quarter o i j n).toNat + 64 ≤ (links o i k).toNat := separate r.ho r.hi r.hk hj hn
    intro eq
    rw [← eq,BitVec.toNat_add,show (56 : Word).toNat = 56 by rfl] at sep
    omega
  rw [off _ apart] at pt
  have run := (ea.trans eb).trans ec
  refine ⟨t,payQuiet p q run ?_ ?_,pt,rt,g.trans ht,?_,fun z ne => (congrFun mt z).trans (off z ne)⟩
  · rw [hp]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    all_goals decide +kernel
  · rw [pt]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    all_goals split <;> decide
  · exact (congrFun mt _).trans (mb.trans (by rw [show a.getMem (links o i k) =
      s.getMem (links o i k) from congrFun ma _]))

theorem payArm (q : Hash) (p : Place) (r : Quarter o i k j n hdr s)
    (hp : s.pc = pc (20+26*j)) (hd : degree s 1 ≤ 7) :
    ∃ t, Meter q p s t 15 0 0 ∧ Arm o i k j n hdr s t := by
  obtain ⟨b,eb,pb,rb,hb,_,low,off⟩ := save r hp
  have db : degree b 1 ≤ 7 := by rw [hb.mem.degree_eq]; exact hd
  obtain ⟨t,ec,ready,ret,hc,mc,left,right⟩ := launchQuarter rb pb db
  rw [hb.mem.degree_eq] at ready
  refine ⟨t,payQuiet p q (eb.trans ec) ?_ ?_,ready,ret,hb.trans hc,left,right,
    (congrArg (fun z => extractWord32 z 0) (congrFun mc _)).trans low,
    fun z ne => (congrFun mc z).trans (off z ne)⟩
  · rw [hp]
    obtain rfl|rfl : j = 0 ∨ j = 1 := by have := r.hj; omega
    all_goals decide +kernel
  · rw [ready.pc]; decide

#print axioms payQuiet
#print axioms payTurn
#print axioms payArm
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.QuarterPath
