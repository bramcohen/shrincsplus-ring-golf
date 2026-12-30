import SignLogOwnerContinue2752
import SignLogOwnerExit2752
import SignHT0Return

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open Alias29.U2752.Signer.Scan
open SignerLog (image)
open SignerLog.Scan
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000


open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback
open Uniform2752.CountScreen
variable {h : Tree} {s u t : MachineState} {a : BitVec 256}

private theorem finish (r : Returned h s u a) (exit : Exit h s t a)
    (state : t.getReg .x2 = u.getReg .x2) (restore : regs t = saved u)
    (mem : ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p) : Stores.OwnerOffer.Callback.Done h s t a := by
  refine ⟨exit,state.trans r.state,restore.trans r.spill,(mem _ (by decide)).trans r.pad,
    ?_,?_,fun p hp ne => (mem _ ne).trans (r.frame _ hp)⟩
  · intro yes i
    rw [mem _ (by
      intro bad
      have e := congrArg BitVec.toNat bad
      rw [BitVec.toNat_ofNat,show (0x2008:Word).toNat = 0x2008 from rfl] at e
      omega)]
    exact r.output yes i
  · change extractWord32 (t.getMem 0x100010) 0 = _
    rw [mem _ (by decide)]
    exact r.debit

private theorem transferred (r : Returned h s u a) (valid : Pair (regs s))
    (children : Children u (saved u) t) : Children s (regs s) t := by
  have away {p : Word} (e : Entry p) : Away p ∧ Away (p + 8) := by
    unfold Entry at e
    have safe (q : Word) (high : 0x104000 ≤ q.toNat) : Away q := by
      refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
      rintro rfl
      exact absurd high (by decide)
    refine ⟨safe p e.1,safe _ ?_⟩
    rw [BitVec.toNat_add,show (8:Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Children at children
  rw [r.spill,r.frame _ (away valid.1).1,r.frame _ (away valid.1).2,
    r.frame _ (away valid.2).1,r.frame _ (away valid.2).2] at children
  exact children

private theorem same {p : Word} (eq : t.mem = u.mem) (_ : p ≠ 0x2008) :
    t.getMem p = u.getMem p := by rw [MachineState.getMem,eq]; rfl

theorem ordinary_return (r : Returned h s u a) (ra : s.getMem 0x100000 = h.link)
    (valid : Pair (regs s)) (choices : Callback.status s a = 0 ∨ Callback.status s a = 1) :
    ∃ t k, Moved u t k ∧ k ≤ 25 ∧ Stores.OwnerOffer.Callback.Done h s t a := by
  have link := (r.frame 0x100000 (by unfold Away Stores.OwnerOffer.Outside; decide)).trans ra
  rcases choices with no|yes
  · by_cases none : count s - 1 = 0
    · obtain ⟨t,e,p,x,b,g,m⟩ := last_declined r.pc link (r.result.trans no)
        (r.debit.trans none)
      exact ⟨_,_,short_return r.pc (by rw [r.result,no]; decide) e,by decide,finish r (.last no none ⟨p,x⟩) b g (fun _ => same m)⟩
    · obtain ⟨t,k,e,le,out⟩ := resume r.pc (r.result.trans no)
        (by rw [r.debit]; exact none)
      have pos := out.pos.trans (r.frame 0x100008 (by unfold Away Stores.OwnerOffer.Outside; decide))
      refine ⟨_,_,resume_run r.pc (r.result.trans no) (by rw [r.debit]; exact none) e le,
        by rw [le]; split <;> decide,finish r (.resume no none ⟨?_,out.ctrl,out.hash,out.src,out.len,out.dst,pos⟩)
          out.state out.snapshot out.frame⟩
      rw [← r.spill]; exact out.pc
  · have x10 := r.result.trans yes
    have go : u.getReg .x10 ≠ 4 := by rw [x10]; decide
    have ok : u.getReg .x10 ≠ 0 := by rw [x10]; decide
    by_cases twins : Veto s
    · obtain ⟨t,e,p,x,b,g,m⟩ := veto r.pc link go ok (by rw [r.spill]; exact twins)
      exact ⟨_,_,short_return r.pc go e,by decide,finish r (.veto yes twins ⟨p,x⟩) b g (fun _ => same m)⟩
    · obtain ⟨t,k,e,le,p,x,o,b,g,m⟩ := accepted r.pc link go ok
        (by rw [r.spill]; exact twins) (by rw [r.spill]; exact valid)
      exact ⟨_,_,select_run r.pc x10 (by rw [r.spill]; exact twins) e le,
        by rw [le]; split <;> decide,finish r (.select yes twins ⟨p,x⟩ (transferred r valid o)) b g (fun _ => same m)⟩

theorem stopped_return {k : ℕ} (g : Hash) (run : Moved u t k) (done : Stores.OwnerOffer.Callback.Done h s t a) :
    Prefix image g ownerStop u t k := by
  obtain ⟨_,steps⟩ := run
  apply TargetStages.Issue.OwnerExit.stopped g steps
  cases done.exit with
  | stop _ back | last _ _ back | veto _ _ back | select _ _ back _ =>
    rw [back.1]; cases h <;> decide
  | resume _ _ go =>
    rw [go.pc]; split <;> cases h <;> decide

#print axioms ordinary_return
#print axioms stopped_return
end Alias29.U2752.LogCap.OwnerPass
