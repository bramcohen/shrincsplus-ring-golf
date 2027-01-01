import SignLogOfferContinue2752


/-! See docs/reduction/SignLogOfferBack2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Stores.UpperOffer (saved Children Entry Outside last_declined resume veto accepted)
open Stores.UpperOffer.Callback (Away Unchanged Done Returned Exit Completed
  Veto Decision status digits_preserved)
open PathWindow (Quiet)
variable {s t u : MachineState} {h : Tree} {l : Layer} {a : BitVec 256} {x : Word}

private theorem finish (r : Returned h s u x) (exit : Exit h s t x)
    (state : t.getReg .x2 = u.getReg .x2) (restore : regs t = saved u)
    (mem : ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p) : Done h s t x := by
  refine ⟨exit,state.trans r.state,restore.trans r.spill,?_,
    fun p hp ne => (mem _ ne).trans (r.frame _ hp)⟩
  change extractWord32 (t.getMem 0xb2010) 0 = _
  rw [mem _ (by decide)]
  exact r.debit

private theorem transferred (r : Returned h s u x) (valid : Pair (regs s))
    (children : Children u (saved u) t) : Children s (regs s) t := by
  have away {p : Word} (e : Entry p) : Away p ∧ Away (p + 8) := by
    unfold Entry at e
    have safe (q : Word) (high : 0xc0000 ≤ q.toNat) : Away q := by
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

theorem ordinary_return (r : Returned (parent l) s u x) (ra : s.getMem 0xb2000 = (parent l).link)
    (valid : Pair (regs s)) (choices : x = 0 ∨ x = 1) :
    ∃ t k, Quiet image (stop l) u t k ∧ k ≤ 25 ∧ Done (parent l) s t x ∧
      ∀ p, p ≠ 0x2008 → t.getMem p = u.getMem p := by
  have link := (r.frame 0xb2000 (by unfold Away Stores.UpperOffer.Outside Unchanged; decide)).trans ra
  rcases choices with no|yes
  · by_cases none : count s - 1 = 0
    · obtain ⟨t,e,p,x,b,g,m⟩ := last_declined r.pc link (r.result.trans no)
        (r.debit.trans none)
      exact ⟨_,_,short_return r.pc (by rw [r.result,no]; decide) e,by decide,
        finish r (.last no none ⟨p,x⟩) b g (fun _ => same m),fun _ => same m⟩
    · obtain ⟨t,k,e,le,out⟩ := resume r.pc (r.result.trans no)
        (by rw [r.debit]; exact none)
      have pos := out.pos.trans (r.frame 0xb2008 (by unfold Away Stores.UpperOffer.Outside Unchanged; decide))
      refine ⟨_,_,resume_run r.pc (r.result.trans no) (by rw [r.debit]; exact none) e le,
        by rw [le]; split <;> decide,finish r (.resume no none ⟨?_,out.ctrl,out.hash,out.src,out.len,out.dst,pos⟩)
          out.state out.snapshot out.frame,out.frame⟩
      rw [← r.spill]; exact out.pc
  · have x10 := r.result.trans yes
    have go : u.getReg .x10 ≠ 4 := by rw [x10]; decide
    have ok : u.getReg .x10 ≠ 0 := by rw [x10]; decide
    by_cases twins : Veto s
    · obtain ⟨t,e,p,x,b,g,m⟩ := veto r.pc link go ok (by rw [r.spill]; exact twins)
      exact ⟨_,_,short_return r.pc go e,by decide,finish r (.veto yes twins ⟨p,x⟩) b g (fun _ => same m),fun _ => same m⟩
    · obtain ⟨t,k,e,le,p,x,o,b,g,m⟩ := accepted r.pc link go ok
        (by rw [r.spill]; exact twins) (by rw [r.spill]; exact valid)
      exact ⟨_,_,select_run r.pc x10 (by rw [r.spill]; exact twins) e le,
        by rw [le]; split <;> decide,finish r (.select yes twins ⟨p,x⟩ (transferred r valid o)) b g (fun _ => same m),fun _ => same m⟩

theorem decision_return (oracle : Hash) (decision : Decision (parent l) s u a)
    (ra : s.getMem 0xb2000 = resultPC l) (valid : Pair (regs s)) :
    ∃ t k, Prefix image oracle (stop l) u t k ∧ TracePrefix oracle (stop l) u t k [] ∧
      k ≤ 25 ∧ ((status (parent l) s a = 4 ∧ t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧
        t.getReg .x2 = 0x18d0 ∧ t.mem = u.mem) ∨ Completed (parent l) s t a) := by
  by_cases four : status (parent l) s a = 4
  · have r := decision.back
    have savedLink := (r.frame 0xb2000 (by unfold Away Stores.UpperOffer.Outside Unchanged; decide)).trans ra
    obtain ⟨t,p,q,pc,val,base,mem⟩ := refused oracle r.pc (r.result.trans four) savedLink
    exact ⟨t,17,p,q,by decide,.inl ⟨four,pc,val,base.trans r.state,mem⟩⟩
  have choices : status (parent l) s a = 0 ∨ status (parent l) s a = 1 := by
    unfold status at *
    split_ifs at * <;> first | contradiction | simp
  obtain ⟨t,k,path,bound,done,mem⟩ :=
    ordinary_return decision.back (ra.trans (link l).symm) valid choices
  obtain ⟨p,q⟩ := path.sound oracle
  refine ⟨t,k,p,q,bound,.inr ⟨done,(mem _ (by decide)).trans decision.pad,?_⟩⟩
  exact fun yes => digits_preserved (decision.output yes)
    (fun p hi => mem p (by rintro rfl; exact absurd hi (by decide)))

#print axioms ordinary_return
#print axioms decision_return
end Alias29.U2752.SignerLog.Scan.Offers
