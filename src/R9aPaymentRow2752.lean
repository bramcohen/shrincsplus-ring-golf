import SignLogCapIssueToRing2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff)
open Attached.Route (Request Report Following SameSalt Ring)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {z tree old d u s t v T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

theorem join (a : Arrived s h t) (b : Arrived t h v) : Arrived s h v :=
  Issued.Path.bind a fun _ e => by subst e; exact b

/-- The stopped span includes the instruction and query prefixes to this caller. -/
structure Record (h : Hash) (old d : MachineState) (p : Place) (i j : ℕ)
    (l : Layer) (s t : MachineState) : Prop where
  request : Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) l s
  initial : HasCounts s
  search : SearchAfter h p l s
  report : Report LogCap.extra p l s t
  kept : Attached.Route.LowerCall.Preserved s t
  counts : HasCounts t
  span : SignerLog.Scan.Offers.Span h l s t (LogCap.rowCost l).1
    ((LogCap.rowCost l).2 - 3082492)
    (4 + SignerLog.leafSteps l +
      (SignerLog.Scan.Offers.blocks l + SignerLog.Scan.Offers.ordinary l))

theorem Record.arrived (r : Record h old d p i j l s t) : Arrived s h t := by
  obtain ⟨_,_,pre,_,_⟩ := r.span.path
  exact arrived_of_prefix pre

structure Advance (h : Hash) (old d : MachineState) (p : Place) (i j : ℕ)
    (l : Layer) (s v : MachineState) : Prop where
  viaReport : ∃ t, Record h old d p i j l s t ∧ t.getReg .x10 = 1 ∧
    ∃ k c pairs, Steps SignerLog.History.im t k c v ∧
      Handoff l (Attached.Route.row p l) (Attached.Route.cursor p l) pairs t v
  following : Following LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) l v
  counts : HasCounts v
  salt : SameSalt s v

theorem Advance.arrived (a : Advance h old d p i j l s v) : Arrived s h v := by
  obtain ⟨_,r,_,_,_,_,steps,_⟩ := a.viaReport
  exact join r.arrived (.steps steps (.next rfl))

def Miss (h : Hash) (old d : MachineState) (p : Place) (i j : ℕ)
    (l : Layer) (s t : MachineState) : Prop :=
  Record h old d p i j l s t ∧ t.getReg .x10 = 0

theorem splitRow (a : LogCap.ScanAt z tree h mark fs i j old)
    (run : Arrived s h T) (halt : Issued.Halt SignerLog.History.im T)
    (req : Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) l s)
    (tab : HasCounts s) (search : SearchAfter h p l s) :
    (∃ t, Miss h old d p i j l s t ∧ Arrived t h T) ∨
    ∃ v, Advance h old d p i j l s v ∧ Arrived v h T := by
  obtain ⟨t,out,keep,counts,span⟩ := SignerLog.Scan.Offers.request_steps req tab search
  have r : Record h old d p i j l s t := ⟨req,tab,search,out,keep,counts,span⟩
  have here := Arrived.peel r.arrived run halt
  rcases out.tag with one|zero|four
  · obtain ⟨v,k,c,pairs,steps,_,_,hand,fol,_⟩ :=
      SignerLog.Scan.PathWindow.report req out one
    have salt : SameSalt s t := by
      refine ⟨keep _ ?_,keep _ ?_⟩ <;> exact .inr (.inr (.inl (by decide)))
    exact .inr ⟨v,⟨⟨t,r,one,k,c,pairs,steps,hand⟩,fol,handoff_counts hand counts,
      salt.trans (SameSalt.lower hand)⟩,peel_steps here halt steps⟩
  · exact .inl ⟨t,⟨r,zero⟩,here⟩
  · have back := LogCap.lower_back a req out counts
    have rej : Issued.Path h SignerLog.image True (fun _ => False) t :=
      LogCap.four_path (LogCap.lowerRow l) back.pc four
    exact (Arrived.halt_post here halt rej fun _ f => f.elim).elim

#print axioms join
#print axioms Record.arrived
#print axioms Advance.arrived
#print axioms splitRow
end Alias29.U2752.SignerLog.CapIssue.Payment
