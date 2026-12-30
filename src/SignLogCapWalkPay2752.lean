import SignLogCapWalkExit2752

/-! The positive edge spends exactly one offer and none of the two
production allowances. The difference in ordinary credit leaves 56
cycles to resume the root cursor. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree Pair count regs query Children)
open Signer.Scan.Stores.OwnerOffer.Callback (Resume Veto Back)
open Signer.Scan.Attached.Route (height)
open SignerLog (image)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open OwnerStart (Retry Returned)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Tree} {z tree s t : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place} {a : Budget} {live : Live}


def afterOffer (a : Budget) (s : MachineState) (v : BitVec 256) : Budget :=
  ⟨a.pairs,a.menus,a.offers-1,a.ordinary-offerCost s v⟩

theorem paid_edge (retry : Retry z tree h mark fs i j p s)
    (link : l.link = (height p).link) (stack : s.getReg .x2 = 0x18d0)
    (ctrl : s.getReg .x3 = 0x100000) (ra : s.getMem 0x100000 = l.link)
    (pc : s.pc = l.base) (pair : Pair (regs s)) (tab : Signer.OfferZero.Table s)
    (more : count s ≠ 0) (small : pad s < 14)
    (balance : a.offers = (count s).toNat) (room : credit s ≤ a.ordinary)
    (selected : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) → ¬ Veto s →
      Signer.Scan.Stores.OwnerOffer.Callback.Back l t 1 → Children s (regs s) t → SelectedReturn t)
    (resume : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)) → Resume l s t →
      Retry z tree h mark fs i j p t → pad t < 14 →
      (count t).toNat + 1 = (count s).toNat →
      offerCost s (h (query s)) + 56 + credit t = credit s →
      live (afterOffer a s (h (query s))) t) :
    Edge h (Returned z tree h mark fs i j p) live a s := by
  obtain ⟨t,run,out⟩ := offer h pc ctrl stack ra more pair tab
  have left := debit_terminal (a := h (query s)) more small
  have pos := debit_positive more
  refine Edge.step .offer (offerCost s (h (query s))) (afterOffer a s (h (query s))) ?_ ?_ ?_
  · constructor <;> simp only [Ticket.fee,afterOffer] <;> omega
  · simp [Ticket.fee,Budget.fuel,Budget.blocks]
  · refine (run.bind (b' := 0) (o' := 0) ?_)
    rintro _ rfl
    apply FixedSegment.next
    rcases out with ⟨ok,notFour⟩|⟨_,back,flag,sp,keep⟩
    · have next := retry_callback retry ok.frame
      cases ok.exit with
      | stop four _ => exact (notFour four).elim
      | last _ _ back | veto _ _ back =>
        exact .inl (.inr ⟨next,back.1.trans link,ok.base,.inl back.2⟩)
      | select _ good back children => exact .inl (.inl (selected _ ok good back children))
      | resume no _ go =>
        have eq := debit_resume ok no more small
        exact .inr (resume _ ok go next (pad_resume ok no small).2 eq.1 eq.2)
    · exact .inl (.inr ⟨retry_callback retry keep,back.trans link,sp,.inl flag⟩)

#print axioms paid_edge
end Alias29.U2752.LogCap.OwnerWalk
