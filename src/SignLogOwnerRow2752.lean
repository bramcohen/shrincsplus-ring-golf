import SignLogOwnerTerminal2752

/-! The owner row from 0x69cc to a closed execution or retry.
See SignLogOwnerCycles2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def SelectedReturn (s : MachineState) : Prop :=
  ∃ (l : Height) (r k : ℕ) (p : Lower.Pairs), OwnerCodec.Returned l r k p s ∧
    k + height l = 36 ∧ Reveal.Opening.Ready (OwnerCodec.tip r p s)

theorem Typed.selected_return {s : MachineState} (ok : Typed s) : SelectedReturn s := by
  obtain ⟨l,r,k,p,_,_,back,count,ready,_⟩ := ok
  exact ⟨l,r,k,p,back,count,ready⟩

def searchOrdinary : ℕ :=
  11*(173287348-12250^2) + 2560*24500 + 764*63620 + 206*1150000

theorem owner_row {im : Image} {h : Hash} {s : MachineState}
    {menu search failed cut : MachineState → Prop}
    (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3)
    (ring : FixedSegment im h menu s 807293 45051910)
    (menus : ∀ u, menu u → FixedSegment im h search u (13504*49) (13504*2630))
    (seek : ∀ u, search u → FixedSegment im h (fun t => SelectedReturn t ∨ failed t)
      u (2*63620+1150000) searchOrdinary)
    (retry : ∀ u, failed u → FixedSegment im h cut u 0 4000000) :
    FixedSegment im h cut s 2746229 688266438 := by
  have close : ∀ t, SelectedReturn t ∨ failed t → FixedSegment im h cut t 0 4000000 := by
    rintro t (⟨l,r,k,p,back,count,ready⟩ | fail)
    · have run : FixedSegment im h cut t 0 84945 :=
        selected_segment shared code (reject_post reject) back count ready
      exact run.weaken le_rfl (by decide)
    · exact retry t fail
  exact ((ring.bind menus).bind seek).bind close

#print axioms Typed.selected_return
#print axioms owner_row
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
