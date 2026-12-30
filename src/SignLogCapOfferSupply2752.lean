import SignLogCapOfferLoop2752
import SignLogOfferStart2752
import SignLogCapCountRows2752

/-! See docs/reduction/LogCapOfferReserve2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Preserved)
open PathWindow (setupCost)
open Uniform2752.Digest (Place Mark)
open LogCap (extra rowCost CountedSupply Tables ScanAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {p : Place} {s old decoded : MachineState} {h : Hash} {n k : ℕ}

def OrientedAfter (h : Hash) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
    ∃ I, OrientedSearch h p l I ∧ ∀ w, LogHeap.First l v w →
      ∃ b o, I w b o ∧ b ≤ 2*totalRecords l ∧ 40 + setupCost l + o ≤ work l

theorem oriented_report (req : Request extra old decoded p n k l s)
    (tab : Tables s) (run : OrientedAfter h p l s) :
    ∃ t, Report extra p l s t ∧ Preserved s t ∧ Tables t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) := by
  obtain ⟨u,v,lead,built,front⟩ := LogCap.built req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨I,search,start⟩ := run u v lead built
  obtain ⟨w,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,hb,ho⟩ := start w ready
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have slotsEq := initial_slots ready
  obtain ⟨t,last,done⟩ := oriented_loop search init here (by omega) (by omega)
  have out := done.pre (keep.trans (installed ready))
  have tail : FixedSegment image h (Eq t) v (blocks l) (ordinary l) := by
    have step := first.fixed.bind (final := fun z => z = t) (b' := b + Attached.Route.LowerCall.slots w)
      (o' := o + 206*Attached.Route.LowerCall.slots w + reserve w)
      (by intro z e; change z = w at e; subst z; exact last)
    have flip := step.bind (final := Eq t) (b' := 0) (o' := 0)
      (fun z e => FixedSegment.next (Eq.symm (show z = t from e)))
    unfold reserve at flip
    rw [small] at flip
    exact flip.weaken (by omega) (by omega)
  have bound : FixedSegment image h (Eq t) v (LogCap.search l).1 (LogCap.search l).2 := by
    cases l <;> exact tail
  obtain ⟨a,d⟩ := LogCap.accounting l
  refine ⟨t,out.report extra_safe,out.frame,out.frame.counts tab,?_⟩
  rw [← a,← d,Nat.add_sub_cancel]
  exact front.bind fun z e => by cases e; exact bound

theorem oriented_supply {entry tree : MachineState} {mark : Mark} {i j : ℕ}
    (body : ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
      Uniform2752.GiveUp.Phys.selectPhys mark fs
        (h (Alias29.Contest.SaltWire.index entry h i)) = some p →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s → Tables s →
      OrientedAfter h p l s) : CountedSupply entry tree h mark i j l := by
  intro s fs old decoded p a sel req tab
  exact oriented_report req tab (body s fs old decoded p a sel req tab)

#print axioms oriented_report
#print axioms oriented_supply
end Alias29.U2752.SignerLog.Scan.Offers
