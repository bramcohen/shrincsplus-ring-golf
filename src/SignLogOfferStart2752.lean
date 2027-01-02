import SignLogOfferSupply2752
import WordMem


/-! See docs/reduction/SignLogOfferLoop2752.md. -/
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

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)


open LowerFrames (base length resumePC low)
open PathWindow (portOffers setupCost ports_prefix setup_prefix)
open Attached.Route (Request Report)
variable {v a old decoded : MachineState} {n k : Nat}

theorem installed (first : LogHeap.First l s t) : Preserved s t := by
  intro x hx
  apply first.mem
  · rintro rfl
    exact absurd hx (by unfold Safe; decide)
  · rintro rfl
    exact absurd hx (by unfold Safe; decide)
  · unfold LogHeap.Outside
    have start : 0x80000 ≤ base 1 := by decide
    have finish : base (length l+1) ≤ 0xff6000 := by cases l <;> decide
    unfold Safe at hx
    omega

theorem initial_slots (first : LogHeap.First l s t) : slots t = credit l := by
  change (extractWord32 (t.getMem 0xb2010) 0).toNat = _
  rw [first.count,low,(WordMem.extractWord32_replaceWord32_same _ _).1]
  cases l <;> rfl

theorem installed_pad (first : LogHeap.First l s t) : pad t = pad s := by
  unfold pad
  rw [first.mem _ (by decide) (by decide) (.inl (by decide))]

theorem begin_search (h : Hash) (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) :
    ∃ t, Span h l s t 0 (40+setupCost l) (0+(40+setupCost l)) ∧
      LogHeap.First l s t ∧ Environment l t ∧ pad t = 0 := by
  obtain ⟨v,pre,calls,ports⟩ := ports_prefix h pc
  obtain ⟨d,lead⟩ := recover pre calls
  have bound := max_cycles lead
  obtain ⟨t,j,c,run,le,lim,path,tr,first⟩ := setup_prefix h ports
  have saved := first.mem 0xb2000 (by decide) (by decide) (.inr (by cases l <;> decide))
  have frame := installed first
  refine ⟨t,⟨?_,_,_,pre.trans path,calls.trans tr,by omega,fun _ _ => trivial⟩,first,
    ⟨first.state.trans env.state,saved.trans env.link,frame.counts env.tab⟩,
    (installed_pad first).trans zero⟩
  exact (FixedSegment.steps (lead.trans run)
    (FixedSegment.next (post := fun w => w = t) rfl)).weaken le_rfl (by omega)

theorem after_builder (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (lead : LowerFrames.Leaf l (resultPC l) s a)
    (built : Leaf.Built l h a t) :
    t.pc = resumePC l ∧ Environment l t ∧ pad t = 0 ∧ Preserved s t := by
  have saved : Preserved s t := by
    intro x safe
    refine (built.fixed x ?_).trans (lead.mem x ?_ ?_)
    · unfold LowerLeaf.All.Protected
      unfold Safe at safe
      omega
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
    · rintro rfl; exact absurd safe (by unfold Safe; decide)
  refine ⟨built.pc.trans ?_,⟨built.stack.trans ((lead.kept _ (by decide)).trans req.base),
    (built.fixed _ (by unfold LowerLeaf.All.Protected; decide)).trans lead.saved,
    saved.counts tab⟩,?_,saved⟩
  · rw [lead.ret]
    cases l <;> rfl
  · unfold pad
    rw [built.fixed _ (by unfold LowerLeaf.All.Protected; decide),
      lead.mem _ (by decide) (by decide),req.pad]
    rfl

def Seek (h : Hash) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∃ I, Search h p l I ∧ ∀ t, LogHeap.First l s t →
    ∃ b o, I t b o ∧ b ≤ 2*totalRecords l ∧ 40 + setupCost l + o ≤ work l

theorem from_seek (pc : s.pc = resumePC l) (env : Environment l s)
    (zero : pad s = 0) (seek : Seek h p l s) : ResultAt h p l s := by
  obtain ⟨I,search,start⟩ := seek
  obtain ⟨t,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,blocks,cycles⟩ := start t ready
  exact supply search first (installed ready) here (initial_slots ready) small init (by omega) cycles

end Alias29.U2752.SignerLog.Scan.Offers
