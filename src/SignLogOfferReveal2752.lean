import SignLogOfferStart2752
import SignLogHeadRequest2752
namespace Alias29.U2752.SignerLog.Scan.Offers
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Safe)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {l : Layer} {p : Place} {s old decoded : MachineState} {h : Hash}
    {n k : Nat} {A : Word → Prop}

theorem paired_preserved (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (safe : ∀ x, A x → Safe x)
    (run : ∀ u v, LowerFrames.Leaf l (resultPC l) s u →
      Leaf.Built l h u v → Seek h p l v) :
    ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
      ∃ t, Report A p l s t ∧ Attached.Route.LowerCall.Preserved s t ∧ FixedSegment image h (Eq t) v (blocks l) (ordinary l) := by
  intro u v lead built
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨I,search,start⟩ := run u v lead built
  obtain ⟨w,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,hb,ho⟩ := start w ready
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have slotsEq := initial_slots ready
  obtain ⟨t,last,done⟩ := loop search init here (by omega) (by omega)
  have out := done.pre (keep.trans (installed ready))
  refine ⟨t,out.report safe,out.frame,?_⟩
  have path := (first.thenSpan last).fixed
  have back := path.bind (final := Eq t) (b' := 0) (o' := 0)
    (fun z e => FixedSegment.next (Eq.symm (show z = t from e)))
  refine back.weaken (by omega) ?_
  unfold reserve
  rw [small]
  omega

theorem paired (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (safe : ∀ x, A x → Safe x)
    (run : ∀ u v, LowerFrames.Leaf l (resultPC l) s u →
      Leaf.Built l h u v → Seek h p l v) :
    ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
      ∃ t, Report A p l s t ∧ FixedSegment image h (Eq t) v (blocks l) (ordinary l) := by
  intro u v lead built
  obtain ⟨t,out,_,tail⟩ := paired_preserved req tab safe run u v lead built
  exact ⟨t,out,tail⟩

theorem search_run (req : Request LogCap.extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s))
    (run : ∀ u v, LowerFrames.Leaf l (resultPC l) s u →
      Leaf.Built l h u v → Seek h p l v) : LogCap.SearchRun h LogCap.extra p l s := by
  have out := paired req tab extra_safe run
  cases l <;> exact out
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Request Report Saved cursor)
open Attached.Route.LowerCall (Preserved Safe)
open Uniform2752.Digest (Place)
open LogCap (extra rowCost revealEntry)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Layer} {p : Place} {s old decoded : MachineState} {h : Hash} {n k : Nat}

def SearchAfter (h : Hash) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v → Seek h p l v

theorem counted_report (req : Request extra old decoded p n k l s)
    (tab : allCounts (Bitmap.mem s)) (run : SearchAfter h p l s) :
    ∃ t, Report extra p l s t ∧ Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) := by
  obtain ⟨u,v,lead,built,front⟩ := LogCap.built req h
  obtain ⟨t,out,keep,tail⟩ := paired_preserved req tab extra_safe run u v lead built
  have bound : FixedSegment image h (Eq t) v (LogCap.search l).1 (LogCap.search l).2 := by
    cases l <;> exact tail
  obtain ⟨a,b⟩ := LogCap.accounting l
  refine ⟨t,out,keep,keep.counts tab,?_⟩
  rw [← a,← b,Nat.add_sub_cancel]
  exact front.bind fun w eq => by cases eq; exact bound

theorem counted_reveal (lower : l ≠ .ht2) (pc : s.pc = revealEntry l)
    (prev : Saved extra old decoded p n k s) (dst : s.getMem 0x1908 = HT3.dst (cursor p l))
    (tab : allCounts (Bitmap.mem s))
    (body : ∀ u, Request extra old decoded p n k l u → allCounts (Bitmap.mem u) →
      SearchAfter h p l u) :
    ∃ u t, Request extra old decoded p n k l u ∧ Report extra p l u t ∧
      Preserved s t ∧ allCounts (Bitmap.mem t) ∧
      FixedSegment image h (Eq t) s (rowCost l).1 (4 + ((rowCost l).2 - 3082492)) := by
  obtain ⟨u,run,req,mem⟩ := LogCap.reveal_request lower pc prev LogCap.extra_skip dst
  have same : Preserved s u := by
    intro x safe
    apply mem
    rintro rfl
    exact absurd safe (by unfold Safe; decide)
  have next := same.counts tab
  obtain ⟨t,out,keep,table,path⟩ := counted_report req next (body u req next)
  exact ⟨u,t,req,out,same.trans keep,table,FixedSegment.steps run path⟩
end
end Alias29.U2752.SignerLog.Scan.Offers
