import SignLogOfferStart2752

/-! See docs/reduction/SignLogOfferLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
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

end Alias29.U2752.SignerLog.Scan.Offers
