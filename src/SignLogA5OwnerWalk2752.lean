import SignLogA5OfferPair2752
import SignLogOwnerExit2752

/-! Charge ordinary owner steps and transport the paired memory invariants.
See SignLogA5RootScan2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (ownerRegion regionFrame credit)
open Alias29.U2752.Retained (Kept)
open Issue (ownerStop Prefix)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

structure StableWords (s t : MachineState) : Prop where
  region : regionFrame s t
  pos : t.getMem 0x100008 = s.getMem 0x100008
  pad : t.getMem 0x18f8 = s.getMem 0x18f8
  count : t.getMem 0x100010 = s.getMem 0x100010

variable {s t u v a b : MachineState} {h : Hash} {p : Place} {n m L R : ℕ}

theorem StableWords.quiet (f : StableWords s t) : OwnerQuiet s t := by
  refine ⟨⟨fun q hq => f.region q (by unfold ownerRegion; omega),
    fun q hq => f.region q (by unfold ownerRegion; omega),
    fun q hq => f.region q (by unfold ownerRegion; have := hq.bounds; omega),f.pos⟩,?_,f.pad⟩
  unfold Stores.OwnerOffer.count
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,
    show alignToDword 0x100010 = 0x100010 from rfl,f.count]

theorem StableWords.kept (f : StableWords s t) : Kept s t :=
  .of_frame fun q hq => f.quiet.high q ((by decide : 0x800000 ≤ 0x830000).trans hq.1)

structure OwnerWalk (h : Hash) (p : Place) (s t u v : MachineState) (n : ℕ) : Prop where
  left : StableWords s u
  right : StableWords t v
  physicalRun : ∃ i, good h ownerStop (.leaf p) s u i ∧ i ≤ n
  modelRun : ∃ j, good h ownerStop (.leaf p) t v j ∧ j ≤ n

theorem OwnerWalk.physical (f : OwnerWalk h p s t u v n) :
    ∃ i, Prefix image h ownerStop s u i ∧ i ≤ n := by
  obtain ⟨i,path,le⟩ := f.physicalRun
  exact ⟨i,path.1,le⟩

#print axioms OwnerWalk.physical

theorem OwnerWalk.ordinary {i j : ℕ} (h : Hash) (p : Place)
    (left : StableWords s u) (right : StableWords t v)
    (l : Steps image s i i u) (r : Steps image t j j v) (li : i ≤ n) (rj : j ≤ n)
    (out : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (same : v.pc = u.pc) :
    OwnerWalk h p s t u v n := by
  have dry := drySteps (Issue.OwnerExit.stopped h r (by rw [same]; exact out)) r
  have first := drySteps (Issue.OwnerExit.stopped h l out) l
  exact ⟨left,right,⟨i,⟨first.1,[],first.2,by simp⟩,li⟩,j,⟨dry.1,[],dry.2,by simp⟩,rj⟩

theorem OwnerWalk.held (f : OwnerWalk h p s t u v n) (k : Held a b s t) :
    Held a b u v := k.quiet f.left.quiet f.right.quiet

theorem OwnerWalk.prepend {P : MachineState → Prop} (f : OwnerWalk h p s t u v n)
    (tail : pairBudgetFor P h p u v (L + credit u) (R + credit v)) :
    pairBudgetFor P h p s t (L+n + credit s) (R+n + credit t) := by
  obtain ⟨i,pl,li⟩ := f.physicalRun
  obtain ⟨j,pr,rj⟩ := f.modelRun
  rw [f.left.quiet.cost,f.right.quiet.cost] at tail
  exact tail.prepend pl f.left.region.lower f.left.quiet.tables f.left.kept pr (by omega) (by omega)

theorem OwnerBlockRun.prependWalk {P : MachineState → Prop} {B blocks i : ℕ}
    (tail : OwnerBlockRun P h p u B) (walk : OwnerWalk h p s t u v n)
    (path : GoodBlocks h ownerStop (.leaf p) s u i blocks) :
    OwnerBlockRun P h p s (blocks+B) :=
  tail.prepend path walk.left.region.lower walk.left.quiet.tables walk.left.kept

theorem OwnerBlockRun.prependDry {P : MachineState → Prop} {B i : ℕ}
    (tail : OwnerBlockRun P h p u B) (walk : OwnerWalk h p s t u v n)
    (path : Dry h s u i) : OwnerBlockRun P h p s B := by
  simpa only [Nat.zero_add] using tail.prependWalk walk (GoodBlocks.dry path.1 path.2)

#print axioms StableWords.quiet
#print axioms StableWords.kept
#print axioms OwnerWalk.ordinary
#print axioms OwnerWalk.held
#print axioms OwnerWalk.prepend
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
