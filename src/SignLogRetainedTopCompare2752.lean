import SignLogRetainedTopOrder2752

/-! See SignLogRetainedTopRoute2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open PathWire (profile topCount)
open Uniform2752.Digest (Place layout)
open Verifier.Descriptors (profileIndex)
open Verifier.Reference.Selected (leafWord)
open Verifier.PathBudget (width start repeats leafIndex treeKind shallow cutoff)
open SignerLog.HT3Walk (WalkCopy savedValue savedHeader savedTag)
open SignerLog.HT3Clear (TopStart)
variable {x : Paid} {d w z s i a t : MachineState} {r : Retained x d w z s i}
  {p : Place} {K : Fin 4} {m j : Nat}

open Alias29.U2752.LogHeap.Logical.Traverse (stepDirection)
open Alias29.U2752.LogCap.BootProof (FirstSeek)
open Attached.Route.HeadTrail (labels)

theorem topNeighbors (p : Place) (j : Nat) :
    let n := HT3.node p.2.2.2.val (j+1)
    let y := HT3.node p.2.2.2.val j
    let z := HT3.sibling p.2.2.2.val j
    (y = 2*n ∧ z = 2*n+1) ∨ (y = 2*n+1 ∧ z = 2*n) := by
  have step := HT3.node_split p.2.2.2.val j
  unfold HT3.left at step
  dsimp only [HT3.sibling,HT3.left]
  split <;> omega

theorem TopRun.compare (run : TopRun x d a t)
    (lt : m < topCount (profile x.p)) :
    ∃ b, StoredTag (savedValue d (HT3.node x.p.2.2.2.val (m+1))) (topPathMod (profile x.p) m) b ∧
      StoredTag (savedValue d (HT3.sibling x.p.2.2.2.val (m+1))) (topPathMod (profile x.p) m) b := by
  have len := topLength x.p
  let n := HT3.node x.p.2.2.2.val (m+2)
  obtain ⟨lo,_,hi⟩ := HT3.node_bounds x.p.2.2.2.isLt (by omega : m+2 ≤ HT3.top x.p.2.2.2.val)
  have low : 2 ≤ n := lo
  have high : n < 412 := hi (by omega)
  have eq := run.walk.pairTags run.first.loaded run.boot (by omega : 1 ≤ n) high
  have l := run.walk.tagAt run.first.loaded (by omega : 2 ≤ 2*n) (by omega)
  have e := run.walk.tagAt run.first.loaded (by omega : 2 ≤ 2*n+1) (by omega)
  have md : Alias29.U2752.HT3.Frames.modulus n = topPathMod (profile x.p) m :=
    (topParentBand x.p lt).2
  rw [show 2*n/2 = n by omega,md,eq] at l
  rw [show (2*n+1)/2 = n by omega,md] at e
  rcases topNeighbors x.p (m+1) with ⟨one,two⟩|⟨one,two⟩
  · rw [one,two]
    exact ⟨_,l,e⟩
  · rw [one,two]
    exact ⟨_,e,l⟩

theorem TopRun.compared (run : TopRun x d a t) (r : Retained x d w z s i) :
    Compared r 4 := by
  intro m hm j pos _
  rw [r.idx,(topCounts _).1] at hm
  rw [r.idx] at pos ⊢
  have modEq : topPathMod (profile x.p) m = Wire.pathMod (profile x.p) j := by
    unfold topPathMod
    congr 1
    apply Fin.ext
    exact (congrArg (· % 36) pos.symm).trans (Nat.mod_eq_of_lt j.isLt)
  rw [← modEq]
  change ∃ b, StoredTag (savedValue d (HT3.node x.p.2.2.2.val (m+1))) _ b ∧
    StoredTag (BitVec.ofNat 128 (readSibling d (HT3.ptr (HT3.sibling x.p.2.2.2.val (m+1))))) _ b
  rw [pack_read]
  exact run.compare hm

theorem TopRun.later (run : TopRun x d a t) (head : KeptHead r)
    (lt : m < repeats (profileIndex r.a) 4) :
    PairWriteAt x.h (foldHeader (treeKind 3) (r.dirAt 3 >>> m)
      (BitVec.ofNat 64 (shallow (profileIndex r.a) 3 + 1) + BitVec.ofNat 64 m))
      (Verifier.DrawEntry.tree r.a 3) (rawPair r 4 (r.nodes 4) (r.dirAt 3) m)
      (r.nodes 4 (m+1)) := by
  rw [r.idx,(topCounts _).2.1] at lt
  have len := topLength x.p
  obtain ⟨lo,_,hi⟩ := HT3.node_bounds x.p.2.2.2.isLt (by omega : m+2 ≤ HT3.top x.p.2.2.2.val)
  rw [← r.topFold lt,head.topTreeZero,r.topRaw lt]
  exact (run.walk.pairAt run.first.loaded run.boot lo (hi (by omega))).1

theorem TopRun.firstMerge (run : TopRun x d a t) (head : KeptHead r) :
    PairWriteAt x.h (mergeHeader 2 3 ((leafIndex 3 (leafWord r.a 3)).toNat / 2)
      (shallow (profileIndex r.a) 3)) (Verifier.DrawEntry.tree r.a 3)
      (Verifier.TreeHead.children 3 (leafWord r.a 3) (savedValue d (HT3.leaf x.p.2.2.2.val))
        (BitVec.ofNat 128 (labels r.pr 3))) (r.nodes 4 0) := by
  have len := topLength x.p
  obtain ⟨lo,_,hi⟩ := HT3.node_bounds x.p.2.2.2.isLt (by omega : 1 ≤ HT3.top x.p.2.2.2.val)
  rw [← r.topFirstHeader,head.topTreeZero,r.topChildren]
  exact (run.walk.pairAt run.first.loaded run.boot lo (hi (by omega))).1

#print axioms topNeighbors
#print axioms TopRun.compare
#print axioms TopRun.compared
#print axioms TopRun.later
#print axioms TopRun.firstMerge
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
