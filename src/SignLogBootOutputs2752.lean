import SignLogHT3WalkBudget2752
import SignLogTraversalBanks2752
import HT3FinalRoot2752

/-! Output pointers are below the actual END. See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w survivors)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {im : Image} {b : Word} {s t : MachineState} {g : HT3.Loop.Layout}
  {p m n j a d : Nat} {ys : TopBatch.Items} {cc : ExecCost}

theorem History.occupied {xs : TopBatch.Items}
    (tr : HT3.Loop.History im b g p m n s xs t ys cc) :
    g.r ≤ n → (∀ x ∈ xs, ∃ i < n, x.1 = g.a + 32*i) →
      ∀ y ∈ ys, ∃ i < n + cc.blocks, y.1 = g.a + 32*i := by
  induction tr with
  | finish =>
    intro _ old
    exact old
  | turn pc live run action rest ih =>
    intro low old
    simp only [ExecCost.add, Nat.zero_add]
    apply ih low
    cases action with
    | reuse live q lt prev hit =>
      intro x hx
      simp only [TopBatch.Next.extend, TopBatch.singleton, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact old x hx
      · exact ⟨_,lt.trans_le low,rfl⟩
    | _ => exact old
  | insert pc live pair call a reply saved cost rest ih =>
    intro low old
    simp only [ExecCost.add,Nat.zero_add,← Nat.add_assoc]
    apply ih (by omega)
    intro x hx
    simp only [HT3.Loop.refresh, HT3.Loop.flag, List.mem_append, List.mem_map,
      List.mem_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | rfl
    · obtain ⟨i,lt,eq⟩ := old y hy
      exact ⟨i,by omega,eq⟩
    · exact ⟨_,Nat.lt_succ_self _,rfl⟩

theorem batchOutputOccupied (batch : HT3.Loop.Batch im b g p m s t ys cc)
    {x : Nat} (sel : x ∈ survivors ys) : ∃ i < g.r + cc.blocks, x = g.a + 32*i := by
  obtain ⟨u,c,_,tr,rfl⟩ := batch.trace
  obtain ⟨v,hv⟩ := mem_survivors' sel
  simpa only [ExecCost.add,Nat.zero_add] using
    History.occupied tr le_rfl (by simp) (x,v) hv

def OutputsAt (t : MachineState) (j : Nat) : Prop :=
  ∀ i : Nat, read t (node j+48) + 4*i < read t (node j+52) →
    InList t j (w (read t (read t (node j+48) + 4*i)))

theorem readEndAt (s : MachineState) (hi : j < 824) :
    read s (node j+4) = listEnd s j := by
  have e := read_end s hi
  rw [frame_nat (by omega)] at e
  exact e

theorem outputsOfList {xs : List Nat} (out : read t (node j+48) = d)
    (used : read t (node j+52) = d + 4*xs.length) (data : TopBatch.Output t d xs)
    (start : listStart t j = a) (stop : listEnd t j = a + 32*n)
    (slots : ∀ x ∈ xs, ∃ i < n, x = a + 32*i) : OutputsAt t j := by
  intro i lt
  rw [out] at lt ⊢
  obtain ⟨k,hk,eq⟩ := slots _ (Output.get data (i := i) (by omega))
  have bound : read t (d+4*i) < 2^32 := BitVec.isLt _
  refine ⟨k,?_,by omega⟩
  rw [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),eq,start]

theorem outputsBatch (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (site : g.f = node j) (input : HT3.Loop.Input g p m s)
    (batch : HT3.Loop.Batch im b g p m s t ys cc) : OutputsAt t j := by
  have pool' := (pool.batch lo hi site input batch).1
  obtain ⟨first,out,_⟩ := pool j lo hi
  obtain ⟨first',out',_⟩ := pool' j lo hi
  rw [← site,input.start] at first
  rw [← site,input.out] at out
  have used := batch.used
  have stop := batch.endEq
  rw [site] at used stop
  exact outputsOfList (out'.trans out.symm) used batch.output
    ((readStart t hi).symm.trans (first'.trans first.symm))
    ((readEndAt t hi).symm.trans stop) (fun _ hx => batchOutputOccupied batch hx)

theorem outputsTip (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) : OutputsAt t j := by
  have pool' := (pool.tip lo hi input done).1
  obtain ⟨first,out,_⟩ := pool j lo hi
  obtain ⟨first',out',_⟩ := pool' j lo hi
  rw [input.first] at first
  rw [input.out] at out
  obtain ⟨low,_⟩ := allocation hi
  have same : read t (node j+4) = read s (node j+4) :=
    done.words _ ⟨by unfold node; omega,by unfold node; omega⟩ (by omega) (by omega)
      (.inl (by unfold node; omega))
  exact outputsOfList (out'.trans out.symm) done.used done.data
    ((readStart t hi).symm.trans (first'.trans first.symm))
    ((readEndAt t hi).symm.trans (same.trans input.last)) (fun _ hx => survivor_slot hx)

#print axioms History.occupied
#print axioms batchOutputOccupied
#print axioms readEndAt
#print axioms outputsOfList
#print axioms outputsBatch
#print axioms outputsTip
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (read w survivors prepared)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000

def RootRows (t : MachineState) (m n : Nat) : Prop :=
  (OutputsAt t 2 → ∀ i < m, InList t 2 (HT3.Root.left t i)) ∧
  (OutputsAt t 3 → ∀ j < n, InList t 3 (HT3.Root.right t j))

theorem lastRows {s t : MachineState} {g : HT3.Loop.Layout} {m d n : Nat}
    {im : Image} {b ra : Word} {ys : TopBatch.Items} {c : ExecCost}
    (input : HT3.Loop.Input g 0x92040 m s) (ctx : HT3.Last.Context s g ra d n)
    (out : HT3.Loop.Batch im b g 0x92040 m s t ys c) :
    RootRows t (survivors ys).length n := by
  have lo := ctx.heap
  have addr := ctx.last
  have x4 := out.cursor
  rw [addr] at x4
  have used := out.used
  rw [addr] at used
  have keep (z : Nat) (ok : TopBatch.Valid z) (low : 0x92050 ≤ z) (high : z ≤ 0x920f4)
      (ne : z ≠ 0x92084) (ne' : z ≠ 0x920ac) (ne'' : z ≠ 0x920b4) :
      read t z = read s z :=
    out.unchanged z ok (by omega) (by omega) (by omega) (by omega) (by omega)
  have kids := (keep 0x92050 (by unfold TopBatch.Valid; decide) le_rfl
    (by decide) (by decide) (by decide) (by decide)).trans ctx.left
  have start := input.out
  rw [addr] at start
  have l := (keep 0x920b0 (by unfold TopBatch.Valid; decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans start
  have r := (keep 0x920f0 (by unfold TopBatch.Valid; decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ctx.out
  have re := (keep 0x920f4 (by unfold TopBatch.Valid; decide) (by decide)
    le_rfl (by decide) (by decide) (by decide)).trans ctx.used
  have child : TopCombine.child t = 0x92080 := by
    rw [TopCombine.child,x4]
    exact (TopBatch.word_read t 0x92050).trans (congrArg w kids)
  have x28 : (prepared t).getReg .x28 = 0x92080 := child
  have x29 : (prepared t).getReg .x29 = w (read t 0x920b0) := by
    change TopCombine.read t (TopCombine.child t + 48) = _
    rw [child]
    exact TopBatch.word_read t 0x920b0
  have rs : TopCombine.rightStart (prepared t) = w (read t 0x920f0) := by
    rw [TopCombine.rightStart,x28]
    exact TopBatch.word_read t 0x920f0
  constructor
  · intro arr i hi
    rw [HT3.Root.left,TopCombine.lp,x29,TopCombine.addr,TopCombine.ptr,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,
      show w (read t 0x920b0) + BitVec.ofNat 64 (4*i) = w (read t 0x920b0+4*i) from bv_ofNat_add _ _]
    rw [TopBatch.word_read]
    apply arr i
    change read t 0x920b0 + 4*i < read t 0x920b4
    change read t 0x920b4 = g.d + 4*(survivors ys).length at used
    rw [used,l]
    omega
  · intro arr i hi
    rw [HT3.Root.right,TopCombine.rp,rs,TopCombine.addr,TopCombine.ptr,show (0 : Word) = 0#64 from rfl,BitVec.add_zero,
      show w (read t 0x920f0) + BitVec.ofNat 64 (4*i) = w (read t 0x920f0+4*i) from bv_ofNat_add _ _]
    rw [TopBatch.word_read]
    apply arr i
    change read t 0x920f0 + 4*i < read t 0x920f4
    omega

#print axioms lastRows
end Alias29.U2752.SignerLog.HT3Walk
