import SignLogBootCaller2752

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

theorem batchOccupied (batch : HT3.Loop.Batch im b g p m s t ys cc)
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
    ((readEndAt t hi).symm.trans stop) (fun _ hx => batchOccupied batch hx)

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
#print axioms batchOccupied
#print axioms readEndAt
#print axioms outputsOfList
#print axioms outputsBatch
#print axioms outputsTip
end Alias29.U2752.SignerLog.HT3Walk
