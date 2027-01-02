import HT3LoopFull2752
import HT3RootReturn2752

/-! The filter's surviving pointers give a readable root input range.
Recover eight-byte alignment from the append history, including reused
records, and prove that every surviving pointer names a zero TWIN flag. -/
namespace Alias29.U2752.HT3.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors)
open Loop (Layout)
set_option maxRecDepth 6500
set_option maxHeartbeats 1250000

variable {im : Image} {b : Word} {s t : MachineState} {g : Loop.Layout}
variable {p m n i j k d : Nat} {xs ys : Items} {c : ExecCost}

def aligned (xs : Items) := ∀ x ∈ xs.map Prod.fst, x%8 = 0

theorem append (a : aligned xs) (z : Nat) (al : z%8 = 0) :
    ∀ x ∈ xs.map Prod.fst ++ [z], x%8 = 0 := by
  intro x mem
  rcases List.mem_append.mp mem with old | fresh
  · exact a x old
  · rw [List.mem_singleton.mp fresh]; exact al

theorem action (act : TopBatch.Next.Action g s xs i j ys k)
    (al : g.a%8 = 0) (a : aligned xs) : aligned ys := by
  cases act with
  | @reuse u r _ _ _ _ _ =>
    unfold aligned
    rw [TopBatch.Next.extend,List.map_append]
    exact append a (g.a+32*r) (by omega)
  | _ => exact a

theorem history (tr : Loop.History im b g p m n s xs t ys c)
    (al : g.a%8 = 0) (a : aligned xs) : aligned ys := by
  induction tr with
  | finish => exact a
  | turn _ _ _ act _ ih => exact ih (action act al a)
  | @insert n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    unfold aligned
    rw [Loop.refresh_pointers]
    exact append a (g.a+32*n) (by omega)

private theorem output {zs : List Nat} (out : TopBatch.Output s d zs) (lt : i < zs.length) :
    read s (d+4*i) ∈ zs := by
  induction zs generalizing d i with
  | nil => simp at lt
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := out
    cases i with
    | zero => exact List.mem_cons.mpr (.inl head)
    | succ i =>
      rw [show d+4*(i+1) = d+4+4*i by omega]
      exact List.mem_cons.mpr (.inr (ih rest (by simpa using lt)))

private theorem kept {x : Nat} (mem : x ∈ survivors ys) : (x,0) ∈ ys := by
  induction ys with
  | nil => cases mem
  | cons item ys ih =>
    obtain ⟨p,f⟩ := item
    rw [survivors] at mem
    split at mem
    · rename_i eq
      subst f
      rcases List.mem_cons.mp mem with rfl|later
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih later)
    · exact List.mem_cons_of_mem _ (ih mem)

structure ListData (s : MachineState) (d n : Nat) : Prop where
  align : d%4 = 0
  bound : d+4*n ≤ 2^24
  slots : ∀ i < n, let x := read s (d+4*i)
    x%8 = 0 ∧ x+32 ≤ 2^24

theorem child (out : Loop.Batch im b g p m s t ys c) (al : g.a%8 = 0) :
    ListData t g.d (survivors ys).length ∧
      ∀ i < (survivors ys).length, read t (read t (g.d+4*i)+28) = 0 := by
  obtain ⟨u,q,_,trace,_⟩ := out.trace
  have a := history trace al (by simp [aligned])
  have size := out.size
  have count := TopBatch.survivors_length ys
  have hi := g.array.2
  refine ⟨⟨g.array.1,by omega,?_⟩,?_⟩
  · intro i lt
    have mem := kept (output out.output lt)
    have := (out.current _ _ mem).2.2.1
    exact ⟨a _ (List.mem_map.mpr ⟨_,mem,rfl⟩),by omega⟩
  · intro i lt
    exact (out.current _ _ (kept (output out.output lt))).2.2.2

theorem pointer (s : MachineState) (d i : Nat) :
    TopCombine.ptr s (TopCombine.addr (w d) i) = w (read s (d+4*i)) := by
  rw [TopCombine.ptr,show TopCombine.addr (w d) i + 0 = TopCombine.addr (w d) i from BitVec.add_zero _,TopCombine.addr,
    show w d + BitVec.ofNat 64 (4*i) = w (d+4*i) from bv_ofNat_add _ _]
  exact TopBatch.word_read _ _

theorem ListData.range (a : ListData s d n) :
    TopCombine.Range s (w d) (w (d+4*n)) n ∧
      ∀ i < n, (TopCombine.ptr s (TopCombine.addr (w d) i)).toNat % 8 = 0 := by
  have hi := a.bound
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [TopCombine.span,small (by omega)]
    exact ⟨a.align,hi⟩
  · rw [small hi,small (by omega)]
  · intro i lt
    obtain ⟨ok,bound⟩ := a.slots i lt
    rw [pointer,TopCombine.span,small (by omega)]
    exact ⟨by omega,bound⟩
  · intro i lt
    obtain ⟨ok,bound⟩ := a.slots i lt
    rw [pointer,small (by omega)]
    exact ok

#print axioms child
#print axioms ListData.range
end Alias29.U2752.HT3.Last
