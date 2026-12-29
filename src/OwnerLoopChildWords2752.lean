import OwnerLoopTurn2752
import SignOwnerAppendChildren
import HT3LoopPointerHistory2752

/-! Earlier link words survive the twin mark and the two pointer
stores of an owner append. Fresh children come from the two list
entries at the comparison, with their full machine-word values. -/

namespace Alias29.U2752.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open OwnerMatched (Site shift)
open HT3.Loop (Bounds Fields Keep Live refresh linkWord link_bounds)
open TopBatch (Items w read small Valid)
open TopBatch.Next (Frame Ready turns)
open Signer.Scan.Lower (children)
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {b : Word} {r : Nat} {s t u : MachineState} {g : HT3.Loop.Layout}
  {p m n i j k fuel blocks cycles : Nat} {xs ys zs : Items} {q : Hash}

open TopHash (start slot)
open HT3.Matched (old)

/-- Both child words come from the input lists of this same frame. -/
def FromLists (g : HT3.Loop.Layout) (s : MachineState) (pair : Word × Word) :=
  ∃ i < g.m, ∃ j < g.n, pair = (w (read s (g.row i)), w (read s (g.col j)))

/-- After adding b records, the previous n slots still have their
original links. Every new slot names a pair of input entries. -/
structure ChildTrace (g : HT3.Loop.Layout) (s t : MachineState) (n b : Nat) : Prop where
  previous : ∀ k < n, children t (w (g.a+32*k)) = children s (w (g.a+32*k))
  fresh : ∀ k, n ≤ k → k < n+b → FromLists g s (children t (w (g.a+32*k)))

private theorem unchanged16 (h : HT3.Matched.Table s n m) (out : Appended q b r s t n m)
    (apart : (slot s).toNat + 32 ≤ (TopCombine.used s).toNat) (lt : k < n) :
    t.getMem (old s k+16) = s.getMem (old s k+16) := by
  obtain ⟨u,ins,_,save⟩ := out.prior
  have count := h.count
  have hi := h.space.dest.hi
  have before := h.before
  have low := h.space.nodeFrame.lo
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have width : (16 : Word).toNat = 16 := rfl
  let a := old s k+16
  have addr : a.toNat = (start s).toNat+32*k+16 := by
    unfold a
    rw [BitVec.toNat_add_of_lt (by omega),atOld,width]
  have field : a ≠ alignToDword (u.getReg .x4 + 52) := by
    intro eq
    rw [eq,alignToDword_toNat,ins.regs .x4 (by decide),
      BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 52 < 2^64; omega),
      show (52 : Word).toNat = 52 from rfl] at addr
    omega
  have arr : a ≠ alignToDword (TopCombine.used u) := by
    intro eq
    rw [eq,alignToDword_toNat,(cursors h ins).1] at addr
    omega
  have same : t.getMem a = (TopCombine.inserted u (slot s)).getMem a := congrFun save.mem a
  rw [TopCombine.inserted,WordMem.setWord32_eq,MachineState.getMem_setMem_ne field,
    WordMem.setWord32_eq,MachineState.getMem_setMem_ne arr] at same
  refine same.trans (ins.mem a (.inr (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))
    (.inl (by omega)) ?_)
  intro j hj eq
  have atTwin := h.old hj
  have tag : (24 : Word).toNat = 24 := rfl
  rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
  omega

theorem Appended.links (out : Appended q b r s t n m) (h : Bounds g p m)
    (live : Live g p m n s xs i j) (pair : TopHash.PairReady s) :
    (∀ k < n, Signer.Scan.Lower.children t (w (g.a+32*k)) = Signer.Scan.Lower.children s (w (g.a+32*k))) ∧
    Signer.Scan.Lower.children t (w (g.a+32*n)) = (s.getReg .x17,s.getReg .x18) := by
  obtain ⟨table,pos,sep⟩ := live.table h
  have hi := g.array.2
  have apart : (slot s).toNat+32 ≤ (TopCombine.used s).toNat := by
    have := live.cur.valid.2
    rw [pos,live.cur.ready.position,small (by omega),small (by omega)]
    unfold TopBatch.Next.Layout.pos
    omega
  constructor
  · intro k lt
    have first : start s = w g.a := by
      have := g.frame.2.2
      have := g.children.2
      have := g.slots.2
      rw [HT3.Loop.startRead s _ h.aligned.1 (by omega) live.cur.ready.ctl.frame,
        live.cur.ready.data.start]
    have addr : w (g.a+32*k) = old s k := by rw [old,first,bv_ofNat_add]
    rw [addr,Signer.Scan.Lower.children,Signer.Scan.Lower.children,unchanged16 table out apart lt]
  · have size : MEMORY_BYTES < 2^32 := by decide
    have := pair.left.hi
    have := pair.right.hi
    rw [← pos]
    exact out.children table apart (by omega) (by omega)

theorem ChildTrace.ordinary (h : Bounds g p m) (cap : n ≤ g.r+g.cap) (f : Frame g s t) :
    ChildTrace g s t n 0 := by
  refine ⟨?_,by intros; omega⟩
  intro k lt
  obtain ⟨pos,al,hi⟩ := link_bounds (k := k) h (by omega)
  have := g.array.2
  have := g.frame.2.2
  have := g.children.2
  have same : t.getMem (linkWord g k) = s.getMem (linkWord g k) := by
    refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
    all_goals exact f _ ⟨by omega,by omega⟩ (by omega) (by omega)
  unfold linkWord at same
  rw [children,children,same]

#print axioms Appended.links
#print axioms ChildTrace.ordinary

end Alias29.U2752.OwnerLoop
