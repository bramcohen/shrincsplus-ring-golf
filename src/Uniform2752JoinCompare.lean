import Uniform2752JoinAction
import Uniform2752JoinRecover
import TopBatchInternal2752

/-! The input arrays name child cells, and labels are loaded indirectly.
Old-pair equality uses both child addresses, not just equal labels. -/

namespace Alias29.U2752.JoinAction
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value pack agree)
open Uniform2752.JoinStore
open JoinRecover (Child PairAt pair_eq)
open TopBatch (Items w read)
open TopBatch.Next (Layout Cursor)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

def values (l : Child) := l.batch.map l.value

def ArrayAt (s : MachineState) (pos : Nat → Nat) (c : Child) (m : Nat) :=
  ∀ i (hi : i < (values c).length),
    (∃ x ∈ c.batch, (values c)[i] = c.value x ∧ read s (pos i) = c.ref x) ∧
    read s (read s (pos i)+24) = (values c)[i].val % 2^120 % m

def Old (g : TopBatch.Next.Layout) (s : MachineState) (l r : Child) (A : List Body) :=
  ∀ z (hz : z < A.length), PairAt l r A[z]
    (w (read s (g.a+32*z+16))) (w (read s (g.a+32*z+20)))

variable {l r : Child} {A : List Body} {g : TopBatch.Next.Layout} {i j m : Nat}
  {s u : MachineState} {xs : Items}

theorem word_val (s : MachineState) (a : Nat) : (w (read s a)).toNat = read s a := by
  have lt := (s.getWord32 (w a)).isLt
  rw [TopBatch.read,TopBatch.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem label {a : Nat} {reg : Reg} (p : s.getReg reg = w a) :
    (TopCombine.label s reg).toNat = read s (read s a+24) := by
  rw [TopCombine.label,TopCombine.pointed,p,show w a + 0 = w a from BitVec.add_zero _,
    TopBatch.word_read,show w (read s a)+24 = w (read s a+24) from bv_ofNat_add _ _,
    TopBatch.word_read,word_val]

theorem Old.query (old : Old g s l r A) (q : TopBatch.Next.Query g s u i j)
    (z : Nat) (hz : z < A.length) :
    PairAt l r A[z] (TopCombine.read u (TopCombine.slot u z+16))
      (TopCombine.read u (TopCombine.slot u z+20)) := by
  have mem (a : Word) : TopCombine.read u a = TopCombine.read s a := by
    simp only [TopCombine.read,MachineState.getWord32,MachineState.getMem,q.mem]
  rw [TopCombine.slot,q.start,show w g.a+BitVec.ofNat 64 (32*z) = w (g.a+32*z)
    from bv_ofNat_add _ _,mem,mem,show w (g.a+32*z)+16 = w (g.a+32*z+16)
    from bv_ofNat_add _ _,show w (g.a+32*z)+20 = w (g.a+32*z+20)
    from bv_ofNat_add _ _,TopBatch.word_read,TopBatch.word_read]
  exact old z hz

theorem query_pair (left : ArrayAt s g.row l m) (right : ArrayAt s g.col r m)
    (li : i < (values l).length) (rj : j < (values r).length)
    (q : TopBatch.Next.Query g s u i j) :
    PairAt l r (pack (values l)[i] (values r)[j]) (u.getReg .x17) (u.getReg .x18) := by
  obtain ⟨x,hx,vx,px⟩ := (left i li).1
  obtain ⟨y,hy,vy,py⟩ := (right j rj).1
  exact ⟨x,List.mem_append_right _ hx,y,List.mem_append_right _ hy,
    congrArg₂ pack vx vy,by rw [q.left,word_val,px],by rw [q.right,word_val,py]⟩

theorem comparisons (c : Cursor g s xs i j) (left : ArrayAt s g.row l m)
    (right : ArrayAt s g.col r m) (old : Old g s l r A) :
    Compare g s (values l) (values r) (agree m) pack A i j := by
  constructor
  · intro li rj
    have eq : TopCombine.label s .x29 = TopCombine.label s .x31 ↔
        (TopCombine.label s .x29).toNat = (TopCombine.label s .x31).toNat :=
      ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
    rw [eq,label c.left,label c.right,(left i li).2,(right j rj).2,agree,decide_eq_true_eq]
  · intro li rj u q z hz
    exact pair_eq (old.query q z hz) (query_pair left right li rj q)

#print axioms comparisons
end
end Alias29.U2752.JoinAction
