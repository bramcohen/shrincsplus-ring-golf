import SignOwnerBatchRoot
import TopCombineRows
import OwnerLoopSites2752

/-! Pointer lists for the second pass at an owner root. A cursor
remembers the unvisited suffix of each list and the whole right
list, which must restart after each left increment. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (Kept span read Outer pointed)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1300000

variable {s t : MachineState} {h : Tree} {p q x : Word} {l r k : Nat}

def atPC (h : Tree) := TopCombine.addrAt true (loc h.seek 90)
def first (s : MachineState) := read s (0x101080 + 112)
def limit (s : MachineState) := read s (0x101080 + 116)

theorem flow (h : Tree) : TopCombine.Flow image (loc h.seek 90) true :=
  OwnerLoop.flow (Callback.batch_site h)

theorem right_pc (h : Tree) : atPC h 324 = h.rightOut :=
  OwnerLoop.at_compare.trans (Callback.batch_right h)

/-- The frame fields and the two lists survive a call to HT0. -/
def Heap (s t : MachineState) :=
  ∀ x : Word, 0x101000 ≤ x.toNat → read t x = read s x

theorem stable (keep : Kept s t) : Heap s t := fun x _ => keep.read x

theorem restored {a : BitVec 256} (done : Callback.Done h s t a) : Heap s t := by
  intro x hx
  have high : 0x101000 ≤ (alignToDword x).toNat := by rw [alignToDword_toNat]; omega
  unfold TopCombine.read MachineState.getWord32
  rw [done.frame (alignToDword x) ⟨.inr (by omega),.inr (by omega),.inr (by omega),?_⟩ ?_]
  all_goals intro e; rw [e] at high; exact absurd high (by decide)

/-- Four-byte pointers in [p,q), each addressing an actual owner record. -/
structure Suffix (s : MachineState) (p q : Word) (n : Nat) : Prop where
  low : 0x104000 ≤ p.toNat
  space : span p (4*n)
  last : q.toNat = p.toNat + 4*n
  valid : ∀ z : Word, p.toNat ≤ z.toNat → z.toNat < q.toNat → z.toNat % 4 = 0 →
    Entry (read s z)

theorem Suffix.move (u : Suffix s p q k) (heap : Heap s t) : Suffix t p q k := by
  refine ⟨u.low,u.space,u.last,?_⟩
  intro z lo hi al
  rw [heap z (by have := u.low; omega)]
  exact u.valid z lo hi al

theorem Suffix.done (u : Suffix s p q 0) : p.ult q = false := by
  simp [BitVec.ult,u.last]

theorem Suffix.live (u : Suffix s p q (k+1)) :
    p.ult q = true ∧ span p 4 ∧ Entry (read s p) := by
  have lt : p.toNat < q.toNat := by rw [u.last]; omega
  exact ⟨by simp [BitVec.ult,lt], ⟨u.space.1,by have := u.space.2; omega⟩,
    u.valid _ le_rfl lt u.space.1⟩

theorem Suffix.tail (u : Suffix s p q (k+1)) : Suffix s (p+4) q k := by
  have ⟨lo,⟨al,hi⟩,last,ok⟩ := u
  unfold MEMORY_BYTES at hi
  have inc : (p+4).toNat = p.toNat + 4 := by
    rw [BitVec.toNat_add,show (4:Word).toNat = 4 from rfl,Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega,⟨by omega,by unfold MEMORY_BYTES; omega⟩,by omega,?_⟩
  exact fun z hz => ok z (by omega)

theorem readable (p : Entry x) : span x 32 := by
  unfold Entry at p
  unfold span MEMORY_BYTES
  omega

/-- At combine, before the four setup instructions. -/
structure Start (h : Tree) (s : MachineState) (l r : Nat) : Prop where
  pc : s.pc = atPC h 318
  node : s.getReg .x4 = 0x101040
  root : s.getReg .x6 = 0x101040
  child : read s (0x101040 + 16) = 0x101080
  rows : Suffix s (read s (0x101080+48)) (read s (0x101080+52)) l
  cols : Suffix s (first s) (limit s) r

structure Rows (s : MachineState) (l r : Nat) : Prop where
  node : s.getReg .x4 = 0x101040
  root : s.getReg .x6 = 0x101040
  mode : s.getReg .x7 = 2
  kids : s.getReg .x28 = 0x101080
  rows : Suffix s (s.getReg .x29) (s.getReg .x30) l
  cols : Suffix s (first s) (limit s) r

structure Cursor (s : MachineState) (l r k : Nat) : Prop extends Rows s (l+1) r where
  rest : Suffix s (s.getReg .x31) (limit s) k

theorem cols_copy (a : Suffix s (first s) (limit s) r) (heap : Heap s t) :
    Suffix t (first t) (limit t) r := by
  unfold first limit
  rw [heap _ (by decide),heap _ (by decide)]
  exact a.move heap

theorem Rows.update (w : Rows s l r) (keep : Outer s t)
    (pos : t.getReg .x29 = s.getReg .x29) : Rows t l r := by
  refine ⟨(keep.regs _ (by decide)).trans w.node,(keep.regs _ (by decide)).trans w.root,
    keep.mode.trans w.mode,keep.kids.trans w.kids,?_,cols_copy w.cols (stable keep.toKept)⟩
  rw [pos,keep.limit]
  exact w.rows.move (stable keep.toKept)

theorem Cursor.copy (w : Cursor s l r k) (snap : regs t = regs s) (heap : Heap s t) :
    Cursor t l r k := by
  have eq (f : Snapshot → Word) := congrArg f snap
  refine ⟨⟨(eq Snapshot.node).trans w.node,(eq Snapshot.root).trans w.root,
    (eq Snapshot.pass).trans w.mode,(eq Snapshot.last).trans w.kids,?_,cols_copy w.cols heap⟩,?_⟩
  · rw [show t.getReg .x29 = s.getReg .x29 from eq Snapshot.r29,
      show t.getReg .x30 = s.getReg .x30 from eq Snapshot.r30]
    exact w.rows.move heap
  · unfold limit
    rw [show t.getReg .x31 = s.getReg .x31 from eq Snapshot.r31,heap _ (by decide)]
    exact w.rest.move heap

structure Candidate (h : Tree) (s : MachineState) : Prop where
  pc : s.pc = h.base
  pair : Pair (regs s)
  cursor : ∃ l r k, Cursor s l r k

inductive Ready (h : Tree) (s : MachineState) : Prop where
  | start {l r : Nat} (w : Start h s l r)
  | resume {l r k : Nat} (pc : s.pc = atPC h 324) (w : Cursor s l r k)

theorem Candidate.resume {a : BitVec 256} (c : Candidate h s) (done : Callback.Done h s t a)
    (go : Callback.Resume h s t) : Ready h t := by
  obtain ⟨l,r,k,w⟩ := c.cursor
  have pass : (regs s).pass ≠ 0 := by
    change s.getReg .x7 ≠ 0
    rw [w.mode]; decide
  exact .resume (go.pc.trans ((if_neg pass).trans (right_pc h).symm))
    (w.copy done.snapshot (restored done))

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
