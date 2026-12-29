import SignLogCapPacket2752
import SignLogHeadPartner2752
import SignLogHeadExtend2752

/-! See docs/reduction/SignLogCapBucket2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.GiveUp.LogRows.Orders (Label wire wire_injective)
open Append (Accept Chain Cursor Outcome Pending)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {q d p : Word} {ps : List Word}
    {x y : Label} {xs : List Label}

def Encodes (x : Label) (lo hi : Word) : Prop :=
  lo = BitVec.ofNat 64 x.val ∧ hi = BitVec.ofNat 64 (x.val / 2^64)

def Record (s : MachineState) (p : Word) (x : Label) :=
  Encodes x (s.getMem p) (s.getMem (p+8))

theorem Encodes.unique {lo hi : Word} (a : Encodes x lo hi) (b : Encodes y lo hi) :
    x = y := by
  have same : wire (x,x) = wire (y,y) := by
    funext i
    fin_cases i
    · exact a.1.symm.trans b.1
    · exact a.2.symm.trans b.2
    · exact a.1.symm.trans b.1
    · exact a.2.symm.trans b.2
  exact congrArg Prod.fst (wire_injective same)

theorem limbs (a : Record s (s.getReg .x17) x) (b : Record s (s.getReg .x18) y) :
    SignerLog.Scan.OfferWire.Limbs s (x,y) := ⟨a.1,a.2,b.1,b.2⟩

structure Contents (s : MachineState) (q : Word) (ps : List Word) (d : Word)
    (xs : List Label) : Prop where
  chain : Chain s q ps d
  labels : List.Forall₂ (Record s) ps xs

private theorem lookup (rel : List.Forall₂ (Record s) ps xs) :
    ps.length = xs.length ∧ ∀ p ∈ ps, ∃ y ∈ xs, Record s p y := by
  induction rel with
  | nil => exact ⟨rfl,fun p hp => by simp at hp⟩
  | cons head _ ih =>
    refine ⟨by simp only [List.length_cons,ih.1],?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|tail
    · exact ⟨_,List.mem_cons_self,head⟩
    obtain ⟨z,hz,ok⟩ := ih.2 _ tail
    exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

private theorem append_one (rel : List.Forall₂ (Record s) ps xs) (a : Record s p x) :
    List.Forall₂ (Record s) (ps ++ [p]) (xs ++ [x]) := by
  induction rel with
  | nil => exact .cons a .nil
  | cons head _ ih => exact .cons head ih

theorem Contents.accept (a : Contents s q ps d xs) (short : xs.length < 256)
    (fresh : x ∉ xs) (reg : Encodes x (s.getReg .x13) (s.getReg .x15)) :
    Accept s ps 256 := by
  obtain ⟨len,find⟩ := lookup a.labels
  refine ⟨len.trans_lt short,?_⟩
  intro p hp
  obtain ⟨z,hz,hrec⟩ := find p hp
  unfold Append.Different
  by_cases lo : s.getMem p = s.getReg .x13
  · right
    intro hi
    have read : Encodes z (s.getReg .x13) (s.getReg .x15) := by
      rw [← lo,← hi]
      exact hrec
    exact fresh ((reg.unique read).symm ▸ hz)
  · exact .inl lo

def Separate (q p : Word) := p ≠ alignToDword q ∧ p+8 ≠ alignToDword q

theorem Record.keep {v : BitVec 32} (a : Record s p x) (apart : Separate q p)
    (mem : t.mem = (s.setWord32 q v).mem) : Record t p x := by
  have same (w : Word) (hw : w ≠ alignToDword q) : t.getMem w = s.getMem w :=
    (congrFun mem w).trans (MachineState.getMem_setMem_ne hw)
  unfold Record
  rw [same _ apart.1,same _ apart.2]
  exact a

theorem transport {v : BitVec 32} (rel : List.Forall₂ (Record s) ps xs)
    (apart : ∀ p ∈ ps, Separate q p) (mem : t.mem = (s.setWord32 q v).mem) :
    List.Forall₂ (Record t) ps xs := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (Record.keep head (apart _ List.mem_cons_self) mem)
      (ih fun p hp => apart _ (List.mem_cons_of_mem _ hp))

theorem Contents.extended (a : Contents s q ps d xs) (short : xs.length < 256)
    (fresh : x ∉ xs) (reg : Encodes x (s.getReg .x13) (s.getReg .x15))
    (pend : Pending s d (s.getReg .x8)) (record : Record s (s.getReg .x8) x)
    (apart : ∀ p ∈ ps ++ [s.getReg .x8], Separate d p) (out : Outcome s t d ps 256) :
    Contents t q (ps ++ [s.getReg .x8]) (s.getReg .x8 + 28) (xs ++ [x]) := by
  have ok := a.accept short fresh reg
  exact ⟨out.extended a.chain pend ok,transport (append_one a.labels record) apart (out.saved ok).2⟩

private theorem links {a : Word} {v : BitVec 32} (chain : Chain s q ps d)
    (valid : accessValid a 4 = true) (off : a ≠ q)
    (rest : ∀ w ∈ ps, a ≠ w+28) :
    Chain (s.setWord32 a v) q ps d := by
  induction chain with
  | nil good zero =>
    exact .nil good ((Append.other_link valid good off _).trans zero)
  | cons good read node _ ih =>
    exact .cons good ((Append.other_link valid good off _).trans read) node
      (ih (rest _ List.mem_cons_self) (fun w hw => rest _ (List.mem_cons_of_mem _ hw)))

theorem Contents.scan (a : Contents s (Scan.selected s) (p::ps) d (x::xs))
    (ready : Scan.Ready s) (apart : ∀ w ∈ p::ps, Separate (Scan.cur s) w)
    (off : ∀ w ∈ p::ps, Scan.cur s ≠ w+28) :
    ∃ t k, Steps SignerLog.image s k k t ∧ k ≤ 13 ∧
      t.pc = (s.getReg .x1 + 20) &&& ~~~1#64 ∧ t.getReg .x16 = p + 32 ∧
      Record t p x ∧ Contents t (p+28) ps d xs := by
  obtain ⟨t,k,run,lim,out⟩ := Scan.scan Scan.scanSite ready a.chain
  obtain ⟨pc,partner,mem,tail⟩ := Scan.found a.chain out
  have preserved := links (v := (p + 28).truncate 32) tail ready.cursor
    (off _ List.mem_cons_self) (fun w hw => off _ (List.mem_cons_of_mem _ hw))
  have labels := transport a.labels apart mem
  cases labels with
  | cons head rest => exact ⟨t,k,run,lim,pc,partner,head,preserved.keep mem,rest⟩

end Alias29.U2752.LogHeads.Bucket
