import Uniform2752JoinTipWords
import SignRouteTipReduce

/-! From the first lower tip answer to the two words at the store
entry. The first query's input triple is supplied by the caller. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body Producer header)
open Uniform2752.JoinClean (node decode)
open LowerFrames (tipPC)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

def layer : Layer → Fin 4
  | .ht0 => 0
  | .ht1 => 1
  | .ht2 => 2

def table (q : Hash) := Uniform2752.JoinWords.oneBlock (fun z => q z)
def firstBody (f : Tree.Prepare) (q : Hash) (j n : Nat) : Body :=
  (⟨n%8,Nat.mod_lt _ (by decide)⟩,f (fun z => table q z.val) j)

def initial (p : Producer) (b : Body) := BitVec.ofNat 64 (header {p with kind := 1} b)

theorem repeat_query (p : Producer) (b : Body) (a : BitVec 256) :
    query (initial p b) p.tree a =
      ⟨0,Uniform2752.JoinPackets.packet {p with kind := 9} (Uniform2752.JoinPackets.second b.1 a)⟩ := by
  have e : words (initial p b) p.tree a =
      Uniform2752.JoinPackets.words {p with kind := 9} (Uniform2752.JoinPackets.second b.1 a) := by
    funext i
    match i with
    | 0 => exact Uniform2752.JoinTipWords.tag_eq p b a
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j+8 =>
      change 0 = (if h : j+6 < 6 then (Uniform2752.JoinPackets.second b.1 a).2.2 ⟨j+6,h⟩ else 0)
      rw [dif_neg (by omega)]
  rw [query,e]
  rfl

variable {T : Tree} {l : Layer} {j : Nat}

theorem kind (lo : leaves T.layer ≤ j) (hi : j < 2*leaves T.layer) :
    (T.producer j).kind = if T.doubled then 9 else 1 := by
  have := sizes T.layer
  simp only [Tree.producer,dif_pos (by omega : 1 ≤ j ∧ j < 2*leaves T.layer),
    dif_neg (Nat.not_lt.mpr lo)]

theorem second_eq (f : Tree.Prepare) (q : Hash) (n : Nat) (hl : T.layer = layer l)
    (lo : leaves T.layer ≤ j) (hi : j < 2*leaves T.layer) :
    let p := T.producer j
    let b := firstBody f q j n
    let a := table q (Uniform2752.JoinPackets.packet {p with kind := 1} b)
    reply l q (initial p b) p.tree a =
      table q (Uniform2752.JoinPackets.packet p (T.tip f (table q) j n)) := by
  have k := kind lo hi
  have eq (p : Producer) (d : Fin 16) (h : p.kind = d) : {p with kind := d} = p := by
    subst d
    rfl
  cases l with
  | ht0 =>
    have single : ¬ T.doubled := by rw [Tree.doubled,hl]; decide
    rw [if_neg single] at k
    dsimp only [reply,Tree.tip]
    rw [if_neg single,eq _ _ k]
    rfl
  | ht1 | ht2 =>
    have twice : T.doubled := by rw [Tree.doubled,hl]; decide
    rw [if_pos twice] at k
    dsimp only [reply,Tree.tip]
    rw [if_pos twice,repeat_query,eq _ _ k]
    rfl

theorem parsed (hl : T.layer = layer l) (lo : leaves T.layer ≤ j) (a : BitVec 256) :
    node (decode T j a) = (a.extractLsb' 0 64,high l a) := by
  have width : Uniform2752.JoinClean.bits T j = 64+bits l := by
    unfold Uniform2752.JoinClean.bits
    simp only [lo,and_true]
    rw [Tree.doubled,hl]
    cases l with
    | ht0 => rw [if_neg (by decide)]; rfl
    | ht1 | ht2 => rw [if_pos (by decide)]; rfl
  have highEq : high l a = Uniform2752.JoinTipWords.high (bits l) a := by
    unfold high Uniform2752.JoinTipWords.high rv64_remu
    rw [if_neg (by decide)]
    rfl
  rw [highEq]
  exact Uniform2752.JoinTipWords.reduced T j _ (by cases l <;> decide) width a

theorem run (q : Hash) (f : Tree.Prepare) (n : Nat) (hl : T.layer = layer l)
    (lo : leaves T.layer ≤ j) (hi : j < 2*leaves T.layer) {s : MachineState}
    (pc : s.pc = tipPC l + 124)
    (tagged : s.getReg .x9 = initial (T.producer j) (firstBody f q j n))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (ans : Answer s (table q (Uniform2752.JoinPackets.packet
      {T.producer j with kind := 1} (firstBody f q j n)))) :
    ∃ t, RingRows.Run q s t (blocks l - 1) ∧ Frame s t ∧ t.pc = reducePC l + 40 ∧
      node ((Uniform2752.JoinClean.scan T f).read (table q) j (T.tip f (table q) j n)) =
        (t.getReg .x13,t.getReg .x15) := by
  obtain ⟨t,path,out,frame⟩ := finish q pc ans
  rw [tagged,tree,second_eq f q n hl lo hi] at out
  refine ⟨t,path,frame,out.pc,?_⟩
  rw [out.lo,out.hi]
  exact parsed hl lo _

#print axioms repeat_query
#print axioms run
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
