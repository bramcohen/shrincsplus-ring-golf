import SignLowerFreshTip
import SignRouteTipDraw

/-! A nonce-zero lower tip reads the three endpoint records of
the exported leaf. Identify the actual one-block input and, on
HT1 and HT2, the second input made from the first reply. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerFrames (FreshTip cut addr tipPC)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {l : Layer} {j i : Nat} {r u s t z v y x m w f g b : MachineState} {h : Hash}
namespace Fresh

def header (l : Layer) (i : Nat) (limb : Nat → Word) : Word :=
  LowerFrames.tipTag l i ||| (limb 2 <<< (40 : Nat)) |||
    (limb 5 <<< (41 : Nat)) ||| (limb 8 <<< (42 : Nat))

def words (l : Layer) (i : Nat) (tree : Word) (limb : Nat → Word) : Nat → Word
  | 0 => header l i limb
  | 1 => tree
  | 2 => limb 0
  | 3 => limb 1
  | 4 => limb 3
  | 5 => limb 4
  | 6 => limb 6
  | 7 => limb 7
  | _ => 0

def result (l : Layer) (h : Hash) (i : Nat) (tree : Word) (limb : Nat → Word) :=
  reply l h (header l i limb) tree (h (TopHash.packet (words l i tree limb)))

/-- The limb function may come from the live triple, the original
leaf exports or the state just before the export. -/
def Values (g : MachineState) (i : Nat) (limb : Nat → Word) :=
  ∀ k < 9, g.getMem (LeafMark.triples i + BitVec.ofNat 64 (8*k)) = limb k

variable {tree : Word} {limb : Nat → Word}

theorem input (tip : FreshTip l g j i) (index : g.getMem 0x2008 = tree)
    (values : Values g i limb) :
    TopHash.tipWords g = words l i tree limb := by
  funext k
  match k with
  | 0 =>
    change TopHash.tipHeader g = header l i limb
    rw [TopHash.tipHeader,tip.header,tip.nonce,
      show (0 : Word) <<< (33 : Nat) = 0#64 from rfl,BitVec.or_zero,tip.triple,
      header,←values 2 (by decide),←values 5 (by decide),←values 8 (by decide)]
    rfl
  | 1 => exact index
  | 2 =>
    rw [TopHash.tipWords,tip.triple]
    have lo := values 0 (by decide)
    rw [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero] at lo
    exact lo
  | 3 => rw [TopHash.tipWords,tip.triple]; exact values 1 (by decide)
  | 4 => rw [TopHash.tipWords,tip.triple]; exact values 3 (by decide)
  | 5 => rw [TopHash.tipWords,tip.triple]; exact values 4 (by decide)
  | 6 => rw [TopHash.tipWords,tip.triple]; exact values 6 (by decide)
  | 7 => rw [TopHash.tipWords,tip.triple]; exact values 7 (by decide)
  | _+8 => rfl

structure Reduced (h : Hash) (l : Layer) (g b : MachineState) (j i : Nat) : Prop where
  entry : FreshTip l g j i
  exit : Draw.Reduced h l g b

theorem run (h : Hash) (tip : FreshTip l g j i) :
    ∃ b, Run h g b (blocks l) ∧ Reduced h l g b j i := by
  obtain ⟨b,run,done⟩ := Draw.run h tip.pc tip.ready
  exact ⟨b,run,tip,done⟩

theorem Reduced.node (done : Reduced h l g b j i) : b.getReg .x4 = addr j :=
  (done.exit.frame.regs _ (by decide)).trans done.entry.node

theorem Reduced.nonce (done : Reduced h l g b j i) : b.getReg .x17 = 0 :=
  done.exit.nonce.trans done.entry.nonce

theorem Reduced.index (done : Reduced h l g b j i) (idx : g.getMem 0x2008 = tree) :
    b.getMem 0x2008 = tree := done.exit.frame.tree.trans idx

structure Observed (h : Hash) (l : Layer) (g b : MachineState) (i : Nat)
    (tree : Word) (limb : Nat → Word) : Prop where
  input : TopHash.tipWords g = words l i tree limb
  first : TopHash.Call image g (TopHash.tipState g (tipPC l)) 30 (words l i tree limb)
  extra : l ≠ .ht0 →
    let a := h (TopHash.packet (words l i tree limb))
    let z := writeHash (TopHash.tipState g (tipPC l)) a
    Steps image z 15 15 (packet l z) ∧
      Issued.QueryAt image (query (header l i limb) tree a) (packet l z)
  answer : Draw.answer l h g = result l h i tree limb
  parsed : Parsed l b (result l h i tree limb)

/-- The first call uses the live tip packet. The second call is
conditional on the layer, and uses the same tree index. -/
theorem Reduced.observe (done : Reduced h l g b j i) (index : g.getMem 0x2008 = tree)
    (values : Values g i limb) : Observed h l g b i tree limb := by
  have eq := input done.entry index values
  have tag : TopHash.tipHeader g = header l i limb := congrFun eq 0
  have call := Draw.issue done.entry.pc done.entry.ready
  rw [eq] at call
  have value : Draw.answer l h g = result l h i tree limb := by
    rw [Draw.answer,tag,index,eq]; rfl
  refine ⟨eq,call,?_,value,value ▸ done.exit.parsed⟩
  intro more
  let a := h (TopHash.packet (words l i tree limb))
  let z := writeHash (TopHash.tipState g (tipPC l)) a
  obtain ⟨ans,frame⟩ := call.answer a
  have pos : z.pc = tipPC l + 124 := by
    change tipPC l + 120 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have stored : Answer z a := ⟨ans.mode,ans.src,ans.bytes,ans.dst,ans.radix,ans.words⟩
  have key : z.getReg .x9 = header l i limb := tag
  have idx : z.getMem 0x2008 = tree := frame.tree.trans index
  have extra := second more pos stored
  rw [key,idx] at extra
  exact extra

#print axioms input
#print axioms run
#print axioms Reduced.observe
end Fresh
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
