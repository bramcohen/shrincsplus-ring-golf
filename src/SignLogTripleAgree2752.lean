import SignLogLeafWitness2752
import Uniform2752JoinLeafDetLeaf
import SignLowerPacket

namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerLeaf (groups size batch_agree)
open LowerLeaf.All (Protected)
open LeafMark (triples)
open LowerFrames.Packet (query words tag limb)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {h : Hash} {l : Layer} {s t u v : MachineState} {g i o : ℕ}

theorem Built.triple_agree (x : Built l h s t) (y : Built l h u v)
    (seed : s.getMem 24 ++ s.getMem 16 = u.getMem 24 ++ u.getMem 16)
    (tree : s.getReg .x11 = u.getReg .x11)
    (hg : g < groups l) (hi : i < LowerLeaf.size l g) (ho : o < 9) :
    t.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) =
      v.getMem (triples (12*g+i) + BitVec.ofNat 64 (8*o)) := by
  obtain ⟨a,b,_,ga,_,_,_,fa,sa⟩ := x.cuts g hg
  obtain ⟨c,d,_,gc,_,_,_,fc,sc⟩ := y.cuts g hg
  obtain ⟨_,_,_,ba⟩ := ga.trace
  obtain ⟨_,_,_,bc⟩ := gc.trace
  have p24 : Protected 24 := .inl (by decide)
  have p16 : Protected 16 := .inl (by decide)
  have key : a.getMem 24 ++ a.getMem 16 = c.getMem 24 ++ c.getMem 16 := by
    rw [fa _ p24,fa _ p16,fc _ p24,fc _ p16,seed]
  rw [key,tree] at ba
  exact (sa.word hi ho).trans ((batch_agree ba bc i (Nat.zero_le _) hi o ho).trans
    (sc.word hi ho).symm)

theorem Built.packet_agree (x : Built l h s t) (y : Built l h u v)
    (seed : s.getMem 24 ++ s.getMem 16 = u.getMem 24 ++ u.getMem 16)
    (tree : s.getReg .x11 = u.getReg .x11)
    (index : s.getMem 0xb2008 = u.getMem 0xb2008) : query l t = query l v := by
  have ix : t.getMem 0xb2008 = v.getMem 0xb2008 := by
    have safe : Protected 0xb2008 := by unfold Protected; decide
    rw [x.fixed _ safe,y.fixed _ safe]
    exact index
  have same (j : ℕ) (hj : j < 9) : limb t j = limb v j :=
    x.triple_agree y seed tree (g := 0) (i := 0) (by cases l <;> decide)
      (by cases l <;> decide) hj
  have head : tag l t = tag l v := by
    unfold tag
    rw [same 2 (by decide),same 5 (by decide),same 8 (by decide)]
  unfold LowerFrames.Packet.query
  suffices eq : words l t = words l v by rw [eq]
  funext j
  match j with
  | 0 => exact head
  | 1 => exact ix
  | 2 => exact same 0 (by decide)
  | 3 => exact same 1 (by decide)
  | 4 => exact same 3 (by decide)
  | 5 => exact same 4 (by decide)
  | 6 => exact same 6 (by decide)
  | _+7 => exact same 7 (by decide)

theorem packet_of_entries {x y : MachineState} {r r' : Word}
    (a : LowerFrames.Leaf l r x s) (b : LowerFrames.Leaf l r' y u)
    (first : Built l h s t) (second : Built l h u v)
    (seed : x.getMem 24 ++ x.getMem 16 = y.getMem 24 ++ y.getMem 16)
    (tree : x.getReg .x11 = y.getReg .x11) : query l t = query l v := by
  apply first.packet_agree second
  · rw [a.mem _ (by decide) (by decide),a.mem _ (by decide) (by decide),
      b.mem _ (by decide) (by decide),b.mem _ (by decide) (by decide)]
    exact seed
  · exact (a.kept _ (by decide)).trans (tree.trans (b.kept _ (by decide)).symm)
  · rw [a.index,b.index,tree]

end Alias29.U2752.SignerLog.Leaf
