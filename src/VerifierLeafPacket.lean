import VerifierLeafCode
import Alias29TreeDouble

/-! Nonce-aware versions of both leaf queries. The second packet keeps
the step field when the dispatcher clears the endpoint high mask. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000
open Alias29.Images.FieldTree (packHdr0 hiMaskOf nodesPayloadWord wireCircuit wireRep)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

structure Packet where
  layer : Fin 4
  tree : Word
  leaf : Nat
  nonce : Fin (Wire.leafNonceR layer)
  x : PairWrite.Node
  y : PairWrite.Node
  z : PairWrite.Node

def packet {k : Fin 4} (s : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4) (xs : Ends) :
    Packet :=
  ⟨l,LayerDraw.tree s l,(LayerDraw.leaf s l).toNat,sig.leafNonce l,
    xs (first l),xs (first l+1),xs (first l+2)⟩

namespace Packet

def nodes (p : Packet) := [p.x,p.y,p.z]

def query (p : Packet) :=
  wireCircuit 1 le_rfl 1 p.layer.val p.tree.toNat p.leaf 0 p.nonce.val p.nodes

def repeatQuery (p : Packet) (a : Answer) :=
  wireRep 1 p.layer.val p.tree.toNat p.leaf 0 p.nonce.val a

def input (p : Packet) (w : Nat) : Word :=
  if w = 0 then packHdr0 0 1 p.layer.val p.leaf 0 p.nonce.val (hiMaskOf p.nodes)
  else if w = 1 then BitVec.ofNat 64 p.tree.toNat
  else nodesPayloadWord p.nodes (w - 2)

def again (p : Packet) (a : Answer) (w : Nat) : Word :=
  if w = 0 then packHdr0 0 9 p.layer.val p.leaf 0 p.nonce.val 0
  else if w = 1 then BitVec.ofNat 64 p.tree.toNat
  else if w = 2 then a.extractLsb' 0 64
  else if w = 3 then a.extractLsb' 64 64
  else if w = 4 then a.extractLsb' 128 64
  else if w = 5 then a.extractLsb' 192 64
  else 0

theorem query_eq (p : Packet) : p.query = mkQuery 1 le_rfl p.input := rfl

theorem repeatQuery_eq (p : Packet) (a : Answer) :
    p.repeatQuery a = mkQuery 1 le_rfl (p.again a) := rfl

def head (p : Packet) :=
  256 + p.layer.val * 2^12 + (p.leaf % 4096) * 2^16 + p.nonce.val * 2^33

theorem nonce_lt (p : Packet) : p.nonce.val < 8 := by
  have small : ∀ i : Fin 4, Wire.leafNonceR i ≤ 8 := by decide
  exact p.nonce.isLt.trans_le (small p.layer)

theorem mask_eq (p : Packet) :
    hiMaskOf p.nodes = PairWrite.high p.x + 2*PairWrite.high p.y + 4*PairWrite.high p.z := by
  change 0 + PairWrite.high p.x * 1 + PairWrite.high p.y * 2 + PairWrite.high p.z * 4 = _
  omega

theorem mask_lt (p : Packet) : hiMaskOf p.nodes < 8 := by
  have h (x : PairWrite.Node) : PairWrite.high x < 2 := by unfold PairWrite.high; split <;> decide
  rw [mask_eq]
  have := h p.x
  have := h p.y
  have := h p.z
  omega

theorem input_head (p : Packet) : p.input 0 = BitVec.ofNat 64 (p.head + hiMaskOf p.nodes * 2^40) := by
  change packHdr0 0 1 p.layer.val p.leaf 0 p.nonce.val (hiMaskOf p.nodes) = _
  have := p.nonce_lt
  have := p.mask_lt
  rw [packHdr0,Nat.mod_eq_of_lt (show p.layer.val < 16 by omega),
    Nat.mod_eq_of_lt (show p.nonce.val < 128 by omega),
    Nat.mod_eq_of_lt (show hiMaskOf p.nodes < 2^24 by omega)]
  simp [head]

theorem again_head (p : Packet) (a : Answer) :
    p.again a 0 = BitVec.ofNat 64 (p.head + 2048) := by
  have := p.nonce_lt
  change packHdr0 0 9 p.layer.val p.leaf 0 p.nonce.val 0 = _
  rw [packHdr0,Nat.mod_eq_of_lt (show p.layer.val < 16 by omega),
    Nat.mod_eq_of_lt (show p.nonce.val < 128 by omega)]
  apply congrArg (BitVec.ofNat 64)
  unfold head
  omega

private theorem editWord (w mask : Nat) (small : w < 2^40) :
    ((BitVec.ofNat 64 (w + mask * 2^40) <<< (24 : Nat)) >>> (24 : Nat)) +
      1024#64 + 1024#64 = BitVec.ofNat 64 (w + 2048) := by
  rw [BitVec.add_assoc,show 1024#64 + 1024#64 = 2048#64 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,bv_shl_shr_toNat _ _ (by decide),BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 64-24 ≤ 64)),
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  rfl

theorem header (p : Packet) (a : Answer) :
    ((p.input 0 <<< (24 : Nat)) >>> (24 : Nat)) + 1024#64 + 1024#64 = p.again a 0 := by
  rw [input_head,again_head]
  have := p.nonce_lt
  apply editWord
  unfold head
  omega

end Packet
end Alias29.U2752.Verifier.Leaf
