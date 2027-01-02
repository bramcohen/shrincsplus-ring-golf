import VerifierPlainWords
import VerifierCombineWords

/-! Read the ordinary chain marks from the three limbs of each
unpacked field. The draw, decoder and checks preserve these slots. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.CountScreen hiding row
open PairWrite (Ends)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 950000

def field (s : MachineState) (l : Fin 4) (i : Nat) :=
  let a := record l i
  Combine.limbs (s.getMem a) (s.getMem (a + 8)) (s.getMem (a + 16))

def marks (s : MachineState) (l : Fin 4) : Ends := fun i => BitVec.ofNat 129 (field s l i)

def Fields (s : MachineState) (l : Fin 4) :=
  ∀ i < (layer l.val).plain, field s l i < 131 * 2^121

theorem shape : ∀ l : Fin 4, ∀ i < (layer l.val).plain,
    (fixed (first l + i)).getD 0 0 = 131 ∧ (fixed (first l + i)).getD 2 0 = 121 := by
  decide +kernel

variable {s t o : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {x : BitVec 144} {p : Pair}

private theorem words (bounds : Fields s l) {i : Nat} (hi : i < (layer l.val).plain) :
    let a := record l i
    let y := marks s l i
    s.getMem a = y.extractLsb' 0 64 ∧ s.getMem (a + 8) = y.extractLsb' 64 64 ∧
      s.getMem (a + 16) = BitVec.ofNat 64 (ChainDigit.high y) := by
  intro a y
  have small : field s l i < 2^129 := (bounds i hi).trans (by decide)
  have val : y.toNat = field s l i := by
    rw [show y = BitVec.ofNat 129 (field s l i) from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have raw : Combine.limbs (s.getMem a) (s.getMem (a+8)) (s.getMem (a+16)) = y.toNat :=
    val.symm
  obtain ⟨lo,mid,top⟩ := Combine.readback raw
  refine ⟨?_,?_,?_⟩
  · rw [← BitVec.toNat_inj,lo,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  · rw [← BitVec.toNat_inj,mid,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  · rw [← BitVec.toNat_inj,top,ChainDigit.high,BitVec.getLsbD,Nat.testBit,
      Nat.shiftRight_eq_div_pow,Nat.one_and_eq_mod_two]
    have := y.isLt
    rcases show y.toNat / 2^128 = 0 ∨ y.toNat / 2^128 = 1 by omega with h|h <;>
      rw [h] <;> rfl

theorem fromFields (entry : LayerDraw.Input s l p) (d : LayerDraw.Decoded s t l x v)
    (r : LayerCheck.Ready s t o l v) (bounds : Fields s l) : Input s t o l v (marks s l) := by
  have window : ∀ j : Fin 4, ∀ i < (layer j.val).plain, ∀ off ∈ [0,8,16],
      let a := record j i + BitVec.ofNat 64 off
      8192 ≤ a.toNat ∧ a.toNat < RankFront.output := by decide +kernel
  have keep (i : Nat) (hi : i < (layer l.val).plain) (off : Nat) (ho : off ∈ [0,8,16]) :
      o.getMem (record l i + BitVec.ofNat 64 off) = s.getMem (record l i + BitVec.ofNat 64 off) := by
    obtain ⟨lo,cap⟩ := window l i hi off ho
    rw [r.mem _ (by intro e; rw [e] at lo; contradiction) (by intro e; rw [e] at lo; contradiction),
      d.outside _ (by omega) (by intro e; rw [e] at lo; contradiction) (.inl cap)]
  refine ⟨r,entry.bound,⟨?_,?_,?_⟩⟩
  · intro i hi
    have k := keep i hi 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at k
    exact k.trans (words bounds hi).1
  · exact fun i hi => (keep i hi 8 (by decide)).trans (words bounds hi).2.1
  · exact fun i hi => (keep i hi 16 (by decide)).trans (words bounds hi).2.2

end Alias29.U2752.Verifier.Plain
