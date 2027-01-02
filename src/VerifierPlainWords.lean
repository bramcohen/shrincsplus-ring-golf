import VerifierLayerCheck2752
import ChainDigitInline

/-! The plain prefix uses the unpacked 129-bit marks. Its start
is computed with the width of that digit, including HT3 digit zero. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1000000

def first (l : Fin 4) := [48,69,91,112].getD l.val 0
def record (l : Fin 4) (i : Nat) := BitVec.ofNat 64 (8192 + 32*(first l - 1 + i))

structure Marks (o : MachineState) (l : Fin 4) (xs : Ends) : Prop where
  low : ∀ i < (layer l.val).plain, o.getMem (record l i) = (xs i).extractLsb' 0 64
  mid : ∀ i < (layer l.val).plain, o.getMem (record l i + 8) = (xs i).extractLsb' 64 64
  high : ∀ i < (layer l.val).plain, o.getMem (record l i + 16) =
    BitVec.ofNat 64 (ChainDigit.high (xs i))

structure Input (s t o : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (xs : Ends) : Prop
    extends LayerCheck.Ready s t o l v where
  bound : (LayerDraw.leaf s l).toNat < 4096
  marks : Marks o l xs

def address (s : MachineState) (l : Fin 4) (i : Nat) : ChainDigit.Address :=
  ⟨l.val, (LayerDraw.tree s l).toNat, (LayerDraw.leaf s l).toNat, i⟩

def digit (l : Fin 4) (v : Draw.Entry l.val) (i : Nat) :=
  if hi : i < (layer l.val).plain then v.word ((⟨i,hi⟩ : Fin _).castAdd 9) else 0
def start (l : Fin 4) (v : Draw.Entry l.val) (i : Nat) :=
  if hi : i < (layer l.val).plain then
    (layer l.val).start v.word ((⟨i,hi⟩ : Fin _).castAdd 9) else 0

def ends (h : Hash) (s : MachineState) (l : Fin 4) (v : Draw.Entry l.val) (xs : Ends) : Ends :=
  fun i => evalWithAnswerFn h (ChainDigit.ideal (address s l i) (start l v i) (digit l v i) (xs i))

variable {s t o : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {xs : Ends} {i : Nat}

theorem size (l : Fin 4) : 12 ≤ (layer l.val).plain ∧ (layer l.val).plain ≤ 13 := by
  have := geometry.2.1 l.val l.isLt
  omega

theorem header (d : Input s t o l v xs) (hi : i < (layer l.val).plain) :
    (BitVec.ofNat 64 l.val <<< (12 : Nat)) ||| (LayerDraw.leaf s l <<< (16 : Nat)) |||
      (BitVec.ofNat 64 i <<< (28 : Nat)) = BitVec.ofNat 64 (address s l i).low := by
  have a : ∀ j : Fin 4, (BitVec.ofNat 64 j.val <<< (12 : Nat)) =
      BitVec.ofNat 64 (j.val * 2^12) := by decide
  have lim := (size l).2
  have small := d.bound
  have b := bv_or_shift_eq_add (a := l.val * 2^12) (k := 16) (b := (LayerDraw.leaf s l).toNat)
    (by omega) (by decide) (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at b
  rw [a,b,address,ChainDigit.Address.low,Nat.mod_eq_of_lt (show l.val < 16 by omega),
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (show i < 32 by omega)]
  exact bv_or_shift_eq_add (by omega) (by decide) (by omega)

theorem endpoint (d : Input s t o l v xs) (hi : i < (layer l.val).plain) :
    let r := layer l.val
    let m := BitVec.ofNat 64 (r.width - 1) -
      (if (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 r.cuts) then 1 else 0)
    m - BitVec.ofNat 64 (digit l v i) = BitVec.ofNat 64 (start l v i) ∧
      start l v i + digit l v i < 128 := by
  have shape : ∀ j : Fin 4, ∀ k : Fin (layer j.val).plain,
      let r := layer j.val
      let w := r.widths (k.castAdd 9)
      BitVec.ofNat 64 (r.width-1) -
        (if (BitVec.ofNat 64 k.val).ult (BitVec.ofNat 64 r.cuts) then 1 else 0) =
          BitVec.ofNat 64 (w-1) ∧ w ≤ 54 := by decide +kernel
  let k : Fin (layer l.val).plain := ⟨i,hi⟩
  have valid := d.valid.1 (k.castAdd 9)
  obtain ⟨eq,cap⟩ := shape l k
  simp only [digit, start, dif_pos hi, Uniform2753.CountScreen.Row.start]
  change BitVec.ofNat 64 ((layer l.val).width-1) -
      (if (BitVec.ofNat 64 k.val).ult (BitVec.ofNat 64 (layer l.val).cuts) then 1 else 0) -
      BitVec.ofNat 64 (v.word (k.castAdd 9)) = _ ∧ _
  rw [eq]
  refine ⟨BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), ?_⟩
  unfold k at valid cap
  omega

end Alias29.U2752.Verifier.Plain
