import Alias29ColumnOpponent
import Alias29PkMath
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000

def words (r : Salt) (m : Message) : Nat → Word
  | 0 => 3
  | 1 => BitVec.ofNat 64 r.val
  | 2 => BitVec.ofNat 64 (r.val/2^64)
  | 3 => m.extractLsb' 0 64
  | 4 => m.extractLsb' 64 64
  | 5 => m.extractLsb' 128 64
  | 6 => m.extractLsb' 192 64
  | _ => 0
def msg (r : Salt) (m : Message) := mkQuery 1 (by decide) (words r m)
theorem sameWords {r s : Salt} {a b : Message} (e : msg r a = msg s b) {i : Nat} (hi : i < 8) :
    words r a i = words s b i := by
  have h := congrArg (fun q : Query => unpackWord q.2 i) e
  simp only [msg,query_word 1 (by decide) _ hi] at h
  exact h

theorem msg_inj {r s : Salt} {a b : Message} (e : msg r a = msg s b) : r = s ∧ a = b := by
  constructor
  · have x := congrArg BitVec.toNat (sameWords e (i:=1) (by decide))
    have y := congrArg BitVec.toNat (sameWords e (i:=2) (by decide))
    simp only [words,BitVec.toNat_ofNat] at x y
    have p := ZMod.val_lt r
    have q := ZMod.val_lt s
    apply ZMod.val_injective
    omega
  · have u := congrArg BitVec.toNat (sameWords e (i:=3) (by decide))
    have v := congrArg BitVec.toNat (sameWords e (i:=4) (by decide))
    have w := congrArg BitVec.toNat (sameWords e (i:=5) (by decide))
    have x := congrArg BitVec.toNat (sameWords e (i:=6) (by decide))
    simp only [words,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at u v w x
    have p := a.isLt
    have q := b.isLt
    apply BitVec.eq_of_toNat_eq
    omega

def frame (q : Query) :=
  if h : ∃ p : Salt × Message, msg p.1 p.2 = q then some h.choose else none

theorem frame_msg (r : Salt) (m : Message) : frame (msg r m) = some (r,m) := by
  have h : ∃ p : Salt × Message, msg p.1 p.2 = msg r m := ⟨(r,m),rfl⟩
  rw [frame,dif_pos h]
  exact congrArg some (Prod.ext (msg_inj h.choose_spec).1 (msg_inj h.choose_spec).2)

theorem frame_eq {q : Query} {r : Salt} {m : Message} :
    frame q = some (r,m) ↔ msg r m = q := by
  constructor
  · unfold frame
    split
    next h =>
      intro e
      have hq := h.choose_spec
      rw [Option.some.inj e] at hq
      exact hq
    simp
  · rintro rfl
    exact frame_msg _ _

def start (a : BitVec 256) : Salt := (a.toNat : Salt)
theorem layout (a : BitVec 256) (i : Word) :
    let lo := a.extractLsb' 0 64
    let hi := ((a.extractLsb' 64 64 <<< (36:Nat)) >>> (36:Nat))
    let r := start a + (i.toNat : Salt)
    Hot.saltLo lo i = BitVec.ofNat 64 r.val ∧
    Hot.saltHi lo hi i = BitVec.ofNat 64 (r.val/2^64) := by
  intro lo hi r
  have he : r.val = (a.toNat + i.toNat) % 2^92 := by
    unfold r start
    rw [←Nat.cast_add,ZMod.val_natCast]
  rw [he]
  have il := i.isLt
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [Hot.saltLo,lo,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [Hot.saltHi,Pk.bv_ult_eq,decide_eq_true_eq,lo,hi,BitVec.toNat_add,
      BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    split_ifs <;> simp only [BitVec.reduceToNat] <;> omega
#print axioms frame_eq
#print axioms layout
end
end Short2755.Primary.RootGame.Alias29.External.Projection
