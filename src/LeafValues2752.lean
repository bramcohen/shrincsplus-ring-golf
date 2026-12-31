import LeafToMark2752
import LeafConversion2752
import Alias29TreeGroups

/-! Read the coefficient at offset zero last, then identify the forward
polynomial of the resulting low-to-high coefficient list. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

private theorem horner_tail (cs : Nat → Triple) (x d : Word) (n : Nat) (a : Triple) :
    horner cs x d (n+1) a =
    (madd (horner (fun i => cs (i+1)) x d n a) x (cs 0) d).2 := by
  induction n generalizing a with
  | zero => rw [horner, horner, horner]
  | succ n ih =>
    conv_lhs => rw [horner, ih]
    conv_rhs => rw [horner]

theorem horner_exact (cs : Nat → Triple) {x : Nat} (hx : x < 2^32) (n X : Nat)
    (coefs : ∀ i < n, cs i = encode (X / P_F^i % P_F)) :
    horner cs (BitVec.ofNat 64 x) 131 n (0,0,0) = encode (polyAt x (coefsOf n X)) := by
  induction n generalizing X cs with
  | zero => rw [horner, coefsOf, polyAt]; rfl
  | succ n ih =>
    have rest : ∀ i < n, cs (i+1) = encode (X / P_F / P_F^i % P_F) := by
      intro i hi
      rw [coefs (i+1) (by omega), Nat.div_div_eq_div_mul, pow_succ']
    rw [horner_tail, ih _ (X/P_F) rest, coefs 0 (by omega), pow_zero, Nat.div_one,
      madd_exact (polyAt_lt _ _) (Nat.mod_lt _ (by decide : 0 < P_F))
        hx.le (by omega), coefsOf, polyAt]
    simp only [Nat.mul_comm _ x, Nat.add_comm]

#print axioms horner_exact
end Alias29.U2752.LeafPoly

/-! The PRF answers occupy four consecutive 64-bit words each. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

def Answers (s : MachineState) (as : List (BitVec 256)) : Prop :=
  ∀ j < as.length, ∀ i < 4,
    s.getMem (BitVec.ofNat 64 (0x4000 + 32*j + 8*i)) = (as.getD j 0).extractLsb' (64*i) 64

private theorem read_word {s : MachineState} {as : List (BitVec 256)}
    (h : Answers s as) (i : Nat) (hi : i < 4*as.length) :
    s.getMem (BitVec.ofNat 64 (0x4000 + 8*i)) =
    BitVec.ofNat 64 (joinAns as / 2^(64*i)) := by
  have q := h (i/4) (by omega) (i%4) (by omega)
  rw [← joinAns_limb as _ _ (by omega) (by omega),
    show 4*(i/4)+i%4 = i by omega,
    show 0x4000 + 32*(i/4)+8*(i%4) = 0x4000 + 8*i by omega] at q
  exact q

theorem Answers.input {s : MachineState} {as : List (BitVec 256)}
    (h : Answers s as) (bound : as.length ≤ 13) :
    Input s.mem (8*as.length) (joinAns as) := by
  intro i hi
  have addr : alignToDword (limb i) = BitVec.ofNat 64 (0x4000 + 8*(i/2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, limb_nat (by omega), BitVec.toNat_ofNat]
    omega
  have pos : byteOffset (limb i) / 4 = i % 2 := by
    rw [byteOffset_eq, limb_nat (by omega)]
    omega
  have eq : 32*i = 64*(i/2)+(i%2)*32 := by omega
  have w := read_word h (i/2) (by omega)
  unfold MachineState.getMem at w
  rw [getLimb,addr,w,LoadKind.fromWord,pos,eq,pow_add,← Nat.div_div_eq_div_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, extractWord32, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e <;> rw [e] <;> omega

#print axioms Answers.input
end Alias29.U2752.LeafPoly

/-! Executable HT3 leaves from honest PRF data through the first chain mark. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

variable {sign : Bool} {s t : MachineState} {k X : Nat}

def Coefficients (s : MachineState) (k X : Nat) :=
  ∀ i < k, words s i = encode (X / P_F^i % P_F)

/-- Every chain evaluates the same coefficient sequence at a new point. -/
theorem ChainExit.values (e : ChainExit s t sign k) (small : k ≤ 25)
    (cs : Coefficients s k X) (divisor : s.getReg .x26 = 131)
    {x : Nat} (hx : x < 2^32) (point : evalPoint s = BitVec.ofNat 64 x) :
    Coefficients t k X ∧ acc t = encode (polyAt x (coefsOf k X)) := by
  constructor
  · intro i hi
    obtain ⟨a,b,c⟩ := coeff_offsets (i := i) (by omega)
    rw [← cs i hi, words, words, e.frame _ (by unfold OutsidePacket; omega),
      e.frame _ (by unfold OutsidePacket; rw [b]; omega),
      e.frame _ (by unfold OutsidePacket; rw [c]; omega)]
  · rw [e.value,divisor,point]
    exact horner_exact _ hx _ _ cs

/-- From a group of 1 through 12 leaves, start at position zero, use one
additional PRF answer and produce two coefficients per leaf plus one. -/
theorem run_values {g : Nat} {as : List (BitVec 256)} (hg : 0 < g ∧ g ≤ 12)
    (len : as.length = g+1) (h : Answers s as) (pos : s.getReg .x27 = 0)
    (entry : Entry s sign (8*(g+1)) (2*g+1)) :
    ∃ t, Steps (image sign) s (steps sign (8*(g+1)) (2*g+1))
        (cycles sign (8*(g+1)) (2*g+1)) t ∧
      Exit s t sign (8*(g+1)) (2*g+1) ∧
      Coefficients t (2*g+1) (joinAns as) ∧
      acc t = encode (polyAt 1 (coefsOf (2*g+1) (joinAns as))) := by
  obtain ⟨t,r,out⟩ := run (by omega) (by omega) entry
  refine ⟨t,r,out,?_⟩
  obtain ⟨u,mem,first,_,ix,divisor,path⟩ := out.eval
  apply path.values (by omega) _ divisor (by decide) (by rw [evalPoint,ix,pos,first]; rfl)
  have fit : joinAns as < 2^(32*(8*(g+1))) := by
    have := joinAns_lt as
    rw [len, show 64*(4*(g+1)) = 32*(8*(g+1)) by omega] at this
    exact this
  have inp := h.input (by omega)
  rw [len] at inp
  obtain ⟨_,res,_⟩ := convert_exact (i := 0) (2*g+1) (by omega) fit (by omega) inp
  intro i hi
  change read u.mem i = _
  rw [mem]
  simpa only [Nat.zero_add] using res i hi

#print axioms ChainExit.values
#print axioms run_values
end Alias29.U2752.LeafPoly
