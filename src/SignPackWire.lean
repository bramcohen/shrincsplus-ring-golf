import SignPackFields

/-! Every successful execution whose entry triples form the fields of
a typed signature returns that signature's exact wire encoding. -/
namespace Alias29.U2752.Signer.PackValue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Wire (fields Sig2752)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 25000

open Alias29.U2752.Wire.Split (refPack)

variable {s t : MachineState} {m : Memory} {v : Value} {k : Fin 4} {sig : Sig2752 k}
  {i p w r : Nat}

/-- The reference codec applied to the suffix starting at field i. -/
private def suffix (m : Memory) (k : Fin 4) (i : Nat) :=
  refPack ((Wire.layout k).drop i) ((inputs m).drop i)

private theorem peel (hi : i < 180) (slot : (Wire.layout k).getD i (0,0) = (w,r)) :
    suffix m k i =
      ((triple m i).toNat % 2^w + 2^w * (suffix m k (i+1)).1,
        (triple m i).toNat / 2^w + r * (suffix m k (i+1)).2) := by
  have a : i < (Wire.layout k).length := by rw [Wire.layout_length]; exact hi
  have b : i < (inputs m).length := by rw [inputs_length]; exact hi
  have h := inputs_get m hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a,Option.getD_some] at slot
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,Option.getD_some] at h
  unfold suffix
  rw [List.drop_eq_getElem_cons a,List.drop_eq_getElem_cons b,slot,h,refPack]

/-- At cursor p, every already-processed low bit is at its final absolute
offset. Before p the strip is still zero. -/
private structure Represents (m : Memory) (k : Fin 4) (i p : Nat) (v : Value) : Prop where
  high : v.high = (suffix m k i).2
  low : ∀ j, v.low j = if p ≤ j then (suffix m k i).1.testBit (j-p) else false

private theorem initial (m : Memory) (k : Fin 4) (p : Nat) : Represents m k 180 p zero := by
  have h : suffix m k 180 = (0,0) := by
    rw [suffix,List.drop_eq_nil_of_le (by rw [Wire.layout_length]),
      List.drop_eq_nil_of_le (by rw [inputs_length])]
    rfl
  exact ⟨by rw [h]; rfl,fun j => by simp [zero,h]⟩

private theorem bit_insert (p w j x y : Nat) :
    ((if p+w ≤ j then y.testBit (j-(p+w)) else false) ||
      if p ≤ j ∧ j < p+w then x.testBit (j-p) else false) =
    if p ≤ j then (x % 2^w + 2^w*y).testBit (j-p) else false := by
  rw [Nat.add_comm _ (2^w*y), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (by positivity))]
  by_cases left : j < p
  · simp [show ¬ p+w ≤ j by omega, show ¬ p ≤ j by omega]
  by_cases right : j < p+w
  · simp [not_lt.mp left,right,not_le.mpr right,show j-p < w by omega,Nat.testBit_mod_two_pow]
  · simp [not_lt.mp left,right,not_lt.mp right,show ¬j-p < w by omega,Nat.sub_sub]

private theorem advance (h : Represents m k (i+1) (p+w) v) (hi : i < 180)
    (slot : (Wire.layout k).getD i (0,0) = (w,r)) :
    Represents m k i p (push m i w p r v) := by
  have eq := peel (m := m) hi slot
  constructor
  · simp only [push,h.high,eq]
    rw [Nat.mul_comm,Nat.add_comm]
  · intro j
    simp only [push,h.low,eq,BitVec.getLsbD]
    exact bit_insert _ _ _ _ _

private theorem slots : ∀ k : Fin 4, ∀ i : Fin 180,
    (Wire.layout k).getD i.val (0,0) =
      if i.val < 144 then ((PackCommon.site i.val).width,(PackCommon.site i.val).radix)
      else (104,(PackPrefix.radices k).getD (179-i.val) 0) := by
  decide +kernel

private theorem path_suffix (rs : List Nat) (size : rs.length ≤ 36)
    (slots' : ∀ j, j < rs.length →
      (Wire.layout k).getD (144+j) (0,0) = (104,rs.getD (rs.length-1-j) 0))
    (h : Represents m k (144+rs.length) (17288+104*rs.length) v) :
    Represents m k 144 17288 (paths m rs v) := by
  induction rs generalizing v with
  | nil => exact h
  | cons r rs ih =>
    simp only [List.length_cons] at slots' size h
    rw [paths]
    apply ih (by omega)
    · intro j hj
      have eq := slots' j (by omega)
      rw [show rs.length+1-1-j = rs.length-1-j+1 by omega] at eq
      exact eq
    · have eq := slots' rs.length (by omega)
      rw [show rs.length+1-1-rs.length = 0 by omega] at eq
      apply advance _ (by omega) eq
      rw [show 144+(rs.length+1) = 144+rs.length+1 by omega,
        show 17288+104*(rs.length+1) = 17288+104*rs.length+104 by omega] at h
      exact h

private theorem paths_represent (m : Memory) (k : Fin 4) :
    Represents m k 144 17288 (paths m (PackPrefix.radices k) zero) := by
  apply path_suffix _ (by rw [PackPrefix.length_radices])
  · intro j hj
    rw [PackPrefix.length_radices] at hj ⊢
    have eq := slots k ⟨144+j,by omega⟩
    dsimp only at eq
    rw [if_neg (by omega), show 179-(144+j) = 36-1-j by omega] at eq
    exact eq
  · rw [PackPrefix.length_radices]
    exact initial m k _

private theorem lower (h : Represents m k 144 17288 v) (n : Nat) (hn : n ≤ 144) :
    Represents m k (144-n) (PackCommon.bits (144-n)) (common m v n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have prev := ih (by omega)
    rw [show 144-n = 143-n+1 by omega,PackCommon.bits] at prev
    have eq := slots k ⟨143-n,by omega⟩
    dsimp only at eq
    rw [if_pos (by omega)] at eq
    rw [show 144-(n+1) = 143-n by omega, common]
    exact advance prev (by omega) eq

theorem encode_eq (m : Memory) (k : Fin 4) :
    (encode m k).high = (refPack (Wire.layout k) (inputs m)).2 ∧
    ∀ i, (encode m k).low (640+i) = (refPack (Wire.layout k) (inputs m)).1.testBit i := by
  have h : Represents m k 0 640 (encode m k) := lower (paths_represent m k) 144 le_rfl
  refine ⟨h.high,fun i => ?_⟩
  rw [h.low, if_pos (by omega), Nat.add_sub_cancel_left]
  rfl

theorem Encoded.wire (h : Encoded s t) (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val)
    (eq : inputs s.mem = fields sig) :
    readBuffer t 80 2752 = Wire.pack sig := by
  obtain ⟨j,pj,upper,low,bytes,highVal,bits⟩ := h
  have same : j = k := by
    apply Fin.ext
    have hj := j.isLt
    have hk := k.isLt
    have e := pj.symm.trans prof
    rw [BitVec.toNat_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j.val < 2^64), Nat.mod_eq_of_lt (by omega : k.val < 2^64)] at e
    exact e
  subst j
  obtain ⟨hi,lo⟩ := encode_eq s.mem k
  rw [eq] at hi lo
  have lowVal : low.toNat = (refPack (Wire.layout k) (fields sig)).1 := by
    have fits : (refPack (Wire.layout k) (fields sig)).1 < 2^(8*2549) :=
      (Wire.pack_toNat sig).2.1.trans_eq (by rw [Nat.pow_mul])
    have val : low = BitVec.ofNat (8*2549) (refPack (Wire.layout k) (fields sig)).1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i h
      rw [bits i h,lo,BitVec.getLsbD,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  apply BitVec.eq_of_toNat_eq
  rw [bytes,BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt low.isLt,
    Nat.shiftLeft_eq,highVal,hi,lowVal,(Wire.pack_toNat sig).1]
  rw [Nat.add_comm,Nat.mul_comm,Nat.pow_mul]

/-- Direct specialization to a successful run of the concrete pack caller. -/
theorem success_wire (pc : s.pc = 0x74a4) (base : s.getReg .x2 = 0x18d0)
    (prof : s.getMem 0x1900 = BitVec.ofNat 64 k.val) (eq : inputs s.mem = fields sig)
    (h : Hash) (fuel : Nat)
    (ok : (evalWithAnswerFn h (Riscv.execute image (fuel+80441) s)).exit = .success) :
    readBuffer (evalWithAnswerFn h (Riscv.execute image (fuel+80441) s)).state 80 2752 =
      Wire.pack sig :=
  (success pc base h fuel ok).wire prof eq

end Alias29.U2752.Signer.PackValue
