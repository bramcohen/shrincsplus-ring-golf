import LeafReduce2752
import LeafCoefficients2752

/-! The 32-bit stores preserve the opposite half of a memory word. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

private theorem merge (w q : Word) (i j : Nat) (hi : i = 0 ∨ i = 4)
    (hj : j = 0 ∨ j = 4) :
    LoadKind.wu.fromWord (StoreKind.w.merge w i q) j =
    if i = j then BitVec.ofNat 64 (q.toNat % 2^32) else LoadKind.wu.fromWord w j := by
  have tr : BitVec.ofNat 64 (q.toNat % 2^32) = (q.truncate 32).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [tr]
  have mask : (4294967295#64 : Word) = (BitVec.allOnes 32).setWidth 64 := rfl
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;> by_cases h : k < 32
  all_goals
    simp only [LoadKind.fromWord, StoreKind.merge, Nat.reduceDiv, extractWord32, replaceWord32,
      Nat.reduceMul, BitVec.zeroExtend, BitVec.truncate, if_true, if_false, mask,
      show (4:Nat) ≠ 0 by decide, show (0:Nat) ≠ 4 by decide,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_allOnes]
    simp [hk, h] <;> simp [show 32+k < 64 by omega]

variable {m : Mem} {i j : Nat} {q a : Word}

private theorem offset (hi : i < 104) : byteOffset (limb i) = 0 ∨ byteOffset (limb i) = 4 := by
  rw [byteOffset_eq, limb_nat (by omega)]
  omega

theorem put_get (hi : i < 104) (hq : q.toNat < 2^32) :
    getLimb (putLimb m i q) i = q := by
  unfold getLimb putLimb
  rw [if_pos rfl, merge _ _ _ _ (offset hi) (offset hi), if_pos rfl,
      Nat.mod_eq_of_lt hq, BitVec.ofNat_toNat]
  rfl

theorem put_ne (hi : i < 104) (hj : j < 104) (ne : i ≠ j) :
    getLimb (putLimb m i q) j = getLimb m j := by
  unfold getLimb putLimb
  split
  next eq =>
    have diff : byteOffset (limb i) ≠ byteOffset (limb j) := by
      have := congrArg BitVec.toNat eq
      rw [alignToDword_toNat, alignToDword_toNat, limb_nat (by omega), limb_nat (by omega)] at this
      rw [byteOffset_eq, byteOffset_eq, limb_nat (by omega), limb_nat (by omega)]
      omega
    rw [merge _ _ _ _ (offset hi) (offset hj), if_neg diff, eq]
  next => rfl

theorem put_out (hi : i < 104) (ha : OutsideAnswers a) : putLimb m i q a = m a := by
  have ne : a ≠ alignToDword (limb i) := by
    rintro rfl
    unfold OutsideAnswers at ha
    rw [alignToDword_toNat, limb_nat (by omega)] at ha
    omega
  rw [putLimb, if_neg ne]

end Alias29.U2752.LeafPoly

/-! Natural digit and long division invariants of the coefficient loop. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

def Input (m : Mem) (n X : Nat) :=
  ∀ i < n, getLimb m i = BitVec.ofNat 64 (X / 2^(32*i) % 2^32)

private theorem digit_exact (Y : Nat) :
    madd (encode (Y / 2^32 % P_F)) 0x100000000
      (BitVec.ofNat 64 (Y % 2^32),0,0) 131 =
    (BitVec.ofNat 64 (Y / P_F % 2^32), encode (Y % P_F)) := by
  have lt : Y % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  have small : (BitVec.ofNat 64 (Y%2^32),0,0) = encode (Y%2^32) := by
    rw [encode, Nat.div_eq_of_lt (show Y%2^32 < 2^64 by omega),
      Nat.div_eq_of_lt (show Y%2^32 < 2^128 by omega)]
    rfl
  rw [small, show (0x100000000 : Word) = BitVec.ofNat 64 (2^32) from rfl,
    madd_exact (Nat.mod_lt _ (by decide : 0 < P_F)) (lt_trans lt (by decide))
      le_rfl (fun _ => lt)]
  let D := Y / 2^32 % P_F * 2^32 + Y%2^32
  have id : Y = D + P_F * (Y / 2^32 / P_F * 2^32) := by
    have e := Nat.div_add_mod (Y / 2^32) P_F
    rw [← Nat.mul_assoc]
    unfold D
    rw [Nat.add_right_comm, ← Nat.add_mul,
        Nat.add_comm _ (P_F * _), e, Nat.mul_comm _ (2^32)]
    exact (Nat.div_add_mod _ _).symm
  have rem : D % P_F = Y % P_F := by conv_rhs => rw [id, Nat.add_mul_mod_self_left]
  have quot : D / P_F = Y / P_F % 2^32 := by
    conv_rhs => rw [id, Nat.add_mul_div_left _ _ (by decide : 0 < P_F), Nat.add_mul_mod_self_right]
    exact (Nat.mod_eq_of_lt (by unfold D P_F; omega)).symm
  exact Prod.ext (congrArg (BitVec.ofNat 64) quot) (congrArg encode rem)

attribute [local irreducible] pass

private theorem pass_aux (n X : Nat) (m : Mem) (bound : n ≤ 104) (h : Input m n X) :
    let out := pass n m (encode (X / 2^(32*n) % P_F))
    out.2 = encode (X%P_F) ∧ Input out.1 n (X/P_F) ∧
    (∀ j < 104, n ≤ j → getLimb out.1 j = getLimb m j) ∧
    (∀ a, OutsideAnswers a → out.1 a = m a) := by
  induction n generalizing m with
  | zero =>
    dsimp only
    rw [pass_zero]
    simp [Input]
  | succ n ih =>
    dsimp only
    let q := BitVec.ofNat 64 (X / 2^(32*n) / P_F % 2^32)
    let next := putLimb m n q
    have hd : digit m n (encode (X / 2^(32*(n+1)) % P_F)) =
        (q, encode (X / 2^(32*n) % P_F)) := by
      rw [digit, h n (by omega), Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      exact digit_exact _
    rw [pass_step hd]
    have input : Input next n X := by
      intro i hi
      rw [show getLimb next i = getLimb m i from put_ne (by omega) (by omega) (by omega)]
      exact h i (by omega)
    obtain ⟨eq,keep,old,frame⟩ := ih next (by omega) input
    refine ⟨eq,?_,?_,?_⟩
    · intro i hi
      by_cases e : i = n
      · subst i
        rw [old _ (by omega) le_rfl, show getLimb next n = q from put_get (by omega)
          (by unfold q; rw [BitVec.toNat_ofNat]; omega)]
        unfold q
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm _ P_F]
      · exact keep i (by omega)
    · intro j hj hj'
      rw [old _ hj (by omega)]
      exact put_ne (by omega) (by omega) (by omega)
    · intro a ha
      rw [frame a ha]
      exact put_out (by omega) ha

theorem pass_exact {n X : Nat} {m : Mem} (bound : n ≤ 104) (fit : X < 2^(32*n))
    (h : Input m n X) :
    let out := pass n m (0,0,0)
    out.2 = encode (X%P_F) ∧ Input out.1 n (X/P_F) ∧
    (∀ a, OutsideAnswers a → out.1 a = m a) := by
  have p := pass_aux n X m bound h
  rw [Nat.div_eq_of_lt fit, Nat.zero_mod, show encode 0 = (0,0,0) from rfl] at p
  exact ⟨p.1,p.2.1,p.2.2.2⟩

end Alias29.U2752.LeafPoly

/-! Each coefficient occupies exactly three consecutive 64-bit words. -/

namespace Alias29.U2752.LeafPoly
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images Alias29.Images.FieldTree
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000

def read (m : Mem) (i : Nat) : Triple := (m (coeff i), m (coeff i + 8), m (coeff i + 16))

theorem coeff_offsets {i : Nat} (hi : i < 25) :
    (coeff i).toNat = 0x5000 + 24*i ∧
    (coeff i + 8).toNat = 0x5000 + 24*i + 8 ∧
    (coeff i + 16).toNat = 0x5000 + 24*i + 16 := by
  have ci := coeff_nat (i := i) (by omega)
  refine ⟨ci,?_,?_⟩
  · rw [BitVec.toNat_add, ci, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_add, ci, show (16 : Word).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem read_eq {m m' : Mem} {i : Nat} (hi : i < 25)
    (h : ∀ a, OutsideAnswers a → m a = m' a) : read m i = read m' i := by
  obtain ⟨a,b,c⟩ := coeff_offsets hi
  unfold read
  rw [h _ (by unfold OutsideAnswers; rw [a]; omega),
    h _ (by unfold OutsideAnswers; rw [b]; omega),
    h _ (by unfold OutsideAnswers; rw [c]; omega)]

private theorem away {m : Mem} {j : Nat} {v : Triple} {a : Word} (hj : j < 25)
    (dis : a.toNat < 0x5000 + 24*j ∨ 0x5000 + 24*j + 16 < a.toNat) :
    putCoeff m j v a = m a := by
  obtain ⟨x,y,z⟩ := coeff_offsets hj
  have u : a ≠ coeff j := fun e => by rw [e,x] at dis; omega
  have w : a ≠ coeff j + 8 := fun e => by rw [e,y] at dis; omega
  have r : a ≠ coeff j + 16 := fun e => by rw [e,z] at dis; omega
  rw [putCoeff,if_neg r,if_neg w,if_neg u]

private theorem read_put {m : Mem} {i j : Nat} {v : Triple} (hi : i < 25) (hj : j < 25) :
    read (putCoeff m j v) i = if i = j then v else read m i := by
  obtain ⟨a,b,c⟩ := coeff_offsets hi
  by_cases h : i = j
  · subst j
    simp [read,putCoeff]
  · rw [if_neg h, read, read, away hj (by rw [a]; omega), away hj (by rw [b]; omega),
        away hj (by rw [c]; omega)]

private theorem input_put {n X i : Nat} {m : Mem} {v : Triple}
    (hn : n ≤ 104) (hi : i < 25) (h : Input m n X) : Input (putCoeff m i v) n X := by
  intro j hj
  have lim : (alignToDword (limb j)).toNat < 0x5000 := by
    rw [alignToDword_toNat, limb_nat (by omega)]
    omega
  rw [← h j hj, getLimb, getLimb, away hi (by omega)]

attribute [local irreducible] pass

theorem convert_exact {n X i : Nat} {m : Mem} (k : Nat)
    (bound : n ≤ 104) (fit : X < 2^(32*n)) (size : i+k ≤ 25) (h : Input m n X) :
    (∀ j < i, read (convert n k i m) j = read m j) ∧
    (∀ j < k, read (convert n k i m) (i+j) = encode (X / P_F^j % P_F)) ∧
    Input (convert n k i m) n (X / P_F^k) := by
  induction k generalizing i X m with
  | zero => simpa [convert] using h
  | succ k ih =>
    obtain ⟨eq,input,frame⟩ := pass_exact bound fit h
    let u := (pass n m (0,0,0)).1
    let t := putCoeff u i (encode (X%P_F))
    have inp : Input t n (X/P_F) := input_put bound (by omega) input
    obtain ⟨old,vals,rest⟩ := ih (i := i+1) (X := X/P_F) (m := t)
      (lt_of_le_of_lt (Nat.div_le_self _ _) fit) (by omega) inp
    simp only [convert,eq]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [old j (by omega)]
      unfold t
      rw [read_put (by omega) (by omega), if_neg (by omega)]
      exact read_eq (by omega) frame
    · intro j hj
      cases j with
      | zero =>
        change read (convert n k (i+1) t) i = _
        rw [old i (by omega)]
        unfold t
        rw [read_put (by omega) (by omega), if_pos rfl, pow_zero, Nat.div_one]
      | succ j =>
        rw [show i+(j+1) = i+1+j by omega, vals j (by omega), Nat.div_div_eq_div_mul, pow_succ']
    · rw [Nat.div_div_eq_div_mul, ← pow_succ'] at rest
      exact rest

end Alias29.U2752.LeafPoly
