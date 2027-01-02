import SignLogUpperNumber2752
import SignLogHeapTipDet2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

def layerNumber : Layer → Fin 3
  | .ht0 => 0
  | .ht1 => 1
  | .ht2 => 2

def value (r : Rec) := r.lo.toNat + 2^64 * r.hi.toNat

theorem packed (v : Ans) (d : ℕ) (hd : d = 55 ∨ d = 56) :
    (v.extractLsb' 0 64).toNat + 2^64 *
      ((rv64_remu (v.extractLsb' 128 64) 131 <<< d) |||
        (((v.extractLsb' 64 64) <<< (64-d)) >>> (64-d))).toNat =
    v.toNat % 2^(64+d) + (v.extractLsb' 128 64).toNat % 131 * 2^(64+d) := by
  let x := v.extractLsb' 64 64
  let y := v.extractLsb' 128 64
  have md : ((x <<< (64-d)) >>> (64-d)).toNat < 2^d := by
    rw [bv_shl_shr_toNat x (64-d) (by omega), show 64 - (64-d) = d by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have dg : (rv64_remu y 131).toNat = y.toNat % 131 := rfl
  have small : (rv64_remu y 131).toNat <<< d < 2^64 := by
    rw [dg,Nat.shiftLeft_eq]
    rcases hd with rfl | rfl <;> omega
  rw [BitVec.or_comm,BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt small,
      nat_lor_eq_add_of_shift md,dg,bv_shl_shr_toNat _ (64-d) (by omega),
      show 64 - (64-d) = d by omega]
  simp only [x,y,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  rcases hd with rfl | rfl <;> omega

theorem pair_value (l : Layer) (H : Heap) (i j : ℕ) (v : BitVec 256)
    (m : ℕ) (flag : BitVec 32) :
    value (pairRec l H i j v m flag) = (OwnerModel.labelDec v).val :=
  packed v 56 (.inr rfl)

theorem tip_value (l : Layer) (v : BitVec 256) (lk lab flag : BitVec 32) :
    value (tipRec l v lk lab flag) =
      (if layerNumber l = 0 then (OwnerModel.labelDec v).val else (UpperModel.shortDec v).val) := by
  cases l with
  | ht0 => exact packed v 56 (.inr rfl)
  | ht1 => exact packed v 55 (.inl rfl)
  | ht2 => exact packed v 55 (.inl rfl)

theorem value_eq (r s : Rec) : value r = value s ↔ r.lo = s.lo ∧ r.hi = s.hi := by
  unfold value
  constructor
  · intro e
    constructor <;> apply BitVec.eq_of_toNat_eq <;> omega
  · rintro ⟨l,h⟩
    rw [l,h]

theorem fresh_twin (rs : List Rec) (r : Rec) (fresh : value r ∉ rs.map value) :
    firstTwin rs r.lo r.hi = none := by
  rw [firstTwin,List.findIdx?_eq_none_iff]
  intro s mem
  have ne : value s ≠ value r := fun eq => fresh (List.mem_map.mpr ⟨s,mem,eq⟩)
  rw [ne_eq,value_eq] at ne
  simpa [Bool.and_eq_true,beq_iff_eq] using ne
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open LowerFrames (position origin level)

def height (l : Layer) := choose l 9 10 9

theorem height_bounds (l : Layer) : 9 ≤ height l ∧ height l ≤ 10 := by
  cases l <;> decide

theorem doubled (b : ℕ) (hb : b ≤ 1024) : w b <<< (1 : ℕ) = w (b*2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : b < 2^64)]

theorem spread (l : Layer) (b : ℕ) (hb : b ≤ 1024) (u : Word)
    (base : position l b = (w b,u)) (j : ℕ) (lo : b ≤ j) (hi : j < b*2) :
    position l j = (w b,u) := by
  induction lo with
  | refl => exact base
  | @step j lo ih =>
    have ne : w (j+1) ≠ w (b*2) := by
      intro eq
      have H := congrArg BitVec.toNat eq
      simp only [w, BitVec.toNat_ofNat] at H
      omega
    rw [position, ih (by omega)]
    dsimp only
    rw [doubled b hb, if_neg ne]

theorem next_level (l : Layer) (b n : ℕ) (pos : 0 < b) (hb : b ≤ 1024)
    (base : position l b = (w b,w (n+1))) :
    position l (b*2) = (w (b*2),w n) := by
  have last := spread l b hb _ base (b*2-1) (by omega) (by omega)
  have step : w (n+1) + (-1#64) = w n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (-1#64).toNat = 2^64-1 from rfl]
    simp only [w,BitVec.toNat_ofNat]
    omega
  have eq : b*2-1+1 = b*2 := by omega
  conv => lhs; rw [← eq,position,last]
  dsimp only
  rw [eq,doubled b hb,if_pos rfl,step]

theorem first_position (l : Layer) (d : ℕ) (hd : d < height l) :
    position l (2^d) = (w (2^d),w (height l-1-d)) := by
  have bound := (height_bounds l).2
  induction d with
  | zero => cases l <;> rfl
  | succ d ih =>
    have prev := ih (by omega)
    have hb : 2^d ≤ 1024 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 10)
    rw [show height l-1-d = height l-1-(d+1)+1 by omega] at prev
    rw [Nat.pow_succ]
    exact next_level l _ _ (Nat.two_pow_pos _) hb prev

theorem row_position (l : Layer) (d j : ℕ) (hd : d < height l)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    origin l j = w (2^d) ∧ level l j = w (height l-1-d) := by
  have bound := (height_bounds l).2
  have hb : 2^d ≤ 1024 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 10)
  rw [Nat.pow_succ] at hi
  rw [origin,level,spread l _ hb _ (first_position l d hd) j lo hi]
  exact ⟨rfl,rfl⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

def six (a b c d e f : Word) :=
  a.toNat + b.toNat*2^64 + c.toNat*2^128 + d.toNat*2^192 + e.toNat*2^256 + f.toNat*2^320

theorem six_lt (a b c d e f : Word) : six a b c d e f < 2^384 := by
  unfold six
  omega

def load (I : Inputs) : UpperModel.Inputs := fun j =>
  let t := I.triple j.val
  (⟨((t 2).toNat + 2*(t 5).toNat + 4*(t 8).toNat) % 8,Nat.mod_lt _ (by decide)⟩,
    ⟨six (t 0) (t 1) (t 3) (t 4) (t 6) (t 7),six_lt ..⟩)

theorem flags (I : Inputs) (j : Fin 1024)
    (bits : ∀ k ∈ [2,5,8], (I.triple j.val k).toNat < 2) :
    (load I j).1.val =
      (I.triple j.val 2).toNat + 2*(I.triple j.val 5).toNat + 4*(I.triple j.val 8).toNat := by
  have := bits 2 (by simp)
  have := bits 5 (by simp)
  have := bits 8 (by simp)
  exact Nat.mod_eq_of_lt (by omega)

theorem join_word (x y : Word) (d : ℕ) (lo : x.toNat < 2^d) (hi : y.toNat * 2^d < 2^64) :
    (x ||| (y <<< d)).toNat = x.toNat + y.toNat * 2^d := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; exact hi), nat_lor_eq_add_of_shift lo]

theorem shifted (x : Word) (d : ℕ) (hi : x.toNat * 2^d < 2^64) :
    (x <<< d).toNat = x.toNat * 2^d := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hi]

theorem six_answer (v : Ans) :
    six (v.extractLsb' 0 64) (v.extractLsb' 64 64) (v.extractLsb' 128 64)
      (v.extractLsb' 192 64) 0 0 = v.toNat := by
  simp only [six,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,show (0 : Word).toNat = 0 from rfl]
  omega

theorem six_pair (x y : Rec) :
    six x.lo x.hi y.lo y.hi 0 0 = value x + 2^128 * value y := by
  simp only [six, value, show (0 : Word).toNat = 0 from rfl]
  omega

theorem eight (f : ℕ → Word) :
    (packWords 8 f).toNat = (f 0).toNat + 2^64*(f 1).toNat +
      2^128*six (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  simp only [packWords_toNat, Finset.sum_range_succ, Finset.sum_range_zero, six]
  omega

theorem read_query (f : ℕ → Word) (I : Inputs) (k : Fin 3) (p : Place) (x : Atom)
    (hd : (f 0).toNat = x.word (load I) k) (tree : (f 1).toNat = upperDigits p k.castSucc)
    (body : six (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) = x.body (load I)) :
    mkQuery 1 le_rfl f = x.query (load I) k p := by
  suffices eq : packWords 8 f = BitVec.ofNat 512 (x.code (load I) k p) from
    congrArg (fun v : BitVec 512 => (⟨0,v⟩ : Query)) eq
  apply BitVec.eq_of_toNat_eq
  rw [eight, hd, tree, body, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (x.bound (load I) k p)]
  rfl
end
end Alias29.U2752.LogHeap.Logical.Upper
