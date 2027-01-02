import SignLogCapLowerTrail2752
import SignLogCapLowerSpatial2752
import SignLogCapLowerAccount2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Uniform2752.Digest (Place)
open LowerFrames (count)
def route (p : Place) (l : Layer) := Lower.route (lower l) (row p l)
def indexAt (p : Place) (l : Layer) (n : ℕ) :=
  2^(depth p l - n) + route p l / 2^(n+1)

theorem route_limits (p : Place) (l : Layer) :
    depth p l ≤ 9 ∧ route p l < 2^(depth p l+1) ∧ indexAt p l 0 < count l / 2 := by
  cases l
  · change 8 ≤ 9 ∧ p.2.2.1.val < 512 ∧ 256 + p.2.2.1.val / 2 < 512
    have h : p.2.2.1.val < 512 := p.2.2.1.isLt
    omega
  · have h : p.2.1.val < 992 := p.2.1.isLt
    change (if p.2.1.val < 960 then 9 else 8) ≤ 9 ∧
      (if p.2.1.val < 960 then p.2.1.val else p.2.1.val-480) <
        2^((if p.2.1.val < 960 then 9 else 8)+1) ∧
      2^(if p.2.1.val < 960 then 9 else 8) +
        (if p.2.1.val < 960 then p.2.1.val else p.2.1.val-480) / 2 < 992
    split_ifs <;> norm_num <;> omega
  · change 8 ≤ 9 ∧ p.1.val < 512 ∧ 256 + p.1.val / 2 < 512
    have h : p.1.val < 512 := p.1.isLt
    omega

theorem index_root (p : Place) (l : Layer) : indexAt p l (depth p l) = 1 := by
  rw [indexAt,Nat.sub_self,pow_zero,Nat.div_eq_of_lt (route_limits p l).2.1]

theorem index_step (p : Place) (l : Layer) {n : ℕ} (le : n+1 ≤ depth p l) :
    indexAt p l n = 2*indexAt p l (n+1) + (route p l / 2^(n+1))%2 := by
  rw [indexAt,indexAt,show depth p l - n = depth p l - (n+1) + 1 by omega,
    pow_succ,pow_succ 2 (n+1),← Nat.div_div_eq_div_mul]
  omega

theorem index_range (p : Place) (l : Layer) {n : ℕ} (le : n ≤ depth p l) :
    1 ≤ indexAt p l n ∧ indexAt p l n < count l / 2 := by
  constructor
  · unfold indexAt
    have : 0 < 2^(depth p l - n) := by positivity
    exact Nat.le_trans this (Nat.le_add_right _ _)
  · induction n with
    | zero => exact (route_limits p l).2.2
    | succ k ih =>
      have h := ih (by omega)
      rw [index_step p l le] at h
      omega
end

section
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Signer.Scan.Attached (Layer lower)
open Signer.Scan.Attached.Route (row depth)
open Uniform2752.Digest (Place)
private theorem mask_zero (f i : ℕ) : f &&& 2 ^ i = 0 ↔ f.testBit i = false := by
  constructor
  · intro h
    have e := congrArg (fun n : ℕ => n.testBit i) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro a
    by_cases e : i = a
    · subst a
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,e]

theorem direction (p : Place) (l : Layer) {n : ℕ} (le : n ≤ depth p l) :
    Lower.bit (lower l) (row p l) n = 0 ↔ (route p l / 2^n)%2 = 0 := by
  have bounds := route_limits p l
  have hi : route p l < 2^64 :=
    bounds.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have power : 2^n < 2^64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : (Lower.bit (lower l) (row p l) n).toNat = route p l &&& 2^n := by
    unfold route at hi ⊢
    rw [Lower.bit,HT3.word,HT3.word,BitVec.toNat_and,bv_ofNat_toNat_of_lt hi,
      bv_ofNat_toNat_of_lt power]
  have same : Lower.bit (lower l) (row p l) n = 0 ↔ route p l &&& 2^n = 0 :=
    ⟨fun h => e.symm.trans (by rw [h]; rfl),
      fun h => BitVec.eq_of_toNat_eq (e.trans h)⟩
  rw [same,mask_zero,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
  omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Uniform2752.Digest (Place)
open LowerFrames (count)
variable {l : Layer} {s : MachineState} {a : Account} {p : Place}
    {j n : Nat} {x : Word} {q : Word × Word}

def Occupied (l : Layer) (a : Account) (j : Nat) (x : Word) :=
  live l j (a.len j) x

def Both (l : Layer) (a : Account) (j : Nat) (q : Word × Word) :=
  Occupied l a (2*j) q.1 ∧ Occupied l a (2*j+1) q.2

structure Forest (l : Layer) (a : Account) (s : MachineState) : Prop where
  valid : Account.Valid l a
  links : ∀ j, 2 ≤ j → j < count l / 2 → ∀ x, Occupied l a j x →
    Both l a j (Lower.children s x)

theorem Occupied.cell (aok : Account.Valid l a) (lo : 2 ≤ j) (hi : j < count l)
    (here : Occupied l a j x) : Lower.Cell x ∧ 0xc0000 ≤ x.toNat := by
  have room := room_live hi (aok.length _ lo hi) here
  have bounds := room.bounds hi
  exact ⟨⟨by omega,by omega,room.align⟩,bounds.1⟩

theorem Both.next (le : n+1 ≤ depth p l)
    (both : Both l a (indexAt p l (n+1)) q) :
    Occupied l a (indexAt p l n) (pick p l (n+1) q) := by
  simp only [index_step p l le,pick,direction p l le]
  split
  next zero => rw [zero,Nat.add_zero]; exact both.1
  next nz =>
    have one : (route p l / 2^(n+1))%2 = 1 := by omega
    rw [one]; exact both.2

theorem Forest.linked_at (f : Forest l a s) (le : n ≤ depth p l)
    (both : Both l a (indexAt p l n) q) : Linked p l s n q := by
  induction n generalizing q with
  | zero =>
    have range := index_range p l le
    exact .tip ⟨(Occupied.cell f.valid (by omega) (by omega) both.1).1,
      (Occupied.cell f.valid (by omega) (by omega) both.2).1⟩
  | succ n ih =>
    have range := index_range p l le
    have cur := both.next le
    have lo : 2 ≤ indexAt p l n := by rw [index_step p l le]; omega
    have high := (index_range p l (n := n) (by omega)).2
    have rest := f.links _ lo high _ cur
    exact .join ⟨(Occupied.cell f.valid (by omega) (by omega) both.1).1,
      (Occupied.cell f.valid (by omega) (by omega) both.2).1⟩
      (Occupied.cell f.valid lo (by omega) cur).2 (ih (by omega) rest)

theorem Forest.linked (f : Forest l a s) (p : Place) (both : Both l a 1 q) :
    Linked p l s (depth p l) q :=
  f.linked_at le_rfl (by rw [index_root]; exact both)
end

end Alias29.U2752.LogHeap.Meter
