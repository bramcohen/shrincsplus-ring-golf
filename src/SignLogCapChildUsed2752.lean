import SignLogCapChildPool2752
import HT3MatchedFields2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {H i j n : Nat} (L : Layout H) {count : Nat → Nat} {s : MachineState}

def used (count : Nat → Nat) (x : Word) : Prop :=
  ∃ i j, 2 ≤ i ∧ j < count i ∧ j < L.cap i ∧ x.toNat = L.slot i j

theorem used_sub (x : Word) (a : L.used count x) : L.occupiedSpace x := by
  obtain ⟨i,j,hi,_,hj,pos⟩ := a
  exact ⟨i,j,hi,hj,pos⟩

theorem used_pool (count : Nat → Nat) : Pool (L.used count) :=
  ⟨fun x hx => L.pool.entry x (L.used_sub x hx),
   fun x hx y hy => L.pool.separate x (L.used_sub x hx) y (L.used_sub y hy)⟩

theorem unused {x : Word} (hi : 2 ≤ i) (room : count i < L.cap i)
    (pos : x.toNat = L.slot i (count i)) : ¬ L.used count x := by
  rintro ⟨k,r,hk,hr,cap,e⟩
  unfold slot at pos e
  rcases lt_trichotomy k i with lt | rfl | gt
  · have := L.ordered hk lt
    omega
  · omega
  · have := L.ordered hi gt
    omega

def bump (count : Nat → Nat) (i k : Nat) : Nat := count k + if k = i then 1 else 0

theorem used_bump (i : Nat) (x : Word) (a : L.used count x) : L.used (bump count i) x := by
  obtain ⟨k,r,hk,hr,cap,e⟩ := a
  exact ⟨k,r,hk,lt_of_lt_of_le hr (Nat.le_add_right _ _),cap,e⟩

theorem used_step {x : Word} (hi : 2 ≤ i) (room : count i < L.cap i)
    (pos : x.toNat = L.slot i (count i)) :
    ∀ z, L.used (bump count i) z ↔ L.used count z ∨ z = x := by
  intro z
  constructor
  · rintro ⟨k,r,hk,hr,cap,e⟩
    by_cases h : r < count k
    · exact .inl ⟨k,r,hk,h,cap,e⟩
    unfold bump at hr
    split at hr
    next eq =>
      subst k
      rw [show r = count i by omega] at e
      exact .inr (BitVec.eq_of_toNat_eq (e.trans pos.symm))
    next => omega
  · rintro (a|rfl)
    · exact L.used_bump i z a
    · exact ⟨i,count i,hi,by simp [bump],room,pos⟩

theorem margins {x : Word} (hi : 2 ≤ i) (room : count i < L.cap i)
    (pos : x.toNat = L.slot i (count i)) :
    ∀ z, L.used count z → z.toNat+32 ≤ x.toNat ∨ x.toNat+32 ≤ z.toNat := by
  intro z hz
  have slot : L.occupiedSpace x := ⟨i,count i,hi,room,pos⟩
  exact (L.pool.separate z (L.used_sub z hz) x slot).resolve_left
    (fun e => L.unused hi room pos (e ▸ hz))

theorem old_used (hi : 2 ≤ i) (room : count i < L.cap i)
    (start : (TopHash.start s).toNat = L.base i) (hj : j < count i) :
    L.used count (HT3.Matched.old s j) := by
  have bound := (L.range hi (lt_trans hj room)).2.1
  unfold slot at bound
  refine ⟨i,j,hi,hj,lt_trans hj room,?_⟩
  have fit : (BitVec.ofNat 64 (32*j)).toNat = 32*j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [HT3.Matched.old,BitVec.toNat_add_of_lt (by omega),start,fit]
  rfl

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout
