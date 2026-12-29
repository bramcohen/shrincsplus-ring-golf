import SignLogCapFixed2752
import SignLogOwnerTraversal2752

/-! See docs/reduction/SignLogCapRead2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
open Stores.OwnerOffer (Entry Pair regs)
open PathWire (OwnerCells observed words Linked MenuLinks InMenu)
open Reveal.Opening (Row half quarter record)
open Reveal (atN lowerValue)
open OwnerFinish (bank ReadCells)
open Attached.Route.HeadTrail (Opening)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t : MachineState} {k : Fin 4} {r : ℕ} {x : Word}

private theorem entryCell (e : Entry x) (i : Word) (hi : i.toNat ≤ 16) :
    fixedAddr (x+i) := by
  unfold Entry at e
  right; right; right
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem Fixed.cells (a : Fixed s t) (left : t.getReg .x17 = s.getReg .x17)
    (right : t.getReg .x18 = s.getReg .x18) (links : Linked k r s)
    (pair : Pair (regs s)) : OwnerCells k r s t := by
  refine ⟨left,right,?_,?_⟩
  · intro j hj
    exact a _ (entryCell (links.both pair (j := j+1) hj).1 _ (by decide))
  · intro j hj
    have e := (links.both pair hj).2
    rw [words,words,a _ (.inr (.inr (.inr e.1))),a _ (entryCell e 8 (by decide))]

private theorem menuCell (e : InMenu x) (i : Word) (hi : i.toNat ≤ 48) :
    fixedAddr (x+i) := by
  unfold InMenu at e
  right; right; left
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

private theorem Fixed.recordEq (a : Fixed s t) (e : InMenu x) :
    record t x = record s x := by
  rw [record,record,a _ (menuCell e 24 (by decide)),a _ (menuCell e 32 (by decide)),
    a _ (menuCell e 40 (by decide))]

theorem Fixed.bankEq (a : Fixed s t) (j : Fin 21) (d : Fin 54) :
    lowerValue t (bank j d) = lowerValue s (bank j d) := by
  have pos : (bank j d).toNat = 0x800000 + 24*(54*j.val + d.val) := by
    rw [bank,atN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have extra (i : Word) (hi : i.toNat ≤ 16) : fixedAddr (bank j d + i) := by
    right; right; right
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  rw [lowerValue,lowerValue,a _ (.inr (.inr (.inr (by omega)))),
    a _ (extra 8 (by decide)),a _ (extra 16 (by decide))]

private theorem Fixed.childEq (a : Fixed s t) (r : Row) (b : Bool)
    (e : (r = .half ∧ Entry x) ∨ (r = .quarter ∧ InMenu x)) :
    r.child t x b = r.child s x b := by
  rw [Row.child,Row.child,WordMem.getWord32_eq,WordMem.getWord32_eq,a]
  have small : (if b then (4 : Word) else 0).toNat ≤ 4 := by cases b <;> decide
  rcases e with ⟨rfl,valid⟩|⟨rfl,valid⟩
  · unfold Entry at valid
    have offset : (signExtend12 Row.half.offset).toNat = 16 := rfl
    right; right; right
    rw [alignToDword_toNat,Row.addr,BitVec.toNat_add,BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold InMenu at valid
    have offset : (signExtend12 Row.quarter.offset).toNat = 48 := rfl
    right; right; left
    rw [alignToDword_toNat,Row.addr,BitVec.toNat_add,BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem Fixed.reads (a : Fixed s t) (root : t.getReg .x17 = s.getReg .x17)
    (e : Entry (s.getReg .x17)) (menu : MenuLinks s) : ReadCells s t 0 := by
  refine ⟨root,?_,fun b => a.childEq _ b (.inl ⟨rfl,e⟩),
    fun b => a.childEq _ b (.inr ⟨rfl,menu.halves _⟩),?_,?_,?_,?_⟩
  · intro r
    rw [MachineState.getByte,a _ (by cases r <;> unfold fixedAddr <;> decide)]
    rfl
  · rintro _ rfl
    exact a.recordEq (menu.halves _)
  · rintro _ rfl
    exact a.recordEq (menu.quarters _)
  · have q : InMenu (quarter s) := menu.quarters _
    unfold InMenu at q
    rw [WordMem.getWord32_eq,WordMem.getWord32_eq,a]
    right; right; left
    rw [alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  · intro i
    exact a.bankEq i ⟨53 - Stores.OwnerOffer.Callback.decoded 0 i,by omega⟩

theorem Fixed.opening (a : Fixed s t) (root : t.getReg .x17 = s.getReg .x17)
    (e : Entry (s.getReg .x17)) (menu : MenuLinks s) (data : Opening s) :
    MenuLinks t ∧ Opening t := by
  have read := a.reads root e menu
  refine ⟨read.menu menu,?_,?_,?_,?_⟩
  · rw [read.opening.first]
    exact data.halfMark
  · rw [read.opening.second]
    exact data.quarterMark
  · rw [read.opening.nonce]
    exact data.nonce
  · intro j d
    rw [a.bankEq j d]
    exact data.choices j d

end Alias29.U2752.LogHeads.Bucket.Site
