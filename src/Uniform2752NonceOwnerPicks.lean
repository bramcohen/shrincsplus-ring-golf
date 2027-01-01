import Uniform2752NonceOwnerCommon
import ReaderPhysicalCovered2752

/-! See ReaderOwnerPicks2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open MenuRisk (Width)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.Signer.Scan.Reveal.Opening (Row)
open _root_.Alias29.U2752.Signer.MenuChain (load)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Chain)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (Fill History Slot quarterSlot halfSlot addrOf quarterFill halfFill)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

open _root_.Alias29.U2752.Signer.MenuMiss (degree)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid)


def PaidVector (p : P) (x : Paid) := vectorAt p (physicalZeros x.sk x.h p) x.h

structure MenuMatch {p : P} (r s : Snapshot p) (x y : Paid) : Prop where
  picks : ∀ o t, r.pick o t = s.pick o t
  values : ∀ o t m, r.present o t m → ∀ d,
    PaidVector p x o t d m = PaidVector p y o t d m
  degrees : ∀ j, j < 2 → degree r.before j = degree s.before j ∧ degree r.before j ≤ 7

namespace MenuMatch
variable {p : P} {r s : Snapshot p} {x y : Paid} {v i w j : MachineState}
  (a : r.AtOffer x v i) (b : s.AtOffer y w j) (c : MenuMatch r s x y)

include a c in
theorem selected (o : Owner p) (t : Fin 6) :
    ∃ m : Rank p t, r.matchesPointer o t m ∧ s.matchesPointer o t m ∧
      ∀ d, PaidVector p x o t d m = PaidVector p y o t d m := by
  obtain ⟨m,pick,live,hit⟩ := r.selectedRank a.real o t
  rw [c.picks] at pick
  exact ⟨m,hit,(s.pickMatches o t m pick).1,c.values o t m live⟩

include a b c in
theorem half (o : Owner p) (u : Fin 2) :
    load v (r.pointer o u+24) = load w (s.pointer o u+24) := by
  let t : Fin 6 := ⟨u.val,by omega⟩
  have h : t.val < 2 := u.isLt
  obtain ⟨m,l,k,same⟩ := selected a c o t
  rw [Snapshot.matchesPointer,dif_pos h] at l k
  obtain ⟨_,lf,ll⟩ := a.halfAtRank l
  obtain ⟨_,rf,rr⟩ := b.halfAtRank k
  obtain ⟨eq,le⟩ := c.degrees 0 (by decide)
  rw [← eq] at rr
  exact ll.trans ((commonNode lf rf same _ le).trans rr.symm)

theorem address {z : Snapshot p} {o : Owner p} {t : Fin 6} {m : Rank p t}
    (u : Fin 2) (bit : Bool)
    (eq : t.val = 2+2*u.val+(if bit then 1 else 0)) (h : 2 ≤ t.val)
    (hit : z.matchesPointer o t m) :
    z.quarter o h m ∈ z.kept ∧ Row.quarter.child z.after (z.pointer o u) bit =
      addrOf (z.quarter o h m) := by
  have side : (⟨(t.val-2)/2,by omega⟩ : Fin 2) = u := by
    apply Fin.ext
    change (t.val-2)/2 = u.val
    split at eq <;> omega
  have test : decide ((t.val-2)%2 = 1) = bit := by
    cases bit <;> simp at eq ⊢ <;> omega
  rw [Snapshot.matchesPointer,dif_neg (Nat.not_lt.mpr h)] at hit
  dsimp only at hit
  rw [side,test] at hit
  exact hit

include a b c in
theorem quarter (o : Owner p) (u : Fin 2) (bit : Bool) :
    let P := Row.quarter.child v (r.pointer o u) bit
    let Q := Row.quarter.child w (s.pointer o u) bit
    load v (P+24) = load w (Q+24) ∧ v.getWord32 (P+48) = w.getWord32 (Q+48) := by
  let t : Fin 6 := ⟨2+2*u.val+(if bit then 1 else 0),by split <;> omega⟩
  have h : 2 ≤ t.val := by dsimp only [t]; omega
  obtain ⟨m,l,k,same⟩ := selected a c o t
  obtain ⟨lm,la⟩ := address (t := t) u bit rfl h l
  obtain ⟨rm,ra⟩ := address (t := t) u bit rfl h k
  have left : Row.quarter.child v (r.pointer o u) bit = addrOf (r.quarter o h m) :=
    (a.quarterLink o u bit).trans la
  have right : Row.quarter.child w (s.pointer o u) bit = addrOf (s.quarter o h m) :=
    (b.quarterLink o u bit).trans ra
  obtain ⟨⟨_,lf,ll⟩,ln⟩ := a.quarterAt lm
  obtain ⟨⟨_,rf,rr⟩,rn⟩ := b.quarterAt rm
  obtain ⟨eq,le⟩ := c.degrees 1 (by decide)
  rw [← eq] at rr
  dsimp only
  rw [left,right]
  exact ⟨ll.trans ((commonNode lf rf same _ le).trans rr.symm),
    BitVec.eq_of_toNat_eq (ln.trans rn.symm)⟩

#print axioms selected
#print axioms half
#print axioms address
#print axioms quarter
end MenuMatch
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
