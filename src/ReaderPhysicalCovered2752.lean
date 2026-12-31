import ReaderPhysicalWidths2752

/-! ReaderPhysicalNonce2752.md. The two table lookups keep every selected pointer in range. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf
open Short2755.Primary.RootGame.FitsCert (P)
open MenuRisk (Width)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
  (History quarterSlot halfSlot addrOf)
open _root_.Alias29.U2752.SignerLog (sub)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

namespace Snapshot
variable {p : P} {sk : SecretKey} {q : Hash} (r : Snapshot p)

theorem childSlot (o : Owner p) {t : Fin 6} (h : t.val < 2) (i : Rank p t)
    (b : Bool) (n : Fin 5) (eq : n.val = Width.coord i.val b) :
    r.quarter o (t := Width.child t h b) (by simp only [Width.child]; omega)
        ⟨Width.coord i.val b,Width.fits _ _ h i b⟩ =
      quarterSlot (r.owner o) ⟨t.val,h⟩ ⟨b.toNat,by cases b <;> decide⟩ n := by
  have a : (⟨((Width.child t h b).val-2)/2,by omega⟩ : Fin 2) = ⟨t.val,h⟩ := by
    apply Fin.ext
    cases b <;> simp only [Width.child,Bool.toNat_false,Bool.toNat_true] <;> omega
  have c : (⟨((Width.child t h b).val-2)%2,by omega⟩ : Fin 2) =
      ⟨b.toNat,by cases b <;> decide⟩ := by
    apply Fin.ext
    cases b <;> simp only [Width.child,Bool.toNat_false,Bool.toNat_true] <;> omega
  have d : (branchCell o h i b).2 = n := Fin.ext eq.symm
  unfold quarter
  rw [a,c]
  exact congrArg (quarterSlot (r.owner o) ⟨t.val,h⟩ ⟨b.toNat,by cases b <;> decide⟩) d

theorem linkedOfRecord (hist : History q p r.before r.kept r.after)
    (ok : SquareTable.Correct r.before) (o : Owner p) {t : Fin 6} (h : t.val < 2)
    (k : Fin 25) (bound : k.val < (width p).length t)
    (mem : halfSlot (r.owner o) ⟨t.val,h⟩ k ∈ r.kept)
    {w : BitVec 64} (ptr : w = addrOf (halfSlot (r.owner o) ⟨t.val,h⟩ k)) :
    r.linked o h ⟨k.val,bound⟩ w := by
  obtain ⟨l,m,el,em,ml,mm,left,right⟩ := hist.squareChildren ok mem
  refine ⟨⟨k,mem,ptr⟩,?_⟩
  intro b
  dsimp only
  rw [ptr]
  cases b
  · rw [r.childSlot o h ⟨k.val,bound⟩ false l el]
    exact ⟨ml,left⟩
  · rw [r.childSlot o h ⟨k.val,bound⟩ true m em]
    exact ⟨mm,right⟩

theorem squareBefore (real : r.Realized sk q) : SquareTable.Correct r.before := by
  obtain ⟨_,_,x,_,_,_,_,_,_,_,_,_,_,ordinary,_⟩ := real
  obtain ⟨_,_,_,_,_,_,front,_,_⟩ := ordinary.logged
  let input : ShrincsGolf.Input sub.sizes .sign := (x.sk,x.m)
  exact
    SquareTable.preserve (SquareTable.initial input)
      (fun a lo _ => front.tableHigh a (by omega))

theorem covered (real : r.Realized sk q) : r.Covered := by
  have ok := r.squareBefore real
  obtain ⟨_,hist,x,_,_,_,_,_,_,_,ep,_,view,ordinary,_⟩ := real
  have size := (snapshotSize p).symm.trans r.size
  subst p
  obtain ⟨_,_,_,_,_,_,front,_,_⟩ := ordinary.logged
  let input : ShrincsGolf.Input sub.sizes .sign := (x.sk,x.m)
  have high := front.tableHigh.trans hist.copy.tableHigh
  intro o t h
  obtain ⟨k,mem,ptr,n,lt,ix⟩ := view.halfRecord size (r.owner o) ⟨t.val,h⟩
  have bound := SquareTable.bounded (p := x.p) (t := t) input high r.height r.size h k n lt ix
  exact ⟨⟨k.val,bound⟩,r.linkedOfRecord hist ok o h k bound mem ptr⟩

theorem selectedRank (real : r.Realized sk q) (o : Owner p) (t : Fin 6) :
    ∃ i : Rank p t, r.pick o t = some i ∧ r.present o t i ∧ r.matchesPointer o t i := by
  obtain ⟨i,eq,mem⟩ := r.pickExists (r.covered real) o t
  exact ⟨i,eq,mem,(r.pickMatches o t i eq).1⟩

#print axioms childSlot
#print axioms linkedOfRecord
#print axioms squareBefore
#print axioms covered
#print axioms selectedRank
end Snapshot
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
