import Uniform2752NonceOwnerPicks
import Uniform2752NoncePaidCatalog

/-! See ReaderOwnerCells2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Short2755.Primary.RootGame.FitsCert (P)
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.MenuChain (Triple load)
open Reveal.Opening (Row half quarter)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead (side)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

namespace ReturnChoice.Source
variable {l r : Receipt} {p : P} {A B : Count.Snapshot p}

theorem Receipt.menuOfLoad {s t : MachineState} {u v : Word}
    (eq : load s (u+24) = load t (v+24)) : Receipt.menuWords s t u v := by
  have mid := congrArg Triple.mid eq
  have hi := congrArg Triple.hi eq
  simp only [load,BitVec.add_assoc] at mid hi
  exact ⟨congrArg Triple.lo eq,mid,hi⟩

theorem Receipt.Shared.ownerCells (same : l.Shared r)
    (a : A.AtOffer l.x l.v l.i) (b : B.AtOffer r.x r.v r.i)
    (picks : ∀ o t, A.pick o t = B.pick o t)
    (values : ∀ o t m, A.present o t m → ∀ d,
      Count.PaidVector p l.x o t d m = Count.PaidVector p r.x o t d m)
    (tree : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.TreeEq (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D l.x) l.v r.v)
    (query : Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v) : l.PaidCells r := by
  obtain ⟨_,_,_,_,_,_,f,lx,_⟩ := a.rows.logged
  obtain ⟨_,_,_,_,_,_,g,ly,_⟩ := b.rows.logged
  have c : Count.MenuMatch A B l.x r.x := ⟨picks,values,same.degrees f lx g ly⟩
  obtain ⟨o,row⟩ := Count.Snapshot.AtOffer.ownerExists p l.x a.place
  have other := row.trans same.row
  let u := Row.half.side l.tipAt
  let bit := Row.quarter.side l.tipAt
  have left : l.leftPtr = A.pointer o (side (!u)) := a.halfAddress o row (!u)
  have right : r.leftPtr = B.pointer o (side (!u)) := by
    unfold Receipt.leftPtr Row.sibling
    rw [← same.turns.1]
    exact b.halfAddress o other (!u)
  have first : half l.tipAt = A.pointer o (side u) := a.halfAddress o row u
  have second : half r.tipAt = B.pointer o (side u) := by
    unfold half Row.chosen
    rw [← same.turns.1]
    exact b.halfAddress o other u
  refine ⟨?_,?_,?_,same.ownerPath tree,query⟩
  · rw [left,right]
    exact Receipt.menuOfLoad (Count.MenuMatch.half a b c o (side (!u)))
  · unfold Receipt.rightPtr Row.sibling
    rw [first,second,← same.turns.2]
    exact Receipt.menuOfLoad (Count.MenuMatch.quarter a b c o (side u) (!bit)).1
  · unfold quarter Row.chosen
    rw [first,second,← same.turns.2]
    exact (Count.MenuMatch.quarter a b c o (side u) bit).2

#print axioms Receipt.menuOfLoad
#print axioms Receipt.Shared.ownerCells
end ReturnChoice.Source
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
