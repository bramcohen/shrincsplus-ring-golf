import Uniform2752NonceOwnerCells
import ReaderPhysicalExit2752

/-! See ReaderOwnerJoin2752 and ReaderOwnerExit2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (words query)
open Issue (Prefix ownerStop)
open Stores.OwnerOffer.Callback (Back)
open OwnerRead (D TreeEq)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {x : Paid} {s t i j b : MachineState} {q : Hash}

theorem ModelRun.unique (a : ModelRun x i) (b' : ModelRun x j) : i = j := by
  obtain ⟨ti,_,path,_⟩ := a
  obtain ⟨tj,_,other,_⟩ := b'
  exact (typedUnique path.1 other.1 ti tj).1

theorem OwnerRead.TreeEq.queryEq {d : ℕ} {p : Uniform2752.Digest.Place}
    (e : TreeEq d s t) (a : OfferAt p s) (b' : OfferAt p t) : query s = query t := by
  have left := e [false] (by decide) (by simp)
  have right := e [true] (by decide) (by simp)
  have eq : words s = words t := by
    funext n
    match n with
    | 0 => exact BitVec.eq_of_toNat_eq (a.tag.trans b'.tag.symm)
    | 1 => exact BitVec.eq_of_toNat_eq (a.pos.trans b'.pos.symm)
    | 2 => exact left.2.1
    | 3 => exact left.2.2.1
    | 4 => exact right.2.1
    | 5 => exact right.2.2.1
    | _+6 => rfl
  rw [query,query,eq]

def OwnerRead.Mixed (x : Paid) (i b : MachineState) (q : Hash) : Prop :=
  ∃ a j n, good q ownerStop (.leaf x.p) b j n ∧
    Live.PairedHit x a b i j ∧ Back x.caller j 1

theorem OwnerRead.Mixed.join {y : Paid} {u v : MachineState}
    (l : OwnerRead.Mixed x i b q) (r : OwnerRead.Mixed y j b q)
    (left : ReturnedOffer x u i) (right : ReturnedOffer y v j) (pos : x.p = y.p) :
    TreeEq (D x) u v := by
  obtain ⟨_,_,_,path,hit,back⟩ := l
  obtain ⟨_,_,_,run,other,ok⟩ := r
  have eq := (exitUnique path.1 run.1 ⟨backPC back,.inr back.2⟩ ⟨backPC ok,.inr ok.2⟩).1
  have a := left.ownerTrees.1.trans hit.ownerTrees.2
  have c := right.ownerTrees.1.trans other.ownerTrees.2
  rw [eq] at a
  unfold OwnerRead.D at c
  rw [← pos] at c
  exact a.trans c.symm

#print axioms ModelRun.unique
#print axioms OwnerRead.TreeEq.queryEq
#print axioms OwnerRead.Mixed.join
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
open _root_.Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

theorem Receipt.Shared.queryOfTree {l r : Receipt} (same : l.Shared r)
    (e : _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.TreeEq (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead.D l.x) l.v r.v) :
    Stores.OwnerOffer.query l.v = Stores.OwnerOffer.query r.v := by
  have a := l.front.offers.1.move l.held.left
  rw [same.place] at a
  exact e.queryEq a (r.front.offers.1.move r.held.left)

#print axioms Receipt.Shared.queryOfTree
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.ReturnChoice.Source
