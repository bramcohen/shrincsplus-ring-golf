import Uniform2754IncompletePrefixSnapshot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem
variable {z y : Bucket q × Ticket} {i : ℕ}

def first (j : Fin 44) (k : Fin 3) (z : Bucket q × Ticket) :=
  First (Event.tapes k z.1) (Event.path k z.2) (Event.digits ∘ z.1) (Event.digits z.2) j.val

theorem sameFirst (eq : snapshot j k z = snapshot j k y) :
    first j k z ↔ first j k y := by
  have target : observe k j z.2 = observe k j y.2 := congrArg Prod.fst eq
  have helpers (a : Fin q) : observe k j (z.1 a) = observe k j (y.1 a) :=
    congrFun (congrArg Prod.snd eq) a
  have sibling (i : ℕ) (hi : i ≤ j.val) :
      Sibling (Event.path k z.2) i = Sibling (Event.path k y.2) i := by
    have a : (Event.path k z.2).site i = (Event.path k y.2).site i :=
      congrArg (fun v : View j => v.site ⟨i,by omega⟩) target
    have b : (Event.path k z.2).dir i = (Event.path k y.2).dir i :=
      congrArg (fun v : View j => v.turn ⟨i,by omega⟩) target
    rw [Sibling,Sibling,a,b]
  have site (i : ℕ) (hi : i ≤ j.val+1) (a : Fin q) :
      (Event.tapes k z.1).pos a i = (Event.tapes k y.1).pos a i :=
    congrArg (fun v : View j => v.site ⟨i,by omega⟩) (helpers a)
  have turn (i : ℕ) (hi : i ≤ j.val) (a : Fin q) :
      (Event.tapes k z.1).dir a i = (Event.tapes k y.1).dir a i :=
    congrArg (fun v : View j => v.turn ⟨i,by omega⟩) (helpers a)
  have dir (i : ℕ) (hi : i ≤ j.val) :
      Direct (Event.tapes k z.1) (Event.path k z.2) (Event.digits ∘ z.1) (Event.digits z.2) i ↔
      Direct (Event.tapes k y.1) (Event.path k y.2) (Event.digits ∘ y.1) (Event.digits y.2) i := by
    have ht : Event.digits z.2 i = Event.digits y.2 i :=
      congrArg (fun v : View j => v.digit ⟨i,by omega⟩) target
    have hh (a : Fin q) : Event.digits (z.1 a) i = Event.digits (y.1 a) i :=
      congrArg (fun v : View j => v.digit ⟨i,by omega⟩) (helpers a)
    simp only [Direct,Visited,GoodSend,sibling i hi,site i (by omega),site (i+1) (by omega),
      turn i hi,Function.comp_apply,ht,hh]
  have imm (i : ℕ) (hi : i ≤ j.val) :
      Immediate (Event.tapes k z.1) (Event.path k z.2) i ↔
      Immediate (Event.tapes k y.1) (Event.path k y.2) i := by
    simp only [Immediate,site (i+1) (by omega),sibling i hi]
  unfold first First
  rw [dir _ le_rfl,imm _ le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun hi => or_congr (dir i hi.le) (imm i hi.le)

#print axioms sameFirst
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
