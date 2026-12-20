import Uniform2754IncompleteWaveSnapshot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {B d m : ℕ} {r s x y : Ticket}

theorem snapshotStep (k : Fin 3) (B d : ℕ) (r x : Ticket) :
    (snapshotRole k B (d+1) r x).offset =
      (2 * (snapshotRole k B d r x).offset + (Event.turn x (B+d)).toNat) % 2049 := by
  have f := (Event.path k x).follows (B+d)
  change (Event.path k x).site (B+d+1) =
    step ((Event.path k x).site (B+d)) (Event.turn x (B+d)) at f
  simp only [snapshotRole,←Nat.add_assoc B d 1,f,step,Int.natCast_emod,
    Int.natCast_add,Int.natCast_mul,Geometry.orient,Bool.false_eq_true,
    if_false,size_succ,Int.mul_assoc]
  omega

theorem snapshotBack (turn : Event.turn x (B+d) = Event.turn y (B+d))
    (atEnd : (snapshotRole k B (d+1) r x).offset = (snapshotRole k B (d+1) s y).offset) :
    (snapshotRole k B d r x).offset = (snapshotRole k B d s y).offset := by
  rw [snapshotStep,snapshotStep,turn] at atEnd
  have e : Geometry.same (2 * (snapshotRole k B d r x).offset)
      (2 * (snapshotRole k B d s y).offset) := by unfold Geometry.same; omega
  have p := same_of_double e
  simpa only [Geometry.same,snapshotRole,Int.emod_emod] using p

theorem snapshotRewind (prefixEq : readBits x (B+d) m = readBits y (B+d) m)
    (atEnd : (snapshotRole k B (d+m) r x).offset = (snapshotRole k B (d+m) s y).offset) :
    (snapshotRole k B d r x).offset = (snapshotRole k B d s y).offset := by
  induction m generalizing d with
  | zero => exact atEnd
  | succ m ih =>
    rw [readBits,readBits,List.cons.injEq] at prefixEq
    apply snapshotBack prefixEq.1
    apply ih
    · rw [←Nat.add_assoc]
      exact prefixEq.2
    rw [show d+1+m=d+(m+1) by omega]
    exact atEnd

#print axioms snapshotRewind
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
