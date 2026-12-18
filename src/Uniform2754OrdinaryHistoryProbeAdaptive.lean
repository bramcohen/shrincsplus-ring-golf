import Uniform2754OrdinaryHistoryProbeCan
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Observe
variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket)
theorem readFound (x : Bucket n) :
    reads k j r (found k j r x) = collect k j r x := by
  funext p
  apply propext
  simp only [reads,found,collect,probeHit]
  constructor
  · rintro ⟨z,h,i,u⟩
    exact ⟨i,z,h,u⟩
  rintro ⟨i,z,h,u⟩
  exact ⟨z,h,i,u⟩

theorem canFront (m t : ℕ) (s : Site) (e : t+m=46) :
    Can k j r (fun x : Bucket n => frontGate (found k j r x) m t s) := by
  induction m generalizing t s with
  | zero => simpa only [frontGate] using (alwaysCan (n:=n) (k:=k) (j:=j) (r:=r) False)
  | succ m ih =>
    simp only [frontGate]
    apply canAll
    intro b
    exact (canFind (.pair t (step s b)) (show t ≤ 45 by omega)).either (ih _ _ (by omega))

theorem canEarly (t : ℕ) (ht : t<44) :
    Can k j r (fun x : Bucket n => ∀ b,earlyGate k r (found k j r x) t b) := by
  apply canAll
  intro b
  exact (canFind (.turn t) ht).either
    (canFind (.pair (t+1) (step (Sibling (Event.path k r) t) b)) (show t+1 ≤ 45 by omega))

theorem canLate (t : ℕ) (ht : t<44) :
    Can k j r (fun x : Bucket n => lateGate k r (found k j r x) t) :=
  (canFind (.turn t) ht).either (canFront k j r _ _ _ (by omega))

theorem canDeep (hj : j<44) :
    Can k j r (fun x : Bucket n => deepAt j k n x r) := by
  have past := canAll _ (fun t : Fin j => canEarly (n:=n) k j r t.val (by omega))
  have later := canAll _ (fun t : Fin 44 =>
    (alwaysCan (j ≤ t.val)).neg.either (canLate (n:=n) k j r t.val t.isLt))
  have endTest := canAll _ (fun i : Fin 4 =>
    canFind (k:=k) (j:=j) (r:=r) (n:=n) (.last i) trivial)
  apply ((canEarly k j r j hj).neg.both (past.both (later.both endTest))).translate
  intro x
  rw [←admittedDeep,←readFound,readsIff,allGates]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨hj,a,fun t e => b ⟨t,e⟩,fun t l h => (c ⟨t,h⟩).resolve_left (not_not.mpr l),d⟩
  rintro ⟨_,a,b,c,d⟩
  exact ⟨a,fun t => b t t.isLt,fun t => or_iff_not_imp_left.mpr (fun h =>
    c t (not_not.mp h) t.isLt),d⟩

#print axioms canDeep
end Observe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
