import Uniform2754HighSourceEncodedArchive
import Uniform2754HighSourceRollingRim
import Uniform2754HighSourceOrbitNoReverse
import Alias29PinNested
import Uniform2754HighSourceOrbitProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000
section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ)

theorem outerReturn (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    (d : ℕ) (endAt : i+1+d ≤ 44)
    (altHit : alt (size d) (2*size d)
      (relative (firstFrame k y i) d ((Event.path k x).site (i+1+d)))) :
    (a=.C ∧ d=s.b) ∨ ((9≤d ∧ (a=.A ∨ 10≤d)) ∧
      ∃ v : Visit (base s k y i),v.age=d ∧ v.met x) := by
  have u := descriptor s k y i a x h
  have g : generation s a ≤ 8 := by cases a <;> cases s <;> decide
  obtain ⟨z,l,b,r⟩ := altHit
  have m : (Partial.frame (Event.path k y) i).atSite d
      ((Event.path k x).site (i+1+d)) (1024+z) := r.symm
  have p := Partial.coexist (a:=Event.path k x) (i:=i+1) u.2.2 m
  rcases laterMarker g u.1 u.2.1 l b p with ⟨e,w,_⟩|⟨e,_⟩
  · obtain rfl := atRight s a w
    exact Or.inl ⟨rfl,e.symm⟩
  have q := tightRole s (firstFrame k y i) k (i+1) (d:=d)
    (r:=((Event.path k x).site (i+1+d))) (by omega) endAt (fun _ => Or.inr ⟨z,l,b,r⟩)
  exact Or.inr ⟨earliest _ q a x ⟨h,rfl⟩,⟨d,_,q⟩,rfl,rfl⟩

theorem nestedReturn (x : Ticket) (a : Seat) (h : prep (base s k y i) a x)
    {r j : ℕ} {v : ℤ} (endAt : i+1+(r+1+j) ≤ 44)
    (later : Partial.markAt (Event.path k x) (Event.path k y) (i+1+r) j v)
    (outer : v < size j) :
    (a=.C ∧ r+1+j=s.b) ∨ ((9≤r+1+j ∧ (a=.A ∨ 10≤r+1+j)) ∧
      ∃ w : Visit (base s k y i),w.age=r+1+j ∧ w.met x) := by
  obtain ⟨z,l,b,q⟩ := Partial.nestedCone later outer
  exact outerReturn s k y i x a h _ endAt ⟨z,l,b,q.symm⟩
#print axioms nestedReturn
end

open Finset Contacts Batch Rolling
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44)
    {J : Type} [Fintype J] (R : ∀ y,J → Part k i y n)

theorem rowsSelected {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,totalCover k i hn hi y (fixedCut k i hi y) (R y)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,score (R y j).u (R y j).p (R y j).grid) := by
  apply le_trans (physicalThree k i hn hi hh lo)
  exact mul_le_mul_of_nonneg_left
    (avgMono fun y => groupScore k i hn hi y _ (R y) early (cover y)) (Load.capPos k)

structure Replay {y : Ticket} (P : Part k i y n) where
  ledger : Rolling.Ledger
  choice : ledger=sparseTuned ∨ ledger=tuned
  ok : P.u.grant.ok
  moves : List Rolling.Step
  degree : ℕ
  small : degree≤78
  col : ℕ
  grid : P.grid=Joint.packed (Rolling.project (Rolling.run moves (prices ledger)) degree col)

def archiveScore {y : Ticket} (P : Part k i y n) (M : Replay k i P) :=
  score P.u P.p (Joint.packed (Rolling.project (Rolling.run M.moves (Rolling.seed (Rolling.limit Rolling.archive))) M.degree M.col))

theorem selectedArchive {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (cover : ∀ y,totalCover k i hn hi y (fixedCut k i hi y) (R y))
    (M : ∀ y j,Replay k i (R y j)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,archiveScore k i (R y j) (M y j)) := by
  refine (rowsSelected k i hn hi R hh lo early cover).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro y
  apply sum_le_sum
  intro j _
  rw [(M y j).grid]
  exact Rolling.noLoss (M y j).choice (R y j).u (M y j).ok (R y j).p (R y j).nn
    (M y j).moves (M y j).small (M y j).col

theorem invoicedArchive {h : ℕ} (hh : h≤11) (lo : 2≤h) (early : i<8)
    (P : ∀ y,Producer k i hn hi y (R y))
    (M : ∀ y j,Replay k i (R y j)) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ j,archiveScore k i (R y j) (M y j)) :=
  selectedArchive k i hn hi R hh lo early
    (fun y => producerCover k i hn hi y (R y) (P y)) M
#print axioms invoicedArchive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
