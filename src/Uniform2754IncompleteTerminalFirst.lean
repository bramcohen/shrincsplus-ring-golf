import Uniform2754IncompleteTerminalArrival
import Uniform2754IncompleteTerminalPartition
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {x : Ticket} {v : Role} {bs : List Bool}

def hits (k : Fin 3) (B : ℕ) (r x : Ticket) (j : ℕ) :=
  B ≤ j ∧ j < 44 ∧ (Reentry.event (Event.path k x) (Event.path k r) j).arrival = true

theorem first (lo : 36 ≤ B) (z : contact k B r x v) (eq : bs = readBits r B (46-B))
    (act : ordinary B k r x) :
    ((Event.path k x).site B = (Event.path k r).site B ∧
      v = ⟨0,0,readBits x B (46-B)⟩ ∧ ∀ j, ¬ hits k B r x j) ∨
    ((Event.path k x).site B ≠ (Event.path k r).site B ∧
      ∃ j, hits k B r x j ∧ v = activation B bs j
        (Reentry.event (Event.path k x) (Event.path k r) j) (readBits x (j+1) (45-j)) ∧
        ∀ i, hits k B r x i → i = j) := by
  obtain ⟨m,l,h,ns⟩ := act
  by_cases c : (Event.path k x).site B = (Event.path k r).site B
  · have atB : (face k B r).atSite 0 ((Event.path k x).site (B+0)) 0 := by
      rw [Nat.add_zero,c]
      exact (face k B r).zeroSite
    have cv := exactRole lo z (by omega : B+0 ≤ 45) (Or.inl ⟨rfl,rfl⟩) atB
    refine Or.inl ⟨c,cv,?_⟩
    rintro j ⟨lj,hj,a⟩
    have av := arrive lo lj hj z eq a
    rw [cv] at av
    have time := congrArg Role.lag av
    change 0 = j-B at time
    have e : j = B := by omega
    subst j
    have ce := (sameCenter (Event.path k x) (Event.path k r) B 0).mpr c
    unfold slot at ce
    rw [Nat.add_zero] at ce
    cases u : Reentry.event (Event.path k x) (Event.path k r) B <;>
      rw [u] at ce a <;> simp_all only [Event.central,Event.arrival,Bool.false_eq_true]
  refine Or.inr ⟨c,?_⟩
  have ex : ∃ j, hits k B r x j := by
    by_contra no
    have cen := Bool.eq_false_iff.mpr (mt (sameCenter (Event.path k x) (Event.path k r) B 0).mp c)
    have q := quiet _ _ _ 0 (44-B) cen (fun i _ hi =>
      Bool.eq_false_iff.mpr (fun a => no ⟨B+i,by omega,by omega,a⟩)) (m-B) (by omega) (by omega)
    rw [slot,Nat.add_sub_of_le l] at q
    exact ns q
  obtain ⟨j,hit⟩ := ex
  have av := arrive lo hit.1 hit.2.1 z eq hit.2.2
  refine ⟨j,hit,av,?_⟩
  intro i ai
  have lag := congrArg Role.lag (av.symm.trans (arrive lo ai.1 ai.2.1 z eq ai.2.2))
  change j-B = i-B at lag
  have := hit.1
  have := ai.1
  omega

#print axioms first
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
