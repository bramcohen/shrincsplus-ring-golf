import Uniform2754IncompleteD1StoredFee
import Uniform2754IncompleteD1ChosenRebate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q j : ℕ} {k : Fin 3} {x : Ticket} {y : Fin q → Ticket} {tr : Trace q j}
variable {r t fee : ℕ} {d : ℤ} {H : Ticket → Prop} {i : Fin q}
variable {a b : ℕ → Option (Fin q)}

theorem Stored.weaken {P Q : Prop} (h : Stored k x j H r fee P) (sub : P → Q) :
    Stored k x j H r fee Q :=
  ⟨h.1,fun v hv e rel => (h.2 v hv e rel).imp_right sub⟩

theorem storedRelease {P : Prop} (rel : Release k (Event.path k x) r H d)
    (paid : fee = priorFee d ∨ (j < r+8 ∧ fee = 1 ∧ P)) :
    Stored k x j H r fee P := by
  refine ⟨.released rel (paid.imp_right fun h => ⟨h.1,h.2.1⟩),?_⟩
  intro v hv e other
  have eq : e = d :=
    (gap_eq other.small (other.site v hv)).symm.trans (gap_eq rel.small (rel.site v hv))
  rw [eq]
  exact paid.imp_right fun h => h.2.2

theorem carriedSet (keep : ∀ u i, a u = some i → b u = some i) :
    paidSet k x y tr a ⊆ paidSet k x y tr b := by
  intro i hi
  obtain ⟨u,e,h⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,u,keep u i e,h⟩

theorem chosenRelease (rel : Release k (Event.path k x) (t+1) H d)
    (hit : H (y i)) (time : t ≤ j) (lane : i ∈ touched k x y tr t)
    (reb : LateCount.Full.Alive.Prefix.rebate (rowFor k q j) t (pathState k x y tr t) = true)
    (big : 2 ≤ d.natAbs) (pick : b t = some i) :
    Stored k x j H (t+1) 1 (i ∈ paidSet k x y tr b) := by
  have late : j ≤ t+8 := ((rebate_spec _ _ _).mp reb).1
  refine storedRelease rel (.inr ⟨by omega,rfl,mem_filter.mpr ⟨mem_univ _,t,pick,
    time,reb,lane,?_⟩⟩)
  rw [gap_eq rel.small (rel.site (y i) hit)]
  exact big

theorem carryStored {G : Fin q → Ticket → Prop} {cost : Fin q → ℕ}
    (old : ∀ i ∉ busy k x y tr t,
      Stored k x j (G i) (LateCount.Full.Alive.Prefix.observed k x y tr t i) (cost i)
        (i ∈ paidSet k x y tr a))
    (keep : ∀ u i, a u = some i → b u = some i)
    (idle : i ∉ touched k x y tr t) :
    Stored k x j (G i) (LateCount.Full.Alive.Prefix.observed k x y tr (t+1) i) (cost i)
      (i ∈ paidSet k x y tr b) := by
  rw [observed_next,observedAt,if_neg idle]
  exact (old i (fun h => idle (mem_union.mpr (.inl h)))).weaken (fun h => carriedSet keep h)

#print axioms carryStored
#print axioms chosenRelease
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
