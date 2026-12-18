import Uniform2754ChainRepairExactLane
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
theorem localAvg (i : Fin n) (f : (Fin n → Rank) → ℚ) :
    avg f = avg (fun v => avg (fun y => f (Function.update v i y))) := by
  let e (p : (Fin n → Rank) × Rank) := (Function.update p.1 i p.2,p.1 i)
  have invol : Function.Involutive e := by
    intro p
    simp [e]
  exact averagePass f e invol

theorem reduced (j : Fin 11) (g : Word4 → ℚ) :
    avg (fun z : Rank => g (quad (4*j.val) z)) = avg (fun d : Rank8 j => g (vec j.val d)) := by
  letI : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  have e (z : Rank) : quad (4*j.val) z = vec j.val ((splitRanks z).1 j) := by
    funext d
    unfold quad digit
    rw [ordinaryAt _ _ j (by omega),vec]
  simp_rw [e]
  rw [avgCongr splitRanks,avgProd]
  simp only [Equiv.apply_symm_apply,avgConst]
  rw [refresh8 j]
  simp only [Function.update_self,avgConst]

def tagAt (s : ℕ) (v : Fin n → Rank) := fun i => quad s (v i)
theorem updateAt (s : ℕ) (v : Fin n → Rank) (i : Fin n) (w : Rank) :
    tagAt s (Function.update v i w) = Function.update (tagAt s v) i (quad s w) := by
  funext j
  by_cases h : j=i <;> simp [tagAt,h]

def precise (s : ℕ) (x : Word4) (A K : Finset (Fin n)) (f : StatePrice) :=
  avg (fun v => ∑ r∈incomingRuns A K,
    shares A r * f (final r).card (skip x (tagAt s v) A r))

def applyOne (j : Fin 11) (x : Word4) (fresh : Bool) (f : StatePrice) : StatePrice :=
  fun k m => ∑ z∈(lane fresh).toFinset,directMass z 1 *
    avg (fun d : Rank8 j => f (k+liveBit z) (stripMask x (vec j.val d) z m))

theorem payOne (j : Fin 11) (x : Word4) (a : i∉A) (v : Fin n → Rank)
    (m : r∈traces A) (z : Run) (f : StatePrice) :
    avg (fun b : Rank => shares (insert i A) (Function.update r i z) *
      f (final (Function.update r i z)).card (skip x
        (tagAt (4*j.val) (Function.update v i b)) (insert i A) (Function.update r i z))) =
      shares A r * (directMass z 1 * avg (fun d : Rank8 j =>
        f ((final r).card+liveBit z) (stripMask x (vec j.val d) z (skip x (tagAt (4*j.val) v) A r)))) := by
  simp only [sharesAdd a,updateAt,skipAdd a,survivorAdd a m z,Return.avgMultiple,mul_assoc]
  rw [reduced j (fun y => f ((final r).card+liveBit z) (stripMask x y z (skip x (tagAt (4*j.val) v) A r)))]
#print axioms payOne
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

