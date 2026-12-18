import Uniform2754ChainRepairMomentTest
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

def hole (S : Set4) (i : Fin 4) : ℚ := if i∈S then 0 else 1
def dryRate (r : Bool) (S : Set4) :=
  if r then (16*hole S 0+24*hole S 1+28*hole S 2+30*hole S 3+64)/32
  else (8*hole S 0+4*hole S 1+2*hole S 2+hole S 3)/16

def wetRate (r : Bool) : ℚ := if r then 30/32 else 1/16

theorem skipped (S : Set4) (g : ℕ → ℚ) (k : ℕ) (M : Set4) (i : Fin 4) :
    basis S g k (M.erase i)=hole S i * basis S g k M := by
  have h : S⊆M.erase i ↔ i∉S ∧ S⊆M := by
    constructor
    · exact fun e => ⟨fun m => (mem_erase.mp (e m)).1 rfl,fun _ m => (mem_erase.mp (e m)).2⟩
    rintro ⟨u,v⟩ j m
    exact mem_erase.mpr ⟨fun t => u (t ▸ m),v m⟩
  unfold hole basis
  simp only [h]
  split_ifs <;> simp_all

theorem basicVisit (r : Bool) (S : Set4) (g : ℕ → ℚ) :
    byVisits r (basis S g)=basis S (march (dryRate r S) (wetRate r) g) := by
  funext k M
  cases r <;> norm_num [byVisits,_root_.Uniform2754.Transition.move,skipped,
      Bool.false_eq_true,if_false,if_true,dryRate,wetRate]
  all_goals simp only [basis,march]; split <;> ring!

theorem along (op : StatePrice → StatePrice) (a b : ℚ) (S : Set4)
    (h : ∀ g,op (basis S g) = basis S (march a b g)) (g : ℕ → ℚ) (k : ℕ) :
    op^[k] (basis S g)=basis S ((march a b)^[k] g) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h]

theorem visitColumn (S : Set4) (k d i : ℕ) :
    ticketPrice none (basis S (live i)) k d =
    ∑ u∈range (k+1),∑ v∈range (d+1),
      select8 (dryRate false S) (wetRate false) k u *
      select8 (dryRate true S) (wetRate true) d v * live i (u+v) := by
  rw [ticketPrice,many,along _ _ _ _ (basicVisit true S),along _ _ _ _ (basicVisit false S)]
  simp only [basis,subset_univ,if_true,marching,mul_sum,zero_add,mul_assoc]
#print axioms visitColumn

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

