import Uniform2754ChainRepairRoster
import Uniform2754ChainRepairRanks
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
open BlockCut BlockCut.Correction
open _root_.Uniform2754.Transition (charge uncovered started visitsBound)
open _root_.Uniform2754.Block (total)
variable {A : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {v : DrawRanks n}

def quad (s : ℕ) (z : Rank) := fun d : Fin 4 => digit z (s+d.val)
theorem quadSum (g : s=28 ∨ s=32) (z : Rank) : _root_.Uniform2754.Block.total (quad s z)=12 := by
  let j : Fin 11 := ⟨s/4,by omega⟩
  have eq : quad s z = Paths.vec j.val ((Paths.splitRanks z).1 j) := by
    funext d
    unfold quad digit
    rw [Paths.ordinaryAt _ _ j (by dsimp [j];omega),Paths.vec,
      show 4*j.val=s by dsimp [j];omega]
  rw [eq]
  exact Wide.Repair.wordSum _ (by dsimp [j];omega) _

theorem maskExact (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :
    (holes s v A r).toFinset = misses univ
      (exactAt (fun i : ↥A => r i.val) (fun i => quad s (v.2 i.val)) (quad s v.1)) := by
  ext d
  have z : d∈([0,1,2,3]:List (Fin 4)) := by fin_cases d <;> decide
  simp only [holes,List.mem_toFinset,List.mem_filter,z,true_and,decide_eq_true_eq,
    misses,mem_filter,mem_univ,exactAt,paysBid,quad,Subtype.exists,exists_prop]

theorem maskPrice (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run)
    (g : s=28 ∨ s=32) (f : Finset (Fin 4) → ℚ) :
    f (holes s v A r).toFinset ≤ _root_.Uniform2754.Transition.charge (uncovered (fun i : ↥A => r i.val))
      (started (fun i : ↥A => r i.val)) f := by
  rw [maskExact]
  exact visitsBound _ _ _ (fun _ => by rw [quadSum g,quadSum g]) _
#print axioms maskPrice
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

