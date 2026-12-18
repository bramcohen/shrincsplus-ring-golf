import Uniform2754ChainPrefixProofSignedUpper
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open Packed
variable {N : ℕ}

theorem branchLe {k : ℕ} {i : Bool} (J : TailTable) (D : ℕ)
    (hn : n ≤ N) (hb : 2≤b.val) (hc : c<4) (L : List Pair)
    (hd : 0 < den u b.val) (hL : k+L.length ≤ n) :
    schedule (L.map (fraction (den u b.val)))
      (quoteEnd (canonical N (bill J D)) b c u k i) 0 0 ≤
    (Packed.branch u b.val n k L (contracted J (library N b c k i) k):ℚ)/
      Packed.scale u b.val n D := by
  let xs := L.map (fraction (den u b.val))
  let F := quoteEnd (canonical N (bill J D)) b c u k i
  let G := fun e l => (contracted J (library N b c k i) k e l : ℚ) /
    denominator b.val (k+e+l) / D
  have safe : Safe xs := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    unfold Packed.fraction
    exact ⟨by dsimp;positivity,by dsimp;positivity⟩
  have agree (e l : ℕ) (ha : e+l ≤ xs.length+0+0) : max (F e l) (G e l) = G e l := by
    simp only [xs,List.length_map] at ha
    exact max_eq_right (invoiceLe J D hb hc e l (by omega))
  refine le_trans (runMono safe (F:=F) (G:=fun e l => max (F e l) (G e l))
    (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..) 0 0) ?_
  rw [sameSchedule xs _ G 0 0 agree]
  exact (Packed.branchEq _ _ _ _ _ _ _ _ hd hL (fun _ _ _ => rfl)).le

#print axioms branchLe
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
