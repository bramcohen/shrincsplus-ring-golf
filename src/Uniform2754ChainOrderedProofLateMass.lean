import Uniform2754ChainOrderedProofCondition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- The individual marker estimate needs eleven prior bits. Every route
here has that many from the initial date alone. -/
theorem markerMass_ten (a : g ∈ filtered k n j m) (lo : 10 ≤ j) (r : Ticket) :
    probability (markers k r j g) ≤ (1/2048:ℚ)^g.length := by
  let P := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j (g.get i)
  change probability (Reentry.Uniform2754.HighSource.history P) ≤ _
  rw [historyProb]
  have h : ∀ i, probability (P i) ≤ 1/2048 := by
    intro i
    have hi := inTime a _ (List.get_mem g i)
    exact markerFee (j := j) k r (g.get i) (by omega) (by omega)
  simpa using prod_le_prod (s := univ) (f := fun i => probability (P i))
    (g := fun _ => (1/2048:ℚ)) (fun _ _ => probNN _) (fun i _ => h i)

theorem drawBound_ten (lo : 10 ≤ j) (a : g ∈ filtered k n j m) (r : Ticket) :
    drawPrice k n j g r ≤ charge n g * rest k n j g r := by
  rw [drawFactor,charge]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (markerMass_ten a lo r) (Nat.cast_nonneg _)) (restNN ..)

#print axioms drawBound_ten
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
