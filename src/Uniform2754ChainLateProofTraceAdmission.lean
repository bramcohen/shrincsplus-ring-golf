import Uniform2754ChainLateProofTraceFlags
import Uniform2754ChainLateProofTraceRecent

/-! Profile bounds for the final row of the ordered census. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
variable {s : Finset (Fin n)}

def admits (j count w f4 f8 f12 : ℕ) (p : Profile) :=
  p.recent = count ∧
  min count (w+f4+(if j%4=0 then f8 else 0)) ≤ p.high ∧
  p.high ≤ min count (w+f4+f8) ∧
  p.mid ≤ min (if j%4=0 then f12 else 0) (count-p.high)

theorem terminal_flags (long : 12 ≤ j) (plan : admissibleStops k x y a r)
    (peak : peakSet k x y j r s) :
    let b := j-j%4
    let f := fun l => mark (flagged k x y a l)
    admits j (period r (resetDate j) (j+1)).card (mark (0 < (period r b (j+1)).card))
      (f (b-4)) (f (b-8)) (f (b-12)) (runProfile j r s) := by
  let b := j-j%4
  have u4 := flag_upper plan peak (l:=b-4) (u:=b) (by omega) (by omega)
  have u8 := flag_upper plan peak (l:=b-8) (u:=b-4) (by omega) (by omega)
  have u12 := flag_upper plan peak (l:=b-12) (u:=b-8) (by omega) (by omega)
  have l4 := flag_lower plan peak (l:=b-4) (u:=b) (by omega) (by omega) (by omega) (by omega)
  have l8 : j%4 = 0 → mark (flagged k x y a (b-8)) ≤ (s ∩ period r (b-8) (b-4)).card :=
    fun h => flag_lower plan peak (by omega) (by omega) (by omega) (by omega)
  have eq := profile_recent (j:=j) r s
  have hh : (runProfile j r s).high = min (runProfile j r s).recent
      (mark (0 < (period r b (j+1)).card) + (s ∩ period r (b-4) b).card +
        (s ∩ period r (b-8) (b-4)).card) := rfl
  have hm : (runProfile j r s).mid =
      min ((runProfile j r s).recent - (runProfile j r s).high)
        (if j%4 = 0 then (s ∩ period r (b-12) (b-8)).card else 0) := rfl
  rw [eq] at hh hm
  refine ⟨eq,?_,?_,?_⟩
  · rw [hh]
    apply min_le_min_left
    refine Nat.add_le_add (Nat.add_le_add_left l4 _) ?_
    split
    next h => exact l8 h
    next => exact Nat.zero_le _
  · rw [hh]
    apply min_le_min_left
    exact Nat.add_le_add (Nat.add_le_add_left u4 _) u8
  · rw [hm,min_comm]
    apply min_le_min_right
    split
    · exact u12
    · exact le_rfl

#print axioms terminal_flags
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
