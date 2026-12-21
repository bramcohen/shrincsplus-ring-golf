import Uniform2754LateWeightedRead
import Uniform2754LateWeightedTransfer
import Uniform2754LateWeightedTests

/-! The computational checks imply the rank certificate for one date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {t : ℕ} {last : Bool} {l : List Target} {c stop close : Tree}

theorem fits_of_test (tab : checkTable (t/4) l) (ok : c.check (testMoment l))
    (hp : stop.check (testPrice c t last)) {v : Node} (e : fitsFast stop t last v) :
    v.fits t last := by
  unfold fitsFast at e
  rw [read_eq tab ok hp] at e
  unfold Node.fits
  exact of_decide_eq_true e

theorem date_of_test (tab : checkTable (t/4) l) (ok : c.check (testMoment l))
    (hs : stop.check (testPrice c t true)) (hc : t%4 = 3 → close.check (testPrice c t false))
    (test : fullTest stop close t) : Date t := by
  intro v hv
  have hv' := full_members test hv
  obtain ⟨endTest,openTest⟩ := (Bool.and_eq_true _ _).mp hv'
  constructor
  · intro w hw
    exact fits_of_test tab ok hs (List.all_eq_true.mp endTest _ hw)
  · intro e w hw
    have off : (t%4 != 3) = false := by simp [e]
    rw [off,Bool.false_or] at openTest
    exact fits_of_test tab ok (hc e) (List.all_eq_true.mp openTest _ hw)

#print axioms date_of_test
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
