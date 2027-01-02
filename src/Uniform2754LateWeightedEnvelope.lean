import BellmanEnvelope2752
import Uniform2754LateWeightedSound

/-! Replay the existing rank tests using credit-derived upper envelopes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Rank

def priceFactor (t : ℕ) : ℕ := base ^ (t % 4 + 1) * 1000

def priceBudget (t : ℕ) (v : Node) : ℕ := unit * v.credit * inflation (t / 4)

def fitsEnvelope (moments : Tree) (t : ℕ) (last : Bool) (v : Node) : Bool :=
  let ceiling := priceBudget t v / priceFactor t
  let price := quickPrice moments t last (v.marks.active ++ v.marks.retired)
  BellmanEnvelope2752.checkChoice 1 (fun _ => ceiling) 0
    (BellmanEnvelope2752.Choice.terminal price)

theorem fits_of_envelope {t : ℕ} {last : Bool} {l : List Target} {moments : Tree}
    (tab : checkTable (t/4) l) (ok : moments.check (testMoment l)) {v : Node}
    (e : fitsEnvelope moments t last v = true) : v.fits t last := by
  have upper := (BellmanEnvelope2752.checkChoice_sound e).2
  have price : quickPrice moments t last (v.marks.active ++ v.marks.retired) ≤
      priceBudget t v / priceFactor t := by
    exact_mod_cast (show
      (quickPrice moments t last (v.marks.active ++ v.marks.retired) : ℚ) ≤
        (↑(priceBudget t v / priceFactor t) : ℚ) by
      simpa only [BellmanEnvelope2752.Choice.terminal, BellmanEnvelope2752.Choice.value,
        BellmanEnvelope2752.termsValue, BellmanEnvelope2752.decode, add_zero, Nat.cast_one, div_one]
        using upper)
  rw [quick_eq tab ok] at price
  have fit := (Nat.mul_le_mul_right (priceFactor t) price).trans
    (Nat.div_mul_le_self (priceBudget t v) (priceFactor t))
  simpa only [Node.fits, priceFactor, priceBudget, Nat.mul_assoc] using fit

theorem date_of_envelope {t : ℕ} {l : List Target} {moments : Tree}
    (tab : checkTable (t/4) l) (ok : moments.check (testMoment l))
    (test : fullTestWith (fitsEnvelope moments t) t = true) : Date t := by
  intro v member
  have testNode := full_members_with test member
  obtain ⟨endTest, openTest⟩ := (Bool.and_eq_true _ _).mp testNode
  constructor
  · intro w hw
    exact fits_of_envelope tab ok (List.all_eq_true.mp endTest _ hw)
  · intro e w hw
    have off : (t%4 != 3) = false := by simp [e]
    rw [off, Bool.false_or] at openTest
    exact fits_of_envelope tab ok (List.all_eq_true.mp openTest _ hw)

#print axioms fits_of_envelope
#print axioms date_of_envelope

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
