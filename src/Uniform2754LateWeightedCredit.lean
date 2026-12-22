import Uniform2754LateWeightedFund
import Uniform2754LateWeightedAdvance

/-! The accumulated 16-bit credit is paid out at each block boundary. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank

def nextNode (t : ℕ) (last : Bool) (w : Node) : Node :=
  if t%4 == 3 || last then {} else w.arrange

def toll (t : ℕ) (last : Bool) (w : Node) : ℚ :=
  if t%4 == 3 || last then
    (rankPrice t last (w.marks.active ++ w.marks.retired) : ℚ) / unit
  else 1

theorem carry (cert : Certificate) {t k u : ℕ} (ht : t < 44)
    {v : Node} (hv : v ∈ layer (t/4) (t%4))
    {m : Marks} (h : Context v m k) (a : Check) (last : Bool)
    (endTest : last → a = .old)
    (stay : a = .old → m.active.length = v.marks.active.length)
    (join : a = .join → m.active.length < u) :
    let w := v.take m (t/4) (t%4) k u last a
    toll t last w * (if last then 1 else creditAt (t+1) (nextNode t last w)) ≤
      creditAt t v * ratio (t/4) v.run k last a * blockFee t last := by
  dsimp only
  unfold toll nextNode blockFee
  by_cases c0 : (t%4 == 3 || last) = true
  · simp only [if_pos c0]
    have close := c0

    have one : (if last then 1 else creditAt (t+1) {}) = 1 := by
      cases last with
      | true => rfl
      | false => simp at close
                 simp [creditAt,show (t+1)%4 = 0 by omega]
    rw [one,mul_one]
    refine pay_close ?_ rfl
    by_cases e : last = true
    · subst last
      rw [endTest rfl]
      exact (cert t ht v hv).1 _ (h.stop (stay (endTest rfl)) _ _ _)
    · have neg : last = false := by simpa using e
      subst last
      have c : t%4 = 3 := by simpa using close
      exact (cert t ht v hv).2 c _ (h.advance _ _ _ a stay join)
  · simp only [if_neg c0]
    have off := c0
    have e : last = false := by simpa using (show ¬last = true from fun l => off (by simp [l]))
    subst last
    have ne : t%4 ≠ 3 := by simpa using off
    simp only [Bool.false_eq_true,if_false,one_mul,mul_one]
    exact le_of_eq (pay_open ne rfl)

end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
