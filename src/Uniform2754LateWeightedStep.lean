import Uniform2754LateWeightedQuote
import Uniform2754LateWeightedThinning

/-! Sum the rank-paid estimates over the survivor sets and pending modes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


open Rank
variable {v : Rank.Node} {s u : State} {t : ℕ} {r : Row}
  {f : State → ℚ} {F : State → ℕ → ℚ}

def Reach (r : Row) (t : ℕ) (s : State) (w : Move) :=
  ∃ i ≤ s.center, (t = r.last → i = s.center) ∧
    ∃ mode ∈ modes s, w ∈ moves r t s i 1 mode

theorem step_upper (cert : Certificate) (ht : t < 44)
    (eq : u.reset r t = s) (ready : Ready t v s)
    (pos : ∀ w, Reach r t s w → 0 ≤ F (bare r t s w) (succRun t v.run s.center w))
    (ih : ∀ m w, Reach r t s w → Covers r (t+1) f F (target r t s m w)) :
    step rankPrice r t f u ≤ creditAt t v * mix s.center (quote r t s v.run F) := by
  have size := ready.count.1
  rw [ready.marks] at size
  rw [←mix_mul]
  apply step_mix eq size
  intro m hm a ha
  have ctx := ready.context hm
  unfold afterThin quote modes
  dsimp only
  split
  · simp
  next he =>
    have stop : t = r.last → a+m.active.length = s.center := by
      intro e
      simpa [e] using he
    have reach : a+m.active.length ≤ s.center := by
      have := split_size hm
      omega
    rw [mul_list_sum,List.map_map]
    apply List.sum_le_sum
    intro mode hmode
    simp only [Function.comp_apply,mul_list_sum,List.map_map]
    apply List.sum_le_sum
    intro w hw
    have hw' : Reach r t s w := ⟨_,reach,stop,mode,hmode,hw⟩
    have shape := shape_moves hw stop
    rw [←ready.marks] at ha
    have h := quoted_bound cert ht ready (shape.valid ctx ha) shape.last shape.pair
      (pos w hw') (ih _ w hw')
    unfold Rank.Node.split at h
    rw [ready.marks] at h
    exact h

#print axioms step_upper
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
