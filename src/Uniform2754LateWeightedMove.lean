import Uniform2754LateWeightedReady
import Uniform2754LateWeightedShape

/-! Attach the rank certificate to a single transition of Prefix.Exact.step. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Rank
variable {v : Node} {m : Marks} {s : State} {t : ℕ} {r : Row} {w : Move}

def succRun (t run k : ℕ) (w : Move) :=
  if t%4 = 3 then 0 else streak run k w.center w.check

def budget (t run k : ℕ) (last : Bool) (w : Move) : ℚ :=
  ratio (t/4) run k last w.check * blockFee t last

theorem budget_nn (t run k : ℕ) (last : Bool) (w : Move) :
    0 ≤ budget t run k last w := by
  unfold budget ratio blockFee
  split <;> positivity

theorem move_paid (cert : Certificate) (ht : t < 44)
    (ready : Ready t v s) (ok : Admissible v m s.center w.center w.check)
    (last : t = r.last → w.check = .old)
    (pair : w.pending → w.check = .skip) :
    let u := target r t s (v.split m) w
    let c := multiplier rankPrice r t s (v.split m) w
    let d := creditAt t v * budget t v.run s.center (t == r.last) w
    if t = r.last then c ≤ d else
      ∃ z, Ready (t+1) z u ∧ z.run = succRun t v.run s.center w ∧
        c * creditAt (t+1) z ≤ d := by
  have e := carry (u:=w.center) cert ht ready.walk ok.toContext w.check (t == r.last)
    (fun h => last (beq_iff_eq.mp h)) ok.stay ok.join
  dsimp only at e ⊢
  have eq : multiplier rankPrice r t s (v.split m) w =
      toll t (t == r.last) (v.take m (t/4) (t%4) s.center w.center (t == r.last) w.check) := rfl
  rw [eq,budget,← mul_assoc]
  split
  next h =>
    simpa only [h,beq_self_eq_true,if_true,mul_one] using e
  next h =>
    rw [beq_eq_false_iff_ne.mpr h] at e ⊢
    let z := nextNode t false (v.take m (t/4) (t%4) s.center w.center false w.check)
    obtain ⟨mem,fit,run⟩ := ok.child ready.walk
    refine ⟨z,⟨mem,?_,fit,?_⟩,run,e⟩
    · change z.marks = if closing r t then {} else (updated t s (v.split m) w).sort
      simp only [z,nextNode,closing,beq_eq_false_iff_ne.mpr h]
      split <;> rfl
    · change w.pending → z.run = 0
      intro hw
      change z.run = _ at run
      rw [run,pair hw]
      simp [streak]

#print axioms move_paid
end Rank
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
