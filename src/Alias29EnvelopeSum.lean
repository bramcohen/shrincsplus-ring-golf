import Alias29EnvelopeEntry
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000
def outer (s k q : ℕ) := if s=4 then 1 else q-k+1
def inner (s k q c : ℕ) := if s≥2 then 1 else q-k-c+1
theorem entryZero (u b q r a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (h : ¬(z.k+a+c ≤ q ∧ Integer.blocked (starts u b) a c=false)) :
    normalizedEntry u b q z tag F r a c = 0 := by
  simp only [Integer.blocked,decide_eq_false_iff_not] at h
  simp only [normalizedEntry,h,if_false]
theorem truncSum (u b q r : ℕ) (z : Count) (tag : ℕ → ℕ → Bool) (F : Next)
    (hq : q ≤ 28) (E : ℕ → ℕ → Prop) [DecidableRel E] :
    (∑ c ∈ range 29, ∑ a ∈ range 29, if E a c then normalizedEntry u b q z tag F r a c else 0) =
    ∑ c ∈ range (outer (starts u b) z.k q),
      ∑ a ∈ range (inner (starts u b) z.k q c), if E a c then normalizedEntry u b q z tag F r a c else 0 := by
  symm
  trans ∑ c ∈ range (outer (starts u b) z.k q), ∑ a ∈ range 29,
    if E a c then normalizedEntry u b q z tag F r a c else 0
  · refine sum_congr rfl fun c hc => sum_subset (range_mono ?_) ?_
    · unfold inner;split <;> omega
    intro a _ na
    split
    · apply entryZero
      simp only [mem_range,inner,Integer.blocked,decide_eq_false_iff_not] at *
      split_ifs at na <;> omega
    rfl
  apply sum_subset (range_mono (by unfold outer;split <;> omega))
  intro c _ nc
  apply sum_eq_zero
  intro a _
  split
  · apply entryZero
    simp only [mem_range,outer,Integer.blocked,decide_eq_false_iff_not] at *
    split_ifs at nc <;> omega
  rfl
theorem envelopeSum (u q b : ℕ) (s : Count) (hb : b < 11) :
    envelope u q b s =
    ∑ c ∈ range (outer (starts u b) s.k q),
      ∑ a ∈ range (inner (starts u b) s.k q c),
        2^reservePower s * dyad (broadEntry u q b s.k a c) := by
  rw [envelope,show 11-b=10-b+1 by omega,Integer.uniform]
  rw [show 10-(10-b)=b by omega]
  unfold Integer.broad
  dsimp only
  simp only [dyadSum,mul_sum]
  rfl
theorem underBroad {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ}
    (o : Overlay b g) (hu : Width u) (hb : b < 11) (hq : Fintype.card H ≤ 28) (r : ℕ) :
    blockSum u b (Fintype.card H) o.count (fun _ _ => false)
      (price u (Fintype.card H) (b+1)) r ≤ envelope u (Fintype.card H) b o.count := by
  have e := truncSum u b _ r o.count (fun _ _ => false) (price u (Fintype.card H) (b+1)) hq (fun _ _ => True)
  simp only [if_true] at e
  rw [matrixEq o hu hb hq,e,envelopeSum _ _ _ _ hb]
  refine sum_le_sum fun c hc => sum_le_sum fun a ha =>
    broadBound o hu hb hq _ _ _ _ ?_ ?_ (fun _ => rfl)
  · simp only [mem_range,inner] at ha;split_ifs at ha <;> omega
  · simp only [mem_range,outer] at hc;split_ifs at hc <;> omega
#print axioms underBroad
end
end Short2755.Primary.RootGame.Alias29.Reentry
