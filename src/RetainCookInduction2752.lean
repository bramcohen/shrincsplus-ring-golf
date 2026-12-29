import RetainCookTerms2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Finset
open Reentry.Partial.Flex.Wide.History2754 (Move)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def policyStep (f : WarmDemand2752.Level) (r : ℕ) : Move :=
  if WarmPath2752.single f r then .draw
  else if WarmPath2752.many f r then .split ((r+f.v-1)/f.v)
  else .stop

inductive Aligned (R : Recipe) (V : ℕ → NOp) (x : WarmRaw2752.Mode) : ℕ → List WarmDemand2752.Level → Prop where
  | nil (empty : R.bands 0 = ∅) (draw : ∀ r, 0 < r → r ≤ 512 → R.quote 0 r = .draw) :
      Aligned R V x 0 []
  | cons {f : WarmDemand2752.Level} {fs : List WarmDemand2752.Level}
      (pos : 0 < f.v)
      (bands : R.bands f.v = ((f::fs).map WarmDemand2752.Level.v).toFinset)
      (distinct : ((f::fs).map WarmDemand2752.Level.v).Nodup)
      (pushes : ∀ g ∈ f::fs, V g.v = WarmRep2752.Inc x g)
      (policy : ∀ r, 0 < r → r ≤ 512 → R.quote f.v r = policyStep f r)
      (tail : Aligned R V x (R.down f.v) fs) :
      Aligned R V x f.v (f::fs)

private theorem reaches (h r : ℕ) (hp : 0 < h) : r ≤ (r+h-1)/h*h := by
  have a := Nat.div_add_mod (r+h-1) h
  have b := Nat.mod_lt (r+h-1) hp
  rw [Nat.mul_comm h] at a
  omega

private theorem zeroRoot (x : WarmRaw2752.Mode) (E : Tickets) (n : ℕ) (fs : List WarmDemand2752.Level) :
    WarmCook2752.cook x E n fs 0 = E := by
  cases n <;> cases fs <;> simp [WarmCook2752.cook]

theorem cook_eq (R : Recipe) (V : ℕ → NOp) (x : WarmRaw2752.Mode) (E : Tickets) (n h : ℕ)
    (fs : List WarmDemand2752.Level) (ok : Aligned R V x h fs) (r : ℕ) (hr : r ≤ 512) :
    cook R V E n h r = WarmCook2752.cook x E n fs r := by
  induction n generalizing h fs r with
  | zero => rfl
  | succ n ih =>
    by_cases z : r = 0
    · subst r
      rw [cook, if_pos rfl, zeroRoot]
    have pos : 0 < r := Nat.pos_of_ne_zero z
    have self := ok
    cases ok with
    | nil empty draw =>
      simp only [cook, if_neg z, draw r pos hr, empty, sum_empty, WarmCook2752.cook]
      rfl
    | @cons f fs hp bands distinct pushes policy tail =>
      rw [cook, if_neg z, policy r pos hr, policyStep, WarmCook2752.cook, if_neg z]
      by_cases a : WarmPath2752.single f r
      · simp only [if_pos a, bands, drawTerms x r _ V _ distinct pushes]
        apply sum_congr rfl
        intro v _
        rw [ih _ _ self (r-v) (by omega)]
      simp only [if_neg a]
      by_cases b : WarmPath2752.many f r
      · simp only [if_pos b, if_pos (reaches f.v r hp), splitTerms, zero_add]
        apply sum_congr rfl
        intro m _
        rw [pushes f (by simp)]
        by_cases hit : r ≤ m*f.v
        · rw [if_pos hit, Nat.sub_eq_zero_of_le hit, zeroRoot]
        · rw [if_neg hit, ih _ _ tail (r-m*f.v) (by omega)]
      simp only [if_neg b]
      <;> rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
