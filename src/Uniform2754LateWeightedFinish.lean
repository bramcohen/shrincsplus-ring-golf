import Uniform2754LateWeightedBackward
import Uniform2754LateWeightedGrid
import Uniform2754LateExactWeightedTerminal

/-! Use the four flag terminal estimate to discharge the last date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def Grid.endGrid : Grid := ⟨1,fun _ _ _ _ => 1⟩

def estimate (A : Tariff) (r : Row) (D : ℕ → Grid) : Estimate :=
  fun t => value A r t (D t)

def initialPrice (r : Row) (B : Grid) :=
  root r (fun s => B.V s.center false 0 false)

variable {I : Type} {r : Row} {A : Tariff}
  (S : Finset I) (w : I → ℚ) (a h z : I → ℕ)
  (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
  (ok : A.Good)
  (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ A.C * A.U^(a i) * A.H^(h i) * A.Z^(z i))

include inj ok cap in
theorem grid_finish (s : State) (hs : Valid r (r.last+1) s) (d : ℕ) :
    (∑ i ∈ S, if compatible r s (a i) (h i) (z i) then w i else 0) ≤
      value A r (r.last+1) Grid.endGrid {s with marks := {}} d := by
  refine (terminal_bound S a h z w inj _ _ _ _ ok.c ok.u ok.h ok.z cap r s).trans_eq ?_
  have lt : ¬r.last+1 ≤ r.start := by unfold Row.start Row.block; split <;> omega
  have bit : (s.flags.testBit 3 || s.center != 0) = s.flags.testBit 3 := by
    by_cases e : s.center = 0
    · simp [e]
    · simp [hs.final rfl e]
  rw [bit]
  have older : (if r.last%4 == 0 && s.flags.testBit 0 then 1+A.Z else 1) =
      (if s.flags.testBit 0 then ticket r A.H A.Z 0 else 1) := by
    cases s.flags.testBit 0 <;> simp [ticket]
  rw [older]
  simp only [value,Grid.endGrid,entry,if_neg lt,one_pow,mul_one,tags]
  have eq : ticket r A.H A.Z 1 = if r.last == r.block then A.H else 1+A.H := by
    simp [ticket]
  rw [eq,show ticket r A.H A.Z 2 = A.H by rfl,show ticket r A.H A.Z 3 = A.H by rfl]
  ring

theorem root_initial (r : Row) (A : Tariff) (B : Grid) :
    root r (fun s => value A r 0 B s 0) = A.C * initialPrice r B := by
  unfold initialPrice root
  rw [mul_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp_apply,value,entry,tags,seen,State.busy]
  ring

include inj ok cap in
theorem grid_bound (cert : Rank.Certificate) (lt : r.last < 44)
    (D : ℕ → Grid) (done : D (r.last+1) = Grid.endGrid) (up : Upper r (estimate A r D)) :
    (∑ i ∈ S, w i * root r (future rankPrice r (a i) (h i) (z i) 0)) ≤
      A.C * initialPrice r (D 0) := by
  rw [←root_initial]
  apply root_bill S w a h z cert lt up
  intro s hs d
  unfold estimate
  rw [done]
  exact grid_finish S w a h z inj ok cap s hs d

#print axioms grid_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
