import Uniform2754ChainBinsReplay
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem dark (b i : ℕ) (z : H → Fin (radix b)) (V : ℕ → ℚ) :
    row b (fun _ => Run.dark) z i V = 0 := by
  have e : Frame.outcome b (fun _ => Run.dark) z = 0 := by
    unfold Frame.outcome admitted
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro a ha
    have f := (mem_filter.mp ha).2 (0 : Fin 4)
    have d : Dep.maximum (fun _ : H => offerAt b (Run.dark.atom 2)) z ≤ fun _ => 0 := by
      rw [Dep.max_le]
      intro j l
      simp [offerAt,Run.atom,Paths.select,show 4≠l.val by omega]
    exact (Nat.not_lt_zero _) (f.trans_le (d 0))
  have n : ¬retained (fun _ : H => Run.dark) := by
    simp [retained,occupied,Run.atSlot,Event.central]
  simp [row,e,n]

theorem rootZero (u : ℕ) (t : H → Fin 4) (G : Table H) (i : ℕ) :
    profile u 0 (fun _ => .free) t G i = 0 := by
  have q : choices u 0 .free = [.plain .dark] := by
    simp [choices,starts,activeRuns];decide
  rw [profile,pricing]
  simp only [div_eq_zero_iff]
  left
  apply sum_eq_zero
  intro k _
  apply sum_eq_zero
  intro z _
  have e : (fun j : H => ((choices u 0 .free).get (k j)).run) =
      (fun _ : H => Run.dark) := by
    funext j
    have h := List.get_mem (choices u 0 .free) (k j)
    generalize (choices u 0 .free).get (k j) = a at *
    rw [q,List.mem_singleton] at h
    rw [h];rfl
  rw [e,dark,mul_zero]

theorem ratePositiveIndices (u : ℕ) (F : ℕ → Table H) (i : ℕ)
    (f : ℕ → ℚ) (z : f 0 = 0)
    (e : ∀ K : Finset H, F 0 (fun j => kind 0 (Paired.rootGroup K j)) i = f K.card) :
    rate u F i = (∑ k ∈ Ico 1 (Fintype.card H+1), ((Fintype.card H).choose k : ℚ) *
      (((u-1:ℕ):ℚ)^(Fintype.card H-k)*f k)) / (u:ℚ)^Fintype.card H := by
  rw [rate,binomial u _ _ f e]
  congr 1
  symm
  refine sum_subset (fun k h => mem_range.mpr (mem_Ico.mp h).2) ?_
  intro k h n
  have t := mem_range.mp h
  have a : k=0 := by
    by_contra ne
    exact n (mem_Ico.mpr ⟨by omega,t⟩)
  simp [a,z]

def shifted (d : ℚ) (q k i : ℕ) :=
  d*39*135*255^15*16773*4002*745*q*16*25 /
  (29*(_root_.Alias29.Integer.zm:ℚ)*16*78*k*2^80) / 2^i

theorem constantEq (d : ℚ) (q k i : ℕ) :
    d * ratio q k * Lanes.factor i * unitScale = shifted d q k i := by
  unfold ratio Lanes.factor unitScale Moment.width shifted
  ring

def native (m d : ℚ) (q k i : ℕ) :=
  let a := shifted d q k i
  if i = 0 ∨ k = 0 then m else if 2*a ≤ m then a else m-m*m/(4*a)

theorem nativeEq (f : Bool → ℚ) (q k i : ℕ) (hm : 0 ≤ f false) :
    endCost f q k unitScale i / unitScale = native (f false) (f true) q k i := by
  unfold endCost native
  dsimp only
  split
  · exact mul_div_cancel_right₀ _ scalePos.ne'
  rw [quoteClosed hm scalePos,constantEq]

#print axioms rootZero
#print axioms ratePositiveIndices
#print axioms nativeEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
