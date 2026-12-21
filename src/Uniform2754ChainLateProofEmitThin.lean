import Uniform2754ChainLateProofMaskSplits
import Uniform2754ChainLateProofTraceThin

/-! The two stages of thinning in emitTo give the uniform average over
actual surviving subsets. All output fields may depend on the count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
open Finset
variable {n : ℕ}

theorem thinRatio (k l i kept : ℕ) :
    thinWeight k l i kept = StopCover.thinWeight k l kept i / (k.choose i : ℚ) := by
  unfold thinWeight StopCover.thinWeight
  by_cases ok : kept ≤ i ∧ i-kept ≤ k-l
  · rw [if_neg (by omega),if_pos ok]
  rw [if_pos (by omega),if_neg ok,zero_div]

theorem thinSplits (C : Finset (Fin n)) (L : List (Fin n)) (m : Fin n → ℕ)
    (distinct : L.Nodup) (sub : L.toFinset ⊆ C) (f : ℕ → List ℕ × List ℕ → ℚ) :
    (∑ S ∈ C.powerset, f S.card (partitionMasks m L (S ∩ L.toFinset))) / (2:ℚ)^C.card =
    ∑ i ∈ range (C.card+1), ((C.card.choose i:ℚ) / 2^C.card) *
      ((splits (L.map m)).map fun q => thinWeight C.card L.length i q.1.length * f i q).sum := by
  rw [StopCover.thinAverage C L.toFinset sub (fun K i => f i (partitionMasks m L K))]
  apply sum_congr rfl
  intro i _
  rw [split_sum m L distinct,mul_sum]
  apply sum_congr rfl
  intro K hK
  rw [kept_length m L distinct (mem_powerset.mp hK),thinRatio,
    List.toFinset_card_of_nodup distinct,mul_assoc]

variable (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (cont : Hist → ℚ)
    (t j b : ℕ) (dead : List ℕ) (live : ℕ → ℕ) (pending : Bool) (count flags bucket : ℕ)
    (test pad : ℕ → ℕ)

def afterThin (i : ℕ) (q : List ℕ × List ℕ) :=
  let m := stepMasks (dateMask t) (test i) (pad i) q.1 (q.2 ++ dead)
  if t%4 = 3 ∨ t = j then
    price m.1 m.2 t (decide (t = j)) * cont ⟨live i,pending,count,flags,[],[],bucket⟩
  else cont (normalize ⟨live i,pending,count,flags,m.1,m.2,bucket⟩)

theorem emit_average (C : Finset (Fin n)) (L : List (Fin n)) (m : Fin n → ℕ)
    (distinct : L.Nodup) (sub : L.toFinset ⊆ C) :
    (∑ S ∈ C.powerset, afterThin price cont t j dead live pending count flags bucket test pad
      S.card (partitionMasks m L (S ∩ L.toFinset))) / (2:ℚ)^C.card =
    ∑ i ∈ range (C.card+1), emitTo price cont t j b C.card L.length (L.map m) dead
      (live i) pending count flags bucket (test i) (pad i) ((C.card.choose i:ℚ)/2^C.card) i :=
  thinSplits C L m distinct sub (afterThin price cont t j dead live pending count flags bucket test pad)

#print axioms emit_average
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.CensusDp
