import Uniform2754ImagesStateCost
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
set_option maxHeartbeats 900000
variable {V W : Type}
theorem paired (r : V → V → Bool) (f : V × V → W) (n m w : ℕ)
    {l u : Machine V} {a : l.State → ℕ} {b : u.State → ℕ}
    {xs ys : List V} {L U : ℕ → ℕ}
    (x : priced l xs a L) (y : priced u ys b U) (hl : xs.length = n) (hu : ys.length = n) :
    priced (mapFeed r f n (weave l u)) (((disc r xs ys (n+n)).take m).map f)
      (pairedCost r f n w l u a b)
      (fun i => let k := scan r xs ys (n+n) 0 i
                w*k + L ((k+1)/2) + U (k/2)) := by
  obtain ⟨p,h,xp⟩ := x
  obtain ⟨q,t,yp⟩ := y
  let pairs := (disc r xs ys (n+n)).take m
  have e : supplies r (pull xs ys) (startCursor n) pairs := by
    intro i hi
    unfold pairs at hi ⊢
    rw [List.length_take] at hi
    rw [List.take_take,min_eq_left (le_trans hi (min_le_left ..))]
    exact pairsAvailable r xs ys n hl hu i (le_trans hi (min_le_right ..))
  refine ⟨produce r (weave l u).next f (both p q) (startCursor n) pairs e,
    ⟨noReads _ _ _,rfl,by simpa [mapFeed,weave,startCursor] using h,by simpa [mapFeed,weave,startCursor] using t⟩,?_⟩
  rintro ⟨c,j,s,v⟩ i ⟨z,_,g,d⟩ _
  obtain ⟨eq,le⟩ := positionAt r xs ys n i hl hu (pairs.take i,c) z
  change c.position ≤ n+n at le
  change c.position = _ at eq
  have lq := xp s ((c.position+1)/2) g (by omega)
  have rq := yp v (c.position/2) d (by omega)
  change w*c.position + a s + b v = _
  rw [lq,rq,eq]
#print axioms paired
end Uniform2754.Calls.Stream
