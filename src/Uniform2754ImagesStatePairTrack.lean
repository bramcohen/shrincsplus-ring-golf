import Uniform2754ImagesStateOutput
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
set_option maxHeartbeats 900000
variable {V W : Type}
theorem pairTracked (r : V → V → Bool) (f : V × V → W) (n m w : ℕ)
    {l u : Machine V} {a : l.State → ℕ} {b : u.State → ℕ}
    {xs ys : List V} {L U : ℕ → ℕ}
    (x : traced l xs n a L) (y : traced u ys n b U) (hl : xs.length ≤ n) (hu : ys.length ≤ n) :
    traced (mapFeed r f n (weave l u)) (((disc r xs ys (xs.length+ys.length)).take m).map f) m
      (pairedCost r f n w l u a b)
      (fun i => let k := scan r xs ys (xs.length+ys.length) 0 i
                w*k + L ((k+1)/2) + U (k/2)) := by
  obtain ⟨p,h,xp⟩ := x
  obtain ⟨q,t,yp⟩ := y
  refine ⟨outputTrack r (weave l u).next f m hl hu (interleaveTrack p q),
    ⟨⟨[],rfl,noReads _ _ _⟩,rfl,by simpa [mapFeed,weave,startCursor] using h,by simpa [mapFeed,weave,startCursor] using t⟩,?_⟩
  rintro ⟨c,j,s,v⟩ i ⟨⟨pairs,_,z⟩,_,g,d⟩ _
  have eq := (backExact r xs ys n i hl hu (pairs,c) z).1
  have le := (progress r (pull xs ys) _ _ _ _ _ (pairs,c) z).2.1
  change c.position + c.fuel = 0+(n+n) at le
  change c.position = _ at eq
  have lq := xp s ((c.position+1)/2) g (by omega)
  have rq := yp v (c.position/2) d (by omega)
  change w*c.position + a s + b v = _
  rw [lq,rq,eq]
#print axioms pairTracked
end Uniform2754.Calls.Stream
