import RetainFirstProfile62752
namespace RetainPacked2752.ColdJoin.First
open PriceCache Low
set_option maxHeartbeats 4000000

theorem prepend {α : Type} {f : α → Nat} {k : α} {n : Nat} {xs : List (α × Nat)}
    (h : f k = n) (ok : Valid f xs) : Valid f ((k,n)::xs) := by
  unfold Valid at *
  simp only [List.map_cons, h, ok]

theorem verified (fee : Tariff)
    (low : ∀ p D, D < 5 → fee 0 15 0 6 0 p 0 p D = 0)
    (h05 : fee 0 15 0 6 0 0 0 0 5 = 195324934019888888336933513444378279742403513027322305184167221168652)
    (h06 : fee 0 15 0 6 0 0 0 0 6 = 1201354372283458768545498615635992184910129062999525231562368622148688)
    (h15 : fee 0 15 0 6 0 1 0 1 5 = 4973637244199029057022450965708007713822473092806437408940985460432786662)
    : Valid (rate fee) testCharges := by
  unfold testCharges
  refine prepend ?_ ?_
  · exact low 0 0 (by decide)
  refine prepend ?_ ?_
  · exact low 0 1 (by decide)
  refine prepend ?_ ?_
  · exact low 0 2 (by decide)
  refine prepend ?_ ?_
  · exact low 0 3 (by decide)
  refine prepend ?_ ?_
  · exact low 0 4 (by decide)
  refine prepend ?_ ?_
  · exact h05
  refine prepend ?_ ?_
  · exact h06
  refine prepend ?_ ?_
  · exact low 1 0 (by decide)
  refine prepend ?_ ?_
  · exact low 1 1 (by decide)
  refine prepend ?_ ?_
  · exact low 1 2 (by decide)
  refine prepend ?_ ?_
  · exact low 1 3 (by decide)
  refine prepend ?_ ?_
  · exact low 1 4 (by decide)
  refine prepend ?_ ?_
  · exact h15
  refine prepend ?_ ?_
  · exact low 2 0 (by decide)
  refine prepend ?_ ?_
  · exact low 2 1 (by decide)
  refine prepend ?_ ?_
  · exact low 2 2 (by decide)
  refine prepend ?_ ?_
  · exact low 2 3 (by decide)
  refine prepend ?_ ?_
  · exact low 2 4 (by decide)
  refine prepend ?_ ?_
  · exact low 3 0 (by decide)
  refine prepend ?_ ?_
  · exact low 3 1 (by decide)
  refine prepend ?_ ?_
  · exact low 3 2 (by decide)
  refine prepend ?_ ?_
  · exact low 3 3 (by decide)
  refine prepend ?_ ?_
  · exact low 4 0 (by decide)
  refine prepend ?_ ?_
  · exact low 4 1 (by decide)
  refine prepend ?_ ?_
  · exact low 4 2 (by decide)
  refine prepend ?_ ?_
  · exact low 5 0 (by decide)
  refine prepend ?_ ?_
  · exact low 5 1 (by decide)
  refine prepend ?_ ?_
  · exact low 6 0 (by decide)
  rfl

end RetainPacked2752.ColdJoin.First
