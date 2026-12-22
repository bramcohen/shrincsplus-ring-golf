import Uniform2754OrderedStartRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Start

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Cover

namespace Triple

def left : List Tile := [(0,0),(1,1),(1,2)]
def right : List Tile := [(1,0),(1,1),(0,1)]
def both : List Tile := [(1,0),(1,1),(1,2)]

theorem candidates {k : Fin 3} {n j : ℕ} (hj : j < 26) :
    filtered k n j 0 =
      if Return.floor k j = 0 then {left,right,both}
      else if Return.floor k j = 1 then {both} else ∅ := by
  have eq : choices (span j) n 0 = ({left,right,both} : Finset (List Tile)) := by
    rw [choices,if_pos (by decide : (0 : Fin 9).val < 8),
      show span j = 11 from min_eq_left (by omega)]
    have t : Cover.routes 11 2 3 (-1) 0 = Cover.triples := Cover.tripleList ⟨9,by decide⟩
    change (Cover.routes 11 2 3 (-1) 0).toFinset = _
    rw [t]
    simp [Cover.triples,left,right,both]
  have a : fits left := by simp [fits,left,_root_.Short2755.Primary.RootGame.Alias29.Geometry.size]
  have b : fits right := by simp [fits,right,_root_.Short2755.Primary.RootGame.Alias29.Geometry.size]
  have c : fits both := by simp [fits,both,_root_.Short2755.Primary.RootGame.Alias29.Geometry.size]
  rw [filtered,eq]
  have l : (∀ z ∈ left, Return.floor k j ≤ z.1) ↔ Return.floor k j = 0 := by
    simp [left]; omega
  have r : (∀ z ∈ right, Return.floor k j ≤ z.1) ↔ Return.floor k j = 0 := by
    simp [right]; omega
  have u : (∀ z ∈ both, Return.floor k j ≤ z.1) ↔ Return.floor k j ≤ 1 := by
    simp [both]
  simp only [filter_insert,filter_singleton,a,b,c,l,r,u,true_and]
  split_ifs <;> first | rfl | omega

variable {n j : ℕ}

def branch (k : Fin 3) (hn : 3 ≤ n) (hj : j < 44)
    (g : List Tile) (d : ℕ) (h : g.length = 3) :=
  avg (pinnedCost (k:=k) (by omega : 0 < n) hj g (by omega) d)

/-- The all-depth-one route is the only one available at floor one. -/
def total (k : Fin 3) (hn : 3 ≤ n) (hj : j < 44) :=
  let q := branch k hn hj
  let u := (q both 0 rfl + q both 1 rfl) / 2
  if Return.floor k j = 0 then
    (q left 0 rfl + q left 1 rfl) / 2 + q right 0 rfl + u
  else if Return.floor k j = 1 then u else 0

theorem tripleSum (k : Fin 3) (hn : 3 ≤ n) (hj : j < 26) :
    filteredBill k (by omega : 0 < n) (by omega : j < 44) 0 =
      Load.unitCap k * total k hn (by omega : j < 44) := by
  rw [filteredBill,candidates hj,total]
  apply congrArg (Load.unitCap k * ·)
  have a : left ∉ ({right,both} : Finset (List Tile)) := by decide
  have b : right ∉ ({both} : Finset (List Tile)) := by decide
  have ha : left.length ≤ n := hn
  have hb : right.length ≤ n := hn
  have hc : both.length ≤ n := hn
  split_ifs <;> simp only [sum_insert a,sum_insert b,sum_singleton,sum_empty,
    routeQuote,dif_pos ha,dif_pos hb,dif_pos hc,branch,
    show generation left = 1 by rfl, show generation right = 0 by rfl,
    show generation both = 1 by rfl, sum_range_succ, sum_range_zero,
    show len 1 0 = 1 by rfl, show len 1 1 = 1 by rfl, show len 0 0 = 0 by rfl,
    pow_one,pow_zero,div_one] <;> ring

theorem bound (k : Fin 3) (hn : 3 ≤ n) (hj : j < 26) :
    piece k n j 0 ≤ Load.unitCap k * total k hn (by omega : j < 44) :=
  (filteredBound (by omega : 0 < n) hj (by decide : (0 : Fin 9).val < 8)).trans_eq
    (tripleSum k hn hj)

#print axioms bound
end Triple

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
