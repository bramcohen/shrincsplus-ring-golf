import Uniform2754OrderedStartRoutes
import Uniform2754CompleteRouted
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

namespace Carrier

open Reentry.Paired Auxiliary
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29.Geometry

variable {p : Fin 44} {s d n : ℕ} {k : Fin 3} {x : Ticket}

/-- On survival, restore the original near ticket before evaluating the suffix. -/
def restored (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) (x : Ticket)
    (w : Bucket n × Ticket) :=
  let d := stopIndex p.val s w.2
  let y := force p.val d (len s d) x
  d = s → Reentry.Uniform2754.HighSource.suffix k n y p.val
    (Function.update w.1 i
      (recoverPair p.val (p.val+1+s) y ((firstFrame k y p.val).turnBit false) (w.1 i,w.2)).1)

theorem restore (i : Fin n) (hi : p.val+1+s < 44) (hd : d ≤ s)
    (a : Bucket n) (z : Ticket) :
    let y := force p.val d (len s d) x
    Reentry.Uniform2754.HighSource.suffix k n y p.val a →
      restored i p s k x (Auxiliary.place i p s d k y a (force p.val d (len s d) z)) := by
  intro y ok
  have high : p.val+1+s < 46 := by omega
  unfold restored
  rw [placedStop i hd high]
  try dsimp only
  intro e
  subst d
  rw [survivor i high k y a (force p.val s (len s s) z)]
  have eq : Function.update (Auxiliary.place i p s s k y a (force p.val s (len s s) z)).1 i (a i) = a := by
    funext r
    by_cases e : r = i
    · subst r
      exact Function.update_self ..
    simp only [Auxiliary.place,lt_self_iff_false,if_false,insertPair,Function.update_of_ne e]
  rw [eq]
  exact ok

def jointScore (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) : Score n :=
  fun x _ z => Masks.ind (Auxiliary.test i p s k x z ∧
    Auxiliary.seam i p s k x z ∧ restored i p s k x z)

theorem jointCost {g : List Tile} {m : Fin 9}
    (hi : p.val ≤ 27) (small : m.val < 8)
    (mem : g ∈ filtered k n p.val m) (h : g.length ≤ n) (hn : 0 < n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g))) :
    avg (drawPrice k n p.val g) ≤
      avg (Auxiliary.fee k p h hn (jointScore (Fin.castLEEmb h near) p (generation g) k)) := by
  have gen := (nearSlot mem small).2.1
  have last : p.val+1+generation g < 44 := by omega
  apply Auxiliary.transfer hi small mem h hn near key
  intro d hd x R _ y a ha
  have mark := Auxiliary.nearStart (Reentry.Uniform2754.HighSource.LateCount.Full.representative k hn p.isLt x R) h near key a ha
  rw [←avgConst (A:=Ticket) (Masks.ind _)]
  apply avgMono
  intro z
  exact indicMono fun ok => ⟨placedTest _ last hd a z mark ok,
    placedSeam _ last (by omega) hd a z mark ok,restore _ last hd a z ok⟩

def nearLabel {k : Fin 3} {n : ℕ} (a : Active k n) (m : Fin 9) : Fin n :=
  ⟨m.val+2, by have := a.1; omega⟩

def quote {k : Fin 3} {n : ℕ} (a : Active k n) (p : Fin 44) (m : Fin 9) (g : List Tile) :=
  if h : g.length ≤ n then
    avg (Auxiliary.fee k p h (by have := a.1; omega)
      (jointScore (nearLabel a m) p (generation g) k))
  else 0

def total {k : Fin 3} {n : ℕ} (a : Active k n) (p : Fin 44) (m : Fin 9) :=
  Load.unitCap k * ∑ g ∈ filtered k n p.val m, quote a p m g

theorem draw {k : Fin 3} {n : ℕ} {p : Fin 44} {m : Fin 9} {g : List Tile}
    (a : Active k n) (hj : p.val < 26) (small : m.val < 8)
    (mem : g ∈ filtered k n p.val m) :
    avg (drawPrice k n p.val g) ≤ quote a p m g := by
  obtain ⟨len,lim,last⟩ := nearSlot mem small
  have lo := a.1
  have fit : g.length ≤ n := by omega
  let i : Fin g.length := ⟨m.val+2,by omega⟩
  have ne : g ≠ [] := by intro eq; rw [eq,List.length_nil] at len; omega
  have key : g.get i = (generation g, _root_.Short2755.Primary.RootGame.Alias29.Geometry.size (generation g)) := by
    rw [List.getLast?_eq_some_getLast ne] at last
    have eq : i = ⟨g.length-1, by omega⟩ := Fin.ext (by dsimp [i];omega)
    rw [eq,List.get_eq_getElem]
    exact (List.getLast_eq_getElem ne).symm.trans (Option.some.inj last)
  rw [quote,dif_pos fit]
  exact jointCost (by omega) small mem fit (by omega) i key

theorem bound {k : Fin 3} {n : ℕ} {p : Fin 44} {m : Fin 9}
    (a : Active k n) (hj : p.val < 26) (small : m.val < 8) :
    piece k n p.val m ≤ total a p m := by
  refine (filteredPrice p.isLt m (.inl small)).trans ?_
  unfold total
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  conv_lhs => unfold avg; rw [sum_comm,sum_div]
  exact sum_le_sum fun g hg => draw a hj small hg

theorem triple {k : Fin 3} {n : ℕ} {p : Fin 44} (a : Active k n) (hj : p.val < 26)
    (h : Return.floor k p.val ≤ 1 → paid k n p.val 0 (total a p 0)) :
    paid k n p.val 0 (piece k n p.val 0) := by
  by_cases early : 1 < Return.floor k p.val
  · have z := noTriple (n:=n) (by have := a.1; omega) p.isLt early
    unfold paid
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (by unfold commonPrice Load.common; positivity) z) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (bound a hj (by decide : (0:Fin 9).val < 8))
    (by unfold commonPrice Load.common; positivity)) (h (by omega))

#print axioms bound
#print axioms triple
end Carrier

end Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
