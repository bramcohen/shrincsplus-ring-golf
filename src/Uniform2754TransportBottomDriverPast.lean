import Uniform2754TransportBottomDriverStrike
import Uniform2754TransportBottomDriverExchange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Uniform2754Menu
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
theorem past (e : Tape n) (j : ℕ) (same : ∀ i : Fin n, i.val < j → e i = d i) (h : j ≤ n) :
  walk w a u draw s pg g e j = walk w a u draw s pg g d j := by
 induction j with
 | zero => simp only [walk,PublicRun.run,Service.machine]
 | succ j ih =>
   let x := original (w.build a u)
   let b := install w a u draw (taped s g e)
   let c := install w a u draw (taped s g d)
   have he : (b.machine pg).run x j = (c.machine pg).run x j := ih (fun i hi => same i (by omega)) (by omega)
   change (b.machine pg).run x (j+1) = (c.machine pg).run x (j+1)
   rw [PublicRun.run,PublicRun.run,he]
   have bound : ((c.machine pg).run x j).1.2.length ≤ j := (current c pg x j).1
   generalize (c.machine pg).run x j = state at bound ⊢
   rcases state with ⟨⟨r,es⟩,v⟩
   change es.length ≤ j at bound
   have merge : (b.machine pg).merge ((r,es),v) = (c.machine pg).merge ((r,es),v) := by
    funext l
    cases r <;> simp [PublicRun.merge,Service.machine,Service.offer,b,c,install,taped]
   unfold PublicRun.step
   rw [merge]
   have hj : es.length < n := by omega
   have val := same ⟨es.length,hj⟩ (by simp;omega)
   cases r <;> simp only [Service.machine,Service.next,b,c,install,taped,dif_pos hj,val]
open Uniform2754.Menu.Transport (Cell)
def one (q : Query) : Option Cell :=
 if h : addr q < 2^512 then some ⟨addr q,h⟩ else none
theorem one_unique {q r : Query} {k : Cell} (hq : one q = some k) (hr : one r = some k) :
  q = r := by
 rcases q with ⟨b,q⟩
 rcases r with ⟨c,r⟩
 unfold one at hq hr
 split at hq <;> [skip; contradiction]
 rename_i x
 split at hr <;> [skip; contradiction]
 rename_i y
 have hb : b = 0 := by by_contra h; simp [addr,h] at x
 have hc : c = 0 := by by_contra h; simp [addr,h] at y
 subst b c
 have eq := congrArg Fin.val (Option.some.inj (hq.trans hr.symm))
 simp only [addr,if_true] at eq
 exact congrArg (fun z => (⟨0,z⟩ : Query)) (BitVec.eq_of_toNat_eq eq)
theorem read_once {D : Type} (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
  (q : Query) (i j : ℕ) (lt : i < j) (k es r)
  (eq : (p.machine t).run x i = ((.ask q k,es),r)) :
  cached q ((p.machine t).run x j).1.2 ≠ none := by
 induction j with
 | zero => omega
 | succ j ih =>
   rw [PublicRun.run]
   by_cases h : i = j
   · subst j
     rw [eq]
     simp [PublicRun.step,Service.machine,Service.next,cached]
   have prev := ih (by omega)
   generalize (p.machine t).run x j = state at prev ⊢
   rcases state with ⟨⟨b,us⟩,z⟩
   change cached q us ≠ none at prev
   cases b <;> simp [PublicRun.step,Service.machine,Service.next,cached,prev]
   split <;> simp [prev]
#print axioms past
#print axioms read_once
end
end Uniform2754.Compiler.Tape
