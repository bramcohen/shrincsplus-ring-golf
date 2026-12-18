import Uniform2754TransportBottomDriverPlan
namespace Uniform2754.Compiler
open ShrincsGolf
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original admitted box)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

variable {K A B : Type} [Fintype K] [DecidableEq K] (w : Layout K) (a c : K → Accepted)
    (u : Setup K A) (v : Setup K B) (m : MatchSlots a c)
include m

theorem missing_same (r : K × Coord → Bool) (o : Output K)
    (seen : examined a o) (mid : middle o) :
    w.firstMissing a u r (w.read o) = w.firstMissing c v r (w.read o) := by
  let x := original (w.build a u)
  have E : (w.build a u).excluded = (w.build c v).excluded := fixed a (a':=c) m.loss
  have hx : x ∈ box (w.build a u).excluded := admitted _
  have hy : x ∈ box (w.build c v).excluded := by rw [← E]; exact hx
  have z := w.first_eq a u r x hx (w.read o)
  rw [E,mid_keys w a c u v m x o seen mid,w.first_eq c v r x hy] at z
  exact (Option.map_injective (f:=fun j => (j,x j)) (fun _ _ h => congrArg Prod.fst h)) z.symm

theorem recognized_same (y : View (K × Coord)) (n : ℕ) :
    w.Recognized a u (available y) y n = w.Recognized c v (available y) y n := by
  funext o
  apply propext
  unfold Recognized
  rw [← examined_same a c m o]
  refine and_congr_right fun seen => and_congr_right fun mid => ?_
  rw [missing_same w a c u v m _ _ seen mid,mid_keys w a c u v m _ _ seen mid]

variable {sz : Sizes} (draw : Output K → Label → Extra) (p : Service sz (K × Coord))

theorem resolve_same (y : View (K × Coord)) (q : Query) (fallback : BitVec 256) :
    resolver w a u draw y q fallback = resolver w c v draw y q fallback := by
  unfold resolver
  rw [← recognized_same w a c u v m y (addr q)]
  split
  · rename_i e
    have ok := e.choose_spec
    unfold stored
    rw [supply_same a c m _ _ ok.1 ok.2.1]
  · rfl

theorem install_same :
    install w a u draw p = install w c v draw p := by
  have eq : (fun (es : History sz) q y => resolver w a u draw y q (p.answer es q y)) =
      (fun es q y => resolver w c v draw y q (p.answer es q y)) :=
    funext fun _ => funext fun _ => funext fun _ => resolve_same w a c u v m draw _ _ _
  unfold install
  rw [eq]

#print axioms install_same
end
end Uniform2754.Compiler
