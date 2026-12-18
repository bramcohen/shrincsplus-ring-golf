import Uniform2754TransportBottomDriverOuterPositionEffective
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
open Uniform2754.Calls.Wire (widen)
theorem outside (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (v : View (K × Coord)) (q : Query) (ans : BitVec 256)
    (out : ¬ selectedRegion w q) : resolver w a u draw v q ans = ans := by
  unfold resolver
  split
  · rename_i h
    obtain ⟨o,seen,mid,miss,eq⟩ := h
    exact (out ⟨o,mid,_,_,w.read o,eq.symm,rfl⟩).elim
  rfl
theorem owning (m : Width) (p : Place) (q : Query)
    (h : selectedRegion (physicalLayout m p) q) : locus (addr q) = widen p := by
  obtain ⟨o,_,hit⟩ := h
  unfold locus
  rw [same_place _ _ _ hit]
  cases o <;> rfl
theorem separate (m k : Width) (p s : Place) (q : Query)
    (h : selectedRegion (physicalLayout m p) q)
    (j : selectedRegion (physicalLayout k s) q) : p = s := by
  have e := congrArg Fin.val ((owning m p q h).symm.trans (owning k s q j))
  exact Fin.ext e
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Output K → Label → Extra) (d : Tape n)
    (es : History sz) (q : Query) (v : View (K × Coord)) (s : Service sz (K × Coord))
theorem local_reply (hj : es.length < n) :
    (install w a u draw (taped s (gate w) d)).answer es q v =
    if selectedRegion w q then resolver w a u draw v q (BitVec.ofFin (d ⟨es.length,hj⟩))
      else s.answer es q v := by
  by_cases h : selectedRegion w q
  · simp only [install,taped,gate,dif_pos hj,if_pos h,decide_eq_true h,ite_true]
  simp only [install,taped,gate,dif_pos hj,if_neg h,decide_eq_false h,Bool.false_eq_true,ite_false]
  exact outside _ _ _ _ _ _ _ h
#print axioms local_reply
#print axioms separate
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
