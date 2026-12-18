import Uniform2754TransportBottomDriverLiveHead
import Uniform2754TransportBottomDriverLivePath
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
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (Dig DigTab Starts frame opening)
open _root_.Alias29.TableRun
variable (c : Channel sz (K × Coord)) (δ : Dig) (r : Starts) (T : DigTab)
open Short2755.Primary.RootGame.Alias29.External.Projection (State)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal


open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Stopped
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Channel.Live

variable (game : Game _root_.Alias29.Digest.Answer) (C : List _root_.Alias29.Digest.Answer)
    (L : ℕ) (es : History sz) (rel : K × Coord → Bool) (init : State) (past : Prop)
abbrev States (sz : Sizes) (K : Type) := List (RunState sz (K × Coord))

def atFee (s : Snapshot sz K) := ENNReal.ofReal (feeAt w a u s:ℝ)
def atMark (z : Answer) (s : Snapshot sz K) :=
  ∃ q, s.bind (observation w a u (gate w)) = some q ∧ protectedHit w a q z
def finalPay (y : State) (l : States sz K) :=
  (∑ i : Fin n, atFee w a u l[i.val]?) +
  (if (past ∨ ∃ i, atMark w a u (d i) l[i.val]?) ∨ seenMain game.covered C y then 1 else 0)

theorem final_front (z : Answer) (t : Raw sz Bool) (y : State) (l : States sz K) :
    front t es rel (finalPay w a u (put z d) game C past) y l =
      atFee w a u (some ((t,es),rel)) + finalPay w a u d game C
        (past ∨ atMark w a u z (some ((t,es),rel))) y l := by
  unfold front finalPay
  rw [Fin.sum_univ_succ]
  simp only [put,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Fin.cons_zero,Fin.cons_succ,add_assoc]
  congr 1
  congr 1
  have aux {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
      @ite ℝ≥0∞ p a 1 0 = @ite ℝ≥0∞ q b 1 0 := by
    have he := propext h
    subst q
    rw [Subsingleton.elim a b]
  apply aux
  simp only [Fin.exists_fin_succ,put,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,
    List.getElem?_cons_zero,List.getElem?_cons_succ,or_assoc]
#print axioms final_front
end
end Uniform2754.Compiler.Tape
