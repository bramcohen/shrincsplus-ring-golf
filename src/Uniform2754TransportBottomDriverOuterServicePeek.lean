import Uniform2754TransportBottomDriverOuterServiceCover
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
namespace Run
def askAt {sz : Sizes} (s : Session sz) : Option Query :=
  match s.1 with
  | .ask q _ => if cached q s.2 = none then some q else none
  | _ => none
def peek (u : Run) (i : ℕ) := askAt (u.state i)
theorem peek_eq {n : ℕ} {u v : Run} (h : Meets u v n) (i : Fin n) : u.peek i.val = v.peek i.val := by
  obtain ⟨sz,D,H,a,b,t,x,y,rfl,rfl,ok⟩ := h
  let l : Run := ⟨sz,D,a,t,x⟩
  let r : Run := ⟨sz,H,b,t,y⟩
  have same (j : ℕ) (h : j ≤ n) : l.state j = r.state j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have prev := ih (by omega)
      rw [next,next,←prev]
      exact next_eq _ _ _ _ _ (ok j h prev)
  exact congrArg askAt (same i.val i.isLt.le)
end Run
namespace Services
variable {sz : Sizes} {n : ℕ} {K A : Type}
theorem observed (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (s : Session sz × (K × Coord → Bool)) (q : Query)
    (h : observation w a u (gate w) s = some q) :
    Run.askAt s.1 = some q ∧ selectedRegion w q := by
  rcases s with ⟨⟨pg,es⟩,r⟩
  cases pg with
  | ask l _ =>
    simp only [observation,gate,decide_eq_true_eq] at h
    split at h
    · rename_i ok
      cases Option.some.inj h
      exact ⟨if_pos ok.1,ok.2⟩
    contradiction
  | done | sign => contradiction

variable (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
theorem nextAt (s : Session sz) :
    nextLabel c ss U s = (Run.askAt s).bind (atQuery c ss U) := by
  rcases s with ⟨pg,es⟩
  cases pg with
  | ask => simp only [nextLabel,Run.askAt]; split <;> rfl
  | done | sign => rfl
theorem found (q : Query) (p : Place) (hp : locate q = p)
    (y : (core c (ss p) p).Outcome) (h : (core c (ss p) p).actual U (ss p).fuel y) :
    atQuery c ss U q = (core c (ss p) p).layout.target
      ((core c (ss p) p).menus U y h) (addr q) := by
  subst p
  unfold atQuery
  dsimp only
  split
  · rename_i r
    have e := Option.some.inj (h.1.symm.trans r.choose_spec.1)
    subst y
    rfl
  rename_i r
  exact (r ⟨y,h⟩).elim
#print axioms Run.peek_eq
#print axioms observed
#print axioms found
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
