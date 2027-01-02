import Uniform2754TransportBottomDriverOuterServiceCover
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

theorem output_le (z : Config) (y : z.Outcome) (h : z.actual U z.fuel y)
    (meet : Run.Meets (Adaptive.machineView d z U y h) (answers c ss d U) n)
    (target : ∀ q, selectedRegion z.layout q →
      atQuery c ss U q = z.layout.target (z.menus U y h) (addr q)) :
    z.outputs d U ≤ 1 - alive c ss U d n := by
  rw [Config.outputs, z.get_eq U y h]
  let w := z.layout
  let a := z.menus U y h
  let u := z.study U y h
  let v := z.cfg U y h
  let dr := physicalDraw w a u U
  let pg := compile z.pg z.adv z.tp v.2
  have e (i : Fin n) : strike w a u dr v.1 pg (gate w) d i → mark c ss U d i := by
    rintro ⟨q,hq,hit⟩
    obtain ⟨hu,hr⟩ := observed w a u _ q hq
    have hp : (answers c ss d U).peek i.val = some q := (Run.peek_eq meet i).symm.trans hu
    change Run.askAt (snapshot c ss U d i.val) = some q at hp
    rw [mark,nextAt,hp,sb,target q hr]
    exact hit
  apply sub_le_sub_left
  unfold alive survival flag
  split
  · rename_i safe
    rw [if_pos (fun i h => mt (e i) (safe i h))]
  split <;> decide
#print axioms output_le

def row (p : Place) := family c ss d p (fun _ => U)
theorem outputs_paid (p : Place) (y : (row c ss U d p).Outcome)
    (h : (row c ss U d p).actual U (row c ss U d p).fuel y) :
    (row c ss U d p).outputs d U ≤ 1 - alive c ss U d n := by
  apply output_le c ss U d _ y h
  · exact serves c (ss p) p U d (panel c ss U d) rfl y h
  intro q hr
  exact found c ss U q p (located (ss p).m p q hr) y h
#print axioms outputs_paid
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
