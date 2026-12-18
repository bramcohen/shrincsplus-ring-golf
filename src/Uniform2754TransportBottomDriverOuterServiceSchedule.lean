import Uniform2754TransportBottomDriverOuterServiceHits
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)
variable (i : Fin n) (e : Tape n) (agree : ∀ j : Fin n, j.val < i.val → e j = d j) (es : History sz)
include agree in
theorem before_read (q : Query) (lt : es.length < i.val) :
    (response c ss U e).read es q = (response c ss U d).read es q := by
  have ok : es.length < n := lt.trans i.isLt
  have ne := agree ⟨es.length,ok⟩ lt
  simp only [response,joined,panel,assemble,entry]
  split
  · simp only [sb,readout,portion,dif_pos ok,ne]
  rfl
theorem before_sign (m : Message) :
    (response c ss U e).sign es m = (response c ss U d).sign es m := by
  simp only [response,joined,panel,assemble,entry]
  cases h : c.choice es m with
  | none => rfl
  | some p =>
    simp only [sb]
    split_ifs <;> rfl
include agree in
theorem before_time (j : ℕ) (le : j ≤ i.val) :
    snapshot c ss U e j = snapshot c ss U d j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold snapshot
    rw [Run.next,Run.next]
    have eq := ih (by omega)
    unfold snapshot at eq
    rw [eq]
    apply Run.next_eq
    have len := lt_of_le_of_lt (short c ss U d j) (show j < i.val from le)
    change Run.compatible (response c ss U e).plain (response c ss U d).plain
      (snapshot c ss U d j) _ _
    generalize snapshot c ss U d j = s at *
    rcases s with ⟨pg,h⟩
    cases pg with
    | done => trivial
    | ask q _ => exact fun _ => before_read c ss U d i e agree h q len
    | sign m _ => exact before_sign c ss U d e h m

variable (pick : Query → Option Cell) (proper : ∀ q k, pick q = some k → one q = some k)
def tick (j : Fin n) := (Run.askAt (snapshot c ss U d j.val)).bind pick
theorem picked (j : Fin n) (k : Cell) (h : tick c ss U d pick j = some k) :
    ∃ q cont es, snapshot c ss U d j.val = (.ask q cont,es) ∧ cached q es = none ∧ pick q = some k := by
  unfold tick at h
  generalize snapshot c ss U d j.val = s at *
  rcases s with ⟨pg,es⟩
  cases pg with
  | ask q cont =>
    simp only [Run.askAt] at h
    split at h
    · rename_i hx
      exact ⟨q,cont,es,rfl,hx,h⟩
    contradiction
  | done | sign => contradiction
include proper in
theorem orderedAt (i j : Fin n) (k : Cell) (hi : tick c ss U d pick i = some k)
    (hj : tick c ss U d pick j = some k) : j.val ≤ i.val := by
  obtain ⟨q,r,l,eq,_,p⟩ := picked c ss U d pick i k hi
  obtain ⟨q',r',l',eq',fresh,p'⟩ := picked c ss U d pick j k hj
  have same := one_unique (proper q k p) (proper q' k p')
  subst q'
  by_contra! h
  let x := answers c ss d U
  have z : (x.srv.machine x.pg).run x.x i.val = ((.ask q r,l),((x.srv.machine x.pg).run x.x i.val).2) :=
    Prod.ext eq rfl
  have read := read_once x.srv x.pg x.x q _ j.val h r l _ z
  change cached q (snapshot c ss U d j.val).2 ≠ none at read
  rw [eq'] at read
  exact read fresh
def schedule (proper : ∀ q k, pick q = some k → one q = some k) (n : ℕ) :
    Exchange.Schedule Cell Menu.Answer n where
  key t j := tick c ss U t pick j
  before t v j same := by
    unfold tick
    rw [before_time c ss U v j t same j.val le_rfl]
  distinct t l j k h g :=
    Fin.ext (le_antisymm (orderedAt c ss U t pick proper j l k g h) (orderedAt c ss U t pick proper l j k h g))
#print axioms schedule
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
