import Uniform2754TransportBottomDriverConserve
import Uniform2754TransportBottomDriverFair
namespace Uniform2754.Compiler.Tape
noncomputable section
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) (n : ℕ)

theorem unused (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (k : Cell) (ne : ¬vacant z.layout (z.menus T out h) (z.study T out h) k)
    (d : Tape n) (i : Fin n) : (z.route T n).key d i ≠ some k := by
  rw [z.route_eq T out n h]
  intro eq
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let state := walk w a u (physicalDraw w a u T) c.1 t (gate w) d i.val
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := source w a u (gate w) (vacant w a u) state k eq
  exact ne ok

theorem open_region : Exchange.OpenOn z.good (fun T => z.route T n) := by
  intro T hT U keep
  simp only [good,successes,mem_filter,mem_univ,true_and] at hT
  obtain ⟨out,h⟩ := hT
  have he := @conserve
  simp only [good,successes,mem_filter,mem_univ,true_and] at he ⊢
  exact he z T out h U (fun k ne => keep k (z.unused n T out h k ne)) n

theorem coupling (reward : Table → ℚ) (cost : Table → Tape n → ℚ)
    (cover : ∀ T out (h : z.actual T z.fuel out) (d : Tape n) U,
      let w := z.layout
      let a := z.menus T out h
      let u := z.study T out h
      let c := z.cfg T out h
      let t := compile z.pg z.adv z.tp c.2
      AgreesOff w T U a u →
      Installed w a u (physicalDraw w a u T) c.1 t d U → reward U ≤ cost T d) :
    (∑ T ∈ z.good, ∑ _d : Tape n, reward T) ≤ ∑ T ∈ z.good, ∑ d, cost T d := by
  refine Exchange.compare z.good (fun T => z.route T n) (z.open_region n)
    reward (fun p => cost p.1 p.2) ?_
  intro T hT d U _ fixed installed
  simp only [good,successes,mem_filter,mem_univ,true_and] at hT
  obtain ⟨out,h⟩ := hT
  simp only [z.route_eq T out n h] at installed
  exact cover T out h d U (fun k ne => fixed k (z.unused n T out h k ne d)) installed

end Config
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
open OracleComp OracleSpec
open _root_.Alias29.Contest
variable (T U : Table) (draw : Layout.Output K → Label → Menu.Extra) (H : Hash)
    (p : Service sz (K × Coord)) (pg : Programs sz) (sk : SecretKey) (t : Raw sz Bool)
    (d : Tape n)

theorem reply (safe : AgreesOff w T U a u) (ht : w.FromTable a u T)
    (ret : Retained w a u T draw) (consistent : Consistent H U)
    (q : Query) (r : K × Coord → Bool) (hr : Forward r)
    (clear : Clears w a u (original (w.build a u)) q r) (other : BitVec 256)
    (unseen : (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = H q) :
    resolver w a u draw (PublicRun.visible (original (w.build a u)) r) q other = H q := by
  rw [resolver,available_eq]
  split
  · rename_i e
    have seen := e.choose_spec
    have cl : ∀ j, chosen a j = e.choose → r j = true := by
      intro j hj
      rw [← hj] at seen
      exact hr j (w.clear_inputs a u r j seen.2.1 seen.2.2.1)
    rw [recognized_iff] at seen
    have sv := w.saved_answer a u T ht seen.1
    rw [stored,supplied_eq w a u r _ cl,ret e.choose seen.1 seen.2.1,←sv,answer,fill_eq]
    rw [consistent q ((w.build a u).cell (original (w.build a u)) (w.read e.choose)) seen.2.2.2.symm,safe _ (fun h => h.2 _ (.inl ⟨_,seen.1,rfl⟩) rfl)]
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)

def Other (state : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match state.1.1 with
  | .done _ => True
  | .ask q _ => cached q state.1.2 = none → ¬selectedRegion w q →
      p.answer state.1.2 q (PublicRun.visible x state.2) = H q
  | .sign m _ =>
      p.sign state.1.2 m (PublicRun.visible x (((install w a u draw p).machine t).merge state)) =
        evalWithAnswerFn H (pg .sign (sk,m))

theorem correct (safe : AgreesOff w T U a u) (ht : w.FromTable a u T)
    (ret : Retained w a u T draw) (consistent : Consistent H U)
    (copied : Installed w a u draw p t d U) (i : Fin n)
    (ok : Other w a u draw H p pg sk t (walk w a u draw p t (gate w) d i.val)) :
    Correct w a u (original (w.build a u)) pg sk H (install w a u draw (taped p (gate w) d))
      t (walk w a u draw p t (gate w) d i.val) := by
  let state := walk w a u draw p t (gate w) d i.val
  have hr : Forward state.2 := by
    have r : state.2 = publicSet p.grant state.1.2 :=
      released w a u draw (taped p (gate w) d) t (original (w.build a u)) i.val
    rw [r]
    exact public_forward _ _
  unfold state at hr
  generalize he : walk w a u draw p t (gate w) d i.val = b at hr ok ⊢
  rcases b with ⟨⟨z,es⟩,r⟩
  cases z with
  | done => trivial
  | sign => exact ok
  | ask q k =>
    intro fresh clear
    apply reply w a u T U draw H safe ht ret consistent q r hr clear
    intro off
    by_cases use : selectedRegion w q
    · exact agrees w a u draw p t d U copied H consistent i q k es r he fresh off use
    have eq := ok fresh use
    simp [taped,gate,use,eq]
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset

def action (j : ℕ) :=
  ((install w a u draw (taped s g d)).machine pg).action j
def debit (j : ℕ) :=
  Action.rent w (w.build a u).excluded (action w a u draw s pg g d j)
    (original (w.build a u))

theorem limit (j : ℕ) : debit w a u draw s pg g d j ≤ Menu.Transport.Probe.ceiling := by
  unfold debit Action.rent Menu.Transport.Probe.rent
  split
  · exact le_rfl
  exact div_nonneg Menu.exact_limits.1 (sub_pos.mpr Menu.exact_limits.2.1).le

def phase (n j : ℕ) : Frame (Tape n) where
  alarm t := ∑ k ∈ range j, debit w a u draw s pg g t k
  surv t := survival w a u draw s pg g t j
  interval t := surv_nn w a u draw s pg g t j

def adaptive (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (fair n) x n where
  frame := phase w a u draw s pg g n
  initial := by
    simp only [phase,range_zero,sum_empty]
    exact RootGame.const _ _
  clean := by
    simp [phase,survival,flag,RootGame.const]
  step j hj := {
    g := fun t => debit w a u draw s pg g t j
    h := fun _ => Menu.m
    hidden := fun t => (limit w a u draw s pg g t j).trans Menu.exact_limits.2.2.1
    total := fun t => (add_le_add_left (limit w a u draw s pg g t j) Menu.m).trans
      (Menu.exact_limits.2.2.2.1.trans hx)
    guesses := by
      simp only [phase,sum_range_succ,RootGame.add,add_sub_cancel_left,le_refl]
    outputs := fresh_output w a u draw s pg g ⟨j,hj⟩ }

theorem budget (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    (fair n).ev (fun t =>
      Action.bill w (w.build a u).excluded (fun i : Fin n => action w a u draw s pg g t i.val)
        (original (w.build a u)) + (1-survival w a u draw s pg g t n)) ≤ cost x n := by
  apply (adaptive w a u draw s pg g n x hx).pay lo hi
  intro t
  simp only [adaptive,phase,Action.bill,debit]
  rw [← Fin.sum_univ_eq_sum_range]
end
noncomputable section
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) {n : ℕ} (d : Tape n) (T : Table) (out : z.Outcome)
    (h : z.actual T z.fuel out)

def get (f : ∀ y, z.actual T z.fuel y → ℚ) : ℚ :=
  if r : ∃ y, z.actual T z.fuel y then f _ r.choose_spec else 0

include h in
theorem get_eq (f : ∀ y, z.actual T z.fuel y → ℚ) : z.get T f = f out h := by
  have r : ∃ y, z.actual T z.fuel y := ⟨out,h⟩
  rw [get,dif_pos r]
  have eq := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst out
  rfl

def service : SetupAt z.m z.sz := fun e y E =>
  let c := z.setup e y E
  (taped c.1 (gate z.layout) d,c.2)

def input := z.get T fun y g =>
  capacity z.m z.pos z.key z.policy z.fuel z.again z.fs z.pg z.tp z.adv n (z.service d) T y g
    (physicalDraw z.layout (z.menus T y g) (z.study T y g) T)

def expense := z.get T fun y g =>
  let a := z.menus T y g
  let u := z.study T y g
  let c := z.cfg T y g
  let draw := physicalDraw z.layout a u T
  let p := compile z.pg z.adv z.tp c.2
  Action.bill z.layout (z.layout.build a u).excluded
    (fun i : Fin n => action z.layout a u draw c.1 p (gate z.layout) d i.val)
    (original (z.layout.build a u))

def guesses := z.input d T - ((n : ℚ) * Menu.f - z.expense d T)

def outputs := z.get T fun y g =>
  let a := z.menus T y g
  let u := z.study T y g
  let c := z.cfg T y g
  let draw := physicalDraw z.layout a u T
  let p := compile z.pg z.adv z.tp c.2
  1 - survival z.layout a u draw c.1 p (gate z.layout) d n

def tests (draw : Layout.Output (Owner z.m) → Label → Extra) (i : Fin n) :=
  let c := z.cfg T out h
  action z.layout (z.menus T out h) (z.study T out h) draw c.1
    (compile z.pg z.adv z.tp c.2) (gate z.layout) d i.val

include h in
theorem guess_eq :
    let w := z.layout
    let a := z.menus T out h
    let u := z.study T out h
    let t := w.build a u
    z.guesses d T = Action.hits w t.excluded (dummy z.m)
      (z.tests d T out h (physicalDraw w a u T)) (original t) := by
  intro w a u t
  rw [guesses,input,expense,z.get_eq T out h,z.get_eq T out h]
  exact add_sub_cancel_right _ _

end Config
end
end Uniform2754.Compiler.Tape
