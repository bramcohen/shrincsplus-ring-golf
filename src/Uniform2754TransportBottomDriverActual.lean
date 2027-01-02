import Uniform2754TransportBottomDriverReplay
import Uniform2754TransportBottomDriverMiss
namespace Uniform2754.Compiler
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

section
variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)
private theorem tally_nonneg {D : Type} (qs : List (Probe.Query D)) (x : D → Label) :
    0 ≤ Probe.tally qs 0 x := by
  unfold Probe.tally
  rw [add_zero]
  induction qs with
  | nil => simp
  | cons a qs ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (by unfold Probe.debit; split <;> decide) ih

private theorem tally_one {D : Type} {qs : List (Probe.Query D)} (x : D → Label)
    (q : Probe.Query D) (mem : q ∈ qs) (hit : Probe.hit q x) :
    1 ≤ Probe.tally qs 0 x := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    have he : Probe.tally (a::qs) 0 x = Probe.debit a x + Probe.tally qs 0 x :=
      by simp [Probe.tally]
    rw [he]
    rcases List.mem_cons.mp mem with rfl|h
    · rw [Probe.debit,if_pos hit]
      exact le_add_of_nonneg_right (tally_nonneg qs x)
    · exact (ih h).trans (le_add_of_nonneg_left (by unfold Probe.debit; split <;> decide))

def BadAt (T : Table) (out : Cursor (Owner m) (Book m))
    (h : Success m pos key policy T fuel out) (draw : Output (Owner m) → Label → Extra) : Prop :=
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let z := setup (evidence policy T) out (w.build a u).excluded
  let run := (install w a u draw z.1).machine (compile pg adv tp z.2)
  ∃ i : Fin Q, Action.Clash w (run.action i.val) a u (original (w.build a u))

theorem event_price (f : Table → ℚ) (one : ∀ T, f T ≤ 1)
    (bad : ∀ T out (h : Success m pos key policy T fuel out) draw,
      Retained (physicalLayout m pos) (menusAt m pos key policy T fuel out h)
        (studyAt m pos key policy T fuel out h again fs) T draw →
      0 < f T → BadAt m pos key policy fuel again fs pg tp adv Q setup T out h draw) :
    (∑ U ∈ successes m pos key policy fuel, f U) ≤
      (Q * Menu.f) * (successes m pos key policy fuel).card := by
  apply coin_global m pos key policy fuel again fs
  intro T out h
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let E := (w.build a u).excluded
  let cfg := setup (evidence policy T) out E
  let program (d : Fiber.Coins (Mids a)) :=
    (install w a u (retainedDraw a d) cfg.1).machine (compile pg adv tp cfg.2)
  let tests (d : Fiber.Coins (Mids a)) := List.ofFn fun i : Fin Q =>
    Action.query w E (dummy m) ((program d).action i.val)
  refine ⟨fun d x => Probe.tally (tests d) 0 x,?_,?_⟩
  · intro x hx U hu d hd kept
    by_cases positive : 0 < f U
    · have re := replay_data m pos key policy fuel again fs T out h x hx U
      rw [mem_inter,surroundings_mem,historyPart,part,mem_filter] at re
      rw [mem_inter,surroundings_mem,part,mem_filter] at hu
      obtain ⟨g,known,matching,sel⟩ := re hu
      let c := menusAt m pos key policy U fuel out g
      let v := studyAt m pos key policy U fuel out g again fs
      have ht : w.FromTable c v U := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
      have ret := keeps_draw w a c u v x U matching ht sel d kept
      obtain ⟨i,clash⟩ := bad U out g _ ret positive
      have eq : E = (w.build c v).excluded := fixed a (a':=c) matching.loss
      have hit := Action.clash_hit w (dummy m) _ c v _ (admitted _) clash
      change original (w.build c v) = x at sel
      let z := setup (evidence policy U) out (w.build c v).excluded
      have hz : z = cfg := by unfold z cfg; rw [known,←eq]
      change Probe.hit (Action.query w (w.build c v).excluded (dummy m)
        (((install w c v (retainedDraw a d) z.1).machine (compile pg adv tp z.2)).action i.val))
        (original (w.build c v)) at hit
      rw [hz,←eq,←install_same w a c u v matching,sel] at hit
      apply (one U).trans
      apply tally_one _ _ _ hit
      rw [List.mem_ofFn]
      exact ⟨i,rfl⟩
    · exact (le_of_not_gt positive).trans (tally_nonneg _ _)
  · intro d _
    refine le_trans (Probe.batch E (Menu.Transport.QueueSite.card a) (tests d) 0 ?_) ?_
    · intro q hq
      rw [List.mem_ofFn] at hq
      obtain ⟨i,rfl⟩ := hq
      exact Action.blind _ _ _ _
    · simp only [tests,List.length_ofFn,add_zero]
      exact Probe.input Q
end

variable (m : Width) (pos : Place) (key : Menu.Answer)
    (policy : Bottom.EnvironmentData → Calls.Request) (fuel : ℕ)
    (again : List (Owner m)) (fs : List (Visit (physicalLayout m pos)))
    {sz : Sizes} (pg : Programs sz)
    (tp : Coins) (adv : Adversary sz) (Q : ℕ)


variable (setup : SetupAt m sz)

variable (sk : SecretKey) (oracle : Table → Hash)

def Lost (T : Table) : Prop :=
  ∀ out (h : Success m pos key policy T fuel out),
    let w := physicalLayout m pos
    let a := menusAt m pos key policy T fuel out h
    let u := studyAt m pos key policy T fuel out h again fs
    let z := setup (evidence policy T) out (w.build a u).excluded
    let H := oracle T
    let t := compile pg adv tp z.2
    let x := original (w.build a u)
    let r := execute H tp (count (after pg sk adv) 0) 0
    Consistent H T ∧ evalWithAnswerFn H (pg .keygen sk) = some z.2 ∧
    3 ≤ calls H (pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (pg .sign (sk,msg))) ∧
    (r.1 = true ∧ r.2 ≤ Q) ∧
    ∀ draw, Retained w a u T draw →
      let srv := install w a u draw z.1
      (∀ i : Fin (Q-2), real pg sk H srv t i.val = (srv.machine t).run x i.val →
        Outside w a u draw z.1 pg sk H t (real pg sk H srv t i.val)) ∧
      ((srv.machine t).run x (Q-2)).1 ≠ (.done true,(Raw.eval H pg sk t).2.2.reverse)

theorem lost_price (f : Table → ℚ) (one : ∀ T, f T ≤ 1)
    (lost : ∀ T, 0 < f T → Lost m pos key policy fuel again fs pg tp adv Q setup sk oracle T) :
    (∑ U ∈ successes m pos key policy fuel, f U) ≤
      ((Q-2 : ℕ) * Menu.f) * (successes m pos key policy fuel).card := by
  apply event_price m pos key policy fuel again fs pg tp adv (Q-2) setup f one
  intro T out h draw ret positive
  obtain ⟨cons,kg,floor,low,win,rest⟩ := lost T positive out h
  obtain ⟨good,diff⟩ := rest draw ret
  let w := physicalLayout m pos
  let a := menusAt m pos key policy T fuel out h
  let u := studyAt m pos key policy T fuel out h again fs
  let z := setup (evidence policy T) out (w.build a u).excluded
  have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  exact (installed_transfer w a u draw z.1 pg sk (oracle T) T tp adv z.2 cons ht ret
    kg floor low Q win good).resolve_left diff
end
end Uniform2754.Compiler
