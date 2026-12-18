import Uniform2754TransportBottomDriverOuterMeterMove
namespace Uniform2754.Compiler.Tape.Outer.Joint.Meter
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

variable (J : Gauge K) (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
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

variable (V : Tape n → Channel sz (K × Coord))

variable (U : Tape (n+1) → Channel sz (K × Coord))
local notation "X" => price game C
local notation "seen" => seenMain game.covered C

local notation "IH" => Bounded J game C n (sz:=sz)
def issueNext (m : Message) (k : Option (Signature sz) → Raw sz Bool)
    (z : Answer) (p : Option (Salt × _root_.Alias29.Digest.Answer) × State) : RunState sz (K × Coord) :=
  let y := fun i => rel i || (pick U z).grant es m i
  let v := PublicRun.visible J.x y
  let r := (pick U z).payload es m v p.1
  ((k r,.issue m r :: es),y)
theorem issue_bound (ih : IH) (ok : Timed U es.length)
    (m : Message) (k : Option (Signature sz) → Raw sz Bool) :
    pathAvg J (.sign m k) game C (L+1) es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine by_digest J _ game C _ es rel init past U ih ok no_sign
    (signStep (config game) m init) (issueNext J es rel U m k) Prod.snd L
    (fun _ _ => ⟨_,rfl⟩) ?_ ?_
  · intro clear
    have h := signStep_phi_le game.covered C (config game) m init
    rw [unseen game.covered C _ clear] at h
    exact h.trans bot_le
  intro z t
  rw [path_sign]
  have h := ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0)) (by simp [put])
  simp only [h.1,h.2.1,issueNext,pick]
#print axioms issue_bound
def otherNext (q : Query) (k : BitVec 256 → Raw sz Bool)
    (z : Answer) (_ : State) : RunState sz (K × Coord) :=
  let v := PublicRun.visible J.x rel
  let r := (cached q es).getD ((pick U z).other es q v)
  ((k r,.read q r :: es),rel)
theorem other_bound (quiet : game.oth = pure false) (ih : IH) (ok : Timed U es.length)
    (q : Query) (k : BitVec 256 → Raw sz Bool) (e : frame q = none) :
    pathAvg J (.ask q k) game C L es rel init past U ≤ reserve X (n+1) (past ∨ seen init) := by
  refine le_trans (le_of_eq (expose J _ game C L es rel init past U (otherStep (config game) init)
    (otherNext J es rel U q k) id L ?_)) ?_
  · intro z t
    rw [path_other (e:=e)]
    have h := (ok.agree 0 es (by simp) (put z t) (put z (fun _ => 0))
      (by simp [put])).2.2.2
    simp only [h,otherNext,pick,id]
  · rw [Stopped.silent game quiet]
    refine le_trans ?_ (fresh_move J (.ask q k) game C es rel init past)
    apply add_le_add le_rfl
    apply avg_mono
    intro z
    rw [expectedValue_pure]
    exact ih _ _ _ _ _ _ _ (tail_timed es U ok z _)
#print axioms other_bound
theorem nothing (v : Answer) : ¬ mark J (sz:=sz) v none := by simp [mark,nextLabel]

theorem stopped_pay (endrun : ∀ t, run (config game) ((V t).proj J.x
    frame pg es rel).player n L init = pure init)
    (empty : ∀ t, (V t).prefixOf J.x frame
      (fun z => digestAt init.core z.1 z.2) (signedAt init.core) n pg es rel L = []) :
    pathAvg J pg game C L es rel init past V ≤ reserve X n (past ∨ seen init) := by
  unfold pathAvg
  rw [←avg_const (fair n) (reserve X n _)]
  apply avg_mono
  intro t
  unfold path EV
  rw [endrun,expectedValue_pure,empty]
  have h : 0 ≤ floorQ * n := mul_nonneg floor_nonneg (Nat.cast_nonneg _)
  simp only [finalPay,List.getElem?_nil,fee,unitFee,Rat.cast_zero,ENNReal.ofReal_zero,
    sum_const_zero,zero_add,nothing,exists_false,or_false,reserve]
  split
  · unfold fullCost
    apply ENNReal.one_le_ofReal.mpr
    rw [← Rat.cast_one, Rat.cast_le]
    exact le_add_of_nonneg_left h
  exact bot_le
#print axioms stopped_pay
theorem bounded (quiet : game.oth = pure false) (n : ℕ) : Bounded J game C n (sz:=sz) := by
  induction n with
  | zero =>
    intro t L es rel init past V _
    apply stopped_pay
    · intro d
      cases ((V d).proj J.x frame t es rel).player <;> rw [run] <;> simp
    exact fun _ => rfl
  | succ n ih =>
    intro t L es rel init past U ok
    cases t with
    | done => exact stopped_pay J _ game C L es rel init past U (fun _ => rfl) (fun _ => rfl)
    | ask q k =>
      cases e : frame q with
      | none => exact other_bound J game C L es rel init past U quiet ih ok q k e
      | some p =>
        rcases p with ⟨x,m⟩
        exact hash_bound J game C L es rel init past U ih ok q k e
    | sign m k =>
      cases L with
      | zero => exact stopped_pay J _ game C 0 es rel init past U (fun _ => rfl) (fun _ => rfl)
      | succ L => exact issue_bound J game C L es rel init past U ih ok m k
#print axioms bounded
end
end Uniform2754.Compiler.Tape.Outer.Joint.Meter
