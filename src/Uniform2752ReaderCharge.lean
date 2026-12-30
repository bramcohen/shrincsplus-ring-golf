import Uniform2752FinalPExtMeterBound
import Uniform2752FinalPOuterDecoderP
import Uniform2754TransportBottomDriverOuterPack
import Uniform2754TransportBottomDriverTapePrice
import Uniform2754TransportBottomDriverScenario
import Uniform2754StatusComparison
import Uniform2752FinalPPoint2752

/-! One reader amount before any lifetime or price is selected.
The policy, raw tree, and channel family are fixed at each active tag.
An absent service charges zero on usable keys. Unusable keys pay one. -/

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.U2754.Digest (Answer)
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Strong2754.Physical (decoderP normal_decoderP rare_decoderP)

abbrev Player := Adv Salt ShrincsGolf.Message Answer
abbrev Scan := Wide.Scan2754P.Input point2752

theorem tables_permitted (g : Game Answer) (dd : ProbComp (Option Answer))
    (a : Player) {q L : ℕ} (perm : permitted q L) (R : Reward ShrincsGolf.Message Answer) :
    tables g dd a q (2^40) R = tables g dd a q L R := by
  rcases perm with rfl | ⟨e, h⟩
  · rfl
  subst L
  unfold tables
  apply congrArg (expectedValue _)
  funext r
  apply congrArg (expectedValue _)
  funext H
  rw [Outer.Scene.both q r H (config g) a (2^40) q emptyCore h le_rfl]

theorem quote_nn (q : ℕ) (g : Game Answer) (a : Player) (L : ℕ) (w : Row) :
    0 ≤ Strong2754P.quote q g a L w := by
  refine sum_nonneg fun j _ => mul_nonneg ((sample g a q L w).law.pos j) ?_
  let v := (sample g a q L w).out j
  have h := rates g (v.1 ++ v.2.1)
  exact add_nonneg (bounds h.1 h.2.1 _).1 (leaveNN _ _ _ _ _ _)

structure ServiceTag (q : ℕ) where
  sz : ShrincsGolf.Sizes
  Index : Type
  Mem : Type
  policy : ExtPolicy sz Index Mem
  pg : Raw sz Bool
  channels : Tape q → Channel sz (Index × Coord)
  timed : Timed channels 0
  safe : ∀ L, permitted q L → pg.Safe L

variable {q : ℕ}
namespace ServiceTag
variable (s : ServiceTag q)
def player (d : Tape q) : Player :=
  ((s.channels d).project s.policy.x s.pg [] (fun _ => false)).player

def value (g : Game Answer) (dd : ProbComp (Option Answer)) : ℝ≥0∞ :=
  avg (fair q) fun d => tables g dd (s.player d) q (2^40)
    (rewardExt s.policy s.pg d (s.channels d))

theorem tag_quote (g : Game Answer) (dd : ProbComp (Option Answer))
    (quiet : g.oth = pure false) (eq : 𝒮[accDist (config g)] = 𝒮[dd])
    {L : ℕ} (perm : permitted q L) (w : Row) :
    s.value g dd ≤ ENNReal.ofReal ((fair q).ev
      (fun d => Strong2754P.quote q g (s.player d) L w) : ℝ) := by
  rw [← avg_nonneg _ _ (fun d => quote_nn q g (s.player d) L w)]
  refine le_trans ?_ (posted_pay_ext s.policy s.pg g L s.channels w
    (s.safe L perm) quiet s.timed dd eq)
  exact avg_mono _ fun d => le_of_eq (tables_permitted g dd (s.player d) perm _)
end ServiceTag

structure Slot (q : ℕ) where
  input : Scan
  quiet : input.oth = pure false
  service : Option (ServiceTag q)

namespace Slot
variable (s : Slot q)
def player (d : Tape q) : Player :=
  match s.service with
  | none => .done
  | some t => t.player d

def selected (f : Failures) (h : usable f) : Game Answer :=
  if a : strong f then (postedMasked point2752 s.input f a).game
  else Wide.Scan2754P.game point2752 (Wide.data h) s.input

def chargeAt (f : Failures) (h : usable f) : ℝ≥0∞ :=
  match s.service with
  | none => 0
  | some t => t.value (s.selected f h) (decodeLaw (decoderP point2752 s.input f))

theorem bound (f : Failures) (h : usable f) {L : ℕ} (perm : permitted q L) (w : Row) :
    s.chargeAt f h ≤ ENNReal.ofReal ((fair q).ev
      (fun d => Strong2754P.quote q (s.selected f h) (s.player d) L w) : ℝ) := by
  have eq : 𝒮[accDist (config (s.selected f h))] =
      𝒮[decodeLaw (decoderP point2752 s.input f)] := by
    unfold selected
    split
    · exact normal_decoderP _ _ _ ‹_›
    · exact rare_decoderP _ _ _ ‹_› h
  have quiet : (s.selected f h).oth = pure false := by
    unfold selected
    split <;> exact s.quiet
  unfold chargeAt player
  cases s.service with
  | none => exact bot_le
  | some t => exact t.tag_quote _ _ quiet eq perm w
end Slot

variable {K B : Type} [Fintype B] (F : K → Failures) (Q : ℕ)
    (ξ : K → Law B) (z : K → B → Slot (Q-2))

def amount (k : K) : ℝ≥0∞ :=
  if h : usable (F k) then avg (ξ k) (fun b => (z k b).chargeAt (F k) h) else 1

theorem quote_avg (k : K) (h : usable (F k)) {L : ℕ} (perm : permitted (Q-2) L) (w : Row) :
    amount F Q ξ z k ≤ ENNReal.ofReal ((paired (ξ k) (Q-2)).ev
      (fun i => Strong2754P.quote (Q-2) ((z k i.1).selected (F k) h)
        ((z k i.1).player i.2) L w) : ℝ) := by
  rw [amount, dif_pos h, paired_ev]
  have nn : ∀ b, 0 ≤ (fair (Q-2)).ev (fun d => Strong2754P.quote (Q-2)
      ((z k b).selected (F k) h) ((z k b).player d) L w) :=
    fun b => sum_nonneg fun d _ => mul_nonneg ((fair (Q-2)).pos d) (quote_nn _ _ _ _ _)
  rw [← avg_nonneg _ _ nn]
  exact avg_mono _ fun b => (z k b).bound _ h perm w

theorem comparison_of_tags :
    Comparison point2752 F (fun k => paired (ξ k) (Q-2))
      (fun k i => (z k i.1).input) (fun k i => (z k i.1).player i.2)
      (fun _ _ => 0) Q (amount F Q ξ z) (fun _ => 0) := by
  constructor
  · intro L perm w k h
    rw [add_zero]
    have e := quote_avg F Q ξ z k (strong_usable h) perm w
    simp only [Slot.selected, dif_pos h] at e
    exact e
  · intro w k hn h
    rw [add_zero, rareCost_zero]
    have e := quote_avg F Q ξ z k h (L := 2^40) (.inl rfl) w
    simp only [Slot.selected, dif_neg hn] at e
    exact e
  · intro k h
    rw [amount, dif_neg h]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
