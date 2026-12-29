import Uniform2752ReaderOrdered
import Uniform2752ReaderRouted

/-! The routed physical desk supplies its own terminal links. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {q : ℕ}
    (a : PhysicalTag sz Empty) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (s : ReaderService.Route sz) (d : Desk sz)

theorem of_routed (η : Prop) (T : ℚ)
    (price : T ≤ pathFee (a.shortViews pg adv g u)
      (a.offerAt pg adv g u (seedBid (d.withActions s.quote).quote)))
    (event : η → signal g ((a.tag pg adv q).terminalCore g u) ∨
      ∃ i : Fin (q-4), (a.offerAt pg adv g u
        (seedBid (d.withActions s.quote).quote) i).target (u.2.2 (Suffix.idx i))) :
    a.WalkTest pg adv g u (seedBid (d.withActions s.quote).quote) η T := by
  let o := opening (config g) u.1 u.2.1
  let p := (a.panel.schemaAt u.2.1 o).service (Panel.suffix u.2.2)
  let t := a.tree pg adv q
  let k := a.usesAt pg adv g u (seedBid (d.withActions s.quote).quote)
  have follows : s.Follows p t a.x o k (q-4) := by
    apply s.follows d o a.panel.back p t a.x (q-4) k
    intro i hi
    unfold k usesAt ticksAt
    rw [dif_pos hi]
    rfl
  exact a.of_ordered pg adv g u (d.withActions s.quote).quote η T (d.priced s.quote)
    (ReadLog.follow p t a.x s.link) (s.ordered p t a.x o k (q-4) follows) price event

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge

/-! A total local payment for the completed source. Inactive copies
carry zero. On an active copy with a supported tag, both the payment
and the event are computed from its own observed service walk. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB
open Stopped Stopped.Reader Projection _root_.Alias29.TableRun
open _root_.Alias29.Contest (Programs)
open _root_.Alias29.U2754.Digest (Answer)
open ReaderService Channel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
open Finset
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ind)

structure Payment where
  fee : ℚ
  event : Prop
  nonneg : 0 ≤ fee

namespace Payment

def zero : Payment := ⟨0, False, le_rfl⟩

theorem nn (x : Payment) : 0 ≤ x.fee + ind x.event := by
  refine add_nonneg x.nonneg ?_
  unfold ind
  split <;> norm_num

def selected {B : Type} (keep : Prop) (tag : Option B) (pay : B → Payment) : Payment :=
  if keep then (tag.map pay).getD zero else zero

theorem off {B : Type} {keep : Prop} (h : ¬keep) (tag : Option B) (pay : B → Payment) :
    (selected keep tag pay).fee + ind (selected keep tag pay).event = 0 := by
  simp [selected, h, zero, ind]

theorem on_tag {B : Type} {keep : Prop} (h : keep) {tag : Option B} {b : B}
    (e : tag = some b) (pay : B → Payment) : selected keep tag pay = pay b := by
  simp [selected, h, e]

theorem path_nonneg {sz : ShrincsGolf.Sizes} {K : Type} {n : ℕ}
    (v : Fin n → Snapshot sz K) (b : Fin n → Bid) : 0 ≤ pathFee v b := by
  have h : 0 ≤ floorQ := by decide +kernel
  have g : 0 ≤ middlePrice := (silentBid 1).valid.1
  have l (i) : 0 ≤ (b i).lowFee := by
    unfold Bid.lowFee
    split
    · exact (b i).valid.1
    · exact le_rfl
  have u (i) : 0 ≤ (b i).highFee := by
    unfold Bid.highFee
    split
    · exact (b i).valid.1
    · exact le_rfl
  exact add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg h (Nat.cast_nonneg _)) (sum_nonneg fun i _ => l i))
    (mul_nonneg g (Nat.cast_nonneg _))) (sum_nonneg fun i _ => u i))
    (mul_nonneg h (Nat.cast_nonneg _))

end Payment

namespace PhysicalTag
variable {sz : ShrincsGolf.Sizes} {q : ℕ}
    (a : PhysicalTag sz Empty) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (s : ReaderService.Route sz) (d : Desk sz)

def payment : Payment :=
  let b := a.offerAt pg adv g u (seedBid (d.withActions s.quote).quote)
  let v := a.shortViews pg adv g u
  ⟨pathFee v b,
    signal g ((a.tag pg adv q).terminalCore g u) ∨
      ∃ i : Fin (q-4), (b i).target (u.2.2 (Suffix.idx i)),
    Payment.path_nonneg v b⟩

theorem payment_checked :
    a.WalkTest pg adv g u (seedBid (d.withActions s.quote).quote)
      (a.payment pg adv g u s d).event (a.payment pg adv g u s d).fee :=
  a.of_routed pg adv g u s d _ _ le_rfl id

end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
