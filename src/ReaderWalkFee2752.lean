import Uniform2752ReaderCoverage

/-! R.13.3. Replay the physical suffix with arbitrary history-based bids.
A rejected bid costs more than one tick, hence has zero fee by the
action table. This does not make its target available. -/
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
variable {sz : ShrincsGolf.Sizes} {K : Type} {q : ℕ}
    (a : PhysicalTag sz K) (pg : Programs sz) (adv : ShrincsGolf.Adversary sz)
    (g : Game Answer) (u : ReaderAtom q)
    (c : Proposal (enlarged sz) K)

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter

private theorem fee_of_act {sz : ShrincsGolf.Sizes} {K : Type}
    (c : Proposal sz K) (e : ℕ) (v : Snapshot sz K) :
    (act padding (fun _ => c) e v).rate.fee = (proposed padding c v).rate.fee := by
  have denied (b : Bid) (h : ¬ b.rate.k ≤ e + 1) : (blank 0).rate.fee = b.rate.fee := by
    rcases b with ⟨j, active, t⟩
    cases active
    · rfl
    change ¬ (actionTable2752 j).k ≤ e + 1 at h
    have table : ∀ i : Fin 14, (actionTable2752 i).k ≤ 1 ∨
        (actionTable2752 i).fee = 0 := by decide +kernel
    exact (show (blank 0).rate.fee = 0 from rfl).trans
      ((table j).resolve_left (by omega)).symm
  rcases v with _ | ⟨⟨t, es⟩, rel⟩
  · rfl
  cases t with
  | done | sign => rfl
  | ask r k =>
    rw [act, proposed]
    split_ifs with framed pad cached fits
    · rfl
    · rfl
    · rfl
    · rfl
    · exact denied (c es rel r) fits

def walkBalance (i : Fin (q-4)) :=
  balance padding c (a.walkViews pg adv g u) a.x (Suffix.tailTape u.2.2) i.val

theorem walk_tick (hc : a.cls = fun _ => c) (i : Fin (q-4)) :
    let s := a.tag pg adv q
    s.tick u.2.2 (s.cleanCore g u) (Suffix.idx i) =
      act padding (fun _ => c) (a.walkBalance pg adv g u c i) (a.walkViews pg adv g u i) := by
  have hi := i.isLt
  have hq : 4 ≤ q := by omega
  let s := a.tag pg adv q
  refine (s.tick_suffix (a.calm pg adv) hq _ _ _).trans ?_
  change traceChoices (ReaderService.policy a.x padding a.cls) (q-4)
    (Suffix.tailTape u.2.2) (a.replayViews pg adv g u) () 0 i = _
  rw [hc, a.views_eq]
  rfl

theorem walk_fee (hc : a.cls = fun _ => c) (i : Fin (q-4)) :
    let s := a.tag pg adv q
    (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx i)).rate.fee =
      (a.offerAt pg adv g u c i).rate.fee := by
  dsimp only
  rw [a.walk_tick pg adv g u c hc i]
  exact fee_of_act c _ _

theorem walk_rateSum (hc : a.cls = fun _ => c) :
    (a.tag pg adv q).rateSum g u = ∑ i, (a.offerAt pg adv g u c i).rate.fee :=
  sum_congr rfl fun i _ => a.walk_fee pg adv g u c hc i

theorem walk_suffixFee (hc : a.cls = fun _ => c) :
    let s := a.tag pg adv q
    s.suffixFee u.2.2 (s.cleanCore g u) =
      ∑ i, castQ (a.offerAt pg adv g u c i).rate.fee :=
  sum_congr rfl fun i _ => congrArg castQ (a.walk_fee pg adv g u c hc i)

/-- Only the selected mark needs to be affordable. -/
theorem walk_covers (hc : a.cls = fun _ => c) (η : Prop) (cost : ℚ)
    (price : cost ≤ ∑ i, (a.offerAt pg adv g u c i).rate.fee)
    (hit : η → signal g ((a.tag pg adv q).terminalCore g u) ∨
      ∃ i : Fin (q-4), let b := a.offerAt pg adv g u c i
        b.rate.k ≤ a.walkBalance pg adv g u c i + 1 ∧
        ((univ.filter b.target).card : ℚ) ≤ 2^256 * physicalCap b.row ∧
        b.target (u.2.2 (Suffix.idx i))) :
    (η → (a.tag pg adv q).marked g u) ∧ cost ≤ (a.tag pg adv q).rateSum g u := by
  refine ⟨?_, price.trans (le_of_eq (a.walk_rateSum pg adv g u c hc).symm)⟩
  intro h
  rcases hit h with sig | ⟨i, fit, bound, target⟩
  · exact Or.inl sig
  refine Or.inr ⟨i, ?_⟩
  rw [a.walk_tick pg adv g u c hc i, act_proposed padding c _ _ fit]
  change (guarded (a.offerAt pg adv g u c i)).mark _
  rw [Bid.guard _ bound]
  exact target

/-- With one suffix step, a signing root incurs row 6 even for a desk
whose bids are all inactive. No claim is made for a halted root. -/
theorem sign_suffixFee (v : ReaderAtom 5) (hc : a.cls = fun _ => c)
    (sign : ∃ m k, compile pg (underCap adv 5) a.coins a.pk = .sign m k) :
    let s := a.tag pg adv 5
    s.suffixFee v.2.2 (s.cleanCore g v) = castQ floorQ := by
  have root : ∃ k, a.tree pg adv 5 = .ask padding k := by
    obtain ⟨m, k, h⟩ := sign
    unfold tree
    rw [h, pad]
    exact ⟨_, rfl⟩
  have view : ∃ k es rel, a.walkViews pg adv g v 0 = some ((.ask padding k, es), rel) := by
    obtain ⟨k, h⟩ := root
    unfold walkViews
    rw [h]
    exact ⟨_, _, _, rfl⟩
  obtain ⟨k, es, rel, h⟩ := view
  dsimp only
  rw [a.walk_suffixFee pg adv g v c hc]
  change (∑ i : Fin 1, castQ (a.offerAt pg adv g v c i).rate.fee) = _
  rw [Fin.sum_univ_one, offerAt, h, proposed, padding_unframed]
  have six : (actionTable2752 6).fee = floorQ := by decide +kernel
  exact congrArg castQ six

/-- A client issuing a signing request and then stopping witnesses
positive payment even if every proposed desk bid has zero fee. -/
theorem sign_payment (v : ReaderAtom 5) (hc : a.cls = fun _ => c) (m : ShrincsGolf.Message) :
    ∃ client : ShrincsGolf.Adversary sz, let s := a.tag pg client 5
      0 < s.suffixFee v.2.2 (s.cleanCore g v) := by
  let client : ShrincsGolf.Adversary sz :=
    fun _ => (Interface sz).query (.inr m) >>= fun _ => pure none
  have root : ∃ k, compile pg (underCap client 5) a.coins a.pk = .sign m k := by
    have cap : min 5 ShrincsGolf.LIFETIME = 5 := by decide +kernel
    simp only [compile, playerTree, underCap, client, restrict, cap, OracleComp.construct_query_bind]
    exact ⟨_, rfl⟩
  refine ⟨client, ?_⟩
  dsimp only
  rw [a.sign_suffixFee pg client g c v hc ⟨m, root⟩]
  unfold castQ floorQ
  positivity

#print axioms sign_payment
#print axioms walk_tick
#print axioms walk_fee
#print axioms walk_rateSum
#print axioms walk_suffixFee
#print axioms walk_covers
#print axioms sign_suffixFee
end PhysicalTag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
