import Uniform2754ChainRepairPhysicalFold
import Uniform2754StoppedHistoryFibres2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

def blankLeg (n : ℕ) : Leg n := ⟨fun _ => .dark,[],[],fun _ => .none⟩

def recurring (g q f : ℕ) (M : Policies) (F : ℕ → Lanes n → ℚ) (bs : List ℕ) :=
  ∀ d∈bs,∀ a : Lanes n,∀ U : Finset (Leg n),
    (∀ u∈U,u.source g d=a ∧ u.valid g q f d M) →
      (∑ u∈U,u.cost g d * F (d+4) u.next) ≤ F d a

private def stoppedRows (g q f : ℕ) (M : Policies) :
    _root_.Uniform2754.StoppedChain.HistoryRows ℕ (Lanes n) (Leg n) :=
  ⟨id, fun d => d+4, 36, fun d a e => e.source g d = a ∧ e.valid g q f d M,
    Leg.next, Leg.cost g⟩

private theorem stoppedCalendar :
    ∀ {s : ℕ} {bs : List ℕ}, calendar s bs →
      (stoppedRows (n := n) g q f M).routeCalendar s bs
  | _, [], h => h.symm
  | _, _ :: _, ⟨eq, _, tail⟩ => ⟨eq, stoppedCalendar tail⟩

theorem sweep {I : Type} (z : I → Lanes n) (B : I → ℚ)
    {F : ℕ → Lanes n → ℚ} (base : ∀ l,0 ≤ F 36 l)
    (atEnd : ∀ i,B i ≤ F 36 (z i))
    (dates : calendar s bs) (step : recurring g q f M F bs)
    (a : Lanes n) (paths : I → List (Leg n)) (S : Finset I)
    (ok : ∀ i∈S,chainOK g q f M (z i) bs (paths i) a)
    (inj : ∀ i∈S,∀ j∈S,z i=z j → paths i=paths j → i=j) :
    ∑ i∈S,chainCost g bs (paths i)*B i ≤ F s a := by
  let rows := stoppedRows (n := n) g q f M
  have weight_eq : ∀ ds es, rows.routeWeight ds es = chainCost g ds es := by
    intro ds
    induction ds with
    | nil => intro es; cases es <;> rfl
    | cons d ds ih =>
      intro es
      cases es with
      | nil => rfl
      | cons e es =>
        change e.cost g d * rows.routeWeight ds es = e.cost g d * chainCost g ds es
        rw [ih]
  have allowed_eq : ∀ z ds es a, rows.routeAllowed z ds es a = chainOK g q f M z ds es a := by
    intro z ds
    induction ds with
    | nil => intro es a; cases es <;> rfl
    | cons d ds ih =>
      intro es a
      cases es with
      | nil => rfl
      | cons e es =>
        change (e.source g d = a ∧ e.valid g q f d M ∧ rows.routeAllowed z ds es e.next) =
          (e.source g d = a ∧ e.valid g q f d M ∧ chainOK g q f M z ds es e.next)
        rw [ih]
  have sched : rows.routeCalendar s bs := stoppedCalendar (n := n) (g := g) (q := q) (f := f) (M := M) dates
  have result := rows.boundHistories (blankLeg n) z B base atEnd
    (fun d _ e _ => Leg.costNN g d e) sched step a paths S
    (fun i hi => by rw [allowed_eq]; exact ok i hi) inj
  simpa only [weight_eq] using result

#print axioms sweep
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

