import HeavySiteRetained2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites Sieve.Columns.Fanout Uniform2752InteriorBandTransport
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories
open _root_.Uniform2752.Heavy.Middle

variable (K : Uniform2752InteriorBandRates.Consts) (A : Vectors I.j)
  (L : Layout X) (R : Slot → Root X) (y : X) (p : Path)
  {q : ℕ} (k : Fin 3) (a : Batch.Bucket q) (r : Ticket) (free : Setting)

def code (j : ℕ) : Role → ℕ
  | .arrival t => 2*((MiddleBook.flag k a r j (t.val/4)).val/2)+1
  | .guard => 4*((MiddleBook.flag k a r j 11).val/4)+3
  | _ => 7

theorem selected (j : ℕ) (t : Slot)
    (pay : t.val ∈ MarkerTerms.Paid.dates j free (Meeting.actual k a r)) (w : Role)
    (lag : w.date-t.val ∈ lags (decide (w = .guard))) :
    keep j w.date (code k a r j w) t.val := by
  have lo := (mem_Ico.mp lag).1
  cases w <;> try exact MarkerTerms.Paid.all_on j _ _
  · rename_i s
    exact MarkerTerms.Paid.arrival_keep k j a r free pay s.isLt (by simpa [Role.date] using lo)
  exact MarkerTerms.Paid.guard_keep k j a r free pay (by simpa [Role.date] using lo)

def quote (w : Role) :=
  Ledger.gross I w.date (decide (w = .guard)) K (A.select w.date (code k a r I.j w)) 0 0

theorem retained_price (pos : Positive K I) (live : 1024 < I.u * 2^(L.atSite y).role.date)
    (table : I.direct = Frame.allowances I.triple) (cert : ∀ g, Certified (I.tables g) g)
    (pre post : List (Root X)) (ts : List Slot) (eq : pre ++ post = ts.map R)
    (h : Selections I K A L R p ts)
    (paid : ∀ t ∈ ts, t.val ∈ MarkerTerms.Paid.dates I.j free (Meeting.actual k a r))
    (base d : X → ℚ) (D : ℕ)
    (atBase : base y = nonhead I (L.atSite y).role.date (decide ((L.atSite y).role = .guard)) D)
    (fee : d y * 2048 ≤ first I.triple (decide ((L.atSite y).role = .guard))
      ((L.atSite y).role.date-I.j)) :
    finalBase post (fun x => finalBase pre base x + d x) y ≤
      (quote I K A k a r (L.atSite y).role - D) / 2048 := by
  let w := (L.atSite y).role
  let g := decide (w = .guard)
  let f := code k a r I.j w
  have fit := retained_fit I w.date g K A f L R y p h rfl rfl
    (fun t ht lag => selected k a r free I.j t (paid t ht) w lag)
  exact price I w.date g K (A.select w.date f) 0 0 pos live table pre post y base d D
    atBase fee (fast_bound I w.date g K (A.select w.date f) 0 0 L R y (target p)
      pre post ts eq fit (A.full w.date g f) (cert g))
end Ledger

#print axioms Ledger.selected
#print axioms Ledger.retained_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
