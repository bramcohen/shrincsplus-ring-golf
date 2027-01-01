import Uniform2752InteriorJointFixed
import Uniform2752InteriorJointDispatch

/-! JointLedger2752. Supply the canonical shapes and expose scalar price tests. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
noncomputable section

structure Ledger where
  den : ℕ
  rate : ℕ → ℚ
  pos : ∀ f, 0 ≤ rate f
  menu : ℕ → Dated.Menu
  ops : ℕ → ℕ → Dated.Flag

def Ledger.base (l : Ledger) : Dated.Data where
  den := l.den
  T0 := Dated.terminalVec (guardRate l.rate 0)
  T4 := Dated.terminalVec (guardRate l.rate 4)
  flags b := (labels b).map fun f => { l.ops b f with f := f }

theorem Ledger.shape (l : Ledger) (b : ℕ) : (l.base.flags b).map Dated.Flag.f = labels b := by
  simp [Ledger.base,List.map_map,Function.comp_def]

def Ledger.data (l : Ledger) (q : ℕ) (c : Case) := Dated.fill q c l.base l.menu

abbrev Ledgers := Fin 3 → ℕ → Case → ℕ → Ledger
def supplyOf (L : Ledgers) : Dated.Supply := fun k q c p => (L k q c p).data q c

def ledgerSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (pick : Trace11 → ℕ) (t : Trace11) :=
  fromTickets k q lo hi (menuAt q (pick t))

structure LedgerProof (l : Ledger) (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (hc : c ∈ cases selected k q) where
  pick : Trace11 → ℕ
  w : Weight
  needs : Dated.Needs
  live : Dated.Populated needs
  paid : Dated.RawPaid c (l.data q c) needs
  nn : ∀ t, fixedLive k q lo hi c pick t →
    ∀ i : Fin 11, ∀ x, 0 ≤ w i.val (enter t i) x
  dark : ∀ t, fixedLive k q lo hi c pick t →
    DarkOK (ledgerSource k q lo hi pick t) c t l.rate
  product : ∀ t, fixedLive k q lo hi c pick t →
    floorPrice (ledgerSource k q lo hi pick t) c t l.rate ≤ ∏ i, rowPrice k q t l.rate w i
  rows : ∀ t, fixedLive k q lo hi c pick t → ∀ i : Fin 11,
    Dispatch (varyingSource k q lo hi (traceMenu k q lo hi c pick)) c l.base l.menu
      (Dated.envelope needs live)
      (scaled (program (16*2^k.val) q (guardRate l.rate) w) (firstAt c hc) handoff)
      i.val (enter t i)

def LedgerTests (L : Ledgers) : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∀ c : Case, ∀ hc : c ∈ cases selected k q,
      (∃ a r, caseMass k q lo hi c a r ≠ 0) →
        Nonempty (LedgerProof (L k q c (previous k q c)) k q lo hi c hc)

theorem fixedOfLedgers {L : Ledgers} (tests : LedgerTests L) : FixedChecks (supplyOf L) := by
  intro k q lo hi c hc hit
  let l := L k q c (previous k q c)
  obtain ⟨d⟩ := tests k q lo hi c hc hit
  refine ⟨⟨d.pick,l.rate,d.w,Dated.tariff q l.menu (c.2.2/4),d.needs,d.live,l.pos,
    rfl,rfl,Dated.fillRows q c l.base l.menu,d.paid,?_,d.nn,?_⟩⟩
  · intro t ht
    exact (quoteFloor (S := ledgerSource k q lo hi d.pick t) (c := c)
      (u := t) (w := d.w) l.pos).mpr
      ⟨fun i => d.nn t ht i (t.2 i),d.dark t ht,d.product t ht⟩
  · intro t ht i
    have live := (traceSupported (k := k) lo hi c d.pick t).mpr ht
    exact dispatchDate (varyingSource k q lo hi (traceMenu k q lo hi c d.pick)) c
      l.base l.menu (Dated.envelope d.needs d.live)
      (scaled (program (16*2^k.val) q (guardRate l.rate) d.w) (firstAt c hc) handoff)
      i.val (enter t i) (t.2 i) i.isLt ⟨t,live,i,rfl,rfl,rfl⟩ (l.shape _) rfl (d.rows t ht i)

theorem jointOfLedgers (L : Ledgers) (tests : LedgerTests L)
    (books : BookTests (Dated.kernel (supplyOf L))) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  jointOfFixed (fixedOfLedgers tests) books

#print axioms Ledger.shape
#print axioms fixedOfLedgers
#print axioms jointOfLedgers
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
