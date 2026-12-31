import Uniform2752InteriorJointCross
import Uniform2752InteriorJointReach
import Uniform2752InteriorNaturalRoom

/-! JointFixed2752. Fixed-menu estimates suffice for the installed schedule. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
noncomputable section

def fixedLive (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (pick : Trace11 → ℕ) (t : Trace11) :=
  supported (fromTickets k q lo hi (menuAt q (pick t))).family c t

def firstAt {k : Fin 3} {q : ℕ} (c : Case) (hc : c ∈ cases selected k q) : Fin 11 :=
  ⟨c.2.2/4, by
    have date : c.2.2 < 28 := (mem_Ico.mp (mem_cases.mp hc).1).2
    omega⟩

def caseData (s : Dated.Supply) (k : Fin 3) (q : ℕ) (c : Case) :=
  s k q c (previous k q c)

structure FixedCase (s : Dated.Supply) (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (hc : c ∈ cases selected k q) where
  pick : Trace11 → ℕ
  rate : ℕ → ℚ
  w : Weight
  table : ℕ → List (List ℕ)
  needs : Dated.Needs
  live : Dated.Populated needs
  pos : ∀ f, 0 ≤ rate f
  t0 : (caseData s k q c).T0 = Dated.terminalVec (guardRate rate 0)
  t4 : (caseData s k q c).T4 = Dated.terminalVec (guardRate rate 4)
  mix : Dated.Rows c (caseData s k q c) table
  paid : Dated.RawPaid c (caseData s k q c) needs
  quotes : ∀ t, fixedLive k q lo hi c pick t →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)),
      Nonempty (Quoted (fromTickets k q lo hi (menuAt q (pick t))) c t rate w B)
  nonneg : ∀ t, fixedLive k q lo hi c pick t →
    ∀ i : Fin 11, ∀ x, 0 ≤ w i.val (vert t.1 t.2 i.castSucc) x
  dates : ∀ t, fixedLive k q lo hi c pick t → ∀ i : Fin 11,
    PhysicalDate (Dated.envelope needs live) (Dated.quote table)
      (Dated.inputs k q c (caseData s k q c))
      (scaled (program (16*2^k.val) q (guardRate rate) w) (firstAt c hc) handoff)
      addr i.val (vert t.1 t.2 i.castSucc)

def FixedChecks (s : Dated.Supply) : Prop :=
  ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
    ∀ c : Case, ∀ hc : c ∈ cases selected k q,
      (∃ a r, caseMass k q lo hi c a r ≠ 0) →
        Nonempty (FixedCase s k q lo hi c hc)

theorem FixedCase.source {s : Dated.Supply} {k : Fin 3} {q : ℕ} {lo : 4 ≤ q} {hi : q ≤ 28}
    {c : Case} {hc : c ∈ cases selected k q} (d : FixedCase s k q lo hi c hc) :
    Nonempty (SourceCheck (varyingSource k q lo hi (traceMenu k q lo hi c d.pick))
      c (Dated.kernel s)) := by
  let a := caseData s k q c
  let L := fixedLive k q lo hi c d.pick
  have dates := restrictDates (L := L) d.dates
  have val := Dated.receipt s k q c hc
  refine ⟨⟨Dated.inputs k q c a, d.rate, restrictRows L d.w,
    Dated.envelope d.needs d.live, Dated.quote d.table, firstAt c hc, rfl,
    Dated.ends k q c a d.mix (guardRate d.rate) d.t0 d.t4, d.pos,
    Dated.entryPaid k q c a d.needs d.live d.paid, Dated.mixPaid k q c a d.mix,
    fun b v x _ => restrictPos (L := L) d.nonneg b v x, ?_,
    dates.1, dates.2, val.1, val.2⟩⟩
  intro t ht
  have hit : L t := (traceSupported (k := k) lo hi c d.pick t).mp ht
  obtain ⟨B,fin,⟨cost⟩⟩ := d.quotes t hit
  obtain ⟨trim⟩ := restrictQuote (L := L) hit cost
  exact ⟨B,fin,quoteTrace (k := k) lo hi c d.pick trim⟩

theorem liveOfFixed {s : Dated.Supply} (check : FixedChecks s) :
    LiveChecks (Dated.kernel s) := by
  intro k q lo hi c hc hit
  obtain ⟨d⟩ := check k q lo hi c hc hit
  exact ⟨traceMenu k q lo hi c d.pick, d.source⟩

theorem scheduleOfFixed {s : Dated.Supply} (check : FixedChecks s)
    (tests : BookTests (Dated.kernel s)) : Sound bookKernel pooled :=
  pooledOfLive (liveOfFixed check) tests

theorem jointOfFixed {s : Dated.Supply} (check : FixedChecks s)
    (tests : BookTests (Dated.kernel s)) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 :=
  joint_of_kernel pooledPos pooledDom (scheduleOfFixed check tests) bookCertified

#print axioms FixedCase.source
#print axioms liveOfFixed
#print axioms scheduleOfFixed
#print axioms jointOfFixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
