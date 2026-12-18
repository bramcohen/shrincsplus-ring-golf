import RootGainRate
import RootGainTune
namespace Short2755.Primary.RootGame.Gain
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Grid.Join.CoverageSplit.RootInactive (both pooled kept)
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

def limitAt (strict : Bool) (w : Row) := if strict then priceCap w else Flex.budget w
def goal (strict : Bool) : ℚ := if strict then aim else ordinary
def test (strict : Bool) (w : Row) (plan : Ledger.Combined.Plan) (z : ℚ) : Prop :=
  Ledger.Combined.weighted w (fun j => min (Ledger.Combined.routeMean j) (Ledger.Combined.cutMean j)) +
    (kept w id + 1/10^9) + z ≤ RootInactive.room w ∧
  Ledger.Combined.weighted w (fun j => Ledger.Combined.limit j plan) +
    (kept w price + 1/10^9) + z ≤ limitAt strict w

theorem step {I : Type} [Fintype I] {q : ℕ} {a : Trial I q} {p : ℚ} {w : Row}
    {r : Raw} (hw : w ∈ tightTable) (lo : w.lo ≤ q) (hi : q ≤ w.hi)
    (strict : Bool) (h : Link a p w r) (bd : Flex.Bounds w r)
    (hp : Flex.payAll r ≤ limitAt strict w) : p ≤ q*(goal strict/2^127) := by
  have ok := checked .equal w hw
  have ready := Flex.ready hw bd
  have mean := meanBound _ _ _ _ h.moment _ ready
  have calcRate : ∃ v : ℚ, a.tape.cost q ≤ q*v ∧ 3*Alt131.c ≤ 5*v ∧
      Primary.allowance * bill w v ≤ goal strict/2^127 := by
    cases strict with
    | false => exact ⟨_,a.tape.strong ok lo ready mean,ok.2.2.2.2.2.2.2.2.1,standard w hw⟩
    | true =>
      obtain ⟨_,nn,small,ar,weak,final⟩ := validRows w hw
      refine ⟨rate w (priceCap w),?_,weak,final⟩
      apply strongAt a.tape ok.1 lo _ nn small ar
      unfold hazard
      rw [sub_add_cancel]
      exact mean.trans (Flex.saved hw bd hp)
  obtain ⟨v,st,wk,co⟩ := calcRate
  have hm : a.tape.ev (main a) ≤ tier*(q*v)+2/2^160 := by
    have weak := mul_le_mul_of_nonneg_left a.weakMean (Nat.cast_nonneg q)
    have b := mul_le_mul_of_nonneg_left wk (Nat.cast_nonneg q : 0 ≤ (q:ℚ))
    unfold main
    rw [add,add,mul,mul]
    unfold Tape.cost at st
    unfold tier
    linarith only [st,weak,b,a.deadMean]
  have he : a.tape.ev (terminalCost a.count.n w a.earlyScore) ≤ q*early131 (tune w) :=
    a.count.bound (tuned w hw) _ h.earlySecond lo hi
  obtain ⟨y,f,out,residual,hf,hu,hr,ho,hs⟩ := h.reduction
  rw [quotient] at hu
  apply (viaRectangle y f hf hu (hr.trans ((mono a.tape.toLaw ho).trans
    (average a (w:=w) hs)))).trans
  calc
    _ ≤ Primary.allowance*(q*bill w v) :=
      mul_le_mul_of_nonneg_left (composeAt ok.1 lo hm he) (by unfold Primary.allowance; positivity)
    _ = q*(Primary.allowance*bill w v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left co (by positivity)

theorem finishAt (strict : Bool) (q : ℕ) (lo : 761376 ≤ q) (hi : q ≤ 2^127) (p : ℚ)
    (plan : Row → Ledger.Combined.Plan) (z : Row → ℚ)
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (num : ∀ w ∈ tightTable, test strict w (plan w) (z w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      ∃ (A B C : Type) (fa : Fintype A) (fb : Fintype B) (fc : Fintype C) (_db : DecidableEq B)
        (L : @Distinct.Layout B C fb fc) (a : @Trial A fa q) (x : B → A → ℚ) (other b : A → ℚ),
        Inputs L a p w (z w) x other b) :
    p ≤ q * (goal strict/2^127) := by
  obtain ⟨w,hw,l,h⟩ := tightCovered q lo hi
  obtain ⟨A,B,C,fa,fb,fc,db,L,a,x,other,b,t⟩ := game w hw l h
  have limit : limitAt strict w ≤ Flex.budget w := by
    cases strict
    · exact le_rfl
    · exact (validRows w hw).1
  have n := num w hw
  have old : bounded w (plan w) (z w) := ⟨n.1,n.2.trans limit⟩
  have link' := link (pos w hw) (bind hw (pos w hw) old t)
  have c := Ledger.Combined.compare w (plan w)
  have pay : both w price + z w ≤ limitAt strict w :=
    (add_le_add (add_le_add c.2 (RootInactive.cut w hw price
        (fun _ _ h => Flex.fullIncrement h))) le_rfl).trans n.2
  apply step hw l h strict link'
  · apply RootInactive.within w hw _ (pos w hw) _ (pay.trans limit)
    exact (add_le_add (add_le_add c.1 (RootInactive.cut w hw id
        (fun _ _ _ => le_rfl))) le_rfl).trans n.1
  · simp only [Flex.payAll,Shared.payAll,pooled,Raw.norm,normScalar,normSquare]
    rw [RootInactive.eqCost] at pay
    exact (add_right_comm _ _ _).le.trans pay
#print axioms finishAt
end
end Short2755.Primary.RootGame.Gain
