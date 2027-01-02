import Uniform2754TransportBottomDriverOuterServiceBill
namespace Uniform2754.Compiler.Tape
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
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
section
section
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
    (tag : Table → Tape (Q-2) → Prop)
def premium : ℚ := flag (tag U d ∨ alive c ss U d (Q-2) ≠ 1)
def bill (b : Table) : ℚ := (∑ i, price c ss d b U i) + premium c ss Q U d tag
structure SignalEvents : Prop where
  nn : ∀ T ∈ S, ∀ t, 0 ≤ fee T t
  positive : ∀ T ∈ S, 0 < f T → f T ≤ 1 ∧ Passed c ss Q sk oracle T
  outside : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W → ¬tag T t →
    fee T t < f W → OutsideOK c ss T t sk (oracle W)
  terminal : ∀ T ∈ S, ∀ t, ∀ W ∈ S, Coupled c ss T t W → ¬tag T t →
    fee T t < f W → Certified c ss Q sk oracle T t W → False
theorem inclusive (b : Table) (a : SignalEvents c ss Q sk oracle S f fee tag)
    (e : U ∈ S) (g : V ∈ S) (cp : Coupled c ss U d V) :
    f V ≤ loss c ss d b U + premium c ss Q U d tag + fee U d := by
  have lo := low_input c ss Q U d b
  have nn := a.nn U e d
  unfold premium flag
  by_cases good : f V ≤ fee U d
  · apply good.trans
    apply le_add_of_nonneg_left
    apply add_nonneg lo
    split <;> decide
  have high := lt_of_not_ge good
  obtain ⟨hi,win⟩ := a.positive V g (nn.trans_lt high)
  split
  · exact (hi.trans (le_add_of_nonneg_left lo)).trans (le_add_of_nonneg_right nn)
  rename_i neg
  have out := a.outside U e d V g cp (not_or.mp neg).1 high
  by_cases calm : quiet c ss U d b
  · exact (a.terminal U e d V g cp (not_or.mp neg).1 high
      (certify c ss Q sk oracle U d V (finish c ss Q sk oracle U d V b cp win calm out)
        (not_not.mp (not_or.mp neg).2))).elim
  unfold quiet at calm
  rw [not_not.mp calm,add_zero]
  exact hi.trans (le_add_of_nonneg_right nn)
end

variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (Q : ℕ)
    (sk : SecretKey) (oracle : Table → Hash)
    (U : Table) (d : Tape (Q-2)) (V : Table)

variable (S : Finset Table) (f : Table → ℚ) (fee : Table → Tape (Q-2) → ℚ)
    (tag : Table → Tape (Q-2) → Prop)
theorem signal_bound (b : Table) (a : SignalEvents c ss Q sk oracle S f fee tag)
    (op : Exchange.OpenOn S (fun T => assignment c ss T (Q-2))) :
    (∑ T ∈ S, f T) ≤ ∑ T ∈ S, (fair (Q-2)).ev
      (fun t => loss c ss t b T + premium c ss Q T t tag + fee T t) := by
  refine averageCompare S (fun T => assignment c ss T (Q-2)) op f
    (fun T t => loss c ss t b T + premium c ss Q T t tag + fee T t) ?_
  intro T e t W g same copied
  exact inclusive c ss Q sk oracle T t W S f fee tag b a e g ⟨same,copied⟩
theorem all_paid (b R : Table) (k : Mask)
    (a : SignalEvents c ss Q sk oracle (accepted R c ss k) f fee tag) :
    let A := accepted R c ss k
    (∑ T ∈ A, (f T - feeMean Q fee T)) ≤ ∑ T ∈ A, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) := by
  intro A
  have h := signal_bound c ss Q sk oracle A f fee tag b a (opened c ss R k (Q-2))
  rw [sum_sub_distrib,sub_le_iff_le_add]
  simp only [RootGame.add,sum_add_distrib] at h
  refine h.trans (add_le_add ?_ le_rfl)
  unfold bill
  simp only [RootGame.add,sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [←commuteEv,←commuteEv]
  apply RootGame.mono
  intro t
  exact recover A (loss c ss t b) (fun T => ∑ i, price c ss t b T i) (charge R c ss t b k)
end

variable (mask : Table → Table → Mask) (f side main : Table → ℚ) (Q : ℕ)
structure Witness (S : Finset Table) where
  sz : Sizes
  c : Common sz
  ss : Place → Spec sz
  b : Table
  sk : SecretKey
  oracle : Table → Hash
  fee : Table → Tape (Q-2) → ℚ
  tag : Table → Tape (Q-2) → Prop
  events : SignalEvents c ss Q sk oracle S f fee tag
  expenses : ∀ T ∈ S, feeMean Q fee T ≤ side T
  payment : ∀ T ∈ S, (fair (Q-2)).ev (fun t => bill c ss Q T t tag b) ≤ main T
def Witnessed :=
  ∀ R k, let S := chunk mask R k
    (∀ T ∈ S, f T - side T - main T ≤ 0) ∨
    ∃ w : Witness f side main Q S, accepted R w.c w.ss k = S
theorem expenseSum {X : Type} (S : Finset X) (f side main g h : X → ℚ)
    (a : ∀ T ∈ S, g T ≤ side T) (b : ∀ T ∈ S, h T ≤ main T)
    (t : (∑ T ∈ S, (f T - g T)) ≤ ∑ T ∈ S, h T) :
    (∑ T ∈ S, (f T - side T - main T)) ≤ 0 := by
  rw [sum_sub_distrib,sub_nonpos]
  exact (sum_le_sum (fun T hT => sub_le_sub_left (a T hT) (f T))).trans
    (t.trans (sum_le_sum b))
theorem individual (S : Finset Table) (w : Witness f side main Q S) (R : Table) (k : Mask)
    (eq : accepted R w.c w.ss k = S) :
    (∑ T ∈ S, (f T - side T - main T)) ≤ 0 := by
  rcases w with ⟨sz,c,ss,b,sk,oracle,fee,tag,a,expenses,payment⟩
  change accepted R c ss k = S at eq
  subst S
  have t := all_paid c ss Q sk oracle f fee tag b R k a
  exact expenseSum _ f side main (feeMean Q fee) (fun T => (fair (Q-2)).ev (fun t => bill c ss Q T t tag b)) expenses payment t
theorem priced (ok : Witnessed mask f side main Q) :
    (counting Table).ev f ≤ (counting Table).ev main + (counting Table).ev side := by
  have h : (counting Table).ev (fun T => f T - side T - main T) ≤ 0 := by
    apply total mask
    intro R k S
    rw [mul_zero]
    rcases ok R k with h | ⟨w,e⟩
    · exact sum_nonpos h
    exact individual f side main Q S w R k e
  rw [RootGame.sub,RootGame.sub,sub_nonpos,sub_le_iff_le_add] at h
  exact h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
