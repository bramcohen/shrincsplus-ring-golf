import Alias29ExternalSet
import Alias29ExternalEvent
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
def event (xs : List Answer) (y : Answer) :=
  Event.onSet (Census.tier (read y).1) (gathered xs (read y).1) (read y).2
theorem event_mono (xs ys : List Answer) (y : Answer) (h : ∀ x ∈ xs, x ∈ ys)
    (a : event xs y) : event ys y := by
  apply Event.set_mono _ _ _ a
  exact fun z ⟨t,m,e⟩ => ⟨t,h t m,e⟩

structure Key where
  m : Mask (Fin 512)
  t : Carry
  oth : ProbComp Bool
  other : expectedValue oth (fun b => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind (b = true)) ≤
    ENNReal.ofReal (Alt131.c:ℝ)
def Key.model (u : Key) : Model := ⟨u.m,u.t,u.oth,event,event_mono,u.other⟩

def volume (k : Fin 3) (S : Set Ticket) :=
  umean Ticket (fun x => if Event.onSet k S x then (1:ℚ) else 0)
def share (k : Fin 3) {n : ℕ} (H : Bucket n) :=
  umean Ticket (fun x => if Event.covered k H x then (1:ℚ) else 0)

theorem share_eq (k : Fin 3) {n : ℕ} (H : Bucket n) :
    share k H = volume k (members H) := by
  simp only [share,volume,members,Event.set_eq]

def score (u : Key) (xs : List Answer) (j : Place) :=
  odds u.m * u.m.law.wt j * volume (Census.tier j) (gathered xs j)

theorem fresh (u : Key) (xs : List Answer) :
    price u.model.game xs = max Alt131.c (∑ j, score u xs j) := by
  let f := fun j x => if Event.onSet (Census.tier j) (gathered xs j) x then (1:ℚ) else 0
  have hf (j x) : 0 ≤ f j x := by unfold f;split <;> norm_num
  have h : chance (dist u.m u.t) (event xs) = Load.conditionalDraw u.m u.t f := by
    obtain ⟨lo,_,e⟩ := chance_ok (dist u.m u.t) (event xs)
    have pos' : 0 ≤ Load.conditionalDraw u.m u.t f := by
      rw [draw_eq]
      exact sum_nonneg fun j _ => mul_nonneg (u.m.law.pos j) (umean_nonneg (hf j))
    apply Rat.cast_injective (α:=ℝ)
    apply (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr lo) (Rat.cast_nonneg.mpr pos')).mp
    rw [e,←law_draw u.m u.t f hf]
    apply congrArg (expectedValue _)
    funext x
    by_cases v : event xs x
    · rw [ind_of v]
      unfold event at v
      simp only [f,if_pos v,Rat.cast_one,ENNReal.ofReal_one]
    · rw [ind_of_not v]
      unfold event at v
      simp only [f,if_neg v,Rat.cast_zero,ENNReal.ofReal_zero]
  change max Alt131.c (chance (pass u.m u.t) (· = true)*chance (dist u.m u.t) (event xs)) = _
  rw [pass_prob,h,draw_eq,Law.ev,mul_sum]
  simp only [score,volume,f,mul_assoc]

theorem price_batch (u : Key) (xs : List Answer) (j : Place) :
    score u xs j = collect (fun _ H => odds u.m * u.m.law.wt j * share (Census.tier j) (H j))
      xs (fun _ => 0) default := by
  simp only [share_eq]
  exact (collect_start j (fun S => odds u.m * u.m.law.wt j * volume (Census.tier j) S) xs).symm
#print axioms fresh
#print axioms price_batch
end
end Short2755.Primary.RootGame.Alias29.External
