import Uniform2754ChainPrefixProofLastPage
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed.Badges

def raise (t : ℕ) := if t=0 then 0 else 2
def boost (w : Window) : Window :=
  {w with tx := raise w.tx,ty := raise w.ty,tz := raise w.tz}

theorem larger {a b t : ℕ} {g : Fin n → Status} (h : coveredBy b g a t) :
    coveredBy b g a (raise t) := by
  intro j hj
  apply (h j hj).trans
  by_cases ht : t=0 <;> by_cases ho : t=1 <;> simp [budget,raise,ht,ho]

theorem raised {b : ℕ} {g : Fin n → Status} {w : Window} (h : Tracks b g w) :
    Tracks b g (boost w) := by
  have cap (t) : raise t ≤ 2 := by unfold raise; split <;> decide
  exact ⟨h.reach,h.k,h.x,h.y,h.z,larger h.tx,larger h.ty,larger h.tz,cap _,cap _,cap _,h.size⟩

@[simp] theorem idem (t : ℕ) : raise (raise t) = raise t := by simp [raise]
@[simp] theorem twice (w : Window) : boost (boost w) = boost w := by simp [boost]
@[simp] theorem center (w : Window) : (boost w).k = w.k := rfl

theorem step (w : Window) (n a i t : ℕ) :
    boost (move (boost w) n a i t) = boost (move w n a i t) := by
  simp only [boost,move,idem]
  by_cases h : min w.y (n-w.x-a) = 0 <;> simp only [h,↓reduceIte,idem]

theorem same (u a n : ℕ) (w : Window) (i j : Bool) (Q : Scalar) :
    localPrice u a n (boost w) i j (fun i j w => Q i j (boost w)) =
    localPrice u a n w i j (fun i j w => Q i j (boost w)) := by
  funext e l
  simp only [localPrice,wholeRow,center,step]

open Fine
theorem groupLe (a t r : ℕ) : Below (Fine.group a t r) (Fine.group a (raise t) r) := by
  cases r with
  | zero => exact fun _ _ _ _ => le_rfl
  | succ r =>
    have q : Fine.quoteRate a t (budget t) ≤ Fine.quoteRate a (raise t) (budget (raise t)) := by
      by_cases h : t=0
      · subst t;exact le_rfl
      by_cases ht : t=1
      · subst t;by_cases x : a=2 <;> by_cases y : a=3 <;> norm_num [Prod.mk_le_mk,budget,raise,Fine.quoteRate,x,y]
      simp [Fine.quoteRate,raise,budget,h,ht]
    have s := Fine.groupSafe a t (r+1)
    simp only [Fine.group,stack] at s ⊢
    exact push (s _ (by simp)) q (fun z hz => s z (List.mem_cons_of_mem _ hz))
      (fun _ _ _ _ => le_rfl)

theorem gridLe (n u b : ℕ) (w : Window) : Below (Fine.grid n u b w) (Fine.grid n u b (boost w)) := by
  let L := List.replicate (n-w.k-w.x-w.y-w.z) (startRate u b,startRate u b)
  have s : Safe L := by
    intro p hp
    rw [(List.mem_replicate.mp hp).2]
    have h : 0 ≤ startRate u b := by unfold startRate;positivity
    exact ⟨h,h⟩
  have z := attach (Fine.groupSafe 3 w.tz w.z) s (groupLe 3 w.tz w.z)
    (show Below L L from fun _ _ _ _ => le_rfl)
  refine attach (Fine.groupSafe 2 w.ty w.y) ?_ (groupLe 2 w.ty w.y) z
  intro p hp
  exact (List.mem_append.mp hp).elim (Fine.groupSafe _ _ _ p) (s p)

#print axioms gridLe
#print axioms same
end Mixed.Badges

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
