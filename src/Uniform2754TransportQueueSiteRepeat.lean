import Uniform2754TransportQueueSiteFailure
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (T U : Table) (base : Base) (j : Location)
def offers (s : State) := s.top.examined.map (Transfer.offerValue T base j)
structure Rule where
 fuel : ℕ
 halt : State → List Label → Bool
def Rule.stop (r : Rule) (s : State) := r.halt s (offers T base j s)
def attempt (r : Rule) : Attempt := ⟨everywhere.chains T base j, r.stop T base j,r.fuel⟩
def outcome (r : Rule) := (attempt T base j r).final
structure Visit (w : Layout K) where
 loc : Location
 separate : w.outside loc
 rule : Rule
 limit : Option ℕ
namespace Visit
variable {w} (f : Visit w)
def full := Full f.loc (outcome T base f.loc f.rule)
def prefixReads := (f.full T base).take (f.limit.getD (f.full T base).length)
def stopped : Stopped w where
 pos := f.loc.1
 i := f.loc.2
 other k eq := f.separate k (Prod.ext (congrArg (@Prod.fst Position ℕ) eq)
  (Fin.ext (congrArg Prod.snd eq)))
 attempt := attempt T base f.loc f.rule
 count := f.limit.getD (f.full T base).length
theorem exact_reads : (f.stopped T base).reads w = f.prefixReads T base := by
 unfold Stopped.reads prefixReads full
 apply congrArg (List.take _)
 unfold Full issued
 rw [show ((f.stopped T base).layout w).expand () = everywhere.expand f.loc by
  funext e; cases e <;> rfl]
 rfl
end Visit
end
end Uniform2754.Menu.Transport.QueueSite.Layout
