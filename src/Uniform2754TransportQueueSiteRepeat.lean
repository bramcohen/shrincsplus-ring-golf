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

theorem same_offers {s : State} (h : Transfer T U base j s) {z : State} (vz : z.Valid)
    (hz : z.history ⊆ s.history) (vs : s.Valid) :
    offers T base j z = offers U base j z := by
  apply List.map_congr_left
  intro p hp
  exact (h.offer vs (hz ((vz.offers p).mpr hp))).symm

theorem same_attempt (r : Rule) (h : Transfer T U base j (outcome T base j r)) :
    outcome U base j r = outcome T base j r ∧
    offers U base j (outcome U base j r) = offers T base j (outcome T base j r) ∧
    ((everywhere.chains U base j).Clean (outcome U base j r) ↔
      (everywhere.chains T base j).Clean (outcome T base j r)) := by
  have vs : (outcome T base j r).Valid := Chains.run_valid _ _ _
  have eq : outcome U base j r = outcome T base j r := by
    refine h.replay (r.stop T base j) (r.stop U base j) ?_ r.fuel start State.initial rfl
    intro z vz hz
    exact congrArg (r.halt z) (same_offers T U base j h vz hz vs)
  rw [eq]
  exact ⟨rfl,(same_offers T U base j h vs (List.Subset.refl _) vs).symm,
    (h.clean_iff _ vs (List.Subset.refl _)).symm⟩

theorem extends_walk (t : Chains) (stop : State → Bool) (fuel : ℕ) (z : State) :
    ∃ l, Full j (t.walk stop fuel z) = Full j z ++ l := by
  induction fuel generalizing z with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ n ih =>
    rw [Chains.walk]
    split
    · exact ⟨[],(List.append_nil _).symm⟩
    split
    · exact ⟨[],(List.append_nil _).symm⟩
    · rename_i r hr
      have e : Full j (z.apply r) = Full j z ++ everywhere.expand j r := by
        cases r <;> simp [Full,issued,State.apply]
      dsimp only
      split
      · obtain ⟨l,hl⟩ := ih (z.apply r)
        exact ⟨_,by rw [hl,e,List.append_assoc]⟩
      · exact ⟨_,e⟩

theorem after_step (t : Chains) (stop : State → Bool) (n : ℕ) (z : State) :
    ∃ l, Full j (if t.Clean z then t.walk stop n z else z) = Full j z ++ l := by
  split
  · exact extends_walk j t stop n z
  · exact ⟨[],(List.append_nil _).symm⟩

/-- A cut through the middle of a chain need not justify its duplicate decision.
Only complete events before the cut are compared. -/
theorem same_take (r : Rule) (count n : ℕ) (z : State) (v : z.Valid)
    (enough : ∀ y, Full j y ⊆
      (Full j ((everywhere.chains T base j).walk (r.stop T base j) n z)).take count →
      Transfer T U base j y) :
    (Full j ((everywhere.chains U base j).walk (r.stop U base j) n z)).take count =
    (Full j ((everywhere.chains T base j).walk (r.stop T base j) n z)).take count := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,hl⟩ := extends_walk j (everywhere.chains T base j) (r.stop T base j) (n+1) z
    by_cases done : count ≤ (Full j z).length
    · obtain ⟨m,hm⟩ := extends_walk j (everywhere.chains U base j) (r.stop U base j) (n+1) z
      rw [hl,hm,List.take_append_of_le_length done,List.take_append_of_le_length done]
    have sub (ys xs : Tape) (eq : ys = xs ++ l) (h : xs.length ≤ count) : xs ⊆ ys.take count := by
      rw [eq]
      simpa using List.take_subset_take_left (xs ++ l) h
    have tr := enough z (sub _ _ hl (by omega))
    have same : r.stop T base j z = r.stop U base j z :=
      congrArg (r.halt z) (same_offers T U base j tr v (List.Subset.refl _) v)
    rw [Chains.walk,same] at enough
    rw [Chains.walk,Chains.walk,same]
    by_cases stop : r.stop U base j z = true
    · simp only [if_pos stop]
    simp only [if_neg stop] at enough ⊢
    cases e : z.next with
    | none => rfl
    | some ev =>
      simp only [e] at enough
      simp only
      have vr := z.next_valid v e
      obtain ⟨lt,ht⟩ := after_step j (everywhere.chains T base j) (r.stop T base j) n (z.apply ev)
      by_cases cut : count ≤ (Full j (z.apply ev)).length
      · obtain ⟨lu,hu⟩ := after_step j (everywhere.chains U base j) (r.stop U base j) n (z.apply ev)
        rw [ht,hu,List.take_append_of_le_length cut,List.take_append_of_le_length cut]
      have nextTr := enough (z.apply ev) (by
        rw [ht]
        simpa using List.take_subset_take_left (Full j (z.apply ev) ++ lt)
          (show (Full j (z.apply ev)).length ≤ count by omega))
      simp only [nextTr.clean_iff _ vr (List.Subset.refl _)] at enough ⊢
      split
      · rename_i good
        rw [if_pos good] at enough
        exact ih _ vr enough
      · rfl
#print axioms same_take
#print axioms same_attempt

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

def Stable : Prop :=
  f.prefixReads U base = f.prefixReads T base ∧
  (f.limit = none →
    outcome U base f.loc f.rule = outcome T base f.loc f.rule ∧
    offers U base f.loc (outcome U base f.loc f.rule) =
      offers T base f.loc (outcome T base f.loc f.rule) ∧
    ((everywhere.chains U base f.loc).Clean (outcome U base f.loc f.rule) ↔
      (everywhere.chains T base f.loc).Clean (outcome T base f.loc f.rule)))

theorem stable_of (enough : ∀ y, Full f.loc y ⊆ f.prefixReads T base →
    Transfer T U base f.loc y) : f.Stable T U base := by
  have hnone (e : f.limit = none) :=
    same_attempt T U base f.loc f.rule
      (enough (outcome T base f.loc f.rule) (by simp [prefixReads,full,e]))
  refine ⟨?_,hnone⟩
  cases e : f.limit with
  | none => simp [prefixReads,full,e,(hnone e).1]
  | some n =>
    simp only [prefixReads,e,Option.getD_some] at enough ⊢
    exact same_take T U base f.loc f.rule n f.rule.fuel start State.initial enough

end Visit
end
end Uniform2754.Menu.Transport.QueueSite.Layout
