import Uniform2754LatePrefixDecode
import Uniform2754LatePrefixLegal

/-! Only the lanes still active at the last check are required to
replay the absence of direct service. Their exits freeze the last bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open RankMask Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {a : Schedule n j} {b y : Bucket n} {own i : Fin n}

theorem replay_obs (hj : j < 44) (s : ∀ i, Exit k x b a own i)
    (ok : ∀ t, selected k x b t.val (a t))
    (hy : history (recorded hj s).H y) : Observations k x y a := by
  constructor
  · intro t i e
    have h := ok t
    rw [e,selected] at h
    have fr := (s i).hasLog (.single t true e) (y:=y i) (hy i)
    exact (fr.1 _ le_rfl).trans h.1
  · intro t i e
    have h := ok t
    rw [e,selected] at h
    have fr := (s i).hasLog (.single t false e) (y:=y i) (hy i)
    constructor
    · unfold Sibling
      rw [fr.1 t.val (by omega),fr.2.1 t.val (by omega)]
      exact h.1
    · rw [fr.2.2]
      exact h.2 rfl
  · intro t p e z
    have h := ok t
    rw [e,selected] at h
    have fr := (s (p z)).hasLog (.double t p z e rfl) (y:=y (p z)) (hy (p z))
    rw [fr.1 (t.val+1) (by omega)]
    exact ⟨fun eq => h.1 (.inl ⟨p z,eq⟩),h.2 z⟩

theorem seen_freezes {z : Exit k x b a own i}
    (endAt : stopped k x a i (b i) z.stopAt) (e : z.H (y i))
    {u : ℕ} (lt : u ≤ j)
    (obs : live (together k x (y i)) (Logged a i) u) :
    frozen k (u+1) (b i) (y i) := by
  obtain ⟨lo,_,_,last⟩ := replayStop z endAt e
  have bound (v : ℕ) (h : Logged a i v) := ((anchorSpec a i).2.1 v h).trans lo
  have up : u+1 ≤ z.stopAt := last_seen last bound (Nat.succ_le_succ lt) (.inl obs)
  have shrink {t : ℕ} (le : u+1 ≤ t) (h : frozen k t (b i) (y i)) :
      frozen k (u+1) (b i) (y i) :=
    ⟨fun v hv => h.1 _ (hv.trans le),fun v hv => h.2.1 _ (hv.trans_le le),h.2.2⟩
  cases z with
  | unused off clear => simp [Exit.stopAt] at up
  | follow same => exact shrink up e
  | gone r d ok latest => exact shrink up e

theorem live_copy (a : Schedule n j) (t : ℕ)
    (mem : i ∈ active k x y (reduceAt k x y a) t) :
    live (together k x (y i)) (Logged a i) t := by
  obtain ⟨obs,c⟩ := (mem_filter.mp mem).2
  exact ⟨(erase_seen a (central k x y) (Logged a) (logs_eq a) i t).mpr obs,c⟩

theorem no_last_send (h : prior k j x b) (same : together k x (b i) j) :
    Event.digits (b i) j < Event.digits x j := by
  have child := noLast h same
  unfold together at child same
  rw [Path.follows,Path.follows,same] at child
  have eq := stepChoice child
  apply lt_of_not_ge
  intro pass
  apply h.2.1
  right
  refine ⟨i,?_,pass⟩
  change Alias29.step ((Event.path k (b i)).site j) (!((Event.path k (b i)).dir j)) = _
  rw [same,eq]
  rfl

theorem replay_calendar (h : prior k j x b) (s : ∀ i, Exit k x b a own i)
    (ok : ∀ t, selected k x b t.val (a t))
    (ends : ∀ i, stopped k x a i (b i) (s i).stopAt)
    (hy : history (recorded h.1 s).H y) :
    (calendar k x y (reduceAt k x y a)).tests.ok (vectorOf x) (vectorOf ∘ y) := by
  refine (replay_obs h.1 s ok hy).rank_ok (logs_eq a) ?_
  intro i mem
  have liveAt := live_copy a j (k:=k) (x:=x) (y:=y) mem
  have fr := seen_freezes (y:=y) (z:=s i) (ends i) (hy i) le_rfl liveAt
  rw [fr.2.2]
  exact no_last_send (i:=i) h ((fr.1 j (by omega)).symm.trans liveAt.2)

theorem replay_legal (h : prior k j x b) (s : ∀ i, Exit k x b a own i)
    (ok : ∀ t, selected k x b t.val (a t))
    (ends : ∀ i, stopped k x a i (b i) (s i).stopAt)
    (hy : history (recorded h.1 s).H y) :
    Legal k x y (reduceAt k x y a) := by
  refine (replay_obs h.1 s ok hy).legal (logs_eq a) rfl ?_ ?_
  · intro t p e i mem
    have sel := ok t
    rw [e,selected] at sel
    have liveAt := live_copy a t.val (k:=k) (x:=x) (y:=y) mem
    have fr := seen_freezes (y:=y) (z:=s i) (ends i) (hy i) t.isLt.le liveAt
    have same := (fr.1 t.val (by omega)).symm.trans liveAt.2
    change (Event.path k (y i)).site (t.val+1) = _
    rw [fr.1 _ le_rfl,Path.follows,Path.follows,same]
    by_cases eq : (Event.path k (b i)).dir t.val = (Event.path k x).dir t.val
    · rw [eq]
    have diff : (Event.path k (b i)).dir t.val = !((Event.path k x).dir t.val) := by
      revert eq
      cases (Event.path k (b i)).dir t.val <;> cases (Event.path k x).dir t.val <;> decide
    exfalso
    apply sel.1
    left
    refine ⟨i,?_⟩
    change (Event.path k (b i)).site (t.val+1) = Sibling (Event.path k x) t.val
    rw [Path.follows,diff,same]
    rfl
  · intro i mem
    have liveAt := live_copy a j (k:=k) (x:=x) (y:=y) mem
    have fr := seen_freezes (y:=y) (z:=s i) (ends i) (hy i) le_rfl liveAt
    exact (fr.1 _ le_rfl).trans (noLast (i:=i) h ((fr.1 j (by omega)).symm.trans liveAt.2))

#print axioms replay_legal
#print axioms replay_calendar
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
