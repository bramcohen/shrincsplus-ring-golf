import R9aSharedFailure2752

/-! See R9aFirstSuccess2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf OracleComp
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.PhysSelect (addrEq)
open Scan.TargetStages (visit)

variable {sk : SecretKey} {m : Message} {h : Hash} {pair : Node × Node}
    {mark : Mark} {p : Place} {retained : Place → Bool}
    {word : Nat → BitVec 256} {salt : Nat → Salt} {active : Nat → Prop}
    {T : Plan} {i : Nat}

def SoundFailures (sk : SecretKey) (m : Message) (h : Hash) (salt : Nat → Salt)
    (T : Plan) : Prop :=
  ∀ i f, T.failed i f → ∃ v, pick T.mark (T.word i) = some v ∧
    evalWithAnswerFn h (visit sk m (salt i) (T.word i) v) = Sum.inl f

theorem soundOn (rows : Indexed sk m mark h retained word salt active) :
    SoundFailures sk m h salt (planOn rows) :=
  fun _ _ bad => bad.2

theorem soundIndexed (rows : Indexed sk m mark h retained word salt (fun _ => True)) :
    SoundFailures sk m h salt (planOfIndexed rows) :=
  fun _ _ bad => bad

theorem missedFailure
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sound : SoundFailures sk m h salt T) (miss : T.scan.Missed i)
    (hit : pick T.mark (T.word i) = some p) :
    ∃ f, evalWithAnswerFn h (visit sk m (salt i) (T.word i) p) = Sum.inl f := by
  rcases miss p hit with ⟨l,paid⟩ | ⟨j,_,u,l,old,paid,same⟩
  · obtain ⟨v,atV,bad⟩ := sound i (Plan.stage l) paid
    have eq : v = p := Option.some.inj (atV.symm.trans hit)
    subst v
    exact ⟨_,bad⟩
  · obtain ⟨v,atV,bad⟩ := sound j (Plan.stage l) paid
    change pick T.mark (T.word j) = some u at old
    have eq : v = u := Option.some.inj (atV.symm.trans old)
    subst v
    have share : addrEq (Plan.stage l) p u := by
      change p ∈ Plan.address (Plan.stage l) u
      change Plan.address (Plan.stage l) u = Plan.address (Plan.stage l) p at same
      rw [same]
      change addrEq (Plan.stage l) p p
      cases Plan.stage l <;> rfl
    exact ⟨_,sharedFailure root old hit bad share (salt i)⟩

theorem firstSuccess
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sound : SoundFailures sk m h salt T)
    (live : ∀ v, T.retained v = true → successful sk m T.mark h v = true)
    (past : ∀ j < i, T.scan.Missed j)
    (hit : pick T.mark (T.word i) = some p) (kept : T.retained p = true) :
    evalWithAnswerFn h (visit sk m (salt i) (T.word i) p) = Sum.inr () ∧
    ∀ j < i, ∀ q, pick T.mark (T.word j) = some q →
      ∃ f, evalWithAnswerFn h (visit sk m (salt j) (T.word j) q) = Sum.inl f :=
  ⟨(successful_iff (m := m) root (salt i) hit).mp (live p kept),
    fun j lt _ pickJ => missedFailure root sound (past j lt) pickJ⟩

theorem cellsThrough {U : Plan}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (sound : SoundFailures sk m h salt T)
    (past : ∀ j < i, T.scan.Missed j)
    (hit : pick T.mark (T.word i) = some p) (kept : T.retained p = true)
    (tag : U.mark = T.mark) (words : U.word = T.word)
    (subset : ∀ v, U.retained v = true → successful sk m T.mark h v = true)
    (also : U.retained p = true) :
    ∀ j ≤ i, U.scan.cell j = T.scan.cell j := by
  intro j le
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst j
    simp only [Alias29.U2752.SignerLog.Reader.Scan.cell,Plan.scan,tag,words,hit,Option.bind_some,kept,also]
  rw [T.scan.absent (past j lt)]
  cases pickJ : pick T.mark (T.word j) with
  | none => simp only [Alias29.U2752.SignerLog.Reader.Scan.cell,Plan.scan,tag,words,pickJ,Option.bind_none]
  | some q =>
    obtain ⟨f,bad⟩ := missedFailure root sound (past j lt) pickJ
    have off : U.retained q = false := by
      cases e : U.retained q with
      | false => rfl
      | true =>
        have win := (successful_iff (m := m) root (salt j) pickJ).mp (subset q e)
        cases bad.symm.trans win
    simp only [Alias29.U2752.SignerLog.Reader.Scan.cell,Plan.scan,tag,words,pickJ,Option.bind_some,off,Bool.false_eq_true,if_false]

theorem indexedPrefix
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (rows : Indexed sk m mark h retained word salt active)
    (past : ∀ j < i, (planOn rows).scan.Missed j)
    (hit : pick mark (word i) = some p) (kept : retained p = true) :
    evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inr () ∧
    (∀ j < i, ∀ q, pick mark (word j) = some q →
      ∃ f, evalWithAnswerFn h (visit sk m (salt j) (word j) q) = Sum.inl f) ∧
    ∀ j ≤ i, (maximalPlan m mark root word salt).scan.cell j = (planOn rows).scan.cell j := by
  have live : ∀ v, retained v = true → successful sk m mark h v = true :=
    fun v hv => successfulWitness.mpr (rows.witness v hv)
  obtain ⟨win,early⟩ := firstSuccess (p := p) root (soundOn rows) live past hit kept
  exact ⟨win,early,cellsThrough (p := p) (U := maximalPlan m mark root word salt)
    root (soundOn rows) past hit kept rfl rfl (fun _ yes => yes) (live p kept)⟩

#print axioms SoundFailures

#print axioms soundOn
#print axioms soundIndexed
#print axioms missedFailure
#print axioms firstSuccess
#print axioms cellsThrough
#print axioms indexedPrefix
end Alias29.U2752.SignerLog.Reader.Replay
end
