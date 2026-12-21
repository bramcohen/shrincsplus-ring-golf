import Uniform2754HighSourceOrderedEventOrdEarlySpans
import Uniform2754HighSourceOrderedEventOrdEarlyDecode
import Uniform2754HighSourceOrderedEventOrdEarlyBitLinks

/-! Check the incoming state, outgoing state and flag of each span
against the witness encoded by the generated labels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {R : ℕ → Slice} (B : Blocks R) (path : ℕ → Site)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {l : Table.Scope} {j : Option ℕ}

theorem state_at (w : B.Witness) (i : ↥days) (a : Fin (B.n i))
    (h : Skeleton.stateAt xs i.val.val a.val l j) :
    Scan.atState l (B.code (B.decodeAll path xs) w) j (w.2.2 i a) := by
  cases j with
  | none => simp [Skeleton.stateAt] at h
  | some k =>
    cases he : xs[k]? with
    | none => simp [Skeleton.stateAt,he] at h
    | some y =>
      cases y <;> simp [Skeleton.stateAt,he] at h
      obtain ⟨⟨rfl,rfl⟩,hl⟩ := h
      have hd : B.decodeAll path xs k = some (.state i a) := by
        rw [decodeAll,he]; exact B.decode_state path i a
      refine ⟨by simp [hl],?_⟩
      simp only [Scan.boundary,code,hd,encode]
      generalize w.2.2 i a = q
      fin_cases q <;> rfl

theorem flag_at (w : B.Witness) (t : ℕ) (x : Site)
    (h : Skeleton.isFlag xs t (pos path t x).val l j) :
    Gate.matchesBit l (B.code (B.decodeAll path xs) w) j (decide ((t,x) ∈ w.1)) := by
  cases j with
  | none => simp [Skeleton.isFlag] at h
  | some k =>
    cases he : xs[k]? with
    | none => simp [Skeleton.isFlag,he] at h
    | some y =>
      cases y <;> simp [Skeleton.isFlag,he] at h
      obtain ⟨⟨rfl,rfl⟩,hl⟩ := h
      exact ⟨by simp [hl],B.read_flag path w he⟩

theorem first_at (w : B.Witness) (i : ↥days) (a : Fin (B.n i+1))
    (h : (if a.val == 0 then j.isNone else Skeleton.stateAt xs i.val.val (a.val-1) l j) = true) :
    Scan.atState l (B.code (B.decodeAll path xs) w) j (Scan.before (w.2.2 i) 0 a) := by
  rw [Scan.before]
  split
  next he =>
    have hj : j = none := by simpa [he] using h
    simp [hj,Scan.atState,Scan.boundary]
  next he =>
    exact B.state_at path w i ⟨a.val-1,by omega⟩ (by simpa [he] using h)

theorem last_at (w : B.Witness) (i : ↥days) (a : Fin (B.n i+1))
    (h : (if a.val == B.n i then j.isNone else Skeleton.stateAt xs i.val.val a.val l j) = true) :
    Scan.atState l (B.code (B.decodeAll path xs) w) j (Scan.after (w.2.2 i) 0 a) := by
  rw [Scan.after]
  split
  next he =>
    exact B.state_at path w i ⟨a.val,he⟩ (by simpa [Nat.ne_of_lt he] using h)
  next he =>
    have hj : j = none := by simpa [show a.val = B.n i by omega] using h
    simp [hj,Scan.atState,Scan.boundary]

#print axioms first_at
#print axioms last_at
#print axioms flag_at
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
