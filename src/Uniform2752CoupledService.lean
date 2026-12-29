import Uniform2752CoupledExchange
import Uniform2752PlayerPathCases

/-! The coupled destination of Uniform2754WorkerThreeDeepRead.md §§3.2–3.3 and the `Coupled`
input of `Uniform2752PlayerPathCases`.

A service family `p0 : Tape → Service` answers the free set `N0` from the tape:
`withTape p0 N0 d` answers an ask in `N0` at history `es` with `d es.length`.  `N0` is the
service's free set and does not depend on σ.  The genuine addresses are removed from it,
`N = N0 \ Gen sk`, so they keep their installed words in the destination.

* Run lemmas: the history at step `i` has length `i` while the run is live (`len_eq`).  It
  grows by prepending (`hist_suffix`).  After a read of `q`, `q` is cached (`cached_after`).
* `sched`: the first reads of `N` on the run of `withTape p0 N0 d` form an `Adaptive`
  schedule.  `distinct` comes from the cache.  `pre` comes from the named input `Uses`
  (Replay law §6 properties 1–2): answers, signs and grants at `es` read the tape only at
  indices `≤ es.length`.
* `coupled`: for `h = destFull sched T d` (Replay law §6 exchange), `Coupled` holds, given
  the named input `OffN`.  `OffN` is the §3.2 rules off the free set: a common first read
  outside `N0`, not genuine and with no input event, gets the original table word.
* The law: `Alias29.U2752.Coupled.sum_transfer (sched ...)` says that the exchange preserves the uniform
  law of the free cells and the tape (Replay law (5)).
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)


variable {sz : Sizes} {K : Type}

abbrev Tp (n : ℕ) := Fin n → BitVec 256

/-! ### Run lemmas -/

section Run
variable (p : Service sz (K × Coord)) (t : Raw sz Bool) (x : K × Coord → Label)

def live (z : RunState sz (K × Coord)) : Prop := ∀ a, z.1.1 ≠ Raw.done a

theorem step_done (z : RunState sz (K × Coord)) (a : Bool) (e : z.1.1 = Raw.done a) :
    ((p.machine t).step x z).1 = z.1 := by
  obtain ⟨⟨s, es⟩, rel⟩ := z
  simp only at e
  subst e
  rfl

theorem step_live (z : RunState sz (K × Coord)) (l : live z) :
    ∃ ev, ((p.machine t).step x z).1.2 = ev :: z.1.2 := by
  obtain ⟨⟨s, es⟩, rel⟩ := z
  cases s with
  | done a => exact absurd rfl (l a)
  | ask q k => exact ⟨_, rfl⟩
  | sign m k => exact ⟨_, rfl⟩

theorem len_eq (i : ℕ) (l : live (Run p t x i)) : (Run p t x i).1.2.length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have li : live (Run p t x i) := by
      intro a e
      apply l a
      change ((p.machine t).step x (Run p t x i)).1.1 = _
      rw [step_done p t x _ a e, e]
    obtain ⟨ev, e⟩ := step_live p t x _ li
    change ((p.machine t).step x (Run p t x i)).1.2.length = i + 1
    rw [e, List.length_cons, ih li]

theorem len_le (i : ℕ) : (Run p t x i).1.2.length ≤ i := by
  induction i with
  | zero => exact le_refl 0
  | succ i ih =>
    change ((p.machine t).step x (Run p t x i)).1.2.length ≤ i + 1
    by_cases l : live (Run p t x i)
    · obtain ⟨ev, e⟩ := step_live p t x _ l
      rw [e, List.length_cons]
      omega
    · unfold live at l
      push Not at l
      obtain ⟨a, e⟩ := l
      rw [step_done p t x _ a e]
      omega

theorem hist_suffix (j : ℕ) : ∀ m, ∃ l, (Run p t x (j + m)).1.2 = l ++ (Run p t x j).1.2 := by
  intro m
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    obtain ⟨l, e⟩ := ih
    change ∃ l', ((p.machine t).step x (Run p t x (j + m))).1.2 = l' ++ _
    by_cases lv : live (Run p t x (j + m))
    · obtain ⟨ev, e2⟩ := step_live p t x _ lv
      exact ⟨ev :: l, by rw [e2, e]; rfl⟩
    · unfold live at lv
      push Not at lv
      obtain ⟨a, ea⟩ := lv
      rw [step_done p t x _ a ea]
      exact ⟨l, e⟩

end Run

theorem cached_after (q : Query) (r : BitVec 256) (es : History sz) :
    ∀ l : History sz, cached q (l ++ Event.read q r :: es) ≠ none := by
  intro l
  induction l with
  | nil => simp [cached]
  | cons ev l ih =>
    cases ev with
    | issue m v => simpa [cached] using ih
    | read j v =>
      simp only [List.cons_append, cached]
      split
      · simp
      · exact ih

/-! ### The service family and the schedule -/

/-- The service `p0 d` with the free set answered from the tape. -/
def withTape {n : ℕ} (p0 : Tp n → Service sz (K × Coord)) (N0 : Finset Query) (d : Tp n) :
    Service sz (K × Coord) where
  grant := (p0 d).grant
  sign := (p0 d).sign
  answer es q v := if h : q ∈ N0 ∧ es.length < n then d ⟨es.length, h.2⟩ else (p0 d).answer es q v

/-- **Named input** (Uniform2754WorkerThreeReplayLaw.md §6, properties 1–2): the service at
history `es` reads the tape only at indices up to `es.length`. -/
def Uses {n : ℕ} (p0 : Tp n → Service sz (K × Coord)) : Prop :=
  ∀ d₁ d₂ : Tp n, ∀ es : History sz, (∀ i : Fin n, i.val ≤ es.length → d₁ i = d₂ i) →
    (p0 d₁).grant es = (p0 d₂).grant es ∧ (p0 d₁).sign es = (p0 d₂).sign es ∧
      (p0 d₁).answer es = (p0 d₂).answer es

variable {n : ℕ} (p0 : Tp n → Service sz (K × Coord)) (N0 : Finset Query)
  (t : Raw sz Bool) (x : K × Coord → Label) (sk : SecretKey)

theorem uses_withTape (u : Uses p0) : Uses (withTape p0 N0) := by
  intro d₁ d₂ es a
  obtain ⟨g, s, an⟩ := u d₁ d₂ es a
  refine ⟨g, s, ?_⟩
  funext q v
  simp only [withTape]
  split
  · next h => exact a _ (le_refl _)
  · rw [an]

theorem step_agree (p₁ p₂ : Service sz (K × Coord)) (z : RunState sz (K × Coord))
    (g : p₁.grant z.1.2 = p₂.grant z.1.2) (s : p₁.sign z.1.2 = p₂.sign z.1.2)
    (a : p₁.answer z.1.2 = p₂.answer z.1.2) :
    (p₁.machine t).step x z = (p₂.machine t).step x z := by
  obtain ⟨⟨r, es⟩, rel⟩ := z
  simp only at g s a
  cases r with
  | done b => rfl
  | ask q k =>
    have hm : (p₁.machine t).merge ((Raw.ask q k, es), rel) =
        (p₂.machine t).merge ((Raw.ask q k, es), rel) := rfl
    show (p₁.next (Raw.ask q k, es) (PublicRun.visible x ((p₁.machine t).merge _)),
        (p₁.machine t).merge _) =
      (p₂.next (Raw.ask q k, es) (PublicRun.visible x ((p₂.machine t).merge _)),
        (p₂.machine t).merge _)
    rw [← hm]
    show ((k ((cached q es).getD (p₁.answer es q _)),
        Event.read q ((cached q es).getD (p₁.answer es q _)) :: es), _) =
      ((k ((cached q es).getD (p₂.answer es q _)),
        Event.read q ((cached q es).getD (p₂.answer es q _)) :: es), _)
    rw [a]
  | sign m k =>
    have hm : (p₁.machine t).merge ((Raw.sign m k, es), rel) =
        (p₂.machine t).merge ((Raw.sign m k, es), rel) := by
      funext i
      show (rel i || p₁.grant es m i) = (rel i || p₂.grant es m i)
      rw [g]
    show (p₁.next (Raw.sign m k, es) (PublicRun.visible x ((p₁.machine t).merge _)),
        (p₁.machine t).merge _) =
      (p₂.next (Raw.sign m k, es) (PublicRun.visible x ((p₂.machine t).merge _)),
        (p₂.machine t).merge _)
    rw [← hm]
    show ((k (p₁.sign es m _), Event.issue m (p₁.sign es m _) :: es), _) =
      ((k (p₂.sign es m _), Event.issue m (p₂.sign es m _) :: es), _)
    rw [s]

theorem run_agree (u : Uses p0) (d₁ d₂ : Tp n) (j : ℕ)
    (pre : ∀ i : Fin n, i.val < j → d₁ i = d₂ i) :
    ∀ m ≤ j, Run (withTape p0 N0 d₁) t x m = Run (withTape p0 N0 d₂) t x m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have e := ih (by omega)
    change ((withTape p0 N0 d₁).machine t).step x (Run (withTape p0 N0 d₁) t x m) =
      ((withTape p0 N0 d₂).machine t).step x (Run (withTape p0 N0 d₂) t x m)
    rw [e]
    have ln := len_le (withTape p0 N0 d₂) t x m
    obtain ⟨g, s, a⟩ := uses_withTape p0 N0 u d₁ d₂ (Run (withTape p0 N0 d₂) t x m).1.2
      (fun i hi => pre i (by omega))
    exact step_agree t x _ _ _ g s a

/-- The free set without the genuine addresses. -/
def Nfree : Finset Query := N0.filter (fun q => ¬ Gen sk q)

/-- The first read of a free cell at step `j`. -/
def firstAt (z : RunState sz (K × Coord)) : Option Query :=
  match z with
  | ((Raw.ask q _, es), _) => if q ∈ Nfree N0 sk ∧ cached q es = none then some q else none
  | _ => none

theorem firstAt_some {z : RunState sz (K × Coord)} {q : Query} (e : firstAt N0 sk z = some q) :
    ∃ k es rel, z = ((Raw.ask q k, es), rel) ∧ q ∈ Nfree N0 sk ∧ cached q es = none := by
  obtain ⟨⟨r, es⟩, rel⟩ := z
  cases r with
  | done a => simp [firstAt] at e
  | sign m k => simp [firstAt] at e
  | ask j k =>
    simp only [firstAt] at e
    split at e
    · next h =>
      cases e
      exact ⟨k, es, rel, rfl, h.1, h.2⟩
    · cases e

theorem first_cached {d : Tp n} {i j : ℕ} (hij : i < j) {q : Query}
    (ei : firstAt N0 sk (Run (withTape p0 N0 d) t x i) = some q) :
    cached q (Run (withTape p0 N0 d) t x j).1.2 ≠ none := by
  obtain ⟨k, es, rel, hz, -, -⟩ := firstAt_some N0 sk ei
  have h1 : (Run (withTape p0 N0 d) t x (i + 1)).1.2 =
      Event.read q ((cached q es).getD ((withTape p0 N0 d).answer es q
        (PublicRun.visible x (((withTape p0 N0 d).machine t).merge ((Raw.ask q k, es), rel))))) :: es := by
    change (((withTape p0 N0 d).machine t).step x (Run (withTape p0 N0 d) t x i)).1.2 = _
    rw [hz]
    rfl
  obtain ⟨l, el⟩ := hist_suffix (withTape p0 N0 d) t x (i + 1) (j - (i + 1))
  rw [show i + 1 + (j - (i + 1)) = j by omega, h1] at el
  rw [el]
  exact cached_after q _ es l

/-- The schedule of first free reads. -/
def sched (u : Uses p0) : Adaptive (A := BitVec 256) (Nfree N0 sk) n where
  k d j := firstAt N0 sk (Run (withTape p0 N0 d) t x j.val)
  pre d₁ d₂ j a := by
    rw [run_agree p0 N0 t x u d₁ d₂ j.val (fun i hi => a i hi) j.val (le_refl _)]
  inN d j q e := by
    obtain ⟨_, _, _, _, h, _⟩ := firstAt_some N0 sk e
    exact h
  distinct d i j q ei ej := by
    by_contra ne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with h | h
    · obtain ⟨_, _, _, hz, _, c⟩ := firstAt_some N0 sk ej
      exact first_cached p0 N0 t x sk h ei (by rw [hz]; exact c)
    · obtain ⟨_, _, _, hz, _, c⟩ := firstAt_some N0 sk ei
      exact first_cached p0 N0 t x sk h ej (by rw [hz]; exact c)

/-! ### The coupled destination -/

/-- **Named input** (Uniform2754WorkerThreeDeepRead.md §3.2: background words, prescribed
deep packets with available operands, Uniform2754WorkerThreePhysicalMenu.md §4 for Bₚ).  At a
common first read outside the free set that is not genuine and has no input event, the
service answers with the original table word. -/
def OffN (pg : Programs sz) (h : Hash) (T : Query → BitVec 256) (d : Tp n)
    (InputEvent : ℕ → Prop) : Prop :=
  ∀ i < n, real pg sk h (withTape p0 N0 d) t i = Run (withTape p0 N0 d) t x i →
    ∀ (q : Query) (k : BitVec 256 → Raw sz Bool) (es : History sz) (rel : K × Coord → Bool),
      Run (withTape p0 N0 d) t x i = ((Raw.ask q k, es), rel) → cached q es = none →
      q ∉ N0 → ¬ Gen sk q → ¬ InputEvent i →
      (p0 d).answer es q (PublicRun.visible x (((withTape p0 N0 d).machine t).merge
        (Run (withTape p0 N0 d) t x i))) = T q

/-- `Coupled` for the exchanged table. -/
theorem coupled (pg : Programs sz) (u : Uses p0) (T : Query → BitVec 256) (d : Tp n)
    (InputEvent : ℕ → Prop)
    (off : OffN p0 N0 t x sk pg (fun q => destFull (sched p0 N0 t x sk u) T d q) T d InputEvent) :
    Coupled pg sk (fun q => destFull (sched p0 N0 t x sk u) T d q) (withTape p0 N0 d) t x
      InputEvent n := by
  intro i hi ei q k es rel hz cn g ne
  by_cases f : q ∈ N0
  · have fr : q ∈ Nfree N0 sk := by unfold Nfree; rw [mem_filter]; exact ⟨f, g⟩
    have ks : (sched p0 N0 t x sk u).k d ⟨i, hi⟩ = some q := by
      show firstAt N0 sk (Run (withTape p0 N0 d) t x i) = some q
      rw [hz]
      simp only [firstAt]
      rw [if_pos ⟨fr, cn⟩]
    have df := dest_fresh (sched p0 N0 t x sk u) T d ks
    have le : es.length = i := by
      have := len_eq (withTape p0 N0 d) t x i (by rw [hz]; intro a e; cases e)
      rw [hz] at this
      exact this
    show destFull _ T d q = (withTape p0 N0 d).answer es q _
    rw [df]
    simp only [withTape]
    rw [dif_pos ⟨f, by omega⟩]
    congr 1
    exact Fin.ext le.symm
  · have nf : ∀ j, (sched p0 N0 t x sk u).k d j ≠ some q := by
      intro j e
      have := (sched p0 N0 t x sk u).inN d j q e
      unfold Nfree at this
      rw [mem_filter] at this
      exact f this.1
    have ds := dest_same (sched p0 N0 t x sk u) T d nf
    show destFull _ T d q = (withTape p0 N0 d).answer es q _
    rw [ds]
    simp only [withTape]
    rw [dif_neg (fun h => f h.1)]
    exact (off i hi ei q k es rel hz cn f g ne).symm

#print axioms sched
#print axioms coupled
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
