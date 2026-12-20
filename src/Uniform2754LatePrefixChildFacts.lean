import Uniform2754LatePrefixChild
import Uniform2754LatePrefixResult

/-! Transport the local state update across the positive completions
of the representative's refined box. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {t : ℕ} {u : Frame n j} {D : Finset (Fin n)} {p : ℚ} {μ : Fin n → ℕ}
variable {q : Tariff n j} {w v : Sample n j} {i : Fin n}

variable {l r : List (Fin n)}

def SoundTrace (k : Fin 3) (q : Tariff n j) :=
  ∀ w : Sample n j, 0 < q w.tr w.x w.y → Legal k w.x w.y w.tr

def Listed (k : Fin 3) (t : ℕ) (u : Frame n j) (μ : Fin n → ℕ)
    (l r : List (Fin n)) (w : Sample n j) :=
  Tracks (active k w.x w.y w.tr t) μ u.state.marks l r

theorem Listed.change (ids : Listed k t u μ l r w) (e : Same k t w v) :
    Listed k t u μ l r v := by
  unfold Listed
  rw [←e.center]
  exact ids

theorem child_facts (sound : SoundTrace k q) (hj : j < 44) (le : t ≤ j)
    (ok : Coherent k q t u) (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (ids : Listed k t u μ l r w)
    (next : v.hit q (t+1) (childFrame k t u μ p D l w)) :
    LocalFacts k (t+1) (childFrame k t u μ p D l w) (nextMask k t μ w)
      (nextRank k t u μ p l w) (nextDiscount k t u D w) v := by
  obtain ⟨pos,e⟩ := child_hit.mp next
  have hv := e.old hw pos
  have g := sound w hw.1
  have h := sound v pos
  have facts := z.localFacts v hv
  have tracks := ids.change (z.same w v hw hv)
  have move := e.move_eq z hw hv h g le
  have keep := e.keep_eq z hw hv
  have help := e.helpers_eq z hw hv g h
  have disc : nextDiscount k t u D v = nextDiscount k t u D w := by
    rw [nextDiscount,nextDiscount,e.waived_eq z hw hv]
  have nextD := nextDiscount_ok facts h le
  rw [disc] at nextD
  refine ⟨?_,?_,nextD,e.fixed hw hv z _ rfl rfl,?_,?_⟩
  · have step := legal_advance facts.core h hj le (facts.resting hv) tracks
    dsimp only at step
    rw [keep,move,help] at step
    exact step
  · have flags := facts.flags.step h facts.core.center (nextMarks k t u μ l w)
    dsimp only at flags
    rw [move] at flags
    exact flags
  · intro i off
    apply e.rest z hw hv h (by omega) le nextD _ off
    intro a no
    rw [←disc,nextDiscount,mem_union]
    exact or_iff_left (fun m => no (waived_spec h _ m).2.1)
  · have self : w.hit q (t+1) (childFrame k t u μ p D l w) :=
      child_hit.mpr ⟨hw.1,refines_self hw k⟩
    have fees := owed_eq self next (e.same hw hv z)
      (e.coincide z hw hv (ok.2 w v hw hv)) (nextDiscount k t u D w)
    simp only [childFrame,fees]

#print axioms child_facts
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
