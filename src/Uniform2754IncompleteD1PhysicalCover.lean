import Uniform2754IncompleteD1FundedBound
import Uniform2754IncompleteD1Envelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}

def afterReset (k : Fin 3) (j : Fin 44) (t : ℕ) (s : State) :=
  (rowFor k 0 j.val).start < t → s.group = 7

theorem afterReset.next {s : State} (h : afterReset k j t s) (short : j.val ≤ 27)
    (q : ℕ) (hq : q ≤ 28) (m : Marks) (a : Move) :
    let r := rowFor k q j.val
    afterReset k j (t+1) (LateCount.Full.Alive.Prefix.target r t (s.reset r t) m a) := by
  intro r ht
  change (s.reset r t).group = 7
  change r.start < t + 1 at ht
  by_cases eq : t = r.start
  · simp [State.reset,eq,noGroup r short hq]
  rw [State.reset,if_neg eq]
  exact h (show r.start < t by omega)

structure PhysicalCover (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) where
  valid : ℕ → LateCount.Full.Alive.Prefix.Frame q j.val → Prop
  start : ∀ o S, valid 0 (LateCount.Full.Alive.Prefix.Frame.first k o S)
  support : ∀ t u, valid t u → supported k j z t u
  reset : ∀ t u, valid t u → afterReset k j t u.state
  next : ∀ t ≤ j.val, ∀ u, valid t u → ∃ l : List (LateCount.Full.Alive.Prefix.Frame q j.val),
    (∀ v ∈ l, valid (t+1) v) ∧
    (∀ x y b, 0 < classBill k j q z b x y → LateCount.Full.Alive.Prefix.Frame.holds t u x y b →
      ∃ v ∈ l, LateCount.Full.Alive.Prefix.Frame.holds (t+1) v x y b) ∧
    ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
      (l.map fun v => LateCount.Full.Alive.Prefix.Frame.allowance v f).sum ≤
        LateCount.Full.Alive.Prefix.Frame.allowance u (LateCount.Full.Alive.Prefix.step rankPrice (rowFor k q j.val) t f)

theorem PhysicalCover.proof (p : PhysicalCover k j q z) :
    ∃ e : LateCount.Full.Alive.Prefix.Frame.ExactProof k rankPrice z (classBill k j q z), LateCount.Full.Alive.Prefix.LoadFamily.regular e := by
  refine ⟨⟨p.valid,fun b x y => rawNN k (j:=j) (x.1,fun i => (y i).1,b) z,p.start,
    fun u hu => supportedDone (p.support _ u hu),p.next⟩,?_⟩
  intro t _ u hu x y b pos hb
  obtain ⟨_,w,hw⟩ := p.support _ _ hu
  have counts := (hw x y b pos hb).rank.counts
  refine ⟨fun _ => ?_,p.reset _ _ hu⟩
  rw [counts.busy,counts.count]
  exact card_le_card (book_sub _ _ _)

#print axioms PhysicalCover.proof
#print axioms afterReset.next
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
