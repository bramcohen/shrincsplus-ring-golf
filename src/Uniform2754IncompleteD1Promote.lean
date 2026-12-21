import Uniform2754IncompleteD1LiveAgreement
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
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
variable {x x' : Ticket} {y y' : Fin q → Ticket} {b b' : Trace q j.val}

def successorFunds (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
    (x : Ticket) (b : Trace q j.val) (w : Funding q) :=
  (∀ d ≥ t+1, w.pick d = none) ∧
  ∀ x' y' b', h.requiresMove a c x' y' b' →
    Funded (j:=j) k (x'.1,fun i => (y' i).1,b') w (t+1) (h.successor a c x b)

theorem promote (hq : q ≤ 28) (le : t ≤ j.val) (short : j.val ≤ 27) (p : h.requiresMove a c x y b)
    (w : Funding q) (pay : successorFunds h a c x b w) :
    Nonempty (LiveFrame k j z (t+1) (h.successor a c x b)) := by
  let v := h.successor a c x b
  have legal := h.legalMove a c p
  have fund := pay.2 x y b p
  have nn : 0 ≤ v.factor := by
    have rank : 0 ≤ w.price := (accrued_nn _ _ _).trans fund.rank.rank.cost
    exact (mul_nonneg rank (prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans fund.budget
  have fixed (i) (mem : i ∈ busy k x y b (t+1)) : FixedAt k (t+1) (v.H i) := by
    apply h.fixedNext a c le p
    obtain ⟨_,act,wait,_⟩ := h.paid x y b p.1.1 p.1.2.1
    rw [busySet,(turnFacts h.view act wait p.1.2.2).2.2.2.1,←eventLanes p.2]
    exact mem_union.mpr (.inl mem)
  have parent : Exposed k (t+1) v.P :=
    (h.view.parent.later (Nat.le_succ t)).both (exposedDir k (by omega) a.parent)
  have rank := fund.rank
  have law : validRoute (j:=j) k (x.1,fun i => (y i).1,b) := (rawPositive p.1.1).1
  obtain ⟨e,activeEq,waitEq,mask,track⟩ := makeView law rank parent fixed
  have wait : e.waiting = waitingAt x b (t+1) := by
    rw [waitEq,waitingAt,waitingAt]
    rfl
  have activeEq' : e.activeSet = LateCount.Full.Alive.Prefix.active k x y b (t+1) := activeEq
  refine ⟨⟨nn,h.reset.next short q hq (marksFor h.view a) (moveFor h.view a h.dates c),
    w,e,mask,track,pay.1,?_,?_,?_,LateCount.Full.Alive.Prefix.observed k x y b (t+1),?_⟩⟩
  · intro x₁ x₂ hx hy
    exact h.owner x₁ x₂ hx.1 hy.1
  · intro x₁ x₂ hx hy d hd
    by_cases eq : d = t
    · subst d
      exact hx.2.trans hy.2.symm
    exact h.turns _ _ hx.1 hy.1 d (by omega)
  · rw [activeEq',wait,waitingSet]
    exact fixed
  intro x' y' b' pos hb
  have hit := h.recover a c p pos hb
  have same := h.sameNext a c le p hit
  exact ⟨pay.2 _ _ _ hit,activeEq'.trans same.activeEq,wait.trans same.waitEq,same.datesEq⟩

#print axioms promote
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
