import Uniform2754IncompleteSelectedEvidence
import Uniform2754LatePrefixLegal
import Uniform2754LatePrefixObserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open RankMask Finset Contacts
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Fin n → Ticket}
    {p : Fin j → Action n} {r : Fin n → ℕ}

theorem selectedErasure (e : Stopped.Evidence k x y p r) :
    ∃ tr : Trace n j, Legal k x y tr ∧
      (calendar k x y tr).tests.ok (vectorOf x) (vectorOf ∘ y) ∧
      observed k x y tr (j+1) = r := by
  have obs : Observations k x y p := ⟨e.visit,e.send,e.parents⟩
  have logs : ∀ i u, Stopped.logged p i (u+1) ↔ logAt (some ∘ p) i (u+1) := by
    intro i u
    simp only [Stopped.logged,logAt,singleAt,pending,Function.comp_apply,Option.some.injEq]
  let tr := Prefix.erase p (central k x y) (Stopped.logged p)
  have same (i : Fin n) (t : ℕ) :
      Stopped.observed (Stopped.centered k x y i) (Stopped.logged p i) t ↔
        seen (central k x y i) (logAt tr i) t := by
    refine Iff.trans ?_ (erase_seen p (central k x y) (Stopped.logged p) logs i t)
    induction t with
    | zero => rfl
    | succ t ih => rw [Stopped.observed,seen,ih]; rfl
  have liveAt (t : ℕ) (i : Fin n) (h : i ∈ active k x y tr t) :
      Stopped.observed (Stopped.centered k x y i) (Stopped.logged p i) t ∧
      Stopped.centered k x y i t :=
    ⟨(same i t).mpr (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩
  refine ⟨tr,obs.legal logs rfl (fun t f h i hi => e.stays t f h i (liveAt _ i hi))
    (fun i hi => (e.last i (liveAt _ i hi)).1),
    obs.rank_ok logs (fun i hi => (e.last i (liveAt _ i hi)).2),?_⟩
  funext i
  obtain ⟨le,hit,last⟩ := e.dates i
  exact finalDate_eq le ((same i _).mp hit) fun t ht h => last t ht ((same i t).mpr h)

#print axioms selectedErasure
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
