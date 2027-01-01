import HeavyLastParent2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open GuardPower.Exchange PhysicalRanks Target.Owners Donor
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Tips
variable {q c n : ℕ} (k : Fin 3) (e : ListKey (Fin q) c n) (d : Fin n → ↥shifts)
  (v : Trials (Fin q))

theorem tested (align : aligned k (GuardPower.Exchange.names e)
    (GuardPower.Exchange.target k v).x d v) (i : Fin q)
    (j : Names c n) (eq : GuardPower.Exchange.names e j = .inr i) :
    At useful ((Event.path k (v (.inl ()))).site 44) ((Event.path k (v (.inr i))).site 44) := by
  have site := align j
  rw [eq] at site
  rw [site]
  rcases j with a | j
  · cases eq
  rcases j with j | j
  · exact ⟨0,Or.inl rfl,by change same (↑((Event.path k (v (.inl ()))).site 44).val)
      (↑((Event.path k (v (.inl ()))).site 44).val + (0:ℤ)); rw [add_zero]; rfl⟩
  exact shifted _ (d j)

theorem untested (align : aligned k (GuardPower.Exchange.names e)
    (GuardPower.Exchange.target k v).x d v) (i : Fin q)
    (tip : EndTip ((Event.path k (v (.inl ()))).site 44) ((Event.path k (v (.inr i))).site 45)) :
    ∀ j, GuardPower.Exchange.names e j ≠ .inr i := by
  intro j eq
  obtain ⟨z,hz,hit⟩ := tested k e d v align i j eq
  have p : EndTip ((Event.path k (v (.inl ()))).site 44)
      (step ((Event.path k (v (.inr i))).site 44) (Event.turn (v (.inr i)) 44)) := tip
  exact parent _ p ⟨z,Or.inl hz,hit⟩

theorem same_site (x : Core k) (a : Fin q → Tape k) (p : Rest k q)
    (h : v ∈ GuardPower.Exchange.fibre k d e (Reference.cores a x) p.1 p.2.1
      (Sum.elim (fun _ => p.2.2) (fun i => (a i).2)))
    (i : Fin q) (s : ℕ) (hs : s ≤ 45)
    (tip : s = 45 → EndTip ((Event.path k (v (.inl ()))).site 44)
      ((Event.path k (v (.inr i))).site 45)) :
    (Target.Owners.path k (a i)).site s = (Event.path k (v (.inr i))).site s := by
  obtain ⟨core,_,_,fixed,_,align⟩ := (mem_filter.mp h).2
  have he : (Reentry.draw k (v (.inr i))).1 = (a i).1 := congrFun core (.inr i)
  have before (t : ℕ) (ht : t ≤ 44) :
      (Target.Owners.path k (a i)).site t = (Event.path k (v (.inr i))).site t := by
    rw [site_before k _ _ ht,← he,drawSite k _ _ ht]
  by_cases early : s ≤ 44
  · exact before s early
  have eq : s = 45 := by omega
  have bit : Event.turn (v (.inr i)) 44 = (a i).2 :=
    fixed (.inr i) (untested k e d v align i (tip eq))
  rw [eq]
  change step ((Target.Owners.path k (a i)).site 44) (a i).2 =
    step ((Event.path k (v (.inr i))).site 44) (Event.turn (v (.inr i)) 44)
  rw [before 44 le_rfl,bit]

end Tips
end MarkerTerms
#print axioms MarkerTerms.Tips.tested
#print axioms MarkerTerms.Tips.untested
#print axioms MarkerTerms.Tips.same_site
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
