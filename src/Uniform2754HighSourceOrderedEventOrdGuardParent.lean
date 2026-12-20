import Uniform2754HighSourceOrderedEventOrdGuardPair
import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29 (step)
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop)

theorem pair_opposite {p q : Site} {v : Bool} (h : p ≠ q)
    (a : Pair p (step q v)) : step p (!v) = step q v := by
  obtain ⟨i,hi⟩ : ∃ i, step p i = step q v := by
    rcases a with h|h
    · exact ⟨_,h.symm⟩
    exact ⟨_,h.symm⟩
  have hn : i ≠ v := by
    intro he
    subst i
    exact h (site_eq_of_two p q _ _ (lin1 hi) rfl)
  have he : i = !v := by cases i <;> cases v <;> simp_all
  rw [←he]
  exact hi

def otherParent (t : ℕ) (y : Ticket) :=
  ¬onS k x y t ∧ Pair ((Event.path k y).site t) ((Event.path k x).site (t+1))

theorem parent_cost {t : ℕ} (ht : t < 46) (hx : Exposed k t H)
    (hl : logEvent k x (fun _ => True) H t) :
    probability (fun y => H y ∧ otherParent k x t y) ≤ probability H * (2/2048) := by
  let K := fun y => H y ∧ ¬onS k x y t
  have hk : logEvent k x (fun _ => True) K t := by
    refine ⟨fun _ _ => trivial,?_⟩
    intro z hz y hy
    exact ⟨hl.2 z hz.1 y hy,fun h => hz.2 ((hy.2.2 t le_rfl).mp h)⟩
  have ha := (coarse_rates k x (fun _ => True) K (fun _ _ _ => Iff.rfl)
    ht hk (fun _ h => h.2)).2
  let F := fun y => H y ∧ otherParent k x t y
  have he : Exposed k t F := by
    apply hx.both
    intro a hh n y b hy
    unfold otherParent onS
    rw [Wide.start k y a b hh ht.le]
    exact hy
  have hu : probability F * (1/2) ≤ probability (fun y => K y ∧ onS k x y (t+1)) := by
    rw [←turnExact he ht (!(Event.turn x t))]
    apply probMono
    rintro y ⟨⟨hy,ho,hp⟩,hc⟩
    refine ⟨⟨hy,ho⟩,?_⟩
    rw [(Event.path k x).follows] at hp
    unfold onS
    rw [(Event.path k y).follows,(Event.path k x).follows]
    change step _ (Event.turn y t) = _
    rw [hc]
    exact pair_opposite ho hp
  have hv : probability K ≤ probability H := probMono fun _ h => h.1
  change probability F ≤ _
  split at ha <;> linarith [probNN H]

#print axioms parent_cost
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
