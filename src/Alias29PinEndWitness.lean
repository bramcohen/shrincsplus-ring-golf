import Alias29PinEndLink
import Alias29PinEndAccept
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Finset Paired PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
variable {X H : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
theorem endAsRealized (a : Path) (c : Column) :
    endAt (completePath a c) (word c.2.2.1)=realize (a.site 44) c := by
  rw [endAt,unchangedSite _ _ (by decide)]
  have e : (completePath a c).dir 44=c.1 := by
    change (if 44<44 then a.dir 44 else if (44:ℕ)=44 then c.1 else if (44:ℕ)=45 then c.2.1 else false) = c.1
    simp
  have f : (completePath a c).dir 45=c.2.1 := by
    change (if 45<44 then a.dir 45 else if (45:ℕ)=44 then c.1 else if (45:ℕ)=45 then c.2.1 else false) = c.2.1
    simp
  rw [e,f];rfl
variable {x : H → X × Column} {b : Column} {R : Ranks H} {l : Rows H}
def indexed (l : Rows H) (e : Function.Injective (fun i : Slot l => (item l i).key)) : Slot l ↪ H :=
  ⟨_,e⟩
theorem endWitness (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (sub : ∀ j, (x j).1 ∈ S j) {r : H → Run} (runs : ∀ j, Models8 (p (x j).1) w (r j))
    {h : H} (guard : GuardT (realize ((p (x h).1).site 44) (x h).2) (realize (w.site 44) b))
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l) :
    let t := EndPlan.mk r (labels (indexed l e.keys) (stamped w l)) h
    t.fits g ∧ x ∈ t.box p w S b ∧ (((r h).atSlot 7).live=true ∨ r h=.dark) := by
  have gd : GuardT (endAt (completePath (p (x h).1) (x h).2) (word (x h).2.2.2.1))
      (endAt (completePath w b) (word b.2.2.1)) := by
    rw [endAsRealized,endAsRealized]; exact guard
  have dark (j) (v : ∀ n < 8, slot (completePath (p (x j).1) (x j).2) (completePath w b) 36 n=.silent) :
      r j=.dark := by
    apply silent8 (runs j)
    refine ⟨trivial, fun n hn => ?_⟩
    rw [←extSlot _ _ (x j).2 b hn]
    exact v n hn
  have t := acceptEnd old sub runs guard (f:=indexed l e.keys) (d:=stamped w l) (by
    intro i
    have z := e.free i
    refine ⟨dark _ z.1,?_,stampHit e i,?_⟩
    · unfold stamped letter
      simp only
      omega
    · intro eq
      change (item l i).key=h at eq
      have k := z.2
      rw [eq] at k
      exact k _ _ gd)
  refine ⟨t.1,t.2,?_⟩
  rcases guardSplit gd with m|m
  · rw [extSlot _ _ _ _ (by decide), (runs h).2 7 (by decide)] at m
    exact .inl m
  exact .inr (dark h m.1.2)
#print axioms endWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
