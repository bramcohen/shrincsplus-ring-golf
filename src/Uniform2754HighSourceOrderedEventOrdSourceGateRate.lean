import Uniform2754HighSourceOrderedEventOrdSourceGate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def component (w : Marker.Rate) (arrive : Bool) :=
  if arrive then w.arrive else w.resolve

theorem gate_rate (u : Fin 3) (r : Ticket) (c : Code.Clock) (age x tc G : ℕ)
    (d : Fin 4) (ht : c.tick d.val < 46) (arrive : Bool) :
    probability (fun s => occupied u r c.j (age,x) s ∧ gate u r c age arrive d s) ≤
      probability (occupied u r c.j (age,x)) *
        component (schedule c ⟨age,1024+x,tc,G⟩
          (fun i => targetChild u r c.j (c.g i.val)) d) arrive := by
  by_cases hl : live c age d
  · obtain ⟨hj,ha,hf⟩ := hl
    have hg : age+(c.g d.val-age) = c.g d.val := Nat.add_sub_of_le ha
    have he : c.j+1+age+(c.g d.val-age) = c.tick d.val := by
      unfold Code.Clock.g at *
      omega
    have hi : c.j+1+age+(c.g d.val-age+arrive.toNat) ≤ 46 := by
      cases arrive <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have h := off_bound u r c.j age x (c.g d.val-age) arrive hi
    rw [he,hg] at h
    refine le_trans ?_ (h.trans ?_)
    · exact probMono fun s hs => ⟨hs.1,hs.2.2⟩
    simp only [schedule,if_neg (not_le.mpr hj),day,if_pos (And.intro ha hf)]
    cases arrive <;> exact le_rfl
  have hz : probability (fun s => occupied u r c.j (age,x) s ∧ gate u r c age arrive d s) = 0 := by
    simp [gate,hl,probability,Masks.ind,avg]
  rw [hz]
  apply mul_nonneg (probNN _)
  unfold component
  split
  · exact Marker.Rate.arrive_nn _
  exact Marker.Rate.resolve_nn _

#print axioms gate_rate
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
