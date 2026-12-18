import Uniform2754OutsideTripleDestinationGeometry
import Uniform2754OutsideTripleDestinationTransfer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

/-- n free turns before time 44. Only departures in word 8 need the higher tariff. -/
def tariff (n : ℕ) : ℚ := if 8 ≤ n ∧ n < 12 then 4/2048 else 1/2048
def tilt (n : ℕ) (d : ℤ) : ℚ := if n=8 then (if 0<d then 4/2048 else -(4/2048)) else 0

theorem tariffPos (n : ℕ) : 0 ≤ tariff n := by unfold tariff; split <;> norm_num

theorem positive (x s : Site) (n : ℕ) (d : ℤ) :
    0 ≤ tariff n + shift x (tilt n d) s := by
  by_cases e : n=8
  · subst n
    rcases eq_or_ne s (x+512) with e|e
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+513) with f|f
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+1536) with g|g
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    rcases eq_or_ne s (x+1537) with k|k
    · subst s; simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> norm_num
    simp [shift,e,f,g,k,tariff] <;> norm_num
  simpa [tilt,e,shift] using tariffPos n

theorem rateBound {a w : Path} {t : ℕ} {d : ℤ} (ht : t ≤ 44) (e : Offset a w t d)
    (lo : -2 ≤ d) (hi : d ≤ 2) (hit : a.site 44 ∈ regions (w.site 44)) :
    Partial.siteRate (44-t) ≤ tariff (44-t) + shift (w.site 44) (tilt (44-t) d) (a.site 44) := by
  have h := oldEnough ht e lo hi hit
  by_cases k : 44-t=8
  · have cap := siteCost (show 8 ≤ 8 by decide) (by decide)
    rw [k]
    apply cap.trans
    rcases side ht e lo hi hit k with ⟨pos,b|b⟩|⟨neg,b|b⟩ <;>
      rw [b] <;> simp +decide [shift,tilt,tariff] <;> (try split_ifs) <;> first | omega | norm_num
  simp only [tilt,if_neg k,shift,ite_self,add_zero,sub_zero]
  unfold tariff
  split
  · exact (siteCost (show 9 ≤ 44-t by omega) (by decide)).trans (by norm_num)
  · exact (siteCost (show 11 ≤ 44-t by omega) (by decide)).trans (by norm_num)

variable {X : Type} {p : X → Path} {S : Finset X} {M : ℚ} {w : Path}

theorem Quote.released {t : ℕ} {d : ℤ} (ht : t ≤ 44) (lo : -2 ≤ d) (hi : d ≤ 2)
    (old : Sparse p blank S t M) (loc : ∀ x ∈ S, Offset (p x) w t d)
    (off : ∀ x ∈ S, (p x).site 44 ≠ w.site 44) :
    Quote p S (w.site 44) M 0 (tariff (44-t)) (tilt (44-t) d) := by
  refine ⟨sparseCount old,?_,?_,by unfold tariff; split <;> norm_num⟩
  · have z : countSite p S (w.site 44)=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro y hy
      exact off y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    simp [z]
  intro s hs
  let T := S.filter fun x => (p x).site 44=s
  change (T.card:ℚ) ≤ _
  have nn := sparseNonneg _ old
  rcases T.eq_empty_or_nonempty with f|⟨x,hx⟩
  · rw [f,card_empty,Nat.cast_zero]
    exact mul_nonneg nn (positive ..)
  have f := (mem_filter.mp hx).2
  have hx' := (mem_filter.mp hx).1
  have sub : T ⊆ S := filter_subset ..
  have h := Partial.pin old sub ht le_rfl
    (fun y hy => sameOffset (loc y (sub hy)) (loc x hx'))
    (fun y hy => (mem_filter.mp hy).2)
  refine (sparseCount h).trans (mul_le_mul_of_nonneg_left ?_ nn)
  rw [←f] at hs ⊢
  exact rateBound ht (loc x hx') lo hi hs

#print axioms Quote.released
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
