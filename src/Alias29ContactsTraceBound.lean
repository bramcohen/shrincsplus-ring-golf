import Alias29ContactsTrace
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Batch ShrincsGolfCandidate.CodeW
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500

variable (k : Fin 3) {q : ℕ} (a : Bucket q)
def lastAt (s : Site) := Event.final (Event.terminal k ∘ a) s
theorem lastPositive (s : Site) : 0 ≤ lastAt k a s := by
  unfold lastAt Event.final umean
  exact div_nonneg (sum_nonneg fun i _ => by unfold Masks.ind;split <;> norm_num) (by positivity)
theorem lastUpper (n : ℕ) (s : Site) :
    avg (fun a : Bucket n => lastAt k a s) ≤ guardOnly n := by
  refine le_trans (le_of_eq ?_) (tailProjection k n s)
  refine Eq.trans ?_ (umean_equiv (Equiv.piCongrRight (fun _ : Fin n => Event.pack k))
    (fun v => umean Column (tailView k n s v)))
  apply umean_congr
  intro xs
  have z : Event.terminal k ∘ xs = fun i => _root_.Short2755.Primary.RootGame.Alias29.Event.out (Event.pack k (xs i)).1.val
    (Event.pack k (xs i)).2.1 := funext fun i => Event.pack_end k (xs i)
  rw [lastAt,z]
  rfl

def atWave (w : Fin (Event.width k) × Waves) := lastAt k a w.2.2.2.2
def paidWave (x : Core k) :=
  if flight k x ∈ admissible k a then atWave k a (flight k x) else 0
theorem perFlight (x : Core k) :
    avg (fun v => avg (fun c => avg (fun d => Masks.ind
      (Event.regular k a ((draw k).symm (x,v,c,d)))))) ≤ paidWave k a x := by
  let : Nonempty (Event.Other k) := ⟨⟨0,by positivity⟩⟩
  let : Nonempty Paths.Vector11 := ⟨fun i => ⟨0,(Paths.limits i).1⟩⟩
  let test (c : Column) := if flight k x ∈ admissible k a then
    Masks.ind (Guard (Event.terminal k ∘ a) (realize ((routeOf k x).site 44) c)) else 0
  have t : avg (fun _ : Paths.Vector11 => avg (fun c => avg (fun _ : Event.Other k => test c))) =
      paidWave k a x := by
    simp_rw [avgConst]
    by_cases e : flight k x ∈ admissible k a
    · simp only [test,paidWave,if_pos e]
      rfl
    simp only [test,paidWave,if_neg e,avgConst]
  rw [←t]
  apply avgMono
  intro v
  apply avgMono
  intro c
  apply avgMono
  intro d
  let r := (draw k).symm (x,v,c,d)
  have z : draw k r = (x,v,c,d) := (draw k).apply_symm_apply _
  change Masks.ind (Event.regular k a r) ≤ test c
  by_cases h : Event.regular k a r
  · have j := validTrace k a h
    have f := h.2
    rw [z] at j
    rw [←sameEnd,z] at f
    unfold test Masks.ind
    rw [if_pos h,if_pos j,if_pos f]
  unfold test Masks.ind
  rw [if_neg h]
  split_ifs <;> norm_num

theorem waveSum : avg (fun r => Masks.ind (Event.regular k a r)) ≤
    (∑ w ∈ admissible k a, atWave k a w) / Fintype.card (Core k) := by
  rw [avgCongr (draw k),avgProd]
  refine (avgMono (g:=paidWave k a) ?_).trans ?_
  · intro x
    rw [avgProd]
    refine le_trans (avgMono ?_) (perFlight k a x)
    intro v
    rw [avgProd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [paidWave,←sum_filter]
  rw [←sum_image (flightInj k).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro w hw
    obtain ⟨x,hm,rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hm).2
  · exact fun _ _ _ => lastPositive k a _
#print axioms waveSum
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
