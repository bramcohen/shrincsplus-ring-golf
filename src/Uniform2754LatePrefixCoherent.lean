import Uniform2754LatePrefixRefine

/-! The fee of an off-center lane is fixed by its last observed
displacement. No condition on a subsequently unobserved site is needed. -/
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

def Coincide (k : Fin 3) (t : ℕ) (w v : Sample n j) :=
  ∀ i, let r := observed k w.x w.y w.tr t i
       0 < r → gap k w.x (w.y i) r = gap k v.x (v.y i) r

def Coherent (k : Fin 3) (q : Tariff n j) (t : ℕ) (u : Frame n j) :=
  validFrame k q t u ∧ ∀ w v, w.hit q t u → v.hit q t u → Coincide k t w v

theorem owed_eq (hw : w.hit q t u) (hv : v.hit q t u)
    (e : Same k t w v) (g : Coincide k t w v) (D : Finset (Fin n)) :
    owed k w.x w.y w.tr t D = owed k v.x v.y v.tr t D := by
  funext i
  simp only [owed,←e.busy_eq hw hv,←e.dates]
  by_cases pos : 0 < observed k w.x w.y w.tr t i
  · rw [g i pos]
  · simp [Nat.eq_zero_of_not_pos pos]

theorem same_gap {a b c d : Ticket}
    (e : (Event.path k a).site t = (Event.path k b).site t)
    (f : (Event.path k c).site t = (Event.path k d).site t) :
    gap k a c t = gap k b d t := by
  unfold gap
  rw [e,f]

theorem Refines.coincide (z : Stable k q t u μ p D)
    (hw : w.hit q t u) (hv : v.hit q t u) (e : Refines k t u w v)
    (g : Coincide k t w v) : Coincide k (t+1) w v := by
  intro i
  rw [observed_next]
  dsimp only [observedAt]
  split
  · rename_i hit
    intro _
    exact same_gap (target_step (z.localFacts w hw).fixed e.target).symm
      (cut_site (e.lanes i) (.inl hit)).symm
  · exact g i

theorem Refines.rest (z : Stable k q t u μ p D) (hw : w.hit q t u) (hv : v.hit q t u)
    (e : Refines k t u w v) (legal : v.legal k) (hi : t < 46) (le : t ≤ j)
    {E : Finset (Fin n)} (disc : Discounts k v.x v.y v.tr (t+1) E)
    (eq : ∀ i ∉ touched k v.x v.y v.tr t, i ∈ E ↔ i ∈ D)
    (off : i ∉ busy k v.x v.y v.tr (t+1)) :
    Dormant k v.x j (w.cut k t u.H i) (observed k v.x v.y v.tr (t+1) i)
      (owed k v.x v.y v.tr (t+1) E i) := by
  have touch := e.touch hw hv (z.same w v hw hv)
  by_cases hit : i ∈ touched k v.x v.y v.tr t
  · have time : observed k v.x v.y v.tr (t+1) i = t+1 := by
      rw [observed_next,observedAt,if_pos hit]
    obtain ⟨small,site⟩ := touched_gap legal hit
    have nz : gap k v.x (v.y i) (t+1) ≠ 0 := by
      intro zero
      exact off (mem_union_left _ (active_next.mpr ⟨hit,(centered_lift small site).mpr zero⟩))
    rw [time,owed_next legal E hit]
    apply Dormant.released (d:=gap k v.x (v.y i) (t+1))
    · refine ⟨by omega,nz,small,cut_ready hi z w i,?_⟩
      intro a ha
      have m : i ∈ touched k w.x w.y w.tr t := touch ▸ hit
      rw [cut_site ha (.inl m),←cut_site (e.lanes i) (.inl m)]
      exact site
    · by_cases m : i ∈ E
      · obtain ⟨a,lt,late,_,_,_,_⟩ := disc.dates i m
        right
        exact ⟨by omega,by simp [releaseCost,m]⟩
      · left; simp [releaseCost,nz,m]
  · have out : i ∉ busy k v.x v.y v.tr t ∪ newUses v.tr t := by
      rw [←observation_cover]
      exact fun m => (mem_union.mp m).elim off hit
    have out' : i ∉ busy k w.x w.y w.tr t ∪ newUses w.tr t := by
      rw [←observation_cover]
      simpa only [busy,e.new_wait,touch,←(e.same hw hv z).center] using
        (show i ∉ busy k v.x v.y v.tr (t+1) ∪ touched k v.x v.y v.tr t from
          fun m => (mem_union.mp m).elim off hit)
    rw [cut_off out',owed_carry eq out,observed_next,observedAt,if_neg hit]
    exact (z.localFacts v hv).rest i (fun m => out (mem_union_left _ m))

#print axioms Refines.rest
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
