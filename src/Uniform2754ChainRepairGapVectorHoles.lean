import Uniform2754ChainRepairGapBands
import Uniform2754ChainRepairGapExactRegion

/-! A minimal set blocking every free run has a trail ending at the last possible run start. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk.Secondary
open Finset Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1600000

variable {g : ℤ} {h R : ℕ} {S : Finset Spot}

def stop (g : ℤ) (h R : ℕ) := g*size h-R+1

def band (g : ℤ) (h R : ℕ) (S : Finset Spot) : Band Spot where
  left z := max 0 ((2*z.2-1)*size (h-z.1-1))
  right z := min (stop g h R) ((2*z.2+1)*size (h-z.1-1))
  allowed z := z ∈ S

theorem bridges (hit : blockedBy g h R S) :
    (band g h R S).bridges (R-1 : ℤ) 0 (stop g h R) := by
  intro r lo hi
  unfold stop at hi
  obtain ⟨z,hz,x,hx,hz'⟩ := hit r lo (by omega)
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  obtain ⟨c,d⟩ := mem_Ico.mp hz'
  refine ⟨z,hz,?_,?_⟩ <;> simp only [band,stop] <;> omega

theorem blocks {l r : ℤ} {xs : List Spot} (sub : S ⊆ slotsHere g h) (pos : 0 < R)
    (t : (band g h R S).Trail (R-1 : ℤ) (stop g h R) l r xs) :
    ∀ a : ℤ, r ≤ a → a < stop g h R →
      ∃ z ∈ xs, ∃ x ∈ Ico a (a+R), x ∈ slotInterval g h z := by
  induction t with
  | done => intro a lo hi; omega
  | @take l r z xs u _ _ ih =>
    intro a lo hi
    by_cases next : (band g h R S).right z ≤ a
    · obtain ⟨b,hb,m⟩ := ih a next hi
      exact ⟨b,List.mem_cons_of_mem z hb,m⟩
    have nn := ((slotsMem z).mp (sub u.1)).2.1
    have y := size_pos (h-z.1-1)
    have width := mul_lt_mul_of_pos_right (show 2*z.2-1 < 2*z.2+1 by omega) y
    have right := mul_pos (show 0 < 2*z.2+1 by omega) y
    have left := u.2.1
    refine ⟨z,List.mem_cons_self, max a ((band g h R S).left z),?_,?_⟩ <;>
      simp only [band,stop,slotInterval,mem_Ico] at left next hi ⊢ <;> omega

theorem represent (sub : S ⊆ slotsHere g h) (m : minimal g h R S)
    (pos : 0 < R) (room : 0 ≤ stop g h R) :
    ∃ xs : List Spot, xs.toFinset = S ∧ xs.Nodup ∧
      (band g h R (slotsHere g h)).Trail (R-1 : ℤ) (stop g h R) (-1) 0 xs := by
  obtain ⟨xs,t⟩ := Band.greedy (band g h R S) (bridges m.1)
    (fun _ _ => min_le_left ..) (l := -1) le_rfl room
    (fun z _ e => by have : 0 ≤ (band g h R S).left z := le_max_left ..; omega)
  have contained : xs.toFinset ⊆ S := by
    intro z hz
    exact (Band.Trail.after _ t z (List.mem_toFinset.mp hz)).1
  have eq : xs.toFinset = S := by
    by_contra ne
    apply m.2 xs.toFinset (ssubset_of_subset_of_ne contained ne)
    intro a lo hi
    obtain ⟨z,hz,v⟩ := blocks sub pos t a lo (by unfold stop; omega)
    exact ⟨z,List.mem_toFinset.mpr hz,v⟩
  refine ⟨xs,eq,(Band.Trail.unique _ t).of_map _,?_⟩
  simpa only [List.map_id] using strip (band g h R S) (band g h R (slotsHere g h)) id
    (fun _ => rfl) (fun _ => rfl) (fun _ hx => sub hx) t

#print axioms represent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk.Secondary
