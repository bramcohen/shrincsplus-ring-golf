import Uniform2754HighSourceOrderedEventOrdForestMatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (P : Forest.FPar)
variable (path : ℕ → Site) (bit : ℕ → Bool)
  (hp : ∀ s, path (s+1) = step (path s) (bit s))
local notation "R" => fullRoots path bit
local notation "A" => rowA P
local notation "B" => rowB P
local notation "Q" => (P.q : ℚ)
local notation "r" => rowR P.u P.z
local notation "F" => Frow (weight P)
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
include hp

theorem source_eq {s : ℕ} (h1 : 1 ≤ s) (hs : s ≤ 45) (z : Site) :
    source R s z = Forest.d1 bit (s+1) (off path (s+1) z) := by
  obtain ⟨x,y,hpZ,hne,hx,hy⟩ := parent_coords path bit hp s z
  have hm : z ∈ kids (R s) ↔ x ∈ R s ∨ y ∈ R s := by
    rw [mem_kids]
    constructor
    · rintro ⟨w,hw,b,h⟩
      have hw' := mem_parents_of w b z h
      rw [hpZ,mem_insert,mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · have aux (w : Site) (hw : w ∈ parents z) : ∃ b, step w b = z := by
        simp only [parents,mem_union,mem_filter,mem_univ,true_and] at hw
        exact hw.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      rintro (h|h)
      · exact ⟨x,h,aux x (by simp [hpZ])⟩
      · exact ⟨y,h,aux y (by simp [hpZ])⟩
  have hd : ¬(x ∈ R s ∧ y ∈ R s) := by
    simp only [fullRoots,if_pos (And.intro h1 hs),mem_singleton]
    exact fun h => hne (h.1.trans h.2.symm)
  simp only [source,hm,Forest.d1,Nat.add_sub_cancel,← hx,← hy,← mem_full path bit hp h1 hs]
  split_ifs <;> first | norm_num; done | tauto

theorem depth_eq {t : ℕ} (ht : t ≤ 45) (k : ℕ) (z : Site) :
    depth R e t k z = Forest.depth P bit t (k+1) (off path t z) := by
  induction t generalizing k z with
  | zero => simp [depth,Forest.depth]
  | succ t ih =>
    cases t with
    | zero =>
      cases k <;> simp [depth,Forest.depth,incoming,source,fullRoots,mem_kids]
    | succ t =>
      cases k with
      | zero =>
        rw [depth,Forest.depth,bearing_eq P path bit hp ht,source_eq path bit hp (by omega) (by omega)]
      | succ k =>
        obtain ⟨x,y,hz,hne,hx,hy⟩ := parent_coords path bit hp (t+1) z
        rw [depth,Forest.depth,bearing_eq P path bit hp ht,incoming,hz,
          sum_insert (by simpa using hne),sum_singleton,ih (by omega),ih (by omega),hx,hy]

theorem background_eq {t : ℕ} (ht : t ≤ 45) (z : Site) :
    background Q r F R A B 46 t z = Forest.orph P bit t (off path t z) := by
  cases t with
  | zero => simp [background,orph,Forest.orph_date_zero]
  | succ s =>
    rw [background,orph_eq_sum,Forest.orph]
    refine sum_bij' (fun i _ => i+2) (fun i _ => i-2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Icc]
      omega
    · intro i hi
      rw [mem_Icc] at hi
      rw [mem_range]
      omega
    · intros; omega
    · intro i hi
      rw [mem_Icc] at hi
      omega
    · intro i _
      exact depth_eq P path bit hp ht (i+1) z

#print axioms source_eq
#print axioms depth_eq
#print axioms background_eq
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
