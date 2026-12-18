import Uniform2754OrdinaryHistoryPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000


def choices (a c d : ℕ) : List Column :=
  match a,c,d with
  | 0,1,9 => [(1,0,4),(4,0,0),(1,1,2),(2,4,0),(0,0,8)]
  | 0,1,10 => [(1,0,4),(1,1,2),(2,4,0),(0,0,8)]
  | 0,1,11 => [(1,0,4),(1,2,0),(1,1,2)]
  | 0,1,12 => [(1,1,2)]
  | 0,1,13 => [(1,1,1)]
  | 1,0,9 => [(2,0,2),(0,4,4),(1,1,1),(8,0,0)]
  | 1,0,10 => [(2,0,2),(0,4,4),(4,0,0),(1,1,1)]
  | 1,0,11 => [(2,0,2),(0,2,2),(1,1,1)]
  | 1,0,12 => [(1,1,1)]
  | 1,0,13 => [(1,1,1)]
  | 1,1,9 => [(0,4,0),(1,1,2),(2,0,4),(0,0,8),(8,0,0)]
  | 1,1,10 => [(0,4,0),(4,0,0),(1,1,2),(2,0,4),(0,0,8)]
  | 1,1,11 => [(0,2,0),(1,1,2),(2,0,4)]
  | 1,1,12 => [(1,1,2)]
  | 1,1,13 => [(1,1,1)]
  | _,_,_ => []

theorem withHead {v w : Column} {L : List Column} :
    under v (w::L) ↔ below v w ∨ under v L := by
  simp only [under,List.mem_cons]
  constructor
  · rintro ⟨x,h|h,e⟩
    · exact Or.inl (h ▸ e)
    exact Or.inr ⟨x,h,e⟩
  rintro (h|⟨x,h,e⟩)
  · exact ⟨w,Or.inl rfl,h⟩
  exact ⟨x,Or.inr h,e⟩

theorem zero {v : Column} : ¬under v [] := by simp [under]

theorem fee0110 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 0 1 10 bit y) (choices 0 1 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee0111 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 0 1 11 bit y) (choices 0 1 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1010 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 0 10 bit y) (choices 1 0 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1011 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 0 11 bit y) (choices 1 0 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1110 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 1 10 bit y) (choices 1 1 10) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem fee1111 (bit y : ℕ) (hb : bit ≤ 1) (hy : y < 2049) :
    under (profile 1 1 11 bit y) (choices 1 1 11) := by
  rcases show bit=0 ∨ bit=1 by omega with rfl|rfl <;>
    simp only [choices,withHead,zero,or_false,profile,below,price] <;>
    norm_num <;> split_ifs <;> first | omega | norm_num

theorem jointEarly {a c d bit y : ℕ} (shape : valid a c) (t : d=10 ∨ d=11)
    (hb : bit ≤ 1) (hy : y < 2049) : under (profile a c d bit y) (choices a c d) := by
  have e : (a=0 ∧ c=1) ∨ (a=1 ∧ c=0) ∨ (a=1 ∧ c=1) := by unfold valid at shape;omega
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases t with rfl|rfl
  · exact fee0110 _ _ hb hy
  · exact fee0111 _ _ hb hy
  · exact fee1010 _ _ hb hy
  · exact fee1011 _ _ hb hy
  · exact fee1110 _ _ hb hy
  · exact fee1111 _ _ hb hy

#print axioms jointEarly

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
