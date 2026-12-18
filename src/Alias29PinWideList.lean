import Alias29PinWidePart
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}


variable {a : H → Path} {s q z : ℕ}
def deficit (a : H → Path) (w : Path) (R : Ranks H) (s : ℕ) (d : Fin 4) :=
  ¬covered w a R (s+d.val)
def busy (a : H → Path) (w : Path) (s : ℕ) :=
  univ.filter fun k => ¬Models (a k) w s .dark
def requests (s q z : ℕ) (D : Fin 4 → Prop) :
    List (Fin 4) → Finset H → (H → Option Ticket) → Prop
  | [],_,o => o=fun _ => none
  | d::ds,A,o =>
    if D d then ∃ V t b, Disjoint A V ∧ Part s q z d A.card V t ∧
      requests s q z D ds (A ∪ V) b ∧ o=(fun j => if j ∈ V then some (t j) else b j)
    else requests s q z D ds A o
def Roster (s q z : ℕ) (D : Fin 4 → Prop) (A : Finset H) (o : H → Option Ticket) :=
  requests s q z D [0,1,2,3] A o
def meets (a : H → Path) (w : Path) (s : ℕ) (o : H → Option Ticket) :=
  ∀ k t,o k=some t → Models (a k) w s .dark ∧ t.keeps s (a k) w
theorem earlier {t : Ticket} {d : Fin 4} (l : t.d.val < d.val)
    {x : Path} (v : t.keeps s x w) : exposed x w s d := by
  obtain ⟨y,m,h,e⟩ := inGroup.hit v
  have := size_pos t.j
  exact Or.inr ⟨t.d,l,t.j,t.small,y,by omega,m,by omega,e⟩
theorem gather (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val))
    (ds : List (Fin 4)) (sort : ds.Pairwise (fun i j => i.val < j.val)) (A : Finset H)
    (inc : busy a w s ⊆ A) (paid : ∀ d ∈ ds,∀ k ∈ A,exposed (a k) w s d) :
    ∃ o,requests s q z (deficit a w R s) ds A o ∧ meets a w s o := by
  induction ds generalizing A with
  | nil => exact ⟨fun _ => none,by rw [requests],fun _ _ h => nomatch h⟩
  | cons d ds ih =>
    obtain ⟨lt,u⟩ := List.pairwise_cons.mp sort
    by_cases free : deficit a w R s d
    · obtain ⟨V,t,dis,h,hit⟩ := selectPart hs hq v ((e d).resolve_right free) free A
        (paid d List.mem_cons_self)
      have pay (i) (hi : i ∈ ds) (j) (hj : j ∈ A ∪ V) : exposed (a j) w s i := by
        rcases mem_union.mp hj with k|k
        · exact paid i (List.mem_cons_of_mem _ hi) j k
        exact earlier (t:=t j) (by rw [(h.2 j k).1];exact lt i hi) (hit j k)
      obtain ⟨b,f,m⟩ := ih u (A ∪ V) (inc.trans subset_union_left) pay
      refine ⟨fun j => if j ∈ V then some (t j) else b j,?_,?_⟩
      · rw [requests,if_pos free]
        exact ⟨V,t,b,dis,h,f,rfl⟩
      intro j t' ht
      dsimp only at ht
      split at ht
      · rename_i hj
        cases ht
        refine ⟨?_,hit j hj⟩
        by_contra bad
        exact disjoint_left.mp dis (inc (mem_filter.mpr ⟨mem_univ _,bad⟩)) hj
      exact m j t' ht
    rw [show requests s q z (deficit a w R s) (d::ds) A =
        requests s q z (deficit a w R s) ds A from by funext o;rw [requests,if_neg free]]
    exact ih u A inc (fun i hi => paid i (List.mem_cons_of_mem _ hi))
#print axioms gather

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
