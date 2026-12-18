import Uniform2754HighSourceOrbitGap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def charged (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (g y : ℤ) (a : Fin n) :=
    ∃ i < h,∃ x,Many.marker f p t g i x a ∧ FrameOf.covers i x h y
def allotment (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (g : ℤ) (a : Fin n) :=
  (Ico 0 (g*size h)).filter (fun y => charged f p t h g y a)
def unpaid (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (g : ℤ) :=
  (Ico 0 (g*size h)).filter (fun y => ¬ Many.blocked f p t g h y)

theorem area : (g*size h).toNat ≤ (unpaid f p t h g).card + ∑ i,(allotment f p t h g i).card := by
  have sub : Ico 0 (g*size h) ⊆ unpaid f p t h g ∪ univ.biUnion (allotment f p t h g) := by
    intro y hy
    by_cases x : Many.blocked f p t g h y
    · obtain ⟨i,l,z,a,m,c⟩ := x
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hy,i,l,z,m,c⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,x⟩)
  simpa using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem occupancy (lo : 29 ≤ n) (hi : n ≤ 77) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024) :
    (g*size h).toNat-Wave.residual n (cap n) t h (g*size h).toNat ≤
      ∑ i,(allotment f p t h g i).card := by
  have frontier (x : ℤ) (m : x∈unpaid f p t h g) : f.openSite p t (46-t) h x := by
    obtain ⟨hy,u⟩ := mem_filter.mp m
    obtain ⟨a,b⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) x a b).resolve_left u
  have late : (unpaid f p t h g).card ≤ Wave.residual n (cap n) t h (g*size h).toNat := by
    rw [Wave.residual]
    split
    · rename_i last
      have z : unpaid f p t h g=∅ := by
        apply eq_empty_of_forall_notMem
        intro x m
        obtain ⟨_,_,e,b⟩ := frontier x m
        rw [show 46-t-h=0 by omega,Contacts.Joined] at e
        exact b e
      simp [z]
    apply Wave.vacancies (f:=f) (p:=p) (t:=t) (h:=h) (l:=0) (w:=(g*size h).toNat)
      (Fintype.card_fin n).le (forecast n lo hi).valid time (by omega) (by omega) _ _ frontier
    rw [zero_add,Int.toNat_of_nonneg (Int.mul_pos hg (size_pos h)).le]
    exact filter_subset _ _
  have u := area (f:=f) (p:=p) (g:=g) (t:=t) (h:=h)
  omega
#print axioms occupancy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
