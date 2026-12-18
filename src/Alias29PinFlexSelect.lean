import Alias29PinFlexClubSum
import Alias29PinWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

def options (J j n : ℕ) : Finset ℤ :=
  (Icc 0 (size j/2)).filter (fun x => Wave.amount 512 10 j x - 2^(9-J) = n)
def inGroup (a w : Path) (i J j n : ℕ) :=
  ∃ x ∈ options J j n,a.site (i+1+j)=target (frame w i) j x
theorem inGroup.hit {a : Path} {i J j n : ℕ} (e : inGroup a w i J j n) :
    ∃ x,0 ≤ x ∧ x ≤ size j/2 ∧ (frame w i).atSite j (a.site (i+1+j)) (1024+x) := by
  obtain ⟨x,h,r⟩ := e
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h).1
  exact ⟨x,l,u,r.symm ▸ atTarget _ _ _⟩
def planned (a : H → Path) (w : Path) (s q z : ℕ) (d : Fin 4) (V : Finset H)
    (j n : H → ℕ) :=
  (Wave.threshold q z (s+d.val+1) (outerDepth d) ≤ ∑ k ∈ V,n k) ∧
  (∀ k ∈ V,(∑ b ∈ V,n b) < Wave.threshold q z (s+d.val+1) (outerDepth d)+n k) ∧
  ∀ k ∈ V, j k ≤ outerDepth d ∧ 0 < n k ∧ inGroup (a k) w (s+d.val) (outerDepth d) (j k) (n k)
theorem plan {a : H → Path} {s q z : ℕ} {d : Fin 4} {V : Finset H}
    (e : witnesses a w s q z d V) :
    ∃ j n, planned a w s q z d V j n := by
  let f := Wave.score (frame w (s+d.val)) (paths a) (s+d.val+1) (outerDepth d)
  have h (k : H) (hk : k ∈ V) : ∃ j, j ≤ outerDepth d ∧ 0 < f k ∧
      inGroup (a k) w (s+d.val) (outerDepth d) j (f k) := by
    have pos : 0 < f k := by
      have l := e.1.paid
      have b := e.1.trim k hk
      unfold f;omega
    obtain ⟨j,l,x,m,_,c,t⟩ := Wave.chosen pos
    exact ⟨j,l,pos,x,mem_filter.mpr ⟨mem_Icc.mpr ⟨m.1,t⟩,c.symm⟩,locate m.2.2⟩
  choose! j hj using h
  exact ⟨j,f,e.1.paid,e.1.trim,hj⟩
#print axioms plan

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
