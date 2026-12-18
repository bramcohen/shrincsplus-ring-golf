import Uniform2754OrdinaryHistoryFlight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def level (a c : ℕ) : Fin 3 → ℕ := ![a,1,c+1]
def startSite (c bit : ℕ) : Fin 3 → ℕ := ![1024,1025,(1024+2^c)*2+bit]

theorem namesStart {j n k} {a : Bucket n} {r : Ticket} {v : Names n}
    (h : pins j k a r v) :
    let f := firstFrame k r j
    let p := fun i => Event.path k (a (v.2 i))
    let bit := f.turnBit ((p 2).dir (j+1+near v.1))
    ∀ i,f.atSite (level (far v.1) (near v.1) i)
      ((p i).site (j+1+level (far v.1) (near v.1) i)) (startSite (near v.1) bit.toNat i) := by
  intro f p bit i
  obtain ⟨_,⟨_,_,l⟩,⟨_,_,m⟩,⟨_,_,n⟩⟩ := h
  fin_cases i
  · rw [add_zero] at l;exact l
  · exact m
  have e : f.atSite (near v.1) ((p 2).site (j+1+near v.1)) (1024+size (near v.1)) := n
  have q := f.stepSite e bit
  rw [show f.turnBit bit=(p 2).dir (j+1+near v.1) from unturn ..,←Path.follows] at q
  change f.atSite (near v.1+1) ((p 2).site (j+1+(near v.1+1)))
    (↑((1024+2^near v.1)*2+bit.toNat : ℕ))
  rw [←Nat.add_assoc]
  unfold size at q
  push_cast
  rw [mul_comm _ (2:ℤ)]
  exact q

variable {X : Type} {f : FrameOf} {p : X → Path} {S T : Finset X}
    {a c d age bit t y : ℕ} {M : ℚ}

theorem exactHead (h : valid a c) (l : legal d bit y) (i : Fin 3)
    (old : Sparse p blank S (t+level a c i) M) (sub : T ⊆ S)
    (start : ∀ j ∈ T,f.atSite (level a c i) ((p j).site (t+level a c i)) (startSite c bit i))
    (stop : ∀ j ∈ T,f.atSite d ((p j).site (t+d)) y)
    (limit : t+d ≤ 44) :
    Sparse p blank T (t+d) (M * endpoint a c d bit y i) := by
  have le : level a c i ≤ d := by
    have lo := l.1
    have ha := h.1
    have hc := h.2.1
    fin_cases i
    · exact show a ≤ d by omega
    · exact show 1 ≤ d by omega
    exact show c+1 ≤ d by omega
  have e : level a c i+(d-level a c i)=d := by omega
  have v : t+level a c i+(d-level a c i)=t+d := by omega
  have b := flightSparse (n:=d-level a c i) (y:=y) old sub start
    (fun j hj => by rw [e,v];exact stop j hj) l.2.2.1 (by omega)
  rw [v] at b
  fin_cases i
  · exact b
  · exact b
  exact b

theorem headFamily (h : valid a c) (l : legal d bit y) (lo : age ≤ d) (limit : t+d ≤ 44)
    (f : FrameOf) (p : X → Path) :
    ∃ w ∈ choices a c (clip age),∀ (i : Fin 3) (S T : Finset X) (M : ℚ),
      Sparse p blank S (t+level a c i) M → T ⊆ S →
      (∀ j ∈ T,f.atSite (level a c i) ((p j).site (t+level a c i)) (startSite c bit i)) →
      (∀ j ∈ T,f.atSite d ((p j).site (t+d)) y) →
      Sparse p blank T (t+d) (M * charge w i) := by
  obtain ⟨w,hw,e⟩ := quotedPoint h lo l
  refine ⟨w,hw,?_⟩
  intro i S T M old sub start stop
  exact sparseMono p (exactHead h l i old sub start stop limit) (Subset.refl _)
    (mul_le_mul_of_nonneg_left (e i).2 (sparseNonneg p old))

#print axioms namesStart
#print axioms headFamily
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
