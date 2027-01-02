import Uniform2754OrdinaryHistoryFlight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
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

theorem anchor (k : Fin 3) (r : Ticket) (j : ℕ) :
    (firstFrame k r j).atSite 0 ((Event.path k r).site (j+1)) 1 := by
  rw [Path.follows]
  cases e : (Event.path k r).dir j <;>
    simp [firstFrame,FrameOf.atSite,Sibling,orient,Geometry.same,size,e,step]

variable {w a : Path} {f : FrameOf} {t d : ℕ}

theorem cone (h : f.atSite 0 (w.site t) 1) (d : ℕ) :
    ∃ x : ℕ,2^d ≤ x ∧ x < 2^(d+1) ∧ f.atSite d (w.site (t+d)) x := by
  refine ⟨2^d+encode d (turned f w t d),Nat.le_add_right _ _,?_,?_⟩
  · rw [pow_succ]
    have := small d (turned f w t d)
    omega
  simpa only [zero_add,one_mul] using flight (x:=1) h d

theorem aliasWindow (h : f.atSite 0 (w.site t) 1)
    (u : AliasSite (a.site (t+d)) (w.site (t+d))) :
    ∃ y : ℕ,window d y ∧ f.atSite d (a.site (t+d)) y := by
  obtain ⟨x,l,r,e⟩ := cone h d
  have g : f.atSite d (a.site (t+d)) (↑(x+1024:ℕ)) ∨
      f.atSite d (a.site (t+d)) (↑(x+1025:ℕ)) := by
    cases q : f.reverse <;> simp [AliasSite,FrameOf.atSite,Geometry.same,orient,q] at u e ⊢ <;> omega
  rcases g with g|g
  · exact ⟨x+1024,Or.inr (by omega),g⟩
  exact ⟨x+1025,Or.inr (by omega),g⟩

theorem pairWindow (h : f.atSite 0 (w.site t) 1) (o : Bool) (d : ℕ) :
    ∃ y : ℕ,window (d+1) y ∧ f.atSite (d+1)
      (pairSite (w.site (t+d+1)) (w.dir (t+d)) o) y := by
  obtain ⟨x,l,r,e⟩ := cone h d
  have v := f.stepSite e (f.turnBit (w.dir (t+d)))
  rw [unturn,←Path.follows] at v
  let b := (f.turnBit (w.dir (t+d))).toNat
  let y := 2*x+1024+(if o then 2-2*b else 1)
  refine ⟨y,Or.inr ?_,?_⟩
  · have : b ≤ 1 := by unfold b;cases f.turnBit (w.dir (t+d)) <;> decide
    unfold y
    rw [pow_succ] at r
    rw [pow_succ _ (d+1),pow_succ _ d]
    split <;> omega
  unfold y b
  cases q : f.reverse <;> cases j : w.dir (t+d) <;> cases o <;>
    simp [FrameOf.atSite,Geometry.same,orient,q,FrameOf.turnBit,j,pairSite] at v ⊢ <;> omega

theorem demandWindow (h : f.atSite 0 (w.site t) 1)
    (hd : 1 ≤ d) (u : Demand a w (t+d)) :
    ∃ y : ℕ,window d y ∧ f.atSite d (a.site (t+d)) y := by
  rcases u with u|⟨l,o,p,q⟩
  · exact aliasWindow h (usedAlias _ _ u)
  obtain _|d := d
  · omega
  rw [q,show l=t+d by omega,←Nat.add_assoc]
  exact pairWindow h o d

#print axioms anchor
#print axioms demandWindow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
