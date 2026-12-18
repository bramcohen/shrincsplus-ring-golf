import Alias29ContactsEdges
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
variable {H : Type} [Fintype H] (p : Tapes H)
def supplied (t : ℕ) (x : Site) := ∀ b, ∃ a, Pair (p.pos a t) (step x b)
omit [Fintype H] in
theorem splitSupply {n t : ℕ} {x : Site} (s : Joined p (n+1) t x) (b : Bool) :
    (∃ a, Pair (p.pos a t) (step x b)) ∨
    (Joined p n (t+1) (step x b) ∧ ¬Visited p (t+1) (step x b)) := by
  rw [Joined] at s
  by_cases h : ∃ a, Pair (p.pos a t) (step x b)
  · exact Or.inl h
  right
  rcases s b with m|⟨a,e⟩
  · exact ⟨m,fun v => h (suppliedChild p (Or.inl v))⟩
  exact (h (suppliedChild p (Or.inr ⟨a,e⟩))).elim

omit [Fintype H] in
theorem oneLayer {t : ℕ} {x : Site} (q : supplied p t x) (v : ¬Visited p t x) (b : Bool) :
    ∃ a, (FrameOf.mk x false).marker p t 0 b.toNat a := by
  obtain ⟨a,f⟩ := q b
  have h := bitNat b
  refine ⟨a,h.1,h.2,?_⟩
  let F := FrameOf.mk x false
  have d : p.pos a t ≠ x := fun e => v ⟨a,e⟩
  rcases f with e|e
  · simpa only [F,Nat.add_zero,zero_add] using F.otherSite F.zeroSite b false d e.symm
  simpa only [F,Nat.add_zero,zero_add] using F.otherSite F.zeroSite b true d e.symm

omit [Fintype H] in
theorem nextLayer {t : ℕ} {x : Site} {b : Bool} (q : supplied p (t+1) (step x b))
    (v : ¬Visited p (t+1) (step x b)) (c : Bool) :
    ∃ a, (FrameOf.mk x false).marker p t 1 ((b.toNat:ℤ)+c.toNat) a := by
  obtain ⟨a,f⟩ := q c
  have h := bitNat b;have u := bitNat c
  unfold bit at h u
  refine ⟨a,by omega,show _ ≤ (2:ℤ) by omega,?_⟩
  let F := FrameOf.mk x false
  have r : F.atSite 1 (step x b) b.toNat := by
    have r := F.stepSite F.zeroSite b
    simp only [mul_zero,zero_add] at r
    exact r
  have d : p.pos a (t+1) ≠ step x b := fun e => v ⟨a,e⟩
  rcases f with e|e
  · exact F.otherSite r c false d e.symm
  exact F.otherSite r c true d e.symm

omit [Fintype H] in
theorem twoLayers {t : ℕ} {x : Site} (v : ¬Visited p t x)
    (h : ∀ b, (∃ a, Pair (p.pos a t) (step x b)) ∨
      (supplied p (t+1) (step x b) ∧ ¬Visited p (t+1) (step x b))) :
    ∀ z, 0 ≤ z → z < size 2 → (FrameOf.mk x false).blocked p t 2 z := by
  intro z lo hi
  change z < 4 at hi
  obtain ⟨b,c,rfl⟩ : ∃ b c : Bool, z = 2*(b.toNat:ℤ)+c.toNat := by
    interval_cases z
    · exact ⟨false,false,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩
    · exact ⟨true,true,rfl⟩
  rcases h b with q|⟨q,m⟩
  · obtain ⟨a,r⟩ := q
    have l := bitNat b
    let F := FrameOf.mk x false
    have d : p.pos a t ≠ x := fun e => v ⟨a,e⟩
    refine ⟨0,by decide,b.toNat,a,⟨l.1,l.2,?_⟩,?_⟩
    · rcases r with e|e
      · simpa only [F,Nat.add_zero,zero_add] using F.otherSite F.zeroSite b false d e.symm
      simpa only [F,Nat.add_zero,zero_add] using F.otherSite F.zeroSite b true d e.symm
    cases b <;> cases c <;> unfold FrameOf.covers <;> decide
  obtain ⟨a,d⟩ := nextLayer p q m c
  exact ⟨1,by decide,_,a,d,FrameOf.newCover 1 b.toNat c⟩

theorem twoSupply (cap : Fintype.card H ≤ 2) {n t : ℕ} {x : Site}
    (j : Joined p n t x) (v : ¬Visited p t x) : supplied p t x := by
  classical
  induction n generalizing t x with
  | zero => exact (v j).elim
  | succ n ih =>
    have e := twoLayers p v (fun b => (splitSupply p j b).imp_right
      (fun q => ⟨ih q.1 q.2,q.2⟩))
    obtain ⟨i,hi,a,m⟩ := FrameOf.edgeLeft (e 0 le_rfl (by decide))
    obtain ⟨k,hk,b,l⟩ := FrameOf.edgeRight (e _ (by decide) (by decide))
    have ne : a ≠ b := by
      intro h
      subst b
      have q := (FrameOf.oneMark m l (by omega) (by omega)).2
      have := size_pos k
      omega
    have all (d : H) : d=a ∨ d=b := by
      by_contra! w
      have c : ({d,a,b} : Finset H).card = 3 := by simp [ne,w.1,w.2]
      have := Finset.card_le_univ ({d,a,b} : Finset H)
      omega
    exact FrameOf.forcedEdges (h:=1) (by decide) (by omega) (by omega) m l (fun z l h => by
      obtain ⟨r,hr,y,j,n,q⟩ := e z l h
      exact ⟨r,hr,y,j,n,q,all j⟩)
#print axioms twoSupply
end
end Short2755.Primary.RootGame.Alias29.Contacts
