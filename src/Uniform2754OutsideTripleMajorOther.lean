import Uniform2754OutsideTripleMajor
import Alias29CoverRoots
import Alias29PinCone
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

variable {n : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} {v : Fin n}
def spare (level : ℕ) (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (v : Fin n) :=
  ∀ i, i ≤ level → ∀ x, ¬ f.marker p t i x v

theorem followsSpare {level : ℕ} (limit : level ≤ 9) (e : f.atSite 0 (p.pos v t) 1) : spare level f p t v := by
  intro i hi x m
  have q := FrameOf.advanceSite (p:=p) (a:=v) (t:=t) (i:=0) e i
  rw [Nat.zero_add] at q
  obtain ⟨w,lo,up,r⟩ := q
  rw [Int.mul_one] at r
  have a := size_mono (hi.trans limit)
  change size i ≤ 512 at a
  exact altExclusion (a:=0) (b:=size i) r (by omega) (by omega)
    ⟨x,m.1,m.2.1,m.2.2.symm⟩

/-- An interior marker in the target half cannot serve the failed sibling's
frontier, even if it occurs at a different time. -/
theorem farSpare {level : ℕ} (limit : level ≤ 9) {i : ℕ} {x : ℤ} (e : f.atSite i (p.pos v (t+i)) (1024+x))
    (l : size i < x) (u : x ≤ 2*size i) (edge : x < 2*size i ∨ level ≤ 8) (hi : i ≤ 7) : spare level f p t v := by
  intro j hj y m
  have up := size_mono hi
  change size i ≤ 128 at up
  have uy := size_mono (hj.trans limit)
  change size j ≤ 512 at uy
  have a := size_pos i
  have b := m.1
  have c := m.2.1
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨d,rfl⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
    have eq : 2*size (i+(d+1)) = 2*size d * (2*size i) := by rw [splitSize];ring
    obtain ⟨z,g,_,hiZ,lo,top⟩ := enclosure
      (FrameOf.advanceSite (p:=p) (a:=v) (t:=t) e (d+1)) (by omega) u (by omega) eq
    have g1 := lo (by omega)
    have g2 : z < 1024 := by
      rcases edge with u | e8
      · have := top u
        omega
      have sm := size_mono (hj.trans e8)
      change size (i+(d+1)) ≤ 256 at sm
      omega
    exact altExclusion (a:=0) (b:=size (i+(d+1))) g (by omega) (by omega)
      ⟨y,b,c,m.2.2.symm⟩
  · subst j
    have q := e.symm.trans m.2.2
    exact different (by omega : 1024+y < 1024+x) (by omega) q.symm
  obtain ⟨d,rfl⟩ : ∃ d, i=j+(d+1) := ⟨i-j-1,by omega⟩
  obtain ⟨z,g,lo,top,_,_⟩ := enclosure (FrameOf.advanceSite m.2.2 (d+1))
    b c (size_pos j) (splitSize j d)
  exact altExclusion (a:=0) (b:=2*size (j+(d+1))) g (by omega) (by omega)
    ⟨x,by omega,u,e.symm⟩

private theorem budget : ∀ i : Fin 38, Wave.window 28 Wave.cap28 i.val 64 < 64 := by decide +kernel

theorem extra {level : ℕ} {k : Fin 3} {j : ℕ} {a : Bucket n} {r : Ticket} (d : deepAt j k n a r)
    (hi : n ≤ 28) (hj : j ≤ 37) (hl : level ≤ 9) (early : k.val+j ≤ 5 ∨ level ≤ 8) :
    ∃ v, spare level (firstFrame k r j) (Event.tapes k a) (j+1) v := by
  let g := firstFrame k r j
  let q := Event.tapes k a
  let w := Event.path k r
  have target : g.atSite 0 (w.site (j+1)) 1 := Partial.origin w j
  by_cases vis : Visited q (j+1) (w.site (j+1))
  · obtain ⟨v,e⟩ := vis
    rw [←e] at target
    exact ⟨v,followsSpare hl target⟩
  have root (z : ℤ) (lo : 0 ≤ z) (lt : z < 2) : g.openSite q (j+1) (46-(j+1)) 0 z := by
    rcases show z=0 ∨ z=1 by omega with rfl|rfl
    · rw [show 46-(j+1)=45-j by omega]
      exact (firstCone k a r d 0 (by omega) 0 le_rfl (by decide)).resolve_left
        (by rintro ⟨i,h,_⟩;omega)
    exact ⟨_,target,joinedSuffix q w (a:=Event.last ∘ a) (b:=Event.last r)
      (u:=Event.digits ∘ a) (v:=Event.digits r) (by omega) d.1.2 (fun t _ ht => d.1.1 t ht),vis⟩
  let left : ℤ := if level ≤ 8 then 384 else 320
  have price : Wave.window 28 Wave.cap28 (46-(j+1+8)) 64 < 64 := budget ⟨46-(j+1+8),by omega⟩
  have no := Wave.noRun (p:=q) (f:=g) (l:=left) (h:=8) (t:=j+1)
    ((Fintype.card_fin n).le.trans hi) Wave.valid28
    (by omega) (by omega) (by decide : 64 ≤ 2049) price
  by_contra bad
  apply no
  intro z lo lt
  have limits : (level ≤ 8 ∧ 384 ≤ z ∧ z < 448) ∨ (k.val+j ≤ 5 ∧ 320 ≤ z ∧ z < 384) := by
    unfold left at lo lt
    split_ifs at lo lt <;> omega
  rcases Many.frontier g q (j+1) 2 root 8 (by omega) z (by omega)
      (by change z < 512; omega) with ⟨i,ih,x,v,m,cv⟩|e
  · have b : 0 ≤ x := m.1
    have bounds : (i=0 ∧ x=1 ∧ k.val+j ≤ 5) ∨ (size i < x ∧ x ≤ 2*size i ∧ (x < 2*size i ∨ level ≤ 8)) := by
      interval_cases i <;> norm_num [FrameOf.covers,size] at cv ⊢ <;> omega
    rcases bounds with ⟨rfl,rfl,hk⟩|⟨l,u,ed⟩
    · have y := originAge (k:=k) (a:=a) (r:=r) (j:=j) (i:=0) (v:=v) (x:=1)
        ⟨b,by decide,m.2.2⟩
      omega
    exact (bad ⟨v,farSpare hl m.2.2 l u ed (by omega)⟩).elim
  exact e

#print axioms extra
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
