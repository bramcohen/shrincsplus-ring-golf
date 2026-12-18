import Uniform2754OutsideTripleRepairBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

/-- Probe a new 37-site interval every 12 units, stopping in the left half. -/
def denseStart (b : ℕ) := b*12
def denseJump (e : Token) := (reach e+11)/12
def DenseHits (b : ℕ) (e : Token) : Prop :=
  lower e < (denseStart b:ℤ)+37 ∧ b < denseJump e
instance (b : ℕ) (e : Token) : Decidable (DenseHits b e) := by unfold DenseHits; infer_instance

theorem denseHits (b : ℕ) (e : Token) {z : ℤ}
    (l : (denseStart b:ℤ) ≤ z) (u : z < (denseStart b:ℤ)+37)
    (cv : FrameOf.covers e.1 e.2 10 z) : DenseHits b e := by
  rw [FrameOf.covers,show 10-e.1-1=9-e.1 by omega] at cv
  refine ⟨cv.1.trans_lt u,?_⟩
  have hh := l.trans_lt cv.2
  have hh' : denseStart b < reach e := by unfold reach; unfold size at hh; exact_mod_cast hh
  unfold denseStart at hh'
  unfold denseJump
  omega

private theorem check : ∀ i : Fin 36, Wave.window 28 Wave.cap28 i.val 37 < 37 :=
  by decide +kernel

variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}

private def byTime (f : FrameOf) (p : Tapes (Fin n)) (t m : ℕ) (z : ℤ) :=
  ∃ i, i < m ∧ i < 45-t ∧ ∃ x v, f.marker p (t+1) i x v ∧ FrameOf.covers i x m z

private theorem extend {f : FrameOf} {p : Tapes (Fin n)} {q : ℕ} (m : ℕ)
    (h : ∀ z, 0 ≤ z → z < size m → byTime f p q m z) :
    ∀ y, 0 ≤ y → y < size (m+1) → byTime f p q (m+1) y := by
  intro y lo hi
  rw [size_succ] at hi
  obtain ⟨i,l,w,x,v,mk,cv⟩ := h (y/2) (by omega) (by omega)
  obtain ⟨b,eq⟩ : ∃ b : Bool, 2*(y/2)+(b.toNat:ℤ) = y := by
    by_cases z : y%2=0
    · exact ⟨false,by simp;omega⟩
    exact ⟨true,by simp;omega⟩
  rw [←eq]
  exact ⟨i,by omega,w,x,v,mk,FrameOf.extendCover l cv b⟩

private theorem probe (d : repair t k n a r) (ht : t<44) (hn : n ≤ 28)
    {b : ℕ} (hb : b<40) :
    ∃ z, (denseStart b:ℤ) ≤ z ∧ z < (denseStart b:ℤ)+37 ∧
      byTime (firstFrame k r t) (Event.tapes k a) t 10 z := by
  let f := firstFrame k r t
  let p := Event.tapes k a
  have joined : Contacts.Joined p (45-t) (t+1) f.site :=
    d.1.resolve_right (fun e => d.2 (Or.inr e))
  have miss : ¬Visited p (t+1) f.site := fun e => d.2 (Or.inl e)
  have top : (denseStart b:ℤ)+37 ≤ size 10 := by change _ ≤ 1024; unfold denseStart;omega
  by_cases u : 10 ≤ 45-t
  · by_contra bad
    apply Wave.noRun (p:=p) (f:=f) (l:=denseStart b) (h:=10) (t:=t+1)
      ((Fintype.card_fin n).le.trans hn) Wave.valid28 (by omega) (by omega)
      (by decide : 37 ≤ 2049) (check ⟨46-(t+1+10),by omega⟩)
    intro z zl zu
    rw [show 46-(t+1)=45-t by omega]
    exact (f.frontier p (t+1) joined miss 10 u z (by omega) (zu.trans_le top)).resolve_left
      (by
        rintro ⟨i,ii,more⟩
        exact bad ⟨z,zl,zu,i,ii,ii.trans_le u,more⟩)
  have full (m : ℕ) (le : 45-t ≤ m) :
      ∀ y, 0 ≤ y → y < size m → byTime f p t m y := by
    induction m, le using Nat.le_induction with
    | base =>
      intro y lo hi
      obtain ⟨i,l,e⟩ := f.completeCover p (t+1) joined miss y lo hi
      exact ⟨i,l,l,e⟩
    | succ m _ ih => exact extend m ih
  exact ⟨denseStart b,le_rfl,by omega,full 10 (by omega) _ (by omega) (by omega)⟩

theorem denseCover (d : repair t k n a r) (ht : t<44) (hn : n ≤ 28)
    {b : ℕ} (hb : b<40) :
    ∃ e ∈ tokens, DenseHits b e ∧ ∃ h, At k t r e (a h) := by
  obtain ⟨z,l,u,i,ii,ti,x,v,mk,cv⟩ := probe d ht hn hb
  have age := originAge mk
  have nonneg := mk.1
  have lim := mk.2.1
  unfold size at lim
  have eq := Int.toNat_of_nonneg nonneg
  refine ⟨(i,x.toNat),(mem_tokens _).mpr ⟨ii,?_⟩,denseHits b _ l u ?_,v,by dsimp;omega,age,?_⟩
  · change x.toNat ≤ 2^i
    exact_mod_cast (eq.le.trans lim)
  · simpa only [eq] using cv
  · dsimp only; rw [eq]; exact mk.2.2

#print axioms denseCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
