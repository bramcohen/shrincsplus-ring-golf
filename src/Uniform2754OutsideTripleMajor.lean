import Uniform2754OutsideTripleResidualGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
open Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

/-- An observation window whose entire continuation could not be open.
The marker used here is one on the original tapes. -/
theorem windowHit {k : Fin 3} {j n h w : ℕ} {a : Bucket n} {r : Ticket}
    (d : deepAt j k n a r) (hi : n ≤ 28) (time : j+h ≤ 45)
    (price : Wave.window n (cap n) (46-(j+1+h)) w < w)
    (hw : w ≤ 2049) (l : ℤ) (lo : 0 ≤ l) (top : l+w ≤ size h) :
    ∃ (v : Fin n) (i : ℕ) (x z : ℤ), i < h ∧ l ≤ z ∧ z < l+w ∧
      (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v ∧ FrameOf.covers i x h z := by
  have no := Wave.noRun (p:=Event.tapes k a) (f:=firstFrame k r j) (l:=l) (h:=h) (t:=j+1)
    (Fintype.card_fin n).le (forecast n (needTriple k a r d) hi).limits
    (by omega) (by omega) hw price
  by_contra absent
  apply no
  intro z hz hu
  rw [show 46-(j+1)=45-j by omega]
  rcases firstCone k a r d h (by omega) z (by omega) (by omega) with ⟨i,ih,x,v,m,e⟩|e
  · exact (absent ⟨v,i,x,z,ih,hz,hu,m,e⟩).elim
  exact e

def touches (h w : ℕ) (l : ℤ) (i : ℕ) (x : ℤ) :=
  (2*x-1)*size (h-i-1) < l+w ∧ l < (2*x+1)*size (h-i-1)

/-- Compress a whole frontier to disjoint demands. They need not be a
partition. Every surviving outcome needs one separate helper per demand. -/
structure Grid (minAge h w m : ℕ) where
  start : Fin m → ℤ
  range : ∀ b, 0 ≤ start b ∧ start b+w ≤ size h
  disjoint : ∀ i x, minAge ≤ i → i < h → ∀ b c,
    touches h w (start b) i x → touches h w (start c) i x → b=c
  boundary : ∀ i x, minAge ≤ i → i < h → 10 < h → (x=0 ∨ x=size i) →
    ∀ b, ¬ touches h w (start b) i x

theorem count {k : Fin 3} {j n h w m age : ℕ} {a : Bucket n} {r : Ticket}
    (d : deepAt j k n a r) (hi : n ≤ 28) (time : j+h ≤ 45) (top : h ≤ 11)
    (price : Wave.window n (cap n) (46-(j+1+h)) w < w) (hw : w ≤ 2049)
    (g : Grid age h w m) (origin : k.val+j+age ≤ 6) : m ≤ n := by
  have marks (b : Fin m) :
      ∃ (v : Fin n) (i : ℕ) (x : ℤ), age ≤ i ∧ i < h ∧
        (firstFrame k r j).marker (Event.tapes k a) (j+1) i x v ∧
        touches h w (g.start b) i x := by
    obtain ⟨v,i,x,z,ih,hz,hu,mk,cv⟩ := windowHit d hi time price hw _ (g.range b).1 (g.range b).2
    have e := originAge mk
    exact ⟨v,i,x,by omega,ih,mk,cv.1.trans_lt hu,hz.trans_lt cv.2⟩
  choose v i x L U A T using marks
  have lt (b c : Fin m) (e : v b = v c) : ¬ i b < i c := by
    intro bad
    have q := A b
    rw [e] at q
    have u := U c
    obtain ⟨eq,ed⟩ := reuse q (A c) bad (by omega)
    exact g.boundary _ _ (L b) (U b) (by omega) ed b (T b)
  have inj : Function.Injective v := by
    intro b c e
    have z := lt b c e
    have z' := lt c b e.symm
    have eq : i b = i c := by omega
    have q := A b
    rw [e,eq] at q
    have u := U c
    have t := T b
    rw [eq,sameTime q (A c) (by omega)] at t
    exact g.disjoint _ _ (L c) u b c t (T c)
  simpa using Fintype.card_le_of_injective v inj

#print axioms count
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Major
