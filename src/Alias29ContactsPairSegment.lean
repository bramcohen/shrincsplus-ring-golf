import Alias29ContactsPairChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Choice
open Contacts
set_option maxHeartbeats 780000
set_option maxRecDepth 6200

def site (w : Path) (s : ℕ) : Choice → Site
  | plain r => (destination w s r).1
  | muted i o _ => pairSite (w.site (s+i)) (w.dir (s+i-1)) o

variable {a w z : Path} {s i : ℕ} {x : Choice}
theorem need (m : Matches a w s x) (t : x.shape.toll=1) :
    Demand a w (s+x.shape.first) ∧ a.site (s+x.shape.first)=x.site w s := by
  cases x with
  | plain r =>
    have v := contact m.1 t
    exact ⟨Or.inl v.1,v.2⟩
  | muted i o b =>
    have h := m.2
    exact ⟨Or.inr ⟨s+i-1,o,by change s+i=_;omega,h.2.2.1⟩,h.2.2.1⟩

theorem fixed (m : Matches a w s x) (n : Matches z w s x)
    (l : x.shape.first ≤ i) (u : i < x.shape.finalBit) :
    a.dir (s+i)=z.dir (s+i) := by
  cases x with
  | plain r =>
    exact (prescribed m.1 l u).trans (prescribed n.1 l u).symm
  | muted j o b =>
    change j ≤ i at l
    change i < j+1 at u
    rw [show i=j by omega]
    exact m.2.2.2.2.trans n.2.2.2.2.symm

theorem released (m : Matches a w s x) (d : x.shape ≠ .dark)
    (off : (x.shape.atSlot 3).live ≠ true) :
    Released a w (s+x.shape.finalBit) x.radius := by
  cases x with
  | plain r =>
    have z := Run.span (r:=r) m.1.1 d
    obtain ⟨p,g⟩ := (Run.outOrLive (r:=r) m.1.1 d).resolve_left (fun f => off f.1)
    have u := leftSize (e:=r.atSlot (r.finalBit-1)) (m.1.2 _ (show r.finalBit-1 < 4 by omega)) p
    rw [g,show s+(r.finalBit-1)+1=s+r.finalBit by omega] at u
    exact u
  | muted i o b =>
    have q := quietSize m.2.2.2.1 (m.1.2 i m.2.1)
    rw [add_assoc] at q
    exact q

theorem releasedSame (m : Matches a w s x) (n : Matches z w s x)
    (d : x.shape ≠ .dark) (off : (x.shape.atSlot 3).live ≠ true) :
    a.site (s+x.shape.finalBit)=z.site (s+x.shape.finalBit) := by
  cases x with
  | plain r =>
    have y := Run.span (r:=r) m.1.1 d
    obtain ⟨p,_⟩ := (Run.outOrLive (r:=r) m.1.1 d).resolve_left (fun f => off f.1)
    have f := m.1.2 _ (show r.finalBit-1 < 4 by omega)
    have g := n.1.2 _ (show r.finalBit-1 < 4 by omega)
    simp only [slot,run] at f g
    have u := leave a w (s+(r.finalBit-1)) (by rw [f];exact p)
    have v := leave z w (s+(r.finalBit-1)) (by rw [g];exact p)
    rw [f] at u
    rw [g] at v
    have h := sameSite w u v
    rw [show s+(r.finalBit-1)+1=s+r.finalBit by omega] at h
    exact h
  | muted i o b =>
    change a.site (s+(i+1))=z.site (s+(i+1))
    rw [← add_assoc,a.follows,z.follows,m.2.2.2.1,n.2.2.2.1,m.2.2.2.2,n.2.2.2.2]

#print axioms need
#print axioms fixed
#print axioms released
#print axioms releasedSame
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Choice
-- probe orig032 1231
