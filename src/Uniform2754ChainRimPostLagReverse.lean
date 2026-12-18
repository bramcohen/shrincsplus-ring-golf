import Uniform2754ChainRimPostLagReturn

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
open Finset Contacts Cover Batch Paths Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000

private theorem childBit {f : FrameOf} {A B : Site} {h x y : ℕ} {s t : Bool}
    (target : f.atSite h B x) (helper : f.atSite h A y)
    (lt : x < 2^(h+1)) (eq : y = 1024+2^(h+1)) (le : h < 9)
    (hit : step A s = step B t) :
    x+1=2^(h+1) ∧ f.turnBit s=false ∧ f.turnBit t=true := by
  have l := f.stepSite helper (f.turnBit s)
  have r := f.stepSite target (f.turnBit t)
  rw [unturn,hit] at l
  rw [unturn] at r
  have c := l.symm.trans r
  have up : 2^(h+1) ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show h+1≤9 by omega)).trans (by decide)
  cases hs : f.turnBit s <;> cases ht : f.turnBit t <;>
    simp [hs,ht] at c ⊢ <;> omega

private theorem noLeft {d x z : ℕ} (d9 : d<9) (hx : x ≤ 512)
    (hz : z<2^(9-(d+1)))
    (land : ((2*(1024+2^(d+1)))*2^(9-(d+1))+z)%2049=1024+x) : False := by
  interval_cases d <;> norm_num at * <;> omega

variable {k : Fin 3} {j x d : ℕ} {a r : Ticket}

def prefixEnd (k : Fin 3) (j : ℕ) (r : Ticket) (d : ℕ) :=
  ∃ n : ℕ, n+1=2^(d+1) ∧
    (firstFrame k r j).atSite d ((Event.path k r).site (j+1+d)) n ∧
    (firstFrame k r j).turnBit ((Event.path k r).dir (j+1+d))=false

theorem reverseUsed (hx : x ≤ 512) (hit : At k j r (9,x) a) (d9 : d<9)
    (u : Used (unitTape (Event.path k a)) (Event.path k r) (j+1+d) ()) :
    prefixEnd k j r d ∧
      (Event.path k a).site (j+1+d+1) ≠ step ((Event.path k r).site (j+1+d)) false ∧
      (Event.path k a).site (j+1+d+1) ≠ step ((Event.path k r).site (j+1+d)) true := by
  have tok : (9,x) ∈ tokens := (mem_tokens _).mpr ⟨show 9 < 10 by decide,hx⟩
  obtain ⟨y,alt,h⟩ := usedVisit u
  have eq : y = 1024+2^(d+1) := ((windowCases tok hit d9.le (Or.inr alt) h).1 alt).2 d9
  obtain ⟨n,_,lt,target⟩ := cone (anchor k r j) d
  have no : ∀ b, (Event.path k a).site (j+1+d+1) ≠ step ((Event.path k r).site (j+1+d)) b := by
    intro b e
    rw [Path.follows] at e
    have dir := (childBit target h lt eq d9 e).2.1
    have s := (firstFrame k r j).stepSite h ((firstFrame k r j).turnBit ((Event.path k a).dir (j+1+d)))
    rw [unturn,←Path.follows,dir,eq] at s
    have l : (firstFrame k r j).atSite (d+1) ((Event.path k a).site (j+1+d+1))
        (↑(2*(1024+2^(d+1)):ℕ)) := by simpa using s
    have land := landing (y:=1024+x) (n:=9-(d+1)) l
      (by rw [show d+1+(9-(d+1))=9 by omega,show j+1+d+1+(9-(d+1))=j+1+9 by omega];exact hit.2.2)
      (by omega)
    exact noLeft d9 hx (index ..).isLt land
  refine ⟨?_,no false,no true⟩
  rcases u.2 with p|p|p
  · exact (no false p).elim
  · exact (no true p).elim
  obtain ⟨e,_,v⟩ := childBit target h lt eq d9 p
  exact ⟨n,e,target,by cases z : (firstFrame k r j).reverse <;>
     cases w : (Event.path k r).dir (j+1+d) <;>
     simp [FrameOf.turnBit,z,w] at v ⊢⟩

theorem prefixUnique {b : ℕ} (d9 : d<9) (b9 : b<9)
    (p : prefixEnd k j r d) (q : prefixEnd k j r b) : d=b := by
  wlog db : d < b generalizing d b
  · by_cases h : d=b
    · exact h
    exact (this b9 d9 q p (by omega)).symm
  obtain ⟨n,hn,site,bit⟩ := p
  obtain ⟨m,hm,finish,_⟩ := q
  have s := (firstFrame k r j).stepSite site ((firstFrame k r j).turnBit ((Event.path k r).dir (j+1+d)))
  rw [unturn,←Path.follows,bit] at s
  have l : (firstFrame k r j).atSite (d+1) ((Event.path k r).site (j+1+d+1))
      (↑(2*n:ℕ)) := by simpa using s
  have up : 2^(b+1) ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2)
      (show b+1≤9 by omega)).trans (by decide)
  have land := landing (y:=m) (n:=b-(d+1)) l
      (by rw [show d+1+(b-(d+1))=b by omega,show j+1+d+1+(b-(d+1))=j+1+b by omega];exact finish)
      (by omega)
  have lim : (2*n+2)*2^(b-(d+1)) = m+1 := by
    rw [show 2*n+2= (n+1)*2 by omega,hn,←pow_succ,←pow_add,
       show d+1+1+(b-(d+1))=b+1 by omega,hm]
  rw [add_mul] at lim
  have z := (index (firstFrame k r j) (Event.path k r) (j+1+d+1) (b-(d+1))).isLt
  rw [Nat.mod_eq_of_lt (by omega)] at land
  omega

#print axioms reverseUsed
#print axioms prefixUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag
