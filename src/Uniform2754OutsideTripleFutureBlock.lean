import Uniform2754OutsideTripleWindowRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function Repair
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
variable {k : Fin 3} {s a c t : ℕ} {x y z r : Ticket} {l : ℤ}

private def tape (w : Path) : Tapes Unit := ⟨fun _ => w.site,fun _ => w.dir,fun _ => w.follows⟩
def block (k : Fin 3) (t : ℕ) (r : Ticket) (c a : ℕ) (l : ℤ) (x : Ticket) :=
  ∃ q : ℕ, l ≤ q ∧ (q:ℤ) < l + size a ∧ At k t r (c,q) x

private theorem liftEq {x y : ℤ} (e : Geometry.same x y)
    (u : x-y < 2049) (v : y-x < 2049) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (Geometry.different h v e).elim
  · exact h
  exact (Geometry.different h u e.symm).elim

private theorem cancelPow {x y : ℕ} (j : ℕ)
    (h : Nat.ModEq 2049 (x*2^j) (y*2^j)) : x%2049=y%2049 := by
  have v : Geometry.same ((x:ℤ)*2^j) ((y:ℤ)*2^j) := by
    unfold Geometry.same
    change (x*2^j)%2049=(y*2^j)%2049 at h
    exact_mod_cast h
  clear h
  induction j with
  | zero =>
    simp only [pow_zero,mul_one] at v
    unfold Geometry.same at v
    exact_mod_cast v
  | succ j ih =>
    simp only [pow_succ,←mul_assoc] at v
    rw [mul_comm ((x:ℤ)*2^j) 2,mul_comm ((y:ℤ)*2^j) 2] at v
    exact ih (Geometry.same_of_double v)

theorem blockUnique (mid : t+1+c = s+11+a) (hs : s+22 ≤ 44) (ha : a ≤ 11)
    (h : same k s x z) (g : same k s y z)
    (px : block k t r c a l x) (py : block k t r c a l y)
    (eq : read (Event.path k x) (s+11) a = read (Event.path k y) (s+11) a) : x=y := by
  obtain ⟨u,ul,uh,hx⟩ := px
  obtain ⟨v,vl,vh,hy⟩ := py
  let f := firstFrame k r t
  obtain ⟨w,wl,wh,e⟩ := FrameOf.advanceSite (f:=f) (p:=tape (Event.path k x))
    (a:=()) (t:=t+1) (i:=c) hx.2.2 (11-a)
  obtain ⟨b,bl,bh,d⟩ := FrameOf.advanceSite (f:=f) (p:=tape (Event.path k y))
    (a:=()) (t:=t+1) (i:=c) hy.2.2 (11-a)
  have endeq : (Event.path k x).site (t+1+(c+(11-a))) =
      (Event.path k y).site (t+1+(c+(11-a))) := by
    rw [show t+1+(c+(11-a)) = s+22 by omega]
    exact h.2.trans g.2.symm
  dsimp only [tape,Prod.snd] at e d
  rw [endeq] at e
  have m := e.trans d.symm
  have uv : u = v := by
    have bound := liftEq m (by interval_cases a <;> norm_num [Geometry.size] at wh bh uh vh ⊢ <;> omega)
      (by interval_cases a <;> norm_num [Geometry.size] at wh bh uh vh ⊢ <;> omega)
    interval_cases a <;> norm_num [Geometry.size] at bound wh bh <;> omega
  subst v
  have site := congrArg Fin.val (FrameOf.siteUnique hx.2.2 hy.2.2)
  dsimp only at site
  rw [mid,position _ (s+11) a,position (Event.path k y) (s+11) a,eq] at site
  apply unique h g hs
  apply Fin.ext
  have m' := cancelPow a (x:=((Event.path k x).site (s+11)).val)
    (y:=((Event.path k y).site (s+11)).val)
    (Nat.ModEq.add_right_cancel' (encode a (read (Event.path k y) (s+11) a)) site)
  rw [Nat.mod_eq_of_lt (Fin.isLt _),Nat.mod_eq_of_lt (Fin.isLt _)] at m'
  exact m' 

#print axioms blockUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
