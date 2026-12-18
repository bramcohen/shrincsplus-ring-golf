import Uniform2754OutsideTripleOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_mono size_add)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {k : Fin 3} {t m c : ℕ} {x y z r : Ticket}

theorem uniqueSite (hc : c<6) (h : fixed k (t+10) x z) (g : fixed k (t+10) y z)
    (hx : Units.depth k t r x = c) (hy : Units.depth k t r y = c) :
    (Event.path k x).site (t+1+c) = (Event.path k y).site (t+1+c) := by
  obtain ⟨u,uh,a⟩ := Units.earlyDepth hc hx
  obtain ⟨v,vh,b⟩ := Units.earlyDepth hc hy
  let f := firstFrame k r t
  obtain ⟨w,wl,wh,e⟩ := FrameOf.advanceSite (f:=f) (p:=solo k x) (a:=())
    (t:=t+1) (i:=c) a.2.2 (9-c)
  obtain ⟨l,ll,lh,d⟩ := FrameOf.advanceSite (f:=f) (p:=solo k y) (a:=())
    (t:=t+1) (i:=c) b.2.2 (9-c)
  have eq : (solo k x).pos () (t+1+(c+(9-c))) = (solo k y).pos () (t+1+(c+(9-c))) := by
    rw [show t+1+(c+(9-c)) = t+10 by omega]
    exact h.2.2.trans g.2.2.symm
  rw [eq] at e
  have same := e.trans d.symm
  have cap : size (9-c) * (u:ℤ) ≤ 512 := by
    have z := mul_le_mul_of_nonneg_left (show (u:ℤ) ≤ size c by unfold size;exact_mod_cast uh)
      (show 0 ≤ size (9-c) by have := Geometry.size_pos (9-c);omega)
    rw [←size_add,show 9-c+c=9 by omega] at z
    exact z
  have cap' : size (9-c) * (v:ℤ) ≤ 512 := by
    have z := mul_le_mul_of_nonneg_left (show (v:ℤ) ≤ size c by unfold size;exact_mod_cast vh)
      (show 0 ≤ size (9-c) by have := Geometry.size_pos (9-c);omega)
    rw [←size_add,show 9-c+c=9 by omega] at z
    exact z
  have pos := Geometry.size_pos (9-c)
  have low := mul_nonneg (show 0 ≤ size (9-c) by omega) (Int.natCast_nonneg u)
  have low' := mul_nonneg (show 0 ≤ size (9-c) by omega) (Int.natCast_nonneg v)
  have high : size (9-c) ≤ 512 := size_mono (show 9-c ≤ 9 by omega)
  dsimp only at same
  rw [mul_add,mul_add] at same
  have uv : u=v := by
    rcases lt_trichotomy u v with h'|h'|h'
    · have z := mul_le_mul_of_nonneg_left (show (u:ℤ)+1 ≤ v by omega) (show 0 ≤ size (9-c) by omega)
      rw [mul_add,mul_one] at z
      exact False.elim (Geometry.different (by omega) (by omega) same)
    · exact h'
    have z := mul_le_mul_of_nonneg_left (show (v:ℤ)+1 ≤ u by omega) (show 0 ≤ size (9-c) by omega)
    rw [mul_add,mul_one] at z
    exact False.elim (Geometry.different (by omega) (by omega) same.symm)
  subst v
  exact FrameOf.siteUnique a.2.2 b.2.2

theorem keyUnique (hc : c<6) (h : fixed k (t+10) x z) (g : fixed k (t+10) y z)
    (hx : Units.depth k t r x = c) (hy : Units.depth k t r y = c)
    (eq : key k (t+1+c) x = key k (t+1+c) y) : x=y := by
  have site := uniqueSite hc h g hx hy
  have last : (Event.path k x).site (t+1+c+(9-c)) = (Event.path k y).site (t+1+c+(9-c)) := by
    rw [show t+1+c+(9-c) = t+10 by omega]
    exact h.2.2.trans g.2.2.symm
  have bits : read (Event.path k x) (t+1+c) (9-c) = read (Event.path k y) (t+1+c) (9-c) := by
    have e := congrArg Fin.val last
    rw [position _ (t+1+c) (9-c),position (Event.path k y) (t+1+c) (9-c),site] at e
    apply faithful
    have lo := small (9-c) (read (Event.path k x) (t+1+c) (9-c))
    have hi := small (9-c) (read (Event.path k y) (t+1+c) (9-c))
    have u : 2^(9-c) ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide : 0<2) (show 9-c ≤ 9 by omega)
    omega
  apply (draw k).injective
  have initial := congrArg Prod.fst eq
  refine Prod.ext (Prod.ext initial ?_) (h.1.trans g.1.symm)
  funext i
  by_cases top : t+10 ≤ i.val
  · exact (h.2.1 i top).trans (g.2.1 i top).symm
  change (Event.path k x).dir i.val = (Event.path k y).dir i.val
  by_cases l : i.val < t+1+c
  · have b := congrFun (congrArg Prod.snd eq) ⟨i.val,l⟩
    simpa only [key,read,zero_add] using b
  have b := congrFun bits ⟨i.val-(t+1+c),by omega⟩
  simpa only [read,show t+1+c+(i.val-(t+1+c)) = i.val by omega] using b

#print axioms keyUnique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
