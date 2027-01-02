import Uniform2754OutsideTripleOverlapMarkerLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_pos different)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
section
variable {k : Fin 3} {t c u v m d a b : ℕ} {x y r : Ticket}

theorem apart (hv : v ≤ 11) (lo : a < b) (near : (b:ℤ) < a + size (11-v))
    (ha : At k t r (c,a) x) (hb : At k t r (c,b) y) :
    (Event.path k x).site (t+1+c+v) ≠ (Event.path k y).site (t+1+c+v) := by
  intro eq
  let f := firstFrame k r t
  obtain ⟨w,wl,wh,e⟩ := FrameOf.advanceSite (f:=f) (p:=solo k x) (a:=())
    (t:=t+1) (i:=c) ha.2.2 v
  obtain ⟨l,ll,lh,g⟩ := FrameOf.advanceSite (f:=f) (p:=solo k y) (a:=())
    (t:=t+1) (i:=c) hb.2.2 v
  have z : (solo k x).pos () (t+1+(c+v)) = (solo k y).pos () (t+1+(c+v)) := by
    rw [←Nat.add_assoc];exact eq
  rw [z] at e
  have s := e.trans g.symm
  dsimp only at s
  rw [mul_add,mul_add] at s
  have nn := size_pos v
  have q := mul_le_mul_of_nonneg_left (show (a:ℤ)+1 ≤ b by omega) (show 0 ≤ size v by omega)
  have p := mul_le_mul_of_nonneg_left (show (b:ℤ)+1 ≤ a + size (11-v) by omega)
      (show 0 ≤ size v by omega)
  rw [mul_add,mul_one] at q
  rw [mul_add,mul_one,mul_add,←size_add,show v+(11-v)=11 by omega] at p
  change _ ≤ _ + (2048:ℤ) at p
  exact different (by omega) (by omega) s

def segment (k : Fin 3) (t : ℕ) (r : Ticket) (c d v : ℕ) (x : Ticket) :=
  ∃ a, d ≤ a ∧ (a:ℤ) < d+size (11-v) ∧ At k t r (c,a) x

theorem segmentSite (hv : v ≤ 11) (hx : segment k t r c d v x)
    (hy : segment k t r c d v y)
    (eq : (Event.path k x).site (t+1+c+v) = (Event.path k y).site (t+1+c+v)) :
    (Event.path k x).site (t+1+c) = (Event.path k y).site (t+1+c) := by
  obtain ⟨a,al,ah,ax⟩ := hx
  obtain ⟨b,bl,bh,by'⟩ := hy
  rcases lt_trichotomy a b with l|l|l
  · exact (apart hv l (by omega) ax by' eq).elim
  · subst b;exact FrameOf.siteUnique ax.2.2 by'.2.2
  exact (apart hv l (by omega) by' ax eq.symm).elim
#print axioms segmentSite
end

variable {k : Fin 3} {t c u v m d a b : ℕ} {x y r : Ticket}


open Window.Bridge
variable {s : ℕ} {z : Ticket}

private theorem recoverBits {p q : Path} {l j : ℕ} (short : j ≤ 11) (beg : p.site l=q.site l)
    (last : p.site (l+j)=q.site (l+j)) : read p l j=read q l j := by
  have e := congrArg Fin.val last
  rw [position _ l j,position q l j,beg] at e
  apply faithful
  have l₁ := small j (read p l j)
  have l₂ := small j (read q l j)
  have limit := Nat.pow_le_pow_right (by decide : 0<2) short
  omega

theorem segmentUnique (pre : u ≤ 11) (post : v ≤ 11) (atMid : t+1+c=s+u)
    (endp : s+(u+v) ≤ 44) (hx : segment k t r c d v x) (hy : segment k t r c d v y)
    (h : Bridge.fixed k s (u+v) x z) (g : Bridge.fixed k s (u+v) y z) : x=y := by
  have last : (Event.path k x).site (s+u+v) = (Event.path k y).site (s+u+v) := by
    rw [Nat.add_assoc]
    exact h.2.trans g.2.symm
  have mid := segmentSite post hx hy (by rw [atMid];exact last)
  rw [atMid] at mid
  have a := recoverBits pre ((Bridge.start h.1 endp).trans (Bridge.start g.1 endp).symm) mid
  have b := recoverBits post mid last
  apply (draw k).injective
  refine Prod.ext (Prod.ext (h.1.1.trans g.1.1.symm) ?_) (h.1.2.1.trans g.1.2.1.symm)
  funext i
  by_cases o : i.val < s ∨ s+(u+v) ≤ i.val
  · exact (h.1.2.2 i o).trans (g.1.2.2 i o).symm
  change (Event.path k x).dir i.val = (Event.path k y).dir i.val
  by_cases l : i.val < s+u
  · have d := congrFun a ⟨i.val-s,by omega⟩
    simpa only [read,show s+(i.val-s) = i.val by omega] using d
  have d := congrFun b ⟨i.val-(s+u),by omega⟩
  simpa only [read,show s+u+(i.val-(s+u)) = i.val by omega] using d


set_option linter.constructorNameAsVariable false in
theorem segmentPrice (pre : u ≤ 11) (post : v ≤ 11) (atMid : t+1+c=s+u)
    (endp : s+(u+v) ≤ 44) (len : 12 ≤ u+v)
    (W : Ticket → ℚ) (nn : ∀ x,0 ≤ W x) (ok : ∀ x y, Bridge.fixed k s (u+v) x y → W x = W y) :
    (∑ x, if segment k t r c d v x then W x else 0) ≤
      1 / ((2^(u+v)/2049:ℕ):ℚ) * ∑ x,W x := by
  have p : 0 < (2^(u+v)/2049:ℕ) := by
    have q := Nat.pow_le_pow_right (by decide : 0<2) len
    omega
  refine disjointCharge _ (Bridge.fixed k s (u+v)) _ _ nn (by positivity) ?_ ?_
  · exact fun _ _ _ => segmentUnique pre post atMid endp
  intro x _
  rw [←sum_filter]
  have h := sum_le_sum (s:=univ.filter (Bridge.fixed k s (u+v) x))
    (fun y hy => (ok x y (mem_filter.mp hy).2).le)
  rw [sum_const,nsmul_eq_mul] at h
  have l := Bridge.count (s:=s) (m:=u+v) k endp x
  rw [one_div,le_inv_mul_iff₀ (Nat.cast_pos.mpr p)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (nn x)).trans h
#print axioms segmentPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
