import Uniform2754OutsideTripleOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
noncomputable section
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_mono size_add)
open scoped Classical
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
end
noncomputable section
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 22000
variable {k : Fin 3} {t c : ℕ} {r z : Ticket}
set_option linter.constructorNameAsVariable false

theorem upper (hc : c < 6) (k : Fin 3) (r z : Ticket) :
    ((univ.filter (fun x => Units.depth k t r x = c)).filter
      (fun x => fixed k (t+10) x z)).card ≤ ceiling (Event.width k*2^(t+1+c)) := by
  let S := (univ.filter (fun x => Units.depth k t r x = c)).filter (fun x => fixed k (t+10) x z)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    simp only [S,mem_filter,mem_univ,true_and] at hx
    refine le_trans ?_ (allSites_le (Event.width k) (t+1+c) ((Event.path k x).site (t+1+c)).val)
    apply card_le_card_of_injOn (key k (t+1+c))
    · intro y hy
      change y ∈ S at hy
      simp only [S,mem_filter,mem_univ,true_and] at hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [uniqueSite hc hx.2 hy.2 hx.1 hy.1]
      exact (endKey k (t+1+c) y).symm
    intro y hy w hw eq
    change y ∈ S at hy
    change w ∈ S at hw
    simp only [S,mem_filter,mem_univ,true_and] at hy hw
    exact keyUnique hc hy.2 hw.2 hy.1 hw.1 eq
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem charge {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] (R : X → X → Prop)
    (W : X → ℚ) (nn : ∀ x,0 ≤ W x) (stable : ∀ x y,R x y → W x = W y)
    {D N : ℕ} (pos : 0<D) (lo : ∀ x,D ≤ (univ.filter (R x)).card)
    (hi : ∀ y,((univ.filter P).filter (fun x => R x y)).card ≤ N) :
    (∑ x, if P x then W x else 0) ≤ (N:ℚ)/D * ∑ y,W y := by
  rw [←sum_filter,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr pos),sum_mul]
  have lower (x : X) : W x * D ≤ ∑ y, if R x y then W y else 0 := by
    rw [←sum_filter]
    refine le_trans ?_ (sum_le_sum (s:=univ.filter (R x))
      (fun y hy => (stable x y (mem_filter.mp hy).2).le))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lo x)) (nn x)
  refine (sum_le_sum (fun x _ => lower x)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi y)) (nn y)

set_option linter.constructorNameAsVariable false in
theorem price (ht : t ≤ 11) (hc : c < 6) (k : Fin 3) (r : Ticket) (W : Ticket → ℚ)
    (nn : ∀ x,0 ≤ W x) (ok : ∀ x y,fixed k (t+10) x y → W x = W y) :
    (∑ x, if Units.depth k t r x = c then W x else 0) ≤
      (if 6 ≤ k.val+t+c then (ceiling (Event.width k*2^(t+1+c)):ℚ) /
        ((Event.width k*2^(t+10)/2049:ℕ):ℚ) else 0) * ∑ x,W x := by
  split
  · refine charge (fun x => Units.depth k t r x = c) (fixed k (t+10)) W nn ok ?_ (count k (by omega : t+10 ≤ 44))
      (upper hc k r)
    have lo : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
    have b := Nat.mul_le_mul lo (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10 by omega))
    exact lt_of_lt_of_le (by decide : 0 < 16*2^10/2049) (Nat.div_le_div_right b)
  rename_i h
  rw [zero_mul]
  apply sum_nonpos
  intro x _
  split
  · rename_i z
    obtain ⟨u,_,a⟩ := Units.earlyDepth hc z
    exact False.elim (h a.2.1)
  exact le_rfl
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
