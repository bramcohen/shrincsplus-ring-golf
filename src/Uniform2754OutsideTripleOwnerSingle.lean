import Uniform2754OutsideTripleOwnerRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
open Finset Contacts Batch Function Tensor Repair Returns
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_mono size_add)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {k : Fin 3} {t m c : ℕ} {x y z r : Ticket}

set_option linter.constructorNameAsVariable false
theorem keySingle (hc : c≤1) (h : fixed k (t+10+c) x z) (g : fixed k (t+10+c) y z)
    (hx : At k t r (0,c) x) (hy : At k t r (0,c) y)
    (eq : key k (t+1) x = key k (t+1) y) : x=y := by
  have site := FrameOf.siteUnique hx.2.2 hy.2.2
  change (Event.path k x).site (t+1) = (Event.path k y).site (t+1) at site
  have last : (Event.path k x).site (t+1+(9+c)) = (Event.path k y).site (t+1+(9+c)) := by
    rw [show t+1+(9+c) = t+10+c by omega]
    exact h.2.2.trans g.2.2.symm
  have bits : read (Event.path k x) (t+1) (9+c) = read (Event.path k y) (t+1) (9+c) := by
    have e := congrArg Fin.val last
    rw [position _ (t+1) (9+c),position (Event.path k y) (t+1) (9+c),site] at e
    apply faithful
    have lo := small (9+c) (read (Event.path k x) (t+1) (9+c))
    have hi := small (9+c) (read (Event.path k y) (t+1) (9+c))
    have u : 2^(9+c) ≤ (1024:ℕ) := Nat.pow_le_pow_right (by decide : 0<2) (show 9+c ≤ 10 by omega)
    omega
  apply (draw k).injective
  have initial := congrArg Prod.fst eq
  refine Prod.ext (Prod.ext initial ?_) (h.1.trans g.1.symm)
  funext i
  by_cases top : t+10+c ≤ i.val
  · exact (h.2.1 i top).trans (g.2.1 i top).symm
  change (Event.path k x).dir i.val = (Event.path k y).dir i.val
  by_cases l : i.val < t+1
  · have b := congrFun (congrArg Prod.snd eq) ⟨i.val,l⟩
    simpa only [key,read,zero_add] using b
  have b := congrFun bits ⟨i.val-(t+1),by omega⟩
  simpa only [read,show t+1+(i.val-(t+1)) = i.val by omega] using b

theorem upperSingle (hc : c ≤ 1) (k : Fin 3) (r z : Ticket) :
    ((univ.filter (fun x => At k t r (0,c) x)).filter
      (fun x => fixed k (t+10+c) x z)).card ≤ ceiling (Event.width k*2^(t+1)) := by
  let S := (univ.filter (fun x => At k t r (0,c) x)).filter (fun x => fixed k (t+10+c) x z)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    simp only [S,mem_filter,mem_univ,true_and] at hx
    refine le_trans ?_ (allSites_le (Event.width k) (t+1) ((Event.path k x).site (t+1)).val)
    apply card_le_card_of_injOn (key k (t+1))
    · intro y hy
      change y ∈ S at hy
      simp only [S,mem_filter,mem_univ,true_and] at hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [show (Event.path k x).site (t+1) = (Event.path k y).site (t+1) from FrameOf.siteUnique hx.1.2.2 hy.1.2.2]
      exact (endKey k (t+1) y).symm
    intro y hy w hw eq
    change y ∈ S at hy
    change w ∈ S at hw
    simp only [S,mem_filter,mem_univ,true_and] at hy hw
    exact keySingle hc hy.2 hw.2 hy.1 hw.1 eq
  change S.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _


theorem arith : ∀ k : Fin 3, ∀ t : Fin 27, ∀ b : Fin 2,
    6 ≤ k.val+t.val →
    ceiling (Event.width k*2^(t.val+1)) * (511+512*b.val) ≤
      Event.width k*2^(t.val+10+b.val)/2049 := by decide +kernel
#print axioms upperSingle

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
