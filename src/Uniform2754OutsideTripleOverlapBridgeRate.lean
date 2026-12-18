import Uniform2754OutsideTripleOverlapBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
variable {k : Fin 3} {s u v : ℕ} {x y z : Ticket}

private def codePart (p : Path) (a m : ℕ) : Fin (ceiling (2^m)) :=
  ⟨encode m (read p a m) / 2049, by
    have l := small m (read p a m)
    unfold ceiling
    omega⟩

private theorem recover {p q : Path} {a m : ℕ} (beg : p.site a = q.site a)
    (finish : p.site (a+m) = q.site (a+m)) (eq : codePart p a m = codePart q a m) :
    read p a m = read q a m := by
  have e := congrArg Fin.val finish
  rw [position _ a m,position q a m,beg] at e
  have f := congrArg Fin.val eq
  dsimp only [codePart] at f
  apply faithful
  omega

private def key (k : Fin 3) (s u v : ℕ) (x : Ticket) :=
  (codePart (Event.path k x) s u,codePart (Event.path k x) (s+u) v)

private theorem unique (endp : s+(u+v) ≤ 44) (h : fixed k s (u+v) x z)
    (g : fixed k s (u+v) y z)
    (mid : (Event.path k x).site (s+u) = (Event.path k y).site (s+u))
    (eq : key k s u v x = key k s u v y) : x=y := by
  have a := recover ((start h.1 endp).trans (start g.1 endp).symm) mid (congrArg Prod.fst eq)
  have last : (Event.path k x).site (s+u+v) = (Event.path k y).site (s+u+v) := by
    rw [Nat.add_assoc]
    exact h.2.trans g.2.symm
  have b := recover mid last (congrArg Prod.snd eq)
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

private theorem filteredBound {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop)
    [DecidablePred P] (Q : X → Prop) [DecidablePred Q] (f : X → Y)
    (inj : ∀ x y, P x → P y → Q x → Q y → f x = f y → x = y) :
    ((univ.filter P).filter Q).card ≤ Fintype.card Y := by
  rw [←card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x hx y hy eq
  simp only [Finset.mem_coe,mem_filter,mem_univ,true_and] at hx hy
  exact inj x y hx.1 hy.1 hx.2 hy.2 eq

set_option linter.constructorNameAsVariable false in
theorem price (endp : s+(u+v) ≤ 44) (len : 12 ≤ u+v) (P : Ticket → Prop)
    [DecidablePred P]
    (site : ∀ x y, P x → P y → (Event.path k x).site (s+u) = (Event.path k y).site (s+u))
    (W : Ticket → ℚ) (nn : ∀ x,0 ≤ W x) (ok : ∀ x y, fixed k s (u+v) x y → W x = W y) :
    (∑ x, if P x then W x else 0) ≤ (↑(ceiling (2^u) * ceiling (2^v)) : ℚ) /
      ↑(2^(u+v)/2049 : ℕ) * ∑ x,W x := by
  have pos : 0 < (2^(u+v)/2049:ℕ) := by
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) len
    omega
  refine Owner.charge P (fixed k s (u+v)) W nn ok pos (count k endp) ?_
  intro z
  rw [← Fintype.card_fin (ceiling (2^u)),← Fintype.card_fin (ceiling (2^v)),
    ← Fintype.card_prod]
  refine filteredBound P (fun x => fixed k s (u+v) x z) (key k s u v) ?_
  intro x y px py h g eq
  exact unique endp h g (site x y px py) eq

#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Bridge
