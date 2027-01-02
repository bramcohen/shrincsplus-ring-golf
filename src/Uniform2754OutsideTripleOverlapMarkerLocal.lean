import Uniform2754OutsideTripleOverlapMarkerGap
import Uniform2754OutsideTripleOwnerTraffic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
section
open Finset Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n t s c u : ℕ} {k : Fin 3} {r x y z : Ticket}

def LeftAt (k : Fin 3) (t : ℕ) (r : Ticket) (c : ℕ) (x : Ticket) :=
  ∃ b,b < 2^c ∧ At k t r (c,b) x

theorem leftDepth (hc : c<6) (hit : LeftAt k t r c x) : Units.depth k t r x = c := by
  obtain ⟨b,h,a⟩ := hit
  exact Units.depthEq ((mem_tokens _).mpr ⟨by change c<10;omega,h.le⟩) a

private theorem leftUnique (hc : c<6) (hi : u≤11) (eq : t+1+c=s+u)
    (endp : t+10 ≤ 44) (hx : LeftAt k t r c x) (hy : LeftAt k t r c y)
    (a : Bridge.fixed k s (u+(9-c)) x z) (b : Bridge.fixed k s (u+(9-c)) y z) :
    x=y := by
  have endEq : s+(u+(9-c))=t+10 := by omega
  have toOwn {w : Ticket} (h : Bridge.fixed k s (u+(9-c)) w z) :
      Owner.fixed k (t+10) w z := by
    rw [←endEq]
    exact ⟨h.1.2.1,fun i hi => h.1.2.2 i (Or.inr hi),h.2⟩
  have lx := leftDepth hc hx
  have ly := leftDepth hc hy
  have p := Owner.uniqueSite hc (toOwn a) (toOwn b) lx ly
  refine Owner.keyUnique hc (toOwn a) (toOwn b) lx ly (Prod.ext (a.1.1.trans b.1.1.symm) ?_)
  rw [eq] at p
  have e := congrArg Fin.val p
  have start := (Bridge.start a.1 (by omega)).trans (Bridge.start b.1 (by omega)).symm
  rw [position _ s u,position (Event.path k y) s u,start] at e
  have bits : read (Event.path k x) s u = read (Event.path k y) s u := by
    apply faithful
    have l := small u (read (Event.path k x) s u)
    have h := small u (read (Event.path k y) s u)
    have v := Nat.pow_le_pow_right (by decide : 0<2) hi
    omega
  change read (Event.path k x) 0 (t+1+c) = read (Event.path k y) 0 (t+1+c)
  funext i
  simp only [read,zero_add]
  by_cases low : i.val < s
  · let j : Fin 44 := ⟨i.val,by omega⟩
    exact (a.1.2.2 j (Or.inl low)).trans (b.1.2.2 j (Or.inl low)).symm
  have d := congrFun bits ⟨i.val-s,by omega⟩
  simpa only [read,show s+(i.val-s)=i.val by omega] using d

def priceAt (u c : ℕ) : ℚ := 1/((2:ℚ)^(u-2-c)-1)

private theorem arith (hc : c<6) (lo : 8≤u) (hi : u≤11) :
    0 < (2^(u+(9-c))/2049:ℕ) ∧
      1/((2^(u+(9-c))/2049:ℕ):ℚ) = priceAt u c := by
  interval_cases u <;> interval_cases c <;> norm_num [priceAt]

set_option linter.constructorNameAsVariable false in
theorem leftBridge (hc : c<6) (lo : 8≤u) (hi : u≤11) (eq : t+1+c=s+u) (endp : t+10 ≤ 44)
    (W : Ticket → ℚ) (nn : ∀ x,0≤W x)
    (ok : ∀ x y,Bridge.fixed k s (u+(9-c)) x y → W x = W y) :
    (∑ x, if LeftAt k t r c x then W x else 0) ≤ priceAt u c * ∑ x,W x := by
  obtain ⟨p,q⟩ := arith hc lo hi
  rw [←q]
  refine disjointCharge _ (Bridge.fixed k s (u+(9-c))) _ _ nn (by positivity) ?_ ?_
  · exact fun _ _ _ => leftUnique hc hi eq endp
  intro x _
  rw [←sum_filter]
  have h := sum_le_sum (s:=univ.filter (Bridge.fixed k s (u+(9-c)) x))
    (fun y hy => (ok x y (mem_filter.mp hy).2).le)
  rw [sum_const,nsmul_eq_mul] at h
  have l := Bridge.count (s:=s) (m:=u+(9-c)) k (by omega) x
  rw [one_div,le_inv_mul_iff₀ (Nat.cast_pos.mpr p)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (nn x)).trans h

#print axioms leftBridge
end

open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n t j c : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}

private theorem markedStable {L : List (Mark n)} {x y : Ticket} (a : Bucket n)
    (cols : (draw k x).2 = (draw k y).2)
    (last : (Event.path k x).site 44 = (Event.path k y).site 44)
    (pos : ∀ m∈L,m.i=i →
      (Event.path k x).site (m.u+1+m.c) = (Event.path k y).site (m.u+1+m.c)) :
    cost k r L (update a i x) = cost k r L (update a i y) := by
  have eq : tag k x = tag k y := Prod.ext last (congrArg (fun z => z.2.1) cols)
  have d : tag k ∘ update a i x = tag k ∘ update a i y := by
    funext l
    by_cases e : l=i
    · subst l; simp only [comp_apply,update_self,eq]
    simp only [comp_apply,update_of_ne e]
  unfold cost
  rw [d]
  apply congrArg Masks.ind
  apply propext
  refine and_congr Iff.rfl (forall_congr' fun m => imp_congr_right fun hm => ?_)
  by_cases e : m.i = i
  · simp only [e,update_self,At,pos m hm e]
  simp only [update_of_ne e]

variable (D : Traffic n)

private theorem ownerCost : ∀ k : Fin 3, ∀ t : Fin 10, ∀ c : Fin 6, ∀ w : Fin 4,
    6 ≤ k.val+t.val+c.val →
    ceiling (Event.width k*2^(t.val+1+c.val)) * (2^(8+w.val-2-c.val)-1) ≤
      Event.width k*2^(t.val+10)/2049 := by decide +kernel

private theorem ownerPrice (hc : c<6) (ht : t≤9) {u : ℕ} (lo : 8≤u) (hi : u≤11)
    (W : Ticket → ℚ) (nn : ∀ x,0≤W x)
    (ok : ∀ x y,Owner.fixed k (t+10) x y → W x = W y) :
    (∑ x, if LeftAt k t r c x then W x else 0) ≤ priceAt u c * ∑ x,W x := by
  refine le_trans ?_ ((Owner.price (t:=t) (c:=c) (by omega) hc k r W nn ok).trans ?_)
  · apply sum_le_sum
    intro x _
    split
    · rename_i h; rw [if_pos (leftDepth hc h)]
    exact ite_nonneg (nn x) le_rfl
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
  have pos : 1 < (2:ℚ)^(u-2-c) := one_lt_pow₀ (by norm_num) (by omega)
  unfold priceAt
  split
  · rename_i age
    have den : 0 < Event.width k*2^(t+10)/2049 := by
      have g : 16 ≤ Event.width k := by fin_cases k <;> decide
      have d := Nat.mul_le_mul g (Nat.pow_le_pow_right (by decide : 0<2) (show 10 ≤ t+10 by omega))
      omega
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr den) (sub_pos.mpr pos),one_mul]
    have p := ownerCost k ⟨t,by omega⟩ ⟨c,hc⟩ ⟨u-8,by omega⟩ age
    dsimp only at p
    rw [show 8+(u-8)=u by omega] at p
    have big : 1 ≤ (2:ℕ)^(u-2-c) := one_le_pow₀ (by decide)
    have h := (Nat.cast_le (α:=ℚ)).mpr p
    rw [Nat.cast_mul,Nat.cast_sub big,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  exact div_nonneg zero_le_one (sub_nonneg.mpr pos.le)

theorem markerLocal {L : List (Mark n)}
    (supported : D.Supported k r W) (hc : c<6) (ht : t≤34)
    (prior : j+2≤t)
    (ok : ∀ m∈L, m.y ≤ 2^m.c ∧ (m.u=j ∧ m.c≤1 ∨ t < m.u ∧ m.u+m.c ≤ 43))
    (i : Fin n) (d : Bucket n) :
    (∑ x, if LeftAt k t r c x then weightedCost k r W L (update d i x) else 0) ≤
      priceAt (D.postSpan j (t+c) L i) c * ∑ x,weightedCost k r W L (update d i x) := by
  let F := weightedCost k r W L
  let u := D.postSpan j (t+c) L i
  have nn (x) : 0 ≤ F (update d i x) := mul_nonneg (supported.nn _) (indNN _)
  obtain ⟨lo,hi⟩ := D.toSchedule.interval (t+c) i
  have bound : 8 ≤ u ∧ u ≤ D.toSchedule.span (t+c) i := by unfold u postSpan; split <;> omega
  by_cases hit : ∃ a, F a ≠ 0 ∧ LeftAt k t r c (a i)
  · obtain ⟨a,h,y,left,pin⟩ := hit
    have tok : (c,y)∈tokens := (mem_tokens _).mpr ⟨by change c<10;omega,left.le⟩
    obtain ⟨w,g⟩ := mul_ne_zero_iff.mp h
    obtain ⟨live,cen⟩ := D.clearLeft (supported.seen a w) tok left (by change c<9; omega) pin
    dsimp only at live cen
    have lim (l) (hl : l ∈ D.times i ∪ D.starts i) : l<44 := by
      rcases mem_union.mp hl with l|l
      · exact D.limit i _ l
      exact D.startsLt i _ l
    have z : holds k r L a := by
      by_contra no
      simp [cost,Masks.ind,no] at g
    have sep (m) (hm : m ∈ L) (e : m.i = i) :
        m.u+m.c+u ≤ t+c ∨ (t+10 ≤ m.u+1+m.c ∧ m.u+1+m.c ≤ 44) := by
      have p := z m hm
      rw [e] at p
      obtain ⟨ym,⟨pos,age⟩|⟨future,lim⟩⟩ := ok m hm
      · rw [pos] at p ⊢
        have g : (t+c=j+9 ∧ m.y=0) ∨ j+10≤t+c := oldPin tok pin prior age ym p
        have olds : i ∈ oldPins j (t+c) L :=
          mem_filter.mpr ⟨mem_univ _,m,hm,pos,e,fun _ => by omega⟩
        unfold u
        rw [postSpan,if_pos ⟨olds,by omega⟩]
        left;omega
      have gap := noFutureMark tok left (by change c<9;omega) pin future ym p
      omega
    by_cases start : u ≤ t+1+c
    · let s := t+1+c-u
      have eq : t+1+c=s+u := by unfold s;omega
      refine leftBridge hc bound.1 (bound.2.trans hi) eq (by omega) _ nn ?_
      intro x y fix
      have last := Bridge.later fix 44 (by omega) le_rfl
      refine congrArg₂ (· * ·) (supported.stable d i x y fix.1.2.1 last ?_ ?_)
        (markedStable d fix.1.2.1 last ?_)
      · intro j hj
        exact Bridge.bridgeVisit fix (by omega) j (lim j hj) (by have := live j hj;omega)
      · intro j hj
        rcases cen j hj with before|after
        · exact Bridge.earlier fix (by omega) j (by omega)
        exact Bridge.later fix j (by omega) (D.centersLe i j hj)
      intro m hm e
      rcases sep m hm e with before|after
      · exact Bridge.earlier fix (by omega) _ (by omega)
      exact Bridge.later fix _ (by omega) after.2
    refine ownerPrice hc (by omega) bound.1 (bound.2.trans hi) _ nn ?_
    intro x y fix
    have last := Owner.later fix 44 (by omega) le_rfl
    refine congrArg₂ (· * ·) (supported.stable d i x y fix.1 last ?_ ?_)
      (markedStable d fix.1 last ?_)
    · intro j hj
      exact Bridge.ownerVisit fix j (lim j hj) (by have := live j hj;omega)
    · intro j hj
      exact Owner.later fix j (by have := cen j hj;omega) (D.centersLe i j hj)
    intro m hm e
    have := sep m hm e
    exact Owner.later fix _ (by omega) (by omega)
  have pos : 0 ≤ priceAt u c := by
    exact div_nonneg zero_le_one (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update d i x,nz,by simpa only [update_self] using hx⟩ : F (update d i x) = 0).le
  exact le_rfl

#print axioms markerLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
