import Uniform2754SmallPinPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
section
variable {n t j c : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}

private theorem reserveStable {L : List (Mark n)} {x y : Ticket} (a : Bucket n)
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


structure Free (L : List (Mark n)) (i : Fin n) (s m : ℕ) : Prop where
  turns : ∀ j∈D.times i ∪ D.starts i, j < s ∨ s+m ≤ j
  centers : ∀ j∈D.centers i, j ≤ s ∨ s+m ≤ j
  marks : ∀ a∈L, a.i=i → a.u+1+a.c ≤ s ∨ (s+m≤a.u+1+a.c ∧ a.u+1+a.c≤45)

set_option linter.constructorNameAsVariable false in
theorem pooled {L : List (Mark n)} {s u v b : ℕ}
    (supported : D.Supported k r W)
    (pre : u ≤ 11) (post : v ≤ 11) (atMid : t+1+c=s+u)
    (endp : s+(u+v) ≤ 44) (len : 12 ≤ u+v) (free : D.Free L i s (u+v))
    (d : Bucket n) :
    (∑ x, if segment k t r c b v x then weightedCost k r W L (update d i x) else 0) ≤
      1 / ((2^(u+v)/2049:ℕ):ℚ) * ∑ x,weightedCost k r W L (update d i x) := by
  refine segmentPrice pre post atMid endp len _ (fun x => mul_nonneg (supported.nn _) (indNN _)) ?_
  intro x y fix
  have last := Bridge.later fix 44 endp le_rfl
  refine congrArg₂ (· * ·) (supported.stable d i x y fix.1.2.1 last ?_ ?_)
    (reserveStable d fix.1.2.1 last ?_)
  · intro j hj
    refine Bridge.bridgeVisit fix endp j ?_ (free.turns j hj)
    rcases mem_union.mp hj with l|l
    · exact D.limit i _ l
    exact D.startsLt i _ l
  · intro j hj
    rcases free.centers j hj with before|after
    · exact Bridge.earlier fix endp j before
    exact Bridge.later fix j after (D.centersLe i j hj)
  intro m hm e
  rcases free.marks m hm e with before|after
  · exact Bridge.earlier fix endp _ before
  by_cases short : m.u+1+m.c ≤ 44
  · exact Bridge.later fix _ after.1 short
  have step45 : m.u+1+m.c = 45 := by omega
  have dir : (Event.path k x).dir 44 = (Event.path k y).dir 44 :=
    congrArg (fun p => p.2.1.1) fix.1.2.1
  rw [step45,Path.follows _ 44,Path.follows _ 44,last,dir]
#print axioms pooled
end

variable {n t j c : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {i : Fin n}

variable (D : Traffic n)
def widthRate (u v : ℕ) : ℚ := 1 / ((2^(u+v)/2049:ℕ):ℚ)

set_option linter.constructorNameAsVariable false in
theorem wholePrice {L : List (Mark n)} {s u l : ℕ}
    (supported : D.Supported k r W)
    (pre : u ≤ 11) (post : l ≤ 11) (depth : c ≤ l) (atMid : t+1+c=s+u)
    (endp : t+1+l ≤ 44) (len : 12 ≤ u+(l-c))
    (free : ∀ a, weightedCost k r W L a ≠ 0 → LeftAt k t r c (a i) → D.Free L i s (u+(l-c)))
    (d : Bucket n) :
    (∑ x, if LeftAt k t r c x then weightedCost k r W L (update d i x) else 0) ≤
      widthRate u (l-c) * ∑ x,weightedCost k r W L (update d i x) := by
  let F := weightedCost k r W L
  have nn (x) : 0 ≤ F (update d i x) := mul_nonneg (supported.nn _) (indNN _)
  by_cases hit : ∃ a, F a ≠ 0 ∧ LeftAt k t r c (a i)
  · obtain ⟨a,ne,h⟩ := hit
    refine le_trans ?_ (D.pooled (b:=0) supported pre (by omega) atMid (by omega) len (free a ne h) d)
    apply sum_le_sum
    intro x _
    split
    · rename_i m
      obtain ⟨b,less,atx⟩ := m
      have le : (b:ℤ) < Geometry.size (11-(l-c)) :=
        lt_of_lt_of_le (show (b:ℤ) < Geometry.size c by unfold Geometry.size;exact_mod_cast less)
          (Geometry.size_mono (by omega))
      rw [if_pos (show segment k t r c 0 (l-c) x from ⟨b,Nat.zero_le _,by simpa using le,atx⟩)]
    exact ite_nonneg (nn x) le_rfl
  have pos : 0 ≤ widthRate u (l-c) := by unfold widthRate;positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg pos (sum_nonneg fun x _ => nn _))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      hit ⟨update d i x,nz,by simpa only [update_self] using hx⟩ : F (update d i x) = 0).le
  exact le_rfl
#print axioms wholePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
