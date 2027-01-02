import Uniform2754OutsideTripleInteriorGroupMix
import Uniform2754OutsideTripleInteriorTraffic
import Uniform2754OutsideTripleInteriorGrouped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
open Finset Contacts Batch Tensor Function Window Schedule
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
section
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {e : Token}
variable {T : List ℕ} (D : Traffic n)

private theorem arithmetic {u v : ℕ} (lo : 9 ≤ u) (hi : u ≤ 11) (lv : 7 ≤ v) (hv : v ≤ 11) :
    (↑(ceiling (2^u) * ceiling (2^v)) : ℚ) / ↑(2^(u+v)/2049 : ℕ) = unit u v := by
  interval_cases u <;> interval_cases v <;> norm_num [ceiling,unit]

theorem deepLocal (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j ≤ 27) (mem : e ∈ tokens) (i : Fin n) :
    Repair.Local k j r W i e (unit (D.toSchedule.span (j+e.1) i) (duration j e.1)) := by
  let u := D.toSchedule.span (j+e.1) i
  let v := duration j e.1
  obtain ⟨lo,hi⟩ : 9 ≤ u ∧ u ≤ 11 := D.toSchedule.interval _ _
  have hc := ((mem_tokens _).mp mem).1
  have lv : 7 ≤ v := by unfold v duration; omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have endp : j+1+e.1+v ≤ 44 := by unfold v duration;omega
  intro a
  have nn (x) := supported.nn (update a i x)
  by_cases can : ∃ d, W d ≠ 0 ∧ At k j r e (d i)
  · obtain ⟨d,wd,hit⟩ := can
    have live := (D.beforeToken tight (supported.seen d wd) mem hit).1
    by_cases start : u ≤ j+1+e.1
    · let s := j+1+e.1-u
      have eq : j+1+e.1 = s+u := by unfold s;omega
      rw [←arithmetic lo hi lv hv]
      refine Bridge.price (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ nn ?_
      · intro x y hx hy
        rw [←eq]
        exact FrameOf.siteUnique hx.2.2 hy.2.2
      intro x y fix
      refine D.keepPrefix tight supported mem hit wd fix.1.2.1
        (Bridge.later fix 44 (by omega) le_rfl) ?_ ?_ a
      · intro z hz
        change z+u ≤ j+e.1 at hz
        exact Bridge.bridgeVisit fix (by omega) z (by omega) (by omega)
      intro z hz
      change z+u ≤ j+1+e.1 at hz
      exact Bridge.earlier fix (by omega) z (by omega)
    have no (z : ℕ) (hz : z ∈ D.times i) : False := by
      have room' : z+u ≤ j+e.1 := live z (mem_union_left _ hz)
      omega
    have eu : u=11 := by
      unfold u Schedule.span
      split_ifs with h₁ h₂
      · exact False.elim (no _ (mem_filter.mp h₁).2.2)
      · exact False.elim (no _ (mem_filter.mp h₂).2.2)
      rfl
    have ev : v=11 := by unfold v duration;omega
    have pos : 0 < Event.width k*2^(j+1+e.1+11)/2049 := by
      have width : 16 ≤ Event.width k := by fin_cases k <;> decide +kernel
      have le := Nat.mul_le_mul width (Nat.pow_le_pow_right (by decide : 0<2) (show 11 ≤ j+1+e.1+11 by omega))
      exact lt_of_lt_of_le (by decide : 0 < 16*2^11/2049) (Nat.div_le_div_right le)
    refine (Owner.charge (At k j r e) (Owner.fixed k (j+1+e.1+11)) _ nn ?_ pos
      (Owner.count k (by omega)) (Owner.upperDeep k r)).trans ?_
    · intro x y fix
      refine D.keepPrefix tight supported mem hit wd fix.1
        (Owner.later fix 44 (by omega) le_rfl) ?_ ?_ a
      · intro z hz
        change z+u ≤ j+e.1 at hz
        omega
      intro z hz
      change z+u ≤ j+1+e.1 at hz
      omega
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun x _ => nn x)
    change _ ≤ unit u v
    rw [eu,ev,show unit 11 11 = 1/2047 by norm_num [unit],
      div_le_div_iff₀ (Nat.cast_pos.mpr pos) (by norm_num),one_mul]
    have age : 6 ≤ k.val+(j+e.1) := by have := hit.2.1;omega
    rw [show j+1+e.1 = j+e.1+1 by omega]
    exact_mod_cast Owner.shortRoot k ⟨j+e.1,by omega⟩ age
  have p : 0 ≤ unit u v := by rw [←arithmetic lo hi lv hv];positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg p (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      can ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : W (update a i x) = 0).le
  exact le_rfl

variable {c l : ℕ} {E : Finset Token}
theorem clusterLocal (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j ≤ 27) (good : Cluster j c l E) (i : Fin n) (a : Bucket n) :
    (∑ x, if anyAt k j r E x then W (update a i x) else 0) ≤
      unit (D.toSchedule.span (j+c) i) (duration j c) * ∑ x,W (update a i x) := by
  let u := D.toSchedule.span (j+c) i
  let v := duration j c
  obtain ⟨lo,hi⟩ : 9 ≤ u ∧ u ≤ 11 := D.toSchedule.interval _ _
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have nn (x) := supported.nn (update a i x)
  by_cases can : ∃ d, W d ≠ 0 ∧ anyAt k j r E (d i)
  · obtain ⟨d,wd,e,mem,hit⟩ := can
    obtain ⟨tok,ec,low,high⟩ := good e mem
    by_cases early : duration j c=11
    · have only (y) (hy : y ∈ E) : y=e := by
        obtain ⟨_,eq,lo',hi'⟩ := good y hy
        rw [early] at high hi'
        exact Prod.ext (eq.trans ec.symm) (by omega)
      have iff (x) : anyAt k j r E x ↔ At k j r e x := by
        refine ⟨?_,fun p => ⟨_,mem,p⟩⟩
        rintro ⟨y,hy,p⟩
        rwa [only y hy] at p
      simpa only [iff,ec] using D.deepLocal supported tight hj tok i a
    have hc : c<10 := ec ▸ ((mem_tokens _).mp tok).1
    have endp : j+1+c+v ≤ 44 := by unfold v duration;omega
    let s := j+1+c-u
    have eq : j+1+c=s+u := by unfold duration at early;unfold s;omega
    rw [←arithmetic lo hi lv hv]
    refine Bridge.intervalPrice (s:=s) (k:=k) (by omega) (by omega) _ ?_ _ nn ?_
    · intro x y z hx hy fx fy
      have a : 11-duration j c ≤ 11 := by omega
      have back : 11-(11-duration j c)=v := by unfold v at *;omega
      refine Bridge.blockMid (z:=z) eq a ?_ ?_ (within good hx) (within good hy)
      · rwa [back]
      rwa [back]
    intro x y fix
    refine D.keepPrefix tight supported tok hit wd fix.1.2.1
      (Bridge.later fix 44 (by omega) le_rfl) ?_ ?_ a
    · intro z hz
      rw [ec] at hz
      change z+u ≤ j+c at hz
      exact Bridge.bridgeVisit fix (by omega) z (by omega) (by omega)
    intro z hz
    rw [ec] at hz
    change z+u ≤ j+1+c at hz
    exact Bridge.earlier fix (by omega) z (by omega)
  have p : 0 ≤ unit u v := by rw [←arithmetic lo hi lv hv];positivity
  refine le_trans (b:=0) (sum_nonpos ?_) (mul_nonneg p (sum_nonneg fun x _ => nn x))
  intro x _
  split
  · rename_i hx
    exact (Classical.byContradiction fun nz =>
      can ⟨update a i x,nz,by simpa only [update_self] using hx⟩ : W (update a i x) = 0).le
  exact le_rfl

#print axioms clusterLocal
end

variable {n j c l : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ} {E : Finset Token}
variable {A : Finset (Fin n)} {L : History n}
variable {T : List ℕ} (D : Traffic n)

private theorem fresh (ok : Available A L)
    {i : Fin n} (hi : i ∈ A) : ∀ z ∈ L, z.2 ≠ i := by
  induction ok with
  | start => simp
  | add _ _ _ ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl|l
    · exact (mem_erase.mp hi).1.symm
    exact ih (mem_erase.mp hi).2 _ l

theorem groupPivot (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) {i : Fin n} (hi : i∈A) :
    (∑ e∈E, mass W (realizes k j r ((e,i)::L))) ≤
      unit (D.toSchedule.span (j+c) i) (duration j c) * mass W (realizes k j r L) := by
  unfold mass
  rw [sum_comm]
  simp_rw [Schedule.groupSum good]
  apply pivot_bound _ _ i
  intro a
  have stable (x : Ticket) : realizes k j r L (update a i x) ↔ realizes k j r L a := by
    unfold realizes
    exact forall_congr' fun z => forall_congr' fun hz => by rw [update_of_ne (fresh ok hi z hz)]
  by_cases h : realizes k j r L a
  · simpa only [update_self,stable,h,and_true,if_true] using D.clusterLocal supported tight hj good i a
  simp only [stable,h,and_false,if_false,sum_const_zero,mul_zero,le_refl]

theorem clusterRow (supported : D.Supported k r W) (tight : D.Tight j T)
    (hj : j≤27) (good : Cluster j c l E) (ok : Available A L) :
    (∑ e∈E,∑ i∈A, mass W (realizes k j r ((e,i)::L))) ≤
      rate n j L.length (c,0) * mass W (realizes k j r L) := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i hi => D.groupPivot supported tight hj good ok hi)
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => ite_nonneg (supported.nn a) le_rfl)
  let v := duration j c
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have small : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
  have med : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
  have bound := tierSum (S:=A) (D.toSchedule.scarce (j+c) 9) (D.toSchedule.scarce (j+c) 10) small med
  rw [left n ok] at bound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
  intro i _
  unfold spanRate span v
  split_ifs <;> rfl

theorem withGuard (supported : D.Supported k r W) :
    D.Supported k r (fun a => W a * taken k r a) where
  nn a := mul_nonneg (supported.nn a) (indNN _)
  seen a h := supported.seen a (mul_ne_zero_iff.mp h).1
  stable a i x y eq site vis cen := by
    have d : tag k x = tag k y := Prod.ext site (congrArg (fun z => z.2.1) eq)
    have same : tag k ∘ update a i x = tag k ∘ update a i y := by
      funext l
      by_cases h : l = i
      · subst l; simp only [comp_apply,update_self,d]
      simp only [comp_apply,update_of_ne h]
    unfold taken
    rw [same,supported.stable a i x y eq site vis cen]

theorem scheduledGroups {T : List ℕ} (ρ : ℚ) (hr : 0 ≤ ρ) (supported : D.Supported k r W)
    (tight : D.Tight j T) (B : Narrow.GroupTable n j)
    (cap : ∀ L : List (Mark n), (∀ m∈L, m.y ≤ 2^m.c ∧ m.u+m.c ≤ 43 ∧ ∀ t∈T, t < m.u) →
      mass (weightedCost k r W L) (fun a => deepAt j k n a r ∧ ∀ t∈T, repair t k n a r) ≤
        ρ * ∑ a, weightedCost k r W L a)
    (pre : ∀ t∈T,t<j) (hj : j≤27) (hn : n≤28) :
    mass W (fun a => rest j k n a r ∧ ∀ t∈T,repair t k n a r) ≤
      ρ * (B.price 0 0 0 * ∑ a,W a * taken k r a) := by
  let P : Narrow.GroupBudget k j r (fun a => W a * taken k r a) :=
    { C := fun L => mass (fun a => W a * taken k r a) (realizes k j r L)
      base := fun _ => le_rfl
      row := by
        intro A L ok c l E good
        exact D.clusterRow (D.withGuard supported) tight hj good ok }
  have h := groupMix ρ hr W supported.nn P B cap pre hj hn
  have nil : ∀ a : Bucket n, realizes k j r [] a := by simp [realizes]
  simpa only [P,mass,nil,if_true] using h

#print axioms scheduledGroups
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic
