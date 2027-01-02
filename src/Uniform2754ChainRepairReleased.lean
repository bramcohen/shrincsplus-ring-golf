import Uniform2754ChainRepairSource
import Uniform2754ChainRepairUniform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
def directLag (d : ℕ) := min 9 (44-d)
def again (d : ℕ) (M : ℚ) := M / 2^(directLag d)

theorem siteLate {m n : ℕ} (h : m ≤ n) (u : n≤44) (l : directLag m ≤ n-m) :
    siteRate (n-m) ≤ 1/(2:ℚ)^(directLag m) := by
  have a : ∀ i : Fin 45,siteRate i.val≤1/(2:ℚ)^(min 9 i.val) := by decide +kernel
  refine (a ⟨n-m,by omega⟩).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (show directLag m ≤ min 9 (n-m) from
    le_min (min_le_left _ _) l)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {t d : ℕ}

def directMass (r : Run) (M : ℚ) := M / 2^(r.finalBit-r.first)

theorem paidAt (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤44) (u : Sparse play blank D (s+r.first) M) :
    Sparse play blank D (s+r.finalBit) (directMass r M) := by
  obtain ⟨a,b,c⟩ := Run.span v h
  have y := Paired.sparseStep play (r:=Choice.plain r) (s:=s) (w:=w) (n:=0)
    (fun _ => ()) {()} u (Subset.refl _) (fun x j => ⟨m x j,trivial⟩)
    (show r.first ≤ r.finalBit from by omega) (Nat.add_zero _) (show s+r.finalBit≤44 from by omega)
    (fun _ _ => mem_singleton_self _) (fun _ _ _ _ _ => ⟨rfl,funext fun i => Fin.elim0 i⟩)
  simpa only [directMass,Choice.shape,card_singleton,Nat.cast_one,one_mul,Nat.add_sub_add_left] using y

theorem directSource (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤44) :
    Sparse play blank D (s+r.finalBit) (directMass r (2^46)) := by
  obtain ⟨_,_,_⟩ := Run.span v h
  apply paidAt m h v stop
  apply freeSource (by omega)
  intro x j y k
  by_cases e : r.toll=1
  · exact (Reentry.contact (m x j) e).2.trans (Reentry.contact (m y k) e).2.symm
  have f : r.first=0 ∧ (r.atSlot 0).central=true := by
    cases r <;> simp [Run.toll,Run.first,Run.atSlot,Reentry.Event.central] at h e ⊢
    split_ifs <;> first | rfl | omega
  have z (x) (u : x∈D) := (sameCenter (play x) w s 0).mp
    (by rw [(m x u).2 0 (by decide)]; exact f.2)
  rw [f.1]; exact (z _ j).trans (z _ k).symm

structure Depart (w : Contacts.Path) (D : Finset Seed) (d : ℕ) (M : ℚ) : Prop where
  age : d≤36
  sparse : Sparse play blank D d M
  same : ∀ x∈D,∀ y∈D,(play x).site d=(play y).site d
  away : ∀ x∈D,Released (play x) w d 2

theorem leftBlock (m : ∀ x∈D,Models (play x) w s r) (h : r≠.dark) (v : r.valid)
    (stop : s+4≤36) (l : (r.atSlot 3).live≠true)
    (u : Sparse play blank D (s+r.finalBit) M) : Depart w D (s+r.finalBit) M := by
  have a := Run.span v h
  have k (x) (e : x∈D) : Choice.Matches (play x) w s (.plain r) := ⟨m x e,trivial⟩
  refine ⟨by omega,u,fun x j y e => Choice.releasedSame (k x j) (k y e) h l,?_⟩
  intro x j
  obtain ⟨z,f,g,t,a⟩ := Choice.released (k x j) h l
  have b : (Choice.plain r).radius ≤ 2 := by change (if r.wide then 2 else 1) ≤ 2;split <;> decide
  exact ⟨z,f,g,by omega,by omega⟩
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D S : Finset Seed} {r : Run} {M : ℚ} {t d : ℕ}
namespace Depart
variable (u : Depart w D d M)
include u

theorem cost : 0≤again d M := div_nonneg (sparseNonneg _ u.sparse) (by positivity)

theorem atSite (sub : S⊆D) (l : t≤44)
    (late : ∀ x∈S,d+directLag d≤t)
    (eq : ∀ x∈S,∀ y∈S,(play x).site t=(play y).site t) :
    Sparse play blank S t (again d M) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,m⟩
  · intro U q _
    have k : U=∅ := eq_empty_of_forall_notMem fun y j => notMem_empty _ (e ▸ q j)
    rw [k,card_empty,Nat.cast_zero,zero_mul];exact u.cost
  have v := late x m
  have h := Reentry.Partial.pin u.sparse sub (by omega : d≤t) l
    (fun y j => u.same y (sub j) x (sub m)) (fun y j => eq y j x m)
  apply sparseMono _ h (Subset.refl _)
  rw [again,←mul_one_div]
  exact mul_le_mul_of_nonneg_left (siteLate (by omega) l (by omega)) (sparseNonneg _ u.sparse)

theorem nextMark {i j n : ℕ} (h : d ≤ i) (l : i<36) (small : j≤8)
    (sub : S⊆D) (e : ∀ x∈S,inGroup (play x) w i 8 j n) :
    Club play w S i j (again d M) := by
  refine ⟨l,small,u.cost,fun x m => (e x m).hit,?_⟩
  intro V q eq
  refine u.atSite (q.trans sub) (by omega) ?_ eq
  intro x m
  obtain ⟨z,a,b,r⟩ := (e x (q m)).hit
  have p := size_pos j
  have k := (Reentry.Partial.limits (i:=i) (j:=j) (x:=z) (rev:= !w.dir i)
    h (u.away _ (sub (q m))) ⟨a,by omega,r⟩).2.1 le_rfl
  unfold directLag;omega

theorem run (v : r.valid8) (e : r.toll=1) :
    ((Reentry.Partial.pool play w D r).card:ℚ) ≤ bits8 r * again d M := by
  have z := u.age
  obtain ⟨_,l,b⟩ := Run.span8 v (show r≠.dark by rintro rfl;contradiction)
  let V := Reentry.Partial.pool play w D r
  have m (x : Seed) (h : x∈V) : Models8 (play x) w r := (mem_filter.mp h).2
  have y : Sparse play blank V (36+r.first8) (again d M) := by
    refine u.atSite (filter_subset _ _) (by omega) ?_ (fun x h y g =>
      (prescribedSite8 (m x h) e).trans (prescribedSite8 (m y g) e).symm)
    intro x h
    have a := Run.arriving8 v e
    rw [←(m x h).2 _ (by omega)] at a
    have demand : Reentry.Demand (play x) w (36+r.first8) := Or.inl ((arrivalEq _ _ _).mp a)
    rw [show 36+r.first8=d+(36+r.first8-d) by omega] at demand
    have := (ageNarrow (u.away x (mem_filter.mp h).1) le_rfl demand).1
    unfold directLag;omega
  rw [bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v (by rintro rfl;contradiction) y (Subset.refl _) m
end Depart
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D : Finset Seed} {M : ℚ} {d : ℕ}
namespace Depart
variable (u : Depart w D d M)
include u

theorem stamped {e : Pin} (hs : Flex.stamp w e) (c : Aux) :
    ((D.filter fun x => extendedSite (play x) c e.1=e.2).card:ℚ) ≤ again d M := by
  have a := u.age
  apply sparseCount (p:=play) (d:=min e.1 44)
  refine u.atSite (filter_subset _ _) (by omega) ?_ ?_
  · intro x j
    obtain ⟨m,k⟩ := mem_filter.mp j
    by_cases high : 44≤e.1
    · unfold directLag;omega
    have h : e.1≤44 := by omega
    rw [extendedSite,if_pos h] at k
    rw [min_eq_left h]
    obtain ⟨i,r,b,y,g,l,rfl⟩ := hs
    change d+directLag d ≤ 36+i.val+1+r
    have t := size_pos r
    have e : markAt (play x) w (36+i.val) r y := by
      refine ⟨g,by omega,?_⟩
      change (Reentry.Partial.frame w (36+i.val)).atSite r
        ((play x).site (36+i.val+1+r)) (1024+y)
      change (play x).site (36+i.val+1+r)=_ at k
      rw [k]; exact atTarget ..
    have := (Reentry.Partial.limits (i:=36+i.val) (j:=r) (x:=y)
      (rev:= !w.dir (36+i.val)) (by omega) (u.away _ m) e).2.1 le_rfl
    unfold directLag;omega
  intro x hx y hy
  have q := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases l : e.1≤44
  · simpa only [extendedSite,if_pos l,min_eq_left l] using q
  simp only [extendedSite,if_neg l] at q
  rw [min_eq_right (by omega : 44≤e.1)]
  exact singleStep q

theorem input (start : ∀ x∈D,(play x).site 36≠w.site 36) :
    Flex.Input play w D .pending (fun b => if b then again d M else M) := by
  have a := u.age
  refine ⟨Or.inl rfl,?_,fun x j => iff_of_false (start x j) (by decide),?_,?_,?_⟩
  · intro e;cases e
    · exact sparseNonneg play u.sparse
    exact u.cost
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using u.run v e
    cases r with
    | dark =>
      have low : ((Reentry.Partial.pool play w D .dark).card:ℚ) ≤ M :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (sparseCount u.sparse)
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using low
    | initial n => cases n <;> simp [Run.atSlot,Reentry.Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (u.atSite (t:=44) (filter_subset _ _) le_rfl
      (fun _ _ => by unfold directLag;omega)
      (fun _ m _ v => (mem_filter.mp m).2.trans (mem_filter.mp v).2.symm))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => u.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
end Depart
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
