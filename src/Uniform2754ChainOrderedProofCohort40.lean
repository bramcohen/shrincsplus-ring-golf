import Uniform2754ChainOrderedProofTeams
import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Fourth
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open Batch40

def ending (p : Fin 44) (g : List Tile) :=
  carried Coins.Forty.due (offFee p (generation g)) (carryPrice p (generation g))

theorem endNN (p : Fin 44) (g : List Tile) (a b : ℕ) : 0 ≤ ending p g a b := by
  have h (i j : ℕ) : 0 ≤ Coins.Forty.due i j := by
    let F : Fin i ↪ Fin (i+j) := ⟨fun x => ⟨x.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (fun z : Fin (i+j) => z.val) e)⟩
    simpa using dueNN univ (univ.map F) (subset_univ _)
  exact add_nonneg (mul_nonneg (shadowNN p (generation g) none) (h a b))
    (mul_nonneg (shadowNN p (generation g) (some true)) (h (a+1) b))

def inner (p : Fin 44) (g : List Tile) (W : Fin n → Rates) (S : Finset (Fin n)) :=
  (∏ i ∈ S,(W i).selected)*tally Sᶜ W (ending p g) 0 0

theorem innerNN (p : Fin 44) (g : List Tile) (S : Finset (Fin n)) :
    0 ≤ inner p g (fourRates v) S := by
  refine mul_nonneg (prod_nonneg fun i _ => v.rateNN i) (sum_nonneg fun L _ => ?_)
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (sum_nonneg fun K _ =>
    mul_nonneg (prod_nonneg fun i _ => Batch40.ratePos v i (some false)) (endNN _ _ _ _))
  unfold weightAt
  split
  · exact Batch40.ratePos v i (some true)
  exact Batch40.ratePos v i none
variable {m : Fin 9}

theorem batchInner (v : Population k n p.val x) (e : xs∈batches (p:=p) v m)
    (lo : 36≤p.val) (short : xs.length ≤ 10) :
    costOf (p:=p) v xs = inner p (xs.map Cover.forget) (fourRates v) (owners xs) := by
  obtain ⟨len,b,_,act⟩ := batchSpec (p:=p) v e
  have ne : xs≠[] := by intro q;rw [q,List.length_nil] at len;omega
  have last := List.getLast?_eq_some_getLast ne
  have eq := sliceEq v act lo _ (List.getLast_mem ne)
  have gen : generation (xs.map Cover.forget)=(xs.getLast ne).i := by
    simp only [generation,List.getLast?_map,last,Option.map_some,Option.getD_some]
    rfl
  rw [costOf,last,inner,ending,gen]
  simp only [eq,fourRates,Reentry.Uniform2754.HighSource.sizeFactor,
    if_neg (show ¬11≤xs.length by omega),one_mul]
  
def shapes (p : Fin 44) (m : Fin 9) (A : Finset (Fin n)) (W : Fin n → Rates) :=
  let d := m.val+3
  ∑ g ∈ templates (span p.val) d,
    ∑ S ∈ A.powersetCard d,(d.factorial:ℚ) * inner p g W S

theorem reindex (v : Population k n p.val x) (ord : ordered p m) (lo : 36≤p.val) (hi : p.val <40)
    (pos : ∀ g S,0 ≤ inner p g (fourRates v) S) :
    (∑ xs ∈ batches (p:=p) v m, costOf (p:=p) v xs) ≤ shapes p m (active v 40 (m.val+3)) (fourRates v) := by
  let d := m.val+3
  let A := active v 40 d
  let P := Equiv.Perm (Fin d)
  let B := templates (span p.val) d ×ˢ (A.powersetCard d ×ˢ (univ : Finset P))
  let F := fun y : List Tile × Finset (Fin n) × P => inner p y.1 (fourRates v) y.2.1
  have result : (∑ y ∈ B,F y)=shapes p m (active v 40 (m.val+3)) (fourRates v) := by
    simp only [B,F,A,shapes,sum_product,sum_const,card_univ,P,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,d]
  rw [←result]
  refine overcount _ B _ F (fun y _ => pos _ _) (fun L y =>
    L.map Cover.forget=y.1 ∧ owners L=y.2.1 ∧ Reentry.Uniform2754.HighSource.keys y.2.1 y.2.2=L.map Cover.Mark.key) ?_ ?_
  · intro L hL
    obtain ⟨len,b,hb,act⟩ := batchSpec (p:=p) v hL
    have short : L.length ≤ 10 := by
      unfold ordered at ord
      rw [if_neg (show ¬p.val ≤35 by omega)] at ord
      omega
    have z := menuCode act (span_le _) (Or.inr (by omega))
    change L.length=d at len
    have allow := eligible v 40 hi (span_le _) short hb act
    rw [len] at z allow
    obtain ⟨route,set,σ,code⟩ := z
    refine ⟨(L.map Cover.forget,owners L,σ),mem_product.mpr ⟨List.mem_toFinset.mpr route,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨allow,(mem_powersetCard.mp set).2⟩,mem_univ _⟩⟩,⟨rfl,rfl,code⟩,?_⟩
    exact (batchInner v hL lo short).le
  rintro a c y ⟨u,_,z⟩ ⟨w,_,q⟩
  exact uniqueMarks (u.trans w.symm) (z.symm.trans q)
#print axioms reindex

def basket40 (p : Fin 44) (m : Fin 9) (B : Multiset Rates) :=
  ∑ g ∈ templates (span p.val) (m.val+3),
    ((m.val+3).factorial:ℚ)*evaluate B (ending p g) (m.val+3) 0 0

theorem folded (A : Finset (Fin n)) (W : Fin n → Rates) :
    shapes p m A W = basket40 p m (inventory univ A W) := by
  unfold shapes basket40
  dsimp only
  apply sum_congr rfl
  intro g _
  rw [←compiled,family,univ_inter,mul_sum]
  exact sum_congr rfl (fun _ _ => rfl)

def cohort40 (p : Fin 44) (m : Fin 9) (v : Population k n p.val x) :=
  inventory univ (active v 40 (m.val+3)) (fourRates v)

def aggregate40 (k : Fin 3) (p : Fin 44) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ Reentry.Uniform2754.HighSource.LateCount.Full.regions k hn p.isLt x,
    let v := representative k hn p.isLt x H
    probability (Reentry.Uniform2754.HighSource.history v.H) * basket40 p m (cohort40 p m v)

def total40 (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  ∑ d : Fin 9,if ordered p d then scale k i *
      (Load.unitCap k * avg (aggregate40 k p d (Nat.succ_pos i.val))) else 0

theorem direct40 (k : Fin 3) (i : Fin 28) (lo : 36≤p.val) (hi : p.val<40) :
    Late.direct p k i ≤ total40 k p i := by
  refine (middle k i lo hi).trans ?_
  unfold total total40
  apply sum_le_sum
  intro d _
  split
  next ord =>
    apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common;positivity)
    apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    apply avgMono
    intro x
    unfold atRegion aggregate40
    apply sum_le_sum
    intro H _
    dsimp only
    unfold cohort40
    rw [←folded]
    exact mul_le_mul_of_nonneg_left (reindex _ ord lo hi (innerNN _ _)) (probNN _)
  exact le_rfl
#print axioms direct40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
