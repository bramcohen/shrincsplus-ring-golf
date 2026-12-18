import Uniform2754ChainPrefixProofMajor
import Uniform2754ChainOrderedProofNativeGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}

def band (b : ℕ) (y : Fin n → Status) (a : ℕ) :=
  univ.filter fun i => (Census.grouped b false (y i)).1=a

theorem bandEq {b : ℕ} {y : Fin n → Status} (leg : ∀ i,Paired.Legal (b+1) (y i))
    (a : ℕ) (hi : a≤2) : band b y a = atAge (b+1) y (a+1) := by
  ext i
  have valid := leg i
  simp only [band,atAge,mem_filter,mem_univ,true_and]
  cases h : y i with
  | pending => simp [Census.grouped,ageAt];omega
  | centered => simp [Census.grouped,ageAt] <;> omega
  | released r t rad mk =>
    rw [h] at valid
    simp only [Paired.Legal,Census.grouped,ageAt,Bool.false_eq_true,if_false] at valid ⊢
    split <;> simp only <;> omega

theorem centeredEq {b : ℕ} {y : Fin n → Status} (leg : ∀ i,Paired.Legal (b+1) (y i)) :
    band b y 5 = atAge (b+1) y 0 := by
  ext i
  have valid := leg i
  simp only [band,atAge,mem_filter,mem_univ,true_and]
  cases h : y i with
  | pending => simp [Census.grouped,ageAt]
  | centered => simp [Census.grouped,ageAt]
  | released r t rad mk =>
    rw [h] at valid
    simp only [Paired.Legal,Census.grouped,ageAt,Bool.false_eq_true,if_false] at valid ⊢
    split <;> simp only <;> omega

theorem aged {b : ℕ} {r : Fin n → Choice} {i : Fin n}
    (h : Paired.Legal b (g i)) (lo : 0 < (Census.grouped b false (Single.updated b g r i)).1)
    (hi : (Census.grouped b false (Single.updated b g r i)).1 < 4) :
    Single.updated b g r i=g i ∧ ageAt b (g i)=(Census.grouped b false (Single.updated b g r i)).1 := by
  have eq : Single.updated b g r i = g i := by
    simp only [Single.updated,afterwards,Status.after] at lo hi ⊢
    split_ifs at lo hi ⊢ <;> first | rfl | simp [Census.grouped] at lo hi
  refine ⟨eq,?_⟩
  rw [eq] at hi ⊢
  cases E : g i <;> rw [E] at hi <;> simp [Census.grouped,ageAt,apply_ite Prod.fst] at hi ⊢

theorem recentTag {b : ℕ} {r : Fin n → Choice} {i : Fin n}
    (h : Paired.Legal b (g i)) (eq : (Census.grouped b false (Single.updated b g r i)).1=0)
    (tag : badge (Single.updated b g r i) ≠ 1) : four r i := by
  simp only [Single.updated,afterwards,Status.after] at eq tag
  split_ifs at eq tag
  · cases e : g i <;> rw [e] at h eq <;> simp [Census.grouped,Paired.Legal] at h eq
    split at eq <;> simp only at eq <;> omega
  · simp [badge] at tag
  by_contra ne
  simp [badge,Paired.premium,mark4,ne] at tag

def countAt (y : Fin n → ℕ × ℕ) (a : ℕ) :=
  (univ.filter fun i => (y i).1=a).card

structure Counts (w v : Window) (y : Fin n → ℕ × ℕ) : Prop where
  kind : ∀ i,(y i).1 ≤ 5 ∧ ((y i).2=1 ∨ (y i).2=2 ∨ (y i).2=4)
  plain : ∀ i,4≤(y i).1 → (y i).2=1
  unique : ∀ i j, (y i).1=(y j).1 → (y i).2≠1 → (y j).2≠1 → i=j
  center : countAt y 5=v.k
  x : countAt y 0=v.x
  yCount : countAt y 1=v.y
  z : countAt y 2≤v.z
  old : countAt y 3≤w.z
  fees : ∀ i, (y i).2≤budget (if (y i).1=0 then v.tx else if (y i).1=1 then v.ty
    else if (y i).1=2 then w.ty else w.tz)

theorem details {b : ℕ} {s : Status} (h : Paired.Legal (b+1) s) :
    let y := Census.grouped b false s
    y.1≤5 ∧ (y.2=1 ∨ y.2=2 ∨ y.2=4) ∧ (4≤y.1 → y.2=1) ∧ (y.1<4 → y.2=badge s) := by
  have t := (legalAge h).2
  cases s with
  | pending => simp [Census.grouped]
  | centered => simp [Census.grouped]
  | released a i r m =>
    simp only [Census.grouped,badge,Bool.false_eq_true,if_false] at t ⊢
    split
    · simp
    simp only [Prod.fst,Prod.snd]
    exact ⟨by omega,t,by intro h;omega,fun _ => trivial⟩

theorem tally {g : Fin n → Status} (h : Tracks b.val g w) (x : Choices g u b.val f (role l))
    (e : weight g u b.val (pickBand g (picked x)) ≠ 0) :
    let r := picked x
    Counts w (Single.projectedWindow w n (engaged r).card (stays r) m)
      (Census.grouped b.val false ∘ Single.updated b.val g r) := by
  intro r
  let y := Single.updated b.val g r
  let t := Census.grouped b.val false ∘ y
  let v := Single.projectedWindow w n (engaged r).card (stays r) m
  have flow : Flow b.val u g r :=
    ⟨h.reach.1,e,fun j => noIdle (y:=picked x j) (s:=g j) (u:=u) (f:=f)
      (l:=role l j) (List.get_mem ..),onlyFour x⟩
  have leg : ∀ i,Paired.Legal (b.val+1) (y i) := (persist4 h.reach.1 (onlyFour x) flow.idle).1
  have D (i) := details (leg i)
  have U := updatedWindow h x e
  dsimp only at U
  have moved : (engaged (picked x)).card=w.k+load (pickBand g (picked x)) false+load (pickBand g (picked x)) true := by
    rw [moveCount h.reach.1 flow.idle,h.k]
  rw [←moved] at U
  obtain ⟨center,live,recent,old,a0,a1⟩ := U
  have ages (i : Fin n) (lo : 0<(t i).1) (hi : (t i).1<4) :
      y i=g i ∧ ageAt b.val (g i)=(t i).1 := aged (r:=r) (h.reach.1.1 i) lo hi
  have ni (i : Fin n) (nd : (t i).2≠1) : (t i).1 < 4 ∧ badge (y i)≠1 := by
    have hi : (t i).1 < 4 := Nat.lt_of_not_ge (fun u => nd ((D i).2.2.1 u))
    exact ⟨hi, fun q => nd (((D i).2.2.2 hi).trans q)⟩
  change Counts w v t
  refine ⟨fun i => ⟨(D i).1,(D i).2.1⟩,fun i => (D i).2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j eq ki kj
    obtain ⟨li,si⟩ := ni i ki
    obtain ⟨lj,sj⟩ := ni j kj
    by_cases zero : (t i).1=0
    · exact onlyFour x i j (recentTag (r:=r) (h.reach.1.1 i) zero si)
        (recentTag (r:=r) (h.reach.1.1 j) (eq.symm.trans zero) sj)
    obtain ⟨hi,ei⟩ := ages i (by omega) li
    obtain ⟨hj,ej⟩ := ages j (by omega) lj
    rw [hi] at si
    rw [hj] at sj
    exact h.reach.2 i j (by omega) (by omega) si sj
  · exact congrArg Finset.card (centeredEq leg) |>.trans center
  · exact congrArg Finset.card (bandEq leg 0 (by decide)) |>.trans live
  · exact congrArg Finset.card (bandEq leg 1 (by decide)) |>.trans recent
  · exact (congrArg Finset.card (bandEq leg 2 (by decide))).trans_le old
  · refine le_trans (card_le_card ?_) h.z
    intro i mi
    have b3 : (t i).1=3 := (mem_filter.mp mi).2
    exact mem_filter.mpr ⟨mem_univ _,(ages i (by omega) (by omega)).2.trans b3⟩
  intro i
  by_cases hi : (t i).1<4
  · have q : (t i).2=badge (y i) := (D i).2.2.2 hi
    rw [q]
    by_cases z : (t i).1=0
    · rw [if_pos z]
      have e0 : i∈band b.val y 0 := mem_filter.mpr ⟨mem_univ _,z⟩
      rw [bandEq leg 0 (by decide)] at e0
      exact a0 i (mem_filter.mp e0).2
    obtain ⟨same,eq⟩ := ages i (by omega) hi
    rw [if_neg z,same]
    split_ifs <;> first | exact h.tx i (by omega) | exact h.ty i (by omega) | exact h.tz i (by omega)
  rw [(show (t i).2=1 from (D i).2.2.1 (Nat.le_of_not_gt hi))]
  unfold budget
  split_ifs <;> omega
#print axioms tally
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
