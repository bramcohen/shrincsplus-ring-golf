import Uniform2754ChainLateProofDominance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def tailProduct (w : Fin 11 → Mask → ℚ) (b : ℕ) (d : Pattern) :=
  ∏ i ∈ univ.filter (fun i : Fin 11 => b ≤ i.val), w i (d i)

theorem peel (w : Fin 11 → Mask → ℚ) (b : Fin 11) (d : Pattern) :
    tailProduct w b.val d = w b (d b) * tailProduct w (b.val+1) d := by
  have h : univ.filter (fun i : Fin 11 => b.val ≤ i.val) =
      insert b (univ.filter (fun i : Fin 11 => b.val+1 ≤ i.val)) := by
    ext i
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  rw [tailProduct,h,prod_insert (by simp),tailProduct]

def continues (A : Fin 11 → Bool → Finset Mask) (b : ℕ) (u : Bool) (d : Pattern) :=
  (∀ i : Fin 11, i.val=b → d i ∈ A i u) ∧
  ∀ i l : Fin 11, b ≤ i.val → l.val=i.val+1 → d l ∈ A l (Reentry.Paired.pending (d i))

theorem chainUpper (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ A b u, w b d * V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u)
    (t b : ℕ) (count : b+t=11) (u : Bool) (S : Finset Pattern)
    (allowed : ∀ d ∈ S, continues A b u d)
    (unique : ∀ d ∈ S, ∀ e ∈ S, (∀ i : Fin 11, b ≤ i.val → d i = e i) → d=e) :
    ∑ d ∈ S, tailProduct w b d ≤ V b u := by
  induction t generalizing b u S with
  | zero =>
    have eq : b=11 := by omega
    subst b
    have small : S.card ≤ 1 := card_le_one.mpr fun d hd e he =>
      unique d hd e he (fun i h => by omega)
    have empty : univ.filter (fun i : Fin 11 => 11 ≤ i.val) = ∅ := by
      ext i
      simp [i.isLt]
    simp only [tailProduct,empty,prod_empty,sum_const,nsmul_eq_mul,mul_one]
    exact le_trans (by exact_mod_cast small : (S.card:ℚ) ≤ 1) (last u)
  | succ t ih =>
    let i : Fin 11 := ⟨b,by omega⟩
    have maps (d) (hd : d ∈ S) : d i ∈ A i u := (allowed d hd).1 i rfl
    rw [← sum_fiberwise_of_maps_to maps (tailProduct w b)]
    refine le_trans (sum_le_sum ?_) (step i u)
    intro m _
    let T := S.filter (fun d => d i=m)
    have sub (d) (hd : d ∈ T) : d ∈ S ∧ d i=m := mem_filter.mp hd
    have rest : ∀ d ∈ T, continues A (b+1) (Reentry.Paired.pending m) d := by
      intro d hd
      have h := (allowed d (sub d hd).1).2
      refine ⟨fun l hl => ?_,fun a l ha hl => h a l (by omega) hl⟩
      rw [← (sub d hd).2]
      exact h i l le_rfl hl
    have inj : ∀ d ∈ T, ∀ e ∈ T, (∀ a : Fin 11, b+1 ≤ a.val → d a=e a) → d=e := by
      intro d hd e he eq
      apply unique d (sub d hd).1 e (sub e he).1
      intro l hl
      by_cases g : l.val=b
      · rw [show l=i from Fin.ext g,(sub d hd).2,(sub e he).2]
      · exact eq l (by omega)
    have bound := ih (b+1) (by omega) _ T rest inj
    refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (nn i m))
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    exact (peel w i d).trans (by rw [(sub d hd).2])
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def edges (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (b : Fin 11) (u : Bool) :=
  (univ.filter (fun a : Schedule n j => pathPlan k x y r a ∧ incomingPair a b = u)).image
    (fun a => doubles a b)

theorem edgeLegal {y : Bucket n} {r : Fin n → ℕ} {d : Pattern} (m : d ∈ jointMasks k x y j r) :
    continues (edges k x y j r) 0 false d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  have g := (mem_filter.mp ha).2
  constructor
  · intro i hi
    have z : incomingPair a i = false := by simp [incomingPair,hi]
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g,z⟩,rfl⟩
  · intro i l _ h
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g,pendingIff a i l h⟩,rfl⟩

theorem edgeSupport {y : Bucket n} {r : Fin n → ℕ} {b : Fin 11} {u : Bool} {d : Mask}
    (h : d ∈ edges k x y j r b u) :
    d ∈ pairedMasks k x y j r b ∧
    (needMask u d).card * 2 ≤ (univ.filter (fun i => 4*b.val < r i)).card := by
  obtain ⟨a,m,rfl⟩ := mem_image.mp h
  obtain ⟨_,g,e⟩ := mem_filter.mp m
  exact ⟨mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩, e ▸ pairCount g b⟩

theorem twoState (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (q : Fin 11 → Fin n → Choice) (V : ℕ → Bool → ℚ) (last : ∀ u, 1 ≤ V 11 u)
    (step : ∀ (b : Fin 11) u,
      ∑ d ∈ edges k x y j r b u, oneSlotCost j q b d *
        V (b.val+1) (Reentry.Paired.pending d) ≤ V b.val u) :
    jointPrice k x y j r q ≤ V 0 false := by
  have upper := chainUpper _ _ (slotNN j q) V last step 11 0 rfl false
    (jointMasks k x y j r) (fun _ m => edgeLegal m)
    (fun d _ e _ eq => funext fun i => eq i (Nat.zero_le _))
  unfold jointPrice
  simp_rw [vecPrice]
  simpa only [tailProduct,Nat.zero_le,filter_true] using upper
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def backwardTable (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ) :
    ℕ → Bool → ℚ
  | 0, _ => 1
  | t+1, u =>
    let b : Fin 11 := ⟨10-t,by omega⟩
    ∑ d ∈ A b u, w b d * backwardTable A w t (Reentry.Paired.pending d)

def table (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (b : ℕ) (u : Bool) := backwardTable A w (11-b) u

theorem tableStep (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (b : Fin 11) (u : Bool) :
    table A w b.val u = ∑ d ∈ A b u, w b d *
      table A w (b.val+1) (Reentry.Paired.pending d) := by
  unfold table
  rw [show 11-b.val = 11-(b.val+1)+1 by omega,backwardTable]
  simp only [show (⟨10-(11-(b.val+1)),by omega⟩ : Fin 11) = b by ext; simp; omega]

theorem tableProduct (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (c : Fin 11 → ℚ) (cn : ∀ b, 0 ≤ c b)
    (bound : ∀ b u, ∑ d ∈ A b u, w b d ≤ c b) (t b : ℕ) (h : b+t=11) (u : Bool) :
    table A w b u ≤ ∏ i ∈ univ.filter (fun i : Fin 11 => b ≤ i.val), c i := by
  induction t generalizing b u with
  | zero =>
    have e : b=11 := by omega
    subst b
    have empty : univ.filter (fun i : Fin 11 => 11 ≤ i.val) = ∅ := by
      ext i
      simp [i.isLt]
    rw [empty,prod_empty]
    exact le_rfl
  | succ t ih =>
    let i : Fin 11 := ⟨b,by omega⟩
    have hset : univ.filter (fun a : Fin 11 => b ≤ a.val) =
        insert i (univ.filter (fun a : Fin 11 => b+1 ≤ a.val)) := by
      ext a
      simp only [i,mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
      omega
    rw [hset,prod_insert (by simp [i])]
    change table A w i.val u ≤ _
    rw [tableStep]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound i u) (prod_nonneg fun a _ => cn a))
    rw [sum_mul]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih (b+1) (by omega) _) (nn i d)

theorem tableBounds (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (r : Fin n → ℕ) (q : Fin 11 → Fin n → Choice) :
    let v := table (edges k x y j r) (oneSlotCost j q) 0 false
    jointPrice k x y j r q ≤ v ∧ v ≤ rankCost j q (pairedMasks k x y j r) := by
  constructor
  · exact twoState k x y j r q (table _ _) (fun _ => le_rfl)
      (fun b u => (tableStep _ _ b u).ge)
  · let c := fun b : Fin 11 => if 4*b.val ≤ j then
        ∑ m ∈ pairedMasks k x y j r b, Single.digitCost b (j-4*b.val) m (q b) else 1
    have nn (b : Fin 11) (m : Mask) (h : 4*b.val ≤ j) :
        0 ≤ Single.digitCost b (j-4*b.val) m (q b) := by
      simpa only [oneSlotCost,h,if_true] using slotNN j q b m
    have cn (b) : 0 ≤ c b := by
      unfold c
      split
      · rename_i h
        exact sum_nonneg fun m _ => nn b m h
      · exact zero_le_one
    have up (b : Fin 11) (u) : ∑ m ∈ edges k x y j r b u, oneSlotCost j q b m ≤ c b := by
      by_cases h : 4*b.val ≤ j
      · simp only [c,oneSlotCost,h,if_true]
        exact sum_le_sum_of_subset_of_nonneg (fun _ e => (edgeSupport e).1) (fun m _ _ => nn b m h)
      · have sub : edges k x y j r b u ⊆ ({∅} : Finset Mask) := by
          intro d m
          obtain ⟨a,_,rfl⟩ := mem_image.mp m
          apply mem_singleton.mpr
          ext i
          simp only [doubles,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
          rintro ⟨lt,_⟩
          omega
        have z := sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => slotNN j q b m)
        simpa only [sum_singleton,oneSlotCost,h,if_false,c] using z
    simpa only [rankCost,Nat.zero_le,filter_true,c] using
      tableProduct _ _ (slotNN j q) c cn up 11 0 rfl false
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
