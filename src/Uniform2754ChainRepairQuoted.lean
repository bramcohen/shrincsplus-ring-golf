import Uniform2754ChainRepairMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths _root_.Alias29.Alphabet
private theorem vecNine : (vec (9:Fin 11).val : Fin 2025 → Word4) = vec 8 := by
  funext b i
  change _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((36+i.val)%4)=_root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((32+i.val)%4)
  rw [show (36+i.val)%4=(32+i.val)%4 by omega]

private theorem vecTen : (vec (10:Fin 11).val : Fin 2025 → Word4) = vec 8 := by
  funext b i
  change _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((40+i.val)%4)=_root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word last b.val) ((32+i.val)%4)
  rw [show (40+i.val)%4=(32+i.val)%4 by omega]

def lateValue (g : Fin 2025 → Word4) (P : Ask) (N k d : ℕ) :=
  avg (fun b : Fin 2025 => many (fun fresh f a M => ∑ z∈(lane fresh).toFinset,
    directMass z 1 * avg (fun c : Fin 2025 => f (a+liveBit z) (stripMask (g b) (g c) z M)))
    (P N (k+d)) k d 0 univ)

theorem lateEq (j : Fin 11) (e : j=9 ∨ j=10) (P : Ask) (N k d : ℕ) :
    uniformPrice j P N k d=uniformPrice 8 P N k d := by
  rcases e with rfl | rfl
  · exact congrArg (fun g => lateValue g P N k d) vecNine
  · exact congrArg (fun g => lateValue g P N k d) vecTen

theorem topUp (P Q : Ask) (N k d c : ℕ)
    (le : ∀ i≤k+d,∀ M,P N (k+d) i M ≤ Q N (k+d) i M) :
    uniformPrice 8 P N k d ≤ chart 8 c Q N k d := by
  let A : Finset (Fin (k+d)) := univ
  have ca : A.card=k+d := by simp [A]
  obtain ⟨K,hk,e⟩ := exists_subset_card_eq (show k≤A.card by omega)
  have q (T : Ask) : proposal 32 N A K T=uniformPrice 8 T N k d := by
    have h := quantitative 8 T N hk
    rw [ca,e,show k+d-k=d by omega] at h
    exact h
  rw [←q]
  apply le_trans (b:=proposal 32 N A K Q)
  · apply avgMono
    intro v
    apply sum_le_sum
    intro r m
    apply mul_le_mul_of_nonneg_left _ (sharesNN _ _)
    have h := card_le_card (bothTraced (mem_filter.mp m).1).2
    rw [ca] at h ⊢
    exact le _ h _
  rw [chart]
  split
  · exact (q Q).le
  have h := legacy (s:=32) (.inr rfl) Q N hk
  rw [ca,e,show k+d-k=d by omega] at h
  exact h
#print axioms topUp

end

section
section
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def flags : Set4 ≃ Masks.Mask where
  toFun := flag
  invFun m := univ.filter fun j => m j
  left_inv S := by ext j;simp [flag]
  right_inv m := by funext j;simp [flag]
theorem flagDegree (S : Set4) : degree4 (flag S)=S.card :=
  congrArg Finset.card (flags.left_inv S)

theorem differences (S : Set4) (f : ℕ → ℚ) :
    (∑ T ∈ S.powerset,delta8 f T.card) = f S.card := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i S h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ T ∈ S.powerset,delta8 f (insert i T).card) =
        ∑ T ∈ S.powerset,delta8 (fun n => f (n+1)-f n) T.card := by
      refine sum_congr rfl fun T hb => ?_
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring

theorem diffCost (x : StatePrice) (i : ℕ) (p : ℕ → ℚ) (h : ∀ S, x i S=p S.card)
    (S : Set4) (t : ℕ) (ht : S.card ≤ t) : offsets x t i S=delta8 p S.card := by
  induction t generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp (show S.card=0 from by omega)
    simp [offsets,h,delta8]
  | succ t ih =>
    simp only [offsets,h]
    rw [←differences S p,sub_eq_iff_eq_add,add_comm,←sum_erase_add _
       (fun T : Set4 => delta8 p T.card) (mem_powerset.mpr (Subset.refl S))]
    apply congrArg (· + delta8 p S.card)
    refine sum_congr rfl fun T e => ?_
    obtain ⟨ne,v⟩ := mem_erase.mp e
    have smaller := card_lt_card (show T⊂S from
      ⟨mem_powerset.mp v,fun l => ne (Subset.antisymm (mem_powerset.mp v) l)⟩)
    exact (ih _ (by omega)).symm

theorem deltaSum {I : Type} (u : Finset I) (g : I → ℕ → ℚ) (d : ℕ) :
    delta8 (fun n => ∑ i∈u,g i n) d=∑ i∈u,delta8 (g i) d := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [delta8]
    simp_rw [←sum_sub_distrib]
    exact ih (fun i n => g i (n+1)-g i n)

theorem deltaMul (c : ℚ) (g : ℕ → ℚ) (d : ℕ) :
    delta8 (fun n => c * g n) d=c * delta8 g d := by
  induction d generalizing g with
  | zero => rfl
  | succ d ih =>
    rw [delta8]
    simp_rw [←mul_sub]
    exact ih (fun n => g (n+1)-g n)

theorem deltaTwice (g : ℕ → ℚ) (a b : ℕ) :
    delta8 (fun m => delta8 (fun n => g (m+n)) b) a = delta8 g (a+b) := by
  induction b generalizing g with
  | zero => simp [delta8]
  | succ b ih =>
    simp only [delta8,←Nat.add_assoc]
    exact ih (fun n => g (n+1)-g n)
#print axioms diffCost

end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
abbrev Fare := ℕ → ℕ → ℕ → ℚ
def asAsk (X : Fare) : Ask := fun N a i M => X i (N-a) M.card
def kernel (j : Fin 11) (X : Fare) (k h : ℕ) :=
  ∑ d∈range (h+1), (h.choose d : ℚ) * uniformPrice j (asAsk X) (k+h) k d

theorem kernelEq (j : Fin 11) (X : Fare) (k h : ℕ) :
    kernel j X k h=∑ m : Masks.Mask,∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) * delta8 (X (u+v) (h-d)) (degree4 m) := by
  rw [kernel,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [momentEq,momentPrice,←flags.sum_comp]
  simp only [mul_sum]
  refine sum_congr rfl fun S _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [diffCost _ _ (X (u+v) (h-d)) (fun S => by simp [asAsk,show k+h-(k+d)=h-d by omega])
      S 4 (by simpa using card_le_univ S),←mul_assoc]
  simp [flags,flagDegree]

theorem deltaKernel (j : Fin 11) (X : Fare) (k h a : ℕ) :
    delta8 (fun m => kernel j (fun i l n => X i l (m+n)) k h) a =
      ∑ m : Masks.Mask,∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) * delta8 (X (u+v) (h-d)) (a+degree4 m) := by
  simp only [kernelEq]
  rw [deltaSum _ (fun m x => ∑ d∈range (h+1),∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun m _ => ?_
  rw [deltaSum _ (fun d x => ∑ u∈range (k+1),∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun d _ => ?_
  rw [deltaSum _ (fun u x => ∑ v∈range (d+1),
       ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun u _ => ?_
  rw [deltaSum _ (fun v x => ((h.choose d:ℚ)*moment8 k d u v j m) *
       delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m))]
  refine sum_congr rfl fun v _ => ?_
  rw [deltaMul _ (fun x => delta8 (fun n => X (u+v) (h-d) (x+n)) (degree4 m)),deltaTwice]
#print axioms deltaKernel

end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def unitFee (a b : ℕ) : ℚ := if a+b≤4 then merged a b else 0

def endFare : Fare := fun i l m =>
  ∑ a ∈ range (i+1),∑ b ∈ range (l+1),
    ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m

theorem deltaEnd (i l d : ℕ) :
    delta8 (endFare i l) d=terminalPrice8 d i l := by
  unfold endFare terminalPrice8
  rw [deltaSum _ (fun a m => ∑ b ∈ range (l+1),
    ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m)]
  refine sum_congr rfl fun a _ => ?_
  rw [deltaSum _ (fun b m => ((i.choose a:ℚ) * l.choose b * unitFee a b) * polyPrice (l-b) m)]
  refine sum_congr rfl fun b _ => ?_
  rw [deltaMul _ (fun m => (polyPrice (l-b) m:ℚ))]
  simp only [unitFee,grade8]
  split <;> ring

def firstFare : Fare := fun k h m => kernel 10 (fun i l n => endFare i l (m+n)) k h

theorem deltaFirst (k h d : ℕ) :
    delta8 (firstFare k h) d = ∑ m,back8 (d+degree4 m) k h m := by
  unfold firstFare
  rw [deltaKernel 10 endFare]
  simp only [deltaEnd,back8]

theorem twoKernels (k h : ℕ) :
    table8 k h = kernel 9 firstFare k h := by
  rw [kernelEq]
  simp only [deltaFirst,table8,mix8,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
#print axioms twoKernels

end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def quote (c : ℕ) (X : Fare) (k h : ℕ) :=
  ∑ d∈range (h+1),(h.choose d:ℚ) * chart 8 c (asAsk X) (k+h) k d

theorem quoteBound (j : Fin 11) (e : j=9 ∨ j=10) (c : ℕ)
    (X Y : Fare) (k h : ℕ)
    (L : ∀ i l,i+l≤k+h → ∀ a≤4,X i l a ≤ Y i l a) :
    kernel j X k h ≤ quote c Y k h := by
  apply sum_le_sum
  intro d hd
  simp only [mem_range] at hd
  rw [lateEq j e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply topUp
  intro i hi M
  unfold asAsk
  exact L _ _ (by omega) _ (by simpa using card_le_univ M)

theorem terminal (n c : ℕ) (B : Fare) (E : ℕ → ℕ → ℚ)
    (last : ∀ k h,k+h≤n → ∀ m≤4,quote c (fun i l r => endFare i l (m+r)) k h ≤ B k h m)
    (first : ∀ k h,k+h≤n → quote c B k h ≤ E k h ∧ 0≤E k h) :
    correct n E := by
  intro k h z
  rw [twoKernels]
  refine ⟨le_trans (quoteBound 9 (.inl rfl) c firstFare B k h ?_) (first k h z).1,(first k h z).2⟩
  intro i l w m g
  exact (quoteBound 10 (.inr rfl) c _ _ i l
    (fun _ _ _ _ _ => le_rfl)).trans (last i l (le_trans w z) m g)
#print axioms terminal

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
