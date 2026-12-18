import Uniform2754ChainPrefixProofPacketBack
import Uniform2754ChainPrefixProofBeginning
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix
def slot (q d e : ℕ) := e+(q+1)*(d-e)

theorem slotEq (q d e : ℕ) (h : d ≤ q) (g : e ≤ d) :
    slot q d e % (q+1) = e ∧ slot q d e / (q+1) = d-e ∧ slot q d e < (q+1)^2 := by
  have he : e < q+1 := by omega
  have hd : slot q d e / (q+1) = d-e := by
    rw [slot,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt he,zero_add]
  refine ⟨by rw [slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he],hd,?_⟩
  rw [pow_two,←Nat.div_lt_iff_lt_mul (by omega : 0<q+1),hd]
  omega

theorem triangle (q : ℕ) (F : ℕ → ℕ) :
    (∑ i ∈ range ((q+1)^2), if i%(q+1)+i/(q+1) ≤ q then F i else 0) =
      ∑ d ∈ range (q+1), ∑ e ∈ range (d+1), F (slot q d e) := by
  rw [←sum_filter,sum_sigma']
  refine sum_bij' (fun i _ => ⟨i%(q+1)+i/(q+1),i%(q+1)⟩)
    (fun z _ => slot q z.1 z.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_range,mem_sigma] at hi ⊢
    exact ⟨Nat.lt_succ_of_le hi.2,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  · rintro ⟨d,e⟩ h
    simp only [mem_sigma,mem_range,mem_filter] at h ⊢
    obtain ⟨x,y,z⟩ := slotEq q d e (by omega) (by omega)
    omega
  · intro i _
    simp only [slot,Nat.add_sub_cancel_left,Nat.mod_add_div]
  · rintro ⟨d,e⟩ h
    simp only [mem_sigma,mem_range] at h
    obtain ⟨x,y,z⟩ := slotEq q d e (by omega) (by omega)
    dsimp only
    rw [x,y,Nat.add_sub_of_le (by omega : e≤d)]
  · intro i _
    simp only [slot,Nat.add_sub_cancel_left,Nat.mod_add_div]

def batchRow (q D R Z : ℕ) (G : ℕ → ℕ → ℕ) (d : ℕ) :=
  D^(q-d) * ∑ e ∈ range (d+1), unpack R Z (slot q d e) * G e (d-e)

theorem grade (q D R Z : ℕ) (G : ℕ → ℕ → ℕ) :
    Packed.amount q D R Z G = ∑ d ∈ range (q+1), batchRow q D R Z G d := by
  unfold Packed.amount
  simp only [mul_ite,mul_zero]
  rw [triangle q (fun i => unpack R Z i * (D^(q-(i%(q+1)+i/(q+1)))*G (i%(q+1)) (i/(q+1))))]
  refine sum_congr rfl fun d hd => ?_
  rw [batchRow,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp he)
  obtain ⟨a,l,_⟩ := slotEq q d e (Nat.le_of_lt_succ (mem_range.mp hd)) h
  rw [a,l,Nat.add_sub_of_le h,mul_left_comm]

theorem gradeCut (q D R Z cut : ℕ) (G : ℕ → ℕ → ℕ) :
    Packed.amount q D R Z (fun e l => if e+l<cut then G e l else 0) =
      ∑ d ∈ range (min (q+1) cut), batchRow q D R Z G d := by
  rw [grade]
  symm
  have sub : range (min (q+1) cut) ⊆ range (q+1) := range_mono (min_le_left _ _)
  trans ∑ d ∈ range (min (q+1) cut), batchRow q D R Z
    (fun e l => if e+l<cut then G e l else 0) d
  · refine sum_congr rfl fun d hd => ?_
    unfold batchRow
    apply congrArg (Nat.mul (D^(q-d)))
    refine sum_congr rfl fun e he => ?_
    simp only [mem_range] at he hd
    dsimp only
    rw [Nat.add_sub_of_le (by omega : e≤d),if_pos (by omega : d<cut)]
  apply sum_subset sub
  intro d hd h
  simp only [mem_range] at hd h
  unfold batchRow
  rw [sum_eq_zero,mul_zero]
  intro e he
  simp only [mem_range] at he
  dsimp only
  rw [Nat.add_sub_of_le (by omega : e≤d),if_neg (by omega : ¬d<cut),mul_zero]

theorem gradeRest (q D R Z cut : ℕ) (G : ℕ → ℕ → ℕ) :
    Packed.amount q D R Z (fun e l => if e+l<cut then 0 else G e l) =
      (∑ d ∈ range (q+1), batchRow q D R Z G d) -
      ∑ d ∈ range (min (q+1) cut), batchRow q D R Z G d := by
  rw [←grade,←gradeCut]
  suffices h : Packed.amount q D R Z (fun e l => if e+l<cut then 0 else G e l) +
      Packed.amount q D R Z (fun e l => if e+l<cut then G e l else 0) =
      Packed.amount q D R Z G by omega
  unfold Packed.amount
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  split_ifs <;> simp

def compact (u b n k : ℕ) (L : List Packed.Pair) (cut : ℕ) (H : ℕ → ℕ → ℕ) :=
  ∑ d ∈ range (min (n+1) cut), batchRow n (den u b) (Packed.base L)
    (Packed.packed L n) (Packed.bump b n k H) d

theorem leftCut (u b n k : ℕ) (L : List Packed.Pair) (cut : ℕ)
    (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k L (fun e l => if e+l<cut then H e l else 0) =
      compact u b n k L cut H := by
  unfold Packed.branch compact
  rw [←gradeCut]
  apply congrArg (Packed.amount n (den u b) (Packed.base L) (Packed.packed L n))
  funext e l
  simp only [Packed.bump,mul_ite,mul_zero]

theorem rightCut (u b n k : ℕ) (L : List Packed.Pair) (cut : ℕ)
    (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k L (fun e l => if e+l<cut then 0 else H e l) =
      compact u b n k L (n+1) H - compact u b n k L cut H := by
  unfold Packed.branch compact
  rw [min_self,←gradeRest]
  apply congrArg (Packed.amount n (den u b) (Packed.base L) (Packed.packed L n))
  funext e l
  simp only [Packed.bump,mul_ite,mul_zero]

variable (u b n bits : ℕ) (A : Deck)

def keepRows (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :=
  compact u b n w.k (Packed.detail u b n w) cut (fun e l =>
    applyPacked A bits n w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e)

def poolRows (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :=
  compact u b n k (Packed.pool u b n k r) cut (fun e l =>
    applyPacked A bits n k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)

theorem keepRowsEq (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :
    retained u b n bits A w i Q cut = keepRows u b n bits A w i Q cut := by
  exact leftCut u b n w.k (Packed.detail u b n w) cut (fun e l =>
    applyPacked A bits n w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e)

theorem poolRowsEq (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :
    fallback u b n bits A k r i P cut = poolRows u b n bits A k r i P (n+1) -
        poolRows u b n bits A k r i P cut := by
  exact rightCut u b n k (Packed.pool u b n k r) cut (fun e l =>
    applyPacked A bits n k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)

theorem keptAt (C : Switches) (S : Sheet) (i : Bool) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    (nextSheet u b n bits A C S).kept i w =
    Packed.upward (keepRows u b n bits A w i S.kept (C b i w) +
      (poolRows u b n bits A w.k (w.x+w.y+w.z) i S.other (n+1) -
       poolRows u b n bits A w.k (w.x+w.y+w.z) i S.other (C b i w))) (Packed.scale u b n 1) := by
  simp only [nextSheet,useFine,usePool,hw,if_true,
    show w.k+(w.x+w.y+w.z) ≤ n by omega,keepRowsEq,poolRowsEq]

#print axioms keptAt

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
