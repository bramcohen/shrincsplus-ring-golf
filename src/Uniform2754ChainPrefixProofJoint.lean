import Uniform2754ChainPrefixProofBound
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofFineGrid
import Uniform2754ChainPrefixProofShift
import Uniform2754ChainPrefixProofFineCost
import Uniform2754ChainPrefixProofWholeProof
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def valueAt (xs : List Half) (r : ℚ) :=
  (xs.map (fun p => 1 + p.1*r + p.2*r)).prod

theorem atScale (xs : List Half) (r c : ℚ) (a l : ℕ) :
    schedule xs (fun i j => c*r^(i+j)) a l = c * valueAt xs r * r^(a+l) := by
  induction xs generalizing c with
  | nil => simp [schedule,valueAt]
  | cons p ps ih =>
    have v : visit p (fun i j => c*r^(i+j)) =
        fun i j => (c*(1+p.1*r+p.2*r))*r^(i+j) := by
      funext i j
      simp only [visit,show i+1+j=i+j+1 by omega,←Nat.add_assoc,pow_succ]
      ring
    rw [schedule,v,ih]
    simp only [valueAt,List.map_cons,List.prod_cons]
    ring

theorem runAdd (xs : List Half) (F G : ℕ → ℕ → ℚ) (a l : ℕ) :
    schedule xs (fun i j => F i j + G i j) a l =
      schedule xs F a l + schedule xs G a l := by
  induction xs generalizing F G with
  | nil => rfl
  | cons p ps ih =>
    have v : visit p (fun i j => F i j + G i j) =
        fun i j => visit p F i j + visit p G i j := by
      funext i j;unfold visit;ring
    rw [schedule,v,ih,schedule,schedule]

def stopAt (cut : ℕ) (F : ℕ → ℕ → ℚ) (a l : ℕ) :=
  if a+l < cut then F a l else 0

theorem truncate (xs : List Half) (h : Safe xs) (F : ℕ → ℕ → ℚ)
    (nn : ∀ i j, 0 ≤ F i j) (cut : ℕ) (D r t : ℚ)
    (hd : 0 ≤ D) (hr : 0 ≤ r) (ht : 1 ≤ t)
    (cap : ∀ i j, cut ≤ i+j → F i j ≤ D * r^(i+j)) :
    schedule xs F 0 0 ≤ schedule xs (stopAt cut F) 0 0 +
      D / t^cut * valueAt xs (r*t) := by
  have pos : 0 < t := by linarith
  have v (i j : ℕ) : F i j ≤ stopAt cut F i j + D / t^cut * (r*t)^(i+j) := by
    unfold stopAt
    split
    · exact le_add_of_nonneg_right (by positivity)
    rename_i ne
    rw [zero_add,mul_pow]
    have p := le_of_not_gt ne
    refine (cap i j p).trans ?_
    have y := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht p)
      (show 0 ≤ D / t^cut * r^(i+j) by positivity)
    rw [←mul_assoc]
    refine le_trans (le_of_eq ?_) y
    field_simp
  have ri := runMono h nn v 0 0
  rw [runAdd,atScale] at ri
  simpa using ri
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def each (t : ℕ) : Half := ((t:ℚ)/2048,(t:ℚ)/2048)
def hot (b : ℕ) (g : Fin n → Status) (a : ℕ) :=
  (atAge b g a).filter (fun i => badge (g i) ≠ 1)

def recent (b : ℕ) (g : Fin n → Status) :=
  (atAge b g 1 ∪ atAge b g 2) ∪ atAge b g 3

theorem hotSize (p : Unique b g) (a : ℕ) (l : a<4) : (hot b g a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have u : ageAt b (g i) = a := (mem_filter.mp (mem_filter.mp hi).1).2
  have v : ageAt b (g j) = a := (mem_filter.mp (mem_filter.mp hj).1).2
  exact p.2 i j (u.trans_lt l) (u.trans v.symm) (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem historySize (h : Tracks b g w) : (recent b g).card ≤ w.x+w.y+w.z := by
  exact (card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans (add_le_add h.x.le h.y.le)) h.z)

theorem uniform (hu : Width u) (hb : b<11) (p : Unique b g) (i : Fin n) :
    tickets g u b i ≤ each 4 ∧
      (i ∉ hot b g 2 ∪ hot b g 3 → tickets g u b i ≤ each 1) := by
  have c := maxRate hu hb p.1 i false
  have d := maxRate hu hb p.1 i true
  have v := mem_range.mp (ageBound i g b)
  have tag := (legalAge (p.1.1 i)).2
  have l := flatTop hu hb
  simp only [hot,atAge,mem_union,mem_filter,mem_univ,true_and,tickets,price,each,Prod.mk_le_mk]
  generalize ageAt b (g i)=r at *
  generalize badge (g i)=s at *
  interval_cases r <;> rcases tag with rfl|rfl|rfl <;>
    norm_num [Paired.gate,enter] at c d ⊢ <;> (repeat' apply And.intro) <;> linarith

theorem fill (h : Tracks b g w) (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    ∃ S : Finset (Fin n), recent b g ⊆ S ∧ S ⊆ univ \ atAge b g 0 ∧
      S.card = r ∧ ∀ i ∈ (univ \ atAge b g 0) \ S, ageAt b (g i) = 4 := by
  have sub : recent b g ⊆ univ \ atAge b g 0 := by
    intro i
    simp [recent,atAge]; omega
  have sz : r ≤ (univ \ atAge b g 0).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k];exact hi
  obtain ⟨S,a,c,e⟩ := exists_subsuperset_card_eq sub ((historySize h).trans lo) sz
  refine ⟨S,a,c,e,?_⟩
  intro i v
  have l := mem_range.mp (ageBound i g b)
  have z : i ∉ recent b g := fun q => (mem_sdiff.mp v).2 (a q)
  simp [recent,atAge] at z v
  omega

end Mixed.Coarse
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def grid (n u b k r : ℕ) : List Half :=
  List.replicate (min 2 r) (each 4) ++ (List.replicate (r-min 2 r) (each 1) ++
    List.replicate (n-k-r) (startRate u b,startRate u b))

theorem envelope (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k) :
    Below (plan g u b) (grid n u b w.k r) := by
  obtain ⟨S,s,v,e,old⟩ := fill h r lo hi
  have sub : hot b g 2 ∪ hot b g 3 ⊆ S := by
    apply Subset.trans _ s
    intro i
    simp only [hot,recent,mem_union,mem_filter]
    tauto
  have small : (hot b g 2 ∪ hot b g 3).card ≤ min 2 r := by
    refine le_min ?_ ((card_le_card sub).trans e.le)
    exact (card_union_le _ _).trans (add_le_add (hotSize h.reach 2 (by decide))
      (hotSize h.reach 3 (by decide)))
  obtain ⟨T,ts,st,ct⟩ := exists_subsuperset_card_eq sub small ((min_le_right _ r).trans e.ge)
  let O := (univ \ atAge b g 0) \ S
  let C := atAge b g 0
  let f := tickets g u b
  let rest : Half := (startRate u b,startRate u b)
  have rp := repeated f (posRate g u b) O.toList rest
    (fun i h' => spare hu hb h.reach.1 i (old i (mem_toList.mp h')))
  have tp := repeated f (posRate g u b) T.toList (each 4)
    (fun i _ => (uniform hu hb h.reach i).1)
  have sp := repeated f (posRate g u b) (S \ T).toList (each 1)
    (fun i hi => (uniform hu hb h.reach i).2
      (fun t => (mem_sdiff.mp (mem_toList.mp hi)).2 (ts t)))
  have kp := repeated f (posRate g u b) C.toList 0
    (fun i hi => quiet hu hb h.reach.1 i (mem_union.mpr (.inl (mem_toList.mp hi))))
  have rep {z : Half} (y : 0 ≤ z) (a : ℕ) : Safe (List.replicate a z) := by
    intro i p
    rw [(List.mem_replicate.mp p).2];exact y
  have join {xs ys : List Half} (x : Safe xs) (y : Safe ys) : Safe (xs ++ ys) := by
    intro i p;exact (List.mem_append.mp p).elim (x i) (y i)
  have good (A : Finset (Fin n)) : Safe (A.toList.map f) := safeMap _ (posRate g u b) _
  have pos (i) : 0 ≤ each i := by
    have a : (0:ℚ) ≤ (i:ℚ)/2048 := by positivity
    exact ⟨a,a⟩
  have positiveRest : 0 ≤ startRate u b := by unfold startRate;positivity
  have rr : Safe (List.replicate O.toList.length rest) := rep ⟨positiveRest,positiveRest⟩ _
  have sr := attach (good (S \ T)) rr sp rp
  have tr := attach (good T) (join (rep (pos 1) _) rr) tp sr
  have all := attach (good C) (join (rep (pos 4) _) (join (rep (pos 1) _) rr)) kp tr
  have order : (List.finRange n).Perm (C.toList ++ (T.toList ++ ((S \ T).toList ++ O.toList))) := by
    have p : (univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      rw [←List.toFinset_finRange];exact List.toFinset_toList (List.nodup_finRange _)
    refine p.symm.trans ((divide _ _ (subset_univ C)).trans (List.Perm.append_left _ ?_))
    refine (divide _ _ v).trans ?_
    rw [←List.append_assoc]
    exact (divide _ _ st).append_right _
  rw [plan,List.ofFn_eq_map]
  apply exchange (order.map f)
  simp only [List.map_append]
  intro F hF a l
  have z := all F hF a l
  have co : O.card = n-w.k-r := by
    rw [show O=(univ \ atAge b g 0) \ S from rfl,card_sdiff_of_subset v,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.k,e]
  simp only [noneLeft,length_toList,card_sdiff_of_subset st,e,ct,co] at z
  exact z

end Mixed.Coarse
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {b u : ℕ} {g : Fin n → Status} {w : Window}

def fromCut (cut : ℕ) (F : ℕ → ℕ → ℚ) (a l : ℕ) :=
  if a+l < cut then 0 else F a l

theorem splitPrice (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k)
    (cut : ℕ) (F G : ℕ → ℕ → ℚ)
    (nn : ∀ i j,0 ≤ F i j) (cap : ∀ i j, cut ≤ i+j → F i j ≤ G i j) :
    (∑ p : Pick (Fin n), weight g u b p * F (load p false) (load p true)) ≤
      schedule (Fine.grid n u b w) (stopAt cut F) 0 0 +
      schedule (grid n u b w.k r) (fromCut cut G) 0 0 := by
  have nn1 (i j) : 0 ≤ stopAt cut F i j := by unfold stopAt;split;exact nn ..;exact le_rfl
  have nn2 (i j) : 0 ≤ fromCut cut G i j := by
    unfold fromCut
    split
    · exact le_rfl
    exact (nn i j).trans (cap i j (by omega))
  refine le_trans ?_ (add_le_add (Fine.gridBound hu hb h _ nn1 0 0)
    (envelope hu hb h r lo hi _ nn2 0 0))
  rw [objective,←runAdd]
  have s : Safe (plan g u b) := by
    rw [plan,List.ofFn_eq_map]
    exact safeMap _ (posRate g u b) _
  refine runMono s nn ?_ 0 0
  intro i j
  simp only [stopAt,fromCut]
  split
  · simp
  simpa using cap i j (by omega)

theorem moveBound (w : Window) (n a i t r : ℕ)
    (p : w.x+w.y+w.z ≤ r) (l : i ≤ a) (u : a+w.x ≤ n) :
    let w' := Mixed.move w n a i t
    w'.x+w'.y+w'.z ≤ min (n-i) (r+a-i) := by
  simp only [Mixed.move]
  omega
end Mixed.Coarse
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u b : ℕ} {g : Fin n → Status} {w : Window}

theorem detail (i j : Bool) (h : Tracks b g w) {F : Scalar} {L : Local (Fin n)}
    (next : ∀ i j g w, Tracks (b+1) g w → L i j g ≤ F i j w)
    (p : Pick (Fin n)) (e : weight g u b p ≠ 0) :
    avg (fun x => Mixed.wholePanel g u b x L i j p) ≤
      localPrice u b n w i j F (load p false) (load p true) := by
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [localPrice,eq]
  have norm (x : Bits 4) : Mixed.wholeRow u b n w i j F x (load p) =
      Mixed.wholeRow u b (Fintype.card (Fin n)) w i j F x (load p) := by rw [Fintype.card_fin]
  simp_rw [norm]
  refine le_trans (avgMono fun x => ?_) (le_max_right ..)
  refine (Mixed.wholeCompress h x i j p e next).trans (le_of_eq ?_)
  unfold Mixed.wholeRow Mixed.wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  exact congrArg (· / _) (Mixed.wholeRead d (fun t s => F (pending d) (paid j d)
    (Mixed.move w (Fintype.card (Fin n)) (w.k+load p false+load p true) s t)) h e)

theorem switched (hu : Width u) (hb : b<11) (h : Tracks b g w)
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (hi : r ≤ n-w.k)
    (cut : ℕ) (i j : Bool) (L : Local (Fin n))
    (F G : ℕ → ℕ → ℚ) (nf : ∀ a t, 0 ≤ F a t) (ng : ∀ a t, 0 ≤ G a t)
    (fine : ∀ p : Pick (Fin n), weight g u b p ≠ 0 → load p false + load p true < cut →
      avg (fun x => Mixed.wholePanel g u b x L i j p) ≤ F (load p false) (load p true))
    (coarse : ∀ p : Pick (Fin n), weight g u b p ≠ 0 → cut ≤ load p false + load p true →
      avg (fun x => Mixed.wholePanel g u b x L i j p) ≤ G (load p false) (load p true)) :
    avg (fun x => linear u b x best L i j g) ≤
      schedule (Fine.grid n u b w) (stopAt cut F) 0 0 +
      schedule (grid n u b w.k r) (fromCut cut G) 0 0 := by
  rw [Mixed.wholeMean]
  let T := fun a t : ℕ => if a+t < cut then F a t else G a t
  have nt (a t) : 0 ≤ T a t := by unfold T;split;exact nf ..;exact ng ..
  have cap (a t) (ht : cut ≤ a+t) : T a t ≤ G a t := by simp [T,not_lt.mpr ht]
  have z : stopAt cut T = stopAt cut F := by funext a t;by_cases hlt : a+t < cut <;> simp [stopAt,T,hlt]
  have up := splitPrice hu hb h r lo hi cut T G nt cap
  rw [z] at up
  apply le_trans _ up
  apply sum_le_sum
  intro p _
  by_cases e : weight g u b p=0
  · simp [e]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => rateNonneg ..)
  unfold T
  split
  · exact fine p e (by assumption)
  exact coarse p e (by omega)

end Mixed.Coarse
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u b : ℕ} {g : Fin n → Status} {w : Window}

abbrev Price := Bool → Bool → ℕ → ℕ → ℚ

def shifted (n r a : ℕ) (P : Price) : Scalar :=
  fun i j w => P i j w.k (min (n-w.k) (r+(a-w.k)))

def Controls (n b : ℕ) (L : Local (Fin n)) (P : Price) :=
  ∀ i j g w r, Tracks b g w → w.x+w.y+w.z ≤ r → r ≤ n-w.k → L i j g ≤ P i j w.k r

theorem reduced (h : Tracks b g w) (x : Bits 4) (i j : Bool) (p : Pick (Fin n))
    (v : weight g u b p ≠ 0) {P : Price} {L : Local (Fin n)}
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (next : Controls n (b+1) L P) :
    wholePanel g u b x L i j p ≤ wholeOriented g u b x (shifted n r (w.k+load p false+load p true) P) w i j p := by
  apply sum_le_sum
  intro d _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro z _
  simp only [quoteWord]
  split
  · rename_i e
    subst p
    have f : Flow b u g (picked y) :=
      ⟨h.reach.1,v,fun t => noIdle (y:=picked y t) (s:=g t) (u:=u) (f:=stencil b x)
        (l:=role l t) (List.get_mem ..),onlyFour y⟩
    have t := shiftWindow f h
    rw [moveCount h.reach.1 f.idle,h.k] at t
    apply mul_le_mul_of_nonneg_left
    · refine mul_le_mul_of_nonneg_left ?_ (nonnegAvg _)
      unfold shifted
      refine next _ _ _ _ _ t ?_ (min_le_left _ _)
      have sz := t.size
      simp only [Mixed.move,Fintype.card_fin] at sz ⊢
      omega
    apply prod_nonneg
    intro j _
    unfold basePrice;split <;> positivity
  exact le_rfl

def pooledRow (u b q k r : ℕ) (i j : Bool) (P : Price) (x : Bits 4) (v : Bool → ℕ) :=
  ∑ d : Mask, let m := needMask i d
    resolve m (fun a _ => readPrice q b (matrixPower u b q k v m (stencil b x) a d)
      (fun s => P (pending d) (paid j d) s (min (q-s) (r+(k+v false+v true-s))))) /
        (radix b:ℚ)^q

def price (u b n k r : ℕ) (i j : Bool) (P : Price) (a l : ℕ) :=
  max 0 (avg (fun x => pooledRow u b n k r i j P x (fun d => if d then l else a)))

theorem cheap (i j : Bool) (h : Tracks b g w) {P : Price} {L : Local (Fin n)}
    (r : ℕ) (lo : w.x+w.y+w.z ≤ r) (next : Controls n (b+1) L P)
    (p : Pick (Fin n)) (e : weight g u b p ≠ 0) :
    avg (fun x => Mixed.wholePanel g u b x L i j p) ≤
      price u b n w.k r i j P (load p false) (load p true) := by
  have eq : (fun d : Bool => if d then load p true else load p false) = load p := by
    funext d;cases d <;> rfl
  rw [price,eq]
  refine le_trans (avgMono fun x => ?_) (le_max_right ..)
  refine (reduced h x i j p e r lo next).trans (le_of_eq ?_)
  unfold pooledRow Mixed.wholeOriented
  refine sum_congr rfl fun d _ => ?_
  dsimp only
  have z := Mixed.wholeRead (f:=stencil b x) (m:=needMask i d) d (fun _ s =>
    P (pending d) (paid j d) s (min (n-s) (r+(w.k+load p false+load p true-s)))) h e
  simp only [Fintype.card_fin] at z ⊢
  exact congrArg (· / _) z

end Mixed.Coarse
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Coarse
variable {u : ℕ} {b : Fin 11}

abbrev Cuts := ℕ → Bool → Bool → Window → ℕ

def Detailed (u n : ℕ) (b : Fin 11) (Q : ℕ → Scalar) (P : ℕ → Price) (C : Cuts) :=
  ∀ a, a < b.val → ∀ i j (w : Window), w.k+w.x+w.y+w.z ≤ n →
    let r := w.x+w.y+w.z
    let c := C a i j w
    schedule (Fine.grid n u a w) (stopAt c (localPrice u a n w i j (Q (a+1)))) 0 0 +
    schedule (grid n u a w.k r) (fromCut c (price u a n w.k r i j (P (a+1)))) 0 0 ≤ Q a i j w

def Pooled (u n : ℕ) (b : Fin 11) (P : ℕ → Price) :=
  ∀ a, a < b.val → ∀ i j k r, k+r ≤ n →
    schedule (grid n u a k r) (price u a n k r i j (P (a+1))) 0 0 ≤ P a i j k r

theorem propagate (hu : Width u) (P : ℕ → Price) (rows : Pooled u n b P)
    (L : Local (Fin n)) (last : Controls n b.val L (P b.val))
    (t : ℕ) (ht : t ≤ b.val) :
    Controls n (b.val-t) (run u b L t) (P (b.val-t)) := by
  induction t with
  | zero => exact last
  | succ t ih =>
    intro i j g w r h lo hi
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have sz := h.size
    rw [Fintype.card_fin] at sz
    have next : Controls n (a+1) (run u b L t) (P (a+1)) := by
      rw [show a+1=b.val-t by unfold a;omega]
      exact ih (by omega)
    rw [run]
    change avg (fun f => linear u a f best (run u b L t) i j g) ≤ P a i j w.k r
    rw [Mixed.wholeMean]
    refine le_trans ?_ ((envelope hu (ha.trans b.isLt) h r lo hi
      (price u a n w.k r i j (P (a+1))) (fun _ _ => le_max_left ..) 0 0).trans
      (rows a ha i j w.k r (by omega)))
    rw [←objective]
    apply sum_le_sum
    intro p _
    by_cases e : weight g u a p = 0
    · change weight g u a p * _ ≤ weight g u a p * _
      rw [e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (cheap i j h r lo next p e)
      (prod_nonneg fun _ _ => rateNonneg ..)

theorem chain (hu : Width u) (Q : ℕ → Scalar) (P : ℕ → Price) (C : Cuts)
    (rows : Detailed u n b Q P C) (pool : Pooled u n b P)
    (L : Local (Fin n)) (last : ∀ i j g w, Tracks b.val g w → L i j g ≤ Q b.val i j w)
    (endCap : Controls n b.val L (P b.val))
    (t : ℕ) (ht : t ≤ b.val) (i j : Bool) (g : Fin n → Status) (w : Window)
    (h : Tracks (b.val-t) g w) : run u b L t i j g ≤ Q (b.val-t) i j w := by
  induction t generalizing i j g w with
  | zero => exact last i j g w h
  | succ t ih =>
    let a := b.val-(t+1)
    have ha : a < b.val := by unfold a;omega
    have sz := h.size
    rw [Fintype.card_fin] at sz
    have next : Controls n (a+1) (run u b L t) (P (a+1)) := by
      rw [show a+1=b.val-t by unfold a;omega]
      exact propagate hu P pool L endCap t (by omega)
    rw [run]
    refine le_trans ?_ (rows a ha i j w sz)
    refine switched hu (ha.trans b.isLt) h _ le_rfl (by omega) _ i j _ _ _
      (fun _ _ => le_max_left ..) (fun _ _ => le_max_left ..) ?_ ?_
    · intro p e _
      refine detail i j h ?_ p e
      rw [show b.val-(t+1)+1=b.val-t by omega]
      exact ih (by omega)
    · intro p e _
      exact cheap i j h _ le_rfl next p e

end Mixed.Coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
