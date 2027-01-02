import Uniform2754OrdinaryHistoryProbeHidden
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
namespace Compare
variable {A B S T E : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T] [Fintype E]
variable {K : Hidden A B S} {H : Hidden A B T} {d n : ℕ}
variable (F : Mixture K H) (s : S)
def Mixture.bill (x : Trace A B d) := ∑ t,F.basis d s t * H.score t (List.ofFn x.1) x.2

def expense (p : Trace A B d → ℚ) (g : Data A B d n → ℚ) :=
  ∑ x,g x * ∏ i,p (x i)

theorem Mixture.charge {k : Fin 3} {j : ℕ} {r : Ticket}
    (f : Ticket → Trace A B d) (g : Data A B d n → ℚ)
    (nonneg : ∀ x,0 ≤ g x)
    (support : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ g (f ∘ a))
    (law : ∀ x : Trace A B d,freq f x ≤ K.score s (List.ofFn x.1) x.2) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ expense (F.bill s) g := by
  have e : avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      avg (fun a : Bucket n => g (f ∘ a)) := by
    apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact support a (by assumption)
    exact nonneg _
  rw [trieCost,total] at e
  refine e.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nonneg x))
  apply prod_le_prod
  · intro i _
    exact Machine.positive _ _ _ _
  intro i _
  change read (trie f) [] (x i) ≤ _
  rw [trieRead]
  exact (law _).trans (by simpa only [Mixture.bill,List.length_ofFn] using F.bound s (List.ofFn (x i).1) (x i).2)

theorem expenseSeries (p : Trace A B d → ℚ) (w : E → ℚ) (g : E → Trace A B d → ℚ) (n : ℕ) :
    expense p (series (n:=n) w g) = ∑ z,w z * (∑ x,g z x * p x)^n := by
  unfold expense series
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have e := Fintype.prod_sum (fun (_ : Fin n) (x : Trace A B d) => g z x * p x)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [e,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,mul_assoc]

end Compare
end

namespace Compare
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {A B : Type} {d n j : ℕ}
variable (s : Screen j) (view : Trace A B d → Claims)
def joint (x : Data A B d n) : Claims := fun q => ∃ i,view (x i) q
def required (b : Bool) (x : Data A B d n) :=
  ¬joint view x (.early j b) ∧ ∀ q ∈ s.U b,joint view x q
def screenedFee (x : Data A B d n) := ∑ b,Masks.ind (required s view b x)

theorem screenedPos (x : Data A B d n) : 0 ≤ screenedFee s view x := by
  apply sum_nonneg
  intro b _
  unfold Masks.ind
  split <;> norm_num

theorem covers {k : Fin 3} {r : Ticket} (f : Ticket → Trace A B d)
    (localMatch : ∀ a b q,q ∈ insert (.early j b) (s.U b) →
      (view (f a) q ↔ probe k j r a q))
    (a : Bucket n) (h : deepAt j k n a r) : 1 ≤ screenedFee s view (f ∘ a) := by
  have e := (admittedDeep k j r a).mpr h
  obtain ⟨b,miss,old⟩ := (whichLoss _ _ e.1).mp e
  have passed : required s view b (f ∘ a) := by
    constructor
    · rintro ⟨i,l⟩
      exact miss ⟨i,(localMatch (a i) b _ (mem_insert_self _ _)).mp l⟩
    intro q hq
    obtain ⟨i,w⟩ := old q (s.need _ _ hq)
    exact ⟨i,(localMatch (a i) b _ (mem_insert_of_mem hq)).mpr w⟩
  rw [screenedFee]
  refine le_trans ?_ (single_le_sum (f:=fun u => Masks.ind (required s view u (f ∘ a)))
    (fun _ _ => by unfold Masks.ind;split <;> norm_num) (mem_univ b))
  simp [Masks.ind,passed]

def silent (j : ℕ) (b : Bool) (T : Finset Probe) (w : Trace A B d) :=
  ¬view w (.early j b) ∧ ∀ q ∈ T,¬view w q

theorem signedFee (x : Data A B d n) (b : Bool) :
    Masks.ind (required s view b x) =
    ∑ T ∈ (s.U b).powerset,(-1:ℚ)^T.card * ∏ i,Masks.ind (silent view j b T (x i)) := by
  have h (T : Finset Probe) : (∏ i,Masks.ind (silent view j b T (x i))) =
      Masks.ind (¬joint view x (.early j b) ∧ ∀ q ∈ T,¬joint view x q) := by
    rw [←Masks.allProduct (fun i => silent view j b T (x i))]
    apply congrArg Masks.ind
    apply propext
    simp only [silent,joint,not_exists]
    exact ⟨fun l => ⟨fun i => (l i).1,fun q e i => (l i).2 q e⟩,
      fun l i => ⟨l.1 i,fun q e => l.2 q e i⟩⟩
  simp_rw [h]
  by_cases bad : joint view x (.early j b)
  · simp [required,bad,Masks.ind]
  let U := (s.U b).filter fun q => ¬joint view x q
  have e : U.powerset = (s.U b).powerset.filter (fun T => ∀ q ∈ T,¬joint view x q) := by
    ext T
    simp only [U,mem_powerset,mem_filter,subset_iff]
    grind
  have l : required s view b x ↔ U=∅ := by simp [required,bad,U,filter_eq_empty_iff]
  have g : (∏ _ ∈ U,(1+(-1:ℚ))) = ∑ T ∈ U.powerset,∏ _ ∈ T,(-1:ℚ) := prod_one_add U
  rw [e,sum_filter] at g
  simp only [prod_const] at g
  simp only [bad,not_false_eq_true,true_and,l,Masks.ind,mul_ite,mul_one,mul_zero,←g]
  by_cases z : U=∅
  · simp [z]
  simp [z,zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr z))]

end Compare
end

namespace Compare
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {A B S T : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype T]
variable {d n j : ℕ} (s : Screen j) (view : Trace A B d → Claims)
def census (p : Trace A B d → ℚ) (n : ℕ) :=
  ∑ b,∑ U ∈ (s.U b).powerset,(-1:ℚ)^U.card *
    (∑ y,Masks.ind (silent view j b U y) * p y)^n

theorem censusEq (p : Trace A B d → ℚ) (n : ℕ) :
    expense p (screenedFee (n:=n) s view) = census s view p n := by
  unfold expense screenedFee census
  simp_rw [signedFee,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  have e := Fintype.prod_sum (fun (_ : Fin n) (y : Trace A B d) =>
    Masks.ind (silent view j b U y) * p y)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [e,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [prod_mul_distrib,mul_assoc]

theorem assessed {k : Fin 3} {r : Ticket} (n : ℕ)
    {K : Hidden A B S} {H : Hidden A B T} (F : Mixture K H) (u : S)
    (f : Ticket → Trace A B d)
    (localMatch : ∀ a b q,q ∈ insert (.early j b) (s.U b) →
      (view (f a) q ↔ probe k j r a q))
    (law : ∀ x : Trace A B d,freq f x ≤ K.score u (List.ofFn x.1) x.2) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤ census s view (F.bill u) n := by
  rw [←censusEq]
  exact F.charge u f _ (screenedPos _ _) (covers s view _ localMatch) law

end Compare
end

namespace Middle
variable {A B H : Type} [Fintype A] [Fintype B] [Fintype H] [DecidableEq H]
def side (w : A → ℚ) (X : A → H → ℚ) (m : H → ℕ) :=
  ∑ a,w a * ∏ h,X a h ^ m h

def combine (w : A → ℚ) (v : B → ℚ) (X : A → H → ℚ) (Y : B → H → ℚ) (n : ℕ) :=
  ∑ m ∈ piAntidiag (univ : Finset H) n,
    (Nat.multinomial univ m : ℚ) * side w X m * side v Y m

theorem split (w : A → ℚ) (v : B → ℚ) (X : A → H → ℚ) (Y : B → H → ℚ) (n : ℕ) :
    (∑ a,∑ b,w a * v b * (∑ h,X a h * Y b h)^n) = combine w v X Y n := by
  have e (a : A) (b : B) :
      w a * v b * (∑ h,X a h * Y b h)^n =
        ∑ m ∈ piAntidiag (univ : Finset H) n,
          (Nat.multinomial univ m : ℚ) * (w a * ∏ h,X a h ^ m h) * (v b * ∏ h,Y b h ^ m h) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag,mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [mul_pow,prod_mul_distrib]
    ring
  simp_rw [e]
  simp_rw [sum_comm (s:=univ (α:=B)) (t:=piAntidiag (univ : Finset H) n)]
  rw [sum_comm,combine]
  apply sum_congr rfl
  intro m _
  simp only [side,mul_sum,sum_mul]
  rw [sum_comm]

end Middle
end

namespace Middle
variable {A B X Y H : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype H]
variable (U : X → H → ℚ) (V : Y → H → ℚ)
def outer (p : X × Y) := ∑ h,U p.1 h * V p.2 h
def linear (g : A → X → ℚ) (a : A) (h : H) :=
  ∑ x,g a x * U x h

omit [Fintype A] [Fintype B] in
theorem divide (f : A → X → ℚ) (g : B → Y → ℚ) (a : A) (b : B) :
    (∑ z : X × Y,(f a z.1 * g b z.2) * outer U V z) =
    ∑ h,linear U f a h * linear V g b h := by
  simp only [outer,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type,linear,linear,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

variable (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)
def price {n : ℕ} (z : Fin n → X × Y) :=
  ∑ a,∑ b,w a * v b * ∏ i,(f a (z i).1 * g b (z i).2)

theorem identity [DecidableEq H] (n : ℕ) :
    (∑ z : Fin n → X × Y,price w v f g z * ∏ i,outer U V (z i)) =
      combine w v (linear U f) (linear V g) n := by
  rw [←split]
  simp only [price,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have e := Fintype.prod_sum (fun (_ : Fin n) (z : X × Y) =>
    (f a z.1 * g b z.2) * outer U V z)
  rw [prod_const,card_univ,Fintype.card_fin] at e
  rw [←divide U V f g a b,e,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [prod_mul_distrib,mul_assoc]

end Middle
end

namespace Middle
variable {A B X Y H : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype H]
    [DecidableEq H] {k : Fin 3} {j n : ℕ} {r : Ticket}
variable (U : X → H → ℚ) (V : Y → H → ℚ)
variable (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)

theorem upper (encode : Ticket → X × Y)
    (dominates : ∀ p,freq encode p ≤ outer U V p)
    (pos : ∀ x : Fin n → X × Y,0 ≤ price w v f g x)
    (passed : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ price w v f g (encode ∘ a)) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      combine w v (linear U f) (linear V g) n := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) encode (price w v f g)
  simp only [prod_const_one,one_mul] at e
  rw [←identity]
  refine le_trans ?_ (le_trans e.le ?_)
  · apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact passed a (by assumption)
    exact pos _
  apply sum_le_sum
  intro z _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun i _ => freqPos encode (z i)) (fun i _ => dominates (z i))) (pos z)

def Valid (j : ℕ) (k : Fin 3) (n : ℕ) (r : Ticket) (q : ℚ) :=
  ∃ (A B X Y H : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype X)
    (_ : Fintype Y) (_ : Fintype H) (_ : DecidableEq H) (U : X → H → ℚ)
    (V : Y → H → ℚ) (w : A → ℚ) (v : B → ℚ) (f : A → X → ℚ) (g : B → Y → ℚ)
    (encode : Ticket → X × Y),
    (∀ p,freq encode p ≤ outer U V p) ∧
    (∀ x : Fin n → X × Y,0 ≤ price w v f g x) ∧
    (∀ a : Bucket n,deepAt j k n a r → 1 ≤ price w v f g (encode ∘ a)) ∧
    combine w v (linear U f) (linear V g) n ≤ q

theorem priceAll (q : Ticket → ℚ) (h : ∀ a,Valid j k n a (q a)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg q := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro a
  obtain ⟨A,B,X,Y,H,fa,fb,fx,fy,fh,dh,U,V,w,v,f,g,enc,p,pos,bound,price⟩ := h a
  exact (upper U V w v f g enc p pos bound).trans price

end Middle
end

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] {n : ℕ}

def pairUp (X Y : Type) (n : ℕ) : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun z := fun i => (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def segment (U : X → H → ℚ) (f : (Fin n → X) → ℚ) (a : Fin n → H) :=
  ∑ x,f x * ∏ i,U (x i) (a i)
def joined (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ) (z : Fin n → X × Y) :=
  f (fun i => (z i).1) * g (fun i => (z i).2)

variable (U : X → H → ℚ) (V : Y → H → ℚ) (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ)
theorem separate :
    (∑ z,joined f g z * ∏ i,outer U V (z i)) =
    ∑ a : Fin n → H,segment U f a * segment V g a := by
  have e (z : Fin n → X × Y) :
      (∏ i,outer U V (z i)) = ∑ a : Fin n → H,∏ i,U (z i).1 (a i) * V (z i).2 (a i) :=
    Fintype.prod_sum (fun i h => U (z i).1 h * V (z i).2 h)
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [←Equiv.sum_comp (pairUp X Y n).symm,Fintype.sum_prod_type,segment,segment,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [pairUp,Equiv.coe_fn_symm_mk,joined,prod_mul_distrib]
  ring

theorem cutAverage {k : Fin 3} {j : ℕ} {r : Ticket} (encode : Ticket → X × Y)
    (dom : ∀ p,freq encode p ≤ outer U V p)
    (pos : ∀ z,0 ≤ joined f g z)
    (ok : ∀ a : Bucket n,deepAt j k n a r → 1 ≤ joined f g (encode ∘ a)) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
    ∑ a : Fin n → H,segment U f a * segment V g a := by
  have e := disintegrate (fun (_ : Fin n) (_ : Ticket) => (1:ℚ)) encode (joined f g)
  simp only [prod_const_one,one_mul] at e
  rw [←separate]
  refine le_trans ?_ (le_trans e.le ?_)
  · apply avgMono
    intro a
    unfold Masks.ind
    split
    · exact ok a (by assumption)
    exact pos _
  apply sum_le_sum
  intro z _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun i _ => freqPos encode (z i)) (fun i _ => dom (z i))) (pos z)

end Middle
end

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H] {n : ℕ}
def Symmetric (f : (Fin n → X) → ℚ) :=
  ∀ x (e : Equiv.Perm (Fin n)),f (x ∘ e) = f x
def counts (z : Fin n → H) (h : H) := Fintype.card {i // z i = h}

omit [Fintype H] in
theorem sameCount (U : X → H → ℚ) {f : (Fin n → X) → ℚ} (h : Symmetric f)
    {a b : Fin n → H} (e : counts a = counts b) :
    segment U f a = segment U f b := by
  let w : ∀ c,{i // a i = c} ≃ {i // b i = c} :=
    fun c => Fintype.equivOfCardEq (congrFun e c)
  let v := Equiv.ofFiberEquiv w
  have r (i) : b (v i) = a i := Equiv.ofFiberEquiv_map w i
  rw [segment,segment]
  let y := Equiv.arrowCongr v (Equiv.refl X)
  apply Fintype.sum_equiv y
  intro z
  have q : y z = z ∘ v.symm := rfl
  rw [q,h]
  apply congrArg (fun p => f z * p)
  apply Fintype.prod_equiv v
  intro i
  simp [r]

variable (U : X → H → ℚ) (V : Y → H → ℚ) (f : (Fin n → X) → ℚ) (g : (Fin n → Y) → ℚ)
def grouped :=
  let key := counts (n:=n) (H:=H)
  ∑ m ∈ univ.image key,
    if e : ∃ z,key z = m then
      ((univ.filter fun z => key z = m).card:ℚ) *
        (segment U f e.choose * segment V g e.choose) else 0

theorem byCount (p : Symmetric f) (q : Symmetric g) :
    (∑ a : Fin n → H,segment U f a * segment V g a) = grouped U V f g := by
  let key := counts (n:=n) (H:=H)
  rw [←sum_fiberwise_of_maps_to (show ∀ a ∈ univ,key a ∈ univ.image key from
    fun a ha => mem_image_of_mem key ha)]
  apply sum_congr rfl
  intro m hm
  have h : ∃ z,key z=m := by
    obtain ⟨z,_,e⟩ := mem_image.mp hm
    exact ⟨z,e⟩
  rw [dif_pos h,←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  have e : counts z=counts h.choose := (mem_filter.mp hz).2.trans h.choose_spec.symm
  rw [sameCount U p e,sameCount V q e]

end Middle
end

namespace Middle
variable {X Y H : Type} {n : ℕ}
def heard (D : X → Claims) (x : Fin n → X) : Claims := fun q => ∃ i,D (x i) q

theorem sameHeard (D : X → Claims) (x : Fin n → X) (e : Equiv.Perm (Fin n)) :
    heard D (x ∘ e) = heard D x := by
  funext q
  exact propext ⟨fun ⟨i,p⟩ => ⟨e i,p⟩,
    fun ⟨i,p⟩ => ⟨e.symm i,by simpa using p⟩⟩

def before (d : ℕ) (D : X → Claims) (x : Fin n → X) :=
  Masks.ind (∀ i<d,∀ b,heard D x (.early i b))
def after (d j : ℕ) (D : Y → Claims) (x : Fin n → Y) :=
  let m := heard D x
  Masks.ind (¬(∀ b,m (.early j b)) ∧
    (∀ i,d ≤ i → i<j → ∀ b,m (.early i b)) ∧
    (∀ i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i → m (.later i ys)) ∧
    ∀ i,m (.last i))

variable (d j : ℕ) (D : X → Claims) (E : Y → Claims)

theorem beforeSym : Symmetric (n:=n) (before d D) := by
  intro x e
  simp only [before,sameHeard]
theorem afterSym : Symmetric (n:=n) (after d j E) := by
  intro x e
  simp only [after,sameHeard]

theorem positive (z : Fin n → X × Y) :
    0 ≤ joined (before d D) (after d j E) z := by
  simp only [joined,before,after,Masks.ind]
  split_ifs <;> norm_num

variable (k : Fin 3) (r : Ticket) (encode : Ticket → X × Y)
def faithful :=
  (∀ a i,i<d → ∀ b,D (encode a).1 (.early i b) ↔ probe k j r a (.early i b)) ∧
  (∀ a i,d ≤ i → i ≤ j → ∀ b,E (encode a).2 (.early i b) ↔ probe k j r a (.early i b)) ∧
  (∀ a i,j ≤ i → i<44 → ∀ ys : List Bool,ys.length=45-i →
    (E (encode a).2 (.later i ys) ↔ probe k j r a (.later i ys))) ∧
  (∀ a i,E (encode a).2 (.last i) ↔ probe k j r a (.last i))

theorem passed (hd : d ≤ j) (rep : faithful d j D E k r encode)
    (x : Bucket n) (h : deepAt j k n x r) :
    1 ≤ joined (before d D) (after d j E) (encode ∘ x) := by
  obtain ⟨_,miss,old,late,last⟩ := (admittedDeep k j r x).mpr h
  have p : ∀ i<d,∀ b,heard D (fun h => (encode (x h)).1) (.early i b) := by
    intro i e b
    obtain ⟨z,m⟩ := old i (by omega) b
    exact ⟨z,(rep.1 _ _ e _).mpr m⟩
  simp only [joined,before,after,Function.comp_apply,show
    Masks.ind (∀ i<d,∀ b,heard D (fun h => (encode (x h)).1) (.early i b))=1 from if_pos p,one_mul]
  unfold Masks.ind
  refine le_of_eq (if_pos ?_).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    apply miss
    intro b
    obtain ⟨i,m⟩ := e b
    exact ⟨i,(rep.2.1 _ _ hd le_rfl b).mp m⟩
  · intro i u v b
    obtain ⟨z,m⟩ := old i v b
    exact ⟨z,(rep.2.1 _ _ u v.le b).mpr m⟩
  · intro i u v ys w
    obtain ⟨z,m⟩ := late i u v ys w
    exact ⟨z,(rep.2.2.1 _ _ u v _ w).mpr m⟩
  intro i
  obtain ⟨z,m⟩ := last i
  exact ⟨z,(rep.2.2.2 _ i).mpr m⟩

end Middle
end

namespace Middle
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [DecidableEq H]
variable {j n d : ℕ} {k : Fin 3} {r : Ticket}
theorem twoParts (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (hd : d ≤ j) (rep : faithful d j D E k r f)
    (U : X → H → ℚ) (V : Y → H → ℚ) (dom : ∀ p,freq f p ≤ outer U V p) :
    avg (fun a : Bucket n => Masks.ind (deepAt j k n a r)) ≤
      grouped (n:=n) U V (before d D) (after d j E) := by
  rw [←byCount _ _ _ _ (beforeSym _ _) (afterSym _ _ _)]
  exact cutAverage U V _ _ f dom (positive d j D E) (passed d j D E k r f hd rep)

def Charge (j : ℕ) (k : Fin 3) (n : ℕ) (r : Ticket) (p : ℚ) :=
  ∃ (d : ℕ) (X Y H : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype H)
    (_ : DecidableEq H) (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (U : X → H → ℚ) (V : Y → H → ℚ),
    d ≤ j ∧ faithful d j D E k r f ∧ (∀ z,freq f z ≤ outer U V z) ∧
      grouped (n:=n) U V (before d D) (after d j E) ≤ p

theorem regular (p : Ticket → ℚ) (h : ∀ r,Charge j k n r (p r)) :
    occurrenceCost (deepAt j) k n ≤ Load.unitCap k * avg p := by
  rw [occurrenceCost,avgTimes,Paired.swapAvg]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro a
  obtain ⟨t,X,Y,H,ix,iy,ih,dh,D,E,f,U,V,ht,rep,dom,fee⟩ := h a
  exact (twoParts D E f ht rep U V dom).trans fee

end Middle
end

namespace Middle
variable {X Y I J H S : Type} [Fintype H] [Fintype S]
def extension (i : X → I) (a : X → ℚ) (U : I → H → ℚ) (x : X) (h : H) :=
  a x * U (i x) h

variable (i : X → I) (j : Y → J) (a : X → ℚ) (b : Y → ℚ)
    (L : I → S → ℚ) (R : J → S → ℚ) (U : I → H → ℚ) (V : J → H → ℚ)

theorem scale (x : X) (y : Y) :
    outer (extension i a U) (extension j b V) (x,y) =
    a x * b y * outer U V (i x,j y) := by
  simp only [outer,extension,mul_sum]
  apply sum_congr rfl
  intro h _
  ring

theorem lift (enc : Ticket → X × Y)
    (pos : ∀ x,0 ≤ a x) (nonneg : ∀ y,0 ≤ b y)
    (counts : ∀ x y,freq enc (x,y) ≤ ∑ s,(a x * L (i x) s) * (b y * R (j y) s))
    (matrix : ∀ u v,outer L R (u,v) ≤ outer U V (u,v))
    (p : X × Y) :
    freq enc p ≤ outer (extension i a U) (extension j b V) p := by
  obtain ⟨x,y⟩ := p
  refine (counts x y).trans ?_
  change outer (extension i a L) (extension j b R) (x,y) ≤ _
  rw [scale,scale]
  exact mul_le_mul_of_nonneg_left (matrix _ _) (mul_nonneg (pos x) (nonneg y))

variable [Fintype X] [Fintype Y] [DecidableEq H]
theorem compressed {k : Fin 3} {t d n : ℕ} {r : Ticket}
    (D : X → Claims) (E : Y → Claims) (f : Ticket → X × Y)
    (hd : d ≤ t) (rep : faithful d t D E k r f)
    (pos : ∀ x,0 ≤ a x) (nonneg : ∀ y,0 ≤ b y)
    (counts : ∀ x y,freq f (x,y) ≤ ∑ s,(a x * L (i x) s) * (b y * R (j y) s))
    (matrix : ∀ u v,outer L R (u,v) ≤ outer U V (u,v)) :
    avg (fun x : Bucket n => Masks.ind (deepAt t k n x r)) ≤
    grouped (n:=n) (extension i a U) (extension j b V) (before d D) (after d t E) :=
  twoParts D E f hd rep _ _ (lift i j a b L R U V f pos nonneg counts matrix)

end Middle
end

namespace Sparse
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X]

def transport (d : X) (p q : X → ℚ) (x y : X) : ℚ :=
  if x = d then q y - (if y = d then 0 else p y) else if x = y then p x else 0

theorem raiseDark (d : X) (p q : I → X → ℚ) (fee : (I → X) → ℚ)
    (p0 : ∀ i x, 0 ≤ p i x) (qd : ∀ i, 0 ≤ q i d)
    (eq : ∀ i, ∑ x,p i x = ∑ x,q i x) (dom : ∀ i x, x ≠ d → p i x ≤ q i x)
    (growth : ∀ x y, (∀ i,x i = d ∨ x i = y i) → fee x ≤ fee y) :
    (∑ x, fee x * ∏ i,p i (x i)) ≤ (∑ y, fee y * ∏ i,q i (y i)) := by
  let T := fun i => transport d (p i) (q i)
  have ep (i : I) (x : X) : p i x = ∑ y, T i x y := by
    by_cases h : x = d
    · subst x
      have e (y : X) : (if y = d then 0 else p i y) = p i y - (if y = d then p i y else 0) := by
        split <;> simp
      simp only [T,transport,if_true,e,sum_sub_distrib,←eq]
      simp
    simp [T,transport,h]
  have eq' (i : I) (y : X) : q i y = ∑ x, T i x y := by
    have e (x : X) : T i x y =
        (if x = d then q i y - (if y = d then 0 else p i y) else 0) +
        (if x = y then (if y = d then 0 else p i y) else 0) := by
      by_cases h : x = y
      · subst x
        by_cases g : y = d <;> simp [T,transport,g]
      simp [T,transport,h]
    simp [e,sum_add_distrib]
  simp_rw [ep,eq',←show ∀ (x : I → X), (∑ y : I → X, ∏ i,T i (x i) (y i)) =
       ∏ i,∑ a,T i (x i) a from fun x => (Fintype.prod_sum (fun i y => T i (x i) y)).symm]
  have e (y : I → X) : (∏ i,∑ a,T i a (y i)) = ∑ x : I → X, ∏ i,T i (x i) (y i) :=
    Fintype.prod_sum (fun i x => T i x (y i))
  simp_rw [e,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  apply sum_le_sum
  intro x _
  by_cases h : ∀ i,x i = d ∨ x i = y i
  · apply mul_le_mul_of_nonneg_right (growth x y h)
    apply prod_nonneg
    intro i _
    dsimp [T,transport]
    split_ifs with _ b
    · rw [b,sub_zero];exact qd i
    · exact sub_nonneg.mpr (dom _ _ b)
    · exact p0 _ _
    · exact le_rfl
  push Not at h
  obtain ⟨i,u,v⟩ := h
  have t : (∏ i,T i (x i) (y i)) = 0 := prod_eq_zero (mem_univ i) (by simp [T,transport,u,v])
  simp [t]

end Sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
