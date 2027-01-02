import Uniform2754OrdinaryHistoryProbeCensus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Middle
section
section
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
end

section
section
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
end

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
end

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
end

section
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
end

section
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
end

section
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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
