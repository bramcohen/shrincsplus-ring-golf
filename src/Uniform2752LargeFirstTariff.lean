import Uniform2752LargeFirstPayments
import Uniform2752LargeFirstOwners
import Uniform2752LargeFirstWitness
import Alias29ContactsKeys
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Uniform2752LargeFirstAlphabet
import Uniform2752MarkedArrival
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

section
variable {S U : Type} [Fintype U]

def sandwich (x y : ℚ) := 0 ≤ x ∧ x ≤ y

theorem sandwich.add {a b c d : ℚ} (h : sandwich a b) (g : sandwich c d) :
    sandwich (a+c) (b+d) := ⟨add_nonneg h.1 g.1,add_le_add h.2 g.2⟩

theorem sandwich.mul {a b c d : ℚ} (h : sandwich a b) (g : sandwich c d) :
    sandwich (a*c) (b*d) :=
  ⟨mul_nonneg h.1 g.1,mul_le_mul h.2 g.2 g.1 (h.1.trans h.2)⟩

def below (a b : Pieces S U) :=
  ∀ i j u, sandwich (a.x true i j u) (b.x true i j u) ∧
    sandwich (a.y true i j u) (b.y true i j u)

theorem paths_le {n : ℕ} {A B : Fin n → Pieces S U} (le : ∀ z, below (A z) (B z))
    {g : S → ℚ} (hg : ∀ i, 0 ≤ g i) (i : S) (s : Fin n → S) (u : Fin n → U) :
    sandwich (plainPath true g A i s u) (plainPath true g B i s u) ∧
    sandwich (changedPath true g A i s u) (changedPath true g B i s u) := by
  induction n generalizing i with
  | zero => exact ⟨⟨hg i,le_rfl⟩,le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (A := fun z => A z.succ) (B := fun z => B z.succ)
      (fun z => le z.succ) (s 0) (fun z => s z.succ) (fun z => u z.succ)
    obtain ⟨x,y⟩ := le 0 i (s 0) (u 0)
    exact ⟨x.mul a,(x.mul b).add (y.mul a)⟩

theorem history_le {n : ℕ} {A B : Fin n → Pieces S U} (le : ∀ z, below (A z) (B z))
    {v g : S → ℚ} (hv : ∀ i, 0 ≤ v i) (hg : ∀ i, 0 ≤ g i)
    {c : ℚ} (hc : 0 ≤ c) (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g c A s u ≤ historyCost true v g c B s u := by
  obtain ⟨x,y⟩ := paths_le le hg (s 0) (fun z => s z.succ) u
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left x.2 hc) y.2) (hv _)

end


theorem Rank.bill0 (words : List Rank.Letter) (L : Law) (f : Option (Fin 4))
    (i h : FirstState) (m : Fin 15) (p : Miss → ℚ) (hp : ∀ D, 0 ≤ p D) :
    0 ≤ Rank.bill words L f i h m p := by
  unfold Rank.bill
  split
  · dsimp only
    refine mul_nonneg (by positivity) (div_nonneg ?_ (by positivity))
    exact sum_nonneg fun x _ => mul_nonneg (by positivity) (hp _)
  · exact le_rfl

namespace Slots

def exactPlain (s : Slots) (words : List Rank.Letter) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := Rank.bill words s.law none i h m (s.toll j z i h none)
  pos i h _m := Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)

def exactChange (s : Slots) (words : List Rank.Letter) (j : ℕ) (z : Fin 11) : Entry where
  pay i h m := ∑ a, (s.free a * Rank.bill words s.law none i h m (s.toll j z i h (some a)) +
      s.force a * Rank.bill words s.law (some a) i h m (s.toll j z i h none))
  pos i h _m := sum_nonneg fun _a _ => add_nonneg
    (mul_nonneg (s.free0 _) (Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)))
    (mul_nonneg (s.force0 _) (Rank.bill0 _ _ _ _ _ _ _ (s.toll0 j z i h _)))

end Slots

theorem cut_le {x y : Entry} (k : Fin 3) (z : Fin 11) (p e : ℕ)
    (i h : FirstState) (m : Fin 15) (le : x.pay i h m ≤ y.pay i h m) :
    sandwich (x.cut k z p e true i h m) (y.cut k z p e true i h m) := by
  unfold Entry.cut
  split
  · exact ⟨x.pos ..,le⟩
  · exact ⟨le_rfl,le_rfl⟩

namespace Rates

def exactFlow (r : Rates) (words : Fin 11 → List Rank.Letter) (v : Front)
    (k : Fin 3) (j p e : ℕ) : Flow :=
  fun z => buildPiece k z p e ((r.slots v j z).exactPlain (words z) j z)
    ((r.slots v j z).exactChange (words z) j z)

theorem lower_flow {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (k : Fin 3) (j p e : ℕ) (z : Fin 11) :
    below (r.exactFlow words v k j p e z) ((r.inputs v j).pieces k j p e z) := by
  intro i h m
  have hv : Rank.realized (words z) (r.slots v j z).law := ok z
  constructor
  · apply cut_le
    exact Slots.ordinary_le hv j z i h m
  · apply cut_le
    rw [retained]
    exact Slots.modified_le hv j z i h m

theorem lower_history {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (k : Fin 3) (j p e : ℕ) (start : FirstState → ℚ) (hs : ∀ i, 0 ≤ start i)
    (hg : ∀ b c, 0 ≤ r.guard b c) (s : Fin 12 → FirstState) (u : Fin 11 → Fin 15) :
    historyCost true start (fun i => r.guard (decide (4 ≤ i.2.val)) i.1)
      v.normal (r.exactFlow words v k j p e) s u ≤
    historyCost true start (fun i => r.guard (decide (4 ≤ i.2.val)) i.1)
      v.normal ((r.inputs v j).pieces k j p e) s u :=
  history_le (lower_flow ok v k j p e) hs (fun _i => hg _ _) v.normal0 s u

end Rates


theorem word_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36)
    {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (hg : ∀ d c, 0 ≤ r.guard d c)
    (contact : ∀ t, admissible k q e t →
      fixedValue P k e j b t ≤ pathBill k q
        (r.exactFlow words v k j (past (fourth k q) e) e) true
        (fun i => r.guard (decide (4 ≤ i.2.val)) i.1) v.normal t) :
    FirstCover.value P k e j b ≤
      ((r.inputs v j).makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  refine built_contact P b he hj (r.inputs v j) fun t ht => (contact t ht).trans ?_
  exact Rates.lower_history ok v k j (past (fourth k q) e) e (firstMass k q)
    (firstMass_nonneg k q) hg t.state t.arrivals
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false

section
variable {S U : Type} [Fintype U]

def plainAt {n : ℕ} (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) (z : Fin n) :=
  (B z).x true (s z.castSucc) (s z.succ) (u z)

def changeAt {n : ℕ} (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) (z : Fin n) :=
  (B z).y true (s z.castSucc) (s z.succ) (u z)

def specialSum {n : ℕ} (x y : Fin n → ℚ) :=
  ∑ i : Fin n, ∏ z : Fin n, if z = i then y z else x z

theorem special_succ {n : ℕ} (x y : Fin (n+1) → ℚ) :
    specialSum x y = x 0 * specialSum (fun i => x i.succ) (fun i => y i.succ) +
      y 0 * ∏ i : Fin n, x i.succ := by
  have ne (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  unfold specialSum
  rw [Fin.sum_univ_succ,add_comm,mul_sum]
  simp only [Fin.prod_univ_succ,Fin.succ_ne_zero,ne,if_true,if_false,
    Fin.succ_inj]

theorem plain_prod {n : ℕ} (g : S → ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    plainPath true g B (s 0) (fun z => s z.succ) u =
      (∏ z, plainAt B s u z) * g (s (Fin.last n)) := by
  induction n with
  | zero => simp [plainPath,Fin.last]
  | succ n ih =>
    rw [plainPath,Fin.prod_univ_succ, mul_assoc]
    exact congrArg (_ * ·) (ih (fun i => B i.succ) (fun i => s i.succ) (fun i => u i.succ))

theorem change_prod {n : ℕ} (g : S → ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    changedPath true g B (s 0) (fun z => s z.succ) u =
      specialSum (plainAt B s u) (changeAt B s u) * g (s (Fin.last n)) := by
  induction n with
  | zero => simp [specialSum,changedPath]
  | succ n ih =>
    rw [changedPath,special_succ,add_mul,mul_assoc,mul_assoc]
    exact congrArg₂ (· + ·)
      (congrArg (_ * ·) (ih (fun i => B i.succ) (fun i => s i.succ) (fun i => u i.succ)))
      (congrArg (_ * ·) (plain_prod g (fun i : Fin n => B i.succ)
        (fun i => s i.succ) (fun i => u i.succ)))

theorem history_product {n : ℕ} (v g : S → ℚ) (a : ℚ) (B : Fin n → Pieces S U)
    (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g a B s u =
      v (s 0) * ((a * ∏ z, plainAt B s u z) +
        specialSum (plainAt B s u) (changeAt B s u)) * g (s (Fin.last n)) := by
  rw [historyCost,plain_prod,change_prod]
  ring

theorem special_erase {n : ℕ} (x y : Fin n → ℚ) :
    specialSum x y =
      ∑ i : Fin n, y i * ∏ z ∈ univ.erase i, x z := by
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i),if_pos rfl]
  refine congrArg (_ * ·) (prod_congr rfl fun z hz => ?_)
  exact if_neg (mem_erase.mp hz).1

end

def remaining {S U : Type} [Fintype U] {n : ℕ} (g : S → ℚ) (a : ℚ)
    (B : Fin n → Pieces S U) (s : Fin (n+1) → S) (u : Fin n → U) :=
  ((a * ∏ z, plainAt B s u z) +
    ∑ i : Fin n, changeAt B s u i * ∏ z ∈ univ.erase i, plainAt B s u z) *
      g (s (Fin.last n))

theorem factor_initial {S U : Type} [Fintype U] {n : ℕ} (v g : S → ℚ) (a : ℚ)
    (B : Fin n → Pieces S U) (s : Fin (n+1) → S) (u : Fin n → U) :
    historyCost true v g a B s u = v (s 0) * remaining g a B s u := by
  rw [history_product,special_erase,remaining,mul_assoc]

def scheduleBill (r : Rates) (words : Fin 11 → List Rank.Letter) (v : Front)
    (k : Fin 3) (q e j : ℕ) (t : Timeline) :=
  remaining (fun i : FirstState => r.guard (decide (4 ≤ i.2.val)) i.1)
    v.normal (r.exactFlow words v k j (past (fourth k q) e) e) t.state t.arrivals

theorem scheduled_contact {k : Fin 3} {q e j : ℕ} (P : Plan q) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (fourth k q)) (hj : j < 36)
    {r : Rates} {words : Fin 11 → List Rank.Letter}
    (ok : ∀ z, Rank.realized (words z) (r.law z)) (v : Front)
    (hg : ∀ d c, 0 ≤ r.guard d c)
    (contact : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      avg (fun x => Start.fiber (Start.unpackTicket k) (Event.owner k x) S
        (fun a => Start.fee P k e j b t a x)) ≤
        (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
          scheduleBill r words v k q e j t) :
    FirstCover.value P k e j b ≤
      ((r.inputs v j).makeRow k j (past (fourth k q) e) e hj).cost k q e := by
  refine word_contact P b he hj ok v hg fun t ht => ?_
  rw [pathBill,factor_initial]
  exact Start.initial P k e j b t ht _ (contact t ht)
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace UnionLaw

abbrev Mask := Finset (Fin 4)

def extend (r h : Mask → ℕ) (D : Mask) :=
  ∑ A, ∑ B, if A ∪ B = D then r A * h B else 0

variable {X : Type} [Fintype X]

def hist (f : X → Mask) (D : Mask) := ∑ x, if f x = D then 1 else 0

theorem hist_sum (f : X → Mask) (p : Mask → ℕ) :
    ∑ D, hist f D * p D = ∑ x, p (f x) := by
  simp only [hist,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem extend_sum (r h p : Mask → ℕ) :
    ∑ D, extend r h D * p D = ∑ A, r A * ∑ B, h B * p (A ∪ B) := by
  simp only [extend,sum_mul,ite_mul,zero_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  simp

def gather {n : ℕ} (f : X → Mask) (v : Fin n → X) := univ.biUnion fun i => f (v i)

def start (D : Mask) : ℕ := if D = ∅ then 1 else 0

def iterate (h : Mask → ℕ) : ℕ → Mask → ℕ
  | 0 => start
  | n+1 => extend h (iterate h n)

theorem iter_sum (f : X → Mask) (n : ℕ) (p : Mask → ℕ) :
    ∑ D, iterate (hist f) n D * p D = ∑ v : Fin n → X, p (gather f v) := by
  induction n generalizing p with
  | zero => simp [iterate,start,gather,ite_mul]
  | succ n ih =>
    simp only [iterate]
    rw [extend_sum,hist_sum,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X))
      (fun v => p (gather f v)),Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [ih]
    refine sum_congr rfl fun v _ => congrArg p ?_
    ext i
    simp [gather,Fin.exists_fin_succ,Fin.consEquiv_apply]

def win (D : Mask) := if D = univ then (1 : ℕ) else 0

def count {Y : Type} [Fintype Y] (f : X → Mask) (g : Y → Mask) (c h : ℕ) :=
  extend (iterate (hist f) c) (iterate (hist g) h) univ

theorem exact_count {Y : Type} [Fintype Y] (f : X → Mask) (g : Y → Mask) (c h : ℕ) :
    count f g c h = ∑ u : Fin c → X, ∑ v : Fin h → Y,
      win (gather f u ∪ gather g v) := by
  let a := iterate (hist f) c
  let b := iterate (hist g) h
  have eq : count f g c h = ∑ D, extend a b D * win D := by
    simp [win,mul_ite,count,a,b]
  rw [eq,extend_sum]
  unfold a b
  rw [iter_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [iter_sum]

end UnionLaw

namespace UnionLaw

def guardTerm (cnt : ℕ → ℕ → ℕ) (c r h : ℕ) : ℚ :=
  (cnt c h : ℚ) / (1020^(1+c+h) * (h.factorial : ℚ)) * ((r : ℚ)/2048)^h

def guardPrice (cnt : ℕ → ℕ → ℕ) (c r : ℕ) : ℚ :=
  min 1 (∑ h : Fin 5, guardTerm cnt c r h.val)

theorem guardPrice0 (cnt : ℕ → ℕ → ℕ) (c r : ℕ) : 0 ≤ guardPrice cnt c r := by
  refine le_min zero_le_one (sum_nonneg fun h _ => ?_)
  unfold guardTerm
  positivity

theorem guardPrice_mono (cnt : ℕ → ℕ → ℕ) (c : ℕ) {r s : ℕ} (le : r ≤ s) :
    guardPrice cnt c r ≤ guardPrice cnt c s := by
  refine min_le_min le_rfl (sum_le_sum fun h _ => ?_)
  unfold guardTerm
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast le)
      (by positivity)) _) (by positivity)

end UnionLaw

namespace UnionLaw

open Contacts PhysicalRanks
abbrev Outside := ↥Witness.offsets × Column

def siteOf (o : ↥Witness.offsets) : Site := ⟨o.val.toNat % 2049,Nat.mod_lt _ (by decide)⟩

def supply (a b : End) : Mask := univ.filter (Contacts.Masks.supplies a b)

theorem translate (x y : Site) (u v : Column) :
    supply (realize (x+y) u) (realize x v) = supply (realize y u) (realize 0 v) := by
  ext i
  have eq := suppliesAdd x (realize y u) (realize 0 v) i
  have base : liftBy x (realize 0 v) = realize x v := by simp [liftBy,realize]
  rw [base,show liftBy x (realize y u) = realize (x+y) u by rfl] at eq
  simpa only [supply,mem_filter,mem_univ,true_and] using eq

def inner (t y : Column) := supply (realize 0 y) (realize 0 t)

def outer (t : Column) (y : Outside) := supply (realize (siteOf y.1) y.2) (realize 0 t)

def drawn {c h : ℕ} (x : Site) (u : Fin c → Column) (v : Fin h → Outside) :
    Fin c ⊕ Fin h → End :=
  Sum.elim (fun i => realize x (u i)) (fun j => realize (x + siteOf (v j).1) (v j).2)

theorem full {c h : ℕ} (x : Site) (u : Fin c → Column) (v : Fin h → Outside) (t : Column) :
    gather (inner t) u ∪ gather (outer t) v = univ ↔ Guard (drawn x u v) (realize x t) := by
  rw [Contacts.Masks.splitGuard,eq_univ_iff_forall]
  have home (a : Column) : supply (realize x a) (realize x t) = inner t a := by
    simpa [inner] using translate x 0 a t
  refine forall_congr' fun i => ?_
  simp only [gather,mem_union,mem_biUnion,mem_univ,true_and,Sum.exists,drawn,Sum.elim_inl,
    Sum.elim_inr]
  have mem (a b : End) : Contacts.Masks.supplies a b i ↔ i ∈ supply a b := by simp [supply]
  simp only [mem,home,translate,outer]

def guardCounts (c h : ℕ) := ∑ t, count (inner t) (outer t) c h

theorem columns (x : Site) (c h : ℕ) :
    guardCounts c h = ∑ t : Column, ∑ u : Fin c → Column, ∑ v : Fin h → Outside,
      if Guard (drawn x u v) (realize x t) then 1 else 0 := by
  unfold guardCounts
  simp only [exact_count,win,full x]

end UnionLaw
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

/-- The four flag rows of arrival prices use units of 1/32.
Miss costs and front masses have denominators 2^88 and 2^224. -/
structure Tariff where
  arrive : Fin 4 → ℕ → ℕ
  price : ℕ → ℕ
  guard : Bool → ℕ
  front : Fin 7 → ℕ

namespace Tariff

def support (k : Fin 3) (z : Fin 11) : Miss :=
  univ.filter fun a => 11 ≤ 4 + k.val + Front.slot z a

def group (f : Fin 8) : Fin 4 := ⟨f.val / 2, by omega⟩

def blockPrice (t : Tariff) (z : Fin 11) (f : Fin 8) :=
  (univ.sup (fun a : Fin 4 => t.arrive (group f) (Front.slot z a)) + 31) / 32

theorem price_le (t : Tariff) (z : Fin 11) (f : Fin 8) (a : Fin 4) :
    t.arrive (group f) (Front.slot z a) ≤ 32 * t.blockPrice z f := by
  have h := le_sup (s := univ) (f := fun x : Fin 4 => t.arrive (group f) (Front.slot z x))
    (mem_univ a)
  unfold blockPrice
  omega

theorem support_iff (k : Fin 3) (z : Fin 11) (a : Fin 4) :
    a ∈ support k z ↔ 1024 < 2^(4+k.val) * 2^(Front.slot z a) := by
  rw [support,mem_filter,← pow_add]
  change (_ ∧ _) ↔ (2:ℕ)^10 < _
  rw [pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _,h⟩⟩

def initial (t : Tariff) : Front where
  zero := (t.front 0 : ℚ) / 2^224
  mass i := (t.front i.succ : ℚ) / 2^224
  zero0 := by positivity
  mass0 _ := by positivity

def rates (t : Tariff) (k : Fin 3) : Rates where
  law z := Rank.table z (support k z) (t.blockPrice z)
  price i := (t.price i : ℚ) / 2^88
  nonneg _ := by positivity
  guard d c := UnionLaw.guardPrice UnionLaw.guardCounts c.val (t.guard d)

theorem realized (t : Tariff) (k : Fin 3) (z : Fin 11) :
    Rank.realized (Rank.alphabet z) ((t.rates k).law z) :=
  Rank.table_realized z _ _

theorem guard0 (t : Tariff) (k : Fin 3) (d : Bool) (c : Fin 34) :
    0 ≤ (t.rates k).guard d c := UnionLaw.guardPrice0 ..

end Tariff

namespace Tariff
open Ordering

theorem feasible {q : ℕ} (L : Law) (i j : FirstState) (m : Fin 15)
    (C : ℕ → Finset (Fin q)) (f : Option (Fin q))
    (hf : ∀ l, f = some l → l ∈ freshSet C)
    (hs : ∀ l ∈ freshSet C, turn C l ∈ L.support)
    (hm : m.val = (freshSet C).card)
    (bal : j.1.val ≤ i.1.val + m.val) :
    L.feasible (f.map (turn C)) i j m := by
  have empty (h : L.support = ∅) : m.val = 0 := by
    rw [hm,card_eq_zero]
    refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
    exact notMem_empty _ (h ▸ hs l hl : turn C l ∈ (∅ : Miss))
  cases f with
  | none => exact ⟨Nat.zero_le _,bal,by simp,empty⟩
  | some l =>
    have mem := hf l rfl
    refine ⟨?_,bal,?_,empty⟩
    · rw [hm]
      exact card_pos.mpr ⟨l,mem⟩
    · intro a eq
      exact Option.some.inj eq ▸ hs l mem

end Tariff

namespace Tariff
open Ordering Contacts Paths Batch SweepMatrix MiddleBand
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem supported (k : Fin 3) (a : Bucket q) (r : Ticket) (z : Fin 11)
    (l : Fin q) (hl : l ∈ freshSet (active k a r z)) :
    turn (active k a r z) l ∈ support k z := by
  let i := turn (active k a r z) l
  have en : l ∈ active k a r z (i.val+1) := (at_turn hl).1
  have ne : l ∉ active k a r z i.val := (at_turn hl).2
  have hit : a l ∈ arrival k r (Front.slot z i) := by
    simp only [active,centralLabels,mem_filter,mem_univ,true_and,← Nat.add_assoc] at en ne
    exact mem_filter.mpr ⟨mem_univ _,ne,en⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  change 11 ≤ 4+k.val+Front.slot z i
  by_contra small
  rw [arrival_empty _ _ _ (by omega)] at hit
  exact notMem_empty _ hit

theorem tape_feasible (p : Tariff) (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ)
    (h : allowed (MiddleBand.physical k q) a r) (z : Fin 11)
    (f : Option (Fin q)) (hf : ∀ l, f = some l → l ∈ freshSet (active k a r z)) :
    ((p.rates k).law z).feasible (f.map (turn (active k a r z)))
      ((tapeRecord k a r j).state z.castSucc) ((tapeRecord k a r j).state z.succ)
      ((tapeRecord k a r j).arrivals z) := by
  have cnt (x : Fin 12) : ((tapeRecord k a r j).state x).1.val = boundaryCount k a r x :=
    Nat.mod_eq_of_lt (boundary_limit k a r h x)
  have bound : arrivals11 (MiddleBand.physical k q) a r z < 15 :=
    lt_of_not_ge fun bad => h (.inr (.inr (.inr ⟨z,bad⟩)))
  have arr : ((tapeRecord k a r j).arrivals z).val =
      arrivals11 (MiddleBand.physical k q) a r z := Nat.mod_eq_of_lt bound
  refine feasible _ _ _ _ _ f hf (supported k a r z) ?_ ?_
  · exact arr.trans (arrivals11_eq k a r z)
  · rw [cnt,cnt,arr,boundary_start,boundary_end,count_balance]
    exact Nat.le_add_right _ _

end Tariff

namespace Tariff

def row (p : Tariff) (k : Fin 3) (q e j : ℕ) (hj : j < 36) :=
  (((p.rates k).inputs p.initial j).makeRow k j (past (fourth k q) e) e hj)

def covers {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool) :=
  ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    avg (fun x => Start.fiber (Start.unpackTicket k) (Event.owner k x) S
      (fun a => Start.fee P k e j b t a x)) ≤
      (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
        scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t

theorem quoted {k : Fin 3} {q : ℕ} {J : Finset ℕ} (R : Rate) (cap : ℕ → ℕ → Bool → ℚ)
    (price : ℕ → ℕ → Bool → Tariff) (valid : ∀ j ∈ J, j < 36)
    (physical : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j ∈ J,
      ∀ b, FirstCover.supported k j b →
        (price e j b).covers (firstPlan q (R e j b)) k e j b)
    (budget : ∀ e ∈ MiddleBand.endpoints false (fourth k q), ∀ j, ∀ hj : j ∈ J,
      ∀ b, FirstCover.supported k j b →
        ((price e j b).row k q e j (valid j hj)).directedCost k q e ≤ cap e j b) :
    Quoted k q J R cap := by
  intro e he j hj b hb
  let p := price e j b
  refine ⟨p.row k q e j (valid j hj),?_,budget e he j hj b hb⟩
  exact scheduled_contact _ b he (valid j hj) (p.realized k) p.initial
    (p.guard0 k) (physical e he j hj b hb)

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
