import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Loop
import Uniform2754ChainWarmProofTraceLagHornerDebtAlign
import Uniform2754ChainWarmProofTraceLagHornerConclude
import Uniform2754ChainWarmProofTraceLagHornerLoopPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 450000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}


open Lag.Horner.Choice.Pool (payout)

namespace AnyLoad
/-- Keep the three count inputs explicit, so the same invoice accepts any
    grouping of menu, stage and degree without expanding its proofs. -/
abbrev Fee := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def authorized (q : ℕ) (d : Fin 4) (F : Fee) :=
  ∀ k ≤ q,∀ m ∈ Bands.first d,∀ v : Mask,∀ x ∈ compactList q k,
    ∀ j, j+x.1 ≤ k → ∀ b, b<26 → k+b ≤ q →
      panelFee q d (panelMask q m v k j b x) ≤
        F (maskSlot m).val (maskSlot v).val k j b x.1 x.2.1 x.2.2

def certified (q cap : ℕ) (d : Fin 4) (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∀ m ∈ Bands.first d,∀ k ≤ cap, ∀ j ≤ k,∀ b, k+b ≤ cap → ∀ p,k+b+p ≤ q →
    Lag.Horner.Panel.totalBand q cap k j b p (maskSlot m).val WarmCore.Cube16B7.data
      WarmCore.Cube16B8.data Z₁ Z₂ < 2^1472

def part (q cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee)
    (m v k j b s p y : ℕ) :=
  let fee := F m v k j b s p y
  if fee = 0 then 0 else fee * entireRead q cap W D Z₁ Z₂ m v k j b s p y

def row (q cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) (m v k : ℕ) :=
  Tight.loop (fun s => Tight.loop (fun p => Tight.loop (fun y =>
    Tight.loop (fun j => Tight.loop (fun b => part q cap W D Z₁ Z₂ F m v k j b s p y)
      (min 26 (q-k+1))) (k-s+1)) (s+p+1)) (q-k+1)) (k+1)

def income (T : Frames i) (B : WidthBasis i) := fun l => held (i.val+1) l (unified T B)

def blocks (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) :=
  ∑ k ∈ range (i.val+1+1),∑ x ∈ choices (i.val+1) d k,
    ∑ j ∈ range (k-x.2.2.1+1),∑ b ∈ range (min 26 (i.val+1-k+1)),
      part (i.val+1) cap (income T B) (discarded T B) Z₁ Z₂ F
        (maskSlot x.1).val (maskSlot x.2.1).val k j b x.2.2.1 x.2.2.2.1 x.2.2.2.2

private theorem pad (n m : ℕ) (h : m ≤ n) (f : ℕ → ℕ) :
    ∑ a ∈ range m,f a = ∑ a ∈ range n,if a < m then f a else 0 := by
  rw [←sum_filter,show (range n).filter (fun a => a < m) = range m by
    ext a; simp only [mem_filter,mem_range]; omega]

private theorem cut (n : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ range n,(if a < 26 then f a else 0) = ∑ a ∈ range (min 26 n),f a := by
  rw [←sum_filter,show (range n).filter (fun a => a < 26) = range (min 26 n) by
    ext a; simp only [mem_filter,mem_range]; omega]

theorem chargeBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) (h : authorized (i.val+1) d F)
    (guard : certified (i.val+1) cap d Z₁ Z₂) :
    complete T B d cap Z₁ Z₂ ≤ blocks T B d cap Z₁ Z₂ F := by
  rw [complete,withheldEq,deferEq]
  simp only [contracted,deferred,blocks,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw [mem_range] at hk
  apply sum_le_sum
  rintro ⟨m,v,s,p,y⟩ hx
  obtain ⟨hm,hv,hx⟩ := (show m ∈ Bands.first d ∧ v ∈ (univ : Finset Mask) ∧
      (s,p,y) ∈ compactList (i.val+1) k by simpa only [choices,mem_product] using hx)
  have valid := hx
  simp only [compactList,mem_filter,mem_product,mem_range] at valid
  dsimp only
  rw [pad (k+1) (k-s+1) (by omega),pad (k+1) (k-s+1) (by omega),←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  split
  · rw [cut,←sum_add_distrib]
    apply sum_le_sum
    intro b hb
    rw [mem_range] at hb
    have he := h k (by omega) m hm v (s,p,y) hx j (by dsimp; omega) b (by omega) (by omega)
    have validBand : k+b ≤ cap → k+b+p ≤ i.val+1 →
        packedSafe (i.val+1) cap Z₁ Z₂ (panelMask (i.val+1) m v k j b (s,p,y)) j b :=
      fun h₁ h₂ => guard m hm k (by omega) j (by omega) b h₁ p h₂
    have hc := loadedReadEq T B cap Z₁ Z₂ m v k j b s p y (by omega) (by omega) (by omega) validBand
    have hz := debtReadEq (show i.val+1 ≤ 28 by omega) (show s+p ≤ i.val+1 by omega)
      (show y ≤ s+p by omega) v k j b
    simp only [part,show ∀ A B : ℕ,(if A = 0 then 0 else A*B) = A*B by intro A B; by_cases e : A = 0 <;> simp [e]]
    apply le_trans _ (Nat.mul_le_mul_right _ he)
    rw [entireRead]
    change combinedPart T B cap Z₁ Z₂ (panelMask (i.val+1) m v k j b (s,p,y)) j b =
      loadedRead (i.val+1) cap (income T B) Z₁ Z₂ (maskSlot m).val (maskSlot v).val k j b s p y at hc
    rw [←hc]
    simp only [activeBill,claimed,show s+j ≤ k by omega,and_true,←hz,←leftDebt,
      panelMask]
    split <;> exact le_of_eq (by ring)
  simp [claimed,show ¬s+j ≤ k by omega]

#print axioms chargeBound

open EightMenu (owned ownedSlot putSlots)
def subtotal (q cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) (k m : ℕ) :=
  Tight.loop (fun v => row q cap W D Z₁ Z₂ F m v k) 16

def total (q cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) (d : Fin 4) :=
  ∑ k ∈ range (q+1),∑ m ∈ (range 16).filter (owned d.val),subtotal q cap W D Z₁ Z₂ F k m

theorem totalBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (F : Fee) (h : authorized (i.val+1) d F)
    (guard : certified (i.val+1) cap d Z₁ Z₂) :
    complete T B d cap Z₁ Z₂ ≤
      total (i.val+1) cap (income T B) (discarded T B) Z₁ Z₂ F d := by
  apply (chargeBound T B d cap Z₁ Z₂ F h guard).trans
  unfold blocks total
  apply sum_le_sum
  intro k hk
  rw [choices,sum_product]
  apply le_trans _ (putSlots _ _ (ownedSlot d) _)
  apply sum_le_sum
  intro m _
  rw [sum_product,subtotal,Tight.loopEq]
  apply le_trans _ (putSlots univ _ (fun v _ => mem_range.mpr (maskSlot v).isLt) _)
  apply sum_le_sum
  intro v _
  rw [compactList,sum_filter,sum_product]
  simp only [row,Tight.loopEq]
  apply sum_le_sum
  intro s _
  rw [sum_product]
  apply sum_le_sum
  intro p _
  rw [←sum_filter]
  apply sum_le_sum_of_subset
  intro y hy
  have h : y ≤ p+s := (mem_filter.mp hy).2
  exact mem_range.mpr (by omega)

theorem loadVia (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (F : Fin 4 → Fee)
    (perm : ∀ d, authorized (i.val+1) d (F d))
    (guards : ∀ d, certified (i.val+1) cap d (Z₁ d) (Z₂ d))
    (values : Fin 4 → ℕ) (x : ℚ)
    (upper : ∀ d,total (i.val+1) cap (income T B) (discarded T B) (Z₁ d) (Z₂ d) (F d) d ≤ values d)
    (bill : entryRate B * ((∑ d,values d:ℕ):ℚ) ≤ x) :
    Tight.Witness (2^500) i x :=
  completeLoad T B cap Z₁ Z₂ ok₁ ok₂ h hq hl values x
    (fun d => (totalBound T B d cap _ _ _ (perm d) (guards d)).trans (upper d)) bill

#print axioms loadVia

namespace Small
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
open EightMenu (key getSize getLastSize firstSize lastSize)
structure Menu where
  q : ℕ
  small : q ≤ 12
  left : ℕ → ℕ → ℕ
  right : ℕ → ℕ → ℕ
  maskPrices : ℕ → ℕ → ℕ

namespace Menu
variable (M : Menu)
/-- Only the two singletons with a high incoming count need extra classes. -/
def band (m k : ℕ) :=
  if m = 8 ∧ 5 ≤ k then 6 else
  if (m = 8 ∧ 2 ≤ k) ∨ (m = 4 ∧ 4 ≤ k) then 5 else firstSize m

def upF (m : Mask) (k a h : ℕ) := readUpper (M.left (band (maskSlot m).val k) a) h
def upG (v : Mask) (s e j : ℕ) := readUpper (M.right (EightMenu.key v) e) (s*(e+1)+j)
def Front (d : Fin 4) (m : Mask) : Prop :=
  ∀ k a h : ℕ, k+a ≤ M.q → h ≤ a → initialRows M.q d k m false a 0 h ≤ M.upF m k a h
def Back (l : ℕ) (v : Mask) : Prop :=
  ∀ s e j : ℕ,e ≤ M.q → s ≤ e → j ≤ e → finalRows M.q l v false e s j ≤ M.upG v s e j

theorem frontFrom {d : Fin 4} {m : Mask}
    (ok : (List.range (M.q+1)).all (fun k => earlyCheck M.q d k m false (M.left (band (maskSlot m).val k))) = true) :
    M.Front d m := by
  intro k a h hk hh
  exact earlyOk (q:=M.q) (k:=k) (v:=m) (d:=d) (P:=M.left (band (maskSlot m).val k)) (big:=false) (by have := M.small; omega : M.q≤28)
    (List.all_eq_true.mp ok k (List.mem_range.mpr (by omega))) a h hk hh

theorem backFrom {v : Mask} {l : ℕ}
    (ok : rearCheck M.q l v false (M.right (EightMenu.key v)) = true) :
    M.Back l v := by
  intro s e j he hs hj
  exact rearOk (q:=M.q) (P:=M.right (EightMenu.key v)) (v:=v) (big:=false) (by have := M.small; omega : M.q≤28) ok e s j he hs hj




def abstractMask (f g s p y : ℕ) :=
  Tight.loop (fun r => sparseCell M.q p y s r .short
    (fun a h => readUpper (M.left f a) h)
    (fun e j => readUpper (M.right g e) (s*(e+1)+j))) (M.q+1)

theorem smallSparse {p y s r : ℕ} (budget : p+s ≤ M.q)
    {b : Region} (other : b ≠ .short) (F G : ℕ → ℕ → ℕ) :
    sparseCell M.q p y s r b F G = 0 := by
  have := M.small
  simp only [sparseCell,Tight.loopEq]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro h hh
  rw [mem_range] at ha hh
  split
  · cases b with
    | short => contradiction
    | early => simp [leftWeight,Region.left,show ¬12<a by omega]
    | late => simp [rightWeight,Region.right,show ¬12<p-a+s+r by omega]
  rfl

theorem menuCap {d : Fin 4} {k l p y s : ℕ} {m w : Mask}
    (hk : k+p ≤ M.q) (hs : s ≤ k)
    (hf : M.Front d m) (hg : M.Back (lateClass w l) w) :
    menuNat M.q d ((k,l,m,w),s,p,y) ≤ M.abstractMask (band (maskSlot m).val k) (key w) s p y := by
  simp only [menuNat,abstractMask,Tight.loopEq]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · simp only [show Region.short.high = false by simp [Region.high]]
    apply sum_le_sum
    intro r _
    apply raisedCell
    · intro a ha h hh
      simp only [frontRow,show ¬13≤(M.q:ℕ) by have := M.small; omega,false_and,if_false]
      exact hf k a h (by omega) hh
    intro e he hse j hj
    simp only [backRow,show ¬13≤(M.q:ℕ) by have := M.small; omega,false_and,if_false]
    exact hg s e j (by omega) hse hj
  intro b _ hb
  apply sum_eq_zero
  intro r _
  exact M.smallSparse (p:=p) (s:=s) (y:=y) (r:=r) (by omega) hb _ _

#print axioms menuCap


def upperMask (f g s p y : ℕ) :=
  Tight.loop (fun r => Tight.loop (fun a => Tight.loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket M.q a (readUpper (M.left f a) h) * h.choose r) *
      (raiseTicket M.q e (readUpper (M.right g e) (s*(e+1)+j)) * (e-s).descFactorial r)
    else 0) (a+1)) (M.q+1)) (M.q+1)

theorem maskLe (f g s p y : ℕ) : M.abstractMask f g s p y ≤ M.upperMask f g s p y := by
  simp only [abstractMask,upperMask,sparseCell,Tight.loopEq]
  iterate 3
    apply sum_le_sum
    intro t _
  split
  · apply Nat.mul_le_mul
    · apply Nat.mul_le_mul_left
      unfold leftWeight
      split <;> simp
    apply Nat.mul_le_mul_left
    unfold rightWeight
    split <;> simp
  exact le_rfl
#print axioms maskLe

def chargeGroup (f g s p y : ℕ) :=
  readUpper (M.maskPrices f g) ((M.q+1)^2*s+(M.q+1)*p+y)

def safeGroup (f g : ℕ) :=
  (List.range (M.q+1)).all fun s =>
    (List.range ((M.q+1)-s)).all fun p =>
      (List.range (s+p+1)).all fun y =>
        decide (M.upperMask f g s p y ≤ M.chargeGroup f g s p y)

theorem quoteBound {f g s p y : ℕ} (hs : s+p ≤ M.q) (hy : y ≤ s+p)
    (h : M.safeGroup f g = true) : M.upperMask f g s p y ≤ M.chargeGroup f g s p y := by
  simp only [safeGroup,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h s (by omega) p (by omega) y (by omega)


def good : Prop :=
  (∀ d,∀ m ∈ Bands.first d,M.Front d m) ∧
  (∀ v,∀ n ≤ M.q,M.Back (lateClass v (Send.Sleep.capAt M.q n)) v)

def checked := ∀ f, 1 ≤ f → f ≤ 6 → ∀ g ≤ 5,M.safeGroup f g = true

def unit (m v k s p y : ℕ) :=
  M.chargeGroup (band m k) (lastSize v) s p y * p.factorial * 2048^(M.q-(s+p))

def tariff : Fee := fun m v k _ _ s p y => M.unit m v k s p y

theorem permit (g : M.good) (c : M.checked) (d : Fin 4) : authorized M.q d M.tariff := by
  rintro k hk m hm v ⟨s,p,y⟩ hx j hj b _ hb
  simp only [compactList,mem_filter,mem_product,mem_range] at hx
  dsimp only at hj
  have hn : m.card ≠ 0 := by
    intro hz
    have h : m = ∅ := card_eq_zero.mp hz
    subst m
    fin_cases d <;> revert hm <;> decide +kernel
  have hf : m.card ≤ 4 := by simpa using card_le_univ m
  have hv : v.card ≤ 4 := by simpa using card_le_univ v
  have hg : EightMenu.key v ≤ 5 := by unfold EightMenu.key; split <;> omega
  have hband : 1 ≤ band (maskSlot m).val k ∧ band (maskSlot m).val k ≤ 6 := by
    unfold band
    rw [getSize]
    split_ifs <;> omega
  have he := M.menuCap (y:=y) (show k+p ≤ M.q by omega)
    (show s ≤ k by omega) (g.1 d m hm) (g.2 v (j+b) (by omega))
  have he' := he.trans (M.maskLe _ _ _ _ _)
  have ec := M.quoteBound (f:=band (maskSlot m).val k) (g:=EightMenu.key v)
    (s:=s) (p:=p) (y:=y) (by omega) (by omega) (c _ hband.1 hband.2 _ hg)
  simp only [panelFee,panelMask,tariff,unit,getLastSize]
  exact Nat.mul_le_mul_right (2048^(M.q-(s+p))) (Nat.mul_le_mul_right p.factorial (he'.trans ec))

#print axioms permit

def charged (cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k s p y : ℕ) :=
  let fee := M.unit m v k s p y
  if fee = 0 then 0 else
    fee * Tight.loop (fun j => Tight.loop (fun b =>
      entireRead M.q cap W D Z₁ Z₂ m v k j b s p y) (M.q-k+1)) (k-s+1)

def rowCost (cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k : ℕ) :=
  Tight.loop (fun s => Tight.loop (fun p => Tight.loop
    (fun y => M.charged cap W D Z₁ Z₂ m v k s p y) (s+p+1)) (M.q-k+1)) (k+1)

def sumCost (cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (k m : ℕ) :=
  Tight.loop (fun v => M.rowCost cap W D Z₁ Z₂ m v k) 16

theorem rowEq (cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (m v k : ℕ) :
    row M.q cap W D Z₁ Z₂ M.tariff m v k = M.rowCost cap W D Z₁ Z₂ m v k := by
  have h := M.small
  simp only [row,rowCost,Tight.loopEq,min_eq_right (show M.q-k+1 ≤ 26 by omega)]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro y _
  have eraseZero (A B : ℕ) : (if A = 0 then 0 else A * B) = A * B := by
    by_cases he : A = 0 <;> simp [he]
  rw [charged]
  rw [eraseZero]
  simp only [Tight.loopEq,mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  exact eraseZero (M.unit m v k s p y) (entireRead M.q cap W D Z₁ Z₂ m v k j b s p y)

theorem totalEq (cap : ℕ) (W D : ℕ → ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (d : Fin 4) :
    total M.q cap W D Z₁ Z₂ M.tariff d =
      ∑ k ∈ range (M.q+1),∑ m ∈ (range 16).filter (owned d.val),M.sumCost cap W D Z₁ Z₂ k m := by
  simp only [total,subtotal,sumCost,Tight.loopEq,M.rowEq]

#print axioms totalEq
