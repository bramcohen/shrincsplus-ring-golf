import Uniform2754ChainDetailed
import Uniform2754ChainDetailedRoot
import Uniform2754ChainCompactPages
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
section
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts

abbrev Prices := ℕ → ℕ → ℕ → ℕ

def scan (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scan f n + f n

theorem scanEq (f : ℕ → ℕ) (n : ℕ) : scan f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

def binom (q k : ℕ) := q.factorial / (k.factorial * (q-k).factorial)
def subtotal (v : Prices) (u q : ℕ) :=
  scan (fun k => binom q k * ((u-1)^(q-k)*v u q k)) (q+1)

theorem decoded (v : Prices) (u q : ℕ) :
    (subtotal v u q:ℚ) / ((u:ℚ)^q * ChainGuard.U) =
    expectation q u (fun k => (v u q k:ℚ)/ChainGuard.U) := by
  rw [subtotal,scanEq,Nat.cast_sum,expectation,mul_comm ((u:ℚ)^q),←div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [binom,← Nat.choose_eq_factorial_div_factorial h,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,mul_div_assoc,mul_div_assoc]

def chunk (v : Prices) (k : Fin 3) (i : ℕ) :=
  Load.pooled k.val (i+1) * (subtotal v (Event.width k) (i+1) * (Event.width k)^(28-(i+1)))
def raw (v : Prices) (k : Fin 3) := scan (chunk v k) 28

def weight (k : Fin 3) :=
  (Short2755.npos k:ℚ) * Load.unitCap k /
    (2^200 * ((Event.width k:ℚ)^28 * ChainGuard.U))

theorem rowEq (v : Prices) (k : Fin 3) (i : Fin 28) :
    Load.commonPrice k i * (Load.unitCap k * expectation (i.val+1) (Event.width k)
       (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U)) =
      weight k * (chunk v k i.val:ℚ) := by
  have h : (0:ℚ) < Event.width k := by fin_cases k <;> decide +kernel
  have hU : 0 < (ChainGuard.U:ℚ) := by unfold ChainGuard.U; positivity
  have e : (Event.width k:ℚ)^28 =
      (Event.width k:ℚ)^(i.val+1) * (Event.width k:ℚ)^(28-(i.val+1)) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [← decoded,Load.commonPrice,Load.common,weight,chunk,e,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  field_simp <;> ring

def amount (v : Prices) := Ledger2754.charge (∑ k : Fin 3, weight k * raw v k)

theorem totalEq (v : Prices) :
    Ledger2754.charge (tableCost (fun k i => Load.unitCap k * expectation (i.val+1) (Event.width k)
       (fun r => (v (Event.width k) (i.val+1) r:ℚ)/ChainGuard.U))) = amount v := by
  unfold amount tableCost
  apply congrArg Ledger2754.charge
  apply sum_congr rfl
  intro k _
  simp_rw [rowEq]
  rw [←mul_sum,raw,scanEq,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
#print axioms totalEq
end

section
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts
variable {u : ℕ} {D : Sparse} {p : Page}

theorem nonneg (a : Rows H u D p) (b : ℕ) (hb : b ≤ 11) (s : H → Kind)
    (hs : support D b s) (i : ℕ) : 0 ≤ table p b s i := by
  unfold table ChainGuard.withGuard
  split
  · exact ChainGuard.positive s i
  exact a.nz b (by omega) s hs i

theorem covered (a : Rows H u D p) (b : ℕ) (hb : b < 11) (s : H → Kind)
    (v : valid b s) (hs : support D b s) (i : ℕ) (hi : i ≤ 65) :
    ∃ R, Group.Cover u b s (book u D p (b+1)) i R ∧ Group.total u b s R ≤ table p b s i := by
  rw [table,ChainGuard.withGuard,if_neg hb.ne]
  exact a.check b hb s v hs i hi

theorem memo (hu : Width u) (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28)
    (a : Rows H u D p) (root : ∀ K : Finset H, support D 0 (fun j => kind 0 (Paired.rootGroup K j))) :
    Memo (H:=H) u (support D) (table p) (fallback u) :=
  ⟨Small.Packed.Series.fallback hu hn cap,root,nonneg a,fun b _ => symm u D p b,covered a,
    ChainGuard.lastGuard (support D) (fun b s => p b (state s))⟩

-- When k>8 at the root we keep the scalar result. No Memo.root assumption is needed.
theorem receipt (hu : Width u) (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28)
    (a : Rows H u D p) : Receipt (H:=H) u (book u D p) := by
  have scalar : Receipt (H:=H) u (fallback u) := Small.Packed.Series.fallback hu hn cap
  refine ⟨fun b hb => blendPos (nonneg a b hb) (scalar.nz b hb),?_,?_⟩
  · intro b hb s hs t i hi
    have e := (profileMono (u:=u) (b:=b) (blendLe (support D) (table p) (fallback u) (b+1)) s t i).trans
      (scalar.step b hb s hs t i hi)
    rw [book,blend]
    split
    · rename_i h
      obtain ⟨R,c,r⟩ := covered a b hb s hs h i hi
      refine le_min ((Group.toRows (symm u D p _) ?_ c t).trans r) e
      exact blendPos (nonneg a _ hb) (scalar.nz _ hb)
    exact e
  intro g i hi
  rw [book,blend]
  split
  · rename_i h
    exact le_min (ChainGuard.lastGuard (support D) (fun b s => p b (state s)) g h i hi) (scalar.last g i hi)
  exact scalar.last g i hi

#print axioms receipt
end

variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts

abbrev Archive := ℕ → ℕ → ChainCompact.Page.Store

def plan (a : Archive) : ChainBins.Plan :=
  fun k i => book (Event.width k)
    (ChainCompact.Page.support (a (i.val+1) (Event.width k)) (i.val+1))
    (ChainCompact.Page.price (a (i.val+1) (Event.width k)) (i.val+1))

def Checks (a : Archive) := ∀ (k : Fin 3) (i : Fin 28), ∀ b < 11,
    ∀ s : Fin (i.val+1) → Kind, valid b s →
    ChainCompact.Page.support (a (i.val+1) (Event.width k)) (i.val+1) b (state s) →
    ∀ j, j ≤ 65 → ∃ R, Group.Cover (Event.width k) b s (plan a k i (b+1)) j R ∧
      Group.total (Event.width k) b s R ≤
        ChainCompact.Page.price (a (i.val+1) (Event.width k)) (i.val+1) b (state s) j

theorem authorized {a : Archive} (ok : Checks a) (k : Fin 3) (i : Fin 28) :
    Receipt (Event.width k) (plan a k i) :=
  receipt (widthOK k) (by simp) (by simp)
    ⟨fun _ _ _ _ _ => ChainCompact.Page.nonneg ..,ok k i⟩

def initialInt (a : Archive) (u q j k : ℕ) :=
  let s := start k
  let v := Small.Packed.Series.bank q u 0 k
  if ChainCompact.Page.support (a q u) q 0 s then
    min (ChainCompact.Page.lane (a q u) q 0 s false j) v
  else v

theorem initialEq (a : Archive) (u q j k : ℕ) :
    price q u (ChainCompact.Page.support (a q u) q) (ChainCompact.Page.price (a q u) q) j k =
      (initialInt a u q j k:ℚ)/ChainGuard.U := by
  unfold price initialInt
  dsimp only
  split
  · rename_i h
    rw [Nat.cast_min, ← min_div_div_right (show (0:ℚ) ≤ ChainGuard.U by positivity)]
    try rfl
  rename_i h
  rfl

def Match (a : Archive) (v : Prices) (j : ℕ) :=
  ∀ (k : Fin 3) (i : Fin 28), ∀ r ≤ i.val+1,
    initialInt a (Event.width k) (i.val+1) j r = v (Event.width k) (i.val+1) r

theorem sumEq {a : Archive} {v : Prices} {j : ℕ} (e : Match a v j) :
    paid (plan a) j = amount v := by
  rw [← totalEq,paid]
  apply congrArg Ledger2754.charge
  apply congrArg tableCost
  funext k i
  dsimp only [ledger,plan]
  rw [exactRate,Fintype.card_fin]
  apply congrArg (Load.unitCap k * ·)
  unfold expectation
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [initialEq,e k i r (Nat.lt_succ_iff.mp (mem_range.mp hr))]

theorem assembled {a : Archive} {v : Prices} {lo hi direct : ℚ} (ok : Checks a)
    (e : Match a v 16) (bill : amount v ≤ direct)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : 151/138*(lo+hi)+direct ≤ 1945384271/10^5) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  pooled (authorized ok) ((sumEq e).le.trans bill) h low high pool
#print axioms assembled
end
end Uniform2754.ChainDetailed
