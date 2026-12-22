import Uniform2753PacketFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
namespace PolynomialPrice
/-- Store the numerator at degree d in units of 2048⁻ᵈ. -/
def nstep (a : ℕ) (v : ℕ → ℕ) (r : ℕ) := v r + r * a * v (r-1)
instance : LeftCommutative nstep where
  left_comm a b v := by
    funext r
    unfold nstep
    ring
def numerators (s : Multiset ℕ) :=
  s.foldr nstep (fun d => if d = 0 then 1 else 0)

theorem priceEq (s : Multiset ℕ) (d : ℕ) :
    coefficients (s.map fun (i : ℕ) => (i:ℚ)/2048) d = (numerators s d : ℚ) / 2048^d := by
  induction s using Multiset.induction_on generalizing d with
  | empty =>
    cases d <;> simp [coefficients,numerators]
  | @cons a s ih =>
    rw [Multiset.map_cons,coefficients,Multiset.foldr_cons,numerators,Multiset.foldr_cons]
    change step ((a:ℚ)/2048) (coefficients (s.map fun (i : ℕ) => (i:ℚ)/2048)) d =
      (nstep a (numerators s) d : ℚ) / 2048^d
    cases d with
    | zero => simp [step,nstep,ih]
    | succ d =>
      simp only [step,nstep,Nat.succ_sub_one,ih,pow_succ]
      push_cast
      ring

def tick (v D N d : ℕ) := (2*v*D*N + (2048^d-1)) / 2048^d

theorem tickUpper {v D : ℕ} (hv : 0 < v) (hd : 0 < D) (s : Multiset ℕ) (d : ℕ) :
    2 * coefficients (s.map fun (i : ℕ) => (i:ℚ)/2048) d ≤
      (tick v D (numerators s d) d : ℚ) / D / v := by
  rw [priceEq,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have h : 2*v*D*numerators s d ≤ tick v D (numerators s d) d * 2048^d := by
    let x := 2*v*D*numerators s d + (2048^d-1)
    have eq : x % 2048^d + 2048^d * (x / 2048^d) = x := Nat.mod_add_div _ _
    have lo := Nat.mod_lt x (by positivity : 0 < 2048^d)
    unfold tick
    rw [Nat.mul_comm _ (2048^d)]
    unfold x at *
    omega
  have hc : 2*(v:ℚ)*D*numerators s d ≤ (tick v D (numerators s d) d : ℚ) * 2048^d := by
    exact_mod_cast h
  field_simp
  convert hc using 1 <;> ring
#print axioms tickUpper
end PolynomialPrice
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
namespace PolynomialPrice
def tier (a b c i : ℕ) : ℕ :=
  if i < a then 8 else if i < b then 4 else if i < c then 2 else 1
def rates (n a b c : ℕ) := (List.range n).map (tier a b c)

theorem tierMono {a b c x y z : ℕ} (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) (i : ℕ) :
    tier a b c i ≤ tier x y z i := by
  unfold tier
  split_ifs <;> omega

theorem numMono (l : List ℕ) {p q : ℕ → ℕ} (up : ∀ i, p i ≤ q i) (d : ℕ) :
    numerators (l.map p : Multiset ℕ) d ≤ numerators (l.map q : Multiset ℕ) d := by
  induction l generalizing d with
  | nil => exact le_rfl
  | cons i l ih =>
    change numerators (p i ::ₘ (l.map p : Multiset ℕ)) d ≤
      numerators (q i ::ₘ (l.map q : Multiset ℕ)) d
    simp only [numerators,Multiset.foldr_cons,nstep]
    exact Nat.add_le_add (ih d) (Nat.mul_le_mul (Nat.mul_le_mul_left _ (up i)) (ih _))

theorem monoTick (n v D d : ℕ) {a b c x y z : ℕ} (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    tick v D (numerators (rates n a b c : Multiset ℕ) d) d ≤
    tick v D (numerators (rates n x y z : Multiset ℕ) d) d := by
  exact Nat.div_le_div_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (numMono (List.range n) (tierMono ha hb hc) d)) (le_refl _))
#print axioms monoTick
end PolynomialPrice
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
namespace PolynomialPrice
/-- Compute all degrees together, retaining just the preceding row. -/
def row (n : ℕ) (p : ℕ → ℕ) := (List.range (n+1)).map p
def readRow (v : List ℕ) (r : ℕ) := v[r]?.getD 0
theorem readEq {r n : ℕ} (hr : r ≤ n) (p : ℕ → ℕ) :
    readRow (row n p) r = p r := by
  have lt : r < n+1 := by omega
  simp [readRow,row,lt]

def rows (n : ℕ) (s : List ℕ) :=
  s.foldr (fun a prev => row n (nstep a (readRow prev))) (row n fun d => if d = 0 then 1 else 0)

theorem rowsEq {d n : ℕ} (hd : d ≤ n) (s : List ℕ) :
    readRow (rows n s) d = numerators (s : Multiset ℕ) d := by
  induction s generalizing d with
  | nil =>
    simpa [rows,numerators] using readEq hd (fun d => if d = 0 then 1 else 0)
  | cons a s ih =>
    change readRow (row n (nstep a (readRow (rows n s)))) d =
      numerators (a ::ₘ (s : Multiset ℕ)) d
    rw [readEq hd,numerators,Multiset.foldr_cons]
    change nstep a (readRow (rows n s)) d = nstep a (numerators (s : Multiset ℕ)) d
    rw [nstep,nstep,ih hd,ih (show d-1 ≤ n by omega)]

def quoteTicks (n D : ℕ) (v : ℕ → ℕ) (s : List ℕ) :=
  let x := rows n s
  row n (fun d => tick (v d) D (readRow x d) d)

theorem quoteTicksUpper {d n D : ℕ} (v : ℕ → ℕ) (hd : d ≤ n)
    (hv : 0 < v d) (hD : 0 < D) (s : List ℕ) :
    2 * coefficients ((s : Multiset ℕ).map fun (i : ℕ) => (i:ℚ)/2048) d ≤
      (readRow (quoteTicks n D v s) d : ℚ) / D / v d := by
  unfold quoteTicks
  dsimp only
  rw [readEq hd,rowsEq hd]
  exact tickUpper hv hD _ _
#print axioms quoteTicksUpper
end PolynomialPrice
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
namespace PolynomialPrice
theorem profileQuote (p : Profile) (k : Fin 3) {j : ℕ} (lo : 32 ≤ j) (hi : j < 40)
    (n d : ℕ) :
    p.quote k n j d =
      coefficients ((rates n p.high (p.high+p.mid) p.recent : Multiset ℕ).map
        fun i : ℕ => (i:ℚ)/2048) d := by
  have hs : degreeScale k.val (j+1) = 1 :=
    scaleLate k ⟨j+1, by omega⟩ (by show 19 ≤ j+1; omega)
  rw [Profile.quote,hs,one_pow,mul_one,← p.evaluate,compiled]
  have eq : (fun i => p.rate i/2048) =
      (fun i : ℕ => (i:ℚ)/2048) ∘ tier p.high (p.high+p.mid) p.recent := by
    funext i
    simp only [Function.comp_apply,Profile.rate,tier]
    split_ifs <;> norm_num
  rw [eq,← Multiset.map_map]
  rfl
#print axioms profileQuote
end PolynomialPrice
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
