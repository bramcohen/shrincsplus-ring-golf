"""Generate the high opening schedules and entry checks."""
from pathlib import Path
import sys,json
data=json.loads((Path(sys.argv[1])/'high.json').read_text())
def lines(name):
    return ''.join(f'  | {k},{q} => {v}\n' for k,q,v in data[name])
Path('Uniform2754PairedHighBudget.lean').write_text('''import Uniform2754PairedHighSlices
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Budget
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('Budgetprice')+'''
  | _,_ => 0

def route (four : Bool) (k : Fin 3) (q : ℕ) :=
  if q > 50 then 73 else if q > 44 then 50 else if q > 34 then 44
  else if k = 2 then 34
  else if four then if q ≤ 29 then 29 else if q ≤ 31 then 31 else 34
  else if q ≤ 30 then 30 else 34

def loads (four : Bool) (k : Fin 3) :=
  if k = 2 then [34,44] else if four then [29,31,34,44] else [30,34,44]

theorem covers (four : Bool) (k : Fin 3) (q : ℕ) (h : q < edgeCut k) :
    q ≤ route four k q ∧
      (route four k q = 73 ∨ route four k q = 50 ∨ route four k q ∈ loads four k) := by
  unfold route loads
  have e : q ≤ 73 := by unfold edgeCut at h; split_ifs at h <;> omega
  split_ifs <;> constructor <;> first | omega | simp

def chargeAt (four : Bool) : RawRates := fun k q =>
    Load.unitCap k * (price k.val (route four k q) / (2:ℚ)^192)
def predicted (four : Bool) := scale * largeBill (during (chargeAt four)) * 10^6

theorem compare :
    85100242 / 10^6 ≤ predicted true ∧ predicted true ≤ 85100243 / 10^6 ∧
    108521733 / 10^6 ≤ predicted false ∧ predicted false ≤ 108521734 / 10^6 := by decide +kernel

def MediumChecks := ∀ k : Fin 3, widePrice (Event.width k) 50 ≤ price k.val 50 * (Event.width k)^50
def Local (four : Bool) := ∀ k q, q ∈ loads four k → HighRow.Upper k q (price k.val q)

theorem sufficient {four : Bool} (localRows : Local four) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ predicted four := by
  have h (k : Fin 3) (q : ℕ) (l : q < edgeCut k) :
      HighRow.Upper k (route four k q) (price k.val (route four k q)) := by
    rcases (covers four k q l).2 with a|a|a
    · rw [a,show price k.val 73 = common k.val by fin_cases k <;> decide +kernel]
      exact wideRow high k
    · rw [a]
      have hu : 1 < Event.width k := by
        have z := widthOK k
        rcases z with z|z|z <;> omega
      apply HighRow.byTape k 0
      rw [widePriceEq _ _ hu]
      exact mid k
    exact localRows k _ a
  have v : largeBill (during bothRate) ≤ largeBill (during (chargeAt four)) := by
    apply largeMonotone
    intro k q _ _
    unfold during
    split
    · rename_i u
      obtain ⟨Q,t,b⟩ := h k q u
      exact (tier k q (covers four k q u).1).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
    exact le_rfl
  rw [scaleBill]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by decide +kernel : 0 ≤ scale)) (by positivity)

theorem four (localRows : Local true) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  (sufficient localRows mid high).trans (compare.2.1.trans (by decide +kernel))

theorem three (localRows : Local false) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  (sufficient localRows mid high).trans (compare.2.2.2.trans (by decide +kernel))

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
'''+lines('BudgetstartsAt')+'''  | _,_ => []

theorem startsFit (four : Bool) (k : Fin 3) (q : ℕ) (h : q ∈ loads four k) :
    initial (Event.width k) q (startsAt k.val q) ≤ price k.val q * (Event.width k)^q := by
  have fit : (loads four k).all (fun j => decide
      (initial (Event.width k) j (startsAt k.val j) ≤ price k.val j * (Event.width k)^j)) = true := by
    cases four <;> fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp fit q h)

def Continuations (four : Bool) := ∀ k q, q ∈ loads four k →
  CommonCover k q (if q < 44 then 8 else 10) (startsAt k.val q)

theorem localRows {four : Bool} (h : Continuations four) : Local four :=
  fun k q l => byCommon (by split <;> decide) (h k q l) (startsFit four k q l)

def SliceChecks (four : Bool) := ∀ k q, q ∈ loads four k →
  ∃ B, CommonSlices (Event.width k) q (if q < 44 then 8 else 10) B ∧
    ∀ n, n ≤ q → ∀ f, f ≤ 1 →
      Tape.charge registered (Event.width k) 0 (B 1) false false f n 0 0 0 0 ≤ (startsAt k.val q).getD n 0

theorem checkedRows {four : Bool} (h : SliceChecks four) : Local four := by
  intro k q l
  obtain ⟨B,hs,he⟩ := h k q l
  exact bySlices (by split <;> decide) hs he (startsFit four k q l)

theorem mediumEquiv (h : Menu.MediumChecks) : MediumChecks := by
  intro k
  rw [show price k.val 50 = Menu.price k.val 50 by fin_cases k <;> decide +kernel]
  exact h k

#print axioms checkedRows
#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Budget
''')
Path('Uniform2754PairedHighMenu.lean').write_text('''import Uniform2754PairedHighCommon
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('Menuprice')+'''
  | _,_ => 0

def route (four : Bool) (k : Fin 3) (q : ℕ) :=
  if q > 50 then 73 else if q > 44 then 50 else if q > 34 then 44
  else if k = 2 then 34
  else if four then if q ≤ 29 then 29 else if q ≤ 31 then 31 else 34
  else if q ≤ 30 then 30 else 34

def loads (four : Bool) (k : Fin 3) :=
  if k = 2 then [34,44] else if four then [29,31,34,44] else [30,34,44]

theorem covers (four : Bool) (k : Fin 3) (q : ℕ) (h : q < edgeCut k) :
    q ≤ route four k q ∧
      (route four k q = 73 ∨ route four k q = 50 ∨ route four k q ∈ loads four k) := by
  unfold route loads
  have e : q ≤ 73 := by unfold edgeCut at h; split_ifs at h <;> omega
  split_ifs <;> constructor <;> first | omega | simp

def chargeAt (four : Bool) : RawRates := fun k q =>
    Load.unitCap k * (price k.val (route four k q) / (2:ℚ)^192)
def predicted (four : Bool) := scale * largeBill (during (chargeAt four)) * 10^6

theorem compare :
    83932265 / 10^6 ≤ predicted true ∧ predicted true ≤ 83932266 / 10^6 ∧
    106396020 / 10^6 ≤ predicted false ∧ predicted false ≤ 106396021 / 10^6 := by decide +kernel

def MediumChecks := ∀ k : Fin 3, widePrice (Event.width k) 50 ≤ price k.val 50 * (Event.width k)^50
def Local (four : Bool) := ∀ k q, q ∈ loads four k → HighRow.Upper k q (price k.val q)

theorem sufficient {four : Bool} (localRows : Local four) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ predicted four := by
  have h (k : Fin 3) (q : ℕ) (l : q < edgeCut k) :
      HighRow.Upper k (route four k q) (price k.val (route four k q)) := by
    rcases (covers four k q l).2 with a|a|a
    · rw [a,show price k.val 73 = common k.val by fin_cases k <;> decide +kernel]
      exact wideRow high k
    · rw [a]
      have hu : 1 < Event.width k := by
        have z := widthOK k
        rcases z with z|z|z <;> omega
      apply HighRow.byTape k 0
      rw [widePriceEq _ _ hu]
      exact mid k
    exact localRows k _ a
  have v : largeBill (during bothRate) ≤ largeBill (during (chargeAt four)) := by
    apply largeMonotone
    intro k q _ _
    unfold during
    split
    · rename_i u
      obtain ⟨Q,t,b⟩ := h k q u
      exact (tier k q (covers four k q u).1).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
    exact le_rfl
  rw [scaleBill]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by decide +kernel : 0 ≤ scale)) (by positivity)

theorem four (localRows : Local true) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 84 :=
  (sufficient localRows mid high).trans (compare.2.1.trans (by decide +kernel))

theorem three (localRows : Local false) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 107 :=
  (sufficient localRows mid high).trans (compare.2.2.2.trans (by decide +kernel))

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
'''+lines('MenustartsAt')+'''  | _,_ => []

theorem startsFit (four : Bool) (k : Fin 3) (q : ℕ) (h : q ∈ loads four k) :
    initial (Event.width k) q (startsAt k.val q) ≤ price k.val q * (Event.width k)^q := by
  have fit : (loads four k).all (fun j => decide
      (initial (Event.width k) j (startsAt k.val j) ≤ price k.val j * (Event.width k)^j)) = true := by
    cases four <;> fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp fit q h)

def Continuations (four : Bool) := ∀ k q, q ∈ loads four k →
  CommonCover k q (if q ≤ 32 then 9 else 10) (startsAt k.val q)

theorem localRows {four : Bool} (h : Continuations four) : Local four :=
  fun k q l => byCommon (by split <;> decide) (h k q l) (startsFit four k q l)

#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
''')
Path('Uniform2754PairedHighCaps.lean').write_text('''import Uniform2754PairedHighSlices
import Uniform2754PairedHighMediumComplete
import Uniform2754PairedHighComplete
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
'''+lines('Capsprice')+'''
  | _,_ => 0

def route (four : Bool) (k : Fin 3) (q : ℕ) :=
  if q > 50 then 73 else if q > 44 then 50 else if q > 34 then 44
  else if k = 2 then 34
  else if four then if q ≤ 29 then 29 else if q ≤ 31 then 31 else 34
  else if q ≤ 30 then 30 else 34

def loads (four : Bool) (k : Fin 3) :=
  if k = 2 then [34,44] else if four then [29,31,34,44] else [30,34,44]

theorem covers (four : Bool) (k : Fin 3) (q : ℕ) (h : q < edgeCut k) :
    q ≤ route four k q ∧
      (route four k q = 73 ∨ route four k q = 50 ∨ route four k q ∈ loads four k) := by
  unfold route loads
  have e : q ≤ 73 := by unfold edgeCut at h; split_ifs at h <;> omega
  split_ifs <;> constructor <;> first | omega | simp

def chargeAt (four : Bool) : RawRates := fun k q =>
    Load.unitCap k * (price k.val (route four k q) / (2:ℚ)^192)
def predicted (four : Bool) := scale * largeBill (during (chargeAt four)) * 10^6

theorem compare :
    85162260 / 10^6 ≤ predicted true ∧ predicted true ≤ 85162261 / 10^6 ∧
    108586244 / 10^6 ≤ predicted false ∧ predicted false ≤ 108586245 / 10^6 := by decide +kernel

def MediumChecks := ∀ k : Fin 3, widePrice (Event.width k) 50 ≤ price k.val 50 * (Event.width k)^50
def Local (four : Bool) := ∀ k q, q ∈ loads four k → HighRow.Upper k q (price k.val q)

theorem sufficient {four : Bool} (localRows : Local four) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ predicted four := by
  have h (k : Fin 3) (q : ℕ) (l : q < edgeCut k) :
      HighRow.Upper k (route four k q) (price k.val (route four k q)) := by
    rcases (covers four k q l).2 with a|a|a
    · rw [a,show price k.val 73 = common k.val by fin_cases k <;> decide +kernel]
      exact wideRow high k
    · rw [a]
      have hu : 1 < Event.width k := by
        have z := widthOK k
        rcases z with z|z|z <;> omega
      apply HighRow.byTape k 0
      rw [widePriceEq _ _ hu]
      exact mid k
    exact localRows k _ a
  have v : largeBill (during bothRate) ≤ largeBill (during (chargeAt four)) := by
    apply largeMonotone
    intro k q _ _
    unfold during
    split
    · rename_i u
      obtain ⟨Q,t,b⟩ := h k q u
      exact (tier k q (covers four k q u).1).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
    exact le_rfl
  rw [scaleBill]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by decide +kernel : 0 ≤ scale)) (by positivity)

theorem four (localRows : Local true) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  (sufficient localRows mid high).trans (compare.2.1.trans (by decide +kernel))

theorem three (localRows : Local false) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  (sufficient localRows mid high).trans (compare.2.2.2.trans (by decide +kernel))

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
'''+lines('CapsstartsAt')+'''  | _,_ => []

theorem startsFit (four : Bool) (k : Fin 3) (q : ℕ) (h : q ∈ loads four k) :
    initial (Event.width k) q (startsAt k.val q) ≤ price k.val q * (Event.width k)^q := by
  have fit : (loads four k).all (fun j => decide
      (initial (Event.width k) j (startsAt k.val j) ≤ price k.val j * (Event.width k)^j)) = true := by
    cases four <;> fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp fit q h)

def Continuations (four : Bool) := ∀ k q, q ∈ loads four k →
  CommonCover k q (if q < 44 then 8 else 10) (startsAt k.val q)

theorem localRows {four : Bool} (h : Continuations four) : Local four :=
  fun k q l => byCommon (by split <;> decide) (h k q l) (startsFit four k q l)

def SliceChecks (four : Bool) := ∀ k q, q ∈ loads four k →
  ∃ B, CommonSlices (Event.width k) q (if q < 44 then 8 else 10) B ∧
    ∀ n, n ≤ q → ∀ f, f ≤ 1 →
      Tape.charge registered (Event.width k) 0 (B 1) false false f n 0 0 0 0 ≤ (startsAt k.val q).getD n 0

theorem checkedRows {four : Bool} (h : SliceChecks four) : Local four := by
  intro k q l
  obtain ⟨B,hs,he⟩ := h k q l
  exact bySlices (by split <;> decide) hs he (startsFit four k q l)

theorem mediumEquiv (h : Menu.MediumChecks) : MediumChecks := by
  intro k
  rw [show price k.val 50 = Menu.price k.val 50 by fin_cases k <;> decide +kernel]
  exact h k

theorem within109 (h : SliceChecks false) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  three (checkedRows h) (mediumEquiv Menu.mediumDone) wideDone

theorem within86 (h : SliceChecks true) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  four (checkedRows h) (mediumEquiv Menu.mediumDone) wideDone

#print axioms within109
#print axioms within86
#print axioms checkedRows
#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
''')
Path('Uniform2754PairedHighStarts.lean').write_text('''import Uniform2754PairedHighFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
open Contacts Batch Paired
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
'''+lines('StartsstartsAt')+'''  | _,_ => []

theorem startsFit (k : Fin 3) (q : ℕ) (h : q ∈ JoinedPrices.endpoints k) :
    initial (Event.width k) q (startsAt k.val q) ≤ replay k.val q * (Event.width k)^q := by
  fin_cases k <;> norm_num [JoinedPrices.endpoints] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases h with rfl|rfl|rfl <;> decide +kernel

def Continuations := ∀ k q, q ∈ JoinedPrices.endpoints k → Covers k q (startsAt k.val q)

theorem certified (h : Continuations) : HighRow.Certified replay :=
  fun k q l => viaFirst (h k q l) (startsFit k q l)

theorem chargeFromContinuations (h : Continuations) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 83014594/10^6 :=
  direct (certified h)

#print axioms startsFit
#print axioms chargeFromContinuations
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh
''')
prefix="Uniform2754PairedHigh"
opts="set_option maxHeartbeats 460000000\nset_option maxRecDepth 96000\nset_option exponentiation.threshold 1100000\n"
def names(q,b,u):return f"Q{q}B{b}U{u}"
def build_entry(q,widths):
    starts={(16<<i,n):xs for i,n,xs in data["CapsstartsAt"]}
    s=''.join(f'import {prefix}{names(q,1,u)}Data\n'for u in widths)
    namespace=f'Alias29.PairLite.Tape.P2Kernel.Tile.Q{q}Entry'
    s+=f'namespace {namespace}\n'+opts
    for u in widths:
        xs=starts[u,q]
        s+=f'''def starts{u} : List Nat := {xs}
def entry{u} := (List.range {q+1}).all fun n => (List.range 2).all fun f =>
  decide (sharing registered {u} 0 (memo {names(q,1,u)}.output) false false f n 0 0 0 0 ≤ starts{u}.getD n 0)
theorem ok{u} : entry{u} = true := by decide +kernel
#print axioms ok{u}
'''
    s+=f'end {namespace}\n'
    Path(f'{prefix}Q{q}Entry.lean').write_text(s)
for q in (30,34,44):build_entry(q,[16,32,64] if q>=34 else [16,32])
