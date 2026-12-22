"""Combine the eleven pages of a load and check the opening numerator."""
from math import comb
from connect import OPEN


def bills(n):
    suffix = "Joint" if n >= 9 else ""
    module = f"Uniform2754ChainOrderedProofNativePortable{suffix}Join{n}"
    body = OPEN + f"""
def books : ℕ → Billing.Catalog
  | 8 => N{n}Catalog8.entries
  | 9 => N{n}Catalog9.entries
  | _ => N{n}Catalog10.entries

def invoice := Billing.bills 16 {n} books

theorem valid (u : ℕ) : Invoices {n} (satSheet u {n}) invoice := by
  refine Billing.commonBills u {n} Sparse.Index.Final{n}.terminals books ?_
    (Sparse.Index.Final{n}.terminalPrices 16)
  intro b lo hi
  interval_cases b
  · exact N{n}Catalog8.valid
  · exact N{n}Catalog9.valid
  · exact N{n}Catalog10.valid

#print axioms valid
"""
    return module,body


def last(n,layout,span):
    body = f"""def lastAt (g : ℕ) :=
  ∀ j < current.count g,
    let r := current.key g j
    (N{n}Bills.invoice 10).fine r.i r.age r.w + 12 ≤ current.amount g j * unitSize {n}

instance : DecidablePred lastAt := by
  intro g
  unfold lastAt
  infer_instance

"""
    body += span("checked","lastAt",len(layout.batches))
    return body+f"""
theorem last : current.Last {n} (N{n}Bills.invoice 10) :=
  ⟨checked, by decide +kernel⟩

#print axioms last
"""


def opening(n,u,p,step):
    total = sum(comb(n,key.k)*(u-1)**(n-key.k)*v for key,v in p.fine.items()) << max(0,38*n+89-240)
    names = [step(n,u if b < 5 else 16,b) for b in range(11)]
    deps = [name+"Step" for name in names]
    body = OPEN + "open Finset\n\ndef stores : ℕ → Store\n"
    for b,name in enumerate(names[:10]):
        body += f"  | {b} => {name}.current\n"
    body += f"""  | _ => {names[-1]}.current

theorem opening : (∑ k ∈ range {n+1},
    Nat.choose {n} k * ({u}-1)^({n}-k) * (stores 0).read ⟨false,3,origin k⟩) *
    unitSize {n} ≤ {total} := by
  decide +kernel

theorem bound (verified : Fast.FixedMatrices) :
    result {u} {n} (sourceDeck 28 {u}) N{n}Bills.invoice ≤ {total} := by
  refine (certified {u} {n} (sourceDeck 28 {u}) N{n}Bills.invoice stores
    (Store.lastOK _ {names[-1]}.last) ?_ (by decide +kernel)).trans opening
  intro b hb
  interval_cases b
"""
    for name in names[:10]:
        body += f"  · exact {name}.step verified\n"
    return deps,body+"\n#print axioms bound\n"


def fees(n):
    deps = [f"N{n}W{u}Bound" for u in (16,32,64)]
    deps += ["Direct", "Uniform2754ChainLateProofDpDirectBound"]
    body = OPEN + """open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
"""
    for k,u in enumerate((16,32,64)):
        body += f"""
theorem fee{k} (verified : Fast.FixedMatrices) :
    acrossDates direct {k} {n-1} ≤ directFee {k} {n-1} (directNumerator {k} {n-1}) :=
  satDirect {k} {n-1} (sourceDeck 28 {u}) N{n}Bills.invoice
    (fun b _ => sourceOK 28 {u} b) (N{n}Bills.valid {u})
    (directNumerator {k} {n-1}) (N{n}W{u}.bound verified)
"""
    body += f"""
theorem fee (verified : Fast.FixedMatrices) (k : Fin 3) :
    acrossDates direct k {n-1} ≤ directFee k {n-1} (directNumerator k {n-1}) := by
  fin_cases k
  · exact fee0 verified
  · exact fee1 verified
  · exact fee2 verified

#print axioms fee
"""
    return deps,body


def high():
    deps = [f"N{n}Fees" for n in range(7,29)]
    body = OPEN + """open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows

theorem highLoads (verified : Fast.FixedMatrices) (k : Fin 3) (i : Fin 28)
    (hi : 7 ≤ i.val+1) :
    acrossDates direct k i ≤ directFee k i (directNumerator k i) := by
  fin_cases i
"""
    for i in range(6):
        body += f"  · exact False.elim ((by decide : ¬ 7 ≤ {i}+1) hi)\n"
    for n in range(7,29):
        body += f"  · exact N{n}Fees.fee verified k\n"
    return deps,body+"\n#print axioms highLoads\n"
