import Alias29SearchRates
import Alias29Cost0
import Alias29Cost1
import Alias29Cost2
import Alias29Cost3
import Alias29Cost4
import Alias29Cost5
import Alias29Cost6
import Alias29Cost7

namespace Alias29.SearchCost
open Alt131
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

inductive Shape where
  | tip (r : ℕ)
  | node (b n : ℕ) (left right : Shape)
  deriving DecidableEq

def Shape.cap : Shape → ℕ
  | .tip r => r
  | .node _ n _ _ => n

/-- Seven profile trees. The eighth run repeats profile 3 at the keygen rate. -/
def shape (i : ℕ) : ℕ → ℕ → ℕ → Shape
  | 0,_,_ => .tip (Cycles.nonce i)
  | m+1,d,j =>
    if m=0 ∧ Cycles.deep i ≤ 2*j then .tip (Cycles.nonce i) else
    let b := if m=1 ∧ Cycles.deep i ≤ 4*j then 0 else Cycles.mb i d
    .node b (Cycles.cap i (d-1)) (shape i m (d+1) (2*j)) (shape i m (d+1) (2*j+1))

inductive Bound (z : ℕ) : Shape → List ℕ → Prop where
  | tip (n : ℕ) : Bound z (.tip n) (List.replicate (n+1) S)
  | node {l r : Shape} {a b v : List ℕ} {k n c : ℕ} :
    Bound z l a → Bound z r b → l.cap = c → r.cap = c →
    lev z k c a b v = true ∧ n < (full 200 v).length →
    Bound z (.node k n l r) (full 200 v)

def layer (i : ℕ) := if i < 3 then i+1 else 0
def nodes (i : ℕ) := 2*Cycles.tips i-2
def index (i : ℕ) := if i=7 then 3 else i
def amount (i : ℕ) := if i=7 then 12511 else Signing.fee i
def budget (i : ℕ) := if i=7 then 395263 else BUDGET_SIGN
def high (i : ℕ) := if i=7 then 18447261662779191468 else 18446798701602677395
def count (i : ℕ) := nodes (index i)+amount i-(if index i=3 then 0 else 1)
def sr (i : ℕ) := if index i=3 then 10^10 else SrN (layer i)
def delta (i : ℕ) := if index i=3 then 1 else M
def total (i : ℕ) := if index i=3 then 101364 else charge i

def rootOK (i k c R : ℕ) (a b : List ℕ) : Prop :=
  if index i=3 then rt (high i) k c a b R = true
  else ∃ J : Jn, J.b=k ∧ J.C=c ∧ J.R=R ∧ J.B=KH*NS (layer i) ∧
    rtU (high i-24) (high i) J a b = true

def Tables (i R : ℕ) : Prop :=
  ∃ (l r : Shape) (k c : ℕ) (a b : List ℕ),
    shape (index i) (Cycles.h (index i)) 0 0 = .node k c l r ∧
    l.cap = c ∧ r.cap = c ∧ Bound (high i) l a ∧ Bound (high i) r b ∧
    rootOK i k c R a b

def Paid (i R : ℕ) : Prop :=
  Tables i R ∧ (R : ℝ)/S + (delta i : ℝ)/S ≤
    (sr i : ℝ)/10^10 * Signing.rate (budget i) ^ count i

namespace T0
def t0 : Shape := .tip 10
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 10
def t1 : Shape := .node 0 92 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=10) rfl rfl lev1
def t2 : Shape := .node 5 112 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=92) rfl rfl lev2
def t3 : Shape := .node 5 201 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=112) rfl rfl lev3
def t4 : Shape := .node 6 404 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=201) rfl rfl lev4
def t5 : Shape := .node 7 966 t4 t4
theorem b5 : Bound 18446798701602677395 t5 (full 200 v5) :=
  .node b4 b4 (c:=404) rfl rfl lev5
def t6 : Shape := .node 9 1473 t5 t5
theorem b6 : Bound 18446798701602677395 t6 (full 200 v6) :=
  .node b5 b5 (c:=966) rfl rfl lev6
def t7 : Shape := .node 8 7668 t6 t6
theorem b7 : Bound 18446798701602677395 t7 (full 200 v7) :=
  .node b6 b6 (c:=1473) rfl rfl lev7
theorem certified : Paid 0 24453560281833538841 := by
  constructor
  · refine ⟨t7,t7,6,7668,full 200 v7,full 200 v7,by decide +kernel,
      rfl,rfl,b7,b7,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T0

namespace T1
def t0 : Shape := .tip 9
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 9
def t1 : Shape := .node 0 63 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=9) rfl rfl lev1
def t2 : Shape := .node 4 72 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=63) rfl rfl lev2
def t3 : Shape := .node 4 116 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=72) rfl rfl lev3
def t4 : Shape := .node 5 206 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=116) rfl rfl lev4
def t5 : Shape := .node 6 413 t4 t4
theorem b5 : Bound 18446798701602677395 t5 (full 200 v5) :=
  .node b4 b4 (c:=206) rfl rfl lev5
def t6 : Shape := .node 7 990 t5 t5
theorem b6 : Bound 18446798701602677395 t6 (full 200 v6) :=
  .node b5 b5 (c:=413) rfl rfl lev6
def t7 : Shape := .node 9 1534 t6 t6
theorem b7 : Bound 18446798701602677395 t7 (full 200 v7) :=
  .node b6 b6 (c:=990) rfl rfl lev7
def t8 : Shape := .node 8 8298 t7 t7
theorem b8 : Bound 18446798701602677395 t8 (full 200 v8) :=
  .node b7 b7 (c:=1534) rfl rfl lev8
def t9 : Shape := .node 0 72 t0 t0
theorem b9 : Bound 18446798701602677395 t9 (full 200 v9) :=
  .node b0 b0 (c:=9) rfl rfl lev9
def t10 : Shape := .node 4 116 t9 t9
theorem b10 : Bound 18446798701602677395 t10 (full 200 v10) :=
  .node b9 b9 (c:=72) rfl rfl lev10
def t11 : Shape := .node 5 206 t10 t10
theorem b11 : Bound 18446798701602677395 t11 (full 200 v11) :=
  .node b10 b10 (c:=116) rfl rfl lev11
def t12 : Shape := .node 6 413 t11 t11
theorem b12 : Bound 18446798701602677395 t12 (full 200 v12) :=
  .node b11 b11 (c:=206) rfl rfl lev12
def t13 : Shape := .node 7 990 t5 t12
theorem b13 : Bound 18446798701602677395 t13 (full 200 v13) :=
  .node b5 b12 (c:=413) rfl rfl lev13
def t14 : Shape := .node 9 1534 t6 t13
theorem b14 : Bound 18446798701602677395 t14 (full 200 v14) :=
  .node b6 b13 (c:=990) rfl rfl lev14
def t15 : Shape := .node 8 8298 t7 t14
theorem b15 : Bound 18446798701602677395 t15 (full 200 v15) :=
  .node b7 b14 (c:=1534) rfl rfl lev15
theorem certified : Paid 1 24599208206534403669 := by
  constructor
  · refine ⟨t8,t15,6,8298,full 200 v8,full 200 v15,by decide +kernel,
      rfl,rfl,b8,b15,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T1

namespace T2
def t0 : Shape := .tip 10
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 10
def t1 : Shape := .node 0 99 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=10) rfl rfl lev1
def t2 : Shape := .node 5 120 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=99) rfl rfl lev2
def t3 : Shape := .node 5 216 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=120) rfl rfl lev3
def t4 : Shape := .node 6 450 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=216) rfl rfl lev4
def t5 : Shape := .node 7 1193 t4 t4
theorem b5 : Bound 18446798701602677395 t5 (full 200 v5) :=
  .node b4 b4 (c:=450) rfl rfl lev5
def t6 : Shape := .node 9 2294 t5 t5
theorem b6 : Bound 18446798701602677395 t6 (full 200 v6) :=
  .node b5 b5 (c:=1193) rfl rfl lev6
def t7 : Shape := .node 9 9318 t6 t6
theorem b7 : Bound 18446798701602677395 t7 (full 200 v7) :=
  .node b6 b6 (c:=2294) rfl rfl lev7
theorem certified : Paid 2 24653158814199871457 := by
  constructor
  · refine ⟨t7,t7,6,9318,full 200 v7,full 200 v7,by decide +kernel,
      rfl,rfl,b7,b7,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T2

namespace T3
def t0 : Shape := .tip 12
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 12
def t1 : Shape := .node 0 112 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=12) rfl rfl lev1
def t2 : Shape := .node 4 115 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=112) rfl rfl lev2
def t3 : Shape := .node 4 134 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=115) rfl rfl lev3
def t4 : Shape := .node 4 274 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=134) rfl rfl lev4
def t5 : Shape := .node 6 543 t4 t4
theorem b5 : Bound 18446798701602677395 t5 (full 200 v5) :=
  .node b4 b4 (c:=274) rfl rfl lev5
def t6 : Shape := .node 7 1492 t5 t5
theorem b6 : Bound 18446798701602677395 t6 (full 200 v6) :=
  .node b5 b5 (c:=543) rfl rfl lev6
def t7 : Shape := .node 8 7183 t6 t6
theorem b7 : Bound 18446798701602677395 t7 (full 200 v7) :=
  .node b6 b6 (c:=1492) rfl rfl lev7
def t8 : Shape := .node 0 115 t0 t0
theorem b8 : Bound 18446798701602677395 t8 (full 200 v8) :=
  .node b0 b0 (c:=12) rfl rfl lev8
def t9 : Shape := .node 4 134 t2 t8
theorem b9 : Bound 18446798701602677395 t9 (full 200 v9) :=
  .node b2 b8 (c:=115) rfl rfl lev9
def t10 : Shape := .node 4 274 t3 t9
theorem b10 : Bound 18446798701602677395 t10 (full 200 v10) :=
  .node b3 b9 (c:=134) rfl rfl lev10
def t11 : Shape := .node 6 543 t4 t10
theorem b11 : Bound 18446798701602677395 t11 (full 200 v11) :=
  .node b4 b10 (c:=274) rfl rfl lev11
def t12 : Shape := .node 4 134 t8 t8
theorem b12 : Bound 18446798701602677395 t12 (full 200 v12) :=
  .node b8 b8 (c:=115) rfl rfl lev12
def t13 : Shape := .node 4 274 t12 t12
theorem b13 : Bound 18446798701602677395 t13 (full 200 v13) :=
  .node b12 b12 (c:=134) rfl rfl lev13
def t14 : Shape := .node 6 543 t13 t13
theorem b14 : Bound 18446798701602677395 t14 (full 200 v14) :=
  .node b13 b13 (c:=274) rfl rfl lev14
def t15 : Shape := .node 7 1492 t11 t14
theorem b15 : Bound 18446798701602677395 t15 (full 200 v15) :=
  .node b11 b14 (c:=543) rfl rfl lev15
def t16 : Shape := .node 7 1492 t14 t14
theorem b16 : Bound 18446798701602677395 t16 (full 200 v16) :=
  .node b14 b14 (c:=543) rfl rfl lev16
def t17 : Shape := .node 8 7183 t15 t16
theorem b17 : Bound 18446798701602677395 t17 (full 200 v17) :=
  .node b15 b16 (c:=1492) rfl rfl lev17
theorem certified : Paid 3 19164376260842254433 := by
  constructor
  · refine ⟨t7,t17,19,7183,full 200 v7,full 200 v17,by decide +kernel,
      rfl,rfl,b7,b17,?_⟩
    rw [rootOK,if_pos (by decide)]
    exact root
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T3

namespace T4
def t0 : Shape := .tip 422
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 422
def t1 : Shape := .node 7 1096 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=422) rfl rfl lev1
def t2 : Shape := .node 9 1965 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=1096) rfl rfl lev2
def t3 : Shape := .node 9 6839 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=1965) rfl rfl lev3
theorem certified : Paid 4 23232831908256488618 := by
  constructor
  · refine ⟨t3,t3,6,6839,full 200 v3,full 200 v3,by decide +kernel,
      rfl,rfl,b3,b3,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T4

namespace T5
def t0 : Shape := .tip 422
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 422
def t1 : Shape := .node 7 157 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=422) rfl rfl lev1
def t2 : Shape := .node 4 1096 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=157) rfl rfl lev2
def t3 : Shape := .node 9 1965 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=1096) rfl rfl lev3
def t4 : Shape := .node 9 6839 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=1965) rfl rfl lev4
theorem certified : Paid 5 23293783357174536147 := by
  constructor
  · refine ⟨t4,t4,6,6839,full 200 v4,full 200 v4,by decide +kernel,
      rfl,rfl,b4,b4,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T5

namespace T6
def t0 : Shape := .tip 422
theorem b0 : Bound 18446798701602677395 t0 tips := .tip 422
def t1 : Shape := .node 7 76 t0 t0
theorem b1 : Bound 18446798701602677395 t1 (full 200 v1) :=
  .node b0 b0 (c:=422) rfl rfl lev1
def t2 : Shape := .node 4 157 t1 t1
theorem b2 : Bound 18446798701602677395 t2 (full 200 v2) :=
  .node b1 b1 (c:=76) rfl rfl lev2
def t3 : Shape := .node 4 1096 t2 t2
theorem b3 : Bound 18446798701602677395 t3 (full 200 v3) :=
  .node b2 b2 (c:=157) rfl rfl lev3
def t4 : Shape := .node 9 1965 t3 t3
theorem b4 : Bound 18446798701602677395 t4 (full 200 v4) :=
  .node b3 b3 (c:=1096) rfl rfl lev4
def t5 : Shape := .node 9 6839 t4 t4
theorem b5 : Bound 18446798701602677395 t5 (full 200 v5) :=
  .node b4 b4 (c:=1965) rfl rfl lev5
theorem certified : Paid 6 23488486069402618661 := by
  constructor
  · refine ⟨t5,t5,6,6839,full 200 v5,full 200 v5,by decide +kernel,
      rfl,rfl,b5,b5,?_⟩
    rw [rootOK,if_neg (by decide)]
    exact ⟨J,rfl,rfl,rfl,by decide +kernel,root⟩
  · exact root_pay (zero_le_one.trans (zR_one _)) zS_rate.2 (by decide +kernel) fee
end T6

namespace T7
def t0 : Shape := .tip 12
theorem b0 : Bound 18447261662779191468 t0 tips := .tip 12
def t1 : Shape := .node 0 112 t0 t0
theorem b1 : Bound 18447261662779191468 t1 (full 200 v1) :=
  .node b0 b0 (c:=12) rfl rfl lev1
def t2 : Shape := .node 4 115 t1 t1
theorem b2 : Bound 18447261662779191468 t2 (full 200 v2) :=
  .node b1 b1 (c:=112) rfl rfl lev2
def t3 : Shape := .node 4 134 t2 t2
theorem b3 : Bound 18447261662779191468 t3 (full 200 v3) :=
  .node b2 b2 (c:=115) rfl rfl lev3
def t4 : Shape := .node 4 274 t3 t3
theorem b4 : Bound 18447261662779191468 t4 (full 200 v4) :=
  .node b3 b3 (c:=134) rfl rfl lev4
def t5 : Shape := .node 6 543 t4 t4
theorem b5 : Bound 18447261662779191468 t5 (full 200 v5) :=
  .node b4 b4 (c:=274) rfl rfl lev5
def t6 : Shape := .node 7 1492 t5 t5
theorem b6 : Bound 18447261662779191468 t6 (full 200 v6) :=
  .node b5 b5 (c:=543) rfl rfl lev6
def t7 : Shape := .node 8 7183 t6 t6
theorem b7 : Bound 18447261662779191468 t7 (full 200 v7) :=
  .node b6 b6 (c:=1492) rfl rfl lev7
def t8 : Shape := .node 0 115 t0 t0
theorem b8 : Bound 18447261662779191468 t8 (full 200 v8) :=
  .node b0 b0 (c:=12) rfl rfl lev8
def t9 : Shape := .node 4 134 t2 t8
theorem b9 : Bound 18447261662779191468 t9 (full 200 v9) :=
  .node b2 b8 (c:=115) rfl rfl lev9
def t10 : Shape := .node 4 274 t3 t9
theorem b10 : Bound 18447261662779191468 t10 (full 200 v10) :=
  .node b3 b9 (c:=134) rfl rfl lev10
def t11 : Shape := .node 6 543 t4 t10
theorem b11 : Bound 18447261662779191468 t11 (full 200 v11) :=
  .node b4 b10 (c:=274) rfl rfl lev11
def t12 : Shape := .node 4 134 t8 t8
theorem b12 : Bound 18447261662779191468 t12 (full 200 v12) :=
  .node b8 b8 (c:=115) rfl rfl lev12
def t13 : Shape := .node 4 274 t12 t12
theorem b13 : Bound 18447261662779191468 t13 (full 200 v13) :=
  .node b12 b12 (c:=134) rfl rfl lev13
def t14 : Shape := .node 6 543 t13 t13
theorem b14 : Bound 18447261662779191468 t14 (full 200 v14) :=
  .node b13 b13 (c:=274) rfl rfl lev14
def t15 : Shape := .node 7 1492 t11 t14
theorem b15 : Bound 18447261662779191468 t15 (full 200 v15) :=
  .node b11 b14 (c:=543) rfl rfl lev15
def t16 : Shape := .node 7 1492 t14 t14
theorem b16 : Bound 18447261662779191468 t16 (full 200 v16) :=
  .node b14 b14 (c:=543) rfl rfl lev16
def t17 : Shape := .node 8 7183 t15 t16
theorem b17 : Bound 18447261662779191468 t17 (full 200 v17) :=
  .node b15 b16 (c:=1492) rfl rfl lev17
theorem certified : Paid 7 26506828250875212235 := by
  constructor
  · refine ⟨t7,t17,19,7183,full 200 v7,full 200 v17,by decide +kernel,
      rfl,rfl,b7,b17,?_⟩
    rw [rootOK,if_pos (by decide)]
    exact root
  · exact root_pay (zero_le_one.trans (zR_one _)) zK_rate.2 (by decide +kernel) fee
end T7

theorem all_fees : ∀ i < 8, ∃ R, Paid i R := by
  intro i hi
  interval_cases i
  · exact ⟨_, T0.certified⟩
  · exact ⟨_, T1.certified⟩
  · exact ⟨_, T2.certified⟩
  · exact ⟨_, T3.certified⟩
  · exact ⟨_, T4.certified⟩
  · exact ⟨_, T5.certified⟩
  · exact ⟨_, T6.certified⟩
  · exact ⟨_, T7.certified⟩

/-- Only the semantic table comparison and shortage input are needed
here. All tree, table, rate, fee, and hard-call parameters are fixed. -/
theorem paid_search {i : ℕ} (hi : i < 8) {v p : ℝ}
    (short : p ≤ if index i = 3 then (1:ℝ)/2^100+1/2^86 else (rare i : ℝ))
    (sound : ∀ R, Tables i R →
      v ≤ (R : ℝ)/S + p * Signing.rate (budget i) ^ total i) :
    v ≤ (sr i : ℝ)/10^10 * Signing.rate (budget i) ^ count i := by
  obtain ⟨R,t,h⟩ := all_fees i hi
  refine (sound R t).trans ((add_le_add_right ?_ _).trans h)
  by_cases top : index i = 3
  · rw [if_pos top] at short
    rw [delta,if_pos top,total,if_pos top,Nat.cast_one]
    exact top_rare_bound (B:=budget i) (by unfold budget; split <;> simp) le_rfl short
  · rw [if_neg top] at short
    rw [delta,if_neg top,total,if_neg top]
    have h7 : i < 7 := by unfold index at top;split at top <;> omega
    have h3 : i ≠ 3 := by intro e;subst i;exact top rfl
    rw [budget,if_neg (by omega)]
    exact rare_bound h7 h3 le_rfl short

#print axioms paid_search
#print axioms all_fees
end Alias29.SearchCost
-- probe mintest 1231
