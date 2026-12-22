import Uniform2754ChainLateProofSatDecide

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1600000

/-- Keep the flag and count fixed over a contiguous batch of groups. -/
def bills (J : Jobs) (S : Store) (u b n : ℕ) (I : Page) (tail : Tail)
    (i : Bool) (k g : ℕ) : Bool :=
  let p := J.plans g
  let G := S.count g
  let D := Packed.scale u b n 1
  let m := p.top+1
  let base := (den u b)^(n-p.top) * (16*radix b)^(n-k-p.top)
  let z := J.bank.totalProduct (J.tables i k) (J.address i k) p u b k G
  (List.range G).all fun j =>
    let r := S.key g j
    let v := base * _root_.Uniform2754.DirectKernel.slice p.bits ((j+1)*(m*m)-1) z
    decide (Packed.upward ((I.fine r.i r.age r.w+12)*D) (unitSize n) +
      (v + tail r.i r.w.k (cut b n r.w.k)) ≤ S.amount g j * D)

def fixed (J : Jobs) (S : Store) (u b n : ℕ) (i : Bool) (k g : ℕ) :=
  let c := J.common g
  let p := J.plans g
  decide (c.rep.i = i ∧ c.rep.w.k = k) &&
  decide (c.All p (J.tables i k) J.bank (J.address i k) u b n (S.count g)) &&
  (List.range (S.count g)).all fun j => decide (c.One p u b n j (S.key g j))

def Passed (J : Jobs) (S : Store) (u b n : ℕ) (I : Page) (tail : Tail) (g : ℕ) :=
  J.Group S u b n g ∧ ∀ j < S.count g,
    let r := S.key g j
    let D := Packed.scale u b n 1
    Packed.upward ((I.fine r.i r.age r.w+12)*D) (unitSize n) +
      (J.cost S u b n g j + tail r.i r.w.k (cut b n r.w.k)) ≤ S.amount g j * D

theorem passed {J : Jobs} {S : Store} {u b n k g : ℕ} {i : Bool} {I : Page} {tail : Tail}
    (h : J.fixed S u b n i k g = true)
    (z : J.bills S u b n I tail i k g = true) :
    J.Passed S u b n I tail g := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨rfl,rfl⟩,ok⟩,each⟩ := h
  refine ⟨⟨ok,each⟩,?_⟩
  simp only [bills,List.all_eq_true,List.mem_range,decide_eq_true_eq] at z
  exact z

#print axioms passed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
