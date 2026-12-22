import Uniform2754ChainLateProofSatBankCost
import Uniform2754ChainLateProofSatCodeQuota

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2400000

def RowKey.head (r : RowKey) : RowKey :=
  if r.age = 1 then r else
    ⟨r.i,min 2 r.age,{r.w with z := 0, tz := 0}⟩

theorem RowKey.head_seed (r : RowKey) (n b j : ℕ) (ha : 1 ≤ r.age) :
    seed n b r.head.age r.head.w j = seed n b r.age r.w j := by
  by_cases h : r.age = 1
  · simp [head,h]
  have ha' : 2 ≤ r.age := by omega
  simp only [head,min_eq_left ha',seed,depth,show min 3 (r.age+1) = 3 by omega,
    show min 3 (2+1) = 3 by decide,h,show ¬(2:ℕ) = 1 by decide,if_false]
  split <;> rfl

structure Common where
  rep : RowKey
  early : ℕ
  late : ℕ

def Common.One (c : Common) (p : BatchPlan) (u b n j : ℕ) (r : RowKey) :=
  let code := _root_.Uniform2754.DirectKernel.slice 17 j p.codes
  let len := _root_.Uniform2754.DirectKernel.profileLength code
  let a := _root_.Uniform2754.DirectKernel.profileQuota (num u b) code false
  let z := _root_.Uniform2754.DirectKernel.profileQuota (num u b) code true
  1 ≤ r.age ∧ r.head = c.rep ∧ r.w.k+r.w.x+r.w.y+r.w.z ≤ n ∧
    (r.w.ty = 0 ∨ r.w.ty = 2) ∧ (r.w.tz = 0 ∨ r.w.tz = 2) ∧
    weightKey n r.age r.w = code ∧ len ≤ n ∧ a ≤ c.early ∧ z ≤ c.late ∧
    (cut b n r.w.k ≤ p.top+1 ∨ len ≤ p.top ∨ a+z ≤ p.top)

def Common.All (c : Common) (p : BatchPlan) (t : Table) (B : Bank)
    (addr : ℕ → ℕ → ℕ) (u b n G : ℕ) :=
  0 < p.bits ∧ c.rep.w.k+p.top ≤ n ∧ p.top < min (n+1) (cut b n c.rep.w.k) ∧
  (∀ a < G, 2*((den u b * (16*radix b))^p.top * 2^t.bits) *
    _root_.Uniform2754.DirectKernel.profileMass (den u b / 2048) (num u b) (_root_.Uniform2754.DirectKernel.slice 17 a p.codes) < 2^p.bits) ∧
  B.Ready t n b c.rep.age c.rep.w addr p.pick p.top c.early c.late

theorem RowKey.retain (r : RowKey) : r.head.i = r.i ∧ r.head.w.k = r.w.k := by
  unfold head
  split <;> exact ⟨rfl,rfl⟩

theorem Common.fits {u b n G j : ℕ} {r : RowKey} {c : Common} {p : BatchPlan}
    {t : Table} {B : Bank} {addr : ℕ → ℕ → ℕ} {V : Page}
    (hn : n ≤ 28) (ok : B.Correct V)
    (matchOK : ∀ d ≤ p.top, B.Matches t c.rep.w.k d (addr d))
    (all : c.All p t B addr u b n G) (one : c.One p u b n j r) :
    p.Fits t V u b n G j r := by
  obtain ⟨ha,key,sz,hy,hz,code,len,ea,la,lim⟩ := one
  obtain ⟨bits,hk,lo,small,ready⟩ := all
  have same : c.rep.w.k = r.w.k := key ▸ r.retain.2
  have link := Bank.ready_of ok matchOK ready
  rw [same] at hk lo
  unfold BatchPlan.Fits
  simp only [rates_key u b n r.age r.w hn sz hy hz,code,_root_.Uniform2754.DirectKernel.profile_length]
  refine ⟨bits,hk,lo,len,sz,hy,hz,trivial,?_,small,?_⟩
  · exact lim.imp_right (fun e => e.imp_right fun l =>
      le_trans (Nat.add_le_add (_root_.Uniform2754.DirectKernel.profile_quota _ _ _ _) (_root_.Uniform2754.DirectKernel.profile_quota _ _ _ _)) l)
  intro d hd
  obtain ⟨hg,hs,mask⟩ := link d hd
  rw [same] at hs mask
  rw [←key,RowKey.head_seed _ _ _ _ ha] at hs
  exact ⟨hg,hs,fun e he x y => mask e he (x.trans ((_root_.Uniform2754.DirectKernel.profile_quota _ _ _ _).trans ea))
    (y.trans ((_root_.Uniform2754.DirectKernel.profile_quota _ _ _ _).trans la))⟩

#print axioms Common.fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
