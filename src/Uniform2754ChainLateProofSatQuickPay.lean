import Uniform2754ChainLateProofSatDirectFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1800000

def Bank.quick (B : Bank) (t : Table) (k : ℕ) (addr : ℕ → ℕ → ℕ)
    (pick : ℕ → ℕ) (d e : ℕ) :=
  let len := t.count d
  let loc := pick d
  if Nat.ble e d && Nat.ble (Nat.succ loc) len then
    _root_.Uniform2754.DirectKernel.Fast.extract t.bits ((e+1)*(4*(k+d+1))-1)
      (B.words (addr d loc) * _root_.Uniform2754.DirectKernel.reverseRows t.bits 1 (4*(k+d+1)) (d+1) (t.rates d))
  else 0

theorem Bank.quick_eq (B : Bank) (t : Table) (k : ℕ) (addr : ℕ → ℕ → ℕ)
    (pick : ℕ → ℕ) :
    B.quick t k addr pick = B.single t k addr pick := by
  funext d e
  simp only [quick,single,_root_.Uniform2754.DirectKernel.Fast.extract_eq,Bool.and_eq_true,Nat.ble_eq]
  rfl

def Jobs.quickPay (J : Jobs) (a : Atlas) (data u b n : ℕ) (I : Page) (tail : Tail) (i : Bool) (k g : ℕ) :=
  let p := J.plans g
  let m := Nat.succ p.top
  let q := Nat.mul p.bits (Nat.mul m m)
  let t := J.tables i k
  let off := a.offset g
  let G := Nat.sub (a.offset (Nat.succ g)) off
  let D := den u b
  let T := 16*radix b
  let c := _root_.Uniform2754.DirectKernel.assemble p.bits p.top D T (J.bank.quick t k (J.address i k) p.pick)
  let w := _root_.Uniform2754.DirectKernel.Fast.weights p.bits (Nat.mul p.bits m) q (Nat.sub (Nat.shiftLeft 1 q) 1)
    (D/2048) (num u b) G p.codes
  let price := Nat.mul c w
  let base := Nat.mul (Nat.pow D (n-p.top)) (Nat.pow T (n-k-p.top))
  let scale := Packed.scale u b n 1
  (List.range G).all fun j =>
    let r := a.store.key g j
    let fee := Packed.upward ((I.fine r.i r.age r.w+12)*scale) (unitSize n)
    let y := Nat.succ (_root_.Uniform2754.DirectKernel.Fast.extract 288 (Nat.add off j) data)
    let value := Nat.mul base (_root_.Uniform2754.DirectKernel.Fast.extract p.bits ((j+1)*(m*m)-1) price)
    Nat.ble (Nat.add fee (Nat.add value (tail r.i r.w.k (cut b n r.w.k)))) (Nat.mul y scale)

theorem Jobs.quickPay_eq (J : Jobs) (a : Atlas) (data u b n : ℕ) (I : Page) (tail : Tail) (i : Bool) (k g : ℕ) :
    J.quickPay a data u b n I tail i k g = true ↔
      J.bills (a.store.reprice data) u b n I tail i k g = true := by
  have weight (b m h f G v : ℕ) :
      _root_.Uniform2754.DirectKernel.Fast.weights b (Nat.mul b m) (Nat.mul b (Nat.mul m m))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul b (Nat.mul m m))) 1) h f G v =
      _root_.Uniform2754.DirectKernel.packCodes b m h f G v := _root_.Uniform2754.DirectKernel.Fast.weights_eq _ _ _ _ _ _
  simp only [quickPay,bills,List.all_eq_true,Nat.ble_eq,decide_eq_true_eq,
    _root_.Uniform2754.DirectKernel.Fast.extract_eq,weight,Bank.quick_eq,Bank.totalProduct,Store.reprice,Atlas.store,quoteAt,
    Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  rfl

theorem Jobs.quickAll {J : Jobs} {a : Atlas} {data u b n k lo len : ℕ}
    {I : Page} {tail : Tail} {i : Bool}
    (h : (List.range len).all (fun j => J.quickPay a data u b n I tail i k (lo+j)) = true) :
    (List.range len).all (fun j => J.bills (a.store.reprice data) u b n I tail i k (lo+j)) = true := by
  simpa only [List.all_eq_true,quickPay_eq] using h

#print axioms Jobs.quickAll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
