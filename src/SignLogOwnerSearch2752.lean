import SignLogOwnerShort2752
import SignOfferZero
import StepsVerificationPaths

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.Signer.OfferZero.Capped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open DrawResidual (words)
variable {s t u : MachineState} {pc : Word} {n : Nat}
variable {j v : Nat}

open Finset
open Uniform2752.CountScreen (newNX layer counts)
open Uniform2752

variable {r : Nat}

private theorem moved {p : Word} {m k c : Nat} (pos : s.pc = p)
    (src : CodeAt Signer.image p (region p m))
    (dst : CodeAt SignerLog.image p (region p m))
    (ok : SignerLog.Scan.Walk.ownerCheck [(p,region p m)] m p)
    (run : Steps Signer.image s k c t) (le : k ≤ m) : Steps SignerLog.image s k c t :=
  SignerLog.Scan.Walk.ownerSteps (bs := [(p,region p m)]) ⟨src,trivial⟩ ⟨dst,trivial⟩
    (by rw [pos]; exact ok : SignerLog.Scan.Walk.ownerCheck [(p,region p m)] m s.pc) run le

private theorem prod (x y : Word) : words (rv64_mulhu x y) (x*y) = x.toNat * y.toNat := by
  have t := DrawResidual.product_words x 0 y
  have e : words 0 y = y.toNat := Nat.zero_add _
  have sm : x.toNat * y.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  rw [e,Nat.mod_eq_of_lt sm,
    show x * (0:Word) = 0#64 from BitVec.mul_zero, BitVec.add_zero] at t
  exact t

private theorem load (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t, Steps SignerLog.image s 4 10 t ∧ t.pc = 0x2240 ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  have l : accessValid (s.getReg .x8) 8 = true := by
    rw [row.left]; exact ptr_valid (by decide) hj
  have r : accessValid (s.getReg .x9) 8 = true := by
    rw [row.right]; exact ptr_valid (by decide) (by omega)
  have e := symRun_reloc bucket rfl ((show CodeAt SignerLog.image 0x2230 (region 0x2230 4) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p (by
      simpa [Result.obligs,bucket.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using And.intro r l)
  refine ⟨_,e,rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨fun k hk i hi => row.tab k hk i hi,row.left,row.right,row.index⟩,?_,?_⟩
  · change words (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))
      (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) = _
    rw [prod,row.left,row.right,row.tab _ (by decide) _ hj,row.tab _ (by decide) _ (by omega)]
    rfl
  · change (s.getMem (s.getReg .x9)).toNat = _
    rw [row.right]
    exact row.tab _ (by decide) _ (by omega)

theorem test (p : s.pc = 0x2230) (row : Row s j v) (hj : j ≤ 435) :
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 13 ∧
      t.pc = (if v < block j then 0x2268 else 0x224c) ∧ Kept s t ∧ Row t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block j ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨t,e,pc,k,h,x,y⟩ := load p row hj
  obtain ⟨n,hn,f⟩ := rowBranches.run pc
  have bs : SignerLog.Scan.Walk.Placed Signer.image [(0x2240,region 0x2240 12)] :=
    ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  have dst : SignerLog.Scan.Walk.Placed SignerLog.image [(0x2240,region 0x2240 12)] :=
    ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  have f := SignerLog.Scan.Walk.ownerSteps bs dst (k := 3)
    (by rw [pc]; decide +kernel) f hn
  rw [x,h.index] at f
  exact ⟨_,_,_,e.trans f,by omega,rfl,⟨k.frame,k.link,k.mem⟩,
    ⟨fun a b c d => h.tab a b c d,h.left,h.right,h.index⟩,x,y⟩

private theorem walk (k : Nat) (p : s.pc = 0x2230) (row : Row s j v)
    (bound : j+k ≤ 435) (lt : r < block (j+k))
    (eq : (∑ i ∈ range k, block (j+i)) + r = v) :
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 20*k + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t (j+k) r ∧
      (t.getReg .x15).toNat = count 10 (435-(j+k)) := by
  induction k generalizing s j v with
  | zero =>
    simp only [range_zero,sum_empty,zero_add] at eq
    subst v
    obtain ⟨t,d,c,e,le,pt,keep,h,_,div⟩ := test p row bound
    rw [if_pos (show r < block j from lt)] at pt
    exact ⟨_,_,_,e,le,pt,keep,h,div⟩
  | succ k ih =>
    rw [sum_range_succ'] at eq
    have shift : (fun i => block (j+(i+1))) = (fun i => block (j+1+i)) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift] at eq
    change (∑ i ∈ range k, block (j+1+i)) + block j + r = v at eq
    have ge : block j ≤ v := by omega
    obtain ⟨t,d,c,e,le,pt,keep,h,x,_⟩ := test p row (by omega)
    rw [if_neg (Nat.not_lt.mpr ge)] at pt
    obtain ⟨u,f,pu,h',row'⟩ := skip pt h (by omega) x ge
    have f := moved (m := 7) pt
      (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
      (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
      (by decide +kernel) f le_rfl
    rw [show j+k.succ = j+1+k by omega] at lt ⊢
    obtain ⟨w,m,n,g,cost,pw,k',row'',div⟩ :=
      ih pu row' (by omega) lt (by omega)
    exact ⟨_,_,_,(e.trans f).trans g,by omega,pw,(keep.trans h').trans k',row'',div⟩

theorem search (p : s.pc = 0x2230) (row : Row s 0 v) (small : v < newNX 0) :
    let j := (selected v).1
    let r := (selected v).2
    ∃ t d c, Steps SignerLog.image s d c t ∧ c ≤ 20*j + 13 ∧
      t.pc = 0x2268 ∧ Kept s t ∧ Row t j r ∧
      (t.getReg .x15).toNat = count 10 (435-j) := by
  obtain ⟨le,lt,eq⟩ := selected_spec small
  simpa only [Nat.zero_add] using
    (walk (selected v).1 (r:=(selected v).2) p row (by omega)
      (by simpa only [Nat.zero_add] using lt)
      (by simpa only [Nat.zero_add] using eq))

theorem start (p : s.pc = 0x221c) (tab : Table s) :
    ∃ t, Steps SignerLog.image s 5 5 t ∧ t.pc = 0x2230 ∧ Row t 0 (pair s) ∧
      t.getReg .x31 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have e := symRun_reloc hit rfl ((show CodeAt SignerLog.image 0x221c (region 0x221c 5) from
    CodeAt.of_take (by decide) (by decide) (by decide) rfl)) s p True.intro
  exact ⟨_,e,rfl,⟨fun k hk i hi => tab k hk i hi,rfl,rfl,rfl⟩,rfl,rfl,fun _ => rfl⟩

#print axioms test
#print axioms search
#print axioms start
end Alias29.U2752.Signer.OfferZero.Capped
