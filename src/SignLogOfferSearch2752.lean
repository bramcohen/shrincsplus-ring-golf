import SignLogOfferDraw2752
import SignUpperCallback
import StepsVerificationPaths

/-! See docs/reduction/SignLogOfferDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open Alias29.U2752.Signer.Scan.Attached (Layer)
open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {l : OfferUpper.Level} {j v r : Nat} (z : Layer)

open UpperDecode
open OfferUpper (Level)
open OfferZero (Kept pair bucket)
open DrawResidual (words)
open Uniform2752.CountScreen (newNX)
open Finset

theorem rowSteps {n c : Nat} (pc : s.pc = l.splitPC)
    (run : Steps program s n c t) (le : n ≤ 7) : Travel z s n c t := by
  refine moved z (count := 16) (p := l.splitPC) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem nextRow {n c : Nat} (pc : s.pc = l.splitPC + 28)
    (run : Steps program s n c t) (le : n ≤ 7) : Travel z s n c t := by
  refine moved z (count := 7) (p := l.splitPC + 28) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

private theorem prod (x y : Word) : words (rv64_mulhu x y) (x*y) = x.toNat * y.toNat := by
  have t := DrawResidual.product_words x 0 y
  have e : words 0 y = y.toNat := Nat.zero_add _
  have sm : x.toNat * y.toNat < 2^128 := BitVec.toNat_mul_toNat_lt
  rw [e,Nat.mod_eq_of_lt sm,
    show x * (0:Word) = 0#64 from BitVec.mul_zero, BitVec.add_zero] at t
  exact t

private theorem load (p : s.pc = l.splitPC) (row : Row l s j v) (hj : j ≤ total l) :
    ∃ t, Steps program s 4 10 t ∧ t.pc = l.splitPC+16 ∧ Kept s t ∧ Row l t j v ∧
      words (t.getReg .x28) (t.getReg .x7) = block l j ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨lim,_,n,base,up,aligned⟩ := geometry l
  have limitOK := total_le l
  have leftOK : accessValid (s.getReg .x8) 8 = true := by
    rw [row.left]; exact ptr_valid up aligned (by decide) (by omega)
  have rightOK : accessValid (s.getReg .x9) 8 = true := by
    rw [row.right]; exact ptr_valid (by omega) (by omega) n (by omega)
  have e := symRun_reloc bucket rfl (load_at l) s p (by
    simpa [Result.obligs,OfferZero.bucket.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using
      And.intro rightOK leftOK)
  refine ⟨_,e,by cases l <;> rfl,⟨rfl,rfl,fun _ => rfl⟩,
    ⟨⟨row.tab.ordinary,row.tab.narrow⟩,row.left,row.right,row.index⟩,?_,?_⟩
  · change words (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))
      (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) = _
    rw [prod,row.left,row.right,row.tab.left hj,row.tab.right (by omega)]
    rfl
  · change (s.getMem (s.getReg .x9)).toNat = _
    rw [row.right]
    exact row.tab.right (by omega)

private theorem compareRow (p : s.pc = l.splitPC) (row : Row l s j v) (hj : j ≤ total l) :
    ∃ t d c, Travel z s d c t ∧ c ≤ 13 ∧
      t.pc = (if v < block l j then l.splitPC+56 else l.splitPC+28) ∧
      Kept s t ∧ Row l t j v ∧ words (t.getReg .x28) (t.getReg .x7) = block l j ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨t,e,pc,k,h,x,y⟩ := load p row hj
  obtain ⟨n,hn,f⟩ := (branches l).run pc
  rw [x,h.index,show l.splitPC+16+12 = l.splitPC+28 by cases l <;> rfl] at f
  exact ⟨_,_,_,rowSteps z p (e.trans f) (by omega),by omega,rfl,⟨k.frame,k.link,k.mem⟩,
    ⟨⟨h.tab.ordinary,h.tab.narrow⟩,h.left,h.right,h.index⟩,x,y⟩

private theorem walk (k : Nat) (p : s.pc = l.splitPC) (row : Row l s j v)
    (bound : j+k ≤ total l) (lt : r < block l (j+k))
    (eq : (∑ i ∈ range k, block l (j+i)) + r = v) :
    ∃ t d c, Travel z s d c t ∧ c ≤ 20*k + 13 ∧
      t.pc = l.splitPC+56 ∧ Kept s t ∧ Row l t (j+k) r ∧
      (t.getReg .x15).toNat = rcount l (total l-(j+k)) := by
  induction k generalizing s j v with
  | zero =>
    simp only [range_zero,sum_empty,zero_add] at eq
    subst v
    obtain ⟨t,d,c,e,le,pt,keep,h,_,div⟩ := compareRow z p row bound
    rw [if_pos (show r < block l j from lt)] at pt
    exact ⟨_,_,_,e,le,pt,keep,h,div⟩
  | succ k ih =>
    rw [sum_range_succ'] at eq
    have shift : (fun i => block l (j+(i+1))) = (fun i => block l (j+1+i)) := by
      funext i
      rw [show j+(i+1) = j+1+i by omega]
    rw [shift] at eq
    change (∑ i ∈ range k, block l (j+1+i)) + block l j + r = v at eq
    have ge : block l j ≤ v := by omega
    obtain ⟨t,d,c,e,le,pt,keep,h,x,_⟩ := compareRow z p row (by omega)
    rw [if_neg (Nat.not_lt.mpr ge)] at pt
    obtain ⟨u,f,pu,h',row'⟩ := UpperDecode.skip pt h (by omega) x ge
    have f := nextRow z pt f le_rfl
    rw [show j+k.succ = j+1+k by omega] at lt ⊢
    obtain ⟨w,m,n,g,cost,pw,k',row'',div⟩ :=
      ih pu row' (by omega) lt (by omega)
    exact ⟨_,_,_,(e.trans f).trans g,by omega,pw,(keep.trans h').trans k',row'',div⟩

theorem findRow (p : s.pc = l.splitPC) (row : Row l s 0 v) (small : v < newNX l.idx) :
    let j := (selected l v).1
    let r := (selected l v).2
    ∃ t d c, Travel z s d c t ∧ c ≤ 20*j + 13 ∧
      t.pc = l.splitPC+56 ∧ Kept s t ∧ Row l t j r ∧
      (t.getReg .x15).toNat = rcount l (total l-j) := by
  obtain ⟨le,lt,eq⟩ := selected_spec small
  simpa only [Nat.zero_add] using
    (walk z (selected l v).1 (r:=(selected l v).2) p row (by omega)
      (by simpa only [Nat.zero_add] using lt)
      (by simpa only [Nat.zero_add] using eq))

end Alias29.U2752.SignerLog.Scan.OfferPath
