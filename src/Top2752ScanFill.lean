import Top2752ScanVisit
import Top2752ScanBind
import Top2752ScanFuelPrice

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.TopSeek (loc)
set_option autoImplicit false

private theorem big : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

structure Kids (P : Nat) (sl sr : Shape) : Prop where
  lo : 1 ≤ P
  hi : P < 412
  wl : Wf sl
  wr : Wf sr
  tl : sl.top = 2 * P
  tr : sr.top = 2 * P + 1
  dl : P ∉ sl.nodes
  dr : P ∉ sr.nodes
  dlr : ∀ i ∈ sl.nodes, i ∉ sr.nodes

theorem Kids.drl {P : Nat} {sl sr : Shape} (k : Kids P sl sr) : ∀ i ∈ sr.nodes, i ∉ sl.nodes :=
  fun i hr hl => k.dlr i hl hr

theorem tw_l (a b e : Bool) : twinWord (a || (b || e)) = twinWord (a || b || e) := by
  cases a <;> cases b <;> cases e <;> rfl

theorem tw_r (a b e : Bool) : twinWord (a || (b || e)) = twinWord (b || a || e) := by
  cases a <;> cases b <;> cases e <;> rfl

theorem untouched {S : Shape} (w : Wf S) {P : Nat} (h1 : 1 ≤ P) (hP : P < 824) (d : P ∉ S.nodes) (off : Nat)
    (ho : off = 0 ∨ off = 24) : ¬ Touch S (frameAt P off) := by
  have own : Own P 0 (frameAt P off) := by rcases ho with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  rintro (b | ⟨i, hi, a⟩)
  · exact (own_area hP (show 0 < 824 by decide) (by omega) (Nat.zero_le _) own).2 b
  · exact (own_area hP (wf_nodes S w i hi).2 (fun e => d (e ▸ hi)) (Nat.zero_le _) own).1 a

theorem untouched0 {S : Shape} (w : Wf S) {P : Nat} (h1 : 1 ≤ P) (hP : P < 824)
    (d : P ∉ S.nodes) : ¬ Touch S (addr P) := by
  have := untouched w h1 hP d 0 (Or.inl rfl)
  simpa [frameAt] using this

theorem filter_zero (t : Nat) (L : List (Nat × Nat)) :
    L.filter (fun p => decide (0 ≤ partnerIdx t p)) = L :=
  List.filter_eq_self.mpr (fun _ _ => by simp)

theorem cur_idle {m : MachineState} {P : Nat} {x : Half} (hP : P < 412) (c0 : curOf m P = 0)
    (h : Cursor m P x.l x.r x.s x.q) : x.q = [] ∧ stepOf m P = x.s := by
  obtain ⟨-, -, h⟩ := h
  rcases h with ⟨-, q0, s0⟩ | ⟨t, k, -, -, -, hc, -⟩
  · exact ⟨q0, s0⟩
  · have := big (partnerFrame P t) (by unfold partnerFrame; split <;> omega)
    omega

variable {im : Image} {base : Word}

/-! ### After a child grew -/

/-- A failed draw terminates the pass. A hit must leave the price of the
new state available to its caller. Blocks count even on failure. -/
def Credit (v q : Nat) (hit : Bool) (v' q' : Nat) (c : ExecCost) : Prop :=
  c.blocks ≤ q ∧ (hit = true → c.steps + v' ≤ v ∧ c.blocks + q' ≤ q)

theorem Credit.prepend {v q v' q' V Q : Nat} {hit : Bool} {a b : ExecCost}
    (h : Credit v q hit v' q' b) (s : a.steps + v ≤ V) (k : a.blocks + q ≤ Q) :
    Credit V Q hit v' q' (a.add b) := by
  obtain ⟨hb, hr⟩ := h
  refine ⟨by simp only [ExecCost.add]; omega, fun ok => ?_⟩
  obtain ⟨hs, hk⟩ := hr ok
  simp only [ExecCost.add]
  omega

theorem idleV_min (l r : Shape) (x : Half) :
    fuelV l x.l + fuelV r x.r + drawPrice l r ≤ idleV l r x := by
  unfold idleV
  rw [Nat.succ_mul]
  omega

/-- One fewer available child slot pays for the descent, resume and partner scan. -/
theorem idleV_drop {l r : Shape} {x y : Half} {a : Nat}
    (roomEq : room l r y + 1 = room l r x)
    (child : a + (fuelV l y.l + fuelV r y.r) ≤ fuelV l x.l + fuelV r x.r) :
    a + (21 + 4 * (l.cap + r.cap) + idleV l r y) ≤ idleV l r x - 18 := by
  have price : drawPrice l r = 40 + 4 * (l.cap + r.cap) := rfl
  unfold idleV
  rw [roomEq, Nat.succ_mul (room l r x)]
  omega

end Alias29.U2752.Top.Mem
