import SignLogRingTwinColumns2752
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (setup_exact Tags siblingTag guardTag)

theorem half_bytes {x y : Word} (eq : ∀ i, i < 7 → extractByte x i = extractByte y i)
    (k : ℕ) (hk : k < 2) : extractHalfword x k = extractHalfword y k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun b : BitVec 8 => b.getLsbD (i%8)) (eq (2*k+i/8) (by omega))
  have small : i%8 < 8 := by omega
  simp only [extractHalfword,extractByte,BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,hi,small,decide_true,Bool.true_and] at h ⊢
  rw [show k*16+i = (2*k+i/8)*8+i%8 by omega]
  exact h

theorem Common.bytes (eq : Common s t) (hj : j ≤ 45) (k : ℕ) (hk : k < 7) :
    extractByte (t.getMem (addr j)) k = extractByte (s.getMem (addr j)) k :=
  eq.rows j (by omega) k hk

theorem Common.degree_eq (eq : Common s t) (hj : j ≤ 45) : degree t j = degree s j := by
  rw [degree,degree,eq.bytes hj 5 (by decide)]

theorem Common.want (eq : Common s t) (hj : j ≤ 45) : siblingTag t j = siblingTag s j := by
  rw [siblingTag,siblingTag,half_bytes (eq.bytes hj) 1 (by decide),eq.bytes hj 6 (by decide)]

theorem Common.guard_eq (eq : Common s t) (hj : j ≤ 45) : guardTag t j = guardTag s j := by
  rw [guardTag,guardTag,half_bytes (eq.bytes hj) 0 (by decide),eq.guard]

def ReadyPair (d j : ℕ) (s t : MachineState) :=
  j ≠ 45 → t.getReg .x3 = s.getReg .x3 ∧ BufferEq (w (buffer (j+1))) (width d (j+1)) s t

theorem align (eq : Common s t) (hj : j ≤ 45) (ready : ReadyPair d j s t)
    (a : Tags j s u) (b : Tags j t v) (l : u.mem = s.mem) (r : v.mem = t.mem) :
    Aligned d j u v := by
  refine ⟨eq.move (fun x _ => congrFun l x) (fun x _ => congrFun r x),
    b.want.trans ((eq.want hj).trans a.want.symm),?_,?_⟩
  · rw [a.guard,b.guard,eq.guard_eq hj]
  · intro zero
    obtain ⟨rad,data⟩ := ready (fun last => a.seed last zero)
    exact ⟨b.radix.trans (rad.trans a.radix.symm),
      data.move (kept l r) (buffer_ok _) (width_max _ _)⟩

theorem swap_radix (x : s.pc = pc 209) (run : Steps image s 9 9 t) :
    t.getReg .x3 = s.getReg .x3 := by
  have a := symRun_sound swap (here 209 9 (by decide)) s x True.intro
  have endAt : t = swap.res.toState s := Row2.LogCharge.same_end run a
  rw [endAt]
  rfl
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance one_row setup_exact siblingTag guardTag)

def Selected (d j : ℕ) (s : MachineState) (a : Word) :=
  ∃ i, i < width d j ∧ ∃ k, k ≤ degree s j ∧
    ((w (initial i j+256*k) = siblingTag s j ∧ Lane (slot j) a) ∨
    (j = 45 ∧ w (initial i j+256*k) = guardTag s j ∧ Lane 8192 a))

structure Finished (h : Hash) (d j : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  right : Charge h t v (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  pc : u.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  other : v.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  l : Start d j u
  r : Start d j v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  ready : ReadyPair d j u v
  hit : ∀ a, Selected d (j+1) s a → Agree u v a

theorem row (h : Hash) (l : Start d (j+1) s) (r : Start d (j+1) t)
    (x : s.pc = pc 63) (y : t.pc = pc 63) (eq : Common s t)
    (ready : ReadyPair d (j+1) s t) (hj : j < 45) :
    ∃ u v, Finished h d j s t u v := by
  obtain ⟨p,k,a,ka,px,pl,pm,pt⟩ := setup_exact x l hj
  obtain ⟨q,o,c,oc,qy,qr,qm,qt⟩ := setup_exact y r hj
  rw [eq.degree_eq (j := j+1) hj] at qr
  have first := align eq hj ready pt qt pm qm
  obtain ⟨u,v,body⟩ := columns h pl qr px qy first hj le_rfl
  have pu := body.pc.trans (if_neg (lt_irrefl _))
  have pv := body.other.trans (if_neg (lt_irrefl _))
  obtain ⟨e,eu,pe,re,me⟩ := finish pu hj body.l
  obtain ⟨f,fv,pf,rf,mf⟩ := finish pv hj body.r
  have left := ((Charge.steps h a (by rw [x];decide) (by rw [x];decide) (by omega)).trans
    body.left).trans (Charge.steps h eu (by rw [pu];decide) (by rw [pu];decide) (by decide))
  have right := ((Charge.steps h c (by rw [y];decide) (by rw [y];decide) (by omega)).trans
    body.right).trans (Charge.steps h fv (by rw [pv];decide) (by rw [pv];decide) (by decide))
  rw [Nat.zero_add,Nat.add_zero] at left right
  have fl : Frame s e := (Frame.trans (fun a _ => congrFun pm a) body.frame).trans
    (fun a _ => congrFun me a)
  have fr : Frame t f := (Frame.trans (fun a _ => congrFun qm a) body.frame').trans
    (fun a _ => congrFun mf a)
  have last : Retain u v e f := kept me mf
  refine ⟨e,f,left.weaken (one_row (width_max _ _) ka),right.weaken (one_row (width_max _ _) oc),
    pe,pf,re,rf,fl,fr,eq.move fl fr,((kept pm qm).trans body.keep).trans last,?_,?_⟩
  · intro _
    exact ⟨(swap_radix pv fv).trans ((body.radix (width_pos _ _)).trans (swap_radix pu eu).symm),
      body.data.move last (buffer_ok _) (width_max _ _)⟩
  · rintro z ⟨i,hi,m,hm,hit⟩
    have matchAt : Hit p (initial i (j+1)) m z := by
      rw [Hit,pt.want,pt.guard,pl.path]
      rcases hit with h|⟨e',tag,lane⟩
      · exact .inl h
      · exact .inr ⟨tag.trans (if_pos e').symm,lane⟩
    exact last z (matchAt.large (path_room pl hj)) (body.hit i hi m hm z matchAt)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance siblingTag guardTag)
variable {a : Word}

theorem Selected.move (sel : Selected d j s a) (hj : j ≤ 45) (f : Frame s t) :
    Selected d j t a := by
  have ok : Safe (addr j) := by
    right; right; right; left
    simp only [addr,w,BitVec.toNat_ofNat]
    omega
  have guard : t.getByte 5166 = s.getByte 5166 := by
    change extractByte (t.getMem 5160) 6 = extractByte (s.getMem 5160) 6
    rw [f 5160 (by decide)]
  unfold Selected
  rw [f.degree_eq hj,siblingTag,guardTag,f _ ok,guard]
  exact sel

theorem Selected.large (sel : Selected d j s a) (hj : j ≤ 45) : 4192 ≤ a.toNat := by
  rcases sel with ⟨_,_,_,_,⟨_,p⟩|⟨_,_,p⟩⟩
  · apply p.large
    simp only [Room,slot,w,BitVec.toNat_ofNat]
    omega
  · exact p.large (by unfold Room; decide)

structure Descended (h : Hash) (d k : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (blocks s d k) (allowance k (blocks s d k))
  right : Charge h t v (blocks s d k) (allowance k (blocks s d k))
  pc : u.pc = RingRows.pc 218
  other : v.pc = RingRows.pc 218
  l : Start d 1 u
  r : Start d 1 v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  data : BufferEq (w (buffer 2)) (width d 2) u v
  hit : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ a, Selected d j s a → Agree u v a

theorem descend (h : Hash) (k : ℕ) (hk : k ≤ 44) (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v := by
  induction k generalizing s t with
  | zero =>
    rw [if_neg (by decide)] at x y
    exact ⟨s,t,empty_charge h s,empty_charge h t,x,y,l,r,fun _ _ => rfl,fun _ _ => rfl,
      eq,fun _ _ e => e,(ready (by decide)).2,fun j hj lt => False.elim (by omega)⟩
  | succ k ih =>
    rw [if_pos (by omega)] at x y
    obtain ⟨u,v,first⟩ := row h l r x y eq ready (by omega)
    obtain ⟨p,q,last⟩ := ih (by omega) first.l first.r first.pc first.other first.common first.ready
    have left := first.left.trans last.left
    have right := first.right.trans last.right
    rw [first.frame.blocks_eq k (by omega)] at left right
    refine ⟨p,q,?_,?_,last.pc,last.other,last.l,last.r,first.frame.trans last.frame,
      first.frame'.trans last.frame',last.common,first.keep.trans last.keep,last.data,?_⟩
    · rw [blocks]
      exact left.weaken (by unfold allowance; rw [show k+1+1 = k+2 by rfl]; omega)
    · rw [blocks]
      exact right.weaken (by unfold allowance; rw [show k+1+1 = k+2 by rfl]; omega)
    · intro j hj le z sel
      by_cases top : j = k+1+1
      · subst j
        exact last.keep z (sel.large (by omega)) (first.hit z sel)
      · exact last.hit j hj (by omega) z (sel.move (by omega) first.frame)
end
end Alias29.U2752.Signer.Scan.RingRows.Twin
