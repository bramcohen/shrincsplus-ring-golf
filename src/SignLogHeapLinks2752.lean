import SignLogHeapResumeSeek2752
import SignPathDispatch
import SignLogHeapOfferSync2752
import SignMenuRouteFrame

namespace Alias29.U2752.LogHeap.Logical
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open Signer.Scan.Attached (Layer)
open LowerFrames (choose count)
def walk (l : Layer) (r j : ℕ) : ℕ :=
  (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j

theorem depth_route (l : Layer) {r : ℕ} (hr : r < leaves l) :
    (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r = 8 ∧
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r < 512 ∧
        (count l = 1024 ∨ (count l = 1984 ∧ 480 ≤ Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r))) ∨
      (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r = 9 ∧
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r < 960 ∧ count l = 1984) := by
  cases l
  · simp only [leaves,choose] at hr
    exact .inl ⟨rfl,hr,.inl rfl⟩
  · simp only [leaves,choose] at hr
    by_cases h : r < 960
    · refine .inr ⟨?_,?_,rfl⟩
      · simp only [Signer.Scan.Lower.depth,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_pos h]
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_pos h]
        exact h
    · refine .inl ⟨?_,?_,.inr ⟨rfl,?_⟩⟩
      · simp only [Signer.Scan.Lower.depth,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
        omega
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
        omega
  · simp only [leaves,choose] at hr
    exact .inl ⟨rfl,hr,.inl rfl⟩

theorem route_lt (l : Layer) {r : ℕ} (hr : r < leaves l) :
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r <
      2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) := by
  rcases depth_route l hr with ⟨d,rt,_⟩ | ⟨d,rt,_⟩ <;> rw [d] <;> omega

theorem walk_top (l : Layer) {r : ℕ} (hr : r < leaves l) :
    walk l r (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) =
      2 + Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r /
        2 ^ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r ∧
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r /
        2 ^ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r < 2 := by
  unfold walk
  rcases depth_route l hr with ⟨d,rt,_⟩ | ⟨d,rt,_⟩ <;> rw [d] <;> omega

theorem walk_succ (l : Layer) (r j : ℕ) :
    walk l r j = 2 * walk l r (j+1) +
      (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j % 2 := by
  unfold walk
  rw [show 2 ^ (j+1) = 2 ^ j * 2 from pow_succ 2 j,← Nat.div_div_eq_div_mul]
  omega

theorem walk_bit (l : Layer) {r j : ℕ} (hj : j ≤ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) :
    (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j % 2 =
      Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r / 2 ^ j % 2 := by
  obtain ⟨m,hm⟩ : ∃ m, Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1 = j + 1 + m :=
    ⟨_,(Nat.add_sub_cancel' (by omega)).symm⟩
  rw [hm,show 2 ^ (j + 1 + m) = (2 * 2 ^ m) * 2 ^ j by rw [pow_add,pow_succ]; ring,
    Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity)]
  omega

theorem walk_le (l : Layer) (r : ℕ) {i j : ℕ} (h : i ≤ j) : walk l r j ≤ walk l r i := by
  unfold walk
  obtain ⟨m,rfl⟩ : ∃ m, j = i + m := ⟨j - i,by omega⟩
  rw [show 2 ^ (i+m) = 2 ^ i * 2 ^ m from pow_add 2 i m,← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

theorem walk_internal (l : Layer) {r j : ℕ} (hr : r < leaves l) (lo : 1 ≤ j)
    (hi : j ≤ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) :
    2 ≤ walk l r j ∧ walk l r j < count l / 2 := by
  have top := (walk_top l hr).1
  have up := walk_le l r hi
  have one := walk_le l r lo
  rw [top] at up
  refine ⟨le_trans (Nat.le_add_right 2 _) up,?_⟩
  refine lt_of_le_of_lt one ?_
  unfold walk
  rcases depth_route l hr with ⟨d,rt,c⟩ | ⟨d,rt,c⟩ <;> rw [d]
  · rcases c with c | ⟨c,_⟩ <;> rw [c] <;> omega
  · rw [c]; omega

theorem walk_tip (l : Layer) {r : ℕ} (hr : r < leaves l) :
    count l / 2 ≤ walk l r 0 ∧ walk l r 0 < count l := by
  unfold walk
  rcases depth_route l hr with ⟨d,rt,c⟩ | ⟨d,rt,c⟩ <;> rw [d]
  · rcases c with c | ⟨c,lo⟩ <;> rw [c] <;> omega
  · rw [c]; omega
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Trail)
open LowerFrames (count)
open Uniform2752.Digest (Place)
variable {l : Layer} {I : Inputs} {H : Heap} {t : MachineState}


def Slot (l : Layer) (H : Heap) (j : ℕ) (a : Word) : Prop :=
  2 ≤ j ∧ j < count l ∧ ∃ k, k < (H.frame j).recs.length ∧ a = recAddr l j k


def Links (l : Layer) (H : Heap) : Prop :=
  ∀ j, 2 ≤ j → j < count l / 2 → ∀ r ∈ (H.frame j).recs,
    Slot l H (2*j) (r.left.zeroExtend 64) ∧ Slot l H (2*j+1) (r.right.zeroExtend 64)

theorem links_zero (l : Layer) : Links l H₀ := by
  intro j _ _ r m
  exact absurd m (List.not_mem_nil)

theorem Slot.entry (r : Realizes l I H t) {j : ℕ} {a : Word} (s : Slot l H j a) :
    Signer.Scan.Stores.UpperOffer.Entry a := by
  obtain ⟨j2,jc,k,hk,rfl⟩ := s
  exact entry_rec jc (lt_of_lt_of_le hk (r.room j j2 jc))

theorem Slot.rec (r : Realizes l I H t) {j : ℕ} {a : Word} (s : Slot l H j a) :
    ∃ q ∈ (H.frame j).recs, RecAt t a q ∧ a.toNat % 8 = 0 ∧ a.toNat + 32 ≤ 2^24 := by
  have e := s.entry r
  obtain ⟨j2,jc,k,hk,rfl⟩ := s
  refine ⟨_,List.get_mem _ ⟨k,hk⟩,r.recs j j2 jc k hk,e.2.2,?_⟩
  have := e.2.1
  omega

theorem rec_children {a : Word} {q : Rec} (al : a.toNat % 8 = 0) (fit : a.toNat + 32 ≤ 2^24)
    (ra : RecAt t a q) :
    Signer.Scan.Lower.children t a = (q.left.zeroExtend 64,q.right.zeroExtend 64) := by
  have n16 : (a + 16).toNat = a.toNat + 16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl]; omega
  have n20 : (a + 20).toNat = a.toNat + 20 := by
    rw [BitVec.toNat_add,show (20 : Word).toNat = 20 from rfl]; omega
  have a16 : alignToDword (a + 16) = a + 16 := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat,n16]; omega
  have a20 : alignToDword (a + 20) = a + 16 := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat,n20,n16]; omega
  have b16 : byteOffset (a + 16) / 4 = 0 := by rw [byteOffset_eq,n16]; omega
  have b20 : byteOffset (a + 20) / 4 = 1 := by rw [byteOffset_eq,n20]; omega
  have L := ra.left
  have R := ra.right
  rw [WordMem.getWord32_eq,a16,b16] at L
  rw [WordMem.getWord32_eq,a20,b20] at R
  show ((extractWord32 (t.getMem (a+16)) 0).zeroExtend 64,
    (extractWord32 (t.getMem (a+16)) 1).zeroExtend 64) = _
  rw [L,R]

theorem slot_children (r : Realizes l I H t) (lk : Links l H) {j : ℕ} {a : Word}
    (s : Slot l H j a) (jc : j < count l / 2) :
    Slot l H (2*j) (Signer.Scan.Lower.children t a).1 ∧
      Slot l H (2*j+1) (Signer.Scan.Lower.children t a).2 := by
  obtain ⟨q,m,ra,al,fit⟩ := s.rec r
  rw [rec_children al fit ra]
  exact lk j s.1 jc q m

theorem RootHit.root_slots (r : RootHit l I H t) :
    Slot l H 2 (t.getReg .x17) ∧ Slot l H 3 (t.getReg .x18) := by
  obtain ⟨y,m,cu,x17,x18⟩ := r.partner
  obtain ⟨k,hk,rfl⟩ := tagged_mem m
  have c4 := count_four l
  have pa2 : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have kc : k < capacity l (H.pa 1) := lt_of_lt_of_le hk (r.real.room _ pa2.1 pa2.2)
  have made : H.made none 1 := .inl (by rw [cu]; exact rec_cur_ne pa2.2 kc)
  have d := r.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at d
  have dk : (H.frame 1).step / 2 < (H.frame (H.dr 1)).recs.length := by omega
  rw [x17,x18]
  by_cases odd : (H.frame 1).step % 2 = 1
  · have hp : H.pa 1 = 2 := by unfold Heap.pa; omega
    have hd : H.dr 1 = 3 := by unfold Heap.dr; omega
    rw [if_pos odd,if_pos odd]
    rw [hp] at hk ⊢
    rw [hd] at dk ⊢
    exact ⟨⟨le_rfl,by omega,k,hk,rfl⟩,⟨by omega,by omega,_,dk,rfl⟩⟩
  · have hp : H.pa 1 = 3 := by unfold Heap.pa; omega
    have hd : H.dr 1 = 2 := by unfold Heap.dr; omega
    rw [if_neg odd,if_neg odd]
    rw [hp] at hk ⊢
    rw [hd] at dk ⊢
    exact ⟨⟨le_rfl,by omega,_,dk,rfl⟩,⟨by omega,by omega,k,hk,rfl⟩⟩

theorem bit_zero_iff {R j : ℕ} (hR : R < 2^64) (hj : j < 64) :
    (BitVec.ofNat 64 R &&& BitVec.ofNat 64 (2^j) = 0) ↔ R / 2^j % 2 = 0 := by
  have pj : 2^j < 2^64 := Nat.pow_lt_pow_right (by decide) hj
  rw [← BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hR,Nat.mod_eq_of_lt pj,show (0 : BitVec 64).toNat = 0 from rfl]
  rw [Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (R / 2^j) with h | h <;> simp [h]


def chain (l : Layer) (p : Place) (t : MachineState) : ℕ → Word × Word
  | 0 => (t.getReg .x17,t.getReg .x18)
  | i+1 => Signer.Scan.Lower.children t
      (if Signer.Scan.Lower.bit (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l)
          (Signer.Scan.Attached.Route.depth p l - i) = 0
        then (chain l p t i).1 else (chain l p t i).2)

theorem walk_root (l : Layer) {r : ℕ} (hr : r < leaves l) :
    walk l r (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) = 1 := by
  unfold walk
  rw [Nat.add_comm,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt (route_lt l hr)]

theorem leaves_limit (l : Layer) : leaves l = Signer.Scan.Lower.limit (Signer.Scan.Attached.lower l) := by
  cases l <;> rfl

theorem chain_slots (r : RootHit l I H t) (lk : Links l H) (p : Place) :
    ∀ i, i ≤ Signer.Scan.Attached.Route.depth p l →
      Slot l H (2 * walk l (Signer.Scan.Attached.Route.row p l)
          (Signer.Scan.Attached.Route.depth p l + 1 - i)) (chain l p t i).1 ∧
      Slot l H (2 * walk l (Signer.Scan.Attached.Route.row p l)
          (Signer.Scan.Attached.Route.depth p l + 1 - i) + 1) (chain l p t i).2 := by
  have hr : Signer.Scan.Attached.Route.row p l < leaves l := by
    rw [leaves_limit]; exact Signer.Scan.Attached.Route.row_bound p l
  have dd : Signer.Scan.Attached.Route.depth p l =
      Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l) := rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero,dd,walk_root l hr]
    exact r.root_slots
  | succ i ih =>
    intro hi
    obtain ⟨s1,s2⟩ := ih (by omega)
    obtain ⟨m,hm⟩ : ∃ m, Signer.Scan.Attached.Route.depth p l - i = m := ⟨_,rfl⟩
    have e1 : Signer.Scan.Attached.Route.depth p l + 1 - (i+1) = m := by omega
    have e0 : Signer.Scan.Attached.Route.depth p l + 1 - i = m + 1 := by omega
    rw [e0] at s1 s2
    rw [e1]
    have m1 : 1 ≤ m := by omega
    have md : m ≤ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) := by omega
    have ws := walk_succ l (Signer.Scan.Attached.Route.row p l) m
    rw [walk_bit l md] at ws
    have int := walk_internal l hr m1 md
    have rt := route_lt l hr
    have d9 : Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) ≤ 9 := by
      rcases depth_route l hr with ⟨d,_⟩ | ⟨d,_⟩ <;> omega
    have r64 : Signer.Scan.Lower.route (Signer.Scan.Attached.lower l)
        (Signer.Scan.Attached.Route.row p l) < 2^64 :=
      lt_of_lt_of_le rt (Nat.pow_le_pow_right (by decide) (by omega))
    have bz := bit_zero_iff r64 (show m < 64 by omega)
    have sel : Slot l H (walk l (Signer.Scan.Attached.Route.row p l) m)
        (if Signer.Scan.Lower.bit (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l)
            m = 0 then (chain l p t i).1 else (chain l p t i).2) := by
      unfold Signer.Scan.Lower.bit
      split_ifs with b
      · rw [ws,bz.1 b]; exact s1
      · have : Signer.Scan.Lower.route (Signer.Scan.Attached.lower l)
            (Signer.Scan.Attached.Route.row p l) / 2^m % 2 = 1 := by
          have := Nat.mod_two_eq_zero_or_one (Signer.Scan.Lower.route (Signer.Scan.Attached.lower l)
            (Signer.Scan.Attached.Route.row p l) / 2^m)
          rcases this with z | o
          · exact absurd (bz.2 z) b
          · exact o
        rw [ws,this]; exact s2
    have := slot_children r.real lk sel int.2
    show Slot l H _ (Signer.Scan.Lower.children t _).1 ∧ Slot l H _ (Signer.Scan.Lower.children t _).2
    rw [hm]
    exact this


def pairsOf (l : Layer) (p : Place) (t : MachineState) : Signer.Scan.Lower.Pairs :=
  fun j => chain l p t (Signer.Scan.Attached.Route.depth p l - j)

theorem pairs_slots (r : RootHit l I H t) (lk : Links l H) (p : Place) {j : ℕ}
    (hj : j ≤ Signer.Scan.Attached.Route.depth p l) :
    (∃ i, Slot l H i (pairsOf l p t j).1) ∧ (∃ i, Slot l H i (pairsOf l p t j).2) :=
  ⟨⟨_,(chain_slots r lk p _ (Nat.sub_le _ j)).1⟩,⟨_,(chain_slots r lk p _ (Nat.sub_le _ j)).2⟩⟩

theorem trail_pairs (p : Place) (r : RootHit l I H t) (lk : Links l H) :
    Trail p l (pairsOf l p t) t := by
  have cs := chain_slots r lk p
  have ent : ∀ i, i ≤ Signer.Scan.Attached.Route.depth p l →
      Signer.Scan.Stores.UpperOffer.Entry (chain l p t i).1 ∧
        Signer.Scan.Stores.UpperOffer.Entry (chain l p t i).2 :=
    fun i hi => ⟨(cs i hi).1.entry r.real,(cs i hi).2.entry r.real⟩
  have cell : ∀ x, Signer.Scan.Stores.UpperOffer.Entry x → Signer.Scan.Lower.Cell x := by
    intro x e
    unfold Signer.Scan.Stores.UpperOffer.Entry at e
    unfold Signer.Scan.Lower.Cell
    omega
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_⟩
  · show t.getReg .x17 = (chain l p t (Signer.Scan.Attached.Route.depth p l -
      Signer.Scan.Attached.Route.depth p l)).1
    rw [Nat.sub_self]; rfl
  · show t.getReg .x18 = (chain l p t (Signer.Scan.Attached.Route.depth p l -
      Signer.Scan.Attached.Route.depth p l)).2
    rw [Nat.sub_self]; rfl
  · intro j hj
    have e := ent _ (Nat.sub_le _ j)
    unfold Signer.Scan.Lower.chosen
    split_ifs
    · exact cell _ e.1
    · exact cell _ e.2
  · intro j hj
    have e := ent _ (Nat.sub_le _ j)
    unfold Signer.Scan.Lower.sibling
    split_ifs
    · exact cell _ e.2
    · exact cell _ e.1
  · intro j hj
    obtain ⟨i,hi⟩ : ∃ i, Signer.Scan.Attached.Route.depth p l - j = i + 1 := ⟨_,(Nat.succ_pred_eq_of_pos (by
      change j < Signer.Scan.Attached.Route.depth p l at hj; omega)).symm⟩
    have hi' : Signer.Scan.Attached.Route.depth p l - (j+1) = i := by omega
    have hb : Signer.Scan.Attached.Route.depth p l - i = j + 1 := by omega
    show _ = chain l p t (Signer.Scan.Attached.Route.depth p l - j)
    rw [hi]
    show _ = Signer.Scan.Lower.children t
      (if Signer.Scan.Lower.bit (Signer.Scan.Attached.lower l) (Signer.Scan.Attached.Route.row p l)
          (Signer.Scan.Attached.Route.depth p l - i) = 0
        then (chain l p t i).1 else (chain l p t i).2)
    rw [hb]
    unfold Signer.Scan.Lower.chosen
    unfold pairsOf
    rw [hi']
  · intro i hi
    have e := ent _ (Nat.sub_le _ (i+1))
    unfold Signer.Scan.Lower.chosen
    split_ifs
    · exact e.1.1
    · exact e.2.1

theorem trail_of_links (p : Place) (r : RootHit l I H t) (lk : Links l H) :
    ∃ pairs, Trail p l pairs t := ⟨_,trail_pairs p r lk⟩
end

end Alias29.U2752.LogHeap.Logical
