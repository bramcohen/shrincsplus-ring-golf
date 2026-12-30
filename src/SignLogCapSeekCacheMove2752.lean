import SignLogCapSeekCache2752
import SignLogCapSeekBounds2752
import SignLogCapSeekTwinMove2752

/-! The cache equations move across a step that keeps memory in [0x70000, 0x100000)
(cache_move of docs/reduction/SignLogSeekInvariant2752.md). Every cache record lies in
[0x80000, 0x100000) when the installed index bytes are below 5, which `Installed`
states; the move needs that bound, since a larger byte would place a quarter record
past 0x100000. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.MenuChain (Triple load)
set_option autoImplicit false

variable {s t : M}

/-- Memory kept in the cache window. -/
def WindowKeep (s t : M) : Prop :=
  ∀ q : Word, 0x70000 ≤ q.toNat → q.toNat < 0x100000 → t.getMem q = s.getMem q

theorem win_mem (k : WindowKeep s t) (X c : Word) (lo : 0x80000 ≤ X.toNat)
    (hi : X.toNat + 64 ≤ 0x100000) (hc : c.toNat < 64) :
    t.getMem (X+c) = s.getMem (X+c) := by
  apply k <;> rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] <;> omega

theorem win_rd (k : WindowKeep s t) (X c : Word) (lo : 0x80000 ≤ X.toNat)
    (hi : X.toNat + 64 ≤ 0x100000) (hc : c.toNat < 64) :
    rd t (X+c) = rd s (X+c) := by
  apply rd_congr
  have e : (X+c).toNat = X.toNat + c.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  apply k <;> rw [alignToDword_toNat,e] <;> omega

theorem win_load (k : WindowKeep s t) (X c : Word) (lo : 0x80000 ≤ X.toNat)
    (hi : X.toNat + 64 ≤ 0x100000) (hc : c.toNat < 40) :
    load t (X+c) = load s (X+c) := by
  have e : ∀ d : Word, d.toNat < 24 → X+c+d = X+(c+d) := fun d _ => by rw [BitVec.add_assoc]
  have cd (d : Word) (hd : d.toNat < 24) : (c+d).toNat < 64 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]; omega
  unfold load
  rw [win_mem k X c lo hi (by omega),e 8 (by decide),e 16 (by decide),
    win_mem k X _ lo hi (cd 8 (by decide)),win_mem k X _ lo hi (cd 16 (by decide))]

theorem quarter_range {o b e a : ℕ} (ho : o < 64) (hb : b < 2) (he : e < 2) (ha : a < 5) :
    0x80000 ≤ (quarter o b e a).toNat ∧ (quarter o b e a).toNat + 64 ≤ 0x100000 := by
  unfold quarter w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem half_range {o b k : ℕ} (ho : o < 64) (hb : b < 2) (hk : k < 25) :
    0x80000 ≤ (half o b k).toNat ∧ (half o b k).toNat + 64 ≤ 0x100000 := by
  unfold half w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem height_pow (l : Tree) : 2^height l ≤ 64 := by
  cases l <;> decide

theorem hot_keep (k : WindowKeep s t) {X : Word} (r : 0x80000 ≤ X.toNat ∧ X.toNat + 64 ≤ 0x100000) :
    hot t X ↔ hot s X := by
  unfold hot
  rw [win_mem k X 56 r.1 r.2 (by decide)]

theorem holds_keep (k : WindowKeep s t) {X : Word} (r : 0x80000 ≤ X.toNat ∧ X.toNat + 64 ≤ 0x100000)
    (v : Triple × Triple) : holdsVal t X v ↔ holdsVal s X v := by
  have e0 : load t X = load s X := by
    have := win_load k X 0 r.1 r.2 (by decide)
    simpa only [add_zero] using this
  unfold holdsVal
  rw [e0,win_load k X 24 r.1 r.2 (by decide)]

theorem Cache.move {l : Tree} {h : Hash} {u : M} (k : WindowKeep s t)
    (ix : ∀ j < 25, ∀ b < 2, idx u j b < 5) (c : Cache l h u s) : Cache l h u t := by
  intro o ho b hb
  have o64 : o < 64 := lt_of_lt_of_le ho (height_pow l)
  obtain ⟨qs,hs⟩ := c o ho b hb
  refine ⟨fun e he a ha => ?_,fun j hj => ?_⟩
  · have r := quarter_range o64 hb he ha
    intro _ hot'
    obtain ⟨e48,hv⟩ := qs e he a ha ((hot_keep k r).mp hot')
    exact ⟨(win_rd k _ 48 r.1 r.2 (by decide)).trans e48,(holds_keep k r _).mpr hv⟩
  · have r := half_range o64 hb hj
    intro _ hot'
    obtain ⟨hv,links⟩ := hs j hj ((hot_keep k r).mp hot')
    refine ⟨(holds_keep k r _).mpr hv,fun e he => ?_⟩
    have ry := quarter_range o64 hb he (ix j hj e he)
    obtain ⟨ey,hy⟩ := links e he
    have small : (w (48+4*e)).toNat < 64 := by
      unfold w; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    exact ⟨(win_rd k _ _ r.1 r.2 small).trans ey,(hot_keep k ry).mpr hy⟩

variable {l : Tree} {h : Hash} {u : M} {n : Counts}

/-- A join record's equation moves, given the children counts are within capacity. -/
theorem joinEq_keep (k : SlotKeep s t) {i j : ℕ} (top : i < 2^height l)
    (hj : j < cap l i) (cl : n (2*i) ≤ cap l (2*i)) (cr : n (2*i+1) ≤ cap l (2*i+1))
    (e : joinEq l h u s n i j) : joinEq l h u t n i j := by
  have hi : i < 2^(height l+1) := by rw [Nat.pow_succ]; omega
  have h2 : 2*i+1 < 2^(height l+1) := by rw [Nat.pow_succ]; omega
  obtain ⟨a,ha,b,hb,ln,ag,v⟩ := e
  have m0 (i' a' : ℕ) (hi' : i' < 2^(height l+1)) (ha' : a' < cap l i') :
      t.getMem (slot l i' a') = s.getMem (slot l i' a') := by
    have := mem_slot k.slots l hi' ha' (c := 0) (by decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = (0 : Word) from rfl,add_zero] using this
  have m8 (i' a' : ℕ) (hi' : i' < 2^(height l+1)) (ha' : a' < cap l i') :
      t.getMem (slot l i' a' + 8) = s.getMem (slot l i' a' + 8) :=
    mem_slot k.slots l hi' ha' (c := 8) (by decide) (by decide)
  refine ⟨a,ha,b,hb,(linked_keep k.slots hi hj _).mpr ln,?_,?_⟩
  · rw [agrees_keep k.slots top (by omega) (by omega)]; exact ag
  · show valueAt t (slot l i j) = digest h (hdr l i) (u.getMem 4320)
      (t.getMem (slot l (2*i) a)) (t.getMem (slot l (2*i) a+8))
      (t.getMem (slot l (2*i+1) b)) (t.getMem (slot l (2*i+1) b+8))
    rw [valueAt_keep k hi hj,m0 _ _ (by omega) (show a < cap l (2*i) by omega),
      m0 _ _ h2 (show b < cap l (2*i+1) by omega),
      m8 _ _ (by omega) (show a < cap l (2*i) by omega),m8 _ _ h2 (show b < cap l (2*i+1) by omega)]
    exact v

/-- A tip record's equation moves. -/
theorem tipEq_keep (k : SlotKeep s t) (win : WindowKeep s t) {i j o : ℕ}
    (hi : i < 2^(height l+1)) (hj : j < cap l i) (ho : o < 64)
    (tb : ∀ j < 1233, byteAt u (0xffb400+j) < 25) (hk : 2*j+1 < 1233)
    (e : tipEq h u s o j (slot l i j)) : tipEq h u t o j (slot l i j) := by
  obtain ⟨links,v⟩ := e
  refine ⟨fun c hc => ?_,?_⟩
  · obtain ⟨ey,hy⟩ := links c hc
    have ib : idx u j c < 25 := by
      have := tb (2*j+c) (by omega)
      unfold idx
      rw [Nat.add_assoc]
      exact this
    have r := half_range ho (show c < 2 by omega) ib
    have small : (w (16+4*c)).toNat < 32 := by
      unfold w; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega
    have e : rd t (slot l i j + w (16+4*c)) = rd s (slot l i j + w (16+4*c)) := by
      have := rd_slot k.slots l hi hj (c := 16+4*c) (by omega)
      unfold w at this ⊢
      exact this
    exact ⟨e.trans ey,(hot_keep win r).mpr hy⟩
  · rw [valueAt_keep k hi hj]; exact v

#print axioms joinEq_keep
#print axioms tipEq_keep

/-- Tip capacities are at most 616, so a tip slot's index pair lies in the 1233-byte table. -/
theorem cap_tip (l : Tree) {i : ℕ} (lo : 2^height l ≤ i) (hi : i < 2^(height l+1)) :
    cap l i ≤ 616 := by
  cases l
  · exact (by decide : ∀ i < 32, 16 ≤ i → cap .four i ≤ 616) i hi lo
  · exact (by decide : ∀ i < 64, 32 ≤ i → cap .five i ≤ 616) i hi lo
  · exact (by decide : ∀ i < 128, 64 ≤ i → cap .six i ≤ 616) i hi lo

theorem tip_small (l : Tree) {i : ℕ} (lo : 2^height l ≤ i) (hi : i < 2^(height l+1)) :
    i - 2^height l < 64 := by
  have := height_pow l
  rw [Nat.pow_succ] at hi
  omega

#print axioms cap_tip

#print axioms win_mem
#print axioms win_rd
#print axioms win_load
#print axioms Cache.move
end Alias29.U2752.LogHeads.Bucket.Site.S11
