import SignMenuDigits2752
import SignRingCaps2752
import SignStoreOwnerClear
import SignHistoryAttached

/-! Carry the decoder's degrees and the menu table through the ring
copy and tree setup, then across a call at either cache status. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {s t u : MachineState} {g : Stores.Cached.Args}

namespace Stores.Menu

structure Parameters (s : MachineState) : Prop where
  table : Table s
  digits : Degrees s
  caps : RingRows.Caps s

theorem Parameters.keep (a : Parameters s) (f : High s t)
    (digit : t.getMem 5120 = s.getMem 5120) : Parameters t :=
  ⟨a.table.high f,a.digits.keep digit,a.caps.of_frame
    (fun x lo _ _ => f x (by omega))⟩

theorem Parameters.bounds (a : Parameters s) (v : Cached.Valid g) : Bounds g s :=
  a.table.bounds v a.digits

theorem Parameters.priced (a : Parameters s) (q : Hash)
    (pc : s.pc = 0x6da8) (p : Cached.Ports s) (v : Cached.Valid (Cached.args s)) :
    PaidSign.Piece image q (Returned (Cached.args s) s) s (price (Cached.args s) s) :=
  Menu.priced q pc p v (a.bounds v)

theorem Parameters.of_loaded (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (f : High (initialState legacy2752 .sign input) s) (d : Degrees s) : Parameters s :=
  ⟨(initial input).high f,d,(RingRows.Caps.loaded input).of_frame
    (fun x lo _ _ => f x (by omega))⟩

theorem Returned.low (r : Returned g s t) (v : Cached.Valid g) (x : Word)
    (lo : x.toNat < 0x1928) : t.getMem x = s.getMem x := by
  apply r.frame _ (.inl lo) (.inl (by omega)) (v.low _ (by omega))
  rintro rfl
  have := v.lo
  rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at lo
  omega

theorem Returned.retry (r : Returned g s t) (v : Cached.Valid g)
    (x : Word) (hx : RetryWord x) : t.getMem x = s.getMem x := by
  rcases hx with small|high
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact r.low v _ (by decide)
  · exact r.keeps v x (.inr (.inr high))

theorem Returned.history (r : Returned g s t) (v : Cached.Valid g)
    (x : Word) (hx : Bitmap.Region x) : t.getMem x = s.getMem x := by
  unfold Bitmap.Region at hx
  have := v.lo
  apply r.frame
  · omega
  · unfold MenuMiss.Safe MenuMiss.menu; omega
  · constructor
    · rintro rfl; omega
    · rintro rfl
      rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hx
      omega
  · rintro rfl
    rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at hx
    omega

theorem Degrees.returned (d : Degrees s) (r : Returned g s t) (v : Cached.Valid g) :
    Degrees t := d.keep (r.low v 5120 (by decide))

theorem Parameters.returned (a : Parameters s) (r : Returned g s t) (v : Cached.Valid g) :
    Parameters t := a.keep (.of_keeps (r.keeps v)) (r.low v 5120 (by decide))

end Stores.Menu

variable {entry : MachineState} {h : Hash} {n k : ℕ} {mark : Mark}
  {p : Place} {a : BitVec 256} {inv : Invariant} {st : St}

theorem Live.menu_parameters (live : Live entry h mark inv (n+1) (k+1) st s)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (keep : Stores.Menu.High (initialState legacy2752 .sign input) s)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u, Steps image t 310 424 u ∧ AttachedEntry entry h s u n k a p ∧
      Stores.Menu.Parameters u := by
  obtain ⟨u,run,hit⟩ := live.attached select pay
  have same : Stores.Keeps s t := by
    intro x hx
    have := hx.bounds
    apply pay.outside
    refine ⟨?_,?_,.inr (by omega)⟩
    · rintro rfl; exact absurd hx (by unfold Stores.Protected; decide)
    · rintro rfl; exact absurd hx (by unfold Stores.Protected; decide)
  have base := (pay.keep .x2 (by decide)).trans live.target.state
  exact ⟨u,run,hit,Stores.Menu.Parameters.of_loaded input (keep.trans (.of_keeps hit.protectedMemory))
    (Stores.Menu.Degrees.from_loaded input (keep.trans (.of_keeps same)) pay.pc base run)⟩

#print axioms Live.menu_parameters

namespace Stores.Menu

/-- Cleared flags for a single owner, including unused slots. -/
def Clear (o : Nat) (s : MachineState) :=
  ∀ j < 128, s.getMem (flag (128*o+j)) = 0

private theorem flag_as_nat {o j : Nat} (ho : o < 64) (hj : j < 128) :
    (flag (128*o+j)).toNat = 0x80000 + 8192*o + 64*j + 56 := by
  rw [flag,ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
    (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Clear.miss (f : Clear g.owner.toNat s) (v : Cached.Valid g) (a : Parameters s)
    {i : Nat} (hi : i < 2) : ¬ Cached.Hit g s i := by
  let k := (s.getByte (g.table i)).toNat
  have hk : k < 25 := (a.bounds v).half_index i hi
  have small : 20+25*i+k < 128 := by omega
  have eq : Cached.ptr g s i + 56 = flag (128*g.owner.toNat+(20+25*i+k)) := by
    apply BitVec.eq_of_toNat_eq
    rw [(v.half hi s).add _ (by decide),flag_as_nat v.owner small,
      show (56 : Word).toNat = 56 from rfl,Cached.ptr,v.half_nat hi]
    unfold k
    omega
  exact fun hit => hit (by rw [eq,f _ small])

theorem Clear.price (f : Clear g.owner.toNat s) (v : Cached.Valid g) (a : Parameters s) :
    Menu.price g s = 49 :=
  price_cold (f.miss v a (by decide)) (f.miss v a (by decide))

theorem Clear.other {o : Nat} (f : Clear o s) (ho : o < 64) (ne : o ≠ g.owner.toNat)
    (r : Returned g s t) (v : Cached.Valid g) : Clear o t := by
  intro j hj
  have hx := flag_as_nat ho hj
  have := v.lo
  rw [r.frame]
  · exact f _ hj
  · omega
  · unfold MenuMiss.Safe MenuMiss.menu; omega
  · constructor
    · intro eq; rw [eq] at hx; omega
    · intro eq; rw [eq,v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hx
      omega
  · intro eq; rw [eq,v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at hx
    omega

open Owner (Height)

structure AtSeek (height : Height) (s t : MachineState) : Prop where
  seek : Owner.Seeking height t
  state : t.getReg .x2 = 0x18d0
  link : t.getMem 0x100000 = height.link
  position : t.getMem 0x100008 = s.getMem 4320
  parameters : Parameters t
  clear : ∀ o < height.count, Clear o t
  retry : ∀ a, RetryWord a → t.getMem a = s.getMem a
  history : ∀ a, Bitmap.Region a → t.getMem a = s.getMem a
  saved : ∀ a : Word, 0x18d0 ≤ a.toNat → a.toNat ≤ 0x1920 → a ≠ 0x18f8 →
    t.getMem a = s.getMem a
  fields : ∀ a : Word, 4192 ≤ a.toNat → a.toNat < 5184 → t.getMem a = s.getMem a
  records : ∀ i, i < 46 → t.getMem (RingMeta.slot i) = RingMeta.item s i

/-- The live digit and its copy in the metadata agree at seek. -/
theorem AtSeek.digit {height : Height} (a : AtSeek height s t) (i : Nat) (hi : i < 46) :
    extractByte (t.getMem (RingMeta.slot i)) 6 = t.getByte (RingMeta.digitAt i) := by
  have read : t.getByte (RingMeta.digitAt i) = s.getByte (RingMeta.digitAt i) := by
    rw [MachineState.getByte,a.fields]
    · rfl
    all_goals rw [alignToDword_toNat,RingMeta.digitAt,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; omega
  rw [read,a.records i hi,RingMeta.item,RingMeta.packed]
  generalize replaceByte _ 5 _ = x
  generalize s.getByte (RingMeta.digitAt i) = y
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [extractByte_getLsbD]
  interval_cases k <;> simp [replaceByte]

theorem AtSeek.menu_digit {height : Height} (a : AtSeek height s t) (i : Nat) (hi : i < 2) :
    (extractByte (t.getMem (RingMeta.slot i)) 6).toNat = MenuMiss.degree t i ∧
      MenuMiss.degree t i ≤ 7 := by
  rw [a.digit i (by omega)]
  refine ⟨?_,a.parameters.digits i hi⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

private theorem follow {q : Hash} {blocks n c : Nat}
    (r : RingRows.Run q s t blocks) (e : Steps image t n c u) : RingRows.Run q s u blocks :=
  r.trans (.steps e)

attribute [local irreducible] RingRows.price

/-- Include the salt, path, count tables and saved heap in the frame
across the ring copy, menu clear and owner tree initialization. -/
theorem to_seek_inputs (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) := by
  have lo : 4 ≤ height.value.toNat := by cases height <;> decide
  have hi : height.value.toNat ≤ 6 := by cases height <;> decide
  have pos : 0 < height.count := by cases height <;> decide
  have lim : height.count ≤ 64 := by cases height <;> decide
  obtain ⟨u,r,d,fields,records,storage⟩ :=
    RingRows.to_menu_inputs q pc base (congrArg BitVec.toNat ht) lo hi a.caps
  have count : (u.getReg .x26).toNat = height.count := by rw [d.owners]; cases height <;> rfl
  obtain ⟨v,e,p,b,m,f⟩ := Owner.clear d.pc pos lim count
  have atHeight : v.getMem 4376 = height.value :=
    (m _ (by unfold Owner.OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq d.height)
  obtain ⟨t,w,c,inst,k,link,position,_,_,g⟩ := Owner.to_seek_installed p (b.trans d.state) atHeight
  have low (x : Word) (hx : x.toNat ≤ 0x1920) (ne : x ≠ 0x18f8) :
      t.getMem x = u.getMem x := by
    refine (g x ne ⟨?_,.inl (by omega),.inl (by omega)⟩).trans (m _ (.inl (by omega)))
    rintro rfl; exact absurd hx (by decide)
  have retry (x : Word) (hx : RetryWord x) : t.getMem x = s.getMem x := by
    refine (g.retry _ hx).trans ((m _ ?_).trans (d.retry x hx))
    rcases hx with small|high
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Owner.OutsideMenu <;> decide
    · exact .inr (by omega)
  have unchanged (x : Word) (lx : 4192 ≤ x.toNat) (ux : x.toNat < 5184) :
      t.getMem x = s.getMem x := by
    refine (low _ (by omega) ?_).trans (fields x lx ux)
    rintro rfl; exact absurd ux (by decide)
  refine ⟨t,follow r (e.trans w),inst,⟨c,k,link,?_,?_,?_,retry,?_,?_,unchanged,?_⟩,?_⟩
  · exact position.trans ((m _ (by unfold Owner.OutsideMenu; decide)).trans
      (fields _ (by decide) (by decide)))
  · exact a.keep (.of_retry retry) (unchanged _ (by decide) (by decide))
  · intro o ho j hj
    exact (g.menu _ (by omega)).trans (f _ (by omega))
  · intro x hx
    refine (g.history _ hx).trans ((m x (.inl ?_)).trans (d.history x hx))
    unfold Bitmap.Region at hx
    omega
  · intro x lx ux ne
    exact (low x ux ne).trans (d.saved x lx ux)
  · intro i hi
    have bound := RingMeta.slot_nat hi
    refine (low _ (by omega) ?_).trans (records i hi)
    intro he
    rw [he,show (0x18f8 : Word).toNat = 0x18f8 from rfl] at bound
    omega
  · intro x hx
    refine (g x ?_ ?_).trans ((m x ?_).trans (storage _ hx))
    · rintro rfl; exact absurd hx (by unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage; decide)
    · refine ⟨?_,?_,?_⟩
      · rintro rfl; exact absurd hx (by unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage; decide)
      all_goals unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx; omega
    · unfold Owner.OutsideMenu; unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx; omega

theorem to_seek_path (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.PathStorage x → t.getMem x = s.getMem x) := by
  obtain ⟨t,run,inst,seek,frame⟩ := to_seek_inputs q a pc base ht
  exact ⟨t,run,inst,seek,fun x hx => frame x (.inl hx)⟩

theorem to_seek_storage (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.Storage x → t.getMem x = s.getMem x) := by
  obtain ⟨t,run,inst,seek,frame⟩ := to_seek_path q a pc base ht
  exact ⟨t,run,inst,seek,fun x hx => frame x (.inl hx)⟩

theorem to_seek_installed (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      Owner.Installed height t ∧ AtSeek height s t := by
  obtain ⟨t,run,inst,atSeek,_⟩ := to_seek_storage q a pc base ht
  exact ⟨t,run,inst,atSeek⟩

theorem to_seek (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ t, RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧ AtSeek height s t := by
  obtain ⟨t,run,_,atSeek⟩ := to_seek_installed q a pc base ht
  exact ⟨t,run,atSeek⟩

theorem seek_piece (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    PaidSign.Piece image q (AtSeek height s) s (RingRows.price height.value.toNat 44) := by
  obtain ⟨_,r,f⟩ := to_seek q a pc base ht
  exact r.piece f

#print axioms Parameters.priced
#print axioms Parameters.returned
#print axioms Returned.history
#print axioms Clear.other
#print axioms Clear.price
#print axioms AtSeek.menu_digit
#print axioms to_seek_inputs
#print axioms to_seek_path
#print axioms to_seek_storage
#print axioms to_seek
#print axioms seek_piece
end Stores.Menu
end Alias29.U2752.Signer.Scan
