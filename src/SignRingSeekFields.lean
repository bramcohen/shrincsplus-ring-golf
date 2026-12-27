import SignMenuParameters2752
import SignPackValue

/-! Statement and proofs; built by the lead before landing.

`to_seek_inputs` reaches the first owner seek and discards the witness of the row copy. Here the
same run returns the state `u` at the end of the ring copy, reached from `s` by the ring run,
together with the exact readback at the seek: the three words of the ring guard, packing field 1,
are the words of `u` at 8192, and the three words of each of the 44 sibling triples, packing
fields 4 to 47, are the words of `u` at stride 32 from 8288. The ring copy writes them and leaves
the source addresses unchanged, and neither the menu clearing nor the owner installation touches
the addresses 0x70018 to 0x70480. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {s t u : MachineState}

namespace Stores.Menu
open Owner (Height)

attribute [local irreducible] RingRows.price

private theorem not_written {h : Nat} (hi : h ≤ 6) (x : Word) (lx : 0x1000 ≤ x.toNat)
    (ux : x.toNat < 0x10000) : ¬Row2.Written (8*2^h) x := by
  intro w
  have cap : 8*2^h ≤ 512 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hi
    omega
  have := w.bounds cap
  omega

private theorem follow_run {q : Hash} {blocks n c : Nat}
    (r : RingRows.Run q s t blocks) (e : Steps image t n c u) : RingRows.Run q s u blocks :=
  r.trans (.steps e)

theorem to_seek_fields (q : Hash) (a : Parameters s) (pc : s.pc = 0x69cc)
    (base : s.getReg .x2 = 0x18d0) {height : Height} (ht : s.getMem 4376 = height.value) :
    ∃ (t u : MachineState), RingRows.Run q s t (RingRows.price height.value.toNat 44) ∧
      RingRows.Run q s u (RingRows.price height.value.toNat 44) ∧
      Owner.Installed height t ∧ AtSeek height s t ∧
      (∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x) ∧
      (∀ k, Row2.Lane k → t.getMem (0x70018 + k) = u.getMem (8192 + k)) ∧
      (∀ i, i < 44 → ∀ k, Row2.Lane k →
        t.getMem (Row2.dst .siblings i + k) = u.getMem (Row2.src 8288 i + k)) := by
  have lo : 4 ≤ height.value.toNat := by cases height <;> decide
  have hi : height.value.toNat ≤ 6 := by cases height <;> decide
  have hi6 : height.value.toNat ≤ 6 := hi
  have pos : 0 < height.count := by cases height <;> decide
  have lim : height.count ≤ 64 := by cases height <;> decide
  obtain ⟨u,r0,d,fields,records,storage⟩ :=
    RingRows.to_menu_inputs q pc base (congrArg BitVec.toNat ht) lo hi a.caps
  obtain ⟨z, copies⟩ := d.copies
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
  have keep (x : Word) (lx : 0x70018 ≤ x.toNat) (ux : x.toNat < 0x70480) :
      t.getMem x = u.getMem x := by
    refine (g x ?_ ⟨?_,.inl (by omega),.inl (by omega)⟩).trans (m x (.inl (by omega)))
    · rintro rfl; exact absurd lx (by decide)
    · rintro rfl; exact absurd lx (by decide)
  refine ⟨t,u,follow_run r0 (e.trans w),r0,inst,⟨c,k,link,?_,?_,?_,retry,?_,?_,unchanged,?_⟩,?_,?_,?_⟩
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
  · intro k hk
    have bk := hk.bounds
    have ek : (0x70018 + k).toNat = 0x70018 + k.toNat := by
      rw [BitVec.toNat_add, show (0x70018 : Word).toNat = 0x70018 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have ek8 : (8192 + k).toNat = 8192 + k.toNat := by
      rw [BitVec.toNat_add, show (8192 : Word).toNat = 8192 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have uw : ¬Row2.Written (8*2^height.value.toNat) (8192 + k) :=
      not_written hi _ (by rw [ek8]; omega) (by rw [ek8]; omega)
    exact (keep _ (by omega) (by omega)).trans
      ((copies.field k hk).trans (copies.other _ uw).symm)
  · intro i hi k hk
    have bk := hk.bounds
    have d1 : (Row2.dst .siblings i).toNat = 0x70060 + 24 * i := by
      show (BitVec.ofNat 64 (0x70060 + 24 * i)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ek : (Row2.dst .siblings i + k).toNat = 0x70060 + 24 * i + k.toNat := by
      rw [BitVec.toNat_add, d1, Nat.mod_eq_of_lt (by omega)]
    have s1 : (Row2.src 8288 i).toNat = 8288 + 32 * i := by
      show (BitVec.ofNat 64 (8288 + 32 * i)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have es : (Row2.src 8288 i + k).toNat = 8288 + 32 * i + k.toNat := by
      rw [BitVec.toNat_add, s1, Nat.mod_eq_of_lt (by omega)]
    have uw : ¬Row2.Written (8*2^height.value.toNat) (Row2.src 8288 i + k) :=
      not_written hi6 _ (by rw [es]; omega) (by rw [es]; omega)
    exact (keep _ (by omega) (by omega)).trans
      ((copies.sibling i hi k hk).trans (copies.other _ uw).symm)

/-- The three words of the guard at the seek are the words of the state at the end of the ring copy. -/
theorem guard_triple {t z : MachineState}
    (h : ∀ k, Row2.Lane k → t.getMem (0x70018 + k) = z.getMem (8192 + k)) :
    PackValue.triple t.mem 1 = z.getMem (8192 + 16) ++ (z.getMem (8192 + 8) ++ z.getMem 8192) := by
  have read : PackValue.triple t.mem 1 =
      t.getMem (PackValue.addr 1 + 16) ++
        (t.getMem (PackValue.addr 1 + 8) ++ t.getMem (PackValue.addr 1)) := rfl
  have a1 : PackValue.addr 1 = 0x70018 := rfl
  have h0 : t.getMem 0x70018 = z.getMem 8192 := by simpa using h 0 (Or.inl rfl)
  rw [read, a1, h 16 (Or.inr (Or.inr rfl)), h 8 (Or.inr (Or.inl rfl)), h0]

/-- The three words of each sibling triple at the seek are the words of the state at the end of the ring copy. -/
theorem sibling_triple {t z : MachineState}
    (h : ∀ i, i < 44 → ∀ k, Row2.Lane k →
      t.getMem (Row2.dst .siblings i + k) = z.getMem (Row2.src 8288 i + k))
    {i : Nat} (hi : i < 44) :
    PackValue.triple t.mem (4 + i) = z.getMem (Row2.src 8288 i + 16) ++
      (z.getMem (Row2.src 8288 i + 8) ++ z.getMem (Row2.src 8288 i)) := by
  have read : PackValue.triple t.mem (4 + i) =
      t.getMem (PackValue.addr (4 + i) + 16) ++
        (t.getMem (PackValue.addr (4 + i) + 8) ++ t.getMem (PackValue.addr (4 + i))) := rfl
  have a1 : PackValue.addr (4 + i) = Row2.dst .siblings i := by
    unfold PackValue.addr Row2.dst Row2.word
    congr 1
    omega
  have h0 : t.getMem (Row2.dst .siblings i) = z.getMem (Row2.src 8288 i) := by
    simpa using h i hi 0 (Or.inl rfl)
  rw [read, a1, h i hi 16 (Or.inr (Or.inr rfl)), h i hi 8 (Or.inr (Or.inl rfl)), h0]

#print axioms to_seek_fields
#print axioms guard_triple
#print axioms sibling_triple
end Stores.Menu
end Alias29.U2752.Signer.Scan
