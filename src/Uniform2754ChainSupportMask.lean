import Uniform2754ChainCompactFullAddress

/-! Only the presence bit of a stored tag matters for successor coverage.
There are five patterns, at each cap n = 2,...,9. The finite check below
verifies every bit we use against the arithmetic predicate Live, including
the separate high addresses. The page replay compares the stored tags
against the same masks. -/
namespace Uniform2754.ChainCompact.Coverage
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 200000

def family (u b : ℕ) :=
  if b=1 then 1 else if b=2 then (if u=64 then 3 else 2)
  else if b=3 ∧ u≠64 then 4 else 5

def level (f : ℕ) := if f=1 then 1 else if f≤3 then 2 else 3

/-- The lower and upper address spaces have respective caps n and n-1.
The first two depths only use the lower space. -/
def width (n f : ℕ) :=
  if f=1 then (n+3).choose 3 else
  (n+4).choose 4 + if f≤3 then 0 else (n+3).choose 4

def Live (f : ℕ) (s : Mix.State) (high : Bool) : Prop :=
  1 ≤ s.k+s.y ∧ s.k+s.y ≤ 8 ∧
  (f=1 → s.k+s.x+s.y ≤ 8) ∧
  (f=2 → s.k+s.y=1 → s.k+s.x+s.y+s.h ≤ 8) ∧
  (f=3 → s.k+s.y=1 → s.x=0 → s.k+s.x+s.y+s.h ≤ 8) ∧
  (f=4 → s.k+s.y=1 → s.x=0 → s.h+(if high then 1 else 0) ≤ 7)

instance (f : ℕ) (s : Mix.State) (high : Bool) : Decidable (Live f s high) := by
  unfold Live
  infer_instance

/-- Bit i describes the endpoint with address i in this family. -/
def mask : ℕ → ℕ → ℕ
  | 2, 1 => 0x3d6
  | 2, 2 => 0x7d38
  | 2, 3 => 0x7d38
  | 2, 4 => 0xa7d38
  | 2, 5 => 0xa7d38
  | 3, 1 => 0xffd6e
  | 3, 2 => 0x7fff4e3f0
  | 3, 3 => 0x7fff4e3f0
  | 3, 4 => 0x3e9c7fff4e3f0
  | 3, 5 => 0x3e9c7fff4e3f0
  | 4, 1 => 0x7ffffadde
  | 4, 2 => 0x3ffffffffa71f87fe0
  | 4, 3 => 0x3ffffffffa71f87fe0
  | 4, 4 => 0x1fffd38fc3ffffffffa71f87fe0
  | 4, 5 => 0x1fffd38fc3ffffffffa71f87fe0
  | 5, 1 => 0xffffffffeb77be
  | 5, 2 => 0x3fffffffffffffffff4e3f0ffc1fffc0
  | 5, 3 => 0x3fffffffffffffffff4e3f0ffc1fffc0
  | 5, 4 => 0xffffffffe9c7e1ff83fffffffffffffffff4e3f0ffc1fffc0
  | 5, 5 => 0xffffffffe9c7e1ff83fffffffffffffffff4e3f0ffc1fffc0
  | 6, 1 => 0xffffffffffffff5bbdf7e
  | 6, 2 => 0x3fffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80
  | 6, 3 => 0x3fffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80
  | 6, 4 => 0xfffffffffffffffffd38fc3ff07fff03fffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80
  | 6, 5 => 0xfffffffffffffffffd38fc3ff07fff03fffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80
  | 7, 1 => 0xfffffffffffffffffffff5bbdf7efe
  | 7, 2 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80fffffff00
  | 7, 3 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80fffffff00
  | 7, 4 => 0xfffffffffffffffffffffffffffffffd38fc3ff07fff03ffffe03ffffffffffffffffffffffffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80fffffff00
  | 7, 5 => 0xfffffffffffffffffffffffffffffffd38fc3ff07fff03ffffe03ffffffffffffffffffffffffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80fffffff00
  | 8, 1 => 0x1fffffffffffffffffffffffffffffeb77befdfdfe
  | 8, 2 => 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9c7e1ff83fff81fffff01ffffffe01ffffffffe00
  | 8, 3 => 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9c7e1ff83fff81fffff01ffffffe01ffffffffe00
  | 8, 4 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffa71f87fe0fffe07ffffc07ffffff807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9c7e1ff83fff81fffff01ffffffe01ffffffffe00
  | 8, 5 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffa71f87fe0fffe07ffffc07ffffff807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9c7e1ff83fff81fffff01ffffffe01ffffffffe00
  | 9, 1 => 0x12cb72dde5bbdf2ddefbf2ddefbf7f2ddefbf7f7f84ce79f3f3f9fe
  | 9, 2 => 0x2fdfffdfffffff7fffffffffffdffffffffffffffffffefffffffffffffffffffffffffffeffffffffebdfefffbffffbffffff7fffffffefeffffffffeff0a3b0fdc1ffbc0fffef80fffffbf00fffffff7f003ffffffffbfc00
  | 9, 3 => 0x2fdfffdfffffff7fffffffffffdffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffeff4e3f0ffc1fffc0fffff80fffffff00fffffffff003ffffffffbfc00
  | 9, 4 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f4e3f0ffc1fffc0fffff80fffffff00fffffff7f002fdfffdfffffff7fffffffffffdffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffeffffffffeff4e3f0ffc1fffc0fffff80fffffff00fffffffff003ffffffffbfc00
  | 9, 5 => 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4e3f0ffc1fffc0fffff80fffffff00fffffffff002fdfffdfffffff7fffffffffffdffffffffffffffffffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffefffffffffff4e3f0ffc1fffc0fffff80fffffff00fffffffff003ffffffffffc00
  | _, _ => 0

def flag (n f i : ℕ) := (mask n f >>> i) % 2 == 1

def matchesAt (n f : ℕ) (s : Mix.State) (high : Bool) :=
  let i := Full.Address.addr n (level f) s high
  decide (i < width n f) && (flag n f i == decide (Live f s high))

def matchesMask (n f : ℕ) :=
  (List.range (n+1)).all fun k =>
    (List.range (n-k+1)).all fun x =>
      (List.range (n-k-x+1)).all fun y =>
        (List.range (n-k-x-y+1)).all fun h =>
          let s : Mix.State := ⟨k,x,y,h,0⟩
          matchesAt n f s false &&
            (if 3 < f ∧ k+x+y+h<n then matchesAt n f s true else true)

def familyCheck (f : ℕ) := (List.range 8).all fun j => matchesMask (j+2) f

theorem mask1 : familyCheck 1 = true := by decide +kernel
theorem mask2 : familyCheck 2 = true := by decide +kernel
theorem mask3 : familyCheck 3 = true := by decide +kernel
theorem mask4 : familyCheck 4 = true := by decide +kernel
theorem mask5 : familyCheck 5 = true := by decide +kernel

theorem match_state (n f : ℕ) (s : Mix.State) (high : Bool)
    (hn : 2 ≤ n) (hn' : n ≤ 9) (hf : 1 ≤ f) (hf' : f ≤ 5)
    (hs : s.k+s.x+s.y+s.h ≤ n)
    (hi : high = true → 3 < f ∧ s.k+s.x+s.y+s.h < n) :
    matchesAt n f s high = true := by
  have all : familyCheck f = true := by
    interval_cases f
    · exact mask1
    · exact mask2
    · exact mask3
    · exact mask4
    · exact mask5
  have a : matchesMask n f = true := by
    have e := List.all_eq_true.mp all (n-2) (List.mem_range.mpr (by omega))
    rwa [show n-2+2=n by omega] at e
  have b := List.all_eq_true.mp a s.k (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b s.x (List.mem_range.mpr (by omega))
  have d := List.all_eq_true.mp c s.y (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp d s.h (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at e
  cases high
  · exact e.1
  have g := e.2
  rw [if_pos (hi rfl)] at g
  exact g

def scan (get : ℕ → ℕ) (n f : ℕ) :=
  (List.range (width n f)).all fun i => flag n f i == decide (2^52 ≤ get i)

/-- At a valid endpoint the per-address scan is equivalent to Live. -/
theorem scanned (p : Page.Store) (q u b : ℕ) (s : Mix.State) (high : Bool)
    (ok : scan (p.tags b) (Page.cap q) (family u b) = true)
    (hq : 2 ≤ q) (hb : 1 ≤ b) (hs : s.k+s.x+s.y+s.h ≤ Page.cap q)
    (hi : high = true → 3 ≤ b ∧ s.k+s.x+s.y+s.h < Page.cap q) :
    Page.present p q b s high ↔ Live (family u b) s high := by
  have hn : 2 ≤ Page.cap q := by unfold Page.cap; omega
  have hn' : Page.cap q ≤ 9 := min_le_left _ _
  have hf : 1 ≤ family u b ∧ family u b ≤ 5 ∧ (3 < family u b ↔ 3 ≤ b) := by
    unfold family
    split_ifs <;> omega
  have v := match_state _ _ s high hn hn' hf.1 hf.2.1 hs
    (fun h => ⟨hf.2.2.mpr (hi h).1,(hi h).2⟩)
  have addr : Full.Address.addr (Page.cap q) (level (family u b)) s high =
      Page.address q b s high := by
    rw [Full.Address.addr_eq]
    have cap : Page.cap (Page.cap q) = Page.cap q := min_eq_right hn'
    by_cases h1 : b=1
    · subst b
      simp [Page.address,cap,level,family]
    by_cases h2 : b=2
    · subst b
      by_cases hu : u=64 <;> simp [Page.address,cap,level,family,hu]
    have lev : level (family u b) = 3 := by
      unfold level family
      split_ifs <;> omega
    simp [Page.address,cap,lev,show b≠0 by omega,h1,show 3≤b by omega]
  simp only [matchesAt,addr,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  have e := List.all_eq_true.mp ok (Page.address q b s high) (List.mem_range.mpr v.1)
  have eq := (beq_iff_eq.mp e).symm.trans v.2
  unfold Page.present Page.code
  exact ⟨fun h => of_decide_eq_true (eq.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (eq.trans (decide_eq_true h))⟩

#print axioms scanned
end Uniform2754.ChainCompact.Coverage
