"""Repack the reference RV64 words, derive section slices and emit their proof templates."""
import sys, json
from pathlib import Path
folder=Path(sys.argv[1])
def image(name):
    words=(folder/(name+'.txt')).read_text().split()
    return '0x'+''.join(reversed(words))
Path('Alias29Images.lean').write_text('''import ShrincsGolf.Statements
import Alias29Alphabet
/-! Private Alias29 image assembly. The base RV64 routines are adapted from
ShrincsGolfCandidate.Match.Machine.Img, ImgKeygen and ImgSign (2756).
Modified constants, digest and rank selection, retry scan, ring computation,
wire length and canonical top group check. -/
namespace Alias29.Images
open ShrincsGolf ShrincsGolf.Riscv
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
def unpack (w n a : Nat) : List (BitVec w) := List.ofFn fun i : Fin n => BitVec.ofNat w (a >>> (w*i.val))
theorem unpack_len (w n a : Nat) : (unpack w n a).length = n := List.length_ofFn

def lutWord (i : Nat) := 128*(i%39)+79872*(i/39)
def lut : List Byte := List.ofFn fun j : Fin 21060 =>
  (BitVec.ofNat 32 (lutWord (j.val/4))).extractLsb' (8*(j.val%4)) 8
def alphabet : List Byte := unpack 8 510 Alias29.Alphabet.top ++ unpack 8 510 Alias29.Alphabet.second ++ unpack 8 2890 Alias29.Alphabet.middle ++ unpack 8 4050 Alias29.Alphabet.last ++ unpack 8 510 Alias29.Alphabet.guard
def ms := unpack 8 4480 '''+image('ms')+'''
def ro := unpack 8 1424 '''+image('ro')+'''
def top := unpack 8 128 '''+image('top')+'''
def common : List Byte := alphabet ++ List.replicate 1754 0#8
def signData : List Byte := lut ++ List.replicate 3516 0#8 ++ common ++ ms ++ List.replicate 256 0#8 ++ ro
def verifyData : List Byte := common ++ List.replicate 4736 0#8 ++ ro
def keygenData : List Byte := top ++ (ms.drop 1920).take 640
namespace Keygen
abbrev PC_CODE_kg_start : BitVec 64 := 0x1000#64
abbrev PC_CODE_kg_patch_tail : BitVec 64 := 0x1088#64
abbrev PC_CODE_ms_go : BitVec 64 := 0x1098#64
abbrev PC_CODE_ms_search : BitVec 64 := 0x10d8#64
abbrev PC_CODE_ms_base : BitVec 64 := 0x167c#64
abbrev PC_CODE_ms_kids : BitVec 64 := 0x1690#64
abbrev PC_CODE_ms_hjoin : BitVec 64 := 0x16cc#64
abbrev PC_CODE_ms_htip : BitVec 64 := 0x1708#64
abbrev PC_CODE_ms_append : BitVec 64 := 0x1768#64
abbrev PC_CODE_ms_link : BitVec 64 := 0x17a0#64
abbrev PC_CODE_ms_mark : BitVec 64 := 0x1824#64
abbrev PC_CODE_ms_twins : BitVec 64 := 0x1894#64
abbrev PC_CODE_ms_pair : BitVec 64 := 0x19cc#64
abbrev PC_CODE_ms_next_pair : BitVec 64 := 0x19f4#64
abbrev PC_CODE_ms_read : BitVec 64 := 0x1a3c#64
abbrev PC_CODE_kg_prefix : BitVec 64 := 0x1ab4#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x1ae4#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x1b18#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1b68#64
abbrev PC_CODE_kg_rodec : BitVec 64 := 0x1c1c#64
abbrev PC_CODE_mulmod : BitVec 64 := 0x1c70#64
abbrev PC_CODE_coefs : BitVec 64 := 0x1d38#64
abbrev PC_CODE_poly_at : BitVec 64 := 0x1e78#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x1ecc#64
abbrev PC_CODE_ht_leaf : BitVec 64 := 0x1ee8#64
abbrev PC_CODE_ht_tree : BitVec 64 := 0x209c#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x21f8#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x2214#64
abbrev PC_CODE_KG_fold_go : BitVec 64 := 0x2350#64
abbrev PC_CODE_KG_dbl : BitVec 64 := 0x2354#64
abbrev PC_CODE_kg_root : BitVec 64 := 0x23e4#64
def code := unpack 32 1357 '''+image('Keygen')+'''
def image : Image := ⟨code, keygenData⟩
theorem facts : image.byteSize = 6196 ∧ dataBase image = 16776448 := by
    simp only [Image.byteSize, dataBase, image, code, keygenData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Keygen
namespace Sign
abbrev PC_CODE_sg_start : BitVec 64 := 0x1000#64
abbrev PC_hot_entry : BitVec 64 := 0x11b8#64
abbrev PC_hot_answer : BitVec 64 := 0x11e8#64
abbrev PC_hot_box3 : BitVec 64 := 0x1298#64
abbrev PC_hot_box2 : BitVec 64 := 0x12a8#64
abbrev PC_hot_box1 : BitVec 64 := 0x12b8#64
abbrev PC_hot_box0 : BitVec 64 := 0x12c8#64
abbrev PC_hot_row : BitVec 64 := 0x12d8#64
abbrev PC_hot_high : BitVec 64 := 0x12f0#64
abbrev PC_hot_ok : BitVec 64 := 0x12f4#64
abbrev PC_hot_skip : BitVec 64 := 0x1344#64
abbrev PC_hot_fail : BitVec 64 := 0x1350#64
abbrev PC_hot_live : BitVec 64 := 0x1354#64
abbrev PC_CODE_SG_ms_far : BitVec 64 := 0x1470#64
abbrev PC_CODE_ms_go : BitVec 64 := 0x1480#64
abbrev PC_CODE_ms_search : BitVec 64 := 0x14c0#64
abbrev PC_CODE_ms_base : BitVec 64 := 0x1a64#64
abbrev PC_CODE_ms_kids : BitVec 64 := 0x1a78#64
abbrev PC_CODE_ms_hjoin : BitVec 64 := 0x1ab4#64
abbrev PC_CODE_ms_htip : BitVec 64 := 0x1af0#64
abbrev PC_CODE_ms_append : BitVec 64 := 0x1b50#64
abbrev PC_CODE_ms_link : BitVec 64 := 0x1b88#64
abbrev PC_CODE_ms_mark : BitVec 64 := 0x1c0c#64
abbrev PC_CODE_ms_twins : BitVec 64 := 0x1c7c#64
abbrev PC_CODE_ms_pair : BitVec 64 := 0x1db4#64
abbrev PC_CODE_ms_next_pair : BitVec 64 := 0x1ddc#64
abbrev PC_CODE_ms_read : BitVec 64 := 0x1e24#64
abbrev PC_CODE_hout_node_c1 : BitVec 64 := 0x1e9c#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x1ecc#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x1f00#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1f50#64
abbrev PC_CODE_sg_mt_pad : BitVec 64 := 0x2004#64
abbrev PC_CODE_mulmod : BitVec 64 := 0x2058#64
abbrev PC_CODE_coefs : BitVec 64 := 0x2120#64
abbrev PC_CODE_poly_at : BitVec 64 := 0x2260#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x22b4#64
abbrev PC_CODE_SG_ht_leaf : BitVec 64 := 0x22d0#64
abbrev PC_CODE_ht_tree : BitVec 64 := 0x2484#64
abbrev PC_CODE_sg_ro_pad : BitVec 64 := 0x25e0#64
abbrev PC_CODE_divmod_128_64 : BitVec 64 := 0x2644#64
abbrev PC_CODE_check_hmsg : BitVec 64 := 0x268c#64
abbrev PC_dh_box3 : BitVec 64 := 0x2790#64
abbrev PC_dh_box2 : BitVec 64 := 0x27a4#64
abbrev PC_dh_box1 : BitVec 64 := 0x27b8#64
abbrev PC_dh_box0 : BitVec 64 := 0x27cc#64
abbrev PC_dh_done : BitVec 64 := 0x27e0#64
abbrev PC_dh_bad : BitVec 64 := 0x27fc#64
abbrev PC_CODE_decode_hmsg_fields : BitVec 64 := 0x2804#64
abbrev PC_CODE_build_dp0_only : BitVec 64 := 0x2c70#64
abbrev PC_CODE_unrank_wots : BitVec 64 := 0x2d2c#64
abbrev PC_CODE_unrank_half : BitVec 64 := 0x2e00#64
abbrev PC_CODE_store_le_bytes : BitVec 64 := 0x2e3c#64
abbrev PC_CODE_muladd_limbs32 : BitVec 64 := 0x2e54#64
abbrev PC_CODE_bgs_sign : BitVec 64 := 0x2e90#64
abbrev PC_ring_forward : BitVec 64 := 0x2f18#64
abbrev PC_ring_yok : BitVec 64 := 0x2f34#64
abbrev PC_ring_xok : BitVec 64 := 0x2f3c#64
abbrev PC_ring_row : BitVec 64 := 0x2f8c#64
abbrev PC_ring_short : BitVec 64 := 0x2fa8#64
abbrev PC_ring_site : BitVec 64 := 0x2ffc#64
abbrev PC_ring_binary : BitVec 64 := 0x306c#64
abbrev PC_ring_left : BitVec 64 := 0x3078#64
abbrev PC_ring_right : BitVec 64 := 0x3084#64
abbrev PC_ring_single : BitVec 64 := 0x3130#64
abbrev PC_ring_capture : BitVec 64 := 0x3194#64
abbrev PC_ring_no_sib : BitVec 64 := 0x31a4#64
abbrev PC_ring_no_guard : BitVec 64 := 0x31b8#64
abbrev PC_CODE_sg_pad : BitVec 64 := 0x32c8#64
abbrev PC_CODE_restore : BitVec 64 := 0x33b8#64
abbrev PC_CODE_ht_open3 : BitVec 64 := 0x33f4#64
abbrev PC_CODE_open_pad : BitVec 64 := 0x3418#64
abbrev PC_CODE_ht_sign : BitVec 64 := 0x34a8#64
abbrev PC_CODE_hs_path : BitVec 64 := 0x387c#64
abbrev PC_CODE_hs_pad : BitVec 64 := 0x38d8#64
abbrev PC_CODE_pack_sig : BitVec 64 := 0x38ec#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x3cb4#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x3cd0#64
abbrev PC_CODE_SG_fold_go : BitVec 64 := 0x3e0c#64
abbrev PC_CODE_salt_tail : BitVec 64 := 0x3e10#64
abbrev PC_CODE_u1_offers : BitVec 64 := 0x3e44#64
abbrev PC_CODE_u_stop : BitVec 64 := 0x3ef0#64
abbrev PC_CODE_u_offer : BitVec 64 := 0x3f38#64
abbrev PC_CODE_u_word : BitVec 64 := 0x3fc0#64
abbrev PC_CODE_u_hit : BitVec 64 := 0x402c#64
abbrev PC_CODE_u2_root : BitVec 64 := 0x408c#64
abbrev PC_CODE_hs_again : BitVec 64 := 0x4198#64
abbrev PC_CODE_hs_pre0 : BitVec 64 := 0x41f4#64
abbrev PC_CODE_fold_ok : BitVec 64 := 0x42d0#64
abbrev PC_CODE_SG_dbl : BitVec 64 := 0x433c#64
def code := unpack 32 3322 '''+image('Sign')+'''
def image : Image := ⟨code, signData⟩
theorem facts : image.byteSize = 54248 ∧ dataBase image = 16736256 := by
    simp only [Image.byteSize, dataBase, image, code, signData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Sign
namespace Verify
abbrev PC_CODE_vf_start : BitVec 64 := 0x1000#64
abbrev PC_CODE_hout_node_c1 : BitVec 64 := 0x1190#64
abbrev PC_CODE_hout_nodem : BitVec 64 := 0x11c0#64
abbrev PC_CODE_hash_merge_m : BitVec 64 := 0x11f4#64
abbrev PC_CODE_run_chain : BitVec 64 := 0x1244#64
abbrev PC_CODE_leaf_pos : BitVec 64 := 0x12f8#64
abbrev PC_CODE_divmod_144_nhtx : BitVec 64 := 0x1314#64
abbrev PC_CODE_divmod_128_64 : BitVec 64 := 0x1378#64
abbrev PC_CODE_check_hmsg : BitVec 64 := 0x13c0#64
abbrev PC_dh_box3 : BitVec 64 := 0x14c4#64
abbrev PC_dh_box2 : BitVec 64 := 0x14d8#64
abbrev PC_dh_box1 : BitVec 64 := 0x14ec#64
abbrev PC_dh_box0 : BitVec 64 := 0x1500#64
abbrev PC_dh_done : BitVec 64 := 0x1514#64
abbrev PC_dh_bad : BitVec 64 := 0x1530#64
abbrev PC_CODE_decode_hmsg_fields : BitVec 64 := 0x1538#64
abbrev PC_CODE_build_dp0_only : BitVec 64 := 0x19a4#64
abbrev PC_CODE_unrank_wots : BitVec 64 := 0x1a60#64
abbrev PC_CODE_unrank_half : BitVec 64 := 0x1b34#64
abbrev PC_CODE_load_le_bytes : BitVec 64 := 0x1b70#64
abbrev PC_CODE_load_le_15 : BitVec 64 := 0x1b9c#64
abbrev PC_CODE_divmod_limbs32 : BitVec 64 := 0x1c48#64
abbrev PC_CODE_unpack_sig : BitVec 64 := 0x1c88#64
abbrev PC_CODE_bgs_verify : BitVec 64 := 0x1f30#64
abbrev PC_ring_forward : BitVec 64 := 0x1f90#64
abbrev PC_ring_yok : BitVec 64 := 0x1fac#64
abbrev PC_ring_xok : BitVec 64 := 0x1fb4#64
abbrev PC_ring_verify_row : BitVec 64 := 0x2038#64
abbrev PC_ring_own_single : BitVec 64 := 0x20d4#64
abbrev PC_ring_vregular : BitVec 64 := 0x20e0#64
abbrev PC_ring_sib_single : BitVec 64 := 0x2180#64
abbrev PC_ring_pair : BitVec 64 := 0x21e4#64
abbrev PC_ring_ordered : BitVec 64 := 0x2210#64
abbrev PC_CODE_ht_verify : BitVec 64 := 0x238c#64
abbrev PC_CODE_path_slots : BitVec 64 := 0x275c#64
abbrev PC_CODE_fold_buf : BitVec 64 := 0x2844#64
abbrev PC_CODE_run_fold : BitVec 64 := 0x2860#64
abbrev PC_CODE_fold_go : BitVec 64 := 0x299c#64
abbrev PC_CODE_fold_ok_pad : BitVec 64 := 0x29a0#64
abbrev PC_CODE_spare_bit : BitVec 64 := 0x29c0#64
abbrev PC_CODE_fold_ok : BitVec 64 := 0x29d8#64
abbrev PC_CODE_dbl_stub : BitVec 64 := 0x2a44#64
abbrev PC_CODE_vf_root : BitVec 64 := 0x2ae0#64
abbrev PC_CODE_vf_packed : BitVec 64 := 0x2aec#64
abbrev PC_CODE_vf_join : BitVec 64 := 0x2c38#64
abbrev PC_vf_top_ok : BitVec 64 := 0x2cbc#64
def code := unpack 32 1843 '''+image('Verify')+'''
def image : Image := ⟨code, verifyData⟩
theorem facts : image.byteSize = 23756 ∧ dataBase image = 16760832 := by
    simp only [Image.byteSize, dataBase, image, code, verifyData, top, lut, common, alphabet, ms, ro, unpack_len, List.length_ofFn, List.length_append, List.length_replicate, List.length_take, List.length_drop]
    decide
end Verify
def images : Program → Image
  | .keygen => Keygen.image
  | .sign => Sign.image
  | .verify => Verify.image

def candidate : Submission := {
  sizes := { signature := 2755 },
  layout := { message := 48, secretKey := 0, publicKey := 32, signature := 80 },
  image := images }

theorem sizes : (candidate.image .keygen).byteSize + (candidate.image .sign).byteSize +
    (candidate.image .verify).byteSize = 84200 := by
  simp only [candidate, images, Keygen.facts.1, Sign.facts.1, Verify.facts.1]
theorem admission : candidate.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p <;> simp only [candidate, images, Image.Valid, LayoutValid, Keygen.facts.1, Sign.facts.1, Verify.facts.1,
    Keygen.facts.2, Sign.facts.2, Verify.facts.2] <;> decide
#print axioms admission
#print axioms sizes
end Alias29.Images
''')
def section(name, start, count):
    data=image(name)[2:]
    return '0x'+data[len(data)-8*(start+count):len(data)-8*start]
text='''import Alias29Window
namespace Alias29.Images.Sections
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 120000
'''
parts = {}
proofs = []
seen = set()
for line in (folder / 'sections.txt').read_text().splitlines():
    name,size,lo,n,label = line.split()
    tag = name.lower()
    word = section(name,int(lo),int(n))
    assert parts.setdefault(label,word) == word
    if name not in seen:
        seen.add(name)
        proofs.append(f'''def packed{name} : Nat := {image(name)}
theorem {tag}Code : {name}.image.code = unpack 32 {size} packed{name} := by
  simp only [{name}.image,{name}.code,packed{name}]
''')
    proofs.append(f'''theorem {tag}_{label}_at : CodeAt {name}.image {name}.PC_{label} (unpack 32 {n} {label}) :=
  sectionAt {name}.image {name}.PC_{label} packed{name} {size} {lo} {n} {label}
    {tag}Code rfl (by decide) (by decide) (by decide +kernel)
''')
text += ''.join(f'def {label} : Nat := {word}\n' for label,word in parts.items())
Path('Alias29Sections.lean').write_text(text+''.join(proofs)+'''#print axioms sign_CODE_check_hmsg_at
#print axioms verify_CODE_check_hmsg_at
end Alias29.Images.Sections
''')
text='''import Alias29Fetch
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

theorem choose (s : MachineState) (op : CmpOp) (x y : E) (a b : Word) :
    (E.ite op x y (.c a) (.c b)).eval s = a ∨ (E.ite op x y (.c a) (.c b)).eval s = b := by
  simp only [E.eval]
  split <;> simp

def packed := '''+image('Sign')+'''
'''
for j,line in enumerate((folder / 'blocks.txt').read_text().splitlines()):
    start,n,*targets=map(int,line.split())
    if j == 6:
        text+='''abbrev p6 := 0x1240#64
def c6 := window packed 144 1
theorem at6 : CodeAt Sign.image p6 c6 :=
  codeWindow Sign.image p6 packed 3322 144 1 (by simp only [Sign.image, Sign.code, packed]) rfl (by decide) (by decide)

def load6 (s : MachineState) :=
  (s.setReg .x6 ((s.getWord32 (s.getReg .x6)).zeroExtend 64)).setPC (s.pc+4)
theorem run6 (s : MachineState) (hp : s.pc = p6) (ho : accessValid (s.getReg .x6) 4 = true) :
    Steps Sign.image s 1 1 (load6 s) := by
  have h : CodeAt Sign.image p6 [0x00036303#32] := at6
  have d : fetch Sign.image s = some (.base (.LWU .x6 .x6 0)) := (h.fetch s hp).trans rfl
  refine Steps.step d ?_ (Steps.refl _)
  rw [classify_sound (m := .load .wu .x6 .x6 0) (by rfl)]
  rw [Micro.exec, show s.getReg .x6 + 0 = s.getReg .x6 from BitVec.add_zero _, LoadKind.width, if_pos ho]
  rfl
theorem j6 (s : MachineState) (hp : s.pc = p6) : (load6 s).pc = 4676#64 := by
  change s.pc + 4 = _
  rw [hp]
  rfl
'''
        continue
    steps = n - int(j==0)
    cycles = {4:14,5:23,7:15,14:7}.get(j,steps)
    text+=f'''abbrev p{j} := {hex(4096+4*start)}#64
def c{j} := window packed {start} {n}
theorem at{j} : CodeAt Sign.image p{j} c{j} :=
  codeWindow Sign.image p{j} packed 3322 {start} {n} (by simp only [Sign.image, Sign.code, packed]) rfl (by decide) (by decide)
shrincs_block b{j} := symRun {{}} c{j} p{j} {n+1}
theorem run{j} (s : MachineState) (hp : s.pc = p{j}) (ho : b{j}.res.obligs s) :
    Steps Sign.image s {steps} {cycles} (b{j}.res.toState s) :=
  symRun_sound b{j} at{j} s hp ho
'''
    if j == 0:
        text+='theorem call0 (s : MachineState) (ho : b0.res.obligs s) : fetch Sign.image (b0.res.toState s) = some (.base .ECALL) := symRun_ecall b0 at0 s ho rfl\n'
    else:
        goal=' ∨ '.join(f'(b{j}.res.toState s).pc = {v}#64' for v in targets)
        proof='rfl' if len(targets)==1 else 'by\n  rw [Result.toState_pc]\n  exact choose s _ _ _ _ _'
        text+=f'theorem j{j} (s : MachineState) : {goal} := {proof}\n'
Path('Alias29Blocks.lean').write_text(text+'''#print axioms run0
#print axioms run5
end Alias29.Images.Hot
''')
values=json.loads((folder/'moments.json').read_text())
values['ws']=list(map(tuple,values['ws']))
Path('Alias29Signing.lean').write_text('''import Alt131
import Alias29Cycles

/-! Exact rational Alias29 moment certificate. Generated by alias29_signing.py. -/
namespace Alias29.Signing
open Alt131
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 500000
def reserve : Nat := 979
def letters : List ℕ := [8,8,8,8,8,8,7,7,7]
def caps44 := [7,7,7,7,6,6,6,6] ++ letters.flatMap (List.replicate 4)
def build (u : ℕ) := u-2+u+((List.range 44).map (fun j => min (u*2^(j+1)) 2049 *
  (caps44.getD j 0+1))).sum + 2049*(11+13+22+3)
def FS (u : Nat) := build u + reserve

def fee (i : ℕ) := ([33024, 36375, 35769, 12478, 18038, 18890, 21637] : List ℕ).getD i 0
def hard (i : ℕ) := ([124152, 155688, 146200, 97508] : List ℕ).getD i 0
def ws : List (Nat × Nat × Nat × Nat × Nat) := '''+str(values['ws'])+'''
def ab : List Nat := '''+str(values['ab'])+'''
def U : List Nat := '''+str(values['U'])+'''
def rows : List Nat := [tree 3 + fee 3, FS 16 + 1 + fee 4, FS 32 + 1 + fee 5, FS 64 + 1 + fee 6, tree 0 + fee 0, tree 1 + fee 1, tree 2 + fee 2, opC,
  hard 3 + mF + 1, tree 0 + hard 0 + mT 0 + 1, tree 1 + hard 1 + mT 1 + 1, tree 2 + hard 2 + mT 2 + 1, sibC 0, sibC 1, sibC 2, FS 64 + 1 + hard 3]

theorem ws_ok : ws.all (fun x =>
  let d := x.2.2.2.1
  decide (0 < d ∧ 16*x.1*d ≤ (d*x.2.1 + x.2.2.1)*BUDGET_SIGN ∧
          2^x.2.2.1 * (10^12)^d ≤ x.2.2.2.2^d)) = true := by decide +kernel
theorem ws_n : ws.map (·.1) = rows ∧ ws.length = 16 := by decide +kernel
def z (i : Nat) : ℚ := let x := ws.getD i (0,0,0,1,0); (x.2.2.2.2 : ℚ) / 10^12 * 2^x.2.1
def Sr (l : Nat) : ℚ := SrN l / 10^10
/-- Offers to the message hash of layers 0 to 3 (`x z / y` in `MoU_le`). -/
theorem Sr_ok : ∀ l < 4, let x : ℚ := (KH * NS l : Nat) / 2^144; 0 < 1 - ZR * (1 - x) ∧ ZR * x ≤ Sr l * (1 - ZR * (1 - x)) ∧ x ≤ 1 := by decide +kernel
def sib : Nat → ℚ | 3 => 1 | l => z (12+l)
def zT (l : Nat) : ℚ := z (4+l)
/-- Most calls of a failed search below layer `l`: a few-time top (layer 0; its owners are in `z 1` to `z 3`), or a tree with its leaves. -/
def zC (l : Nat) : ℚ := z (8+l)
def f (l : Nat) : ℚ := sib l * zC l * pL l
def k (i : Nat) : ℚ := ab.getD i 0 / 10^10
def Uq (j : Nat) : ℚ := (U.getD j 0 : ℚ) / 10^6

def numer : Nat → Nat | 0 => 745 | 1 => 820 | _ => 828
def wt (i : ℕ) : ℚ := (npos i*numer i : Nat) / (29*Z : ℚ)
def avg := wt 0*z 1 + wt 1*z 2 + wt 2*z 3

theorem profile :
    tree 3 = 382369 ∧ tree 3 + 12511 + 3 + 380 = 395263 ∧
    build 16 = 782990 ∧ build 32 = 797621 ∧ build 64 = 812540 ∧
    (∀ i < 3, hard i = Cycles.hard i) ∧
    (∀ i < 3, Cycles.hard (4+i) ≤ hard 3) ∧
    (∀ i < 3, mT i = ([898520,1064219,1328199] : List ℕ).getD i 0) ∧
    mF = 722181 := by decide +kernel

theorem mass :
    Z1 = 4992 ∧ Z3 = 2160 ∧ 0 < acc ∧ acc < 1 ∧
    acc = (2^81*39*135*255^15*16773*4002 : ℚ)/2^256 ∧
    wt 0 + wt 1 + wt 2 = 1 ∧ wt 0 = 745/1044 ∧ wt 1 = 943/3393 ∧ wt 2 = 115/13572 ∧
    (∀ i < 3, numer i ≤ 29*36) ∧
    (∀ i < 2, 960*numer i + 32*numer (i+1) ≤ 29*6*Z1) := by decide +kernel

def fresh (u : ℚ) := Sr 0*(Sr 1*zT 0*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u)+f 1*u)+f 0*u
def reused (u : ℚ) := zC 0*(zC 1*(Sr 2*zT 1*(Sr 3*zT 2*zT 3+f 3*u)+f 2*u+sib 1*u)+sib 0*u)
def step (j : ℕ) (v u : ℚ) :=
  ZR*((1-acc)*v+acc*((j*(6/Z3) : ℚ)*v+avg*fresh u+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*reused u)))
def upper (j : ℕ) (v u : ℚ) :=
  ZR*((1-acc)*v+acc*((j*(6/Z3) : ℚ)*v+k 4*(k 0+k 1*u)+
    (j*(6/Z3)*(6/Z1)/512 : ℚ)*(z 15*(k 2+k 3*u))))

theorem affine : fresh 0 ≤ k 0 ∧ fresh 1 - fresh 0 ≤ k 1 ∧
    reused 0 ≤ k 2 ∧ reused 1 - reused 0 ≤ k 3 ∧ avg ≤ k 4 := by decide +kernel
theorem level : Uq 26 = 1 ∧ ∀ j < 26, upper j (Uq j) (Uq (j+1)) ≤ Uq j := by decide +kernel
theorem exact_level : ∀ j < 26, step j (Uq j) (Uq (j+1)) ≤ Uq j := by decide +kernel
theorem signs : (∀ l < 4, 1 ≤ Sr l ∧ 1 ≤ zT l ∧ 1 ≤ zC l ∧ 1 ≤ sib l ∧ 0 ≤ f l) ∧
    (∀ j ≤ 26, 1 ≤ Uq j) ∧ (∀ i < 5, 0 ≤ k i) ∧ (∀ s < 3, z (1+s) ≤ z 15) ∧
    1 ≤ ZR ∧ 0 ≤ avg ∧ 1 ≤ z 15 ∧ 1 ≤ z 0 := by decide +kernel
theorem denom : ∀ j : ℕ, j < 26 → 0 < (1/ZR : ℚ) - 1 + acc - acc*j*(6/Z3) := by decide +kernel
theorem zr_ok : 1 + 16*693147181/(3744996*10^9) + (16*693147181/(3744996*10^9))^2 ≤ ZR :=
  by decide +kernel
theorem moment_value : z 0*ZR*Uq 0 = 32767966484084926998746805743032161/500000000000000000000000000000 := by decide +kernel
theorem moment_lt : z 0*ZR*Uq 0 < 2^16 := by decide +kernel
#print axioms ws_ok
#print axioms profile
#print axioms exact_level
#print axioms moment_lt
end Alias29.Signing
''')
