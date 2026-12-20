import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,31⟩
def factors := Factors.ofNum 4261 5115 4417

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨45,65538,0xd5d4b54e5b0416000d5d573b1cf702fa0000000000000000000d72f6e9916b72ae00d73202a51bade400000000000000000000d75229830fc179500d765f9588c87bc600d910f6c8327c14600d509414173b2f8f00d96c5a3601afbb900d562350b955caf800d9e5dd711fdccfc00d5d5f567aca652c00db432cd30f9ca0c00d733a57cb14bb8100dba654c38cfcfbd00d7721959b8a14c800dbc58fc0c2ab9d200d310b080ebce56a0000000000000000000d71fcd84375b77000d7204464a094d620000000000000000000d774592f2cc8bf400d777916fef3b9980000000000000000000d79d653df2f7efb00d7b622d7dc38c5900d573e4afc25ab7800d545f3cdf8f242700d5f05c0644ee16e00d5b32871f2f854800d74aceb16eb5ec200d7209562066c1ba00d7b77d974a6c97e00d7799c7a86e221600d91d48e65a5506900d7c5470f52faf1b00d91f09c7cfc6d8400d324624f71121ec⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨58,65538,0xd739124acbcc597000000000000000000000000000000000000d71a0c644fed17e000000000000000000000000000000000000d51de3efa820bca00db35a478e5e91b400d71cb11c720b2e700db50f5e522f9e8200d733dbec67b2f2d00db60e0884e580bf00d73a080c3c8822500db57a75893e7f4b00d71e5ecdbbb8dea00db11fcfda589abf00d548f0b7766c3d100d74bf2691a0f79f00cf97b357018f1e4000000000000000000000000000000000000d7806d5d22a3abf000000000000000000000000000000000000d759e1c74d9049e000000000000000000000000000000000000d55ae9c0f985ead00d7aaeb8a7c8a77300d75dda8629f77b800d7d1324592fc36b00d77a3d91bc1812a00d7e7e6b0de3d92400d781a042231b2c500d7dc3b3e9af8d5600d75f4771535d52800d77af1f6df1df7d00d590ac46bcf3d3c00d3b541de858db1a00cfe39d2ef6c43ea⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨164,68778,0xd7c8deb481ddeb300d7642cd5a71b55600d7aa36ef0bfbf1100d74694841db924700d773946a7ae525100d70e276061ea1fe00d72303c14223fe000d57a21f27f4041d00d5618da9fef4d3c00d33f761461f053b00d1285966abcddd800cbb36092cf0dcae⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨348,75666,0xd50a9de5a241cf100d50f65892df4c7c00d512892fd5c1f7d00d31620967e92f6300d330dcc94ca5cd600d3401884695d1c500cd0d91ff4601f2800cf3cfd40d03565200cf9fe1799bc68b600db131731b8204d800d5d21261da5088000d9cd9f95bdbe20600d57f637190c57e600d9636b2445ff03e00d514acb57a5572800d7e0537ea6fae3f00d349c325896c79400d5e1eecbabc569f00cfdc6736a853b4100cfd81f3d3268c0500c73bc0e90e604e300d508b674b1f300300d50d7e183da5f8f00d510a1bee57329000d31396fd7c3310700d32e53304a45e7a00d33d8eeb66fd36800cd038675469116300cf37f77bd07cf6f00cf9adbb49c0e1d300d7816b35494e7bc00d5cf18df3e17f8000d74493d940f350d00d57ce86cb843bd300d5f53b304591a8f00d512c5448a06a3a00d5542a0944b7a8700d347398c870c93600d3565570b14fa2500cfd76171a89b45d00cd392c357b3ad9e00c729c75bf99d1b5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨511,80579,0xd1d2fa291c84d6500d1daf754d8a43890000000000000000000cfc3009d13070ad00cfeb2264c096e4b0000000000000000000c9b7430324e759600cbb060655c4f58f00d91d0f587b4380c00d3d7daba93d4a7800d7c030a7c2d3b1100d36a8a6a2dd54d600d74037885648ba200d1e07d2f733e53600d58e327f28105a000d102ca4c4cfd07e00d3666c2b43f5eb400cd2ddabae1862f900cbbc8aee84bde5800c38cf076c7bbf3a0000000000000000000d1cb5cb2311acb000d1d34e9848c07520000000000000000000cfb8fc43d2e633700cfe0e9f7640e1260000000000000000000c9913131744696600cb9bcb7290c761000d5911ef90f90e6000d3d17796f5944a800d53ca57925eaa1e00d36561225064f1900d3c5c3bec0804d600d1d8ccc4eb50f2800d31b6b76d2b08e900cffb3b1f2913f8f00d100155fdd4facd00cd231710f5f7eb800c93313b850ed86900c3447d40610b995⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨485,84116,0xcf6f64d83d1b596000000000000000000000000000000000000cd51d3599062edd000000000000000000000000000000000000c780333eb9ceb2a00d5f82955d0800d800d19a961e24ba0e500d57ad68b816ad6b00d12c926bf3924f200d3ffb4370af548a00cf74a8c6cf67f5300d327e64512f5afb00cd6bb433c808bec00cfdb70df79fe2ec00c94cd1bb779d47f00c917792447f096700bfa4f1cfbf1080b000000000000000000000000000000000000cf647812c34ef0b000000000000000000000000000000000000cd43e2bb6b1dac9000000000000000000000000000000000000c750b3d0c1e2f5800d363c1be372dcb100d1911e87afa108e00d30c90c483b507b00d1250628e11595e00d16bf08e5f93f7500cf69aa68d9ac80700cfa73368ef7ac5300cd5d6fa944769f600cd55eba859a27a000c932674da0f8c3600c584abc974c47c600bf4c7a96c40c0fa⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨417,87200,0xd118d9d591bbb5d00cf33579ac5eca7900cf98434aac6b90900cdad6ff2312538e00cf06d058f4e02a600cbef1a3fae6a74800cd1c64a33709e1900c9aa59aca42beef00c996d2500c94a3d00c511c9ea2fa1b6a00c1cbcc12cb995c200bb2310052c7ff18⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨283,90266,0xc92291a8a6af90100c92b542f10418bf00c931150299526f000c57c4898571085a00c5b89278c27c0fa00c5daec7bebbace886bdd2eb15da0c13900c108529187a2e0b00c15d1365ddc3c5000d10e412deb5e12800cbabd78b36a8d8b00cf765500626684000cb1df561c722d2500cdc391f44da554700c935006fd59878500cbbc2391a5ad2e900c5f0b8d9559db9e00c90deb9df323ff100c190f209c14f97d00c102018f5883a6100b7b9f45abcb53c100c9234a20453c9e600c92c0ca6aece9a500c931cd7a37df7d600c57d9eb80880a7600c5b9e89873ec31500c5dc429b9d2af0586bddb1532ee3324a00c109ae07995427a00c15e6edbef750bf00cf5925dda7aebe900cbacbe269192f1b00cde0f9be165498d00cb1e917121705e500cd2392c041bc62f00c935b8e7742586b00cb21a18339a123c00c5f20ef9070ddba00c767c993e36bf0b00c1924d7fd300deb00bf54ada5c755fc300b7be331ffc01f3e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨380,92555,0xc565c57d44d572b00c56fd5267f701e60000000000000000000c1e9ba8536b007b00c3183770aa3288a0000000000000000000bb9ac6c0da925a200bd76fbd701447b100cd5bd5b08111b5600c91089bc882afd400cbd63685deefc3e00c76357ec111869b00cb1545997e6782300c576d57cc59da0200c9102583831a85c00c32fc12cb1081f500c56773c221a416900bf0437cf7c9af9600bd7818431b5f2ab00b535afd8b3046fb0000000000000000000c56f2c849aac74b00c5794071e035e8f0000000000000000000c1fa8054bff8ae100c320a80f3f0d8050000000000000000000bbb54ff1f31cf7300bd894cca8e1248f00cf871a0d2d9fc1200c916dc8c04defe600cf0859ef0af173600c76ba4d4ff76e9200cd37c2f9ce38b2400c58043b026bdf8100cb31ffae16f15a600c3383a7f1bf789500c7942a104f8357c00bf0d8109345939000bfa6e087b44ec9300b52f6637358381b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨800,93389,0xc1c1aa75d8e9384000000000000000000000000000000000000bf4e7542ce3fde6000000000000000000000000000000000000b964516693c35a600c9ae73ba77e9e8700c55004a4b1b10bb00c920e862213f16500c3b38c4357360f300c753d781e6dbe7500c1cb4c9accccb9000c54fe5bcab56c9c00bf744bd49af767f00c1c508725cc56c200bb25316ef3affbd00b9dd1cfcecf134c00b149514080227df000000000000000000000000000000000000c1da582e1e98caa000000000000000000000000000000000000bf66cc1a062e60c000000000000000000000000000000000000b99d62aedb24b3700cbe3feefb1c468f00c55f8c1bb436d2c00cb44d84a1611c7400c3c88def813887d00c97e1d58776b51e00c1e421f1030658e00c779adf85b46dd500bf8d19bcc626d5200c3fd62b7567f9ad00bb45d3494621fbe00bd0c3b0801852ad00b1ae30ad7759f5e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨884,93605,0xc928afb4c976bb200c1ba4cf161624f600c78d48a9be57b6e00c11f591c8dabe4300c5d155c2a1be15d00bf3077112eae73b00c3c6187ae55a48100bbe8dd5a1755a4c00c125a14fe7c6bf000b76ab311c65213200b925f268906377a00addf5f45d4dd5b9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98690,0xbb90a64c97c223600bb9cc751c58d23d00bba4be9b9f1eab700b90256e05eb70f900b927be9223709f100b93d0eabbf5017c00b182bdc7feb748900b380727ec28731900b3f53f0ca916b3d00c3faa5afd7dc07d00bf5bebfafc6db4700c341b229f7df38200bdaa9414f23b62600c1657485208b8e200bbaa2bf623627bb00bf4ae35c3993b7d00b94a94ea94248d200bb97be51f9bac5a00b51e5d38013338400b3cb15c547252bf00ab66f937f970674⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨327,99611,0xb90299723567fe200b9098ba161579900000000000000000000b56150c482397a200b58efa8a486fbed0000000000000000000af35229cd2a98ea00b11221d31dee30400c147cbea2ecb21b00bbbab51c356d67300bf9d33d212a3b7c00bb0ddbfb0a56e9b00bdcaf1c2d9b9de900b90e61188b3dcba00bbb0ad361900c6f00b5ad5362e1bbb3300b91da8eb7566fe100b1784242015a30a00b136dbd9d46a84900a7c18435ac29eda⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨381,99735,0xb556e29edd8d480000000000000000000000000000000000000b1f4f7389dd5445000000000000000000000000000000000000ad0a1caef36294e00bda88a0e91a221100b91c46f11ee958900bd0ba7fc4cf7bca00b75b22e805d880400bb2a7214bc9fabc00b55db7fcc12c47500b91b0a423040bff00b313dca6e0a4da700b5753151480f6c300adae26bab86689400ad89b147ac0773600a5021ce0b1da871⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100069,0xbb1697877380bd400b5712d5aaf6b37600b95db68a4e3687500b3c06fe1c3e125e00b7829ba1f68847300b1be165b413da6700b566aca90a2597200af4fa94999d751000b1be0d70bf4dd6d00a9bc6112f3b9cbe00a9cb26d86c8867300a10b683c1ea7a7e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,101312,0xaf03646cb48b39900af0b48f0803c13e00af1077f4af8883200ab3fb92b398abb100ab6f301aa6922c900ab8a3b8a8ecbe2e86a3b2193e9135d2f00a5bde7a94eee3e400a723bb9a8b94a0500b76daf4725bb64f00b1dcdb0c62dab9200b5c41bc5beb956d00b11c8b49c2d0b4b00b3e85b4ae50eec600af14000b0c0ff3100b1b5199ae8547be00ab9b64e7fbc363b00adff6b5df17517900a74dd3b512cd0f300a710b704b7dff26009d8df083f67ad13⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,102318,0xab4a25289cc793800ab53278f50ffe650000000000000000000a7afdee56da73d900a7e92a5ecbcd3eb0000000000000000000a16dc3ddd31338000a341e78869cc0ff00b3d29cb3b357dfb00af2c9dc6a6c8a9e00b31e16b9622d1cc00ad6438bcb9ce92400b13441ddb6939f500ab596cbbdb01dc200af189d5949a081b00a907a191a791c0800ab62bd460792ddb00a3b989472cc37de00a37bcceeee3f0ab009b06ebc9f5668d6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102493,0xa7b120db544487b000000000000000000000000000000000000a5316cbc7a357550000000000000000000000000000000000009f3fd4a3f17364e00b12a5db0cc770be00ab7d6ebf174839300af6de2a4f4a86cf00a9c4aa94080436600ad8bfb951fc5c8d00a7b9e89da2f4a5700ab6bc39e6df128900a550fa3ae590efc00a7cff5a47d521e1009fff2927befdfb4009fe8d4a9f6686a70097360eee8e97bfa⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨418,102723,0xad834800ac1569b00a7ea7894ad7d1f800abd98bdf8e0da8f00a72210e0168adb000a9fd93a6075081700a518b5d9e01641400a7cc47c7a5efb3800a19b6ee2352ec6b00a517b088c2c0361009d0eab9957d77ba009d2464eae92829b00934dd38f93488a3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,103761,0xa148532d8f7d63d00a1524215e974e9400a158c831d0732b8009d8f4c984c0d66f009dc97a7886abf2e009deaa0cc500242d8697178ff44dd5e1f009916e222ce9e29e00996aabd7523032c00a9f9b8ebb81168600a53bbf85ed92e3f00a9315e5d163445c00a37018c1c114d7c00a74267b411983c300a15d3a07562ccf700a51abaa29849e49009dffa9eac6514bf00a14700442c0199c00999df33d395913b00996bb11a7ed33140091033bced978721⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,104498,0x9da6b8e8198a533009db21aacb8c7b9800000000000000000009b126f77b4f6008009b35d8ac02f153b000000000000000000093e01697ad5b0e200959cb14052fb5a200a742e1e7bac549100a18f433440da01000a583f7bdf72906a009fcfc73e552d40c00a39a459f15b09b3009dba06647181f2900a16fb18002ad010009b4d620b9334bb5009dcd31941269a3e009717e6719ffdf5600970242275c47431008d5e7973b40f05f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨320,104419,0x9b1947846e21edb000000000000000000000000000000000000978ab787aa7ca7100000000000000000000000000000000000091aad0e70e72cc800a39fa780d23b99b009dfed91d953378800a1f4bf98530b8ad009d29f5c0118ccb400a10abe283f61878009b1edeb9e875db8009de40d294895f2c0097b21a01fb4a0b5009b335b5a5caddf500934d6e45a381d67009354d023a61c7d70089a6a37c3718fac⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104454,0xa1107a7c2d65b07009b4c4262649044c009f47f3cce4b3d1d0099831aee8e8b0c4009d5c342668ac0ad0097726ff011c3e4b009b378f7eb6ed9e600950e9078de3b50d00977ad235752bb24008f6ce0448eeea1b008f9e0a6317c61130085b1eb7cbe78720⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105038,0x93a723764cbcb630093b3b01b05c9c6e0093bc100ff1e4db4008ffd203f504132e00912376fbdc89d21009138537d365dee70087f559c50e898d4008b4f9086e75d78e008bb8e453abf2dce009d56ff9c2612e6c0097a09d61f9d495c009b98947bfae3c710095df2f617a0d2d10099aa1ba88df64540093c19bdb8a51f9900977167c245f9e380091456fbcadaad6c0093a5568ef6deb44008bfbb1fe34738ac008b36658cdb1a77b007f1ef5989b5d56f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105642,0x8feef80c14a0278008ffd4a77a0e881700000000000000000008d2e5a231775f11008d5ae98a8f12ebe000000000000000000083c71d588311ad9008763d127717a1bd009991adf14bcf7cf0093e622b6304764a0097dbe9c5d6e84e00093163818899eb4f0095eea9a0a375dba0091038e16cd44e680093b02f47a2d77e7008d7818e02b64870008ffd43215dd959000890d7f5bb88529e00839e387c71933de00778eb0f7a54321a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105958,0x8d20897bac98a890000000000000000000000000000000000008967402b3c69d820000000000000000000000000000000000007fcca6c89dbcff10095d0ec4f75d47e3009118f6b535b43fd00951248b9c0166a2008f40156d2693d5500931afbef6051e37008d2714c43720b39008fe5928aa14846b0089963e0da8aac66008d0cd9f6bebed780083a10f5e044513f007b8155d7491230800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107002,0x93079c88ec42d67008d3d4fff7baa5a4009132ba5c7dc42ba008b63337fd45879d008f33c50bbad128800893a239bc5aed95008bf0656ae3f4c7600857c62b1b1652290087ccff7ab93452d007d0bae31cc198110000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109648,0x850b5e6679f7eef008519e4a53ee0ee80085221ded901e193007f8b367a2121268008106685d0335c9c0081264f80210ae2c00734ac1d3b49e73e007794775ef0876b9007914da0ea2635f8008f1b7d72af70d40008951bf587353bcb008d3f464397fd08d00876b29acf876c59008b2d70ef765e4af008527b86cbd120bf0087b06be68c1388a00813a771ab48b10600831cf27910dce61007940f741c035f1b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113134,0x7fdc21aa3a5d757007ff51d353d30a4900000000000000000007b4372497aba653007bbb871dffbbc6600000000000000000006df247d522577560073a112b0705c0a1008b167eba12b440c008547617d53f7abd00892ed7ee6e895ea0083524b24fed60f4008710f78ed5ace7d008102d685363d01c00837727ef4901dbe007d02bc4c14631b2007f0af8f07c7984900754af84ee9aa43d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115866,0x7ba4fffea36a332000000000000000000000000000000000000773723738422dbd0000000000000000000000000000000000006b00e7db6b66ccc0085fcfe3975b6f4100812814c14c1492c00850df2416ab6675007f29ca51ae3aacf0081d8bbe9a31bcba007bb764f099f8458007f3dfaf2b7f9ce800779f3569f6d3ae40079de54f54e06abc006ff299e863c2d540000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117816,0x81bb184fc06074e007bffb9d0fc5feb2007fcd8ccee31371f0079f851f82034796007d8a33ae43ab16f0077671855469fcfe0079feb51a629ac0e00732821b6ca0654400756c374854948180067331ff69b6f5150000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2295610030300127475829369242980880671636235817062256051614093596

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
