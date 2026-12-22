import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,29⟩
def factors := Factors.ofNum 5314 9934 5998

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d537fe28a024ce1000000000000000000000000000000000000d737fe28a024ce1000000000000000000000000000000000000d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨543,65538,0xd759dd01f632c8700d731dcc7e6dd67a00d7cd98c9f38492200d7984c716970df600d933752c896dc8b00d90e8e161818dc200d9979bff5a8708c00d9610b1cf80d0b200db069678860376400d9a2e2f442fd66f00d9f93b3fbed9ac800d1deaba7f56d8cd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨387,65538,0xd94bc32be847aa100d94e27e649b36c700d94fba5262be49900d9109bb13f0bd5700d91d16bc03cb08f00d9243339ced1d7000d3127d175cfcbc800d57827cc937279e00d5f9d3237676e2100dd53b5cab9272fc00d93809cb06d4ef600dd6f6ad4ea60bad00d94f104618ea74500dd7c4234bf3790600d950cc7d49d3e0d00dd6909ac65096a400d928b671c1ab47c00dd0ac5ae6ad651e00d724977b3394b0800d5ea8e2ad472d2e00cd3862b83557e3c00d94ceae1079444900d94f4f9b690006e00d950e207820ae4000d911b8d77c2a8d100d91e33e240e9c0900d92550600bf08ea00d3194090c69ad2400d57b8989484184b00d5fd34e02b45ece00dbc6f0857ed098d00d939053b8e4def400dbecc790e4f834500d950276fa29807a00dbfee90480e569000d951f43269207b600dbe6823614286ef00d929d397fec9ff500db676a2b351ab4e00d72648598dfc35e00d538af3c9e44c0f00cd3fd3213b86f84⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨330,69740,0xd79dbb202e0260d00d7a20603805c3480000000000000000000d5eaf10574f7bce00d7048fa235040540000000000000000000cfac7d4e90317a600d1e10a0fa29f9b900dd527c2c8d85ba800d9277fa864f3a0000dd34cfea72d945400d909029c6f1ad5400dd03eb53a719f1b00d7a4f7cf3a6d57700db7dd440dd83a9a00d70e5d946e2887f00d9912802b0a0cab00d35d201aca5c0fa00d1a310ae17fed5700c93916d7f17c4900000000000000000000d7a0bebb60fcb7e00d7a50d09fdf190a0000000000000000000d5eecaff9e8dff600d706880d70b202b0000000000000000000cfb161d58084d6400d1e486fc83544f800dbc9f83f1791c5d00d9297b2ce9bf05300dba336b198e0b2a00d90ad824fcce36e00db620101b7718f300d7a8012a0c89e0600db054999286cc1e00d7105d407e9765e00d9135e6ede7149900d35f302aba7722c00d1187859da4531600c9272a68f9793c3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨313,77724,0xd56f7158ea80fcc000000000000000000000000000000000000d370048c7d0cede000000000000000000000000000000000000cd660e5d6c12a7500db9c062a855652d00d75a02184a3f64a00db4ead37243805400d712559238c9cc800d9ea981de0ed6f900d5738df30606d4c00d931f63c91ead7e00d38756fa12e0ad700d702baee778123100cf5dbb0a0ebfb2200cdc9e38ed36e05500c526332194667d6000000000000000000000000000000000000d572fcc0867bf4f000000000000000000000000000000000000d3730c510692db1000000000000000000000000000000000000cd6403214d18e3600db18cee205496f300d75d77fd01815b900d9ca3a031260c0f00d7150f5d793d3d800d951218913586af00d577201c85d2bc900d7a70b5079f495600d38a8007e858df600d567ce1ed201f5500cf5d86e2561bb1100cd38655aaf9bac500c51704417bc2ce2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨491,83755,0xd7fb252ab522df700d5314c48f116a1600d77e542c8be340800d3bc23b8bb8512f00d5fe0318ec795e600d30b1478ae13aff00d51adc34614f01f00cfda0f19db58d6000d18e17c1352709b00cb120fd7fb8597100c92990381f7f23200bfafea34a0674bf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨547,88672,0xcf320bfb3d9fbdb00cf3b7f69e45dabc00cf41b46d728cc0600cb7f61ac778527700cbc26a9ad1b2a9300cbe89cab4e0a55a40c349caeceb4a72100c5d2087d902cffb00c73ddab8bef27cf00d7146d1ad29f62b00d1b8eb91b739a2f00d584ffb477e2e8700d12b3f7f076cc1400d3daccb39a26de800cf45ef0315a2c6b00d1d1c86458dd9b800cd006cbd35abc0a00cf0b17efc842d5900c771c69c283837400c5556236d43588100bbeb88259bcad9800cf34a28800d05d500cf3e15f6a78e4b600cf444afa35bd60100cb843dc45d0940300cbc746b2b736c1e00cbed78c3338e6e540c366106d7ca017f00c5db3a8575f6c3c00c74273bcb1d75f000d70c892c46095d400d1bbf3dd959896500d57c3fae8d8fe2800d12d5fc095c929a00d3d2a3a13284cad00cf48858fd8d366700d1cec1b039747ba00cd02dac9286dcd100cf107a224ec013e00c7765fa01b1d19500c5556489320af9300bd00e2e9c67d729⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨616,92342,0xcb622557af87c9d00cb6cd41ebed41790000000000000000000c7c0126506f25bc00c905c3349d5729c0000000000000000000bfe7d99dfe76b5500c320db77137b51600d3606e51ac002f900cf147b9dcc0742600d1dbe82f0fb068f00cd675843e6a1c5000d115e3a8828f38e00cb7443d32a12c3600cf0953121931ee200c91eee4b07f533800cb451157f10689b00c3ac80e5f55e9b400c18b3c275cdf23900b91975b7b7d35cb0000000000000000000cb686c00b29d98e00cb732a1a0a41e430000000000000000000c7cb14d6cc77c5400c90b764c2a00c650000000000000000000c10deb44fd5450c00c32c91812792b8300d3575ad3c34db5a00cf188650327709300d1d2a66fae18fef00cd6cdb71ae0524400d111cc0b8d1ef9300cb7aa43eaf110e200cf07ae6e973d92e00c924c107d8f78cb00cb4805e3274e3b200c3b914d0cb6e1e100c18dfb2a913a42400b9261dc0c5a6843⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨654,94236,0xc79a658d9c19af6000000000000000000000000000000000000c5162001a8869d6000000000000000000000000000000000000bd8379ceb1f3fd700cfa0528d6e40e4d00cb43de79ab723f100cf13c3fa453574200c99d006fe53ee6400cd3c72ab580c52400c7a438486058bc900cb2b393a3ec30bc00c53c9bb4a8e360300c76f6ed3785972800bf95084bc1f05ff00bdb7d747b01a69700b50a86ab50f198d000000000000000000000000000000000000c7a5fd7a8ea5d04000000000000000000000000000000000000c5206cb099b5dc4000000000000000000000000000000000000bdae327c251f0c700cf962fd3548553700cb4b7c720b4f39400cf0ec537b41541e00c9a7476ac13ea2e00cd380f72b513cbc00c7afef9b7a3983f00cb294d5e4161cc600c54753e2826338f00c771a385ac4057b00bfab646dc8f895600bdbc49680541a5900b52035c42bd4372⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨871,95252,0xcf967095068e1b200c78226f97fd0d4000cf0a1cb4b824f3000c5e781531a6d9cb00cd2c603ee57477700c3e863a01a7760f00cb138af4364141800c15cf5402139b5800c7389a4ff95e5f300bb5c02fac16078400bd631388536bb4900aff56837f3b335b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1238,96266,0xbfe08dc0ab8d07800bff1d5fcc6d5fc600bffd2fb2c23c0a800bd0f5ea6c6a739b00bd40b6eda1b2e6b00bd5cd4a09163e0e40b5129bd6fe4dca700b737f6bdbc920f800b7a3b17c17692d600c91626e40f488f800c3acf556696638100c76787547726d0f00c309db6bc5d579200c58d2754cdcac7100c10275ab78f8f3900c35f5796e3037dd00bd6eac076520f8b00bf6f5ff2ee7ee8f00b7e59fe7c373d7e00b700a892eb1ef0b00ad608b377d3ad4500bfe08dc0ab8d07800bff1d5fcc6d5fc600bffd2fb2c23c0a800bd0f5ea6c6a739b00bd40b6eda1b2e6b00bd5cd4a09163e0e40b5129bd6fe4dca700b737f6bdbc920f800b7a3b17c17692d600c91626e40f488f800c3acf556696638100c76787547726d0f00c309db6bc5d579200c58d2754cdcac7100c10275ab78f8f3900c35f5796e3037dd00bd6eac076520f8b00bf6f5ff2ee7ee8f00b7e59fe7c373d7e00b700a892eb1ef0b00ad608b377d3ad45⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨524,97091,0xbd03b804d7e5b6600bd0c9259f5338460000000000000000000b9343ff555a9d9d00b96aec21b8e7f940000000000000000000b172c29b2074f7900b385e029b0b263d00c52b762e6d094ef00bfcc1f12ba6afab00c38028ec6e7ed3b00bf1b33ad772653200c1a71aee0d25b8000bd12bf6f884d4c700bf7d5d08a9f191900b98f6c8e75d213500bbba666057b03bf00b51d1dbaaa676c200b31e57bb26c599400a9885738f54b7e30000000000000000000bd03b804d7e5b6600bd0c9259f5338460000000000000000000b9343ff555a9d9d00b96aec21b8e7f940000000000000000000b172c29b2074f7900b385e029b0b263d00c52b762e6d094ef00bfcc1f12ba6afab00c38028ec6e7ed3b00bf1b33ad772653200c1a71aee0d25b8000bd12bf6f884d4c700bf7d5d08a9f191900b98f6c8e75d213500bbba666057b03bf00b51d1dbaaa676c200b31e57bb26c599400a9885738f54b7e3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨562,97086,0xb921ff9fbb3107b000000000000000000000000000000000000b57a62bbea2ece9000000000000000000000000000000000000af1a88136cecc6400c1404ee4714212b00bbec28940e8223000bf9badf741a1d8b00bb2ff3adf6be8c700bdc887dc767b83c00b9299b6b5dcbe2600bba1b989fe5414300b5b151c721b030200b7f25959d7bb90c00b1121a3a6d536d200af3ac8aafb1201d00a580ea13fd7611b000000000000000000000000000000000000b921ff9fbb3107b000000000000000000000000000000000000b57a62bbea2ece9000000000000000000000000000000000000af1a88136cecc6400c1404ee4714212b00bbec28940e8223000bf9badf741a1d8b00bb2ff3adf6be8c700bdc887dc767b83c00b9299b6b5dcbe2600bba1b989fe5414300b5b151c721b030200b7f25959d7bb90c00b1121a3a6d536d200af3ac8aafb1201d00a580ea13fd7611b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨750,96922,0xbd589ad152cc85900b908ef45291ff3100bbbb6b652705bf900b74780f1be9199d00b9eae807923dc5d00b53eddf5308713600b7ba8d47f196d7f00b1b8b174ec0377d00b3f221216d68ad800ababdeeecb8ea6b00ab24ae00b348fb100a12f6232dad36dc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨399,118190,0xb32db6650c6ef6c00b33a083657b78b000b3421f8ca80efbe00af0c99f7a41741200af410bb3516a52800af5eed8001a197e40a559864d5c5e61600a7d80b27634989d00a941f0a109b9add00bd67fef025c09e300b7a588abbfc21df00bb7ac0cfd08569e00b5a78fc68fffb9c00b950bbc21ff2f8d00b347a2bcd1c9ab800b5ddc6b5d4895d300af71e3c9dc5a8b200b18b2f2c737108f00a97685c8b4f767400a76f6cd564434c5009d7861f0fda4abd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,115494,0xaf2e0825e2c60ef00af39b56d1db30400000000000000000000ab1fd3ae11594de00ab58585532656b70000000000000000000a1f32813fb3756f00a520d809000294c00b94e7e8a4188e8100b387f162bbf1e9500b7680616bbae09e00b193575f494153500b5495d5cea7cb0900af41ded1d23588e00b1ea2ea5db990ff00ab7e21a7b674ec600adcbcbfc64d890300a5ae468c51b492000a3a5dc742efced00099af85fef996928⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,113917,0xab3edfb01c6e847000000000000000000000000000000000000a753a8604bf05120000000000000000000000000000000000009f7dc790734498d00b5471dbbd9d474700af7ed64ba61310800b36588342cb890e00ad90f44e1cae25900b14e58d54415aa200ab484553e0e9d2200af002efbe0d414900a78ae0a7f24f9e400a9f7153a18a486900a18f8346302fa15009fd0bb86483abb9009592d6adc281d70⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,113122,0xb14cd01d29fe21300ab83ada4bc8678200af6e29d5e22850800a998c760db2b45400ad582b055a3222800a74f67e261cd8f600ab05769f8149b9000a37fdf9d8b49d6a00a5e79a4e0becfbf009d1f204684e1dc5009bb6ca85ab9df2400912e10695069bab⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,113705,0xa3344807cd9d55e00a340266a346dcba00a347f1f0567320b009f1823a7d3f32c1009f4e6bdf6960602009f6d59bf6510f3f409565586d76199160097eaa574d11b9d000994e347f436062500ad58b1cdf245a7a00a78d4e29091ebe100ab7800af7f9864a00a59e282d015d2fd00a95af1a83685bda00a34d4179d64647d00a5fa8b32aba3c8c009f80fa25ab6b13900a1a6a2c9f63d71700998499fe3bb09c7009784e20aae614bf008d8e0b49d3b6be8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,114447,0x9f3cefff8cf817e009f489820b2bd84b00000000000000000009b2ece7635f0a9e009b6979c2eb4c413000000000000000000093094caea26cc8100952f0c6aadc112800a96002b23af275f00a3919af74acf14300a77e1a823b743f900a1a11b49078d43100a56106e212fbaa0009f50bc1480bc5c200a30808a874e6b23009b90b1bf3c27a76009dee4ace9c03c220095c193d72d641ac0093cff10275ad92e0089cf0944393b480⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨285,114430,0x9b536ec39b0a4b50000000000000000000000000000000000009767f9afb917acf0000000000000000000000000000000000008f9976e96ee598b00a56961ec8875bc8009f99c189690b2c300a389279230f3ed4009dab596e0ba477600a16e4e603d79eed009b5d0e7a06b72db009f171556a562aea0097a18063ef44ab9009b103895aa4cfbf0091a5fead77baf4e009101c759573c69f0085b44f3e9e62d96⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114358,0xa17905b58132dd8009ba8b2f6589bd5e009f9a5ad0a0a95ac0099bb2ae0d095d29009d7deee5e27c1a90097688919816099a009b1f5433bef5ba30093999f2de6e39c700970a03f0c09bf77008d353f7df83f5b1008bd7140bf70b79f00813d0e30aa8cfd7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114977,0x93527ef717e2ca400935eb5bc408d711009366dc6272f2bc5008f399b651d986bb008f71798023cf4b9008f910ec6c08ed940085b3524e433c11300891f01b2f9c222400897846ab7d5ba96009d880c7d7b005c70097b8a2a759aedad009ba710cf2a09a920095c688f7df515690099834052cf6076c00936c423aa16c513009719121a95b64c5008fa4e7faa871df30091d8ca92b4eefcd0089b0e50fc1f088100879bf0b1d24ee67007dbaf317538cb9c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115297,0x8f56fae13d36e32008f63477ec07acdd00000000000000000008b48efced0ceccd008b86ec7e8ec9dae000000000000000000081c6b6a50beb7e300853f8f170a99765009987728953d51ae0093b6be6184978a00097a5663f0d6038e0091c40eb7262b06300958305eaf3d927b008f6bc00243bb219009320074d1712d5f008bafaaea06fb02c008f0cc2d26b0ebec0085db47fbbe3576100833189ea9006d5b00739da9a04fb4229⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115006,0x8b6008c75531d62000000000000000000000000000000000000876bd8f623abe2a0000000000000000000000000000000000007dd78b37a20a6be009580fb3de20b20f008faf6d0a22ceac500939fe38661f70b1008dbeb6e5a6321fe009180b5fbf7de49f008b6a0ef5adf56a7008f21d90e3a44b340087a8d2ebbfe77e1008b1200b4933032f008179be37a0eabff00795424dce951d23006b5a3d017dff223⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114944,0x917c1b025824956008baa0bbc62912b1008f9a24cf19d65080089b80e72b02c3ff008d788c15dfb2eb500875f3008420e489008b13463bf9bfe920083776e845c69e2b0085d0e89b7233b4f007b12cc3a679374e006f607ebd57ac0f000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116318,0x83198e4db51f658008329cb10faf78ed008332fca38f1b8e9007d8b24d61ef3db9007f058780193ed22007f2504469627a1b0071538d3531b9ae200759f3878ad75b4100771c36848dac723008d70d5e58e355c400879b4d799d695f1008b86d711b7b307100859ec9c93502dc600895895a280c1f400083394050c520c770085cdce9a5a4c69e007f38e8af6d49d88008126d9f4e9c56b00077497ffda54d2000000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118501,0x7ded6da2962cfbe007f0439d38c0ec39000000000000000000079484a4fbc475990079bf3b805c4c1ae00000000000000000006bff8780e635c7a0071ac2999b914da60089536cd00edaa0c008377754750ddb8f00876053a06cf0bd5008171e4bb48185b100852e8d4fed1be15007f0d2cc9e10dde300818ea8af624c11e007b043d90a40f3bf007d17131a82aca42007353c5233de913e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120150,0x79b44eb9afc34c4000000000000000000000000000000000000753f6d8dc99df580000000000000000000000000000000000006907bc8cb76522500852baa0d1a7762a007f4979338714c44008332b180d9d62cd007d3fb70db2db0bc0081034f73759abb50079c7d20537aa5ce007d5324d167334890075a6edc43935f3d0077f854b0673f81b006dffdbc2d1f8fab0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121370,0x8101383a4266fdf007b198c350276b08007f04492402cd10100790dae70569df39007bb0bb4a618f31b0075766e15ded43dd00791267801b7a9c4007131ee1d400edaa007382410b0880bc800653b4a7c313a2600000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 26075693332454510063396899362731482453139478020590211309432788

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
