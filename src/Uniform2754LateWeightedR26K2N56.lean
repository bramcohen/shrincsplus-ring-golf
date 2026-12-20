import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,56,26⟩
def factors := Factors.ofNum 4291 5303 4473

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34d1917bca7bb900d34d1917bca7bb90000000000000000000d54d1917bca7bb900d54d1917bca7bb90000000000000000000d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨62,65538,0xd5ce330b29dcd02000000000000000000000000000000000000d72ce8a4ad48af2000000000000000000000000000000000000d75e1618efd3b0500d90cda188d567d700d5054582944757600d966d7fd3b80e8a00d55cdd97f41d52200d9de63fe854362f00d5ceb4c10712f3400db3ded286e93ad900d72e8b7c42e683300db9e3ff04ca413000d76a361a1bed40700dbb660f631fc08400d1a9eb973eae1d5000000000000000000000000000000000000d72718b2dd3231f000000000000000000000000000000000000d780017b217ce01000000000000000000000000000000000000d7bdade0a37ae8700d57bc0d58add17f00d54dd210f604dec00d5fad2937ef484800d5bda142e19e78400d751b0119b689c700d7276caa4f7d15800d7c03b1432a95b800d7821fbf1e4166600d922103800a5d3300d7cd6090280341000d91eddc5b8a57df00d1d537a7c15ecaa⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,65538,0xd7a20aef458fdbe00d759374f821130500d7c6652d219071b00d77434cefaf972700d7da709a6b53b1000d77958ed2ad5db700d7cae42c5d1fe6b00d75349e91e4c9aa00d76338c834a8c3a00d56b1896900e61900d33e8def29e5f3a00cf3c528138522f2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69179,0xd5e4f9c19003e4000d5eba6eb4996f3500d5f00972ce025a200d52127da5df569b00d53924fa2774ffe00d546d01b1e795f700cf388102f284fd900d16b57d6ba454f600d1dbbdf87c52cd100db840fbe0c066ef00d753566be3d7ba100db6589d9607337500d733c5a7b6a31f500db31c191f5de2f800d5f306385e9e4ba00d9ce57f39939c9400d54f7c870f523e900d906572cd5a33f500d31043fd4a2659d00d331f345fc6154c00c93a5d488c38b8300d5e2523e979fa9a00d5e8ff685132b8f00d5ed61efd59e1fc00d51f2994ca7870f00d53726b493f807200d544d1d58afc66900cf2f72da742686e00d166d0c27b1614200d1d736e43d2391b00d9182087b14889100d751a8d0e10043100d902e1e83d685fa00d7323906fa23b5d00d7bc0e0d4dc2ce800d5f05eb5663a11500d7511b3de85dbb300d54d7e417bd545c00d57f382f67246cb00d30e00732a8ebc200cf9d20c2527ee2700c9286b7e7e2f949⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨591,76526,0xd3d4d0390bf6abf00d3dbb1c26302a430000000000000000000d1e4cadf44d99ad00d305fcfee1d837f0000000000000000000cbbe399433ccb3a00cdd1dbb8faebf4b00d9f1acc4a163fa500d5a3e322064a97100d99c371d230e40f00d5548340b124f2a00d937cbea0f38d0100d3e07031befa7b400d79ab335e94561200d312dc38bc2cce700d58628bccfded2800cf4a959c9e8a62300cda6921e4e7f7ca00c56eacb877062630000000000000000000d3ceeefc36a4c0300d3d5c8aa349fd900000000000000000000d1dca1aba9a522f00d301d3f0c2dddd10000000000000000000cb9deeb8932a19a00cdc051470e23b3e00d769baad5607da700d59f776df12dc9200d72cca90769b97100d550bf227d1fa5000d5c867ab8efc83a00d3da81bf3f383d000d52df526af1511100d30ea62fd5a174600d31fcaeafd4640600cf416324110506c00cb2cdad9318d44400c52d7de3721ae79⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,81806,0xd17cf572ab63124000000000000000000000000000000000000cf66b726aa3c25a000000000000000000000000000000000000c96fd5a5d4a154600d7e7d946100b60500d39189b656f23bd00d778a9649f4d64500d32e37b15166b6900d7059d53412e6a800d18204bf2b5725000d53602f914b73a400cf811ced97c212500d1f77d1d23330c100cb55e38c462e95500c9f469ffe49df3500c1624949fe54771000000000000000000000000000000000000d1742fe939f3236000000000000000000000000000000000000cf5b46288cf9d28000000000000000000000000000000000000c9488cf0069156200d564370711be01700d38a53acb8e7f3d00d5144ae2ecfede500d32850d3be4027100d381219f12c6ff900d17931cabbd1f0a00d1caf783546036900cf75681ba49868100cf76d9a2b1fa42300cb3ff031346bd6c00c767c8ccba36aad00c1217c1da4d6d9a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨458,86061,0xd3256be0c6d1e6a00d13a1b13d8d35eb00d1af6d74b20ab1e00cfbc3509e84a2e900d118664169ac08400cf02a6e70142b8000cf3036455902acb00cbbcb1389acc2b200cba9ddbf3e2b2df00c701de0afa5a76900c38877950a517b700bbc67a823f5313d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,89949,0xcb2801b3f6f845e00cb3128c9902826600cb372ba87c9d68700c774404454947b200c7b3221f7fbd24000c7d6f6763b76bf66ebf7ec1f56f3600600c1d9363d125295e00c33c6e3bd45c2cb00d314c1199a2c38f00cdb6bc6373b48f500d1800e787d9859b00cd25850ba439f2000cfce4075a8e1a8200cb3b44149cd348100cdc0c99b177e39300c7edb2e62e403c800cb0306ad0c9d9b000c36d48b19db64fb00c195363b013f05200b9411cd426dfe3500cb28bb70660538900cb31e285ff3519000cb37e564ebaa5b200c77594088d4745200c7b475e3b86fee000c7d84a3a74298966ebf866ad5e5b18c700c1dbb3ab5b1524500c33dacf2f8bd73e00d1689411f8a275400cdb7a36d225aa6f00cff781e0ce07df700cd26222e1761e2e00cf30a2d58f2125600cb3bfdd10be03ab00cd2af1e1c24a61b00c7ef06aa66f306900c96205021eb3a3a00c36e8768c21796f00c111846a798998d00b94470efea9a52e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨432,92890,0xc75dcd7c2326db700c76823b2fa894de0000000000000000000c3c5d1bb1dc15d300c506ce143e680650000000000000000000bd3b2921c2a938000bf3e5c4e429bf3100cf5e477d1b16f3a00cb1206dfb6f204100cdd6b63f3d3c6aa00c9629119c0afad300cd1231ba1d34ec500c76f55c9a38e82500cb06d14461eebd100c51ebc34d0c86a200c74987142d898b700bfc506f7aa5fc8d00bf11f1bf2e1e8ce00b59dc817f8025c60000000000000000000c75f57b4c9712c700c769b2372ea7a0a0000000000000000000c3c7fdc1cae69be00c507f1b6347970d0000000000000000000bd3b7817768543e00bf3f98f9881b08200cdc9698f162f4f300cb132bd82128fec00cd354d4c608600100c9640d428fdbbb200cb6a07ad4499ba800c770e73af615a8e00c95dea5ffa8422000c51fe87b4340fea00c5bd0c4668e1bda00bfc67fb7994841500bd74433f69ef10400b593cd0b12cb0be⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨453,94203,0xc3a38d75cc21a20000000000000000000000000000000000000c127b297bb43818000000000000000000000000000000000000bb08c3401d8ebb000cba34720c574b6d00c746194e36562b800cb16477b81e26dd00c5a1235af882ad400c941722eeec13ff00c3ad2b7dc6cdbe400c734b37e6176c6000c14d0325bed9eaf00c38af46919bc82a00bbdbdf61f4ea63400bb4d37e093ffc4600b1d452599c9ec66000000000000000000000000000000000000c3adb406b157100000000000000000000000000000000000000c130671a487b1e8000000000000000000000000000000000000bb18f546c5e3dd100cde10dc3a18c81100c74d4afdb594a9200cd3f47d3bc6d82700c5aa639ca08fb1e00cb70ceb9c8fec9200c3b759f9740598400c9622f50a862fe000c155cf943c0476300c5c5259bf5ff41000bbed5198d51b99700bd7e507432ce1bb00b1d0ec20a273fe4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1000,94711,0xcb1a51c9fd6c3ca00c38dd71848ecc2a00c974adc992d9c8d00c1fac8cec76129900c7ab1efa14bc33e00c1032a0a7d074f000c59347723ef793800bd859bfadfd4d7700c1eb019b8ea018900b7e13b390a7326500b99b2a03409076600af044a17c6a2ab0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨583,100775,0xbd40367959fcb9900bd4ac1b902ceb9d00bd51ae8313c55f500b9783d1db6b470100b9b4b3d4c59755100b9d727644df9da36eb1daa9fb11b6f1800b3e8b5967dbaec100b542628c45850e300c5baada78f4aeab00c12d4c02424f71800c512364585b60ab00bf672240a72d36900c325c8eed28086d00bd56664d2fe1e1d00c10165b9d1fd39a00b9ed03f800e731c00bd1d88494c4e4cd00b57223e029dca9000b50b7a4251906e300ab7a9a73302cc12⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101906,0xb97e10893cf36af00b9897dec417f34a0000000000000000000b5dc8bb464190d900b711857ae90157c0000000000000000000af68c4af51694d300b14bba7d1ebfb4c00c30a0c8d427e63f00bd6370f2e6cf68200c14693177e54d2700bba47b800c8ea5700bf5d3190803e9e500b991742cb2c193700bd381b6cbdb88ba00b728ff2feca73eb00b97a4ae874254ee00b1d1d4ce28454f200b15597c5aa85d0900a7c068e17737ff0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,102053,0xb5d77514fd4bd62000000000000000000000000000000000000b33f27d46604fd7000000000000000000000000000000000000ad263564052029a00bf3e8752ca493da00b9a62c41379fd8000bd873a191f659b700b7f49798ca54ba200bba4bdbe5ca5ca200b5e2042203351d600b97c6b6a9d53d8f00b364957dfc4703700b5d3410f093906e00adf2f889d48a55700ad8e707980303c100a3e3269eb60adc7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,102230,0xbb835a6809552a000b5fc939963ce87400b9da9d86791faaf00b52cadb9e431be600b7fbaf0ead2309300b31ef95a606e55000b5c2c2759249cac00af952f7d357146500b305a88967e52b800a9d7b77cbccdd5c00a9b0485d49315bd009fca8513da608f9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,103324,0xaf36e02857c8a9c00af4107ce8c1bfcc00af47b32e9d4773b00ab6533476be44b200ab9e7efd9545d2000abbf2473d7378a06ea39aaa02cb4fc5300a5bf69437ebfd0e00a728b79be8f827000b7d980835b1057c00b33232497aa1e3d00b71e2f51841e27500b1644d161b4265a00b52b8d91f1effbf00af4c3e67c97e7c800b300a03c6e08e6c00abd3dbcc54acac700af161110068bb6000a75566a4831f87b00a5eb33a03c38392009d44e41aa82aac1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,104220,0xab734ea91e8db1600ab7e5ec683f6c090000000000000000000a7c4b563cf4e69200a903c874233ef8f0000000000000000000a14f33b63f7ce5900a332392713fa90300b51a30261af8d2100af68f6a6c61b4d700b352c59ad54139900ada1a91ee05e75200b16251d9350511900ab8613d0476e74700af35a73ebd25d0e00a91a0bad06784bd00ab6e45a090d2fdd00a3aec56584ece8a00a3459397df2dfcf00999bedfe3623c4d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,104294,0xa7ca656e8f42a9b000000000000000000000000000000000000a52f8f7c34b77f20000000000000000000000000000000000009f14af145534f9d00b1517b3e425ee1100abacbd9656304f800af959ee415203ab00a9f175f457cb0b700adaad0974a68fcd00a7d4a40b4c7b94100ab79783abaaff9a00a553137485b95a100a7c54d5b2c3f3ef009fd0aeb4e683e4b009f85415ecc4a7750095c5638efe818df⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104425,0xad99ea2ef5f2e9800a9022c5d731a50300abebbe2f502993200a72ae01e3c52b1100ab018125778bb2600a517505fa1b04e000a7bfd33e031699600a1828400cf62e7c00a3fe11d82f0cc18009bbe921257b48e0009ba875f61daf48c0091939089d78d36b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105133,0xa1325bbc70c732400a13bd21b344637000a14222aca167bee009d625dc30c6a400009d97151b60de631009db4e24debd2d0f00958f26c2ecab2190097c8df284512f0f009924e40818db3cf00a9ed39a3c3d8e2000a535caede4f5a4c00a9250d76421f9c100a3626012a731dc000a72e0fa460e46dc00a146513762782fa00a3fe95053ce9f5f009dc79ce2505d5e800a113957bdd80a4b00994dc55e3b6e6da0097bb20bbff8a398008f2640135bbc750⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105430,0x9d706f13390b1e3009d7af2ef5dc8d5b000000000000000000099c6e76d7659a3d009b02ed1079f6e0100000000000000000009346f7c60a930d900953e30e698648e900a72105a3cc42fad00a16aa310362daa800a5573b68e926c60009f9f3cab7bbb61a00a3641f36e6a49e2009d822a2ea4a172b00a13598cd4814d4a009b178cab2e79ddf009d6f9816a94b2200095b277ae182875e00952c0fe54fd853e008b7df131912cab7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104871,0x99bacc349d23a9100000000000000000000000000000000000097245ca5a25d50a0000000000000000000000000000000000008fc2228150bf8ff00a34cf163244b6b8009da203d7f425d5a00a18d8536f28ba7c009be1f2c419beff9009fa03722fb715450099c47b3dd59a15f009d6e835451e98de0097463821876e0560099b573ff34498720091b27893b029c34008ff20d1b7405862008342a28c2a18b3a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104701,0x9f77ae005787b6a0099d772468b0c900009dc04edf19e0e9000990f4ff1116686f009bd201df58623380095f5c26b53e1fff00998f567bea21c7a00935086b0fd1499c0095af462c1795af3008d15983fb257f5e0087cbd2a689fc20d007b89869f7dd667f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105918,0x91d48878fcad5cf0091ebbb72ef817c10091f8de1ddcb163f008db54b11893c5a6008f13f9e46667439008f3033569fa70d4008364b99cdd4537a0087a6e04bf17a5aa008920d20747d03a0009b9ffafb3e9d5a9009703bb79cce33780099e7b01b249766e009524371f5169c8c0097e85a478b03ba0009300e8af626648d0095849e77f492adb008f420806f5b637800915d7da0b32b44c00894e9180a5b3da6007f6e1f9ee777c9400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107828,0x8dd9001a5e23cac008dee08e4aefa248000000000000000000089bb22985c25849008b1659992d0100b00000000000000000007f0cb34f73db6340083b40e82d4af3270097b4617a8f968b200930e6b0a73d95500095f5c2bc64bc716009129c739e3a11520093eb0c3397d8973008dfbffc617fd5ad0091828301e9e66b6008b395fb235108a4008d768801a78e5f200855947372f9c9160000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109070,0x89e0f211e849d2a00000000000000000000000000000000000085e9945b68e24850000000000000000000000000000000000007b15135350b43570093b89e1533d6604008f0fb660a6d49740091f4fb1ad335b34008d27c611eaf0285008fe4da7528b9da70089f1b725011f483008d7b566d5589851008729a04286ef19a00897384803d084e8008104a5db4ab001a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110017,0x8fb25db980b323d008b0addb27478eb4008de8bf4c501d0b500891ef15a023bfba008bd08a0043d717f0085d5911bd18a90e00895d014bd14bb920081f39299431b8c900852de47b0b4f95800774b3cc56b93c150000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5963973975011458460149607771500746263669672888195077541339258499

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
