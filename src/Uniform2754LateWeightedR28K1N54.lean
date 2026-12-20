import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,28⟩
def factors := Factors.ofNum 4297 5341 4484

private def p28 : Recipe := ⟨0,65537,0xcfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨53,65538,0xd717b7017ff4a0800d71874f31e1954300d718f1b308520cf00d7554511ad1abdb00d75b33234e86a0a00d75e941ce39c09c00d7285f7a1e9598c00d7583570ec8036f00d7722bf3b277aa800d955a25772cb43b00d54b0d5bc25c1b400d9c168e6dda962700d5b302cc0c9073600db24e4e060a1ab800d71946b0c1e86fa00db7798ffee87fd100d760b8feb3410fb00dbcbc9a9ed7cfc900d7820fac00dc5ab00dbafdcadc0e96ef00d15be48bf7722e000d7152010e231c4e00d715de02805678900d7165ac26a8f31500d751e14003f671c00d757cf51a56254c00d75b304b3a77bdd00d7240848d1d0ec200d753de3f9fbb8a400d76dd4c265b2fdb00d5e6534f96b49ef00d548234376eaf4200d73ff3903649ca900d5af1bc67d8c99800d7a11145969c51d00d716afc0242594100d90b3c1713fb05f00d75d552d0a1cc3c00d944ff92ab3c71c00d77db87ab417ade00d91c545358417cc00d1310f2eb1be197⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨84,65538,0xd74b8afe9123c6700d74d3b162103a360000000000000000000d7162251024b72400d71df6820021fd60000000000000000000d36bf47521983c500d3f432860218cd500db5ddd26ef18cf600d73fd6053cdc4af00db74be85a87cd6500d75225c912a1dea00db7bdb0b0a864c200d74e62435bb69d600db643f2bba3b03e00d722fc345e0b00d00db095e99d1de8d800d5293046ef1695000d5abc2e4806b3fa00cdf1282d8d20fb90000000000000000000d743ffb0595ca4700d745abf2c35e05f0000000000000000000d70dc5f9ffacf5a00d71588c649e01120000000000000000000d348260e03cc63d00d3cf0ddabe9f7e400d7f84aabbb2b70700d739c57331b7b1300d90d0fbf2b4edef00d74b57c6b46ce3500d912ae89c7e435100d746d0838afddbd00d9024dcc423c84d00d71a836f216d29200d78060fe794d56c00d51635352c292c100d32816809f52f6a00cd0c89cedaf113e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,70202,0xd5ae8f4c8d2773a000000000000000000000000000000000000d5150c146a4be99000000000000000000000000000000000000d139b725cfada4600db5acbdb611317a00d72e53594d687d500db3bf03b93c7df000d70ef9bf8eeedf100db0af163a6500af00d5b181b7f979c6000d98f044e324919900d51eeeae7e64f9f00d7bef9980f6c9d200d1a8e11f974bb5100d31dc45c75a8c0a00c9a02db3f01a73b000000000000000000000000000000000000d597cfb83f6aa18000000000000000000000000000000000000d3fe1853359acee000000000000000000000000000000000000cfe7ec9c48c778400d7f8a941603aa8500d7233c11fc3eab900d7cd3605c620c2a00d70399140ec8cdf00d786d6d565edb5c00d59ab22a14ab93c00d725500aaaf9d8300d508b213d8e8cf500d548cd42bfeed8b00d15eff388d7f0e200cf8fb14e56a097d00c7f3fed291c13b1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,77765,0xd73bd6cde4ac0a900d552d6f08a6f17a00d7048db3b08151800d50cd5e634ac87e00d5876955cdff5ce00d36d9431e7b4c2b00d3ff42401fb93eb00d185d69561f9ecf00d1de09662386df400cd7170c18e24eda00cb82d9091c1a55c00c3daf43488a135a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,83489,0xd1011477069473a00d1078c52d690f4c00d10bcbd81c4470900cd91389181a28bc00cdc858b55276a7500cde7c19cf2bbfb600c5e9c2c491ed12900c949aef1f45376c00c9bc0bd9852bc4c00d773e101bc1158b00d32f97bbd1a7da900d717dd455a6046500d1bbe23bd4fc04500d576484fc07387e00d10eb0c3c1ffc1600d3a27f5235513af00cdfbb0153a84f7700d1350d625d2c2b400cb0104c78b308b600c93dfcb8c0bf93f00bff45daaeae90bc00cfff599b6f1a9b500d10624a98789ced00d10a642ecd3d4ab00cd8e2ee455df63600cdc54f0826b37ef00cde4b7efc6f8d3100c5d0bc6ace6cb3c00c945917976c855300c9b7ee6107a0a3500d511e3789f0b69800d32e2b401d1a65b00d39e5e85c4f2bd400d1b9c3c2eae7d5d00d316445e340aaea00d10d491a72f89b800d13989c6d5efce800cdf8a6680ec1cf200cdd5424afcfb39900c9fdec1698d5f5500c5c88cdad9312a600bfe4b0776633463⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨416,87469,0xcd61200fa91e0c000cd6989a93d06f970000000000000000000cb11b0b319c318c00cb3428e2effcbc80000000000000000000c392ef73c5843f500c5af3afcb8547d000d51d6bb277ddd6a00cfc99d1703264fb00d399ea008b1c8f000cf3e987280835f900d304b352a97f3c100cd6f60a02443e9b00d118285cfaf0f8500cb4b0afe75750fa00cd9e6eb7e808f6c00c73734b253cf4e300c57737810f5627a00bd2b3cbd0292a4f0000000000000000000cd5cc0083749df300cd6521509af416e0000000000000000000cb0cd730db438a100cb2f303451072290000000000000000000c36e53a11119ff900c59fb8f8e65883b00d1a5cb95a3af86400cfc509c43a2f11400d13084b4c764cb900cf3b3a66c24b1bb00cf84cc1204f704500cd6af29ce81f22a00cda474cd6fe60c200cb45fe87c6e4be000cb3993ac8db629d00c72f106511716ef00c31cf294c3cc23300bd0623433cf580e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,89725,0xc9d70790773dfd2000000000000000000000000000000000000c7755ca8cf3dcd3000000000000000000000000000000000000c15212f71b2021800d18ea58b6d7aa1700cd3c667a63d09d400d1173be88c2192100cbad63133f1959700cf5994e6213e28500c9dfef4eebc845200cd6863fd847a97600c79c0864e3a4a7100c9fbfb794e1870c00c33da4ed02c0e7900c1b83603ef5aff500b934118a755d0b3000000000000000000000000000000000000c9ccb55f79dbfe6000000000000000000000000000000000000c769cf574d493b2000000000000000000000000000000000000c12d777fbce386500cf2713e4847877300cd370de1fa203dc00cd9fa33a03ba3a700cba57d01b44a91f00cd0221a122e32d100c9d5882ac65139900cb0ede4a105949a00c7902589024217900c780fd7680ba60700c32b3163a4e2c6200bf4d5ad6acf0ee500b7ff4451c9be3bb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨475,91406,0xcb8636a0478a2f700c993f9c3fe629fa00cb0d811f328fd3f00c90b46f58925ff800c9456fecc81dbf700c71df9324eee38300c74618f930297e400c3bdc69b83b2fcf00c3a4aca0d13638f00bddcaaba27e17b900bb663369023fef300b38ee2172a645a7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93451,0xc32fdc3311aa1ce00c339fac8cb7b12600c340a034d68580a00bf69b089dfbde7b00bfa8b99e6d3039200bfcca44e9a77f096ab766c9f4222430b00b9b4a13e2236e7300bb2417bd76f831f00cb3ef65a2e6b90700c5f1cb09df14a8900c9a96b816f3f69e00c53f3da73c189b200c7e8bcee441c0db00c345275fb4110b100c5c3a036e17f4d800bfe36eed2cb9d0d00c1eee700d3a1ccc00bb513ed05f73da500b974b72638b2ae700b12025dbb87316900c33540d241359e900c33f5f67fb0694000c34604d4061102400bf730d887e8b87f00bfb2169d0bfdd9500bfd6014d394590d6ab79aa579ab5499100b9c51c1a92e6d1400bb2c552baf5027000cd4e11c533de68c00c5f91f6b336211800cbbd91b8f0a44ad00c54405cda86771900c9ffe2e10d15e1f00c34a8bfee39c8cb00c7d9042d7aed74f00bfeccbebcb8771000c5032bd8ded3eb500bb597c3e97cbcf600bb865e52e82225000b1359877c1d98c5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,95128,0xbf59738332fd3f800bf6456a3521d8c90000000000000000000bbae8f97e5bf93d00bbf59b6d4599e330000000000000000000b5200326fd90efc00b72481543b52e5c00c773ecfbe6e17ca00c32017fe7dca3cf00c5e7a258d28430e00c16b1bfc138ba0000c513f263ce7bd0200bf6becdf9494c4500c300780e947bc1500bd128016621587000bf362a86fa3778500b7a0e6bb038a4f400b5e57ec1a57167000ad67d2c2ace26dd0000000000000000000bf66c95b489470300bf71cc68a8ff12a0000000000000000000bbc69814991f26700bd07320a844c6690000000000000000000b564a6ce5cfb88700b740c513e0a30ab00c9858a955530eac00c329104bd7f91ff00c7febae9477cb3a00c176ff74b8c1afc00c721043ec8a36d300bf7978654dbecef00c50c9dbe45441dc00bd1f2162f98e49f00c144db4a9ed158e00b7beb8202e6ed4200b7fc7d62916766100adbe47f257023fc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95651,0xbb939b98b60c254000000000000000000000000000000000000b9146a288ae26c3000000000000000000000000000000000000b1df4ce5604947e00c3a6c2e726f667700bf46b70ee44fbab00c31426e2d55b31000bd9ada14d21120e00c138f394f842a4a00bb9d600da66f76800bf26530577f4fa800b938ded76e1044200bb6f4eb3788256900b3b25839f72575e00b321c0bbe7582c600a97a59a6c6fc44d000000000000000000000000000000000000bbad953fe59d345000000000000000000000000000000000000b92d098c05fadb4000000000000000000000000000000000000b32f6d60689085300c5bac8e259aed3200bf576b5c6b738a500c5213b3a53b622a00bdb1668c3805c8b00c347c61e6684cca00bbb79c2c7955f4700c13443b41a4374d00b9525fb6561a1ee00bd80b44db89782e00b3f1c271ebe224400b52f79fccdad39900a9f94d2d8552f88⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨826,95690,0xc1f5effb7c7c70600bb8eaa0cc12db5700c147b5b8f9319ae00b9f849ccfbab73400bf729b07af7612000b7ffe95b0091e9900bd58a1969a5be4f00b57fc1008261fd700b99b7f6408ac76200afeed2011f6cd1e00b13d149e52732a800a5f811071adfa2d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨473,101294,0xb53d8732aac986300b547fc3a6faeff800b54eda6cdbdd6c900b17785afc888bf800b1b33e70ca1f82800b1d545c39507aa76aa9cfdbf3c92077600abe8b34d76ef17e00ad44b2333d4350800bdbcfab4dc3088f00b92cf57832b190c00bd1252d096a45fa00b765208d536b93700bb24d174512f0fe00b5538845e64ea4800b9008b6e157538c00b1eadda84ee48ee00b51fcec3d9e15e700ad75de52bfa7d9a00ad05e0c9804b1f900a363020515194b3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,102074,0xb17bc6e1a0670d200b1871be61dc62420000000000000000000addc13e596414a200af1102dd3d14a410000000000000000000a7613ec72da763a00a9478bb0dec857700bb08fe008bd1ecc00b561402deff2d8300b944e2de12e2f9500b3a18b11555481200b75b6100e0b087800b18f012d08c087a00b53726df954eeec00af284c38172d9f300b17aba2bdc0383400a9d042a0ef117e700a949a4761b21f97009fad971e094a002⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,102068,0xadd4d6ec89cee52000000000000000000000000000000000000ab3d614f7dbb178000000000000000000000000000000000000a51dc1b50a17c5500b73cdd9ec92891c00b1a36e2bd3cfa1000b585311690dd0ef00aff172cabe7bb6900b3a2bc537c5001100addf531141f1d0200b17acafd2e1b32a00ab6299286b35d7000add03d8cc477e5f00a5e955a6b1f6c8100a58132b50df2fcd009bc8ef510a89a8e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,102257,0xb3812323466db4900adf91c67b4865a900b1d7b53be04209500ad2a7cf1dee6cdc00aff8229c4624f2300ab1c804ea54f81700adbe899a14c149700a78fcad8aaa78f900ab0121622571c3200a1c7a22c5c6228700a19a30cce0893510097acc8b5c3c2a5e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,103441,0xa7323ee0cd7648700a73c50205a1a18100a742ecca0fc769f00a35ca045b0e1de900a39528c0990da0a00a3b55ef95ba3fdf6a9b8505e89eb36da009dada3e86ab6be0009f1d57a8c726dd800afd5b53f52ab0d800ab2f5780c3a492800af1b7905fa1bd9300a9605c8280da7b300ad27f7097cee4d600a7476dfd3d8342600a9f8b7d6ef5642900a3c9cfbb0c9e5a600a70e5eac36247f2009f4880ad5e10a60009dce750f86342ed00952dc84e6606395⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,104426,0xa36b09a4e01c5b100a375f5cdbba3a2100000000000000000009fb620bcf1bbd67009ff7ca0bf4d39bf0000000000000000000993bd4d114c189d009b246962ee0e18000ad168c8abccfcb400a763bd15822e84700ab4d9b74d89eaaa00a59a7c7e30dfcde00a95ba8731a5b60d00a37d91f87734c8d00a72e24aec9030c000a111c3837699bc400a361da69cf9c748009b9c79d071351a0009b30258868feb0100917c236d55f5bf9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,104553,0x9fbcd527ba802520000000000000000000000000000000000009d23e90b9366f1100000000000000000000000000000000000097040bb6ad6d8de00a94ae2690aca4d600a3a39ef78cfa4f700a78c8eeb4aebbee00a1e55160af7028500a59f9babbd2feaa009fc6e421946f93300a36d86a0dde5fee009d46a025e061476009fb3289a77e8bad0097b9901f810128700976cfbd22877268008da2841f5380001⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104689,0xa58ea181b915d7d009ff569201fc890a00a3dcd83bce6c89e009f214ecbff48c4400a1f1738bb2a5a1a009d0d09eed2799a8009fae411c84c87df0099716411b082bcb009be5d0a62ea92c20093a293b8074ec9b0093893ec33342b4a0089716f0ff22867b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105396,0x9924a2291640c3b00992dbf6b2abb33e009933d4848e149b100954f571eeec9468009581b88c7c5a82d00959e33bb3767e72008d7212c2fe9407d008faa343181bd9ff0091118435484539d00a1dbf196fade74c009d2a829a150deea00a119fafcff8fb20009b5460ace8b5bbc009f217cc0078d9a0009937dbad796764c009be683bb52c7fcb0095b019e29287859009903ccd1f8b67d9009137d584aaf3e75008f973ae10e708ae00870cc92f8d91c67⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105696,0x954fdabbbc0827f009559ed83a39377500000000000000000009190d2541b03f960091ccba221c4f02c000000000000000000089b66f9f11499ef008bfca83b8955054009f0d9daa5f8398a0099514316348d076009d3e9753ac2f27e00977ff6d003be1ed009b47e2cbd0ca224009560d77ffd66eb90099197263830a74b0091f3fcb52cfdf0d0095449815fa65458008d6b21ecb61a5ae008b5d22cb1065981007db3fed700502c4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105498,0x917db2677093a680000000000000000000000000000000000008ddebaab1b79c4700000000000000000000000000000000000085daf374f5aa9dd009b290f1d0d6998d0095737268b74d5ef00995fdc9d94760eb0093a84bc28456d8f00976b820ec3d8445009186b8771c82eea009538f146a5d171e008f0ed0fbabfb5bd0091614e9e442457d008932c715c7c6f0400833b5fce2bf9327007708da129a051b9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105758,0x974688f2acc99cf009197db0ac7f4c8c009580a4c2f4ccead008fce444d275066c009387547f3faeed4008d9f04dc8bdfc3f009142ad5e3931245008b03fa955425b08008d3d937e087ad120083164a9fe469b5b0079eb9b08b62622200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107558,0x8969afaca73189900897cdff6ea477b6008987bd51b02b050008527a9524d2d1ac0085803d60422bf5d0085abd9390a4585f007957de5c82a11b1007da47fe880630ae007f1fd38eead421000935be62c9687153008daf742b9ca13e800919023c7f4a7392008bda728d9677b3e008f84133a48eaafd00898f247a496a040008d23123c438191a0085c76600df03d3d0087b9569449d2c06007f4db06dcc75d7d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110133,0x85512ac3cad2fe2008561e3f2b35dbf80000000000000000000810aa07758ade8600815ed58bb95bc7600000000000000000007503043345e3bfa0079b19b28ef40cd2008f59eaae52abf8e0089a8adf2220d86b008d8392aaa3af1a00087c5749eb2291b5008b6ba5ab62dac2800856cfb2387fec3400890a60d61705b74008192b89f95a8ff30083b89e151f83522007b58170098659900000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111987,0x813bedf9b5899cc0000000000000000000000000000000000007d12be7e399a19c000000000000000000000000000000000000710b16f1d0a0a89008b46518ab6ddac500858dbcea4f1d4e300896783af0964f810083a13556a50e33300874b5eb8a231311008148921ecc34fca0083e1242a9afdd39007d5dd3986ef8e98007f9f74ad183a0440077032edd5a0ef740000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113243,0x8729ec56fe3c1c10081695de6e8a56fc008544329245ac98c007f75cbd5a0e387f0083256d447a76624007d1e7f480e95c6d007f9bdc8237f418c00790f18a6c6d1e3f007b471beb4f58db6006d3f4cad31dae9c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1007300864304201505475466221160895435030062120311803347182448716

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
