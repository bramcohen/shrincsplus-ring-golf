import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,27⟩
def factors := Factors.ofNum 5280 9807 5956

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨523,65538,0xd5c12925b2782e700d5c1e78926e44800000000000000000000d721cdaf99618a900d72461bb9e5843b0000000000000000000d73d7e361e958da00d7514e0b9b5bd0a00d905c541ac0da2800d3fce44c4d94c7300d95d64de81f5de000d553bfb3a81662500d9d1a8043504d4400d5c2693f041a6b300db351ce665e847300d726049333f617c00db911be4d49bfbc00d75d6e0cc77560c00db9f160a1bc71c500cfe57a03a905ce60000000000000000000d90aa2c29900b6600d90b14b8a8e49b00000000000000000000d957e1cc4ad6bd400d95af7f80e67fa30000000000000000000d977e290d34f71400d98f9a476e86ea500d755e51fed6d37100d72e45d4f2923ee00d7c84cd043026d400d79381bbe60e6fa00d92feecdbc2b7b500d90b625cc0b9ceb00d992f406379aa8b00d95ced62144cc3b00db03a177ffde78700d99e1e37d5ca24900d9f4174a8908c2700d1e8e07739397f4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨667,65538,0xd7179b6144a75f1000000000000000000000000000000000000d5e7e70424e58de000000000000000000000000000000000000d3970bd4c59e67700db1a1594aa0251300d70326a37647b3000db315ae46a4cfe700d7168c7c02d349e00db3c8aa068cb6e200d7188747d5ae4f100db2d96ea8275e6b00d5f03317f1e8f6200d9c1cc0b04d251600d3e93fef3d770db00d504832206eb4ca00cbc5edb713f6d36000000000000000000000000000000000000d94befbbe89e340000000000000000000000000000000000000d92158625756802000000000000000000000000000000000000d5df06fa46bbb3800d974ec9d33f084b00d933ddba8ed58ec00d994485501c9c0100d94ad3bd55b04af00d9a3d202d058c1400d94d0a24160c7a300d9911bcf056e48d00d9264fcc018196400d92ace36e959b9900d720b7e52b326bf00d347ae50e43c98700cf04d29382bfaf6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨503,69691,0xd975e569380ea9800d923072b741002e00d956965d785cd8200d9054216ee144e200d921bcff3bff35600d79f9689063520f00d7acfdf093c09d300d70ba094982b59f00d5c7cfc6a63311d00d3581de53e14be400cf376de2d4f8a1300c94fcb219b0582c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨365,77677,0xd55dc832535e71300d5652291416ee3200d569f6dacedd7b200d33ba8d8b1ccfdd00d36180f37bc18dc00d3771119d88fcf642cb5ea159e74eb8000cf182970d09aa9800cf82af87a326be300db95516835435b000d754329ef8581bb00db49324b7d99a5700d70daec05d779a300d9e23f43bfa03cc00d56d4121053eb4000d92c72cd4bce3ff00d384bffd781e4a200d700b7667cd35b500cfc3e10d255a2e700cdab295f8a2f10100c53cd4d96fac4f400d55e968f2029eb200d565f0ee0e3a5d100d56ac5379ba8f5100d33ca7a31ebacae00d3627fbde8af5ad00d3780fe4457d9c842cb699b0e6c7e75900cf19cec0835743f00cf8454d755e358b00db10b1f6ac9286d00d754dd41a4e055700d9bcf1b7b76e0c100d70e3a662ae736100d94727ff6ee368700d56e0f7dd20a2df00d79a3c802ddc56600d385bec7e50c17400d56196a0bbf452b00cfc5865cd816c8f00cd196465e3bb59f00c54014f12e6a8b1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨594,83328,0xd306f741561069200d30c69a88b4a1090000000000000000000cfbb3321fdeb0d500cfedc04f85019930000000000000000000c9074099011c55400cb535cc493d1a1e00d96ee811ff518a600d52be036ff2232500d915326ed290d6700d3b8c491a76f4e000d776654df24fadf00d3102f6b14865ee00d5adc5aa2cabb1300d1079bafc89b4cc00d353e31348e3c6a00cd002e8dc73d10a00c9cfcc02b94f07100c1618af855a7b3c0000000000000000000d30835d32f935be00d30daa9d398c8200000000000000000000cfbdc3c93c5806000cff06563ff492960000000000000000000c90d1dca41c1d7500cb5647dd965711a00d7f01fa3435fcf700d52d1edf2b25ed500d778aaf18c2aa4f00d3baaa43141637b00d5fe90ca086828d00d31171ffea7d88300d526c1548ca082800d108f4b52a21b8600d1d57b52972bf1f00cd01cbd02a8dc0500c941db7143c763e00c161d69cbfa97b8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨633,86953,0xcf6af44ace22677000000000000000000000000000000000000cd28b2a738b1ba8000000000000000000000000000000000000c5aa4d85a1d1ad200d71a731d686163e00d1c60d336c8e94300d59830044f3564300d13e4d9303d4de700d50557768d05ae500cf7142d0b5ca7b600d31918f81ad2ea500cd461e393636f7f00cf90ebe98199beb00c7d85918fc53b1900c70394fdbc529a000bd46480f1e29ae6000000000000000000000000000000000000cf6d8a6d1471ff6000000000000000000000000000000000000cd2b191932424da000000000000000000000000000000000000c5b25fc598396a000d57f1113e6b541400d1c8fe5ad3d2dbf00d516435f8d9fa0200d1406dd4d3e0ae000d365a583ccc11a700cf73deea80b6f8300d18325c7a2253dd00cd489cb454c762f00cf167428e3ae62500c7dcebc4f4dfd0f00c56bc54725a78fd00bd44792e1dc106a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨690,89820,0xd309a34f008501100cf38d501ccad72900d1745b4ebd3d2b400cda559951e640af00cfc75b2a9f6c6f600cbcabf9ce6220f600cdc9757148bd9f400c967129b4aa240700cb1c5f9c3b5a85500c350428c6d4d22000c15d910fedc2b4800b7d44247430491e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨570,92818,0xc7dbd8cf84fc63100c7ec14891ab954900c7f6bde5976a9eb00c50eccf40089fc900c54193618668d7a00c55e81b53229c2542bbb07ac2cebe80800bf245884900d7c500bf8c6ffaf4118be00cff1d29f07c6df000cb85b56fbff100700cf4dc4bdc3c438400c9f62270571b31f00cd7fe6f131e0ee200c7fe01647459a6900cb5ec371cb33f1200c570dd7f4a77d6600c76987482a02fef00bfcc2472f799e0d00bda7cc3f78e152e00b52ecc6f11ed59200c7dfefaafefa41d00c7f02b6494b733600c7fad4c111687d700c512559a4278f7600c5451c07c857d2600c5620a5b7418bd242bbd27d8aefb36c000bf29fc2c73b7fb900bf9213a2d7bc0b000cfe0c975ef3e2f400cb88671641e505e00cf44839f231434700c9f9b711ffa21e200cd7767712dd6c8500c9010c1ff72bc2a00cb5b1b7f5b1e6ba00c57466258c66d1300c7713bd07922fa400bfd1c81adb445ff00bdaab4dc6d01cba00b536b79bdb775bd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨552,95327,0xc502a74243f9ab000c50b407146676960000000000000000000c12dd5c5e4a206100c1656a84166e2920000000000000000000b94aef11d30942d00bb705eb210bc69500cd1e8235633b4fe00c7bba1cba13b3eb00cb75f0de0af225100c715c7ca69afdf400c9a2410bbce999c00c5113ee492e83c600c77abc1e9aecbb300c18a8bf0a0144ce00c3add60dd4e653600bd0e7641d06f8d900bb0850be9000bf800b1672e52f6d8ce80000000000000000000c50ca28ab66c48800c51547d468ed1a60000000000000000000c13eb8ed5ad9cac00c1769632405adcf0000000000000000042b9a66fc456fee0b00bb91418bfc3d8e000cfe63f0b8b4111200c7c9974d9bb8dc700cf3d50d0ab51d2000c71edd24c584e7000cd62eb2a31e249f00c51b4e86d2ee36700cb41623a087efa500c19be5a48d68e7200c76cbf2fe4b522a00bd1f6fc0f55928b00bdc094c8e974c5100b19ea48865c1483⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1231,96496,0xc11e9323db2ccbc000000000000000000000000000000000000bd6ee643bb8ef46000000000000000000000000000000000000b7050f7462cafb500c93ac5712699c2c00c3e4e636691ef0d00c7967c7fdac2b1c00c32ca1b61e194c300c5c37cbde1d50d900c12610c21cb529e00c39aa394cf5a46f00bda628bcea299d500bfe10ab9c37d6c200b904976e70a721100b71e494b3e8552200ad5c34328576b5e000000000000000000000000000000000000c133df01113fb56000000000000000000000000000000000000bd953c302e328a1000000000000000000000000000000000000b764332435663de00cd0b1b23303d62200c500ed6b91ded2f00cb58eecd8e664e400c33fbb15f4441b000c97f1e8e30ee86900c13b89b055fb18c00c75c74e77aa41f400bdcd8eaa3043c1800c39832d5fa3f21f00b931373a609d67f00b9e5de73eb4353e00adeb021e117c94f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1390,96948,0xc920a13e866d28f00c11e4db40748f4f00c772ec908f9605900bf63ce4115e4ba200c59911bcf84e3df00bd5e1cef52d3dfe00c36dd44ff46d1e700b9f072e666ac6fe00bf9664088eec9c600b51d7880dd1c24900b5d459edfdaae2e00a9cc3e336f9f10b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨810,117075,0xbb4fe7b1a4c5bd200bb5d2c83308e68200bb65e3721aa56ba00b73f52b0e13ab0100b779a61a93f894c00b79ae1d1b57dd9742af05038f29a0ceb00b13fd64ef3f99eb00b1b1c03cc41ef5300c57e2422e4e16e500bfc29dea24c34dc00c396c01c046dd9c00bdcafc84aee824200c1704b109d7491e00bb6bd35d986e27000bf0de41eabe48dc00b7aff882a0dbf7900b9e5b81cf52386d00b1f77794a1b5d2600b1146c0fa2184c200a7148bd105a1bac⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,114365,0xb7601c9d57cb66000b76cf103b0abfd40000000000000000000b3684267e67d27c00b3a8c473a83dbb40000000000000000000ab5dccabaf5abb000ad85c336a058a0500c1748e4061efa3c00bbb35c65d67112400bf95f8ee186a25800b9c6daaa96eaaef00bd7b655887f527c00b775e78ab085ac600bb2492cc7c176b200b3d3d6e363c53b500b7265382b0c028c00af214a5dc1c89c800ad2615e3d9b039e00a32f07e312ec74e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,112638,0xb384173ee8231f1000000000000000000000000000000000000afb5c9f0418dd96000000000000000000000000000000000000a9073e21556829f00bd7c05563363f7600b7bbed1652fb8d200bba521ed37ff05500b5d8b3fbdbc285d00b992a0d38168f5100b38ebc1af081f0800b73ea7f12e9869400aff66e08fa5f0d000b348c3e813f23f500ab0d519b6861c5300a94078ed607c34c009f19164bbcac655⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨346,111886,0xb993ca2aa834d6500b3d578c3a16e0cf00b7c1ffccb921f0200b1f68715ba9772800b5af212e9b81d5e00afa6de6562b08f200b34feda3b69720c00abf6b8c32323f0600af4377c3df44eb500a58a50aad7d478a00a52fcbacbfbc2ba0099aca9aa36d921d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,112702,0xab909f77fc9453800ab9f962a3efd49c00aba96a0e8aab02500a7753838aecc85b00a7bc4ebe4e3d5a600a7e4d0034e9bae8429dec4227967aaa900a150d3f13b7616100a1cae414328e46300b5b295e74a83c4700aff39602dc4c8ee00b3dee591d0fe09200af077ceac3c256000b1c0791f17c61de00abb01c1df5360e900af4daafd4b422c700a7fe83fac3325cd00ab1d9a48115460100a30acc196a1d65500a1104ca68e8ba830097167d7e976dfb4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,113761,0xa7a3da3d81eca3b00a7b2d349c3944af0000000000000000000a39934901e42e6c00a3e68c2bba08c1500000000000000000009b6e8433da55adc009da08f510eceac900b1c9abdd04e50b000ad0414da6e3bd3400aff4329c0ed8b8300ab1046fbf9a13a900add2bff4b91981c00a7bd46df3f115b300ab6179f78a85e1400a50d1d9ef83cce700a750fa10fe0c0b3009f34e34ccfba640009d44bdb86bbb47a0093436db240fa44e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨287,114028,0xa3c824f55862d880000000000000000000000000000000000009feab9ac4c5fd82000000000000000000000000000000000000991b56048c432d500ade1159a0dc29bb00a90f65cbcc4c48e00ad06c46f2ad991f00a71c72954d5ae2a00a9eccb68bba2f5f00a3d4b4faccfd78600a77a91cc874636100a11b890acb441b900a3759d10cbcc044009b228e2815911b3009969f4c268da2f9008f3138c93f3920e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114172,0xa9ff17aff84012300a51e32d640fb44200a916b6f60d0fbeb00a32b71b15b525d800a70464d3d6e3757009fe9f12204a061700a389cd65d8f9268009d18b812865344f009f6f1cf9aa5248a0095acd6e9460795800954b58fb35206030089bec380c1b8c4d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114953,0x9bd08257087ba55009be11b656a70140009bec2f00acdb6b10097b0929a58486580097fd256ee06005d00991437a8b81980a008f30453f60c4fb500918f371e6b670a100930580dc8d7c50c00a70d6a83fded18600a12ce02fa66c78700a522e4f1c55c1e0009f36b15cda823aa00a30ac6ea4ba6765009bf384d47ef787b009f847435ae48b82009921d1df3d08973009b4877fc19dcbd100932cc2abec9e5d50091239e3f2253d5d0087384eb47b4dada⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115398,0x97e6a542b45210a0097f775dd0ee82aa000000000000000000093df0ed4a7cc0b200951a1d20409d65b00000000000000000008bbaaa1b5a50b3d008dfb2d9f3f1bddb00a3142bc7ad54472009d33e8b871e756a00a129a1bfb5d9649009b3dd596dcddc27009f125a7690ae80d00990184ec0243eb4009b9b4c4be15e6110095361a00f391ee200978801e1d02cdaa008f69abb70e4e151008d6b86d8cec73d40083799f2b9d4bc29⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114892,0x95037bf48f335af0000000000000000000000000000000000009117359113a6825000000000000000000000000000000000000891a00777c7098d009f18444c952d77300993893b4af32796009d2f965cef01399009744e4a23105749009b1acd552ef0c0400950a77c1330673c0097b04abc1a9a225009141bfcca33af070093a9e52449b3e50008b4724f1854b9320089069bd236cabda00796ba19486e4304⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114524,0x9b1a80abd0785f800953b1d7a7d723d7009932939181667eb009347fb9b9262f1e00971cf2e7991a66a00910ac120872f9cb0093ab665fcbc31e9008d2c5166796fb87008f82b7ea221fbee0085525d4f6960151007f25e7b99037f1a007131f3248bd74fa⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115469,0x8bc28bbc3bb4bd6008bdb3681b08b282008be92df35ab747200875f2d615a966020087c57fec17bcaf40087f7dffc82d79df007ba7b4e8bd8943800810056157e304a900815ea8a7185ede700971a001bf39dd180091396ff8aab41c900952de3677534c88008f404a7c0a12f0000930fa662d67813f008bf2b22f845c1cf008f7bf40fb3d58ef00890bd98c9911b32008b17f78445f431d0081966bf306caa1c00753afd42b8e11df00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117100,0x87a4569582538420087b975d32e3d01600000000000000000008345555daac85b00083a769ab7cbd3eb0000000000000000000773f2761877b89e007d0853715fb85e500930dfe833be7448008d2a4874d5d919d00911cb231cdc378a008b2bbf1e81f2a5a008df77df68c0a4ee0087c7760ab471c6d008b5eccd5e34d8520083e3dc28f15e3bd00871c4a937eaaaf6007da3345d0bce67f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118134,0x838eb5b16d5ee820000000000000000000000000000000000007f5514f5be8d9c2000000000000000000000000000000000000734919f954f0fcc008df65fa6f6afe8400891472cdb408f76008d06a8e4b4313d7008713794ebeb9a990089cd1d7ecbd668800839e93edce65b260087418e5b4c232f1007fad506520c7e2600830f7cb830d27be00793bfedfdd943910000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118863,0x89cb92de67fcb550083f870219f3d68e0087dd0c8fc0538cf0081f25143003fb9000859d644739534b0007f6f0a4c63af7ac008317964c0958034007b537d77af00b5d007daf09854c971ea006f896ee8e1c16dd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 189634118650065025758460016366509152921014272481183556106934602

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
