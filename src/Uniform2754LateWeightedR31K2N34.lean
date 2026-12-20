import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,34,31⟩
def factors := Factors.ofNum 5280 9807 5956

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨523,65538,0xd5c129259c670a400d5c1e78910d323d0000000000000000000d721cdaf8a31f5c00d72461bb8f28aee0000000000000000000d73d7e3609b421000d7514e0b867a64100d905c541a0e149600d3fce44c365621300d95d64de728a77600d553bfb3981233700d9d1a8041fbb00900d5c2693eee0946f00db351ce65739c6e00d726049324c682f00db911be4c0619a800d75d6e0cb293f4300db9f1609ffefe0e00cfe57a01de127730000000000000000000d90aa2c28bcb4bc00d90b14b89baf3070000000000000000000d957e1cc38a8bf300d95af7f7fc39fc20000000000000000000d977e290ba5033d00d98f9a475587acd00d755e51fded49ce00d72e45d4e4a85af00d7c84cd02edef0200d79381bbd2e1ed800d92feecdae44d0600d90b625cb38464100d992f406246e26b00d95ced62021ec5b00db03a177f2a90dc00d99e1e37bccae7200d9f4174a64acc6400d1e8e07513cb7ef⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨667,65538,0xd7179b60ffd140c000000000000000000000000000000000000d5e7e70393de240000000000000000000000000000000000000d3970bd3b918ad900db1a1594719278e00d70326a33f7507d00db315ae429e989800d7168c7bc494f2100db3c8aa020b3ac800d718874790cd10c00db2d96ea349a04600d5f03317607ea9300d9c1cc0a68ff6f800d3e93fee2d01aaf00d5048320233578000cbc5edaf75d5d52000000000000000000000000000000000000d94befbb966662a000000000000000000000000000000000000d921586200c0e90000000000000000000000000000000000000d5df06f9065a25b00d974ec9ce96a87100d933ddba4d55cb400d9944854acb788300d94ad3bd0b5508500d9a3d20270fe68100d94d0a23c3c757500d9911bce9e40f8900d9264fcbaab0ce400d92ace3681ddaf300d720b7e488a67ce00d347ae4e69741fb00cf04d28efdbf846⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨503,69691,0xd975e56788bc67600d923072a366ac9700d956965bd5292d100d9054215bd99ee200d921bcfdb94cc5900d79f9686e346afe00d7acfdee0480db600d70ba092df799b800d5c7cfc2fb04cab00d3581de0f6a6b7200cf376dd602896fc00c94fcb03f02186b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨365,77677,0xd55dc82c20067cb00d565228b0469a7100d569f6d48b7d3d700d33ba8d0968c9ab00d36180eb223009500d37711115b7c6ad42cb5ea150429990200cf18296219f1bcc00cf82af779964b7a00db955162ec1c7ef00d754329a47ff9a200db493246e133e3700d70daebc5a7ae4500d9e23f3c3a4c65300d56d411abd89fe400d92c72c7c2eec2a00d384bff4e482c9900d700b75fda5639e00cfc3e0fc4c1043800cdab291d0c5a95d00c53cd486894d81500d55e9688ba29ef900d565f0e79e8d1a000d56ac53125a0b0400d33ca79ac46d3a300d3627fb55010a8d00d3780fdb895d0a342cb699b049e8949600cf19ceb1622282200cf8454c6e1957cf00db10b1f320b73dc00d754dd3ccaedb0000d9bcf1b1826933f00d70e3a6205c7e5a00d94727fa59f2b3200d56e0f7757ad71300d79a3c78a79124c00d385bebf126369000d5619697a369b0a00cfc5864b944108d00cd196458282d2cd00c54014e7258ac10⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,83328,0xd306f73573f821500d30c699c94febc30000000000000000000cfbb330555288bf00cfedc0320c4d6f80000000000000000000c9074089e23b87600cb535c94d0c842c00d96ee805e482cc200d52be02c94793fa00d9153264f15be1700d3b8c481018427f00d776653ef682fdc00d3102f5f10634bc00d5adc595c43d23500d1079ba0c922cdc00d353e2fd024b1ed00cd002e73c365bef00c9cfcb4e9a1dff700c1618a3678f55f00000000000000000000d30835c6eb3714600d30daa90e0673cc0000000000000000000cfbdc3ac376695c00cff0654625580510000000000000000000c90d1d8b4903e0e00cb5647b16e78d5c00d7f01f92f378cd200d52d1ed44dc8fd400d778aae42fc467200d3baaa31c5ca8e900d5fe90b5b1cd74700d31171f3831a5c800d526c1469ed54c700d108f4a5f87028300d1d57b33f4def5e00cd01cbb7ea4121c00c941db4b4f5c3dc00c161d5e16a34b7a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨633,86953,0xcf6af41d046558c000000000000000000000000000000000000cd28b272a0aa027000000000000000000000000000000000000c5aa4c930c7cbdf00d71a730361a2c0a00d1c60d073786e1c00d5982fdbb009aeb00d13e4d71536e9b300d505575949dff0a00cf7142a2b419bfc00d31918d29e10e2400cd461e0398ea58200cf90eb9e07aab3a00c7d85870e90b49a00c70394b424e70e700bd4647b6361c830000000000000000000000000000000000000cf6d8a3e12cf404000000000000000000000000000000000000cd2b18e428bccef000000000000000000000000000000000000c5b25ea1b5f4a1400d57f10f0b86bb1500d1c8fe2cb6e82d900d5164343fdb20d500d1406db1e450aef00d365a55bebbb88f00cf73debb4558a7a00d18325943366b3e00cd489c7e41d42e000cf1673f49345b2d00c7dceb1ec8b9c5b00c56bc4ea35b1d4700bd44771a6889a96⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,89820,0xd309a310415a67700cf38d4b0daad99400d1745aef5e080be00cda5591e41208a300cfc75aa5c9b9f4700cbcabf029c9c92f00cdc974ce77986c400c96711f38a8592e00cb1c5f0687befd300c35040c14cf169400c15d670f6f6901000b7d4061e48f4106⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨570,92818,0xc7dbd72ec0dcb3800c7ec12e2e0f047a00c7f6bc3bc7afddf00c50ecb55d07768f00c54191ab9dc5cd100c55e7ff1c57641c42bbb0735dead913100bf245361cffa35a00bf8c6a4a13c7ff900cff1d18019b800600cb85b482754ec5e00cf4dc3ea7937e0100c9f6211c537f76a00cd7fe5d54616a4500c7fdffb8333b43300cb5ec220139445a00c570dbb34a225b200c76984b276ea5d600bfcc1e6b1bdf8c400bda7b75ef87fe7600b52ebd10d8323da00c7dfedea258249800c7f0299e4595dda00c7fad2f72c5573e00c51253df8c4e3b100c5451a35599c9f400c562087b814d13f42bbd275e0c69736600bf29f6d4ab10c6d00bf920dbceede90c00cfe0c862050242100cb886614344043500cf4482d30d91a1f00c9f9b5a2374107b00cd77665dbf068e500c9010b39cbf06ca00cb5b1a35c63d3a400c574643d05f92d500c7713949329ba1f00bfd1c1ddf6f61d600bdaaa2c741c838900b536a6fedfd6fbe⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨552,95328,0xc502a526b90cdeb00c50b3e4fdf425480000000000000000000c12dd18407d9afb00c165661132261da0000000000000000000b94ae9f612de3d900bb7053c6e9fa05c00cd1e80bacbabbcc00c7bb9f5e73fb5dc00cb75eeb74742ae600c715c612606868e00c9a23e2e1494ae500c5113cbf21f810d00c77ab8b9bf75d3000c18a875dc08413000c3adcfc3ac13f8200bd0e700023860af00bb084a0b1681ccc00b16711e685726cc0000000000000000000c50c9fdd647f61f00c5154520dbd07f00000000000000000000c13eb3a76e7ec4b00c17690b903168e60000000000000000042b9a66954b4c1cd200bb91345b01e34b900cfe63c8904d89ea00c7c9941aca6422400cf3d4efd4e5c39800c71edaeb485322e00cd62e8bba23eda800c51b4bcefb534ea00cb415f58bed3bf700c19be009e16118300c76cb9d98eb942100bd1f68575efc76b00bdc08969815a99c00b19e987ddd748cb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1232,96496,0xc11e8e2954c2c96000000000000000000000000000000000000bd6edc6094e2c3c000000000000000000000000000000000000b704ffdeb68319500c93ac1e1ddca59600c3e4e05e9dcb05200c7967756c2b052f00c32c9d9cc75124f00c5c375f6ec1fad000c1260bbcc23bd9100c39a9bc503baf0300bda61e7f1e436f200bfe0fd225af894700b9048aadff3975c00b71e29451d3a85e00ad5bfe1d8c05b71000000000000000000000000000000000000c133d816614b957000000000000000000000000000000000000bd952ea064a8222000000000000000000000000000000000000b7641d01249cce200cd0b181de5f081600c500e93d2340c0200cb58ea6c835d17a00c33fb54ed57390000c97f18cdf40631300c13b82b860497e300c75c6e46825655600bdcd80b0e2481da00c398274d732a07f00b931263adc3339600b9e5a81a83f2ea500adeab75a3d2a769⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1391,96949,0xc9209a52eec4d8000c11e43aec46d58c00c772e2b1fe7186900bf63c07d140bfbe00c59904fad281acb00bd5e0c898739fc600c36dc5f77c4677700b9f052b697b939c00bf964c64d23e63f00b51d5646cd8cc8c00b5d3f1f1dda45c200a9cbc62fd90a887⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨811,117080,0xbb4fcfa1041f9c100bb5d13d378a24ac00bb65ca59e63731000b73f2ed83202be200b7797e79d4a874200b79ab8095f63fd542af04bbc997c9e0f00b13f9668e753e1f00b1b172ae5158bed00c57e1dcc6bca65c00bfc28c1cc87618d00c396b4d8c66ad2e00bdcae4dbd76307900c1703b7a2be5d3700bb6bb9fe346b90500bf0dd2de7f8726900b7afcd5c45fe77000b9e584260626c6700b1f721aa5bac47200b11418b667da52700a714006b409f20c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,114372,0xb75ff57b4336af100b76cc916744b39a0000000000000000000b36803ba3c5726600b3a8806085cdd840000000000000000000ab5cfef9718e20400ad854c568c42b6000c174845f6ede25400bbb342aaa8a0f1000bf95e687c950ccd00b9c6b6a26a01a9b00bd7b4b23577631400b775bf1061817f500bb24751fd7bad9100b3d38f40255542c00b72624c8efccc2600af210133721271200ad2551c241994c000a32e18717455f6a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,112649,0xb383d33c7d0af9a000000000000000000000000000000000000afb555b23d25afa000000000000000000000000000000000000a9066ed96aa372200bd7bf394c3bbff300b7bbc24186f2e4600bba501e1f98154900b5d8778f933176200b992735ee5df14200b38e7729fc49dd200b73e743c96f442800aff5f2bad72cd0300b34871d75cc8e9c00ab0cd73b2d0252000a93f48fe58d03f9009f178ec7ced94ef⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨351,111903,0xb9939fc67cf379800b3d526e91f4097300b7c1bc74e39bf4400b1f617472a1245300b5aec789812f33100afa660f740b4eec00b34f8baf1a5f1b600abf5dd402bb571100af42e17f4ae407300a5889e70744f17100a52d96c83f1935b0099a81e959fa05a2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,112729,0xab8fb9b02e7347400ab9eabf23099a0700aba87cec3a7194200a773d3e10a60d1400a7bacb5c588ab2d00a7e33af1a4dddd0429de63bfb781bf3800a14e5c60f15764000a1c7e618cda8db900b5b239f12ec4d9600aff2f29dc80a1ca00b3de5afd0cc28f700af0710427707d3500b1bfc6dfdccd7ef00abaf2cff3976cfb00af4ced51b738c0500a7fce3affb3522300ab1c7e1b3542afb00a30923f9c6b824e00a10c83ca7f5bf4e0097110a39e0b6ea2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨270,113809,0xa7a25f865f42a4e00a7b15190dd8a5180000000000000000000a396dc4da147f4800a3e402a30120e3600000000000000000009b68d2ed9a3d426009d9c52b7336ce2100b1c916e285070db00ad0390867d3f33200aff34f0593b839700ab0f95a5bb7c34000add199061bc13b100a7bbc04d3d5dff200ab603d2d876987100a50bc8a6ba43c1600a74f1a11831b0bc009f323da42af3f85009d3ee7a5fcdd88800933c46858d2068f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,114100,0xa3c5dfe39a0ce9b0000000000000000000000000000000000009fe70afb5ddc9f200000000000000000000000000000000000099167451761088200ade0267d73bf02800a90e9bc8b137cd500ad0610cb6a455d700a71b64b6dd427f600a9eb0056189c4e100a3d267290b7e66100a778abcd55db33e00a11990bd61b189e00a372d386754b555009b1f0fd1105293b009962dc5d1ec4910008f29da8b4577112⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨324,114269,0xa9fdac96503a81d00a51d0eb57cac8ae00a915ad32a176f8000a329f0a7643cb5c00a70319e6f29f8b3009fe6bb2ecce920200a38728a42bdaa11009d161e3329f851b009f6b8141957c82b0095a53a64fa3751b009551d47f3ddbeb20089c70cc78dfaa67⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,115351,0x9bc71c80d862a08009bd855b7ff8b95d009be3a590b9855e800979bb235b517ef40097ea59f214edd5800990b9581b0b129b428f0c0143257235b00916a52429b8f2e80091ecb7291b813d200a70f034294040b700a12b9de6c0b7e3800a5238f2fb8e8199009f34442b0cfd9c600a309e944f4b5c1c009beb5a7c78ab1c7009f80857ad7083c5009919cdb48aa1801009b3fd7ffbea17a900931e424653bbff600912e8a12c97b41f00872a52b0761f4fd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨241,116352,0x97d9f01dbb8c5e40097eb086ed795825000000000000000000093c297c12a5a87300950c08a76a2edf300000000000000000008b917156a2768d2008dc2539d0221c4600a319d3d7ee5044d009d344b9b3b5344700a12d110552394ea009b3b5277c13375d009f12476894990bd0097f6f7d4c0b1c80009b956bde7f5ef7a0095289840686addd009779421b0a48ee0008f4cdfc1c53aed6008d6a07e29b6064500835c39969cfda8e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,116449,0x95009f01fe9cb86000000000000000000000000000000000000910e3d7972552ea0000000000000000000000000000000000008936deedee9380e009f25630f13eeb4200993efa8441355f2009d39cf0abcd2b3500974744b6a1e2f9d009b1ff9340c6750d009507bffe50bb2c10097b1115b2f59fd4009138628d13c3a1d0093a2c49de45b8de008b3b2a8b399f703008994a125c388dd6007f4af5e1e9b03b1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116428,0x9b35ac25755937b00954e92dcdcfafe900994b38611ebf233009357444f9e3fdb300972f70eecc24554009113576908665e10093c245eae45e664008d35d48ccf0585c008f9ce15d6c4b5520085d74fb5bec49e8008574be061eaa3210079eb34c84e562e5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117094,0x8d056849016a24e008d0ebc341536675008d14f5c7b1a34340087e030ad31aa12000891a5a2f0b0064e0089323dbc4134e09007f510af6189d5280081b81271d9699230083200fd422b106a0097459df55a5975d00915ef7c7db98218009559338770c3505008f63dea6b244710009336f2609fda4a9008d191518ad45c07008fbd41ff118c1b5008941410fedb882c008b7407cfba8536500834b34f670c3fbd00814b1b1192c7f140077581d85612703f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117440,0x8912c0f40be047600891c362474601920000000000000000000850b418e2f97ccb00853a5cbaa94550400000000000000000007bec77709764fe9007f18620384552cd00934dcc4f233397f008d6754d133131bf00916191ef11485fd008b6c9e9a5e99286008f40888422b8022008922b9395254c60008bd93973bd00a97008559518bb9597d50087bdb1dc371da9a007f8f49ca75cc4a0007d9e1cd8fc20a830073a11adabca9d3c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116846,0x85260a99c5513350000000000000000000000000000000000008138955c6dc05fc000000000000000000000000000000000000793a904a0f66d3e008f535f76d78c0c900896d8bffa3a1d9c008d698d6349a82d8008775c4fbba14cad008b4b7aee3310cab00852de9aa32882e70087f342b62abe486008167c00169aa4af0083e5bcf6159c09b007b6a597086d107f00792cb8ba2adacc500699a5c4db6facea⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116432,0x8b570419506530f00857191b592c9f2800896e39144bf6ad000837a8444d67958800874f1853877678800812f419820b1c0d0083ef4045e594a88007d50fd7bbe88495007fba4a6220f6d7b007579ba1f4cc1288006f56f01dfd9c5c500615e5a55aef3533⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117382,0x7d00fe103d9d44c007d0f037ee773a13007d16f3d80b1c13100778b74188a3449a0077fe454929c44d100791b660d59d759b006bd945cb4d594be00711e30d4ce713270071877c69e19b30900875779296b2493f008170c2ec05cb5c5008569c45874374a9007f72d2a63d0843f008340798de562bb3007d1c5ca50e9a5fb007fb9a8d940bfcfd00792d4108ffc0bcc007b4177777f8e2b10071c5bc6189fce080065759a976c1285500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119046,0x77e0d4fa69f83500077f8e412f7d4e7e0000000000000000000736f8e05f2491420073ddba2a044ce1b000000000000000000067647d2fe6b4676006d271c67b6d0431008349d7b1cc9d9cf007d5ffc3af9c1d590081562b1685b8ea3007b5c0b6fc99c4df007f29d38882fbf940079046b710b27b30007b98d25ada6dd86007510d08df403be60077471864f0898d1006dd40334227dbbf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120105,0x73c937895f66c340000000000000000000000000000000000006f8222ee96b5038000000000000000000000000000000000000636f99af5f46cd3007f33ba3be64b99d007947208c41091d2007d3c8c35f323d1b007740b9ebfdb8813007b117b2588543a20073db53ee69906c3007777aacd6c38263006fe55be3a28704a007338d4c101cb758006960cc6249b95f30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120853,0x7b1a40d3794b8ca00752b3c74e22e5e900792032a3caf6866007322d226982f46d0075eb8bb2a0649ff006fa5d1c5c6e605a007347562b72436f1006b80b8105db23f7006df124582960a69005fb7752fa0c697f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 847200178590118376133014598750948469719080692703459395518980

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
