import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,30⟩
def factors := Factors.ofNum 4932 8418 5500

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨282,65538,0xd5caed5b26a39ae000000000000000000000000000000000000d72a9c2d094b7e2000000000000000000000000000000000000d75a812047351c900d90af3f513a056d00d503747c52d479200d9645077c0b762200d55a719cf474ff300d9daf9ecfaeeb8b00d5cb6f1103d9be000db3b88dbf0c305200d72c3f049ee952300db9a8c7f585cb2f00d766a121734eacc00dbaf4d59dccf7f000d1726fcf1e58c76000000000000000000000000000000000000d7d1ef55f567177000000000000000000000000000000000000d92eff570d3d841000000000000000000000000000000000000d95ed1fd32d561700d72b481e8481b9300d707923bd68734a00d78f6e3314b49d900d75fda92aadaf2500d90a1c0f4857ff700d7d2749fe70788f00d961148f21b051b00d930adbcb56c02e00d9c84c7c0d7f78400d96b47a0673666200d9bf708ab06492700d3438f9914fdfa9⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨461,65538,0xd948c4b44dd5dee00d90f84542492cf500d9650e2b7efa58100d924712d879363100d9742c81cec220a00d927d942aec74bd00d9669f132d1133d00d908a208afe845800d91268659720e3800d7143412184473700d3b2c1a69fb6ca400cf988e0704e9e7f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨445,69333,0xd7770aa5df7273900d77c46ab633bfc500d77fb6c1dead44000d5b8f0f22ae3c4400d5de5ca7fac977a00d5f3af0b5a8fd6b00cfb6b363e52c7a900d30b350fe42fb4600d360b53efd0f5af00dd2f04c1828971e00d908d7c4bdef70400dd166a7da700c7a00d7dee576d64057b00dbda0c4179e044800d7820e5af126c8d00db63896398617c600d7009b5ef203d6900d98c3be27e512e200d39508ff2ec0afd00d397f089cf23fe800c9c6712f75104c800d77733b1773fc5400d77c6fb6fb094e000d77fdfcd767a95a00d5b92e2bbf5005900d5de99e18f35b8e00d5f3ec44eefc17f00cfb7c4083eb8c4200d30b7938fa92c6b00d360f96813726d400db5b46ee387e16800d908f1c9928eb8c00db4014a301601ca00d7df157eab85f3d00db115033bb2d84c00d782376688f41a700d99bbec6d6f912800d700b9fbbc39f7300d7cbfff5db3ec5c00d3954d284523c2300d1b7a78545c6ea100c9c890e06b32e41⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨631,76776,0xd5650f454213c1c00d56a64fde0df4850000000000000000000d36c3b2b4d90ee500d38a6338e577d820000000000000000000cd4359523ddbea100cf577ff5d08c21800db80061426d981600d743adf8f41600e00db3ccf2435fd22e00d70550b17970bbc00d9dc813435f5a7300d56e12ab5844fee00d9372e13a7d9fbb00d39e35a1ebf807b00d723af3d22da38a00cfea56dad81ad4500cf353e7ad7a89ea00c70d3bb07b53e770000000000000000000d5653f143b7911600d56a954658a4cb10000000000000000000d36c344cb12232d00d38a5ece9082ee30000000000000000000cd408403f63026f00cf562a4d4a47c5b00d9bb2fe97e4f39200d743ebb3b1ba42200d96f15d289e91cf00d7057e95c4840f100d914ebd4ddc14bb00d56e434695e1a0300d76b63fa8ef880300d39e32c645f9e2000d555ddb0dd5725f00cfe90e0ba10c7a700cd5e3b6e7cd0b6b00c5d93a66cc057e2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨549,82032,0xd31f0a46903a8ee000000000000000000000000000000000000d10bdf01c6fc4ad000000000000000000000000000000000000cb0d9a04b64d8f600d973bfe6667a3fb00d531a8f0b32bc0400d91df2461b0623800d3ca37f1ab0424100d78b43cf3ae656000d322e9978862dee00d5d177fd8a5b47400d11ff619f9b097100d376cd44213eba600cbf93a6244cb60f00cb7177337429acc00c3064a6d23029bb000000000000000000000000000000000000d31edcd5590c685000000000000000000000000000000000000d10b048c56ed2d4000000000000000000000000000000000000cb055ab3dabc66600d7aefe4c89176ca00d531d987b43ad8600d74d0efee8af11400d3ca54b7d1a31eb00d5cdfff1fc7ab5b00d322bc9edc32b0700d511975b8a8ce5900d11f1c595729b3000d1bb39b081c3d8300cbf0ce64743f0ec00c9a6168299c3db300c1d0c679011ece1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨535,86171,0xd55f7888134a4c900d1e72208ee13b9b00d501ac142085b3d00d1582b3c8d2bda400d34dbde95fa4d3a00cf90deb36614d8c00d1687c2adc4c24000cd59e48bb9054cc00cdf59c0afff89d200c7a02faf99bf13300c5cb48279e7d9bb00bd96f505eed1c57⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,89911,0xcbcd8f9b830211b00cbdbbf05325197d00cbe5100743e23cb00c9261610753b8ce00c956ff61029210a00c972ddda6c0fca660c1430f26af25b9600c3812aa17e3fdfc00c500fffddba59d100d3ad0da05db7be500cf543f2ed5a6b8b00d32a0243146734800cdc7e3a2e49f6b400d1678a1b88fb1fe00cbeb68eb1d0161f00cf5f1402928100400c9848d227ef5bdc00cb9cb04ff3eea0500c5286c6c378be1900c35b5e015a255c600bb1520daac8f97d00cbd1991765c278500cbdfc8811511fe700cbe9198326a2a3500c929d10b6eab37e00c95aba5bfc01bba00c97698d5657f75760c15873bb07e9f8700c388677cee61a5300c5049e6b93b67fe00d3741ff1724bbff00cf56bb902e8cb7100d304118eacadc1500cdcb48f321f374800d13b69cd6d2f56700cbef7266ffc1c8900cf3736fcf4c78f400c988481d786568c00cb76c6235ed6a4700c52c0ad9ef9cc4400c338069e81ef8c800bb1f6cd786b2659⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,92710,0xc913429ac51315000c91b4d7e0907a290000000000000000000c56a9db25cbde4100c5a2d21310d53250000000000000000000bf040f11999ee6e00c1034d20aeb987d00d110a1853ea9a1500cbab0840f690e1400cf6f579c5eab3fa00cb1528a41b15f2f00cdade0bd0a054d800c920e69b686354c00cb9f45adf70fdf100c5c8474fbb431c900c9087a85ba8232300c17048e9aa656c100bfc74f6b039af3d00b75d161098f3ca90000000000000000000c9182d08e42a6ec00c92043df42663460000000000000000000c5732a67f48200600c5abab5855a14f80000000000000000000bf150a90295097e00c10c80ca9043cfd00cfd9f0d07a8106000cbb18ba65b49cb200cf414e3118ed32e00cb1988fd741ce9d00cd79b798452f76300c925e520c72bc5500cb6fd732b0ac01100c5d1512a407289d00c7dade710a54e1b00c17a2b37692fc7300bf9a1c078889dc400b763c24cd02636f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨581,93928,0xc54d3674aaf8bb7000000000000000000000000000000000000c1dbb3ced92ef82000000000000000000000000000000000000bbb2c3b9f1b262300cd48bdade60b64f00c90011c04eb811100cbb5f42a304501200c748ed4ae6be51000c9fc94eb2f1fceb00c554be86f22524d00c7ec309d8d55da400c30b403ce627cac00c53e9ea13ed52cf00bd83bf97420b35800bd0ef69f3bbea5700b3749df39de87cc000000000000000000000000000000000000c55e9ed3f29f6d2000000000000000000000000000000000000c1fb688f95db109000000000000000000000000000000000000bbf65eacc08c92f00cff62e407539c7f00c90ba2f4c09603800cf4e81a5d92e34900c75840c7d02b19900cd84739e41d643600c5663f78fd77ba200cb77ee81d65b7ac00c31b6dc572c7d8600c7e6b832310b84f00bda7f416845443200bf9deb9c9e33ea900b3ac27917c7c99e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1291,94412,0xcd294113910e8a000c5467afaf7e521600cb89d7c404b958f00c3a2b25b0fc690800c9c5a161e6a35c200c1b15bef38805cd00c7af115179efff600bf4cda318f43d7200c508920bb454b3600b9b68cac22d3f7200bbb77836d5336da00afea1d75032266f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨717,108683,0xbf7980006b471b900bf86e2ba6c3e40400bf8fad4de13354a00bb9ce7d502d27b900bbe12590ded2f3700bd0403ca7ba4e9060b3ec9ffc5a0c3f900b5f81f9365ef45e00b74dcb328645f7c00c94624d9d9689fd00c3a0e066b48641900c7774793642755900c1cd0f43124177c00c574740de06d59d00bf95aa9b48881f200c32fb27ff9d145700bd105a0591ed1f500bf3be6d87a46b6400b77fd07f83450e400b711149a30396c600ad5eba94f911233⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨276,107095,0xbbb0663b1efd39a00bbbe3c4819ec2330000000000000000000b7fcaec072fd6ad00b925a75a1ca51a00000000000000000000b164892c7a02d6700b34c3ef01ae96c200c56316da74e0d2600bfc0f1efd4db2e900c39ebb51ac11c4e00bdf8d34406b225700c1a4c455409626200bbc7e2d88047b6a00bf653e18e6269e200b93fd9b5f9674fe00bb9a64d385c554200b3d7fa6628c40b800b349ef810b0974300a98880eaa74c7da⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨320,105965,0xb902a0e299a1f14000000000000000000000000000000000000b54c6c5957e5440000000000000000000000000000000000000af1805d4efda28c00c18f8c63a0f339800bbf8117ad79089000bfd85d5b64bb5b900bb1f65cee94ee2600bde796d226184ef00b908c8664f6022400bba67ad09cae91500b57596324d9d5f700b7edb49e4ef39c400afe75b8b0b73e4000af76275440c795e00a59746da6382566⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨415,105538,0xbdd0efed7bfe3bc00b92387baaf9714600bd13a9ca079cbd700b74d46a3eca7bb300bb1c6949b3ee06200b531b267788238000b7e52282aa9562d00b19ada5f379a9fb00b50b1f54720b07900abb58c23b12bc3d00ab7b18aea3ba7e700a16e8a16ab7b861⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,106423,0xb13fce41ca4d14d00b14a9f836f21e2c00b151ba4825aa35e00ad5b2f4b76be14200ad95482b924005200adb662881df7a3660a557a620367d06800a790858c25bc6a800a90bfbd9649581300bb1200ade3a9e6800b55307e0481c35a00b94125d4f7ea27400b37e07f64e090ec00b74489386ae1a7c00b1569165850d97700b50ab983aeec40900adcb640ec1a9be700b10fede1d4ecd7400a9356e489e4e39a00a798254ec157dd3009de61f667c036e5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,107300,0xad717beff9632d000ad7d019f10bca100000000000000000000a9a8504c6bdeceb00a9eae71ead10b380000000000000000000a30ff2e33aab9ea00a508caae48d3e9c00b73bf44acafc4c900b182b71f727c7ef00b56fdec895eff5900afb15c2a9e81a1a00b3736cd8f23540500ad85099959230ee00b137583ae87197200ab0ba4bedd1278800ad5b920c75923ed00a57af3f1e6639df00a5021f964a5a455009b279f9076f92b1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨292,107400,0xa9b96b25535fa73000000000000000000000000000000000000a713f32eb0b72700000000000000000000000000000000000009fb7a588e173fb300b36d942c2292c0c00adbc54bfefec79300b1aa07bcdc49b2d00abf329c4c3027ba00afb0a1bb07153c000a9c3d11bc660bab00ad6ef6c5eb90c9700a736a5974221b5600a9a07fb7edc55dd00a186cc1b438d01800a1342675c1e44ef00974009e0bf27091⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨386,107528,0xafac7db3d3dbd2a00ab0273e75e8584600adf26b6c8347f9000a921b0268d13bf200abf7b0aa67b4f8200a703fd528ba2a6f00a9a3aa818bc7dfd00a354698a8d840b800a5c1bad8cf1ef2e009d5cdd1450c2658009d3c2ea238b0b310093265bf6d531a49⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,108615,0xa30f407af316b2500a31873ae793924f00a31e7e82a7375c8009f1f51539622604009f4f743f62c9b33009f6ae1ae0f415c060971cbee74b29978009944ca0d5f119fe0099b0c84f666ccff00abf8bd8e07bbc1c00a72c630d1c6cc9200ab21bf2faa82aaa00a54b72d2b7a511800a91e864707fbef100a3229c5abf74d0f00a5cc1f55d314c6d009f7c493aa5d217100a1c8ed4192a3cb00099f2e00cd30bfa700995a567fb4ae245008f8f3053bcea38a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,109518,0x9f3909c8980ce54009f42d2128bef51000000000000000000009b5ffecd80dd2db009b9723ec3368113000000000000000000093c83d42aecfecf0095b3287371b6b8700a92220039c5af3200a355cd65a578ccc00a74aedfe196dee000a17728f11342a4000a547285b17992f6009f49a3abcd5e59400a30c658d43c9982009bbbe5c21fb9966009f255d739550cab0097351d6d6c423ac0095bb0a86274c00c008becd72a23962f1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,109541,0x9b7669169200a0000000000000000000000000000000000000097cc39cc85a22e0000000000000000000000000000000000000917371fdc542e9f00a54eb48006d90e0009f87f053e8238df00a37e77a3ce4c122009dafb91fe335cf900a17cdac382a105a009b7f3a75db693ad009f3cfb6d6b99367009902dcb2fec0ccb009b621663434c6c800934405afe1d2eb200930ad31db50679700890e42c78c692c8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109542,0xa187bd61b964931009bc7ccdbbde8a17009fbf6c081c357760099f5b55aae7f4d6009dbc40f7f1b5be00097bab003089e5d5009b6c4e0f0aceaf100951e0a415e15d4600978276043fdd937008f280b86aefe634008f152728e735be90083d55441e25bd45⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110192,0x93d5d9e2eb42ccc0093e4d92028cc0940093eedb3da9783ba008ff95eab4243602009123b2890c505ab009139c081a1af72c0087fa89cddf627d6008b29342c632c750008b7ea9766b21a73009dc83e917bda520009908c9cd1c287c6009d0249f8801109b00972033b9e1b32b60099f912e9bd93c000093f57bf42e1b87100979248279e6b3d50091479cb983664b0009391dbe5e5bcb13008bb4dd085e56ab4008b198afca08fbfb00815393600d0278a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110463,0x9108382e4eb34c5009110606c19c5e1e00000000000000000008d28137b5af54f6008d55ee6ce9a4d3f000000000000000000085267d8cea7879b00875ebf050e5047f0099f9d8007792141009524caed7c74dcd00991db26861f14b300933e54fc0405491009718324eb78e1ef009115fa86311d8cd0093c87be20129972008d73ff68c2a1769008feef209d02be2a0087f7e2bb81c74420085d8f733b8f5ce80077fee1c48ac38c1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110213,0x8d278ba98ab8210000000000000000000000000000000000000895d99a687f5a1c000000000000000000000000000000000000813cae22fe0c1da009711838ac89f6f000913c8bad2d92422009535d85f904b5e8008f598267b043dd7009331531a5606066008d2ebced1d11a15008ff3dc64278d66c00898d3c57cca69aa008d0ab5da5d58c3e0083a582a6ef7b4bd007d8fd836aff0c730071276c029c95b30⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110407,0x932799408cc47fe008d55d4f4303539a00914d554f4845d87008b729f8142418af008f43f6c09c8c92300893d3253e034ce4008bfd23672489aaa008578c358ffba9320087db466a1a399b1007d72b484248a8c50075276dfbe4e035400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112182,0x85110a9df598e5100851fb50d3a9309b00852802d322e11d5007fa750c1ba700b9008113d785fbfe80900813370e256ac6f70073ca0f0a3b7a2e8007918118a9b4f5c100797f6805d819a7c008f367d449631102008964a1e6d9f02a4008d563717f3674ea00877791b361975ea008b3d73420bf6b5e00852dab488cef4080087c655967a68fee008147675a411ae0f008345b515f7190470079bc7fbe1a2c55f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114776,0x7ff8582c1d60a52008108dd7f453ccbc00000000000000000007b79325c231c32a007bf2cc964e61c8300000000000000000006f59077e3ecf041007520cc43caadec9008b312d47c36675500855b1d1debd2915008947f0eeb75640500836343cbfd855c40087269664695ffeb00811148068bd703b00839c21663a3a50f007d1edc5f27f21e5007f42b7aa8c111e90075ca5a7d6eb82960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116660,0x7bd48262f2328da00000000000000000000000000000000000077819f626a3a2890000000000000000000000000000000000006b63c88d2dc410000871d0f040d17397008141f3b38616cd600852d53e569270b7007f43d4540175511008309feccdae780f007be790d0e86c08a007f70f005f4075f30077eda24fc0168f3007b2e866dc51f234007159405345e2b100000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117948,0x8301e185f54b8d5007d21dd3f849b07d00810d4d4f3598e8e007b1f914958380c0007dd301a62ad958b0077a57dc2e8ced5d007b394db82aead8a00737b006c3225f770075daa54a80980560067a954b554302c30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 151999072924751972706922692668298860673529225907627652594123041

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
