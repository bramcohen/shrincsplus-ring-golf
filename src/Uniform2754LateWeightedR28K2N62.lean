import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,28⟩
def factors := Factors.ofNum 4275 5201 4442

private def p28 : Recipe := ⟨0,65537,0xcf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨42,65538,0xd71508cf3ec3b7c00d715c1c645ce4b200d7163b4112bcb8b00d753ac7f7f9aead00d75972c6598628300d75cbd13a4e984800d72cd2f674a3a7700d75b67ee81f077d00d774b038d759e2300d950ede6687925e00d546918b1f4d20600d9bbce93d9ae2ca00d5adbfb21250e6300db21db61b3955e800d7168e047a4a77b00db75040aa44657400d75ed392432940300dbcbb296ee1e8ee00d78429514ea2c4e00dbb7016f95a7d9100d1936d1f9b8c80500d711f4292dac51100d712ad2034b6e4800d713269b01a551f00d74fa3103c54c0a00d7556957163ffde00d758b3a461a35a500d727a31effa80c500d75638170cf4dca00d76f8061625e47100d5d3076484f21f000d5431865fd8f7b900d733a728a97609200d5a91abb341877b00d791ded52430eb900d713795e693311000d90264773ec755000d75aca22ffe315e00d93c5fede186cec00d77ef979d9a729b00d919d3e1e3e17eb00d15fd50739ca750⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨67,65538,0xd7502070dfb530f00d751cc174edff090000000000000000000d71cdc5adfaac9c00d724a1b8afe3f5b0000000000000000000d38eeb87d87666500d50bad7555c3d8700db5fb5a7ee13b9900d741ba27272b3bb00db77b5aa70e444200d75522309462ad200db80669aad3450100d752f0387bbd96300db6af2b28cdd42000d7299da56feaa8c00db12ddc5a6e740400d53aaf55ed3f89100d7019213ca74ae900cf43d87f111e6550000000000000000000d746f2179f5da0500d748992edc44e740000000000000000000d712915a3bdade300d71a420196216130000000000000000000d361a55afef8ce100d3e87bbe62e20f500d7ed98a1f0a4ce700d73a661f0d2b8a200d9080b89ac6b2fa00d74ce50edc454c000d90e9e708f782ba00d749ba34d5276da00d9002e320e34d7a00d71f30c995c971600d7838494be6e7c200d522c2981929bbb00d35bae65e1e5cc500cd50d39e6441dab⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,69994,0xd5c2e7e1a8f3f60000000000000000000000000000000000000d5289dfa9920f2c000000000000000000000000000000000000d172cfc21e25f9d00db6503cd94d39c600d737a180063547a00db46dc7bd43dc4800d718e039aa915d600db1661862ab144c00d5c5e2a99f5837600d9a6176d25e3a6b00d532a70fd92631600d7e8df5093c174500d1e5613c712890f00d379487b18ed78400cb2d15723a63975000000000000000000000000000000000000d5a60e348ca5023000000000000000000000000000000000000d50c28ddc15e152000000000000000000000000000000000000d1150bcf1fb51c100d7f9c8dee80770800d729d80a3fe531f00d7d07a8f27cf70500d70a9fdd1a9cbc600d78cb2ac2364a1a00d5a8f590eac41ff00d72de52dd48d6b300d515e77cfdec46900d55daf0a3ff147e00d18272212e1f2be00d1009005d1f95ed00c953108eb5d3eb7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,77406,0xd745a85116cdc0900d5625d8a13ca75100d70ef0a9c84b0da00d51b0c17c8dc48e00d59c7b168eaf97f00d3857b69505984500d513792363e670200d1a8ec2d5ad70b500d30de299038d92600cdb42330e07535400cd100beafed639d00c55c6a6e8e15c29⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,82929,0xd11c9d202e81f2a00d123814077a53d300d12807e12062c6b00cdce6ce70667f0a00cf05418c397431c00cf165fd4627172e00c73cf3936bfd55200c99739d56f4710d00cb0f1e20104b3b200d78f3d28cc6f71500d346c85d6e3455000d72ef566723559b00d1e259f2ffcd66800d59a675be260a1e00d12b1d3e9e94aea00d3d4c2f80f95a5400cf213cab26fd7ef00d16a84134fcaa1f00cb386e5e5cd8b8a00c9c3f10c6ecc4f100c166850b136189a00d11ac213fe9b5db00d121a63447bea8500d1262cd4f07c31c00cdca52b3f5c132800cf033472b120d2c00cf1452bada1e13d00c7312b9ae9362ac00c99155d92de37b900cb0c2c21ef9970900d51e31e975c091000d344ef88875e72c00d3b482e534d73e300d1df95986cd98a800d328d9e3f677a8000d12942326eae19c00d1557984fdd2be100cf1f2f919eaa1fc00cf0b09758ec92bd00cb357c603c26ee000c73a18b89b919d900c1599ac8315f60f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,86719,0xcd96caf7a1cbd5500cda000deac183fb0000000000000000000cb48a0483fe7ec200cb6f342601d865f0000000000000000000c50d1ceca55b01900c713d8c782ded6400d53cd28dbac6e8300cffdb85ec0303fd00d3cbc6e1c2be54800cf671a4bdb92e8d00d328f54602eff8100cda664d663b5a9000d14684f3672b63a00cb88c8e3064f2d600cdf6657cb0c940f00c78664c711baf2800c7078f28f9405ef00bdbbddcc40f70f80000000000000000000cd90c304904c7cf00cd99edef54c04d70000000000000000000cb41ba9afbd099800cb68245fc8267ca0000000000000000000c3ef386eaf2b05100c708302ec36aa1500d1c7a5a6cc4b3c600cff79812db459c800d14c54067e74f3500cf628bb3bfc4ad900cfaecd2e69b552900cda04a6b10cedff00cddc7760163347000cb819e66209616e00cb712aaf3614cc300c77a2e0beb7b05900c37d2107920405b00bd77af4a98d9d28⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,88883,0xcb199dfa4e6f591000000000000000000000000000000000000c7cf3fa5c7c34fe000000000000000000000000000000000000c1d340c28924ca400d1cb0e3618c8cca00cd6dc53d0ed6f9000d1452dfb319751900cbf6b0d19675eb800cf98e27f657b2b300cb1ea6a7ec3a6ea00cdb3eff8c08514100c7fba9e516b726800cb3e98ba23a163a00c3a267f8bd3c6ba00c343a56218e523100b9d7f3eb19405ea000000000000000000000000000000000000cb122f27c08971c000000000000000000000000000000000000c7be0f20a9162ff000000000000000000000000000000000000c19f286b1f58ff600cf4aa87bac3bc4a00cd6654300545e8e00cdd6ead3f8b7c5b00cbeb8cc4409e76000cd2917b6f191b0200cb17297d3a4580400cb3e9db5f04b60100c7ea0153417c31800c7d526a0efacb0500c3854eec7260a5500bfcccb86d1f4a2e00b97cf2cfa5ff5cd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨441,90565,0xcbc5c39a6d90d4100c9e1ec168012d8200cb3ce04524e9e3900c942ac6f056db6300c984b9e0b7dd6f100c75fe6c0948407200c78e695ed55316600c51b3fc04919da000c50b7bfd762091400bf4e3674513300c00bd0afa2f5d387ad00b540e34d6c8818e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92593,0xc384efc744b535500c3916397ea9ca3a00c39991425820aaa00bfe41a37ff958f200c11a1ab8bada51200c130ed1707bb3837ab90d71f3ab8b39f00bb3bf270f3dc16b00bba367aaa7a258f00cb888041b174d2c00c733762a1eff49d00cb0899acda04f5e00c58f3f95408117000c934dda686b580c00c39f23a8db7f58800c724752141ff81400c13f68728a7883f00c351aa5e6a05a5400bbe2b8d8515063d00bb21c2483a338fc00b1da89008afbbc000c38cb2ed9139f0d00c39926be37215f100c3a15468a4a566200bff1efbcf8565f500c121057b373ab9300c137d7d9841ba047ab9356e7284925a900bb491a02d2ce91e00bbb08f3c8694d4100cd99142c77c392000c7389c9dae64bab00cd13c6aa76fa4b800c59607fc7ca460a00cb41e9431f460b500c3a6e6cf280413f00c930cf53b9991bf00c146533506d8ebf00c55fed6086e002700bbefe06a3042df000bd2dff4ce728dd300b300205caf5a438⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94201,0xbfcbc1359afa46800bfd97fd298ab2ce0000000000000000000bd2d0898b6ba7d100bd5b284c8b6a6cf0000000000000000000b5c3775998963a800b7b589f224005d600c7da3fed3aca20100c370dff47e812e700c73a89adebaaf1500c1d72bcbc5eb4f100c56a37c607bc9e300bfe3126af3c276b00c3597a14f19c8ba00bd79e4d2eba1d7a00bfb5eb1259a8ca400b932e9d6219ff2700b78d620a4cab5a000af308f114f6f4be0000000000000000000bfdfc86ea39190c00bfedb4ff8499f400000000000000000000bd3fbfb84ddcc7a00bd6e6d62931a7ed0000000000000000000b711be4ec3b518500b7e49643d64c15600c9ee47c06fd5c9b00c37de8d1ba40cbc00c947d29e942f19b00c1e8a801838fdc200c779844114f045900bff766e6882d4a500c568118cf410f8600bd8d83fe8f3b3a400c1c86a1010123b500b94bad67917e10500b99e2abe5c0856b00af7f344bbd40e12⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94641,0xbd172cc69551fb9000000000000000000000000000000000000b990151ceeccd5c000000000000000000000000000000000000b381fa8e5e8b21a00c517dff0d602f5700bfb286bf12a2a5c00c3723d47ebbcb5d00bf152488ad2906e00c1ab4ddddf36d2300bd1d86ccec4310d00bf9c654c3dcbe3100b9c082f75145cc300bd0c6922387937f00b54dc0e30c1407900b3ea315a68ef6f400ab4f274c74a8ab9000000000000000000000000000000000000bd2b8b09dc1c805000000000000000000000000000000000000b9b816111a960b6000000000000000000000000000000000000b3e6a47fae1c3f100c723b216320cf5800bfcbc26e608c77a00c581e07e85619e100bf266b2bf41294b00c3bd5a17ce3452f00bd3216946eea65400c1add05386280f800b9e9dd9501e1cd900bf17bf52fa7bd6b00b5841159bba238500b5fee5900a7e0c400abc81b536e52b08⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨805,94639,0xc357e2bcb6f658e00bd16769c4adebab00c1c6dba9fa5be0000bb65b73cf482cb400c1060055e19b44a00b974812b9a652ab00bdf42efaf0e0ebd00b72365ee35a7bd600bb37f90b1b671b800b19932e790931fb00b31756e81fba82000a7e1c3593d13fb7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨473,99774,0xb5dee081ae6f38a00b5eddcfb0c531c200b5f7b4aac77710700b32a1cfe15da8ea00b356ffb8f31435b00b37092fbce062b07aab9e8bd93ec47e200ada2f2fee98b33c00af1393df25d45b700bf3bfe34448fa0e00b9aecbec62e632d00bd8c64f2604ae3600b904939be6c088400bbb156048a6fa5a00b5fe6950071c45700b988548e8e0eda200b380cda4093ebe600b5d13ff77e1513000af3c0881598060a00ade34d2ad5fa9fe00a561a7b64e9eb71⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100614,0xb32b73b4e99a2b100b333d8f6c6535520000000000000000000af8aeaa6c64e41400afc0c233a6d02cd0000000000000000000a94112835c21fee00ab233f12cf3ffb900bb8ad2bc035fbae00b70925edf5fac9900b9ec10184d5fbe900b53f311c862114100b90d0d6d874fb5900b339b15d2cd968200b5f0bf1ee9bbbc100afe491de12142c500b33d155941ad3f600ab9551147cd278b00ab3a9fad37c018200a1b513c632363e9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨371,100697,0xaf815a85d39000c000000000000000000000000000000000000ad10ce1e9b8b858000000000000000000000000000000000000a70e1cea6c6f03000b7eee02e12354f100b349b17092e5a7f00b7349e6028a14fa00b18dc164263440500b553105f23c6a1b00af896810770195400b33b4ea4e2c79fe00ad2e2daba818f9d00af934416574cf9700a7bfda4ddda58ec00a77ff3694ccda32009de5b7ae9cb095c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,100983,0xb53a9744fdc888b00af9ef4c210f62fc00b386d7777f5c98500adf24a4d8b2a9de00b1aa01ad10797dc00abe6eef143571cc00af83a4f994fb27a00a964248adae891000abd2d738966ba9400a3bad6834f9683e00a3b1aace1bc706a0099e2580e9545da0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,102210,0xa9121d092bdcd5300a91aba8f304acd800a920631586a156e00a546cab11d6503c00a579270e520369000a595d8f2f8a49157a9d9eca597700e6f009fb1192ad083d7400a11d17497ba8e0a00b1907eaf109e8e300ad03fdbde0d21b700afea239a3f48c1700ab32c1f97955f9c00af04f489a96e5be00a9243df44cfb0a300abc9b284c26a9b600a5a80e63b62fc4100a9020d80a868df500a1470a03fc7668a009ffd8bab7120dc0009762b423f357334⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,103205,0xa5527cec1e3330f00a55c1d0d16050560000000000000000000a1ac3d76e3ae32500a1e80898faef43c00000000000000000009b56c836b081537009d3139280eabeb300adef42425c1109400a93ddc06461ff6600ad2ca3c31a20fec00a7747454702259000ab3f6a49558f06700a562d0c8422556d00a91d2ce20bd0a5f00a307e9389b1861f00a55d4bb1f0fbe51009da760fc481e103009d593a87203abf50093c9df0d3c02651⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨346,103356,0xa1af44aabf95e200000000000000000000000000000000000009f273e68bd379d90000000000000000000000000000000000009922d22d8b7d5d100ab32cac725a962600a586df0a297a92600a97499bec023b8800a3cadfbe6cfb4cb00a78ddc40ef619cc00a1b86cbb1eb809a00a566ee2ad5518a9009f4799e1e8527f100a1bcffc1c3894630099da212902b1d860099a88c7db1573c4009103a12729a7f37⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103548,0xa781a218cfeb15400a1e6dd76466146200a5d32cdf302864300a11cf41c0ff450100a3f03319ad967d2009f0f2fd2ca4135400a1b81ec329f884a009b82c925dc57042009f035abbf12d6500095df6616cf5e9d50095e5ba9f62915bc008be5849fbe6f887⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104264,0x9b344dc11055e39009b3d7da41bb6d38009b439f2c103f62c0097719b76bdd84540097a65c3d496bcc00097c42ec4a2a9ea0008fc8ae2f48241410091f88cecf181e8c00934177e4a9220b600a3df9b1d3d33ec7009f2de9a0b15568900a31fc77312e41e9009d5d46608012dc500a12cf70b3328fb9009b47ae90940d5fa009f03e2d7a4af55c0097d6ecb2be0381a009b24127c03fe7ea00936d5a8e1746e34009308662de76974500896806074f72f87⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104543,0x977f5ceef0afaa0009789d0a2a86e04a000000000000000000093eaea6bd044c45009515868de9eb5fa00000000000000000008d8154e493f350a008f68c1f7acf559f00a122888774a74d1009b6d5f0c09ab371009f5c7d18e8428b30099a72ac69ca5c1b009d6ee3f7ba2fac2009790fb4d5fb7d25009b45a85c58b386900952a85d47566d5000979052b02e972c5008fe6dba34014628008f6e4b0bec60ecd0085dd9ed4f3a6397⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103987,0x93d9efee104d2d70000000000000000000000000000000000009142f96e2d0377e0000000000000000000000000000000000008b0ea2b6657d601009d59151dc2213a50097b23e8482781ac009ba01430068485a0095fa43723398a990099b9c4d358ff54f0093e3d111123210b00978c8420502258e00916620b2ac556a50093e79a32ae3ad37008bf4e120f49576d008b3afcf0b939379007dcc2a9ede7cd3f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103871,0x998fad803c16e600093f69937a0740090097e153bebaa49940093243dfed591ce00095fac7902505ab1009112aab3e43232e0093ba042afb8134a008d7a4d165826c3b008feb4a7bdb29147008750d0e54dd1812008346cb8abfe486600773112229768fb4⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105152,0x8d06af1993853ec008d136223a11c1c8008d1a92e35e5149d0087f9a3a1c38bccc00893d4409847b33f00895cfe6bbb0e8e9007db578118f7fb4a008301203716be14400835f0447863b4b60095c53e1af0c0f6600911b815c3fc9cb600950be8274926a0a008f42016a3d1037400930f82172f13a40008d1f79231da6501008fb7bf0d8b4ce4000897109c06324149008b99b57d7082c74008396863f14e98fe007b1c47c9729e56800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107116,0x890e7aeb226e27300891a280e4614c0a00000000000000000008505c12f9f2c8150085462c7972a0b2100000000000000000007949852c8dee636007f0923dfd0d9a680091e5ce91b0ccaac008d2d83e6456e2f4009119702a7ee3c77008b4ef3fee86a050008f168850b30511f008921e93957bd594008bbdaa28348146900856deaac1b70bf60087bc8df1180679a007fa3a1e6ab2d5960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108399,0x8517c0f6491cf6a00000000000000000000000000000000000081248af1526f2580000000000000000000000000000000000007553ca7b8236a04008df459eae2652e9008934f9bc2b0b3e4008d1e7ae6f1197900087531aa48d31c0f008b1824316d0aaf0008521341c665657c0087bca2fc05af23a00816108a2cb276d10083bca5aad507805007b3cf80ca86aa110000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109412,0x89f641cda551fb9008534ebcca57957300891c56d58cf0bf400834e8b52a914619008710a5f320676c6008114e919565887700839e5ef91e70950007d2c1b381ace6bb007f6b263cd43daef0071963657c0e65860000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1099113045957906511872255170637953263143729932046528198936404083

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
