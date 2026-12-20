import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,28⟩
def factors := Factors.ofNum 5280 9807 5956

private def p28 : Recipe := ⟨0,65537,0xd1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨459,65538,0xd7bd01f165deedd00d7be5eb671c50bb00d7bf43c64f2626900d7f1e457f9569f400d7fcc7c7dd4a59d00d9017e031d6e2df00d7296abb46e4d4b00d7814070aedfcae00d7b0ec957b56f9200db250a874caee5000d71ab52c5d2505500db787de0454379500d769d6d54bb0ee800dbd8536cfff8d9f00d7bfdfd5419ced400dd1bc03bc26025d00d90375eef2b6ab900dd318c40494273500d7ce199f17b294a00dba4a19852dcdd900cfef35f5499fd3000d7be767d5ca4b1100d7bfd342688acef00d7c0b85245ebe9d00d7f3afa2a4da1e000d7fe931288cdd8a00d90263a8732fed600d72b73fea34fb6f00d78349b40b4aad100d7b2f5d8d7c1db600d97f5ff995d028200d71b8febe0ba47c00d9ecf62bc8f6bda00d76af8065b11de000db3588eb401ab1100d7c154613862b0800db743b897a823d300d9045b9448786b000db8ea44a7f78b2600d7d022e2741d76d00d9fbf8ff2c8ecd100d106e1f0c52a68d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨615,65538,0xd7b08c7a896a12100d7b34059c8df2f10000000000000000000d74ba3f4b609bf900d7576f73dee08e50000000000000000000d33b26b9ff715de00d3e94e17b2bdab200dbfc713db53656f00d7cc188bc66dfe000dd04da831b7990b00d7d33f8f4dea84500dbfa95a5993899700d7b5192dc3a910600dbbd8551557829100d75f050e4d2126f00db2c76a0098a27200d533dbaacab56c700d51874971aa2c9400cbefc608066263e0000000000000000000d7b3b34396910a800d7b6694a341456a0000000000000000000d74e5bcdb7c2f2400d75a308176412980000000000000000000d34083cec45222a00d3ef4bbb4a5c94300db5122f7904976a00d7cf1a9ab68726300db5aa8abff3f66a00d7d66ed5bdef8c400db515e8d08fe67200d7b84395d37497e00db29a76bd0bb97d00d761cbf34bf333600d99143ac9358e2300d5370b9e39109bf00d364972ce5c968700cb9d2581408b008⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨356,71997,0xd5e8b5b2fb643d6000000000000000000000000000000000000d5202dfcedbbb54000000000000000000000000000000000000cfca11dde69231700dbb195891d2e10900d776548b234e85e00db7e727d49e4ef700d74402e91a4c79d00db35aa802d9384200d5eca76840e0ea400d9b3b9b26807afe00d52cd97affdeda600d7b3d065fa358de00d164fc7364ab75500d1231808ee0ccc700c767b630d8c901a000000000000000000000000000000000000d5edbacacee84c9000000000000000000000000000000000000d522b44967fad41000000000000000000000000000000000000cfc30bdf4766de700db223210f17435700d77a287ffe5aa7c00db00e4ff2fe381100d7475d7db36507200d9a1674ab029d8a00d5f1b34892fb6b800d9271d7d4752df700d52f74c8a3cecf100d727f6dfe99ef6b00d162557309a21b700cf79f652da5d78000c74b27804e92b2d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,79329,0xd94418498ac5e7e00d59513c26f1454700d902e9c07d9dcc800d539b664e2aa8a700d7737ae2dc75db500d39b73c6957479f00d5c441fcb9a34d100d19da5fec8011a900d370405f6687bb200cd474feae7c95c000cb433aeeb6a53cc00c3149fee3f2534c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨506,85066,0xd10a4eaedc3e16500d11196523a8002400d1165e4e317538500cd7d19ff427787400cdb79810ec86e6000cdd8ec161a4216542c57287656e9cdb700c910ffa9957774100c976520b3b2d3bc00d79f1e638dc295d00d35090b122f078b00d731bdd4eff76e700d1e05b5cff2e88c00d58c69e56a5979900d119a0329cd003500d3a699cadf7dfcc00cdee12334f71ed600d11a9f91ba4c11f00c9b4548c975c2f800c791d7a0c8dbdea00bf2f29d19fe95fd00d10aefecc894ef600d112379026d6db500d116ff8c1dcc11600cd7e67ccf3e3e9c00cdb8e5de9df348800cdda39e3cbae78c42c57c3b204980f9600c9128ed0ffbc96e00c977e132a5725e600d7191041b4a03de00d351394f0a96d5600d5a0528231530ee00d1e153b69ee756d00d50f2cd9b1524be00d11a41708926dc500d323ac8a1da2fb000cdef600100de4fc00cf8d3ef8fffdb7300c9b5e3b401a152300c71568ab0de607800bf333f792999684⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨598,89181,0xcd5226a1b45464e00cd5b161f8d2afba0000000000000000000c9e09e86a19793c00cb13187942856340000000000000000000c313b43ef20a84600c54fe30cc106c6a00d527f9207bd32c800cfd701a6ee9f8f000d39f7c741e4ccd200cf3f94f8b7b21a100d1ff591e31dd02b00cd614bc9773d0cc00d105eadbbe7431e00cb2a3dca4dccd7700cd654271d898a5d00c5f5ab2bd41a5df00c3d0dcf109e819900bb556e64ab66dd90000000000000000000cd53bf216a8274d00cd5cb259cfdf38c0000000000000000000c9e3720a3d0903e00cb148f9c7ec6a4d0000000000000000000c31960db0cb437b00c552a831332b63600d3921fa39fca3e400cfd8f22d1e9196500d31be623e885f6e00cf40f16fefc14ed00d15edf212ad5d5200cd62ea8e0ddb30000cf6a0dc71f1041c00cb2bbd6b3208f1300cbf350a010685b000c5f8bb8ec3a514000c34532a796b765f00bb5639d8ed1c4bb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨638,91465,0xc9a40f0cec1d37a000000000000000000000000000000000000c734edbc921d29c000000000000000000000000000000000000bfb9f34a85920ad00d17fd29449ffd6900cd2e47fc04e2a4e00d106bfe039035e400cb8fc9b6691d99600cf3adc3213017c100c9acef9640ec11800cd3a2113b8e3f9c00c75a20e85768bfa00c99c7b02fd1b11900c1d6664f43035a700c1036e062817fda00b741bf08d7adb5a000000000000000000000000000000000000c9a6ffd9263a2f6000000000000000000000000000000000000c73769aec5e22d8000000000000000000000000000000000000bfc1bf93e3557b700d10535162ca237e00cd3035834900abf00cf67bb006e3751500cb926888440446a00cdb0c8d97961aa500c9afe84d3e98ec200cbb2c06b8ae7b1f00c75cb8dd31cc87200c920697bc410d8b00c1dac200fa2fff400bf6d1d35615815400b7401a4b9121967⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨691,93016,0xcd417b8d84e56b500c9743d13dda759500cbb29673d483c2a00c7e21a552ee116e00c9fce9f1d84296c00c5f30151fff0dae00c7e85c0a912434800c371032b84d12a200c523ff5c140ec9200bd5aa152585fadb00bb6147baeff099e00b1db4de85626c4f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨506,94910,0xc1f308633ba7ff600c30258653d2f63a00c30824d4cd904d000bf16ea1e89651b700bf4b185d3b2ab3100bf68d3b5bafffb042b5ca6e722938bf100b92d060cc360a1000b9985350ee6126a00cb16a841d7f909d00c5b042ec8045a5100c96d314568d8bf900c50fc77b3bdc42000c7992fe0a4a538600c30c182adc90b3100c56cd02d8d1a52a00bf7bb198d0c57e600c174543b7fd963e00b9d9febc57f5bfc00b7bf28e910b434a00af396734b2823dc00c1fc065752713a500c306d75f489401300c30ca3ced8f4ea700bf1e7f120d51aa700bf52ad50bf1742100bf7068a93eec89f42b70aec87dcfb29600b939263b856a8b700b9a4737fb06b11100cd55ed35cb2275100c5b67e83c24336600cbc01c154b46f6200c513d23d1064edd00c9f617df86073bd00c3109724e7f550900c7bfa4f1e4c3ecb00bf83468c54b20d500c3c8dddb82409fb00b9e61eeb19ffaa400bb1258097dcf8fa00af534933770c68e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨834,96538,0xbf0c245d98db65b00bf1547bd4f28f090000000000000000000bb370c83b43c4b500bb7037cf528ab0c0000000000000000000b351f729d5d1fd000b57b78afd086f1600c7332a8dd5a0b6800c1d919fc719cb0b00c58beb1a2e570e600c12469777b97db900c3b504f1748f10600bf1ba764441a20000c187a28c03462bd00bb9668677a6a06d00bdbaca0fa416eea00b716a440c9b102300b50634a1e5e500700ab72c0a0dcd30fe0000000000000000000bf169a438f946b400bf1fd8410891d430000000000000000000bb4905928c96ff600bb82cc798ea53050000000000000000000b3bc1da528ac31800b5a1d84e980f06c00c978e89749c1d4100c1e7af4055edce600c7e5cfdb801c92a00c12df7ea8544dcf00c70c1f58639306000bf264a0a28e039e00c3e08e540d847a800bba95fcfd2a2b9d00c10fa998389c51c00b72af8a5756bce200b741bd5528379f300abcb9963e57d5cc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨945,97107,0xbb27f4845defbfc000000000000000000000000000000000000b77a2337fd76122000000000000000000000000000000000000b10bafe3f39d87200c34a1754e1293b500bdfb24c353ab16b00c1a7b0c85749abb00bd387f69ae184eb00bfd3c7aeebdfb6000bb2fcf4cf8fe62400bda7b36cf403c9300b7b30192a0b202d00b9efa4b0217c0e400b30c84020b6f62c00b12750249fc231500a766968e2642a48000000000000000000000000000000000000bb3b17764966a63000000000000000000000000000000000000b79c9e51d1de0b6000000000000000000000000000000000000b163757b0f044f700c59509e106c8b7e00bf0a74479c9abf100c503f1e5ea0da2d00bd499d2912a2a3900c31efeb2c196f0b00bb4327023b38d2300c103f385087592900b7d6d676679306a00bd3016fa4f8b2c800b3351c4241548a500b36a5d36f08828a00a7e05920c2b86b9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1137,97225,0xc1b13a718b7abc500bb23b939c4a880e00c115a244d4d5fda00b9694b927f16db000bf316c42061408f00b761b77816166dd00bd10b8faff047ed00b3f1a23197ec4c000b92ec31de1430c700af15221bf66a3e200af5cfc7f7318a9600a3b1296fb7d2990⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨656,117396,0xb550df5572a07e500b55e471d7a8e30600b5671502d0ce62a00b13bd1aee1ab63400b17648ba932610900b19798bf4b48d1142a7e660ebca0860a00ab33e5c097d649500aba27bf9dae5d0100bf83fce88d92e4300b9c8933a151ec3000bd9ba4f81e44b0600b7cf5a23a52f5a100bb72fa7273c58b400b56d14933ca3cd900b90dd3d8ded308700b1acbc526aaac8300b3dd65540797d2e00abe62a118967c4f00ab0323ba9128a9d00a1064735a28d51b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,114602,0xb15d9ea5f6847f500b16a861cd7dab090000000000000000000ad60d5ff85211d300ada127e6772402b0000000000000000000a54ecb1f9075b1500a778609f47708e200bb74f1b73c9d87900b5b4a913aca5f4f00b9955aa200c4fcd00b3c6c4f50d69c0500b77923c01ef552a00b1738a36d06967700b520c139d81bc1900adcc1d179f6775200b11e9be5b989f4300a917987f36d42a900a71b2a0a36db7f0009d255a3acbcf5f2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,112851,0xad7e25032846511000000000000000000000000000000000000a9aac4ee34a7121000000000000000000000000000000000000a1fcbf0f8ce08d000b778b6cc908120800b1b8f4c06b89c9500b5a07d1e39a44f300afd42e3594b50b000b38c9d0b10a49e000ad88c764e0969c500b13816d84b67ea300a9eae5c8425ffd600ad3f42a70b4d84700a504dbc6b6c29a500a33822909e601da009912dcf87ff81eb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,112045,0xb38cbc1041d9a0400adce5faab38af0e00b1b964d0d396f6e00abede70b2efc4b400afa5b9406dfcbf900a99e0cf074e452100ad476c9c26354df00a5e9a867d270e2500a93a1a4e6d10e3b009f7f8d74d68cb0c009f2ad1b884490b70093a94d93ec4d5c2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,112761,0xa5875440eb4564300a595fb114276bad00a59f9a7ea22bcc000a16cb7659052db500a1b1f50181244fa00a1d968d0ee90f774297ece16d3803f40009b4b5a496f97e02009bc2158743eb5c900afa838c3766ad2b00a9e92f48c2ff3b600add33586a256d8500a901cb810efdc1a00abb50d71a45ea4600a5a628cfa7122b200a944d07def5ed6b00a1f271cb276e9e900a5163b41f4afee5009d055fd5a6fbfa0009b1152d186df05d00911d0cfb515e133⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,113683,0xa19a67871ff735400a1a90b150ed443500000000000000000009d919c2ca5a37e2009ddd09cbf99f93c000000000000000000095739994df47e1100979e2954204f9fb00abbcc9e8703c9e200a5fb9dc1f564f4100a9e682b450fff7800a509e9162041d4e00a7c6598fb537c1f00a1b343150d70b3100a5589652720cbb0009f07b84df7e978700a149c1fdbc0a99e0099314b0afd8121200974b2953b07247f008d4f49a03507638⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,113811,0x9dbf13eb77400ad00000000000000000000000000000000000099e430f8e8940cd0000000000000000000000000000000000009321a8d9e4afcb900a7d29c646df566300a3089b3ee57c35800a5fed0fab9142f300a115f27be98878e00a3e035de0dfe17b009dcb5bdf764953c00a1723e087fd6948009b17635744c570f009d6feed2a499afe0095232b735b5ada4009374b3d822f1a3f0089413dbbba6e8cc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113821,0xa3efcc83cde3657009f1763bcb68303900a30f4d33aabaa3d009d2562116650aea009ffd137a9ebf3f50099e2722d3ea6307009d833f5a85f3cc8009716fbfc110796b00996d1f667c7c7ec008fb90f09c54e8b5008f5ae519711d9c00083e35476476a818⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114484,0x95c01227e7cc22f0095d06a340125b930095db526d0a5ee2f00919cf1e9f2ea49e0091e90b9b7c799e100930a08817231a2c008792286b9f8080d008b62a8e6a734c26008be1fa7d4a838bb00a101ec7f891dfee009b21845ed545cc0009f17406da3ce24f00992bc6f44a4e2dd009d00b51eb82923e0095e28b85f8e56df0099768199de2dd9f0093178d3339cc92c00953b1f848a39ec0008d195d695aafefa00895c4c0b67bb6f8007b1f2e8e7e607e7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115143,0x91bc768b305d83e0091cccfde621c04200000000000000000008d9fd4de2d6df21008df32e89e7307b90000000000000000000833a064436a642f00876486fc747b035009bfe26c71c6d79900971d3fcf18f3548009b12be100ba088d0095260cceed35b6a0097f85c8c8142c560091d81320184a0b9009575dfa2dfe6dc0008f14ffdb9e8555800915547b467e838600891c5c51bf37840007fd190dca5fbe870071bf5f682cb976a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115228,0x8dc2ad74f0ab37f00000000000000000000000000000000000089c13862ed0fafa0000000000000000000000000000000000007f361fc2505c3cc0097f50a67dc3da830093180ddf42e5b8e00970dd02b851b4a5009120d96387ab1850093f0109ef7ab938008dcfd52ece3a0c70091709989aed576f008b08f8b13e56791008d4f63542209a5300839edbf0ac0a46a0075c861e8f120f4300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115570,0x93ea115ab4266cd008f11925fe4814c60093068d2dbab9041008d182bafb43296b008fdc3a481b5a8770089b76bf40aa2b28008d54040e2f600ee0085c09ab3ac8c84400890dce6ddd3fd93007b686bad035ceba0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117388,0x85520402dbc71d6008566552395cef1e008571d608d24fdc9007facee719179598008122e3759ee18ea008148834ceb4e83b0071bd59cae1f4dab0077104c6cca1acbd007774c4f9b41cfcc008fd28609af9bd2f008b02ad51f5a559b008de8b2e1ed46cca0089014190240915c008ba65a11cc79521008579aca061028c800890ff6ee4ed1b36008160483bcd334d300832bc356129adc30077b02accc5aaf960000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120127,0x81186f4f70bdc14008128f7f6f22589d00000000000000000007b3b2f03217f34b007bc5b17d3bb3cb900000000000000000006d4f75025d4604c007318c926696e1ba008ba09a66a924f810085c95bbe14c6edf0089a9295880b34420083b963441126c6e00876291a581ed95f008133e981d14a8e40083b99e79853edfd007d0d77a3196663b007f042d410892e020073bda32637d4a9b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122484,0x7bcecb5ea9afdbe0000000000000000000000000000000000007714a0984328c2d0000000000000000000000000000000000006959e9b064192340087602d96777c99600817f52618440dd500855ffa0ed7aa21c007f696366e35a4f000831dd282490fcd7007be5e883f4bfb78007f5b743470469510077899c260416c140079b28b52f7ea06a006f4fac43c1873870000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124489,0x831d145834d8d0a007d340bc2bf45868008117bb9d5ad422f007b1c4bc07e61da4007dba1a3f4f2458500776ebc5a2a3a316007b017b3a9809cd80071f2a25d9b97b2500753a741c41cb66e00659d87e6facfe5f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 337297424513316115225197363006348754264995833702764641651886191

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
